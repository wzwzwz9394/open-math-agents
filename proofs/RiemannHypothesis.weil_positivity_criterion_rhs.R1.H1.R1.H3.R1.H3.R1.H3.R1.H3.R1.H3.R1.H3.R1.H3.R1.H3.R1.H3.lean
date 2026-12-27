import OMAReductions.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3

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

lemma norm_cTerm4TSum_le {s : ℂ} (hs : 0 < s.re) :
    ‖cTerm4TSum s‖ ≤ 1 / (30 * (s.re + 3)) := by
  have hmaj := hasSum_majTerm4 hs
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖cTerm4 n s‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_cTerm4_le hs) hmaj.summable
  calc ‖cTerm4TSum s‖
      ≤ ∑' n : ℕ, ‖cTerm4 n s‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, majTerm4 s.re n :=
        hnorm_sum.tsum_le_tsum (norm_cTerm4_le hs) hmaj.summable
    _ = 1 / (30 * (s.re + 3)) := hmaj.tsum_eq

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


noncomputable def cTerm4Tail4 (s : ℂ) : ℂ :=
  ∑' n : ℕ, cTerm4 (n + 3) s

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

lemma riemannZeta_eq_eulerMaclaurin4_from4 {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      1 + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) +
        (4 : ℂ) ^ (-s) * (4 / (s - 1) + 1 / 2 + s / 48) -
        (s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail4 s := by
  have hsum := summable_cTerm4 hs
  have hsplit : cTerm4TSum s = cTerm4 0 s + cTerm4 1 s + cTerm4 2 s + cTerm4Tail4 s := by
    have h := (hsum.sum_add_tsum_nat_add 3).symm
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    exact h
  have hEM4 := riemannZeta_eq_eulerMaclaurin4 hs hs1
  have hst0 := eulerMaclaurin4_step 0 hs hs1
  have hst1 := eulerMaclaurin4_step 1 hs hs1
  have hst2 := eulerMaclaurin4_step 2 hs hs1
  have hc01 : ((0 + 1 : ℝ) : ℂ) = 1 := by norm_num
  have hc02 : ((0 + 2 : ℝ) : ℂ) = 2 := by norm_num
  have hc11 : ((1 + 1 : ℝ) : ℂ) = 2 := by norm_num
  have hc12 : ((1 + 2 : ℝ) : ℂ) = 3 := by norm_num
  have hc21 : ((2 + 1 : ℝ) : ℂ) = 3 := by norm_num
  have hc22 : ((2 + 2 : ℝ) : ℂ) = 4 := by norm_num
  have hm1 : (12 : ℂ) * 1 = 12 := by norm_num
  have hm2 : (12 : ℂ) * 2 = 24 := by norm_num
  have hm3 : (12 : ℂ) * 3 = 36 := by norm_num
  have hm4 : (12 : ℂ) * 4 = 48 := by norm_num
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, hc01, hc02, hc11, hc12, hc21, hc22,
    Complex.one_cpow, hm1, hm2, hm3, hm4, one_mul] at hst0 hst1 hst2
  rw [hEM4, hsplit]
  generalize cTerm4 0 s = x0 at hst0 ⊢
  generalize cTerm4 1 s = x1 at hst1 ⊢
  generalize cTerm4 2 s = x2 at hst2 ⊢
  generalize cTerm4Tail4 s = xt
  linear_combination hst0 + hst1 + hst2

lemma norm_cTerm4Tail4_le {s : ℂ} (hs : 0 < s.re) :
    ‖cTerm4Tail4 s‖ ≤ (1 / (30 * (s.re + 3))) * (4 : ℝ) ^ (-(s.re + 3)) := by
  have hmaj := hasSum_majTerm4 hs
  have hmaj_shift : Summable (fun n : ℕ ↦ majTerm4 s.re (n + 3)) :=
    (summable_nat_add_iff 3).mpr hmaj.summable
  have hnorm_le : ∀ n : ℕ, ‖cTerm4 (n + 3) s‖ ≤ majTerm4 s.re (n + 3) :=
    fun n ↦ norm_cTerm4_le hs (n + 3)
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖cTerm4 (n + 3) s‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hmaj_shift
  have hmaj_tsum : ∑' n : ℕ, majTerm4 s.re (n + 3) =
      (1 / (30 * (s.re + 3))) * (4 : ℝ) ^ (-(s.re + 3)) := by
    have h := hmaj.summable.sum_add_tsum_nat_add 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    rw [hmaj.tsum_eq] at h
    have h0 : majTerm4 s.re 0 = (1 / (30 * (s.re + 3))) * (1 - (2 : ℝ) ^ (-(s.re + 3))) := by
      dsimp only [majTerm4]; norm_num
    have h1 : majTerm4 s.re 1 =
        (1 / (30 * (s.re + 3))) * ((2 : ℝ) ^ (-(s.re + 3)) - (3 : ℝ) ^ (-(s.re + 3))) := by
      dsimp only [majTerm4]; norm_num
    have h2 : majTerm4 s.re 2 =
        (1 / (30 * (s.re + 3))) * ((3 : ℝ) ^ (-(s.re + 3)) - (4 : ℝ) ^ (-(s.re + 3))) := by
      dsimp only [majTerm4]; norm_num
    linarith
  calc ‖cTerm4Tail4 s‖
      ≤ ∑' n : ℕ, ‖cTerm4 (n + 3) s‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, majTerm4 s.re (n + 3) :=
        hnorm_sum.tsum_le_tsum hnorm_le hmaj_shift
    _ = (1 / (30 * (s.re + 3))) * (4 : ℝ) ^ (-(s.re + 3)) := hmaj_tsum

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


noncomputable def cTerm4Tail6 (s : ℂ) : ℂ :=
  ∑' n : ℕ, cTerm4 (n + 5) s

private lemma riemannZeta_eq_eulerMaclaurin4_from6 {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      1 + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) + (4 : ℂ) ^ (-s) + (5 : ℂ) ^ (-s) +
        (6 : ℂ) ^ (-s) * (6 / (s - 1) + 1 / 2 + s / 72) -
        (s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail6 s := by
  have hsum := summable_cTerm4 hs
  have hsplit : cTerm4TSum s =
      cTerm4 0 s + cTerm4 1 s + cTerm4 2 s + cTerm4 3 s + cTerm4 4 s + cTerm4Tail6 s := by
    have h := (hsum.sum_add_tsum_nat_add 5).symm
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    exact h
  have hEM4 := riemannZeta_eq_eulerMaclaurin4 hs hs1
  have hst0 := eulerMaclaurin4_step 0 hs hs1
  have hst1 := eulerMaclaurin4_step 1 hs hs1
  have hst2 := eulerMaclaurin4_step 2 hs hs1
  have hst3 := eulerMaclaurin4_step 3 hs hs1
  have hst4 := eulerMaclaurin4_step 4 hs hs1
  have hc01 : ((0 + 1 : ℝ) : ℂ) = 1 := by norm_num
  have hc02 : ((0 + 2 : ℝ) : ℂ) = 2 := by norm_num
  have hc11 : ((1 + 1 : ℝ) : ℂ) = 2 := by norm_num
  have hc12 : ((1 + 2 : ℝ) : ℂ) = 3 := by norm_num
  have hc21 : ((2 + 1 : ℝ) : ℂ) = 3 := by norm_num
  have hc22 : ((2 + 2 : ℝ) : ℂ) = 4 := by norm_num
  have hc31 : ((3 + 1 : ℝ) : ℂ) = 4 := by norm_num
  have hc32 : ((3 + 2 : ℝ) : ℂ) = 5 := by norm_num
  have hc41 : ((4 + 1 : ℝ) : ℂ) = 5 := by norm_num
  have hc42 : ((4 + 2 : ℝ) : ℂ) = 6 := by norm_num
  have hm1 : (12 : ℂ) * 1 = 12 := by norm_num
  have hm2 : (12 : ℂ) * 2 = 24 := by norm_num
  have hm3 : (12 : ℂ) * 3 = 36 := by norm_num
  have hm4 : (12 : ℂ) * 4 = 48 := by norm_num
  have hm5 : (12 : ℂ) * 5 = 60 := by norm_num
  have hm6 : (12 : ℂ) * 6 = 72 := by norm_num
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, hc01, hc02, hc11, hc12, hc21, hc22,
    hc31, hc32, hc41, hc42, Complex.one_cpow, hm1, hm2, hm3, hm4, hm5, hm6, one_mul] at hst0 hst1 hst2 hst3 hst4
  rw [hEM4, hsplit]
  generalize cTerm4 0 s = x0 at hst0 ⊢
  generalize cTerm4 1 s = x1 at hst1 ⊢
  generalize cTerm4 2 s = x2 at hst2 ⊢
  generalize cTerm4 3 s = x3 at hst3 ⊢
  generalize cTerm4 4 s = x4 at hst4 ⊢
  generalize cTerm4Tail6 s = xt
  linear_combination hst0 + hst1 + hst2 + hst3 + hst4

private lemma norm_cTerm4Tail6_le {s : ℂ} (hs : 0 < s.re) :
    ‖cTerm4Tail6 s‖ ≤ (1 / (30 * (s.re + 3))) * (6 : ℝ) ^ (-(s.re + 3)) := by
  have hmaj := hasSum_majTerm4 hs
  have hmaj_shift : Summable (fun n : ℕ ↦ majTerm4 s.re (n + 5)) :=
    (summable_nat_add_iff 5).mpr hmaj.summable
  have hnorm_le : ∀ n : ℕ, ‖cTerm4 (n + 5) s‖ ≤ majTerm4 s.re (n + 5) :=
    fun n ↦ norm_cTerm4_le hs (n + 5)
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖cTerm4 (n + 5) s‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hmaj_shift
  have hmaj_tsum : ∑' n : ℕ, majTerm4 s.re (n + 5) =
      (1 / (30 * (s.re + 3))) * (6 : ℝ) ^ (-(s.re + 3)) := by
    have h := hmaj.summable.sum_add_tsum_nat_add 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    rw [hmaj.tsum_eq] at h
    have h0 : majTerm4 s.re 0 = (1 / (30 * (s.re + 3))) * (1 - (2 : ℝ) ^ (-(s.re + 3))) := by
      dsimp only [majTerm4]; norm_num
    have h1 : majTerm4 s.re 1 =
        (1 / (30 * (s.re + 3))) * ((2 : ℝ) ^ (-(s.re + 3)) - (3 : ℝ) ^ (-(s.re + 3))) := by
      dsimp only [majTerm4]; norm_num
    have h2 : majTerm4 s.re 2 =
        (1 / (30 * (s.re + 3))) * ((3 : ℝ) ^ (-(s.re + 3)) - (4 : ℝ) ^ (-(s.re + 3))) := by
      dsimp only [majTerm4]; norm_num
    have h3 : majTerm4 s.re 3 =
        (1 / (30 * (s.re + 3))) * ((4 : ℝ) ^ (-(s.re + 3)) - (5 : ℝ) ^ (-(s.re + 3))) := by
      dsimp only [majTerm4]; norm_num
    have h4 : majTerm4 s.re 4 =
        (1 / (30 * (s.re + 3))) * ((5 : ℝ) ^ (-(s.re + 3)) - (6 : ℝ) ^ (-(s.re + 3))) := by
      dsimp only [majTerm4]; norm_num
    linarith
  calc ‖cTerm4Tail6 s‖
      ≤ ∑' n : ℕ, ‖cTerm4 (n + 5) s‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, majTerm4 s.re (n + 5) := hnorm_sum.tsum_le_tsum hnorm_le hmaj_shift
    _ = (1 / (30 * (s.re + 3))) * (6 : ℝ) ^ (-(s.re + 3)) := hmaj_tsum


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

private lemma rpow_neg_le_of_exp_le {a σ r : ℝ} (ha : 1 ≤ a) (_hσ : 0 ≤ σ)
    (hr : 0 < r) (hlog : -Real.log r ≤ σ * Real.log a) : a ^ (-σ) ≤ r := by
  have ha_pos : 0 < a := by linarith
  rw [Real.rpow_def_of_pos ha_pos]
  rw [← Real.exp_log hr]
  apply Real.exp_le_exp.mpr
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



/- Shifted Fourth-Order Euler-Maclaurin from N = 8, N = 6 Semicircle Bound, and log 7 Bounds -/

noncomputable def cTerm4Tail8 (s : ℂ) : ℂ :=
  ∑' n : ℕ, cTerm4 (n + 7) s

private lemma riemannZeta_eq_eulerMaclaurin4_from8 {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      1 + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) + (4 : ℂ) ^ (-s) + (5 : ℂ) ^ (-s) +
        (6 : ℂ) ^ (-s) + (7 : ℂ) ^ (-s) +
        (8 : ℂ) ^ (-s) * (8 / (s - 1) + 1 / 2 + s / 96) -
        (s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail8 s := by
  have hsum := summable_cTerm4 hs
  have hsplit : cTerm4Tail6 s = cTerm4 5 s + cTerm4 6 s + cTerm4Tail8 s := by
    have h1 := (summable_nat_add_iff 5).mpr hsum
    have h := (h1.sum_add_tsum_nat_add 2).symm
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    exact h
  have hEM6 := riemannZeta_eq_eulerMaclaurin4_from6 hs hs1
  have hst5 := eulerMaclaurin4_step 5 hs hs1
  have hst6 := eulerMaclaurin4_step 6 hs hs1
  have hc51 : ((5 + 1 : ℝ) : ℂ) = 6 := by norm_num
  have hc52 : ((5 + 2 : ℝ) : ℂ) = 7 := by norm_num
  have hc61 : ((6 + 1 : ℝ) : ℂ) = 7 := by norm_num
  have hc62 : ((6 + 2 : ℝ) : ℂ) = 8 := by norm_num
  have hm6 : (12 : ℂ) * 6 = 72 := by norm_num
  have hm7 : (12 : ℂ) * 7 = 84 := by norm_num
  have hm8 : (12 : ℂ) * 8 = 96 := by norm_num
  simp only [Nat.cast_ofNat, hc51, hc52, hc61, hc62, hm6, hm7, hm8] at hst5 hst6
  rw [hEM6, hsplit]
  generalize cTerm4 5 s = x5 at hst5 ⊢
  generalize cTerm4 6 s = x6 at hst6 ⊢
  generalize cTerm4Tail8 s = xt
  linear_combination hst5 + hst6

private lemma norm_cTerm4Tail8_le {s : ℂ} (hs : 0 < s.re) :
    ‖cTerm4Tail8 s‖ ≤ (1 / (30 * (s.re + 3))) * (8 : ℝ) ^ (-(s.re + 3)) := by
  have hmaj := hasSum_majTerm4 hs
  have hmaj_shift : Summable (fun n : ℕ ↦ majTerm4 s.re (n + 7)) :=
    (summable_nat_add_iff 7).mpr hmaj.summable
  have hnorm_le : ∀ n : ℕ, ‖cTerm4 (n + 7) s‖ ≤ majTerm4 s.re (n + 7) :=
    fun n ↦ norm_cTerm4_le hs (n + 7)
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖cTerm4 (n + 7) s‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hmaj_shift
  have hmaj_tsum : ∑' n : ℕ, majTerm4 s.re (n + 7) =
      (1 / (30 * (s.re + 3))) * (8 : ℝ) ^ (-(s.re + 3)) := by
    have h := hmaj.summable.sum_add_tsum_nat_add 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    rw [hmaj.tsum_eq] at h
    have h0 : majTerm4 s.re 0 = (1 / (30 * (s.re + 3))) * (1 - (2 : ℝ) ^ (-(s.re + 3))) := by
      dsimp only [majTerm4]; norm_num
    have h1 : majTerm4 s.re 1 = (1 / (30 * (s.re + 3))) * ((2 : ℝ) ^ (-(s.re + 3)) - (3 : ℝ) ^ (-(s.re + 3))) := by
      dsimp only [majTerm4]; norm_num
    have h2 : majTerm4 s.re 2 = (1 / (30 * (s.re + 3))) * ((3 : ℝ) ^ (-(s.re + 3)) - (4 : ℝ) ^ (-(s.re + 3))) := by
      dsimp only [majTerm4]; norm_num
    have h3 : majTerm4 s.re 3 = (1 / (30 * (s.re + 3))) * ((4 : ℝ) ^ (-(s.re + 3)) - (5 : ℝ) ^ (-(s.re + 3))) := by
      dsimp only [majTerm4]; norm_num
    have h4 : majTerm4 s.re 4 = (1 / (30 * (s.re + 3))) * ((5 : ℝ) ^ (-(s.re + 3)) - (6 : ℝ) ^ (-(s.re + 3))) := by
      dsimp only [majTerm4]; norm_num
    have h5 : majTerm4 s.re 5 = (1 / (30 * (s.re + 3))) * ((6 : ℝ) ^ (-(s.re + 3)) - (7 : ℝ) ^ (-(s.re + 3))) := by
      dsimp only [majTerm4]; norm_num
    have h6 : majTerm4 s.re 6 = (1 / (30 * (s.re + 3))) * ((7 : ℝ) ^ (-(s.re + 3)) - (8 : ℝ) ^ (-(s.re + 3))) := by
      dsimp only [majTerm4]; norm_num
    linarith
  calc ‖cTerm4Tail8 s‖
      ≤ ∑' n : ℕ, ‖cTerm4 (n + 7) s‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, majTerm4 s.re (n + 7) := hnorm_sum.tsum_le_tsum hnorm_le hmaj_shift
    _ = (1 / (30 * (s.re + 3))) * (8 : ℝ) ^ (-(s.re + 3)) := hmaj_tsum


private lemma log_7_bounds : (194591 / 100000 : ℝ) < Real.log 7 ∧ Real.log 7 < 194592 / 100000 := by
  constructor
  · exact lt_log_of_exp_div_lt (k := 8) (r := 12753731 / 10000000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  · exact log_lt_of_exp_div_gt (k := 4) (r := 1626577 / 1000000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)

private lemma log_11_bounds : (239789 / 100000 : ℝ) < Real.log 11 ∧ Real.log 11 < 23979 / 10000 := by
  constructor
  · exact lt_log_of_exp_div_lt (k := 3) (r := 111199 / 50000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  · exact log_lt_of_exp_div_gt (k := 5) (r := 3230789 / 2000000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)


private lemma norm_riemannZeta_em4_from8_le {s : ℂ} {σ₀ t_lo S0 S1 S2 S3 : ℝ}
    (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ s.re) (ht_lo : 0 < t_lo) (ht : t_lo ≤ s.im)
    (hS0 : 0 ≤ S0) (hS1 : 0 ≤ S1) (hS2 : 0 ≤ S2) (hS3 : 0 ≤ S3)
    (hn0 : ‖s‖ ≤ S0) (hn1 : ‖s + 1‖ ≤ S1) (hn2 : ‖s + 2‖ ≤ S2) (hn3 : ‖s + 3‖ ≤ S3) :
    ‖riemannZeta s‖ ≤
      1 + (2 : ℝ) ^ (-σ₀) + (3 : ℝ) ^ (-σ₀) + (4 : ℝ) ^ (-σ₀) + (5 : ℝ) ^ (-σ₀) +
        (6 : ℝ) ^ (-σ₀) + (7 : ℝ) ^ (-σ₀) +
        (8 : ℝ) ^ (-σ₀) * (8 / t_lo + 1 / 2 + S0 / 96) +
        (S0 * S1 * S2 * S3) / (720 * (σ₀ + 3)) * (8 : ℝ) ^ (-(σ₀ + 3)) := by
  have hs_pos : 0 < s.re := lt_of_lt_of_le hσ₀ hσ
  have hs1 : s ≠ 1 := fun h => by rw [h] at ht; simp at ht; linarith
  rw [riemannZeta_eq_eulerMaclaurin4_from8 hs_pos hs1]
  have h2n : ‖(2 : ℂ) ^ (-s)‖ ≤ (2 : ℝ) ^ (-σ₀) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2), Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h3n : ‖(3 : ℂ) ^ (-s)‖ ≤ (3 : ℝ) ^ (-σ₀) := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 3), Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h4n : ‖(4 : ℂ) ^ (-s)‖ ≤ (4 : ℝ) ^ (-σ₀) := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 4), Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h5n : ‖(5 : ℂ) ^ (-s)‖ ≤ (5 : ℝ) ^ (-σ₀) := by
    rw [show (5 : ℂ) = ((5 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 5), Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h6n : ‖(6 : ℂ) ^ (-s)‖ ≤ (6 : ℝ) ^ (-σ₀) := by
    rw [show (6 : ℂ) = ((6 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 6), Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h7n : ‖(7 : ℂ) ^ (-s)‖ ≤ (7 : ℝ) ^ (-σ₀) := by
    rw [show (7 : ℂ) = ((7 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 7), Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h8n : ‖(8 : ℂ) ^ (-s)‖ ≤ (8 : ℝ) ^ (-σ₀) := by
    rw [show (8 : ℂ) = ((8 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 8), Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hs1_ge : t_lo ≤ ‖s - 1‖ := by
    have h1 := Complex.abs_im_le_norm (s - 1)
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at h1
    rw [abs_of_pos (by linarith)] at h1
    linarith
  have hw : ‖(8 : ℂ) / (s - 1) + 1 / 2 + s / 96‖ ≤ 8 / t_lo + 1 / 2 + S0 / 96 := by
    have h1 : ‖(8 : ℂ) / (s - 1)‖ ≤ 8 / t_lo := by
      rw [norm_div, Complex.norm_ofNat]
      exact div_le_div_of_nonneg_left (by norm_num) ht_lo hs1_ge
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have h3 : ‖s / 96‖ ≤ S0 / 96 := by
      rw [norm_div, Complex.norm_ofNat]
      exact div_le_div_of_nonneg_right hn0 (by norm_num)
    calc ‖(8 : ℂ) / (s - 1) + 1 / 2 + s / 96‖
        ≤ ‖(8 : ℂ) / (s - 1) + 1 / 2‖ + ‖s / 96‖ := norm_add_le _ _
      _ ≤ ‖(8 : ℂ) / (s - 1)‖ + ‖(1 / 2 : ℂ)‖ + ‖s / 96‖ := by linarith [norm_add_le ((8 : ℂ) / (s - 1)) (1 / 2)]
      _ ≤ 8 / t_lo + 1 / 2 + S0 / 96 := by linarith
  have h8w : ‖(8 : ℂ) ^ (-s) * (8 / (s - 1) + 1 / 2 + s / 96)‖ ≤
      (8 : ℝ) ^ (-σ₀) * (8 / t_lo + 1 / 2 + S0 / 96) := by
    rw [norm_mul]
    exact mul_le_mul h8n hw (norm_nonneg _) (by positivity)
  have htail : ‖(s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail8 s‖ ≤
      (S0 * S1 * S2 * S3) / (720 * (σ₀ + 3)) * (8 : ℝ) ^ (-(σ₀ + 3)) := by
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have hprod : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤ S0 * S1 * S2 * S3 := by
      have p01 : ‖s‖ * ‖s + 1‖ ≤ S0 * S1 := mul_le_mul hn0 hn1 (norm_nonneg _) hS0
      have p23 : ‖s + 2‖ * ‖s + 3‖ ≤ S2 * S3 := mul_le_mul hn2 hn3 (norm_nonneg _) hS2
      have := mul_le_mul p01 p23 (by positivity) (by positivity)
      linarith
    have hc8 : ‖cTerm4Tail8 s‖ ≤ (1 / (30 * (σ₀ + 3))) * (8 : ℝ) ^ (-(σ₀ + 3)) := by
      calc ‖cTerm4Tail8 s‖
          ≤ (1 / (30 * (s.re + 3))) * (8 : ℝ) ^ (-(s.re + 3)) := norm_cTerm4Tail8_le hs_pos
        _ ≤ (1 / (30 * (σ₀ + 3))) * (8 : ℝ) ^ (-(σ₀ + 3)) := by
            apply mul_le_mul
            · exact one_div_le_one_div_of_le (by linarith) (by linarith)
            · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            · positivity
            · positivity
    have hmul := mul_le_mul (div_le_div_of_nonneg_right hprod (by norm_num : (0 : ℝ) ≤ 24))
      hc8 (norm_nonneg _) (by positivity)
    have heq : S0 * S1 * S2 * S3 / 24 * (1 / (30 * (σ₀ + 3)) * (8 : ℝ) ^ (-(σ₀ + 3))) =
        S0 * S1 * S2 * S3 / (720 * (σ₀ + 3)) * (8 : ℝ) ^ (-(σ₀ + 3)) := by
      have hne : σ₀ + 3 ≠ 0 := by linarith
      field_simp [hne]; ring
    linarith
  have a7 := norm_sub_le (1 + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) + (4 : ℂ) ^ (-s) + (5 : ℂ) ^ (-s) +
      (6 : ℂ) ^ (-s) + (7 : ℂ) ^ (-s) + (8 : ℂ) ^ (-s) * (8 / (s - 1) + 1 / 2 + s / 96))
      ((s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail8 s)
  have a6 := norm_add_le (1 + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) + (4 : ℂ) ^ (-s) + (5 : ℂ) ^ (-s) +
      (6 : ℂ) ^ (-s) + (7 : ℂ) ^ (-s)) ((8 : ℂ) ^ (-s) * (8 / (s - 1) + 1 / 2 + s / 96))
  have a5 := norm_add_le (1 + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) + (4 : ℂ) ^ (-s) + (5 : ℂ) ^ (-s) +
      (6 : ℂ) ^ (-s)) ((7 : ℂ) ^ (-s))
  have a4 := norm_add_le (1 + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) + (4 : ℂ) ^ (-s) + (5 : ℂ) ^ (-s))
      ((6 : ℂ) ^ (-s))
  have a3 := norm_add_le (1 + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) + (4 : ℂ) ^ (-s)) ((5 : ℂ) ^ (-s))
  have a2 := norm_add_le (1 + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s)) ((4 : ℂ) ^ (-s))
  have a1 := norm_add_le (1 + (2 : ℂ) ^ (-s)) ((3 : ℂ) ^ (-s))
  have a0 := norm_add_le (1 : ℂ) ((2 : ℂ) ^ (-s))
  rw [norm_one] at a0
  linarith

noncomputable def cTerm4Tail12 (s : ℂ) : ℂ :=
  ∑' n : ℕ, cTerm4 (n + 11) s

private lemma riemannZeta_eq_eulerMaclaurin4_from12 {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      1 + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) + (4 : ℂ) ^ (-s) + (5 : ℂ) ^ (-s) +
        (6 : ℂ) ^ (-s) + (7 : ℂ) ^ (-s) + (8 : ℂ) ^ (-s) + (9 : ℂ) ^ (-s) +
        (10 : ℂ) ^ (-s) + (11 : ℂ) ^ (-s) +
        (12 : ℂ) ^ (-s) * (12 / (s - 1) + 1 / 2 + s / 144) -
        (s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail12 s := by
  have hsum := summable_cTerm4 hs
  have hsplit : cTerm4Tail8 s = cTerm4 7 s + cTerm4 8 s + cTerm4 9 s + cTerm4 10 s + cTerm4Tail12 s := by
    have h1 := (summable_nat_add_iff 7).mpr hsum
    have h := (h1.sum_add_tsum_nat_add 4).symm
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    exact h
  have hEM8 := riemannZeta_eq_eulerMaclaurin4_from8 hs hs1
  have hst7 := eulerMaclaurin4_step 7 hs hs1
  have hst8 := eulerMaclaurin4_step 8 hs hs1
  have hst9 := eulerMaclaurin4_step 9 hs hs1
  have hst10 := eulerMaclaurin4_step 10 hs hs1
  have hc71 : ((7 + 1 : ℝ) : ℂ) = 8 := by norm_num
  have hc72 : ((7 + 2 : ℝ) : ℂ) = 9 := by norm_num
  have hc81 : ((8 + 1 : ℝ) : ℂ) = 9 := by norm_num
  have hc82 : ((8 + 2 : ℝ) : ℂ) = 10 := by norm_num
  have hc91 : ((9 + 1 : ℝ) : ℂ) = 10 := by norm_num
  have hc92 : ((9 + 2 : ℝ) : ℂ) = 11 := by norm_num
  have hc101 : ((10 + 1 : ℝ) : ℂ) = 11 := by norm_num
  have hc102 : ((10 + 2 : ℝ) : ℂ) = 12 := by norm_num
  have hm8 : (12 : ℂ) * 8 = 96 := by norm_num
  have hm9 : (12 : ℂ) * 9 = 108 := by norm_num
  have hm10 : (12 : ℂ) * 10 = 120 := by norm_num
  have hm11 : (12 : ℂ) * 11 = 132 := by norm_num
  have hm12 : (12 : ℂ) * 12 = 144 := by norm_num
  simp only [Nat.cast_ofNat, hc71, hc72, hc81, hc82, hc91, hc92, hc101, hc102,
    hm8, hm9, hm10, hm11, hm12] at hst7 hst8 hst9 hst10
  rw [hEM8, hsplit]
  generalize cTerm4 7 s = x7 at hst7 ⊢
  generalize cTerm4 8 s = x8 at hst8 ⊢
  generalize cTerm4 9 s = x9 at hst9 ⊢
  generalize cTerm4 10 s = x10 at hst10 ⊢
  generalize cTerm4Tail12 s = xt
  linear_combination hst7 + hst8 + hst9 + hst10

private lemma norm_cTerm4Tail12_le {s : ℂ} (hs : 0 < s.re) :
    ‖cTerm4Tail12 s‖ ≤ (1 / (30 * (s.re + 3))) * (12 : ℝ) ^ (-(s.re + 3)) := by
  have hmaj := hasSum_majTerm4 hs
  have hmaj_shift : Summable (fun n : ℕ ↦ majTerm4 s.re (n + 11)) :=
    (summable_nat_add_iff 11).mpr hmaj.summable
  have hnorm_le : ∀ n : ℕ, ‖cTerm4 (n + 11) s‖ ≤ majTerm4 s.re (n + 11) :=
    fun n ↦ norm_cTerm4_le hs (n + 11)
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖cTerm4 (n + 11) s‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hmaj_shift
  have hmaj_tsum : ∑' n : ℕ, majTerm4 s.re (n + 11) =
      (1 / (30 * (s.re + 3))) * (12 : ℝ) ^ (-(s.re + 3)) := by
    have h := hmaj.summable.sum_add_tsum_nat_add 11
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    rw [hmaj.tsum_eq] at h
    have h0 : majTerm4 s.re 0 = (1 / (30 * (s.re + 3))) * (1 - (2 : ℝ) ^ (-(s.re + 3))) := by dsimp only [majTerm4]; norm_num
    have h1 : majTerm4 s.re 1 = (1 / (30 * (s.re + 3))) * ((2 : ℝ) ^ (-(s.re + 3)) - (3 : ℝ) ^ (-(s.re + 3))) := by dsimp only [majTerm4]; norm_num
    have h2 : majTerm4 s.re 2 = (1 / (30 * (s.re + 3))) * ((3 : ℝ) ^ (-(s.re + 3)) - (4 : ℝ) ^ (-(s.re + 3))) := by dsimp only [majTerm4]; norm_num
    have h3 : majTerm4 s.re 3 = (1 / (30 * (s.re + 3))) * ((4 : ℝ) ^ (-(s.re + 3)) - (5 : ℝ) ^ (-(s.re + 3))) := by dsimp only [majTerm4]; norm_num
    have h4 : majTerm4 s.re 4 = (1 / (30 * (s.re + 3))) * ((5 : ℝ) ^ (-(s.re + 3)) - (6 : ℝ) ^ (-(s.re + 3))) := by dsimp only [majTerm4]; norm_num
    have h5 : majTerm4 s.re 5 = (1 / (30 * (s.re + 3))) * ((6 : ℝ) ^ (-(s.re + 3)) - (7 : ℝ) ^ (-(s.re + 3))) := by dsimp only [majTerm4]; norm_num
    have h6 : majTerm4 s.re 6 = (1 / (30 * (s.re + 3))) * ((7 : ℝ) ^ (-(s.re + 3)) - (8 : ℝ) ^ (-(s.re + 3))) := by dsimp only [majTerm4]; norm_num
    have h7 : majTerm4 s.re 7 = (1 / (30 * (s.re + 3))) * ((8 : ℝ) ^ (-(s.re + 3)) - (9 : ℝ) ^ (-(s.re + 3))) := by dsimp only [majTerm4]; norm_num
    have h8 : majTerm4 s.re 8 = (1 / (30 * (s.re + 3))) * ((9 : ℝ) ^ (-(s.re + 3)) - (10 : ℝ) ^ (-(s.re + 3))) := by dsimp only [majTerm4]; norm_num
    have h9 : majTerm4 s.re 9 = (1 / (30 * (s.re + 3))) * ((10 : ℝ) ^ (-(s.re + 3)) - (11 : ℝ) ^ (-(s.re + 3))) := by dsimp only [majTerm4]; norm_num
    have h10 : majTerm4 s.re 10 = (1 / (30 * (s.re + 3))) * ((11 : ℝ) ^ (-(s.re + 3)) - (12 : ℝ) ^ (-(s.re + 3))) := by dsimp only [majTerm4]; norm_num
    linarith
  calc ‖cTerm4Tail12 s‖
      ≤ ∑' n : ℕ, ‖cTerm4 (n + 11) s‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, majTerm4 s.re (n + 11) := hnorm_sum.tsum_le_tsum hnorm_le hmaj_shift
    _ = (1 / (30 * (s.re + 3))) * (12 : ℝ) ^ (-(s.re + 3)) := hmaj_tsum




/- Shifted-Center (`c = 1 + i t₀`) 2-Zero Jensen Engine -/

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

private lemma jensen_pair_lower_bound_c1 {t₀ R P₀ h : ℝ}
    (hP₀ : 0 < P₀) (hR_ge : 2 ≤ R) (hRt : R < t₀)
    (hh_pos : 0 < h) (hhR : h ^ 2 + 1 < R ^ 2)
    (hP1 : 1 / 4 + h ^ 2 ≤ P₀) (hP2 : h ^ 2 * (h ^ 2 + 1) ≤ P₀ ^ 2)
    {ρ : ℂ} (hρ_gt : 1 / 2 < ρ.re) (hρ_lt : ρ.re < 1)
    (hρ_im : |ρ.im - t₀| ≤ h) (hρ0 : riemannZeta ρ = 0)
    (hc_ne : completedRiemannZeta ⟨1, t₀⟩ ≠ 0) :
    Real.log (R ^ 2 / P₀) ≤
      Real.circleAverage (fun z ↦ Real.log ‖completedRiemannZeta z‖) ⟨1, t₀⟩ R -
        Real.log ‖completedRiemannZeta ⟨1, t₀⟩‖ := by
  let c : ℂ := ⟨1, t₀⟩
  have hR_pos : 0 < R := by linarith
  have hana : AnalyticOnNhd ℂ completedRiemannZeta (closedBall c |R|) :=
    analyticOnNhd_completedRiemannZeta hR_pos.le (by simpa [c] using hRt)
  have hjensen := hana.circleAverage_log_norm hR_pos.ne' hc_ne
  have hsub_eq : Real.circleAverage (fun z ↦ Real.log ‖completedRiemannZeta z‖) c R -
      Real.log ‖completedRiemannZeta c‖ =
      ∑ᶠ u, (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) u : ℝ) *
        Real.log (R * ‖c - u‖⁻¹) := by
    linarith [hjensen]
  rw [hsub_eq]
  let ρ' : ℂ := 1 - starRingEnd ℂ ρ
  have hρ_ne : ρ ≠ ρ' := by
    intro heq
    have hre := congrArg Complex.re heq
    simp [ρ'] at hre
    linarith
  have hv_sq : (ρ.im - t₀) ^ 2 ≤ h ^ 2 := by
    have := abs_le.mp hρ_im
    nlinarith
  have hρ_im_pos : 0 < ρ.im := by
    have := (abs_le.mp hρ_im).1
    have hh_lt_R : h < R := by nlinarith
    linarith
  have hρ0_ne : ρ ≠ 0 := fun heq => by rw [heq] at hρ_im_pos; simp at hρ_im_pos
  have hcomp_ρ : completedRiemannZeta ρ = 0 := by
    rw [riemannZeta_def_of_ne_zero hρ0_ne] at hρ0
    exact (div_eq_zero_iff.mp hρ0).resolve_right (gammaR_ne_zero_of_im_ne_zero hρ_im_pos.ne')
  have hcomp_ρ' : completedRiemannZeta ρ' = 0 := by
    dsimp only [ρ']
    rw [completedRiemannZeta_one_sub, completedRiemannZeta_conj_of_im_ne_zero hρ_im_pos.ne',
      hcomp_ρ, map_zero]
  have hd1_sq : ‖ρ - c‖ ^ 2 < R ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, c]
    nlinarith
  have hd2_sq : ‖ρ' - c‖ ^ 2 < R ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, ρ', c, Complex.one_re, Complex.one_im,
      Complex.conj_re, Complex.conj_im]
    nlinarith
  have hd1_lt : ‖ρ - c‖ < R := by nlinarith [norm_nonneg (ρ - c)]
  have hd2_lt : ‖ρ' - c‖ < R := by nlinarith [norm_nonneg (ρ' - c)]
  have hprod_le : ‖ρ - c‖ * ‖ρ' - c‖ ≤ P₀ := by
    have hsq : (‖ρ - c‖ * ‖ρ' - c‖) ^ 2 ≤ P₀ ^ 2 := by
      have hmul_sq : (‖ρ - c‖ * ‖ρ' - c‖) ^ 2 = ‖ρ - c‖ ^ 2 * ‖ρ' - c‖ ^ 2 := by ring
      rw [hmul_sq, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, ρ', c, Complex.one_re, Complex.one_im,
        Complex.conj_re, Complex.conj_im]
      set u : ℝ := ρ.re - 1 / 2
      set v : ℝ := ρ.im - t₀
      have hu_pos : 0 < u := by dsimp only [u]; linarith
      have hu_lt : u < 1 / 2 := by dsimp only [u]; linarith
      have hu2_le : u ^ 2 ≤ 1 / 4 := by nlinarith
      have hid : ((ρ.re - 1) * (ρ.re - 1) + v * v) *
          ((1 - ρ.re - 1) * (1 - ρ.re - 1) + (0 - -ρ.im - t₀) * (0 - -ρ.im - t₀)) =
          (u ^ 2 + v ^ 2 + 1 / 4) ^ 2 - u ^ 2 := by
        dsimp only [u, v]; ring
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
          have hnn : 0 ≤ u ^ 2 * (1 / 2 - 2 * h ^ 2 - u ^ 2) :=
            mul_nonneg (sq_nonneg u) (by linarith)
          linarith
        have hP1sq : (1 / 4 + h ^ 2) ^ 2 ≤ P₀ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hP1 2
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
  have hρ_mem : ρ ∈ closedBall c |R| := by
    rw [mem_closedBall, dist_eq_norm, abs_of_pos hR_pos]
    exact hd1_lt.le
  have hρ'_mem : ρ' ∈ closedBall c |R| := by
    rw [mem_closedBall, dist_eq_norm, abs_of_pos hR_pos]
    exact hd2_lt.le
  have hc_mem : c ∈ closedBall c |R| := by simp
  have hord_c : analyticOrderAt completedRiemannZeta c = 0 :=
    (hana c hc_mem).analyticOrderAt_eq_zero.mpr hc_ne
  have hord_ne_top : ∀ u ∈ closedBall c |R|, analyticOrderAt completedRiemannZeta u ≠ ⊤ := by
    intro u hu
    exact hana.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c |R|).isPreconnected
      hc_mem hu (by rw [hord_c]; exact WithTop.coe_ne_top)
  have hdiv_ge_one : ∀ u ∈ closedBall c |R|, completedRiemannZeta u = 0 →
      (1 : ℝ) ≤ (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) u : ℝ) := by
    intro u hu hu0
    have hpos : (0 : ℕ∞) < analyticOrderAt completedRiemannZeta u := by
      have hne0 : analyticOrderAt completedRiemannZeta u ≠ 0 := by
        intro h0
        exact ((hana u hu).analyticOrderAt_eq_zero.mp h0) hu0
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
          rw [← div_eq_mul_inv, one_le_div hnorm_pos]
          exact hnorm_le
        exact mul_nonneg hdiv_nn (Real.log_nonneg hge1)
    · have h0 : MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) u = 0 :=
        Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu
      simp [h0]
  have hsum_ge :
      (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) ρ : ℝ) *
        Real.log (R * ‖c - ρ‖⁻¹) +
      (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) ρ' : ℝ) *
        Real.log (R * ‖c - ρ'‖⁻¹) ≤
      ∑ᶠ u, (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) u : ℝ) *
        Real.log (R * ‖c - u‖⁻¹) := by
    let g : ℂ → ℝ := fun u =>
      (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) u : ℝ) *
        Real.log (R * ‖c - u‖⁻¹)
    change g ρ + g ρ' ≤ ∑ᶠ u, g u
    rw [finsum_eq_sum _ hfin]
    have h1 : g ρ + g ρ' = ∑ u ∈ ({ρ, ρ'} : Finset ℂ), g u := by
      rw [Finset.sum_pair hρ_ne]
    rw [h1]
    have h2 : ∑ u ∈ ({ρ, ρ'} : Finset ℂ), g u =
        ∑ u ∈ ({ρ, ρ'} : Finset ℂ) ∩ hfin.toFinset, g u := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro u hu_mem hu_not
      have hu_notS : u ∉ hfin.toFinset := fun hh => hu_not (Finset.mem_inter.mpr ⟨hu_mem, hh⟩)
      rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hu_notS
      exact hu_notS
    rw [h2]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun u _ _ => hterm_nn u)
  have hne1 : c - ρ ≠ 0 := fun heq => by
    have hre := congrArg Complex.re heq; simp [c] at hre; linarith
  have hne2 : c - ρ' ≠ 0 := fun heq => by
    have hre := congrArg Complex.re heq; simp [c, ρ'] at hre; linarith
  have hpos1 : 0 < ‖c - ρ‖ := norm_pos_iff.mpr hne1
  have hpos2 : 0 < ‖c - ρ'‖ := norm_pos_iff.mpr hne2
  have hlog1_nn : 0 ≤ Real.log (R * ‖c - ρ‖⁻¹) := by
    rw [← div_eq_mul_inv]
    exact Real.log_nonneg ((one_le_div hpos1).mpr (by rw [norm_sub_rev]; exact hd1_lt.le))
  have hlog2_nn : 0 ≤ Real.log (R * ‖c - ρ'‖⁻¹) := by
    rw [← div_eq_mul_inv]
    exact Real.log_nonneg ((one_le_div hpos2).mpr (by rw [norm_sub_rev]; exact hd2_lt.le))
  have hd1 := hdiv_ge_one ρ hρ_mem hcomp_ρ
  have hd2 := hdiv_ge_one ρ' hρ'_mem hcomp_ρ'
  have ht1 : Real.log (R * ‖c - ρ‖⁻¹) ≤
      (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) ρ : ℝ) *
        Real.log (R * ‖c - ρ‖⁻¹) := by
    calc Real.log (R * ‖c - ρ‖⁻¹) = 1 * Real.log (R * ‖c - ρ‖⁻¹) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hd1 hlog1_nn
  have ht2 : Real.log (R * ‖c - ρ'‖⁻¹) ≤
      (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) ρ' : ℝ) *
        Real.log (R * ‖c - ρ'‖⁻¹) := by
    calc Real.log (R * ‖c - ρ'‖⁻¹) = 1 * Real.log (R * ‖c - ρ'‖⁻¹) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hd2 hlog2_nn
  have hlog_add : Real.log (R ^ 2 / P₀) ≤ Real.log (R * ‖c - ρ‖⁻¹) + Real.log (R * ‖c - ρ'‖⁻¹) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    have hprod_eq : (R * ‖c - ρ‖⁻¹) * (R * ‖c - ρ'‖⁻¹) = R ^ 2 / (‖ρ - c‖ * ‖ρ' - c‖) := by
      rw [norm_sub_rev c ρ, norm_sub_rev c ρ', div_eq_mul_inv, mul_inv]
      ring
    rw [hprod_eq]
    have hpos_prod : 0 < ‖ρ - c‖ * ‖ρ' - c‖ := by
      rw [norm_sub_rev ρ c, norm_sub_rev ρ' c]; exact mul_pos hpos1 hpos2
    exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity) hpos_prod hprod_le)
  linarith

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

private lemma jensen_disk_zero_free_c1 {t₀ R P₀ h M₁ M₂ M₃ M₄ M₅ M₆ M₇ zc : ℝ}
    (hP₀ : 0 < P₀) (hR_ge : 2 ≤ R) (hRt : R + 2 ≤ t₀) (ht_ge : 14 ≤ t₀)
    (hh_pos : 0 < h) (hhR : h ^ 2 + 1 < R ^ 2)
    (hP1 : 1 / 4 + h ^ 2 ≤ P₀) (hP2 : h ^ 2 * (h ^ 2 + 1) ≤ P₀ ^ 2)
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
    {ρ : ℂ} (hρ_gt : 1 / 2 < ρ.re) (hρ_lt : ρ.re < 1)
    (hρ_im : |ρ.im - t₀| ≤ h) :
    riemannZeta ρ ≠ 0 := by
  intro hρ0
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
  have hlb : Real.log (R ^ 2 / P₀) ≤
      Real.circleAverage (fun z ↦ Real.log ‖completedRiemannZeta z‖) c R -
        Real.log ‖completedRiemannZeta c‖ :=
    jensen_pair_lower_bound_c1 hP₀ hR_ge hRt' hh_pos hhR hP1 hP2 hρ_gt hρ_lt hρ_im hρ0 hc_ne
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
        rw [ae_iff]
        convert hmeas0 using 2
        ext θ; simp [and_assoc]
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
        -((circleReflC1 t₀ R θ).re - 1) / 2 * Real.log Real.pi := by
      simp only [c]; ring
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
  have hP_ub' : (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..(Real.pi), P θ ≤
      ((IubC1 R - 1 / 2) / 2) * (Real.log (t₀ / 2) - Real.log Real.pi) +
      ((1 / 8) + (3 / 4) * (R / 2) * (2 / Real.pi) + (3 / 2) * (R / 2) ^ 2 * (1 / 2) +
        (R / 2) ^ 3 * (4 / (3 * Real.pi))) / (6 * ((t₀ - R) / 2) ^ 2) +
      (1 / 4) * (Real.log (t₀ / 2) - (1 / 2) * Real.log ((t₀ / 2) ^ 2 - (R / 2) ^ 2)) +
      (IubC1 R + 1) / (4 * ((t₀ - R) / 2)) +
      (1 / 2) * Real.exp (-Real.pi * t₀) := hP_ub
  linarith only [hlb, hF_eq, hF_le, hP_ub', hbound]


private lemma c1_trig_2 :
    (-(4267 / 5000) : ℝ) ≤ Real.cos ((1013 / 20 : ℝ) * Real.log 2) ∧ Real.cos ((1013 / 20 : ℝ) * Real.log 2) ≤ -(8437 / 10000) ∧
    (-(327 / 625) : ℝ) ≤ Real.sin ((1013 / 20 : ℝ) * Real.log 2) ∧ Real.sin ((1013 / 20 : ℝ) * Real.log 2) ≤ -(261 / 500) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  let u := (1013 / 20 : ℝ) * Real.log 2 - (22 : ℝ) * Real.pi / 2
  have hshift : (1013 / 20 : ℝ) * Real.log 2 = (u + Real.pi) + (5 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1013 / 20 : ℝ) * Real.log 2) = -Real.cos u := by rw [hshift, cos_add_int_mul_two_pi, Real.cos_add_pi]
  have hsin_eq : Real.sin ((1013 / 20 : ℝ) * Real.log 2) = -Real.sin u := by rw [hshift, sin_add_int_mul_two_pi, Real.sin_add_pi]
  have hu_lo : (5503 / 10000 : ℝ) ≤ u := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hu_hi : u ≤ 344 / 625 := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 344 / 625) (umin := 5503 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith only [hu_lo])]; exact hu_lo)
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c1_trig_3 :
    (6159 / 10000 : ℝ) ≤ Real.cos ((1013 / 20 : ℝ) * Real.log 3) ∧ Real.cos ((1013 / 20 : ℝ) * Real.log 3) ≤ 6191 / 10000 ∧
    (-(7881 / 10000) : ℝ) ≤ Real.sin ((1013 / 20 : ℝ) * Real.log 3) ∧ Real.sin ((1013 / 20 : ℝ) * Real.log 3) ≤ -(767 / 1000) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  obtain ⟨hl3_lo, hl3_hi⟩ := log_3_bounds
  let u := (1013 / 20 : ℝ) * Real.log 3 - (35 : ℝ) * Real.pi / 2
  have hshift : (1013 / 20 : ℝ) * Real.log 3 = (u - Real.pi / 2) + (9 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1013 / 20 : ℝ) * Real.log 3) = Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  have hsin_eq : Real.sin ((1013 / 20 : ℝ) * Real.log 3) = -Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.sin_neg, Real.sin_pi_div_two_sub]
  have hu_lo : (6667 / 10000 : ℝ) ≤ u := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl3_lo, hl3_hi]
  have hu_hi : u ≤ 6673 / 10000 := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl3_lo, hl3_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 6673 / 10000) (umin := 6667 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith only [hu_lo])]; exact hu_lo)
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c1_trig_4 :
    (1131 / 2500 : ℝ) ≤ Real.cos ((1013 / 20 : ℝ) * Real.log 4) ∧ Real.cos ((1013 / 20 : ℝ) * Real.log 4) ≤ 4531 / 10000 ∧
    (8869 / 10000 : ℝ) ≤ Real.sin ((1013 / 20 : ℝ) * Real.log 4) ∧ Real.sin ((1013 / 20 : ℝ) * Real.log 4) ≤ 8921 / 10000 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  let u := (1013 / 20 : ℝ) * Real.log 4 - (45 : ℝ) * Real.pi / 2
  have hshift : (1013 / 20 : ℝ) * Real.log 4 = (u + Real.pi / 2) + (11 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1013 / 20 : ℝ) * Real.log 4) = -Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring, Real.cos_pi_div_two_sub, Real.sin_neg]
  have hsin_eq : Real.sin ((1013 / 20 : ℝ) * Real.log 4) = Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring, Real.sin_pi_div_two_sub, Real.cos_neg]
  have hu_lo : (-(4701 / 10000) : ℝ) ≤ u := by dsimp only [u]; rw [hl4]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hu_hi : u ≤ -(47 / 100) := by dsimp only [u]; rw [hl4]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 4701 / 10000) (umin := 47 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonpos (by linarith only [hu_hi])]; linarith only [hu_hi])
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c1_trig_5 :
    (1973 / 2000 : ℝ) ≤ Real.cos ((1013 / 20 : ℝ) * Real.log 5) ∧ Real.cos ((1013 / 20 : ℝ) * Real.log 5) ≤ 2467 / 2500 ∧
    (-(1631 / 10000) : ℝ) ≤ Real.sin ((1013 / 20 : ℝ) * Real.log 5) ∧ Real.sin ((1013 / 20 : ℝ) * Real.log 5) ≤ -(203 / 1250) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  obtain ⟨hl5_lo, hl5_hi⟩ := log_5_bounds
  let u := (1013 / 20 : ℝ) * Real.log 5 - (52 : ℝ) * Real.pi / 2
  have hshift : (1013 / 20 : ℝ) * Real.log 5 = u + (13 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1013 / 20 : ℝ) * Real.log 5) = Real.cos u := by rw [hshift, cos_add_int_mul_two_pi]
  have hsin_eq : Real.sin ((1013 / 20 : ℝ) * Real.log 5) = Real.sin u := by rw [hshift, sin_add_int_mul_two_pi]
  have hu_lo : (-(819 / 5000) : ℝ) ≤ u := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl5_lo, hl5_hi]
  have hu_hi : u ≤ -(102 / 625) := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl5_lo, hl5_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 819 / 5000) (umin := 102 / 625)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonpos (by linarith only [hu_hi])]; linarith only [hu_hi])
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c1_trig_6 :
    (-(1877 / 2000) : ℝ) ≤ Real.cos ((1013 / 20 : ℝ) * Real.log 6) ∧ Real.cos ((1013 / 20 : ℝ) * Real.log 6) ≤ -(4683 / 5000) ∧
    (3457 / 10000 : ℝ) ≤ Real.sin ((1013 / 20 : ℝ) * Real.log 6) ∧ Real.sin ((1013 / 20 : ℝ) * Real.log 6) ≤ 433 / 1250 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  obtain ⟨hl3_lo, hl3_hi⟩ := log_3_bounds
  have hl6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  let u := (1013 / 20 : ℝ) * Real.log 6 - (58 : ℝ) * Real.pi / 2
  have hshift : (1013 / 20 : ℝ) * Real.log 6 = (u + Real.pi) + (14 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1013 / 20 : ℝ) * Real.log 6) = -Real.cos u := by rw [hshift, cos_add_int_mul_two_pi, Real.cos_add_pi]
  have hsin_eq : Real.sin ((1013 / 20 : ℝ) * Real.log 6) = -Real.sin u := by rw [hshift, sin_add_int_mul_two_pi, Real.sin_add_pi]
  have hu_lo : (-(3537 / 10000) : ℝ) ≤ u := by dsimp only [u]; rw [hl6]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl3_lo, hl3_hi]
  have hu_hi : u ≤ -(3531 / 10000) := by dsimp only [u]; rw [hl6]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl3_lo, hl3_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 3537 / 10000) (umin := 3531 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonpos (by linarith only [hu_hi])]; linarith only [hu_hi])
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c1_trig_7 :
    (-(1947 / 5000) : ℝ) ≤ Real.cos ((1013 / 20 : ℝ) * Real.log 7) ∧ Real.cos ((1013 / 20 : ℝ) * Real.log 7) ≤ -(777 / 2000) ∧
    (-(9217 / 10000) : ℝ) ≤ Real.sin ((1013 / 20 : ℝ) * Real.log 7) ∧ Real.sin ((1013 / 20 : ℝ) * Real.log 7) ≤ -(9187 / 10000) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  obtain ⟨hl7_lo, hl7_hi⟩ := log_7_bounds
  let u := (1013 / 20 : ℝ) * Real.log 7 - (63 : ℝ) * Real.pi / 2
  have hshift : (1013 / 20 : ℝ) * Real.log 7 = (u - Real.pi / 2) + (16 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1013 / 20 : ℝ) * Real.log 7) = Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  have hsin_eq : Real.sin ((1013 / 20 : ℝ) * Real.log 7) = -Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.sin_neg, Real.sin_pi_div_two_sub]
  have hu_lo : (-(3999 / 10000) : ℝ) ≤ u := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl7_lo, hl7_hi]
  have hu_hi : u ≤ -(3993 / 10000) := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl7_lo, hl7_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 3999 / 10000) (umin := 3993 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonpos (by linarith only [hu_hi])]; linarith only [hu_hi])
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c1_trig_8 :
    (401 / 5000 : ℝ) ≤ Real.cos ((1013 / 20 : ℝ) * Real.log 8) ∧ Real.cos ((1013 / 20 : ℝ) * Real.log 8) ≤ 201 / 2500 ∧
    (-(623 / 625) : ℝ) ≤ Real.sin ((1013 / 20 : ℝ) * Real.log 8) ∧ Real.sin ((1013 / 20 : ℝ) * Real.log 8) ≤ -(9967 / 10000) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  have hl8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  let u := (1013 / 20 : ℝ) * Real.log 8 - (67 : ℝ) * Real.pi / 2
  have hshift : (1013 / 20 : ℝ) * Real.log 8 = (u - Real.pi / 2) + (17 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1013 / 20 : ℝ) * Real.log 8) = Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  have hsin_eq : Real.sin ((1013 / 20 : ℝ) * Real.log 8) = -Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.sin_neg, Real.sin_pi_div_two_sub]
  have hu_lo : (803 / 10000 : ℝ) ≤ u := by dsimp only [u]; rw [hl8]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hu_hi : u ≤ 201 / 2500 := by dsimp only [u]; rw [hl8]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 201 / 2500) (umin := 803 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith only [hu_lo])]; exact hu_lo)
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c1_trig_9 :
    (-(147 / 625) : ℝ) ≤ Real.cos ((1013 / 20 : ℝ) * Real.log 9) ∧ Real.cos ((1013 / 20 : ℝ) * Real.log 9) ≤ -(117 / 500) ∧
    (-(9723 / 10000) : ℝ) ≤ Real.sin ((1013 / 20 : ℝ) * Real.log 9) ∧ Real.sin ((1013 / 20 : ℝ) * Real.log 9) ≤ -(2429 / 2500) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  obtain ⟨hl3_lo, hl3_hi⟩ := log_3_bounds
  have hl9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  let u := (1013 / 20 : ℝ) * Real.log 9 - (71 : ℝ) * Real.pi / 2
  have hshift : (1013 / 20 : ℝ) * Real.log 9 = (u - Real.pi / 2) + (18 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1013 / 20 : ℝ) * Real.log 9) = Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  have hsin_eq : Real.sin ((1013 / 20 : ℝ) * Real.log 9) = -Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.sin_neg, Real.sin_pi_div_two_sub]
  have hu_lo : (-(1187 / 5000) : ℝ) ≤ u := by dsimp only [u]; rw [hl9]; linarith only [hpi_lo, hpi_hi, hl3_lo, hl3_hi]
  have hu_hi : u ≤ -(2363 / 10000) := by dsimp only [u]; rw [hl9]; linarith only [hpi_lo, hpi_hi, hl3_lo, hl3_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 1187 / 5000) (umin := 2363 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonpos (by linarith only [hu_hi])]; linarith only [hu_hi])
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c1_trig_10 :
    (-(1853 / 2000) : ℝ) ≤ Real.cos ((1013 / 20 : ℝ) * Real.log 10) ∧ Real.cos ((1013 / 20 : ℝ) * Real.log 10) ≤ -(4619 / 5000) ∧
    (-(3777 / 10000) : ℝ) ≤ Real.sin ((1013 / 20 : ℝ) * Real.log 10) ∧ Real.sin ((1013 / 20 : ℝ) * Real.log 10) ≤ -(3767 / 10000) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  obtain ⟨hl5_lo, hl5_hi⟩ := log_5_bounds
  have hl10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  let u := (1013 / 20 : ℝ) * Real.log 10 - (74 : ℝ) * Real.pi / 2
  have hshift : (1013 / 20 : ℝ) * Real.log 10 = (u + Real.pi) + (18 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1013 / 20 : ℝ) * Real.log 10) = -Real.cos u := by rw [hshift, cos_add_int_mul_two_pi, Real.cos_add_pi]
  have hsin_eq : Real.sin ((1013 / 20 : ℝ) * Real.log 10) = -Real.sin u := by rw [hshift, sin_add_int_mul_two_pi, Real.sin_add_pi]
  have hu_lo : (773 / 2000 : ℝ) ≤ u := by dsimp only [u]; rw [hl10]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl5_lo, hl5_hi]
  have hu_hi : u ≤ 242 / 625 := by dsimp only [u]; rw [hl10]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl5_lo, hl5_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 242 / 625) (umin := 773 / 2000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith only [hu_lo])]; exact hu_lo)
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c1_trig_11 :
    (-(301 / 625) : ℝ) ≤ Real.cos ((1013 / 20 : ℝ) * Real.log 11) ∧ Real.cos ((1013 / 20 : ℝ) * Real.log 11) ≤ -(4803 / 10000) ∧
    (544 / 625 : ℝ) ≤ Real.sin ((1013 / 20 : ℝ) * Real.log 11) ∧ Real.sin ((1013 / 20 : ℝ) * Real.log 11) ≤ 351 / 400 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  obtain ⟨hl11_lo, hl11_hi⟩ := log_11_bounds
  let u := (1013 / 20 : ℝ) * Real.log 11 - (77 : ℝ) * Real.pi / 2
  have hshift : (1013 / 20 : ℝ) * Real.log 11 = (u + Real.pi / 2) + (19 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1013 / 20 : ℝ) * Real.log 11) = -Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring, Real.cos_pi_div_two_sub, Real.sin_neg]
  have hsin_eq : Real.sin ((1013 / 20 : ℝ) * Real.log 11) = Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring, Real.sin_pi_div_two_sub, Real.cos_neg]
  have hu_lo : (5017 / 10000 : ℝ) ≤ u := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl11_lo, hl11_hi]
  have hu_hi : u ≤ 314 / 625 := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl11_lo, hl11_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 314 / 625) (umin := 5017 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith only [hu_lo])]; exact hu_lo)
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c1_trig_12 :
    (2451 / 2500 : ℝ) ≤ Real.cos ((1013 / 20 : ℝ) * Real.log 12) ∧ Real.cos ((1013 / 20 : ℝ) * Real.log 12) ≤ 613 / 625 ∧
    (1953 / 10000 : ℝ) ≤ Real.sin ((1013 / 20 : ℝ) * Real.log 12) ∧ Real.sin ((1013 / 20 : ℝ) * Real.log 12) ≤ 1961 / 10000 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  obtain ⟨hl3_lo, hl3_hi⟩ := log_3_bounds
  have hl12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = 2 ^ (2 : ℕ) * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  let u := (1013 / 20 : ℝ) * Real.log 12 - (80 : ℝ) * Real.pi / 2
  have hshift : (1013 / 20 : ℝ) * Real.log 12 = u + (20 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1013 / 20 : ℝ) * Real.log 12) = Real.cos u := by rw [hshift, cos_add_int_mul_two_pi]
  have hsin_eq : Real.sin ((1013 / 20 : ℝ) * Real.log 12) = Real.sin u := by rw [hshift, sin_add_int_mul_two_pi]
  have hu_lo : (983 / 5000 : ℝ) ≤ u := by dsimp only [u]; rw [hl12]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl3_lo, hl3_hi]
  have hu_hi : u ≤ 1973 / 10000 := by dsimp only [u]; rw [hl12]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl3_lo, hl3_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 1973 / 10000) (umin := 983 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith only [hu_lo])]; exact hu_lo)
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma norm_zeta_c1_ge : (107 / 125 : ℝ) ≤ ‖riemannZeta ⟨1, 1013 / 20⟩‖ := by
  let s : ℂ := ⟨1, 1013 / 20⟩
  have hs_pos : 0 < s.re := by simp [s]
  have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.im h; simp [s] at this
  have hEM := riemannZeta_eq_eulerMaclaurin4_from12 hs_pos hs1
  have htrig2 := c1_trig_2
  have htrig3 := c1_trig_3
  have htrig4 := c1_trig_4
  have htrig5 := c1_trig_5
  have htrig6 := c1_trig_6
  have htrig7 := c1_trig_7
  have htrig8 := c1_trig_8
  have htrig9 := c1_trig_9
  have htrig10 := c1_trig_10
  have htrig11 := c1_trig_11
  have htrig12 := c1_trig_12
  let w : ℂ := 12 / (s - 1) + 1 / 2 + s / 144
  have hw_re : w.re = (73 / 144 : ℝ) := by
    dsimp only [w, s]
    simp only [Complex.add_re, Complex.one_re, div_eq_mul_inv, Complex.mul_re,
      Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_im,
      Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  have hw_im : w.im = (334969 / 2917440 : ℝ) := by
    dsimp only [w, s]
    simp only [Complex.add_im, Complex.one_im, div_eq_mul_inv, Complex.mul_im,
      Complex.inv_im, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  let p12 : ℂ := 1 + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) + (4 : ℂ) ^ (-s) + (5 : ℂ) ^ (-s) + (6 : ℂ) ^ (-s) + (7 : ℂ) ^ (-s) + (8 : ℂ) ^ (-s) + (9 : ℂ) ^ (-s) + (10 : ℂ) ^ (-s) + (11 : ℂ) ^ (-s) + (12 : ℂ) ^ (-s) * w
  have hp12_re : (767 / 1000 : ℝ) ≤ p12.re := by
    have hre : p12.re = 1 + (1 / 2 : ℝ) * Real.cos ((1013 / 20 : ℝ) * Real.log 2) +
        (1 / 3 : ℝ) * Real.cos ((1013 / 20 : ℝ) * Real.log 3) +
        (1 / 4 : ℝ) * Real.cos ((1013 / 20 : ℝ) * Real.log 4) +
        (1 / 5 : ℝ) * Real.cos ((1013 / 20 : ℝ) * Real.log 5) +
        (1 / 6 : ℝ) * Real.cos ((1013 / 20 : ℝ) * Real.log 6) +
        (1 / 7 : ℝ) * Real.cos ((1013 / 20 : ℝ) * Real.log 7) +
        (1 / 8 : ℝ) * Real.cos ((1013 / 20 : ℝ) * Real.log 8) +
        (1 / 9 : ℝ) * Real.cos ((1013 / 20 : ℝ) * Real.log 9) +
        (1 / 10 : ℝ) * Real.cos ((1013 / 20 : ℝ) * Real.log 10) +
        (1 / 11 : ℝ) * Real.cos ((1013 / 20 : ℝ) * Real.log 11) +
        (1 / 12 : ℝ) * (Real.cos ((1013 / 20 : ℝ) * Real.log 12) * w.re + Real.sin ((1013 / 20 : ℝ) * Real.log 12) * w.im) := by
      dsimp only [p12]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re]
      have c2 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 2) s
      have c3 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 3) s
      have c4 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 4) s
      have c5 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 5) s
      have c6 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 6) s
      have c7 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 7) s
      have c8 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 8) s
      have c9 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 9) s
      have c10 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 10) s
      have c11 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 11) s
      have c12 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 12) s
      have s12 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 12) s
      simp only [s] at c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 s12
      have rp2 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
      have rp3 : (3 : ℝ) ^ (-(1 : ℝ)) = 1 / 3 := by rw [Real.rpow_neg_one]; norm_num
      have rp4 : (4 : ℝ) ^ (-(1 : ℝ)) = 1 / 4 := by rw [Real.rpow_neg_one]; norm_num
      have rp5 : (5 : ℝ) ^ (-(1 : ℝ)) = 1 / 5 := by rw [Real.rpow_neg_one]; norm_num
      have rp6 : (6 : ℝ) ^ (-(1 : ℝ)) = 1 / 6 := by rw [Real.rpow_neg_one]; norm_num
      have rp7 : (7 : ℝ) ^ (-(1 : ℝ)) = 1 / 7 := by rw [Real.rpow_neg_one]; norm_num
      have rp8 : (8 : ℝ) ^ (-(1 : ℝ)) = 1 / 8 := by rw [Real.rpow_neg_one]; norm_num
      have rp9 : (9 : ℝ) ^ (-(1 : ℝ)) = 1 / 9 := by rw [Real.rpow_neg_one]; norm_num
      have rp10 : (10 : ℝ) ^ (-(1 : ℝ)) = 1 / 10 := by rw [Real.rpow_neg_one]; norm_num
      have rp11 : (11 : ℝ) ^ (-(1 : ℝ)) = 1 / 11 := by rw [Real.rpow_neg_one]; norm_num
      have rp12 : (12 : ℝ) ^ (-(1 : ℝ)) = 1 / 12 := by rw [Real.rpow_neg_one]; norm_num
      rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, rp2] at c2
      rw [show ((3 : ℝ) : ℂ) = (3 : ℂ) by norm_num, rp3] at c3
      rw [show ((4 : ℝ) : ℂ) = (4 : ℂ) by norm_num, rp4] at c4
      rw [show ((5 : ℝ) : ℂ) = (5 : ℂ) by norm_num, rp5] at c5
      rw [show ((6 : ℝ) : ℂ) = (6 : ℂ) by norm_num, rp6] at c6
      rw [show ((7 : ℝ) : ℂ) = (7 : ℂ) by norm_num, rp7] at c7
      rw [show ((8 : ℝ) : ℂ) = (8 : ℂ) by norm_num, rp8] at c8
      rw [show ((9 : ℝ) : ℂ) = (9 : ℂ) by norm_num, rp9] at c9
      rw [show ((10 : ℝ) : ℂ) = (10 : ℂ) by norm_num, rp10] at c10
      rw [show ((11 : ℝ) : ℂ) = (11 : ℂ) by norm_num, rp11] at c11
      rw [show ((12 : ℝ) : ℂ) = (12 : ℂ) by norm_num, rp12] at c12 s12
      rw [c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, s12]; ring
    rw [hre, hw_re, hw_im]
    linarith only [htrig2.1, htrig2.2.1, htrig3.1, htrig3.2.1, htrig4.1, htrig4.2.1, htrig5.1, htrig5.2.1, htrig6.1, htrig6.2.1, htrig7.1, htrig7.2.1, htrig8.1, htrig8.2.1, htrig9.1, htrig9.2.1, htrig10.1, htrig10.2.1, htrig11.1, htrig11.2.1, htrig12.1, htrig12.2.1, htrig12.2.2.1, htrig12.2.2.2]
  have hp12_im : (591 / 1000 : ℝ) ≤ p12.im := by
    have him : p12.im = -((1 / 2 : ℝ) * Real.sin ((1013 / 20 : ℝ) * Real.log 2)) -
        (1 / 3 : ℝ) * Real.sin ((1013 / 20 : ℝ) * Real.log 3) -
        (1 / 4 : ℝ) * Real.sin ((1013 / 20 : ℝ) * Real.log 4) -
        (1 / 5 : ℝ) * Real.sin ((1013 / 20 : ℝ) * Real.log 5) -
        (1 / 6 : ℝ) * Real.sin ((1013 / 20 : ℝ) * Real.log 6) -
        (1 / 7 : ℝ) * Real.sin ((1013 / 20 : ℝ) * Real.log 7) -
        (1 / 8 : ℝ) * Real.sin ((1013 / 20 : ℝ) * Real.log 8) -
        (1 / 9 : ℝ) * Real.sin ((1013 / 20 : ℝ) * Real.log 9) -
        (1 / 10 : ℝ) * Real.sin ((1013 / 20 : ℝ) * Real.log 10) -
        (1 / 11 : ℝ) * Real.sin ((1013 / 20 : ℝ) * Real.log 11) +
        (1 / 12 : ℝ) * (Real.cos ((1013 / 20 : ℝ) * Real.log 12) * w.im - Real.sin ((1013 / 20 : ℝ) * Real.log 12) * w.re) := by
      dsimp only [p12]
      simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im]
      have s2 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 2) s
      have s3 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 3) s
      have s4 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 4) s
      have s5 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 5) s
      have s6 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 6) s
      have s7 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 7) s
      have s8 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 8) s
      have s9 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 9) s
      have s10 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 10) s
      have s11 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 11) s
      have s12 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 12) s
      have c12 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 12) s
      simp only [s] at s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 c12
      have rp2 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
      have rp3 : (3 : ℝ) ^ (-(1 : ℝ)) = 1 / 3 := by rw [Real.rpow_neg_one]; norm_num
      have rp4 : (4 : ℝ) ^ (-(1 : ℝ)) = 1 / 4 := by rw [Real.rpow_neg_one]; norm_num
      have rp5 : (5 : ℝ) ^ (-(1 : ℝ)) = 1 / 5 := by rw [Real.rpow_neg_one]; norm_num
      have rp6 : (6 : ℝ) ^ (-(1 : ℝ)) = 1 / 6 := by rw [Real.rpow_neg_one]; norm_num
      have rp7 : (7 : ℝ) ^ (-(1 : ℝ)) = 1 / 7 := by rw [Real.rpow_neg_one]; norm_num
      have rp8 : (8 : ℝ) ^ (-(1 : ℝ)) = 1 / 8 := by rw [Real.rpow_neg_one]; norm_num
      have rp9 : (9 : ℝ) ^ (-(1 : ℝ)) = 1 / 9 := by rw [Real.rpow_neg_one]; norm_num
      have rp10 : (10 : ℝ) ^ (-(1 : ℝ)) = 1 / 10 := by rw [Real.rpow_neg_one]; norm_num
      have rp11 : (11 : ℝ) ^ (-(1 : ℝ)) = 1 / 11 := by rw [Real.rpow_neg_one]; norm_num
      have rp12 : (12 : ℝ) ^ (-(1 : ℝ)) = 1 / 12 := by rw [Real.rpow_neg_one]; norm_num
      rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, rp2] at s2
      rw [show ((3 : ℝ) : ℂ) = (3 : ℂ) by norm_num, rp3] at s3
      rw [show ((4 : ℝ) : ℂ) = (4 : ℂ) by norm_num, rp4] at s4
      rw [show ((5 : ℝ) : ℂ) = (5 : ℂ) by norm_num, rp5] at s5
      rw [show ((6 : ℝ) : ℂ) = (6 : ℂ) by norm_num, rp6] at s6
      rw [show ((7 : ℝ) : ℂ) = (7 : ℂ) by norm_num, rp7] at s7
      rw [show ((8 : ℝ) : ℂ) = (8 : ℂ) by norm_num, rp8] at s8
      rw [show ((9 : ℝ) : ℂ) = (9 : ℂ) by norm_num, rp9] at s9
      rw [show ((10 : ℝ) : ℂ) = (10 : ℂ) by norm_num, rp10] at s10
      rw [show ((11 : ℝ) : ℂ) = (11 : ℂ) by norm_num, rp11] at s11
      rw [show ((12 : ℝ) : ℂ) = (12 : ℂ) by norm_num, rp12] at c12 s12
      rw [s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, c12]; ring
    rw [him, hw_re, hw_im]
    linarith only [htrig2.2.2.1, htrig2.2.2.2, htrig3.2.2.1, htrig3.2.2.2, htrig4.2.2.1, htrig4.2.2.2, htrig5.2.2.1, htrig5.2.2.2, htrig6.2.2.1, htrig6.2.2.2, htrig7.2.2.1, htrig7.2.2.2, htrig8.2.2.1, htrig8.2.2.2, htrig9.2.2.1, htrig9.2.2.2, htrig10.2.2.1, htrig10.2.2.2, htrig11.2.2.1, htrig11.2.2.2, htrig12.2.2.1, htrig12.2.2.2, htrig12.1, htrig12.2.1]
  have hp12_norm : (121 / 125 : ℝ) ≤ ‖p12‖ := by
    have hsq : (121 / 125 : ℝ) ^ 2 ≤ ‖p12‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith only [hp12_re, hp12_im]
    nlinarith only [hsq, norm_nonneg p12]
  have hrem : ‖(s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail12 s‖ ≤ 14 / 125 := by
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have hc12 := norm_cTerm4Tail12_le hs_pos
    have h12pow : (12 : ℝ) ^ (-(s.re + 3)) = 1 / 20736 := by
      rw [show -(s.re + 3 : ℝ) = ((-4 : ℤ) : ℝ) by simp [s]; norm_num, Real.rpow_intCast]
      norm_num
    rw [h12pow] at hc12
    have hn0 : ‖s‖ ≤ 507 / 10 := by
      have hsq : ‖s‖ ^ 2 ≤ (507 / 10 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; norm_num
      nlinarith only [hsq, norm_nonneg s]
    have hn1 : ‖s + 1‖ ≤ 507 / 10 := by
      have hsq : ‖s + 1‖ ^ 2 ≤ (507 / 10 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; norm_num
      nlinarith only [hsq, norm_nonneg (s + 1)]
    have hn2 : ‖s + 2‖ ≤ 254 / 5 := by
      have hsq : ‖s + 2‖ ^ 2 ≤ (254 / 5 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; norm_num
      nlinarith only [hsq, norm_nonneg (s + 2)]
    have hn3 : ‖s + 3‖ ≤ 509 / 10 := by
      have hsq : ‖s + 3‖ ^ 2 ≤ (509 / 10 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; norm_num
      nlinarith only [hsq, norm_nonneg (s + 3)]
    have hprod : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤ (507 / 10) * (507 / 10) * (254 / 5) * (509 / 10) := by
      have p01 := mul_le_mul hn0 hn1 (norm_nonneg _) (by norm_num)
      have p23 := mul_le_mul hn2 hn3 (norm_nonneg _) (by norm_num)
      have hp := mul_le_mul p01 p23 (by positivity) (by positivity)
      linarith only [hp]
    have hc12' : ‖cTerm4Tail12 s‖ ≤ (1 / 120) * (1 / 20736) := by
      have hre : 30 * (s.re + 3) = 120 := by simp [s]; norm_num
      rw [hre] at hc12
      exact hc12
    have hmul := mul_le_mul (div_le_div_of_nonneg_right hprod (by norm_num : (0 : ℝ) ≤ 24))
      hc12' (norm_nonneg _) (by positivity)
    linarith only [hmul]
  have htri := norm_sub_norm_le p12 ((s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail12 s)
  change (107 / 125 : ℝ) ≤ ‖riemannZeta s‖
  rw [hEM]
  change (107 / 125 : ℝ) ≤ ‖p12 - (s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail12 s‖
  linarith only [hp12_norm, hrem, htri]

private lemma disk1_hbound :
    ((IubC1 (19 / 5) - 1 / 2) / 2) * (Real.log (1013 / 20 / 2) - Real.log Real.pi) +
    ((1 / 8) + (3 / 4) * ((19 / 5 : ℝ) / 2) * (2 / Real.pi) +
      (3 / 2) * ((19 / 5 : ℝ) / 2) ^ 2 * (1 / 2) +
      ((19 / 5 : ℝ) / 2) ^ 3 * (4 / (3 * Real.pi))) / (6 * ((1013 / 20 - 19 / 5 : ℝ) / 2) ^ 2) +
    (1 / 4) * (Real.log (1013 / 20 / 2) - (1 / 2) * Real.log ((1013 / 20 / 2 : ℝ) ^ 2 - ((19 / 5 : ℝ) / 2) ^ 2)) +
    (IubC1 (19 / 5) + 1) / (4 * ((1013 / 20 - 19 / 5 : ℝ) / 2)) +
    (1 / 2) * Real.exp (-Real.pi * (1013 / 20)) +
    ((1 / 4) * Real.log (113 / 100) + (1 / 8) * Real.log (139 / 100) +
      (1 / 8) * Real.log (88 / 25) + (1 / 16) * Real.log (139 / 20) +
      (1 / 16) * Real.log (299 / 50) + (1 / 8) * Real.log (237 / 100) +
      (1 / 4) * Real.log (33 / 25)) -
    Real.log (107 / 125) < Real.log ((19 / 5 : ℝ) ^ 2 / (97 / 125)) := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hinv_pi_lo : (10000 / 31416 : ℝ) < 1 / Real.pi := by
    have h1 : (10000 / 31416 : ℝ) = 1 / (31416 / 10000) := by norm_num
    rw [h1]; exact one_div_lt_one_div_of_lt Real.pi_pos hpi_hi
  have hinv_pi_hi : 1 / Real.pi < 10000 / 31415 := by
    have h1 : (10000 / 31415 : ℝ) = 1 / (31415 / 10000) := by norm_num
    rw [h1]; exact one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 31415 / 10000) hpi_lo
  have hIub_hi : IubC1 (19 / 5) < 2441 / 1000 := by
    dsimp only [IubC1]
    have hc : (2 * (19 / 5 : ℝ) + 1 / (4 * (19 / 5 : ℝ)) + 1 / (32 * (19 / 5 : ℝ) ^ 3)) = 8413369 / 1097440 := by norm_num
    have hdiv : (8413369 / 1097440 : ℝ) / Real.pi = (8413369 / 1097440 : ℝ) * (1 / Real.pi) := by ring
    rw [hc, hdiv]
    linarith only [hinv_pi_hi]
  have hIub_lo : (1 / 2 : ℝ) < IubC1 (19 / 5) := by
    dsimp only [IubC1]
    have hc : (2 * (19 / 5 : ℝ) + 1 / (4 * (19 / 5 : ℝ)) + 1 / (32 * (19 / 5 : ℝ) ^ 3)) = 8413369 / 1097440 := by norm_num
    have hdiv : (8413369 / 1097440 : ℝ) / Real.pi = (8413369 / 1097440 : ℝ) * (1 / Real.pi) := by ring
    rw [hc, hdiv]
    linarith only [hinv_pi_lo]
  have hlpi : (143 / 125 : ℝ) < Real.log Real.pi := by
    have h1 : (143 / 125 : ℝ) < Real.log (31415 / 10000) :=
      lt_log_of_exp_div_lt (k := 2) (r := 443 / 250) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
    exact h1.trans (Real.log_lt_log (by norm_num) hpi_lo)
  have hlt0 : Real.log (1013 / 20 / 2 : ℝ) < 3233 / 1000 := by
    rw [show (1013 / 20 / 2 : ℝ) = 1013 / 40 by norm_num]
    exact log_lt_of_exp_div_gt (k := 3) (r := 2937 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hldiff : (807 / 125 : ℝ) < Real.log ((1013 / 20 / 2 : ℝ) ^ 2 - ((19 / 5 : ℝ) / 2) ^ 2) := by
    rw [show (1013 / 20 / 2 : ℝ) ^ 2 - ((19 / 5 : ℝ) / 2) ^ 2 = 1020393 / 1600 by norm_num]
    exact lt_log_of_exp_div_lt (k := 7) (r := 25153 / 10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hlM1 : Real.log (113 / 100 : ℝ) < 31 / 250 :=
    log_lt_of_exp_div_gt (k := 1) (r := 283 / 250) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM2 : Real.log (139 / 100 : ℝ) < 331 / 1000 :=
    log_lt_of_exp_div_gt (k := 1) (r := 174 / 125) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM3 : Real.log (88 / 25 : ℝ) < 63 / 50 :=
    log_lt_of_exp_div_gt (k := 1) (r := 3523 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM4 : Real.log (139 / 20 : ℝ) < 97 / 50 :=
    log_lt_of_exp_div_gt (k := 2) (r := 2637 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM5 : Real.log (299 / 50 : ℝ) < 179 / 100 :=
    log_lt_of_exp_div_gt (k := 2) (r := 2447 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM6 : Real.log (237 / 100 : ℝ) < 108 / 125 :=
    log_lt_of_exp_div_gt (k := 1) (r := 593 / 250) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM7 : Real.log (33 / 25 : ℝ) < 279 / 1000 :=
    log_lt_of_exp_div_gt (k := 1) (r := 1321 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlzc : (-(157 / 1000) : ℝ) < Real.log (107 / 125) := by
    have hinv : Real.log (125 / 107 : ℝ) < 157 / 1000 :=
      log_lt_of_exp_div_gt (k := 1) (r := 1169 / 1000) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
    have heq : Real.log (107 / 125 : ℝ) = -Real.log (125 / 107 : ℝ) := by
      rw [show (107 / 125 : ℝ) = (125 / 107 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith only [hinv, heq]
  have hlr : (1461 / 500 : ℝ) < Real.log ((19 / 5 : ℝ) ^ 2 / (97 / 125)) := by
    rw [show (19 / 5 : ℝ) ^ 2 / (97 / 125) = 1805 / 97 by norm_num]
    exact lt_log_of_exp_div_lt (k := 3) (r := 2649 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hexp : Real.exp (-Real.pi * (1013 / 20)) < 1 / 1000 := by
    rw [show -Real.pi * (1013 / 20) = -(Real.pi * (1013 / 20)) by ring, Real.exp_neg,
      inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have h1 : (1000 : ℝ) < Real.exp 10 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 9
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have h2 : Real.exp 10 < Real.exp (Real.pi * (1013 / 20)) := Real.exp_lt_exp.mpr (by linarith only [hpi_lo])
    norm_num
    linarith only [h1, h2]
  have hlog_sub_pos : 0 < Real.log (1013 / 20 / 2 : ℝ) - Real.log Real.pi := by
    have hlt : Real.pi < (1013 / 20 / 2 : ℝ) := by linarith only [hpi_hi]
    linarith [Real.log_lt_log Real.pi_pos hlt]
  have hmain : ((IubC1 (19 / 5) - 1 / 2) / 2) * (Real.log (1013 / 20 / 2 : ℝ) - Real.log Real.pi) <
      ((2441 / 1000 - 1 / 2) / 2) * (3233 / 1000 - 143 / 125) :=
    mul_lt_mul'' (by linarith only [hIub_hi]) (by linarith only [hlt0, hlpi])
      (by linarith only [hIub_lo]) hlog_sub_pos.le
  have hd2 : (2 : ℝ) / Real.pi = 2 * (1 / Real.pi) := by ring
  have hd3 : (4 : ℝ) / (3 * Real.pi) = (4 / 3 : ℝ) * (1 / Real.pi) := by ring
  have ht1 : ((1 / 8) + (3 / 4) * ((19 / 5 : ℝ) / 2) * (2 / Real.pi) +
      (3 / 2) * ((19 / 5 : ℝ) / 2) ^ 2 * (1 / 2) +
      ((19 / 5 : ℝ) / 2) ^ 3 * (4 / (3 * Real.pi))) / (6 * ((1013 / 20 - 19 / 5 : ℝ) / 2) ^ 2) < 3 / 1000 := by
    rw [div_lt_iff₀ (by norm_num), hd2, hd3]
    linarith only [hinv_pi_hi]
  have ht2 : (IubC1 (19 / 5) + 1) / (4 * ((1013 / 20 - 19 / 5 : ℝ) / 2)) < 37 / 1000 := by
    rw [div_lt_iff₀ (by norm_num)]
    linarith only [hIub_hi]
  linarith only [hmain, ht1, ht2, hlt0, hldiff, hlM1, hlM2, hlM3, hlM4, hlM5, hlM6, hlM7, hlzc, hlr, hexp]

private lemma disk1_cm_norm (θ : ℝ) :
    ‖circleReflC1 (1013 / 20) (19 / 5) θ‖ ≤ 547 / 10 ∧
    ‖circleReflC1 (1013 / 20) (19 / 5) θ + 1‖ ≤ 274 / 5 ∧
    ‖circleReflC1 (1013 / 20) (19 / 5) θ + 2‖ ≤ 549 / 10 ∧
    ‖circleReflC1 (1013 / 20) (19 / 5) θ + 3‖ ≤ 551 / 10 ∧
    (937 / 20 : ℝ) ≤ (circleReflC1 (1013 / 20) (19 / 5) θ).im := by
  set z := circleReflC1 (1013 / 20) (19 / 5) θ
  have hzre_lo : (1 / 2 : ℝ) ≤ z.re := by
    simp only [z, circleReflC1]; linarith [abs_nonneg (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)]
  have hzre_hi : z.re ≤ 24 / 5 := by
    simp only [z, circleReflC1]
    have htri : |1 / 2 + (19 / 5 : ℝ) * Real.cos θ| ≤ 1 / 2 + (19 / 5 : ℝ) := by
      have h1 : |1 / 2 + (19 / 5 : ℝ) * Real.cos θ| ≤ |1 / 2| + |(19 / 5 : ℝ) * Real.cos θ| := abs_add_le _ _
      have habs_half : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [habs_half, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 19 / 5)] at h1
      nlinarith [Real.abs_cos_le_one θ]
    linarith
  have hzim_hi : z.im ≤ 1089 / 20 := by
    simp only [z, circleReflC1]; nlinarith [Real.sin_le_one θ]
  have hzim_lo : (937 / 20 : ℝ) ≤ z.im := by
    simp only [z, circleReflC1]; nlinarith [Real.neg_one_le_sin θ]
  refine ⟨?_, ?_, ?_, ?_, hzim_lo⟩
  · have : ‖z‖ ^ 2 ≤ (547 / 10 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
    nlinarith [norm_nonneg z]
  · have : ‖z + 1‖ ^ 2 ≤ (274 / 5 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    nlinarith [norm_nonneg (z + 1)]
  · have : ‖z + 2‖ ^ 2 ≤ (549 / 10 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    nlinarith [norm_nonneg (z + 2)]
  · have : ‖z + 3‖ ^ 2 ≤ (551 / 10 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    nlinarith [norm_nonneg (z + 3)]

private lemma disk1_band1 : ∀ θ ∈ Icc (-Real.pi / 4) (Real.pi / 4),
    ‖riemannZeta (circleReflC1 (1013 / 20) (19 / 5) θ)‖ ≤ 113 / 100 := by
  intro θ hθ
  have hre : (18 / 5 : ℝ) ≤ (circleReflC1 (1013 / 20) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos (Real.pi / 4) ≤ Real.cos θ := by
      rw [← Real.cos_abs θ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩)
    have habs := le_abs_self (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_pi_div_four_gt]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk1_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 18 / 5) (t_lo := 937 / 20) (S0 := 547 / 10)
    (S1 := 274 / 5) (S2 := 549 / 10) (S3 := 551 / 10)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 18 / 5) (r := 83 / 1000) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 18 / 5) (r := 1 / 50) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 18 / 5) (r := 7 / 1000) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 18 / 5) (r := 1 / 250) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 18 / 5) (r := 1 / 500) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 18 / 5) (r := 1 / 1000) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 18 / 5) (r := 1 / 1000) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8s : (8 : ℝ) ^ (-(((18 / 5 : ℝ)) + 3)) = (8 : ℝ) ^ (-(18 / 5 : ℝ)) / 512 := by
    rw [show -(((18 / 5 : ℝ)) + 3) = -(18 / 5 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  linarith only [h, h2, h3, h4, h5, h6, h7, h8]

private lemma disk1_band2 : ∀ θ ∈ Icc (-3 * Real.pi / 8) (3 * Real.pi / 8),
    Real.pi / 4 ≤ |θ| → ‖riemannZeta (circleReflC1 (1013 / 20) (19 / 5) θ)‖ ≤ 139 / 100 := by
  intro θ hθ _
  have hre : (12 / 5 : ℝ) ≤ (circleReflC1 (1013 / 20) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos (3 * Real.pi / 8) ≤ Real.cos θ := by
      rw [← Real.cos_abs θ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩)
    have habs := le_abs_self (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_three_pi_div_eight_ge]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk1_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 12 / 5) (t_lo := 937 / 20) (S0 := 547 / 10)
    (S1 := 274 / 5) (S2 := 549 / 10) (S3 := 551 / 10)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 12 / 5) (r := 19 / 100) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 12 / 5) (r := 9 / 125) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 12 / 5) (r := 9 / 250) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 12 / 5) (r := 11 / 500) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 12 / 5) (r := 7 / 500) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 12 / 5) (r := 1 / 100) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 12 / 5) (r := 7 / 1000) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8s : (8 : ℝ) ^ (-(((12 / 5 : ℝ)) + 3)) = (8 : ℝ) ^ (-(12 / 5 : ℝ)) / 512 := by
    rw [show -(((12 / 5 : ℝ)) + 3) = -(12 / 5 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  linarith only [h, h2, h3, h4, h5, h6, h7, h8]

private lemma disk1_band3 : ∀ θ ∈ Icc (-Real.pi / 2) (Real.pi / 2),
    3 * Real.pi / 8 ≤ |θ| → ‖riemannZeta (circleReflC1 (1013 / 20) (19 / 5) θ)‖ ≤ 88 / 25 := by
  intro θ hθ _
  have hre : (1 : ℝ) ≤ (circleReflC1 (1013 / 20) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
    have habs := le_abs_self (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk1_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 1) (t_lo := 937 / 20) (S0 := 547 / 10)
    (S1 := 274 / 5) (S2 := 549 / 10) (S3 := 551 / 10)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  have h3 : (3 : ℝ) ^ (-(1 : ℝ)) = 1 / 3 := by rw [Real.rpow_neg_one]; norm_num
  have h4 : (4 : ℝ) ^ (-(1 : ℝ)) = 1 / 4 := by rw [Real.rpow_neg_one]; norm_num
  have h5 : (5 : ℝ) ^ (-(1 : ℝ)) = 1 / 5 := by rw [Real.rpow_neg_one]; norm_num
  have h6 : (6 : ℝ) ^ (-(1 : ℝ)) = 1 / 6 := by rw [Real.rpow_neg_one]; norm_num
  have h7 : (7 : ℝ) ^ (-(1 : ℝ)) = 1 / 7 := by rw [Real.rpow_neg_one]; norm_num
  have h8 : (8 : ℝ) ^ (-(1 : ℝ)) = 1 / 8 := by rw [Real.rpow_neg_one]; norm_num
  have h8s : (8 : ℝ) ^ (-(((1 : ℝ)) + 3)) = (8 : ℝ) ^ (-(1 : ℝ)) / 512 := by
    rw [show -(((1 : ℝ)) + 3) = -(1 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  rw [h2, h3, h4, h5, h6, h7, h8] at h
  linarith only [h]

private lemma disk1_band4 : ∀ θ ∈ Icc (-9 * Real.pi / 16) (9 * Real.pi / 16),
    Real.pi / 2 ≤ |θ| → ‖riemannZeta (circleReflC1 (1013 / 20) (19 / 5) θ)‖ ≤ 139 / 20 := by
  intro θ _ _
  have hre : (1 / 2 : ℝ) ≤ (circleReflC1 (1013 / 20) (19 / 5) θ).re := by
    simp only [circleReflC1]
    linarith [abs_nonneg (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk1_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 1 / 2) (t_lo := 937 / 20) (S0 := 547 / 10)
    (S1 := 274 / 5) (S2 := 549 / 10) (S3 := 551 / 10)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 1 / 2) (r := 177 / 250) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 1 / 2) (r := 289 / 500) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    have := rpow_neg_half_bounds (n := 4) (lo := 1 / 2) (hi := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 1 / 2) (r := 56 / 125) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 1 / 2) (r := 409 / 1000) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 1 / 2) (r := 189 / 500) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 1 / 2) (r := 177 / 500) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8s : (8 : ℝ) ^ (-(((1 / 2 : ℝ)) + 3)) = (8 : ℝ) ^ (-(1 / 2 : ℝ)) / 512 := by
    rw [show -(((1 / 2 : ℝ)) + 3) = -(1 / 2 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  rw [h4] at h
  linarith only [h, h2, h3, h5, h6, h7, h8]

private lemma disk1_band5 : ∀ θ ∈ Icc (-5 * Real.pi / 8) (5 * Real.pi / 8),
    9 * Real.pi / 16 ≤ |θ| → ‖riemannZeta (circleReflC1 (1013 / 20) (19 / 5) θ)‖ ≤ 299 / 50 := by
  intro θ hθ hlo
  have hre : (3 / 5 : ℝ) ≤ (circleReflC1 (1013 / 20) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos θ ≤ -Real.cos (7 * Real.pi / 16) := by
      rw [← Real.cos_abs θ, ← Real.cos_pi_sub (7 * Real.pi / 16)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩)
        (by linarith [hlo])
    have habs := neg_le_abs (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_seven_pi_div_sixteen_ge]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk1_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 3 / 5) (t_lo := 937 / 20) (S0 := 547 / 10)
    (S1 := 274 / 5) (S2 := 549 / 10) (S3 := 551 / 10)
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
  have h8s : (8 : ℝ) ^ (-(((3 / 5 : ℝ)) + 3)) = (8 : ℝ) ^ (-(3 / 5 : ℝ)) / 512 := by
    rw [show -(((3 / 5 : ℝ)) + 3) = -(3 / 5 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  linarith only [h, h2, h3, h4, h5, h6, h7, h8]

private lemma disk1_band6 : ∀ θ ∈ Icc (-3 * Real.pi / 4) (3 * Real.pi / 4),
    5 * Real.pi / 8 ≤ |θ| → ‖riemannZeta (circleReflC1 (1013 / 20) (19 / 5) θ)‖ ≤ 237 / 100 := by
  intro θ hθ hlo
  have hre : (7 / 5 : ℝ) ≤ (circleReflC1 (1013 / 20) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos θ ≤ -Real.cos (3 * Real.pi / 8) := by
      rw [← Real.cos_abs θ, ← Real.cos_pi_sub (3 * Real.pi / 8)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩)
        (by linarith [hlo])
    have habs := neg_le_abs (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_three_pi_div_eight_ge]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk1_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 7 / 5) (t_lo := 937 / 20) (S0 := 547 / 10)
    (S1 := 274 / 5) (S2 := 549 / 10) (S3 := 551 / 10)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 7 / 5) (r := 379 / 1000) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 7 / 5) (r := 43 / 200) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 7 / 5) (r := 18 / 125) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 7 / 5) (r := 53 / 500) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 7 / 5) (r := 41 / 500) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 7 / 5) (r := 33 / 500) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 7 / 5) (r := 11 / 200) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8s : (8 : ℝ) ^ (-(((7 / 5 : ℝ)) + 3)) = (8 : ℝ) ^ (-(7 / 5 : ℝ)) / 512 := by
    rw [show -(((7 / 5 : ℝ)) + 3) = -(7 / 5 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  linarith only [h, h2, h3, h4, h5, h6, h7, h8]

private lemma disk1_band7 : ∀ θ ∈ Icc (-Real.pi) Real.pi,
    3 * Real.pi / 4 ≤ |θ| → ‖riemannZeta (circleReflC1 (1013 / 20) (19 / 5) θ)‖ ≤ 33 / 25 := by
  intro θ hθ hlo
  have hre : (13 / 5 : ℝ) ≤ (circleReflC1 (1013 / 20) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos θ ≤ -Real.cos (Real.pi / 4) := by
      rw [← Real.cos_abs θ, ← Real.cos_pi_sub (Real.pi / 4)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩)
        (by linarith [hlo])
    have habs := neg_le_abs (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_pi_div_four_gt]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk1_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 13 / 5) (t_lo := 937 / 20) (S0 := 547 / 10)
    (S1 := 274 / 5) (S2 := 549 / 10) (S3 := 551 / 10)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 13 / 5) (r := 33 / 200) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 13 / 5) (r := 29 / 500) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 13 / 5) (r := 7 / 250) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 13 / 5) (r := 2 / 125) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 13 / 5) (r := 1 / 100) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 13 / 5) (r := 7 / 1000) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 13 / 5) (r := 1 / 200) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8s : (8 : ℝ) ^ (-(((13 / 5 : ℝ)) + 3)) = (8 : ℝ) ^ (-(13 / 5 : ℝ)) / 512 := by
    rw [show -(((13 / 5 : ℝ)) + 3) = -(13 / 5 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  linarith only [h, h2, h3, h4, h5, h6, h7, h8]

private lemma disk1_zero_free {ρ : ℂ} (hρ_gt : 1 / 2 < ρ.re) (hρ_lt : ρ.re < 1)
    (him_gt : 50 < ρ.im) (him_le : ρ.im ≤ 5129 / 100) : riemannZeta ρ ≠ 0 := by
  have him_abs : |ρ.im - (1013 / 20)| ≤ 13 / 20 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact jensen_disk_zero_free_c1 (t₀ := 1013 / 20) (R := 19 / 5) (P₀ := 97 / 125) (h := 13 / 20)
    (M₁ := 113 / 100) (M₂ := 139 / 100) (M₃ := 88 / 25) (M₄ := 139 / 20)
    (M₅ := 299 / 50) (M₆ := 237 / 100) (M₇ := 33 / 25) (zc := 107 / 125)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_zeta_c1_ge disk1_band1 disk1_band2 disk1_band3 disk1_band4
    disk1_band5 disk1_band6 disk1_band7 disk1_hbound hρ_gt hρ_lt him_abs


private lemma c2_trig_2 :
    (-(501 / 10000) : ℝ) ≤ Real.cos ((1041 / 20 : ℝ) * Real.log 2) ∧ Real.cos ((1041 / 20 : ℝ) * Real.log 2) ≤ -(249 / 5000) ∧
    (-(2497 / 2500) : ℝ) ≤ Real.sin ((1041 / 20 : ℝ) * Real.log 2) ∧ Real.sin ((1041 / 20 : ℝ) * Real.log 2) ≤ -(9987 / 10000) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  let u := (1041 / 20 : ℝ) * Real.log 2 - (23 : ℝ) * Real.pi / 2
  have hshift : (1041 / 20 : ℝ) * Real.log 2 = (u - Real.pi / 2) + (6 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1041 / 20 : ℝ) * Real.log 2) = Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  have hsin_eq : Real.sin ((1041 / 20 : ℝ) * Real.log 2) = -Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.sin_neg, Real.sin_pi_div_two_sub]
  have hu_lo : (-(501 / 10000) : ℝ) ≤ u := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hu_hi : u ≤ -(499 / 10000) := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 501 / 10000) (umin := 499 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonpos (by linarith only [hu_hi])]; linarith only [hu_hi])
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c2_trig_3 :
    (7901 / 10000 : ℝ) ≤ Real.cos ((1041 / 20 : ℝ) * Real.log 3) ∧ Real.cos ((1041 / 20 : ℝ) * Real.log 3) ≤ 2019 / 2500 ∧
    (369 / 625 : ℝ) ≤ Real.sin ((1041 / 20 : ℝ) * Real.log 3) ∧ Real.sin ((1041 / 20 : ℝ) * Real.log 3) ≤ 5931 / 10000 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  obtain ⟨hl3_lo, hl3_hi⟩ := log_3_bounds
  let u := (1041 / 20 : ℝ) * Real.log 3 - (36 : ℝ) * Real.pi / 2
  have hshift : (1041 / 20 : ℝ) * Real.log 3 = u + (9 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1041 / 20 : ℝ) * Real.log 3) = Real.cos u := by rw [hshift, cos_add_int_mul_two_pi]
  have hsin_eq : Real.sin ((1041 / 20 : ℝ) * Real.log 3) = Real.sin u := by rw [hshift, sin_add_int_mul_two_pi]
  have hu_lo : (6339 / 10000 : ℝ) ≤ u := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl3_lo, hl3_hi]
  have hu_hi : u ≤ 3173 / 5000 := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl3_lo, hl3_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 3173 / 5000) (umin := 6339 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith only [hu_lo])]; exact hu_lo)
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c2_trig_4 :
    (-(9951 / 10000) : ℝ) ≤ Real.cos ((1041 / 20 : ℝ) * Real.log 4) ∧ Real.cos ((1041 / 20 : ℝ) * Real.log 4) ≤ -(9949 / 10000) ∧
    (997 / 10000 : ℝ) ≤ Real.sin ((1041 / 20 : ℝ) * Real.log 4) ∧ Real.sin ((1041 / 20 : ℝ) * Real.log 4) ≤ 1 / 10 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  let u := (1041 / 20 : ℝ) * Real.log 4 - (46 : ℝ) * Real.pi / 2
  have hshift : (1041 / 20 : ℝ) * Real.log 4 = (u + Real.pi) + (11 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1041 / 20 : ℝ) * Real.log 4) = -Real.cos u := by rw [hshift, cos_add_int_mul_two_pi, Real.cos_add_pi]
  have hsin_eq : Real.sin ((1041 / 20 : ℝ) * Real.log 4) = -Real.sin u := by rw [hshift, sin_add_int_mul_two_pi, Real.sin_add_pi]
  have hu_lo : (-(1001 / 10000) : ℝ) ≤ u := by dsimp only [u]; rw [hl4]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hu_hi : u ≤ -(999 / 10000) := by dsimp only [u]; rw [hl4]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 1001 / 10000) (umin := 999 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonpos (by linarith only [hu_hi])]; linarith only [hu_hi])
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c2_trig_5 :
    (-(4963 / 10000) : ℝ) ≤ Real.cos ((1041 / 20 : ℝ) * Real.log 5) ∧ Real.cos ((1041 / 20 : ℝ) * Real.log 5) ≤ -(4949 / 10000) ∧
    (4307 / 5000 : ℝ) ≤ Real.sin ((1041 / 20 : ℝ) * Real.log 5) ∧ Real.sin ((1041 / 20 : ℝ) * Real.log 5) ≤ 4347 / 5000 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  obtain ⟨hl5_lo, hl5_hi⟩ := log_5_bounds
  let u := (1041 / 20 : ℝ) * Real.log 5 - (53 : ℝ) * Real.pi / 2
  have hshift : (1041 / 20 : ℝ) * Real.log 5 = (u + Real.pi / 2) + (13 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1041 / 20 : ℝ) * Real.log 5) = -Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring, Real.cos_pi_div_two_sub, Real.sin_neg]
  have hsin_eq : Real.sin ((1041 / 20 : ℝ) * Real.log 5) = Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring, Real.sin_pi_div_two_sub, Real.cos_neg]
  have hu_lo : (2593 / 5000 : ℝ) ≤ u := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl5_lo, hl5_hi]
  have hu_hi : u ≤ 649 / 1250 := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl5_lo, hl5_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 649 / 1250) (umin := 2593 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith only [hu_lo])]; exact hu_lo)
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c2_trig_6 :
    (11 / 20 : ℝ) ≤ Real.cos ((1041 / 20 : ℝ) * Real.log 6) ∧ Real.cos ((1041 / 20 : ℝ) * Real.log 6) ≤ 69 / 125 ∧
    (-(8357 / 10000) : ℝ) ≤ Real.sin ((1041 / 20 : ℝ) * Real.log 6) ∧ Real.sin ((1041 / 20 : ℝ) * Real.log 6) ≤ -(823 / 1000) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  obtain ⟨hl3_lo, hl3_hi⟩ := log_3_bounds
  have hl6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  let u := (1041 / 20 : ℝ) * Real.log 6 - (59 : ℝ) * Real.pi / 2
  have hshift : (1041 / 20 : ℝ) * Real.log 6 = (u - Real.pi / 2) + (15 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1041 / 20 : ℝ) * Real.log 6) = Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  have hsin_eq : Real.sin ((1041 / 20 : ℝ) * Real.log 6) = -Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.sin_neg, Real.sin_pi_div_two_sub]
  have hu_lo : (5839 / 10000 : ℝ) ≤ u := by dsimp only [u]; rw [hl6]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl3_lo, hl3_hi]
  have hu_hi : u ≤ 2923 / 5000 := by dsimp only [u]; rw [hl6]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl3_lo, hl3_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 2923 / 5000) (umin := 5839 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith only [hu_lo])]; exact hu_lo)
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c2_trig_7 :
    (6987 / 10000 : ℝ) ≤ Real.cos ((1041 / 20 : ℝ) * Real.log 7) ∧ Real.cos ((1041 / 20 : ℝ) * Real.log 7) ≤ 7329 / 10000 ∧
    (3399 / 5000 : ℝ) ≤ Real.sin ((1041 / 20 : ℝ) * Real.log 7) ∧ Real.sin ((1041 / 20 : ℝ) * Real.log 7) ≤ 1713 / 2500 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  obtain ⟨hl7_lo, hl7_hi⟩ := log_7_bounds
  let u := (1041 / 20 : ℝ) * Real.log 7 - (64 : ℝ) * Real.pi / 2
  have hshift : (1041 / 20 : ℝ) * Real.log 7 = u + (16 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1041 / 20 : ℝ) * Real.log 7) = Real.cos u := by rw [hshift, cos_add_int_mul_two_pi]
  have hsin_eq : Real.sin ((1041 / 20 : ℝ) * Real.log 7) = Real.sin u := by rw [hshift, sin_add_int_mul_two_pi]
  have hu_lo : (471 / 625 : ℝ) ≤ u := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl7_lo, hl7_hi]
  have hu_hi : u ≤ 3771 / 5000 := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl7_lo, hl7_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 3771 / 5000) (umin := 471 / 625)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith only [hu_lo])]; exact hu_lo)
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c2_trig_8 :
    (1493 / 10000 : ℝ) ≤ Real.cos ((1041 / 20 : ℝ) * Real.log 8) ∧ Real.cos ((1041 / 20 : ℝ) * Real.log 8) ≤ 187 / 1250 ∧
    (9887 / 10000 : ℝ) ≤ Real.sin ((1041 / 20 : ℝ) * Real.log 8) ∧ Real.sin ((1041 / 20 : ℝ) * Real.log 8) ≤ 618 / 625 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  have hl8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  let u := (1041 / 20 : ℝ) * Real.log 8 - (69 : ℝ) * Real.pi / 2
  have hshift : (1041 / 20 : ℝ) * Real.log 8 = (u + Real.pi / 2) + (17 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1041 / 20 : ℝ) * Real.log 8) = -Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring, Real.cos_pi_div_two_sub, Real.sin_neg]
  have hsin_eq : Real.sin ((1041 / 20 : ℝ) * Real.log 8) = Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring, Real.sin_pi_div_two_sub, Real.cos_neg]
  have hu_lo : (-(1501 / 10000) : ℝ) ≤ u := by dsimp only [u]; rw [hl8]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hu_hi : u ≤ -(1499 / 10000) := by dsimp only [u]; rw [hl8]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 1501 / 10000) (umin := 1499 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonpos (by linarith only [hu_hi])]; linarith only [hu_hi])
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c2_trig_9 :
    (297 / 1000 : ℝ) ≤ Real.cos ((1041 / 20 : ℝ) * Real.log 9) ∧ Real.cos ((1041 / 20 : ℝ) * Real.log 9) ≤ 2983 / 10000 ∧
    (596 / 625 : ℝ) ≤ Real.sin ((1041 / 20 : ℝ) * Real.log 9) ∧ Real.sin ((1041 / 20 : ℝ) * Real.log 9) ≤ 191 / 200 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  obtain ⟨hl3_lo, hl3_hi⟩ := log_3_bounds
  have hl9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  let u := (1041 / 20 : ℝ) * Real.log 9 - (73 : ℝ) * Real.pi / 2
  have hshift : (1041 / 20 : ℝ) * Real.log 9 = (u + Real.pi / 2) + (18 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1041 / 20 : ℝ) * Real.log 9) = -Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring, Real.cos_pi_div_two_sub, Real.sin_neg]
  have hsin_eq : Real.sin ((1041 / 20 : ℝ) * Real.log 9) = Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring, Real.sin_pi_div_two_sub, Real.cos_neg]
  have hu_lo : (-(3029 / 10000) : ℝ) ≤ u := by dsimp only [u]; rw [hl9]; linarith only [hpi_lo, hpi_hi, hl3_lo, hl3_hi]
  have hu_hi : u ≤ -(3017 / 10000) := by dsimp only [u]; rw [hl9]; linarith only [hpi_lo, hpi_hi, hl3_lo, hl3_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 3029 / 10000) (umin := 3017 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonpos (by linarith only [hu_hi])]; linarith only [hu_hi])
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c2_trig_10 :
    (4437 / 5000 : ℝ) ≤ Real.cos ((1041 / 20 : ℝ) * Real.log 10) ∧ Real.cos ((1041 / 20 : ℝ) * Real.log 10) ≤ 558 / 625 ∧
    (282 / 625 : ℝ) ≤ Real.sin ((1041 / 20 : ℝ) * Real.log 10) ∧ Real.sin ((1041 / 20 : ℝ) * Real.log 10) ≤ 4523 / 10000 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  obtain ⟨hl5_lo, hl5_hi⟩ := log_5_bounds
  have hl10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  let u := (1041 / 20 : ℝ) * Real.log 10 - (76 : ℝ) * Real.pi / 2
  have hshift : (1041 / 20 : ℝ) * Real.log 10 = u + (19 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1041 / 20 : ℝ) * Real.log 10) = Real.cos u := by rw [hshift, cos_add_int_mul_two_pi]
  have hsin_eq : Real.sin ((1041 / 20 : ℝ) * Real.log 10) = Real.sin u := by rw [hshift, sin_add_int_mul_two_pi]
  have hu_lo : (2343 / 5000 : ℝ) ≤ u := by dsimp only [u]; rw [hl10]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl5_lo, hl5_hi]
  have hu_hi : u ≤ 1173 / 2500 := by dsimp only [u]; rw [hl10]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl5_lo, hl5_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 1173 / 2500) (umin := 2343 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith only [hu_lo])]; exact hu_lo)
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c2_trig_11 :
    (3269 / 5000 : ℝ) ≤ Real.cos ((1041 / 20 : ℝ) * Real.log 11) ∧ Real.cos ((1041 / 20 : ℝ) * Real.log 11) ≤ 3291 / 5000 ∧
    (-(7567 / 10000) : ℝ) ≤ Real.sin ((1041 / 20 : ℝ) * Real.log 11) ∧ Real.sin ((1041 / 20 : ℝ) * Real.log 11) ≤ -(1821 / 2500) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  obtain ⟨hl11_lo, hl11_hi⟩ := log_11_bounds
  let u := (1041 / 20 : ℝ) * Real.log 11 - (79 : ℝ) * Real.pi / 2
  have hshift : (1041 / 20 : ℝ) * Real.log 11 = (u - Real.pi / 2) + (20 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1041 / 20 : ℝ) * Real.log 11) = Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  have hsin_eq : Real.sin ((1041 / 20 : ℝ) * Real.log 11) = -Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.sin_neg, Real.sin_pi_div_two_sub]
  have hu_lo : (1793 / 2500 : ℝ) ≤ u := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl11_lo, hl11_hi]
  have hu_hi : u ≤ 7179 / 10000 := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl11_lo, hl11_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 7179 / 10000) (umin := 1793 / 2500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith only [hu_lo])]; exact hu_lo)
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c2_trig_12 :
    (-(4309 / 5000) : ℝ) ≤ Real.cos ((1041 / 20 : ℝ) * Real.log 12) ∧ Real.cos ((1041 / 20 : ℝ) * Real.log 12) ≤ -(533 / 625) ∧
    (-(637 / 1250) : ℝ) ≤ Real.sin ((1041 / 20 : ℝ) * Real.log 12) ∧ Real.sin ((1041 / 20 : ℝ) * Real.log 12) ≤ -(127 / 250) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  obtain ⟨hl3_lo, hl3_hi⟩ := log_3_bounds
  have hl12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = 2 ^ (2 : ℕ) * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  let u := (1041 / 20 : ℝ) * Real.log 12 - (82 : ℝ) * Real.pi / 2
  have hshift : (1041 / 20 : ℝ) * Real.log 12 = (u + Real.pi) + (20 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1041 / 20 : ℝ) * Real.log 12) = -Real.cos u := by rw [hshift, cos_add_int_mul_two_pi, Real.cos_add_pi]
  have hsin_eq : Real.sin ((1041 / 20 : ℝ) * Real.log 12) = -Real.sin u := by rw [hshift, sin_add_int_mul_two_pi, Real.sin_add_pi]
  have hu_lo : (5339 / 10000 : ℝ) ≤ u := by dsimp only [u]; rw [hl12]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl3_lo, hl3_hi]
  have hu_hi : u ≤ 2673 / 5000 := by dsimp only [u]; rw [hl12]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl3_lo, hl3_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 2673 / 5000) (umin := 5339 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith only [hu_lo])]; exact hu_lo)
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma norm_zeta_c2_ge : (557 / 500 : ℝ) ≤ ‖riemannZeta ⟨1, 1041 / 20⟩‖ := by
  let s : ℂ := ⟨1, 1041 / 20⟩
  have hs_pos : 0 < s.re := by simp [s]
  have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.im h; simp [s] at this
  have hEM := riemannZeta_eq_eulerMaclaurin4_from12 hs_pos hs1
  have htrig2 := c2_trig_2
  have htrig3 := c2_trig_3
  have htrig4 := c2_trig_4
  have htrig5 := c2_trig_5
  have htrig6 := c2_trig_6
  have htrig7 := c2_trig_7
  have htrig8 := c2_trig_8
  have htrig9 := c2_trig_9
  have htrig10 := c2_trig_10
  have htrig11 := c2_trig_11
  have htrig12 := c2_trig_12
  let w : ℂ := 12 / (s - 1) + 1 / 2 + s / 144
  have hw_re : w.re = (73 / 144 : ℝ) := by
    dsimp only [w, s]
    simp only [Complex.add_re, Complex.one_re, div_eq_mul_inv, Complex.mul_re,
      Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_im,
      Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  have hw_im : w.im = (43609 / 333120 : ℝ) := by
    dsimp only [w, s]
    simp only [Complex.add_im, Complex.one_im, div_eq_mul_inv, Complex.mul_im,
      Complex.inv_im, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  let p12 : ℂ := 1 + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) + (4 : ℂ) ^ (-s) + (5 : ℂ) ^ (-s) + (6 : ℂ) ^ (-s) + (7 : ℂ) ^ (-s) + (8 : ℂ) ^ (-s) + (9 : ℂ) ^ (-s) + (10 : ℂ) ^ (-s) + (11 : ℂ) ^ (-s) + (12 : ℂ) ^ (-s) * w
  have hp12_re : (1239 / 1000 : ℝ) ≤ p12.re := by
    have hre : p12.re = 1 + (1 / 2 : ℝ) * Real.cos ((1041 / 20 : ℝ) * Real.log 2) +
        (1 / 3 : ℝ) * Real.cos ((1041 / 20 : ℝ) * Real.log 3) +
        (1 / 4 : ℝ) * Real.cos ((1041 / 20 : ℝ) * Real.log 4) +
        (1 / 5 : ℝ) * Real.cos ((1041 / 20 : ℝ) * Real.log 5) +
        (1 / 6 : ℝ) * Real.cos ((1041 / 20 : ℝ) * Real.log 6) +
        (1 / 7 : ℝ) * Real.cos ((1041 / 20 : ℝ) * Real.log 7) +
        (1 / 8 : ℝ) * Real.cos ((1041 / 20 : ℝ) * Real.log 8) +
        (1 / 9 : ℝ) * Real.cos ((1041 / 20 : ℝ) * Real.log 9) +
        (1 / 10 : ℝ) * Real.cos ((1041 / 20 : ℝ) * Real.log 10) +
        (1 / 11 : ℝ) * Real.cos ((1041 / 20 : ℝ) * Real.log 11) +
        (1 / 12 : ℝ) * (Real.cos ((1041 / 20 : ℝ) * Real.log 12) * w.re + Real.sin ((1041 / 20 : ℝ) * Real.log 12) * w.im) := by
      dsimp only [p12]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re]
      have c2 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 2) s
      have c3 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 3) s
      have c4 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 4) s
      have c5 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 5) s
      have c6 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 6) s
      have c7 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 7) s
      have c8 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 8) s
      have c9 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 9) s
      have c10 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 10) s
      have c11 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 11) s
      have c12 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 12) s
      have s12 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 12) s
      simp only [s] at c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 s12
      have rp2 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
      have rp3 : (3 : ℝ) ^ (-(1 : ℝ)) = 1 / 3 := by rw [Real.rpow_neg_one]; norm_num
      have rp4 : (4 : ℝ) ^ (-(1 : ℝ)) = 1 / 4 := by rw [Real.rpow_neg_one]; norm_num
      have rp5 : (5 : ℝ) ^ (-(1 : ℝ)) = 1 / 5 := by rw [Real.rpow_neg_one]; norm_num
      have rp6 : (6 : ℝ) ^ (-(1 : ℝ)) = 1 / 6 := by rw [Real.rpow_neg_one]; norm_num
      have rp7 : (7 : ℝ) ^ (-(1 : ℝ)) = 1 / 7 := by rw [Real.rpow_neg_one]; norm_num
      have rp8 : (8 : ℝ) ^ (-(1 : ℝ)) = 1 / 8 := by rw [Real.rpow_neg_one]; norm_num
      have rp9 : (9 : ℝ) ^ (-(1 : ℝ)) = 1 / 9 := by rw [Real.rpow_neg_one]; norm_num
      have rp10 : (10 : ℝ) ^ (-(1 : ℝ)) = 1 / 10 := by rw [Real.rpow_neg_one]; norm_num
      have rp11 : (11 : ℝ) ^ (-(1 : ℝ)) = 1 / 11 := by rw [Real.rpow_neg_one]; norm_num
      have rp12 : (12 : ℝ) ^ (-(1 : ℝ)) = 1 / 12 := by rw [Real.rpow_neg_one]; norm_num
      rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, rp2] at c2
      rw [show ((3 : ℝ) : ℂ) = (3 : ℂ) by norm_num, rp3] at c3
      rw [show ((4 : ℝ) : ℂ) = (4 : ℂ) by norm_num, rp4] at c4
      rw [show ((5 : ℝ) : ℂ) = (5 : ℂ) by norm_num, rp5] at c5
      rw [show ((6 : ℝ) : ℂ) = (6 : ℂ) by norm_num, rp6] at c6
      rw [show ((7 : ℝ) : ℂ) = (7 : ℂ) by norm_num, rp7] at c7
      rw [show ((8 : ℝ) : ℂ) = (8 : ℂ) by norm_num, rp8] at c8
      rw [show ((9 : ℝ) : ℂ) = (9 : ℂ) by norm_num, rp9] at c9
      rw [show ((10 : ℝ) : ℂ) = (10 : ℂ) by norm_num, rp10] at c10
      rw [show ((11 : ℝ) : ℂ) = (11 : ℂ) by norm_num, rp11] at c11
      rw [show ((12 : ℝ) : ℂ) = (12 : ℂ) by norm_num, rp12] at c12 s12
      rw [c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, s12]; ring
    rw [hre, hw_re, hw_im]
    linarith only [htrig2.1, htrig2.2.1, htrig3.1, htrig3.2.1, htrig4.1, htrig4.2.1, htrig5.1, htrig5.2.1, htrig6.1, htrig6.2.1, htrig7.1, htrig7.2.1, htrig8.1, htrig8.2.1, htrig9.1, htrig9.2.1, htrig10.1, htrig10.2.1, htrig11.1, htrig11.2.1, htrig12.1, htrig12.2.1, htrig12.2.2.1, htrig12.2.2.2]
  have hp12_im : p12.im ≤ -(23 / 500) := by
    have him : p12.im = -((1 / 2 : ℝ) * Real.sin ((1041 / 20 : ℝ) * Real.log 2)) -
        (1 / 3 : ℝ) * Real.sin ((1041 / 20 : ℝ) * Real.log 3) -
        (1 / 4 : ℝ) * Real.sin ((1041 / 20 : ℝ) * Real.log 4) -
        (1 / 5 : ℝ) * Real.sin ((1041 / 20 : ℝ) * Real.log 5) -
        (1 / 6 : ℝ) * Real.sin ((1041 / 20 : ℝ) * Real.log 6) -
        (1 / 7 : ℝ) * Real.sin ((1041 / 20 : ℝ) * Real.log 7) -
        (1 / 8 : ℝ) * Real.sin ((1041 / 20 : ℝ) * Real.log 8) -
        (1 / 9 : ℝ) * Real.sin ((1041 / 20 : ℝ) * Real.log 9) -
        (1 / 10 : ℝ) * Real.sin ((1041 / 20 : ℝ) * Real.log 10) -
        (1 / 11 : ℝ) * Real.sin ((1041 / 20 : ℝ) * Real.log 11) +
        (1 / 12 : ℝ) * (Real.cos ((1041 / 20 : ℝ) * Real.log 12) * w.im - Real.sin ((1041 / 20 : ℝ) * Real.log 12) * w.re) := by
      dsimp only [p12]
      simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im]
      have s2 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 2) s
      have s3 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 3) s
      have s4 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 4) s
      have s5 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 5) s
      have s6 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 6) s
      have s7 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 7) s
      have s8 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 8) s
      have s9 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 9) s
      have s10 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 10) s
      have s11 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 11) s
      have s12 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 12) s
      have c12 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 12) s
      simp only [s] at s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 c12
      have rp2 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
      have rp3 : (3 : ℝ) ^ (-(1 : ℝ)) = 1 / 3 := by rw [Real.rpow_neg_one]; norm_num
      have rp4 : (4 : ℝ) ^ (-(1 : ℝ)) = 1 / 4 := by rw [Real.rpow_neg_one]; norm_num
      have rp5 : (5 : ℝ) ^ (-(1 : ℝ)) = 1 / 5 := by rw [Real.rpow_neg_one]; norm_num
      have rp6 : (6 : ℝ) ^ (-(1 : ℝ)) = 1 / 6 := by rw [Real.rpow_neg_one]; norm_num
      have rp7 : (7 : ℝ) ^ (-(1 : ℝ)) = 1 / 7 := by rw [Real.rpow_neg_one]; norm_num
      have rp8 : (8 : ℝ) ^ (-(1 : ℝ)) = 1 / 8 := by rw [Real.rpow_neg_one]; norm_num
      have rp9 : (9 : ℝ) ^ (-(1 : ℝ)) = 1 / 9 := by rw [Real.rpow_neg_one]; norm_num
      have rp10 : (10 : ℝ) ^ (-(1 : ℝ)) = 1 / 10 := by rw [Real.rpow_neg_one]; norm_num
      have rp11 : (11 : ℝ) ^ (-(1 : ℝ)) = 1 / 11 := by rw [Real.rpow_neg_one]; norm_num
      have rp12 : (12 : ℝ) ^ (-(1 : ℝ)) = 1 / 12 := by rw [Real.rpow_neg_one]; norm_num
      rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, rp2] at s2
      rw [show ((3 : ℝ) : ℂ) = (3 : ℂ) by norm_num, rp3] at s3
      rw [show ((4 : ℝ) : ℂ) = (4 : ℂ) by norm_num, rp4] at s4
      rw [show ((5 : ℝ) : ℂ) = (5 : ℂ) by norm_num, rp5] at s5
      rw [show ((6 : ℝ) : ℂ) = (6 : ℂ) by norm_num, rp6] at s6
      rw [show ((7 : ℝ) : ℂ) = (7 : ℂ) by norm_num, rp7] at s7
      rw [show ((8 : ℝ) : ℂ) = (8 : ℂ) by norm_num, rp8] at s8
      rw [show ((9 : ℝ) : ℂ) = (9 : ℂ) by norm_num, rp9] at s9
      rw [show ((10 : ℝ) : ℂ) = (10 : ℂ) by norm_num, rp10] at s10
      rw [show ((11 : ℝ) : ℂ) = (11 : ℂ) by norm_num, rp11] at s11
      rw [show ((12 : ℝ) : ℂ) = (12 : ℂ) by norm_num, rp12] at c12 s12
      rw [s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, c12]; ring
    rw [him, hw_re, hw_im]
    linarith only [htrig2.2.2.1, htrig2.2.2.2, htrig3.2.2.1, htrig3.2.2.2, htrig4.2.2.1, htrig4.2.2.2, htrig5.2.2.1, htrig5.2.2.2, htrig6.2.2.1, htrig6.2.2.2, htrig7.2.2.1, htrig7.2.2.2, htrig8.2.2.1, htrig8.2.2.2, htrig9.2.2.1, htrig9.2.2.2, htrig10.2.2.1, htrig10.2.2.2, htrig11.2.2.1, htrig11.2.2.2, htrig12.2.2.1, htrig12.2.2.2, htrig12.1, htrig12.2.1]
  have hp12_norm : (1239 / 1000 : ℝ) ≤ ‖p12‖ := by
    have hsq : (1239 / 1000 : ℝ) ^ 2 ≤ ‖p12‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith only [hp12_re, hp12_im]
    nlinarith only [hsq, norm_nonneg p12]
  have hrem : ‖(s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail12 s‖ ≤ 1 / 8 := by
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have hc12 := norm_cTerm4Tail12_le hs_pos
    have h12pow : (12 : ℝ) ^ (-(s.re + 3)) = 1 / 20736 := by
      rw [show -(s.re + 3 : ℝ) = ((-4 : ℤ) : ℝ) by simp [s]; norm_num, Real.rpow_intCast]
      norm_num
    rw [h12pow] at hc12
    have hn0 : ‖s‖ ≤ 521 / 10 := by
      have hsq : ‖s‖ ^ 2 ≤ (521 / 10 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; norm_num
      nlinarith only [hsq, norm_nonneg s]
    have hn1 : ‖s + 1‖ ≤ 521 / 10 := by
      have hsq : ‖s + 1‖ ^ 2 ≤ (521 / 10 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; norm_num
      nlinarith only [hsq, norm_nonneg (s + 1)]
    have hn2 : ‖s + 2‖ ≤ 261 / 5 := by
      have hsq : ‖s + 2‖ ^ 2 ≤ (261 / 5 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; norm_num
      nlinarith only [hsq, norm_nonneg (s + 2)]
    have hn3 : ‖s + 3‖ ≤ 523 / 10 := by
      have hsq : ‖s + 3‖ ^ 2 ≤ (523 / 10 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; norm_num
      nlinarith only [hsq, norm_nonneg (s + 3)]
    have hprod : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤ (521 / 10) * (521 / 10) * (261 / 5) * (523 / 10) := by
      have p01 := mul_le_mul hn0 hn1 (norm_nonneg _) (by norm_num)
      have p23 := mul_le_mul hn2 hn3 (norm_nonneg _) (by norm_num)
      have hp := mul_le_mul p01 p23 (by positivity) (by positivity)
      linarith only [hp]
    have hc12' : ‖cTerm4Tail12 s‖ ≤ (1 / 120) * (1 / 20736) := by
      have hre : 30 * (s.re + 3) = 120 := by simp [s]; norm_num
      rw [hre] at hc12
      exact hc12
    have hmul := mul_le_mul (div_le_div_of_nonneg_right hprod (by norm_num : (0 : ℝ) ≤ 24))
      hc12' (norm_nonneg _) (by positivity)
    linarith only [hmul]
  have htri := norm_sub_norm_le p12 ((s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail12 s)
  change (557 / 500 : ℝ) ≤ ‖riemannZeta s‖
  rw [hEM]
  change (557 / 500 : ℝ) ≤ ‖p12 - (s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail12 s‖
  linarith only [hp12_norm, hrem, htri]

private lemma disk2_hbound :
    ((IubC1 (19 / 5) - 1 / 2) / 2) * (Real.log (1041 / 20 / 2) - Real.log Real.pi) +
    ((1 / 8) + (3 / 4) * ((19 / 5 : ℝ) / 2) * (2 / Real.pi) +
      (3 / 2) * ((19 / 5 : ℝ) / 2) ^ 2 * (1 / 2) +
      ((19 / 5 : ℝ) / 2) ^ 3 * (4 / (3 * Real.pi))) / (6 * ((1041 / 20 - 19 / 5 : ℝ) / 2) ^ 2) +
    (1 / 4) * (Real.log (1041 / 20 / 2) - (1 / 2) * Real.log ((1041 / 20 / 2 : ℝ) ^ 2 - ((19 / 5 : ℝ) / 2) ^ 2)) +
    (IubC1 (19 / 5) + 1) / (4 * ((1041 / 20 - 19 / 5 : ℝ) / 2)) +
    (1 / 2) * Real.exp (-Real.pi * (1041 / 20)) +
    ((1 / 4) * Real.log (113 / 100) + (1 / 8) * Real.log (139 / 100) +
      (1 / 8) * Real.log (18 / 5) + (1 / 16) * Real.log (361 / 50) +
      (1 / 16) * Real.log (619 / 100) + (1 / 8) * Real.log (241 / 100) +
      (1 / 4) * Real.log (33 / 25)) -
    Real.log (557 / 500) < Real.log ((19 / 5 : ℝ) ^ 2 / (243 / 250)) := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hinv_pi_lo : (10000 / 31416 : ℝ) < 1 / Real.pi := by
    have h1 : (10000 / 31416 : ℝ) = 1 / (31416 / 10000) := by norm_num
    rw [h1]; exact one_div_lt_one_div_of_lt Real.pi_pos hpi_hi
  have hinv_pi_hi : 1 / Real.pi < 10000 / 31415 := by
    have h1 : (10000 / 31415 : ℝ) = 1 / (31415 / 10000) := by norm_num
    rw [h1]; exact one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 31415 / 10000) hpi_lo
  have hIub_hi : IubC1 (19 / 5) < 2441 / 1000 := by
    dsimp only [IubC1]
    have hc : (2 * (19 / 5 : ℝ) + 1 / (4 * (19 / 5 : ℝ)) + 1 / (32 * (19 / 5 : ℝ) ^ 3)) = 8413369 / 1097440 := by norm_num
    have hdiv : (8413369 / 1097440 : ℝ) / Real.pi = (8413369 / 1097440 : ℝ) * (1 / Real.pi) := by ring
    rw [hc, hdiv]
    linarith only [hinv_pi_hi]
  have hIub_lo : (1 / 2 : ℝ) < IubC1 (19 / 5) := by
    dsimp only [IubC1]
    have hc : (2 * (19 / 5 : ℝ) + 1 / (4 * (19 / 5 : ℝ)) + 1 / (32 * (19 / 5 : ℝ) ^ 3)) = 8413369 / 1097440 := by norm_num
    have hdiv : (8413369 / 1097440 : ℝ) / Real.pi = (8413369 / 1097440 : ℝ) * (1 / Real.pi) := by ring
    rw [hc, hdiv]
    linarith only [hinv_pi_lo]
  have hlpi : (143 / 125 : ℝ) < Real.log Real.pi := by
    have h1 : (143 / 125 : ℝ) < Real.log (31415 / 10000) :=
      lt_log_of_exp_div_lt (k := 2) (r := 443 / 250) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
    exact h1.trans (Real.log_lt_log (by norm_num) hpi_lo)
  have hlt0 : Real.log (1041 / 20 / 2 : ℝ) < 3261 / 1000 := by
    rw [show (1041 / 20 / 2 : ℝ) = 1041 / 40 by norm_num]
    exact log_lt_of_exp_div_gt (k := 3) (r := 741 / 250) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hldiff : (6511 / 1000 : ℝ) < Real.log ((1041 / 20 / 2 : ℝ) ^ 2 - ((19 / 5 : ℝ) / 2) ^ 2) := by
    rw [show (1041 / 20 / 2 : ℝ) ^ 2 - ((19 / 5 : ℝ) / 2) ^ 2 = 215581 / 320 by norm_num]
    exact lt_log_of_exp_div_lt (k := 7) (r := 507 / 200) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hlM1 : Real.log (113 / 100 : ℝ) < 31 / 250 :=
    log_lt_of_exp_div_gt (k := 1) (r := 283 / 250) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM2 : Real.log (139 / 100 : ℝ) < 331 / 1000 :=
    log_lt_of_exp_div_gt (k := 1) (r := 174 / 125) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM3 : Real.log (18 / 5 : ℝ) < 641 / 500 :=
    log_lt_of_exp_div_gt (k := 1) (r := 1801 / 500) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM4 : Real.log (361 / 50 : ℝ) < 989 / 500 :=
    log_lt_of_exp_div_gt (k := 2) (r := 336 / 125) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM5 : Real.log (619 / 100 : ℝ) < 228 / 125 :=
    log_lt_of_exp_div_gt (k := 2) (r := 2489 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM6 : Real.log (241 / 100 : ℝ) < 881 / 1000 :=
    log_lt_of_exp_div_gt (k := 1) (r := 603 / 250) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM7 : Real.log (33 / 25 : ℝ) < 279 / 1000 :=
    log_lt_of_exp_div_gt (k := 1) (r := 1321 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlzc : (53 / 500 : ℝ) < Real.log (557 / 500) :=
    lt_log_of_exp_div_lt (k := 1) (r := 139 / 125) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hlr : (2697 / 1000 : ℝ) < Real.log ((19 / 5 : ℝ) ^ 2 / (243 / 250)) := by
    rw [show (19 / 5 : ℝ) ^ 2 / (243 / 250) = 3610 / 243 by norm_num]
    exact lt_log_of_exp_div_lt (k := 3) (r := 1229 / 500) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hexp : Real.exp (-Real.pi * (1041 / 20)) < 1 / 1000 := by
    rw [show -Real.pi * (1041 / 20) = -(Real.pi * (1041 / 20)) by ring, Real.exp_neg,
      inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have h1 : (1000 : ℝ) < Real.exp 10 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 9
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have h2 : Real.exp 10 < Real.exp (Real.pi * (1041 / 20)) := Real.exp_lt_exp.mpr (by linarith only [hpi_lo])
    norm_num
    linarith only [h1, h2]
  have hlog_sub_pos : 0 < Real.log (1041 / 20 / 2 : ℝ) - Real.log Real.pi := by
    have hlt : Real.pi < (1041 / 20 / 2 : ℝ) := by linarith only [hpi_hi]
    linarith [Real.log_lt_log Real.pi_pos hlt]
  have hmain : ((IubC1 (19 / 5) - 1 / 2) / 2) * (Real.log (1041 / 20 / 2 : ℝ) - Real.log Real.pi) <
      ((2441 / 1000 - 1 / 2) / 2) * (3261 / 1000 - 143 / 125) :=
    mul_lt_mul'' (by linarith only [hIub_hi]) (by linarith only [hlt0, hlpi])
      (by linarith only [hIub_lo]) hlog_sub_pos.le
  have hd2 : (2 : ℝ) / Real.pi = 2 * (1 / Real.pi) := by ring
  have hd3 : (4 : ℝ) / (3 * Real.pi) = (4 / 3 : ℝ) * (1 / Real.pi) := by ring
  have ht1 : ((1 / 8) + (3 / 4) * ((19 / 5 : ℝ) / 2) * (2 / Real.pi) +
      (3 / 2) * ((19 / 5 : ℝ) / 2) ^ 2 * (1 / 2) +
      ((19 / 5 : ℝ) / 2) ^ 3 * (4 / (3 * Real.pi))) / (6 * ((1041 / 20 - 19 / 5 : ℝ) / 2) ^ 2) < 3 / 1000 := by
    rw [div_lt_iff₀ (by norm_num), hd2, hd3]
    linarith only [hinv_pi_hi]
  have ht2 : (IubC1 (19 / 5) + 1) / (4 * ((1041 / 20 - 19 / 5 : ℝ) / 2)) < 9 / 250 := by
    rw [div_lt_iff₀ (by norm_num)]
    linarith only [hIub_hi]
  linarith only [hmain, ht1, ht2, hlt0, hldiff, hlM1, hlM2, hlM3, hlM4, hlM5, hlM6, hlM7, hlzc, hlr, hexp]

private lemma disk2_cm_norm (θ : ℝ) :
    ‖circleReflC1 (1041 / 20) (19 / 5) θ‖ ≤ 561 / 10 ∧
    ‖circleReflC1 (1041 / 20) (19 / 5) θ + 1‖ ≤ 281 / 5 ∧
    ‖circleReflC1 (1041 / 20) (19 / 5) θ + 2‖ ≤ 563 / 10 ∧
    ‖circleReflC1 (1041 / 20) (19 / 5) θ + 3‖ ≤ 282 / 5 ∧
    (193 / 4 : ℝ) ≤ (circleReflC1 (1041 / 20) (19 / 5) θ).im := by
  set z := circleReflC1 (1041 / 20) (19 / 5) θ
  have hzre_lo : (1 / 2 : ℝ) ≤ z.re := by
    simp only [z, circleReflC1]; linarith [abs_nonneg (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)]
  have hzre_hi : z.re ≤ 24 / 5 := by
    simp only [z, circleReflC1]
    have htri : |1 / 2 + (19 / 5 : ℝ) * Real.cos θ| ≤ 1 / 2 + (19 / 5 : ℝ) := by
      have h1 : |1 / 2 + (19 / 5 : ℝ) * Real.cos θ| ≤ |1 / 2| + |(19 / 5 : ℝ) * Real.cos θ| := abs_add_le _ _
      have habs_half : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [habs_half, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 19 / 5)] at h1
      nlinarith [Real.abs_cos_le_one θ]
    linarith
  have hzim_hi : z.im ≤ 1117 / 20 := by
    simp only [z, circleReflC1]; nlinarith [Real.sin_le_one θ]
  have hzim_lo : (193 / 4 : ℝ) ≤ z.im := by
    simp only [z, circleReflC1]; nlinarith [Real.neg_one_le_sin θ]
  refine ⟨?_, ?_, ?_, ?_, hzim_lo⟩
  · have : ‖z‖ ^ 2 ≤ (561 / 10 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
    nlinarith [norm_nonneg z]
  · have : ‖z + 1‖ ^ 2 ≤ (281 / 5 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    nlinarith [norm_nonneg (z + 1)]
  · have : ‖z + 2‖ ^ 2 ≤ (563 / 10 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    nlinarith [norm_nonneg (z + 2)]
  · have : ‖z + 3‖ ^ 2 ≤ (282 / 5 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    nlinarith [norm_nonneg (z + 3)]

private lemma disk2_band1 : ∀ θ ∈ Icc (-Real.pi / 4) (Real.pi / 4),
    ‖riemannZeta (circleReflC1 (1041 / 20) (19 / 5) θ)‖ ≤ 113 / 100 := by
  intro θ hθ
  have hre : (18 / 5 : ℝ) ≤ (circleReflC1 (1041 / 20) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos (Real.pi / 4) ≤ Real.cos θ := by
      rw [← Real.cos_abs θ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩)
    have habs := le_abs_self (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_pi_div_four_gt]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk2_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 18 / 5) (t_lo := 193 / 4) (S0 := 561 / 10)
    (S1 := 281 / 5) (S2 := 563 / 10) (S3 := 282 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 18 / 5) (r := 83 / 1000) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 18 / 5) (r := 1 / 50) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 18 / 5) (r := 7 / 1000) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 18 / 5) (r := 1 / 250) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 18 / 5) (r := 1 / 500) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 18 / 5) (r := 1 / 1000) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 18 / 5) (r := 1 / 1000) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8s : (8 : ℝ) ^ (-(((18 / 5 : ℝ)) + 3)) = (8 : ℝ) ^ (-(18 / 5 : ℝ)) / 512 := by
    rw [show -(((18 / 5 : ℝ)) + 3) = -(18 / 5 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  linarith only [h, h2, h3, h4, h5, h6, h7, h8]

private lemma disk2_band2 : ∀ θ ∈ Icc (-3 * Real.pi / 8) (3 * Real.pi / 8),
    Real.pi / 4 ≤ |θ| → ‖riemannZeta (circleReflC1 (1041 / 20) (19 / 5) θ)‖ ≤ 139 / 100 := by
  intro θ hθ _
  have hre : (12 / 5 : ℝ) ≤ (circleReflC1 (1041 / 20) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos (3 * Real.pi / 8) ≤ Real.cos θ := by
      rw [← Real.cos_abs θ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩)
    have habs := le_abs_self (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_three_pi_div_eight_ge]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk2_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 12 / 5) (t_lo := 193 / 4) (S0 := 561 / 10)
    (S1 := 281 / 5) (S2 := 563 / 10) (S3 := 282 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 12 / 5) (r := 19 / 100) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 12 / 5) (r := 9 / 125) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 12 / 5) (r := 9 / 250) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 12 / 5) (r := 11 / 500) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 12 / 5) (r := 7 / 500) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 12 / 5) (r := 1 / 100) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 12 / 5) (r := 7 / 1000) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8s : (8 : ℝ) ^ (-(((12 / 5 : ℝ)) + 3)) = (8 : ℝ) ^ (-(12 / 5 : ℝ)) / 512 := by
    rw [show -(((12 / 5 : ℝ)) + 3) = -(12 / 5 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  linarith only [h, h2, h3, h4, h5, h6, h7, h8]

private lemma disk2_band3 : ∀ θ ∈ Icc (-Real.pi / 2) (Real.pi / 2),
    3 * Real.pi / 8 ≤ |θ| → ‖riemannZeta (circleReflC1 (1041 / 20) (19 / 5) θ)‖ ≤ 18 / 5 := by
  intro θ hθ _
  have hre : (1 : ℝ) ≤ (circleReflC1 (1041 / 20) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
    have habs := le_abs_self (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk2_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 1) (t_lo := 193 / 4) (S0 := 561 / 10)
    (S1 := 281 / 5) (S2 := 563 / 10) (S3 := 282 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  have h3 : (3 : ℝ) ^ (-(1 : ℝ)) = 1 / 3 := by rw [Real.rpow_neg_one]; norm_num
  have h4 : (4 : ℝ) ^ (-(1 : ℝ)) = 1 / 4 := by rw [Real.rpow_neg_one]; norm_num
  have h5 : (5 : ℝ) ^ (-(1 : ℝ)) = 1 / 5 := by rw [Real.rpow_neg_one]; norm_num
  have h6 : (6 : ℝ) ^ (-(1 : ℝ)) = 1 / 6 := by rw [Real.rpow_neg_one]; norm_num
  have h7 : (7 : ℝ) ^ (-(1 : ℝ)) = 1 / 7 := by rw [Real.rpow_neg_one]; norm_num
  have h8 : (8 : ℝ) ^ (-(1 : ℝ)) = 1 / 8 := by rw [Real.rpow_neg_one]; norm_num
  have h8s : (8 : ℝ) ^ (-(((1 : ℝ)) + 3)) = (8 : ℝ) ^ (-(1 : ℝ)) / 512 := by
    rw [show -(((1 : ℝ)) + 3) = -(1 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  rw [h2, h3, h4, h5, h6, h7, h8] at h
  linarith only [h]

private lemma disk2_band4 : ∀ θ ∈ Icc (-9 * Real.pi / 16) (9 * Real.pi / 16),
    Real.pi / 2 ≤ |θ| → ‖riemannZeta (circleReflC1 (1041 / 20) (19 / 5) θ)‖ ≤ 361 / 50 := by
  intro θ _ _
  have hre : (1 / 2 : ℝ) ≤ (circleReflC1 (1041 / 20) (19 / 5) θ).re := by
    simp only [circleReflC1]
    linarith [abs_nonneg (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk2_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 1 / 2) (t_lo := 193 / 4) (S0 := 561 / 10)
    (S1 := 281 / 5) (S2 := 563 / 10) (S3 := 282 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 1 / 2) (r := 177 / 250) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 1 / 2) (r := 289 / 500) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    have := rpow_neg_half_bounds (n := 4) (lo := 1 / 2) (hi := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 1 / 2) (r := 56 / 125) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 1 / 2) (r := 409 / 1000) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 1 / 2) (r := 189 / 500) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 1 / 2) (r := 177 / 500) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8s : (8 : ℝ) ^ (-(((1 / 2 : ℝ)) + 3)) = (8 : ℝ) ^ (-(1 / 2 : ℝ)) / 512 := by
    rw [show -(((1 / 2 : ℝ)) + 3) = -(1 / 2 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  rw [h4] at h
  linarith only [h, h2, h3, h5, h6, h7, h8]

private lemma disk2_band5 : ∀ θ ∈ Icc (-5 * Real.pi / 8) (5 * Real.pi / 8),
    9 * Real.pi / 16 ≤ |θ| → ‖riemannZeta (circleReflC1 (1041 / 20) (19 / 5) θ)‖ ≤ 619 / 100 := by
  intro θ hθ hlo
  have hre : (3 / 5 : ℝ) ≤ (circleReflC1 (1041 / 20) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos θ ≤ -Real.cos (7 * Real.pi / 16) := by
      rw [← Real.cos_abs θ, ← Real.cos_pi_sub (7 * Real.pi / 16)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩)
        (by linarith [hlo])
    have habs := neg_le_abs (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_seven_pi_div_sixteen_ge]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk2_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 3 / 5) (t_lo := 193 / 4) (S0 := 561 / 10)
    (S1 := 281 / 5) (S2 := 563 / 10) (S3 := 282 / 5)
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
  have h8s : (8 : ℝ) ^ (-(((3 / 5 : ℝ)) + 3)) = (8 : ℝ) ^ (-(3 / 5 : ℝ)) / 512 := by
    rw [show -(((3 / 5 : ℝ)) + 3) = -(3 / 5 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  linarith only [h, h2, h3, h4, h5, h6, h7, h8]

private lemma disk2_band6 : ∀ θ ∈ Icc (-3 * Real.pi / 4) (3 * Real.pi / 4),
    5 * Real.pi / 8 ≤ |θ| → ‖riemannZeta (circleReflC1 (1041 / 20) (19 / 5) θ)‖ ≤ 241 / 100 := by
  intro θ hθ hlo
  have hre : (7 / 5 : ℝ) ≤ (circleReflC1 (1041 / 20) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos θ ≤ -Real.cos (3 * Real.pi / 8) := by
      rw [← Real.cos_abs θ, ← Real.cos_pi_sub (3 * Real.pi / 8)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩)
        (by linarith [hlo])
    have habs := neg_le_abs (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_three_pi_div_eight_ge]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk2_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 7 / 5) (t_lo := 193 / 4) (S0 := 561 / 10)
    (S1 := 281 / 5) (S2 := 563 / 10) (S3 := 282 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 7 / 5) (r := 379 / 1000) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 7 / 5) (r := 43 / 200) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 7 / 5) (r := 18 / 125) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 7 / 5) (r := 53 / 500) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 7 / 5) (r := 41 / 500) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 7 / 5) (r := 33 / 500) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 7 / 5) (r := 11 / 200) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8s : (8 : ℝ) ^ (-(((7 / 5 : ℝ)) + 3)) = (8 : ℝ) ^ (-(7 / 5 : ℝ)) / 512 := by
    rw [show -(((7 / 5 : ℝ)) + 3) = -(7 / 5 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  linarith only [h, h2, h3, h4, h5, h6, h7, h8]

private lemma disk2_band7 : ∀ θ ∈ Icc (-Real.pi) Real.pi,
    3 * Real.pi / 4 ≤ |θ| → ‖riemannZeta (circleReflC1 (1041 / 20) (19 / 5) θ)‖ ≤ 33 / 25 := by
  intro θ hθ hlo
  have hre : (13 / 5 : ℝ) ≤ (circleReflC1 (1041 / 20) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos θ ≤ -Real.cos (Real.pi / 4) := by
      rw [← Real.cos_abs θ, ← Real.cos_pi_sub (Real.pi / 4)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩)
        (by linarith [hlo])
    have habs := neg_le_abs (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_pi_div_four_gt]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk2_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 13 / 5) (t_lo := 193 / 4) (S0 := 561 / 10)
    (S1 := 281 / 5) (S2 := 563 / 10) (S3 := 282 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 13 / 5) (r := 33 / 200) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 13 / 5) (r := 29 / 500) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 13 / 5) (r := 7 / 250) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 13 / 5) (r := 2 / 125) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 13 / 5) (r := 1 / 100) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 13 / 5) (r := 7 / 1000) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 13 / 5) (r := 1 / 200) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8s : (8 : ℝ) ^ (-(((13 / 5 : ℝ)) + 3)) = (8 : ℝ) ^ (-(13 / 5 : ℝ)) / 512 := by
    rw [show -(((13 / 5 : ℝ)) + 3) = -(13 / 5 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  linarith only [h, h2, h3, h4, h5, h6, h7, h8]

private lemma disk2_zero_free {ρ : ℂ} (hρ_gt : 1 / 2 < ρ.re) (hρ_lt : ρ.re < 1)
    (him_gt : 5129 / 100 < ρ.im) (him_le : ρ.im ≤ 2641 / 50) : riemannZeta ρ ≠ 0 := by
  have him_abs : |ρ.im - (1041 / 20)| ≤ 77 / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact jensen_disk_zero_free_c1 (t₀ := 1041 / 20) (R := 19 / 5) (P₀ := 243 / 250) (h := 77 / 100)
    (M₁ := 113 / 100) (M₂ := 139 / 100) (M₃ := 18 / 5) (M₄ := 361 / 50)
    (M₅ := 619 / 100) (M₆ := 241 / 100) (M₇ := 33 / 25) (zc := 557 / 500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_zeta_c2_ge disk2_band1 disk2_band2 disk2_band3 disk2_band4
    disk2_band5 disk2_band6 disk2_band7 disk2_hbound hρ_gt hρ_lt him_abs


private lemma c3_trig_2 :
    (7791 / 10000 : ℝ) ≤ Real.cos ((1069 / 20 : ℝ) * Real.log 2) ∧ Real.cos ((1069 / 20 : ℝ) * Real.log 2) ≤ 7979 / 10000 ∧
    (-(3029 / 5000) : ℝ) ≤ Real.sin ((1069 / 20 : ℝ) * Real.log 2) ∧ Real.sin ((1069 / 20 : ℝ) * Real.log 2) ≤ -(6033 / 10000) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  let u := (1069 / 20 : ℝ) * Real.log 2 - (24 : ℝ) * Real.pi / 2
  have hshift : (1069 / 20 : ℝ) * Real.log 2 = u + (6 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1069 / 20 : ℝ) * Real.log 2) = Real.cos u := by rw [hshift, cos_add_int_mul_two_pi]
  have hsin_eq : Real.sin ((1069 / 20 : ℝ) * Real.log 2) = Real.sin u := by rw [hshift, sin_add_int_mul_two_pi]
  have hu_lo : (-(813 / 1250) : ℝ) ≤ u := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hu_hi : u ≤ -(6503 / 10000) := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 813 / 1250) (umin := 6503 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonpos (by linarith only [hu_hi])]; linarith only [hu_hi])
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c3_trig_3 :
    (-(5663 / 10000) : ℝ) ≤ Real.cos ((1069 / 20 : ℝ) * Real.log 3) ∧ Real.cos ((1069 / 20 : ℝ) * Real.log 3) ≤ -(5641 / 10000) ∧
    (203 / 250 : ℝ) ≤ Real.sin ((1069 / 20 : ℝ) * Real.log 3) ∧ Real.sin ((1069 / 20 : ℝ) * Real.log 3) ≤ 4131 / 5000 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  obtain ⟨hl3_lo, hl3_hi⟩ := log_3_bounds
  let u := (1069 / 20 : ℝ) * Real.log 3 - (37 : ℝ) * Real.pi / 2
  have hshift : (1069 / 20 : ℝ) * Real.log 3 = (u + Real.pi / 2) + (9 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1069 / 20 : ℝ) * Real.log 3) = -Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring, Real.cos_pi_div_two_sub, Real.sin_neg]
  have hsin_eq : Real.sin ((1069 / 20 : ℝ) * Real.log 3) = Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring, Real.sin_pi_div_two_sub, Real.cos_neg]
  have hu_lo : (1503 / 2500 : ℝ) ≤ u := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl3_lo, hl3_hi]
  have hu_hi : u ≤ 3009 / 5000 := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl3_lo, hl3_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 3009 / 5000) (umin := 1503 / 2500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith only [hu_lo])]; exact hu_lo)
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c3_trig_4 :
    (1333 / 5000 : ℝ) ≤ Real.cos ((1069 / 20 : ℝ) * Real.log 4) ∧ Real.cos ((1069 / 20 : ℝ) * Real.log 4) ≤ 2669 / 10000 ∧
    (-(9639 / 10000) : ℝ) ≤ Real.sin ((1069 / 20 : ℝ) * Real.log 4) ∧ Real.sin ((1069 / 20 : ℝ) * Real.log 4) ≤ -(602 / 625) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  let u := (1069 / 20 : ℝ) * Real.log 4 - (47 : ℝ) * Real.pi / 2
  have hshift : (1069 / 20 : ℝ) * Real.log 4 = (u - Real.pi / 2) + (12 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1069 / 20 : ℝ) * Real.log 4) = Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  have hsin_eq : Real.sin ((1069 / 20 : ℝ) * Real.log 4) = -Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.sin_neg, Real.sin_pi_div_two_sub]
  have hu_lo : (2699 / 10000 : ℝ) ≤ u := by dsimp only [u]; rw [hl4]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hu_hi : u ≤ 2701 / 10000 := by dsimp only [u]; rw [hl4]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 2701 / 10000) (umin := 2699 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith only [hu_lo])]; exact hu_lo)
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c3_trig_5 :
    (-(723 / 2000) : ℝ) ≤ Real.cos ((1069 / 20 : ℝ) * Real.log 5) ∧ Real.cos ((1069 / 20 : ℝ) * Real.log 5) ≤ -(3607 / 10000) ∧
    (-(9329 / 10000) : ℝ) ≤ Real.sin ((1069 / 20 : ℝ) * Real.log 5) ∧ Real.sin ((1069 / 20 : ℝ) * Real.log 5) ≤ -(4653 / 5000) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  obtain ⟨hl5_lo, hl5_hi⟩ := log_5_bounds
  let u := (1069 / 20 : ℝ) * Real.log 5 - (55 : ℝ) * Real.pi / 2
  have hshift : (1069 / 20 : ℝ) * Real.log 5 = (u - Real.pi / 2) + (14 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1069 / 20 : ℝ) * Real.log 5) = Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  have hsin_eq : Real.sin ((1069 / 20 : ℝ) * Real.log 5) = -Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.sin_neg, Real.sin_pi_div_two_sub]
  have hu_lo : (-(1849 / 5000) : ℝ) ≤ u := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl5_lo, hl5_hi]
  have hu_hi : u ≤ -(923 / 2500) := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl5_lo, hl5_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 1849 / 5000) (umin := 923 / 2500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonpos (by linarith only [hu_hi])]; linarith only [hu_hi])
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c3_trig_6 :
    (121 / 2500 : ℝ) ≤ Real.cos ((1069 / 20 : ℝ) * Real.log 6) ∧ Real.cos ((1069 / 20 : ℝ) * Real.log 6) ≤ 123 / 2500 ∧
    (9987 / 10000 : ℝ) ≤ Real.sin ((1069 / 20 : ℝ) * Real.log 6) ∧ Real.sin ((1069 / 20 : ℝ) * Real.log 6) ≤ 9989 / 10000 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  obtain ⟨hl3_lo, hl3_hi⟩ := log_3_bounds
  have hl6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  let u := (1069 / 20 : ℝ) * Real.log 6 - (61 : ℝ) * Real.pi / 2
  have hshift : (1069 / 20 : ℝ) * Real.log 6 = (u + Real.pi / 2) + (15 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1069 / 20 : ℝ) * Real.log 6) = -Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring, Real.cos_pi_div_two_sub, Real.sin_neg]
  have hsin_eq : Real.sin ((1069 / 20 : ℝ) * Real.log 6) = Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring, Real.sin_pi_div_two_sub, Real.cos_neg]
  have hu_lo : (-(123 / 2500) : ℝ) ≤ u := by dsimp only [u]; rw [hl6]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl3_lo, hl3_hi]
  have hu_hi : u ≤ -(97 / 2000) := by dsimp only [u]; rw [hl6]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl3_lo, hl3_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 123 / 2500) (umin := 97 / 2000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonpos (by linarith only [hu_hi])]; linarith only [hu_hi])
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c3_trig_7 :
    (-(4721 / 5000) : ℝ) ≤ Real.cos ((1069 / 20 : ℝ) * Real.log 7) ∧ Real.cos ((1069 / 20 : ℝ) * Real.log 7) ≤ -(377 / 400) ∧
    (-(1653 / 5000) : ℝ) ≤ Real.sin ((1069 / 20 : ℝ) * Real.log 7) ∧ Real.sin ((1069 / 20 : ℝ) * Real.log 7) ≤ -(3299 / 10000) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  obtain ⟨hl7_lo, hl7_hi⟩ := log_7_bounds
  let u := (1069 / 20 : ℝ) * Real.log 7 - (66 : ℝ) * Real.pi / 2
  have hshift : (1069 / 20 : ℝ) * Real.log 7 = (u + Real.pi) + (16 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1069 / 20 : ℝ) * Real.log 7) = -Real.cos u := by rw [hshift, cos_add_int_mul_two_pi, Real.cos_add_pi]
  have hsin_eq : Real.sin ((1069 / 20 : ℝ) * Real.log 7) = -Real.sin u := by rw [hshift, sin_add_int_mul_two_pi, Real.sin_add_pi]
  have hu_lo : (3363 / 10000 : ℝ) ≤ u := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl7_lo, hl7_hi]
  have hu_hi : u ≤ 3369 / 10000 := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl7_lo, hl7_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 3369 / 10000) (umin := 3363 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith only [hu_lo])]; exact hu_lo)
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c3_trig_8 :
    (-(1857 / 5000) : ℝ) ≤ Real.cos ((1069 / 20 : ℝ) * Real.log 8) ∧ Real.cos ((1069 / 20 : ℝ) * Real.log 8) ≤ -(371 / 1000) ∧
    (-(1161 / 1250) : ℝ) ≤ Real.sin ((1069 / 20 : ℝ) * Real.log 8) ∧ Real.sin ((1069 / 20 : ℝ) * Real.log 8) ≤ -(1853 / 2000) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  have hl8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  let u := (1069 / 20 : ℝ) * Real.log 8 - (71 : ℝ) * Real.pi / 2
  have hshift : (1069 / 20 : ℝ) * Real.log 8 = (u - Real.pi / 2) + (18 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1069 / 20 : ℝ) * Real.log 8) = Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  have hsin_eq : Real.sin ((1069 / 20 : ℝ) * Real.log 8) = -Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.sin_neg, Real.sin_pi_div_two_sub]
  have hu_lo : (-(761 / 2000) : ℝ) ≤ u := by dsimp only [u]; rw [hl8]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hu_hi : u ≤ -(3803 / 10000) := by dsimp only [u]; rw [hl8]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 761 / 2000) (umin := 3803 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonpos (by linarith only [hu_hi])]; linarith only [hu_hi])
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c3_trig_9 :
    (-(1801 / 5000) : ℝ) ≤ Real.cos ((1069 / 20 : ℝ) * Real.log 9) ∧ Real.cos ((1069 / 20 : ℝ) * Real.log 9) ≤ -(897 / 2500) ∧
    (-(1167 / 1250) : ℝ) ≤ Real.sin ((1069 / 20 : ℝ) * Real.log 9) ∧ Real.sin ((1069 / 20 : ℝ) * Real.log 9) ≤ -(9311 / 10000) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  obtain ⟨hl3_lo, hl3_hi⟩ := log_3_bounds
  have hl9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  let u := (1069 / 20 : ℝ) * Real.log 9 - (75 : ℝ) * Real.pi / 2
  have hshift : (1069 / 20 : ℝ) * Real.log 9 = (u - Real.pi / 2) + (19 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1069 / 20 : ℝ) * Real.log 9) = Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  have hsin_eq : Real.sin ((1069 / 20 : ℝ) * Real.log 9) = -Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.sin_neg, Real.sin_pi_div_two_sub]
  have hu_lo : (-(921 / 2500) : ℝ) ≤ u := by dsimp only [u]; rw [hl9]; linarith only [hpi_lo, hpi_hi, hl3_lo, hl3_hi]
  have hu_hi : u ≤ -(459 / 1250) := by dsimp only [u]; rw [hl9]; linarith only [hpi_lo, hpi_hi, hl3_lo, hl3_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 921 / 2500) (umin := 459 / 1250)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonpos (by linarith only [hu_hi])]; linarith only [hu_hi])
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c3_trig_10 :
    (-(8533 / 10000) : ℝ) ≤ Real.cos ((1069 / 20 : ℝ) * Real.log 10) ∧ Real.cos ((1069 / 20 : ℝ) * Real.log 10) ≤ -(527 / 625) ∧
    (-(2619 / 5000) : ℝ) ≤ Real.sin ((1069 / 20 : ℝ) * Real.log 10) ∧ Real.sin ((1069 / 20 : ℝ) * Real.log 10) ≤ -(2611 / 5000) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  obtain ⟨hl5_lo, hl5_hi⟩ := log_5_bounds
  have hl10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  let u := (1069 / 20 : ℝ) * Real.log 10 - (78 : ℝ) * Real.pi / 2
  have hshift : (1069 / 20 : ℝ) * Real.log 10 = (u + Real.pi) + (19 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1069 / 20 : ℝ) * Real.log 10) = -Real.cos u := by rw [hshift, cos_add_int_mul_two_pi, Real.cos_add_pi]
  have hsin_eq : Real.sin ((1069 / 20 : ℝ) * Real.log 10) = -Real.sin u := by rw [hshift, sin_add_int_mul_two_pi, Real.sin_add_pi]
  have hu_lo : (2753 / 5000 : ℝ) ≤ u := by dsimp only [u]; rw [hl10]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl5_lo, hl5_hi]
  have hu_hi : u ≤ 689 / 1250 := by dsimp only [u]; rw [hl10]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl5_lo, hl5_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 689 / 1250) (umin := 2753 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith only [hu_lo])]; exact hu_lo)
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c3_trig_11 :
    (-(1611 / 2000) : ℝ) ≤ Real.cos ((1069 / 20 : ℝ) * Real.log 11) ∧ Real.cos ((1069 / 20 : ℝ) * Real.log 11) ≤ -(7877 / 10000) ∧
    (1483 / 2500 : ℝ) ≤ Real.sin ((1069 / 20 : ℝ) * Real.log 11) ∧ Real.sin ((1069 / 20 : ℝ) * Real.log 11) ≤ 5959 / 10000 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  obtain ⟨hl11_lo, hl11_hi⟩ := log_11_bounds
  let u := (1069 / 20 : ℝ) * Real.log 11 - (82 : ℝ) * Real.pi / 2
  have hshift : (1069 / 20 : ℝ) * Real.log 11 = (u + Real.pi) + (20 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1069 / 20 : ℝ) * Real.log 11) = -Real.cos u := by rw [hshift, cos_add_int_mul_two_pi, Real.cos_add_pi]
  have hsin_eq : Real.sin ((1069 / 20 : ℝ) * Real.log 11) = -Real.sin u := by rw [hshift, sin_add_int_mul_two_pi, Real.sin_add_pi]
  have hu_lo : (-(6381 / 10000) : ℝ) ≤ u := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl11_lo, hl11_hi]
  have hu_hi : u ≤ -(51 / 80) := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl11_lo, hl11_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 6381 / 10000) (umin := 51 / 80)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonpos (by linarith only [hu_hi])]; linarith only [hu_hi])
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c3_trig_12 :
    (6403 / 10000 : ℝ) ≤ Real.cos ((1069 / 20 : ℝ) * Real.log 12) ∧ Real.cos ((1069 / 20 : ℝ) * Real.log 12) ≤ 6443 / 10000 ∧
    (1857 / 2500 : ℝ) ≤ Real.sin ((1069 / 20 : ℝ) * Real.log 12) ∧ Real.sin ((1069 / 20 : ℝ) * Real.log 12) ≤ 7683 / 10000 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  obtain ⟨hl3_lo, hl3_hi⟩ := log_3_bounds
  have hl12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = 2 ^ (2 : ℕ) * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  let u := (1069 / 20 : ℝ) * Real.log 12 - (85 : ℝ) * Real.pi / 2
  have hshift : (1069 / 20 : ℝ) * Real.log 12 = (u + Real.pi / 2) + (21 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1069 / 20 : ℝ) * Real.log 12) = -Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring, Real.cos_pi_div_two_sub, Real.sin_neg]
  have hsin_eq : Real.sin ((1069 / 20 : ℝ) * Real.log 12) = Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring, Real.sin_pi_div_two_sub, Real.cos_neg]
  have hu_lo : (-(1749 / 2500) : ℝ) ≤ u := by dsimp only [u]; rw [hl12]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl3_lo, hl3_hi]
  have hu_hi : u ≤ -(6989 / 10000) := by dsimp only [u]; rw [hl12]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl3_lo, hl3_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 1749 / 2500) (umin := 6989 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonpos (by linarith only [hu_hi])]; linarith only [hu_hi])
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma norm_zeta_c3_ge : (869 / 1000 : ℝ) ≤ ‖riemannZeta ⟨1, 1069 / 20⟩‖ := by
  let s : ℂ := ⟨1, 1069 / 20⟩
  have hs_pos : 0 < s.re := by simp [s]
  have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.im h; simp [s] at this
  have hEM := riemannZeta_eq_eulerMaclaurin4_from12 hs_pos hs1
  have htrig2 := c3_trig_2
  have htrig3 := c3_trig_3
  have htrig4 := c3_trig_4
  have htrig5 := c3_trig_5
  have htrig6 := c3_trig_6
  have htrig7 := c3_trig_7
  have htrig8 := c3_trig_8
  have htrig9 := c3_trig_9
  have htrig10 := c3_trig_10
  have htrig11 := c3_trig_11
  have htrig12 := c3_trig_12
  let w : ℂ := 12 / (s - 1) + 1 / 2 + s / 144
  have hw_re : w.re = (73 / 144 : ℝ) := by
    dsimp only [w, s]
    simp only [Complex.add_re, Complex.one_re, div_eq_mul_inv, Complex.mul_re,
      Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_im,
      Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  have hw_im : w.im = (451561 / 3078720 : ℝ) := by
    dsimp only [w, s]
    simp only [Complex.add_im, Complex.one_im, div_eq_mul_inv, Complex.mul_im,
      Complex.inv_im, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  let p12 : ℂ := 1 + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) + (4 : ℂ) ^ (-s) + (5 : ℂ) ^ (-s) + (6 : ℂ) ^ (-s) + (7 : ℂ) ^ (-s) + (8 : ℂ) ^ (-s) + (9 : ℂ) ^ (-s) + (10 : ℂ) ^ (-s) + (11 : ℂ) ^ (-s) + (12 : ℂ) ^ (-s) * w
  have hp12_re : (859 / 1000 : ℝ) ≤ p12.re := by
    have hre : p12.re = 1 + (1 / 2 : ℝ) * Real.cos ((1069 / 20 : ℝ) * Real.log 2) +
        (1 / 3 : ℝ) * Real.cos ((1069 / 20 : ℝ) * Real.log 3) +
        (1 / 4 : ℝ) * Real.cos ((1069 / 20 : ℝ) * Real.log 4) +
        (1 / 5 : ℝ) * Real.cos ((1069 / 20 : ℝ) * Real.log 5) +
        (1 / 6 : ℝ) * Real.cos ((1069 / 20 : ℝ) * Real.log 6) +
        (1 / 7 : ℝ) * Real.cos ((1069 / 20 : ℝ) * Real.log 7) +
        (1 / 8 : ℝ) * Real.cos ((1069 / 20 : ℝ) * Real.log 8) +
        (1 / 9 : ℝ) * Real.cos ((1069 / 20 : ℝ) * Real.log 9) +
        (1 / 10 : ℝ) * Real.cos ((1069 / 20 : ℝ) * Real.log 10) +
        (1 / 11 : ℝ) * Real.cos ((1069 / 20 : ℝ) * Real.log 11) +
        (1 / 12 : ℝ) * (Real.cos ((1069 / 20 : ℝ) * Real.log 12) * w.re + Real.sin ((1069 / 20 : ℝ) * Real.log 12) * w.im) := by
      dsimp only [p12]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re]
      have c2 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 2) s
      have c3 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 3) s
      have c4 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 4) s
      have c5 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 5) s
      have c6 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 6) s
      have c7 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 7) s
      have c8 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 8) s
      have c9 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 9) s
      have c10 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 10) s
      have c11 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 11) s
      have c12 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 12) s
      have s12 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 12) s
      simp only [s] at c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 s12
      have rp2 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
      have rp3 : (3 : ℝ) ^ (-(1 : ℝ)) = 1 / 3 := by rw [Real.rpow_neg_one]; norm_num
      have rp4 : (4 : ℝ) ^ (-(1 : ℝ)) = 1 / 4 := by rw [Real.rpow_neg_one]; norm_num
      have rp5 : (5 : ℝ) ^ (-(1 : ℝ)) = 1 / 5 := by rw [Real.rpow_neg_one]; norm_num
      have rp6 : (6 : ℝ) ^ (-(1 : ℝ)) = 1 / 6 := by rw [Real.rpow_neg_one]; norm_num
      have rp7 : (7 : ℝ) ^ (-(1 : ℝ)) = 1 / 7 := by rw [Real.rpow_neg_one]; norm_num
      have rp8 : (8 : ℝ) ^ (-(1 : ℝ)) = 1 / 8 := by rw [Real.rpow_neg_one]; norm_num
      have rp9 : (9 : ℝ) ^ (-(1 : ℝ)) = 1 / 9 := by rw [Real.rpow_neg_one]; norm_num
      have rp10 : (10 : ℝ) ^ (-(1 : ℝ)) = 1 / 10 := by rw [Real.rpow_neg_one]; norm_num
      have rp11 : (11 : ℝ) ^ (-(1 : ℝ)) = 1 / 11 := by rw [Real.rpow_neg_one]; norm_num
      have rp12 : (12 : ℝ) ^ (-(1 : ℝ)) = 1 / 12 := by rw [Real.rpow_neg_one]; norm_num
      rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, rp2] at c2
      rw [show ((3 : ℝ) : ℂ) = (3 : ℂ) by norm_num, rp3] at c3
      rw [show ((4 : ℝ) : ℂ) = (4 : ℂ) by norm_num, rp4] at c4
      rw [show ((5 : ℝ) : ℂ) = (5 : ℂ) by norm_num, rp5] at c5
      rw [show ((6 : ℝ) : ℂ) = (6 : ℂ) by norm_num, rp6] at c6
      rw [show ((7 : ℝ) : ℂ) = (7 : ℂ) by norm_num, rp7] at c7
      rw [show ((8 : ℝ) : ℂ) = (8 : ℂ) by norm_num, rp8] at c8
      rw [show ((9 : ℝ) : ℂ) = (9 : ℂ) by norm_num, rp9] at c9
      rw [show ((10 : ℝ) : ℂ) = (10 : ℂ) by norm_num, rp10] at c10
      rw [show ((11 : ℝ) : ℂ) = (11 : ℂ) by norm_num, rp11] at c11
      rw [show ((12 : ℝ) : ℂ) = (12 : ℂ) by norm_num, rp12] at c12 s12
      rw [c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, s12]; ring
    rw [hre, hw_re, hw_im]
    linarith only [htrig2.1, htrig2.2.1, htrig3.1, htrig3.2.1, htrig4.1, htrig4.2.1, htrig5.1, htrig5.2.1, htrig6.1, htrig6.2.1, htrig7.1, htrig7.2.1, htrig8.1, htrig8.2.1, htrig9.1, htrig9.2.1, htrig10.1, htrig10.2.1, htrig11.1, htrig11.2.1, htrig12.1, htrig12.2.1, htrig12.2.2.1, htrig12.2.2.2]
  have hp12_im : (263 / 500 : ℝ) ≤ p12.im := by
    have him : p12.im = -((1 / 2 : ℝ) * Real.sin ((1069 / 20 : ℝ) * Real.log 2)) -
        (1 / 3 : ℝ) * Real.sin ((1069 / 20 : ℝ) * Real.log 3) -
        (1 / 4 : ℝ) * Real.sin ((1069 / 20 : ℝ) * Real.log 4) -
        (1 / 5 : ℝ) * Real.sin ((1069 / 20 : ℝ) * Real.log 5) -
        (1 / 6 : ℝ) * Real.sin ((1069 / 20 : ℝ) * Real.log 6) -
        (1 / 7 : ℝ) * Real.sin ((1069 / 20 : ℝ) * Real.log 7) -
        (1 / 8 : ℝ) * Real.sin ((1069 / 20 : ℝ) * Real.log 8) -
        (1 / 9 : ℝ) * Real.sin ((1069 / 20 : ℝ) * Real.log 9) -
        (1 / 10 : ℝ) * Real.sin ((1069 / 20 : ℝ) * Real.log 10) -
        (1 / 11 : ℝ) * Real.sin ((1069 / 20 : ℝ) * Real.log 11) +
        (1 / 12 : ℝ) * (Real.cos ((1069 / 20 : ℝ) * Real.log 12) * w.im - Real.sin ((1069 / 20 : ℝ) * Real.log 12) * w.re) := by
      dsimp only [p12]
      simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im]
      have s2 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 2) s
      have s3 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 3) s
      have s4 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 4) s
      have s5 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 5) s
      have s6 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 6) s
      have s7 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 7) s
      have s8 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 8) s
      have s9 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 9) s
      have s10 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 10) s
      have s11 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 11) s
      have s12 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 12) s
      have c12 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 12) s
      simp only [s] at s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 c12
      have rp2 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
      have rp3 : (3 : ℝ) ^ (-(1 : ℝ)) = 1 / 3 := by rw [Real.rpow_neg_one]; norm_num
      have rp4 : (4 : ℝ) ^ (-(1 : ℝ)) = 1 / 4 := by rw [Real.rpow_neg_one]; norm_num
      have rp5 : (5 : ℝ) ^ (-(1 : ℝ)) = 1 / 5 := by rw [Real.rpow_neg_one]; norm_num
      have rp6 : (6 : ℝ) ^ (-(1 : ℝ)) = 1 / 6 := by rw [Real.rpow_neg_one]; norm_num
      have rp7 : (7 : ℝ) ^ (-(1 : ℝ)) = 1 / 7 := by rw [Real.rpow_neg_one]; norm_num
      have rp8 : (8 : ℝ) ^ (-(1 : ℝ)) = 1 / 8 := by rw [Real.rpow_neg_one]; norm_num
      have rp9 : (9 : ℝ) ^ (-(1 : ℝ)) = 1 / 9 := by rw [Real.rpow_neg_one]; norm_num
      have rp10 : (10 : ℝ) ^ (-(1 : ℝ)) = 1 / 10 := by rw [Real.rpow_neg_one]; norm_num
      have rp11 : (11 : ℝ) ^ (-(1 : ℝ)) = 1 / 11 := by rw [Real.rpow_neg_one]; norm_num
      have rp12 : (12 : ℝ) ^ (-(1 : ℝ)) = 1 / 12 := by rw [Real.rpow_neg_one]; norm_num
      rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, rp2] at s2
      rw [show ((3 : ℝ) : ℂ) = (3 : ℂ) by norm_num, rp3] at s3
      rw [show ((4 : ℝ) : ℂ) = (4 : ℂ) by norm_num, rp4] at s4
      rw [show ((5 : ℝ) : ℂ) = (5 : ℂ) by norm_num, rp5] at s5
      rw [show ((6 : ℝ) : ℂ) = (6 : ℂ) by norm_num, rp6] at s6
      rw [show ((7 : ℝ) : ℂ) = (7 : ℂ) by norm_num, rp7] at s7
      rw [show ((8 : ℝ) : ℂ) = (8 : ℂ) by norm_num, rp8] at s8
      rw [show ((9 : ℝ) : ℂ) = (9 : ℂ) by norm_num, rp9] at s9
      rw [show ((10 : ℝ) : ℂ) = (10 : ℂ) by norm_num, rp10] at s10
      rw [show ((11 : ℝ) : ℂ) = (11 : ℂ) by norm_num, rp11] at s11
      rw [show ((12 : ℝ) : ℂ) = (12 : ℂ) by norm_num, rp12] at c12 s12
      rw [s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, c12]; ring
    rw [him, hw_re, hw_im]
    linarith only [htrig2.2.2.1, htrig2.2.2.2, htrig3.2.2.1, htrig3.2.2.2, htrig4.2.2.1, htrig4.2.2.2, htrig5.2.2.1, htrig5.2.2.2, htrig6.2.2.1, htrig6.2.2.2, htrig7.2.2.1, htrig7.2.2.2, htrig8.2.2.1, htrig8.2.2.2, htrig9.2.2.1, htrig9.2.2.2, htrig10.2.2.1, htrig10.2.2.2, htrig11.2.2.1, htrig11.2.2.2, htrig12.2.2.1, htrig12.2.2.2, htrig12.1, htrig12.2.1]
  have hp12_norm : (1007 / 1000 : ℝ) ≤ ‖p12‖ := by
    have hsq : (1007 / 1000 : ℝ) ^ 2 ≤ ‖p12‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith only [hp12_re, hp12_im]
    nlinarith only [hsq, norm_nonneg p12]
  have hrem : ‖(s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail12 s‖ ≤ 69 / 500 := by
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have hc12 := norm_cTerm4Tail12_le hs_pos
    have h12pow : (12 : ℝ) ^ (-(s.re + 3)) = 1 / 20736 := by
      rw [show -(s.re + 3 : ℝ) = ((-4 : ℤ) : ℝ) by simp [s]; norm_num, Real.rpow_intCast]
      norm_num
    rw [h12pow] at hc12
    have hn0 : ‖s‖ ≤ 107 / 2 := by
      have hsq : ‖s‖ ^ 2 ≤ (107 / 2 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; norm_num
      nlinarith only [hsq, norm_nonneg s]
    have hn1 : ‖s + 1‖ ≤ 107 / 2 := by
      have hsq : ‖s + 1‖ ^ 2 ≤ (107 / 2 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; norm_num
      nlinarith only [hsq, norm_nonneg (s + 1)]
    have hn2 : ‖s + 2‖ ≤ 268 / 5 := by
      have hsq : ‖s + 2‖ ^ 2 ≤ (268 / 5 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; norm_num
      nlinarith only [hsq, norm_nonneg (s + 2)]
    have hn3 : ‖s + 3‖ ≤ 268 / 5 := by
      have hsq : ‖s + 3‖ ^ 2 ≤ (268 / 5 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; norm_num
      nlinarith only [hsq, norm_nonneg (s + 3)]
    have hprod : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤ (107 / 2) * (107 / 2) * (268 / 5) * (268 / 5) := by
      have p01 := mul_le_mul hn0 hn1 (norm_nonneg _) (by norm_num)
      have p23 := mul_le_mul hn2 hn3 (norm_nonneg _) (by norm_num)
      have hp := mul_le_mul p01 p23 (by positivity) (by positivity)
      linarith only [hp]
    have hc12' : ‖cTerm4Tail12 s‖ ≤ (1 / 120) * (1 / 20736) := by
      have hre : 30 * (s.re + 3) = 120 := by simp [s]; norm_num
      rw [hre] at hc12
      exact hc12
    have hmul := mul_le_mul (div_le_div_of_nonneg_right hprod (by norm_num : (0 : ℝ) ≤ 24))
      hc12' (norm_nonneg _) (by positivity)
    linarith only [hmul]
  have htri := norm_sub_norm_le p12 ((s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail12 s)
  change (869 / 1000 : ℝ) ≤ ‖riemannZeta s‖
  rw [hEM]
  change (869 / 1000 : ℝ) ≤ ‖p12 - (s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail12 s‖
  linarith only [hp12_norm, hrem, htri]

private lemma disk3_hbound :
    ((IubC1 (19 / 5) - 1 / 2) / 2) * (Real.log (1069 / 20 / 2) - Real.log Real.pi) +
    ((1 / 8) + (3 / 4) * ((19 / 5 : ℝ) / 2) * (2 / Real.pi) +
      (3 / 2) * ((19 / 5 : ℝ) / 2) ^ 2 * (1 / 2) +
      ((19 / 5 : ℝ) / 2) ^ 3 * (4 / (3 * Real.pi))) / (6 * ((1069 / 20 - 19 / 5 : ℝ) / 2) ^ 2) +
    (1 / 4) * (Real.log (1069 / 20 / 2) - (1 / 2) * Real.log ((1069 / 20 / 2 : ℝ) ^ 2 - ((19 / 5 : ℝ) / 2) ^ 2)) +
    (IubC1 (19 / 5) + 1) / (4 * ((1069 / 20 - 19 / 5 : ℝ) / 2)) +
    (1 / 2) * Real.exp (-Real.pi * (1069 / 20)) +
    ((1 / 4) * Real.log (113 / 100) + (1 / 8) * Real.log (7 / 5) +
      (1 / 8) * Real.log (369 / 100) + (1 / 16) * Real.log (15 / 2) +
      (1 / 16) * Real.log (641 / 100) + (1 / 8) * Real.log (61 / 25) +
      (1 / 4) * Real.log (33 / 25)) -
    Real.log (869 / 1000) < Real.log ((19 / 5 : ℝ) ^ 2 / (149 / 200)) := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hinv_pi_lo : (10000 / 31416 : ℝ) < 1 / Real.pi := by
    have h1 : (10000 / 31416 : ℝ) = 1 / (31416 / 10000) := by norm_num
    rw [h1]; exact one_div_lt_one_div_of_lt Real.pi_pos hpi_hi
  have hinv_pi_hi : 1 / Real.pi < 10000 / 31415 := by
    have h1 : (10000 / 31415 : ℝ) = 1 / (31415 / 10000) := by norm_num
    rw [h1]; exact one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 31415 / 10000) hpi_lo
  have hIub_hi : IubC1 (19 / 5) < 2441 / 1000 := by
    dsimp only [IubC1]
    have hc : (2 * (19 / 5 : ℝ) + 1 / (4 * (19 / 5 : ℝ)) + 1 / (32 * (19 / 5 : ℝ) ^ 3)) = 8413369 / 1097440 := by norm_num
    have hdiv : (8413369 / 1097440 : ℝ) / Real.pi = (8413369 / 1097440 : ℝ) * (1 / Real.pi) := by ring
    rw [hc, hdiv]
    linarith only [hinv_pi_hi]
  have hIub_lo : (1 / 2 : ℝ) < IubC1 (19 / 5) := by
    dsimp only [IubC1]
    have hc : (2 * (19 / 5 : ℝ) + 1 / (4 * (19 / 5 : ℝ)) + 1 / (32 * (19 / 5 : ℝ) ^ 3)) = 8413369 / 1097440 := by norm_num
    have hdiv : (8413369 / 1097440 : ℝ) / Real.pi = (8413369 / 1097440 : ℝ) * (1 / Real.pi) := by ring
    rw [hc, hdiv]
    linarith only [hinv_pi_lo]
  have hlpi : (143 / 125 : ℝ) < Real.log Real.pi := by
    have h1 : (143 / 125 : ℝ) < Real.log (31415 / 10000) :=
      lt_log_of_exp_div_lt (k := 2) (r := 443 / 250) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
    exact h1.trans (Real.log_lt_log (by norm_num) hpi_lo)
  have hlt0 : Real.log (1069 / 20 / 2 : ℝ) < 3287 / 1000 := by
    rw [show (1069 / 20 / 2 : ℝ) = 1069 / 40 by norm_num]
    exact log_lt_of_exp_div_gt (k := 3) (r := 299 / 100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hldiff : (1313 / 200 : ℝ) < Real.log ((1069 / 20 / 2 : ℝ) ^ 2 - ((19 / 5 : ℝ) / 2) ^ 2) := by
    rw [show (1069 / 20 / 2 : ℝ) ^ 2 - ((19 / 5 : ℝ) / 2) ^ 2 = 227397 / 320 by norm_num]
    exact lt_log_of_exp_div_lt (k := 7) (r := 25547 / 10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hlM1 : Real.log (113 / 100 : ℝ) < 31 / 250 :=
    log_lt_of_exp_div_gt (k := 1) (r := 283 / 250) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM2 : Real.log (7 / 5 : ℝ) < 169 / 500 :=
    log_lt_of_exp_div_gt (k := 1) (r := 701 / 500) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM3 : Real.log (369 / 100 : ℝ) < 1307 / 1000 :=
    log_lt_of_exp_div_gt (k := 1) (r := 923 / 250) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM4 : Real.log (15 / 2 : ℝ) < 252 / 125 :=
    log_lt_of_exp_div_gt (k := 2) (r := 2739 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM5 : Real.log (641 / 100 : ℝ) < 1859 / 1000 :=
    log_lt_of_exp_div_gt (k := 2) (r := 2533 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM6 : Real.log (61 / 25 : ℝ) < 893 / 1000 :=
    log_lt_of_exp_div_gt (k := 1) (r := 1221 / 500) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM7 : Real.log (33 / 25 : ℝ) < 279 / 1000 :=
    log_lt_of_exp_div_gt (k := 1) (r := 1321 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlzc : (-(71 / 500) : ℝ) < Real.log (869 / 1000) := by
    have hinv : Real.log (1000 / 869 : ℝ) < 71 / 500 :=
      log_lt_of_exp_div_gt (k := 1) (r := 144 / 125) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
    have heq : Real.log (869 / 1000 : ℝ) = -Real.log (1000 / 869 : ℝ) := by
      rw [show (869 / 1000 : ℝ) = (1000 / 869 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith only [hinv, heq]
  have hlr : (2963 / 1000 : ℝ) < Real.log ((19 / 5 : ℝ) ^ 2 / (149 / 200)) := by
    rw [show (19 / 5 : ℝ) ^ 2 / (149 / 200) = 2888 / 149 by norm_num]
    exact lt_log_of_exp_div_lt (k := 3) (r := 537 / 200) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hexp : Real.exp (-Real.pi * (1069 / 20)) < 1 / 1000 := by
    rw [show -Real.pi * (1069 / 20) = -(Real.pi * (1069 / 20)) by ring, Real.exp_neg,
      inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have h1 : (1000 : ℝ) < Real.exp 10 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 9
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have h2 : Real.exp 10 < Real.exp (Real.pi * (1069 / 20)) := Real.exp_lt_exp.mpr (by linarith only [hpi_lo])
    norm_num
    linarith only [h1, h2]
  have hlog_sub_pos : 0 < Real.log (1069 / 20 / 2 : ℝ) - Real.log Real.pi := by
    have hlt : Real.pi < (1069 / 20 / 2 : ℝ) := by linarith only [hpi_hi]
    linarith [Real.log_lt_log Real.pi_pos hlt]
  have hmain : ((IubC1 (19 / 5) - 1 / 2) / 2) * (Real.log (1069 / 20 / 2 : ℝ) - Real.log Real.pi) <
      ((2441 / 1000 - 1 / 2) / 2) * (3287 / 1000 - 143 / 125) :=
    mul_lt_mul'' (by linarith only [hIub_hi]) (by linarith only [hlt0, hlpi])
      (by linarith only [hIub_lo]) hlog_sub_pos.le
  have hd2 : (2 : ℝ) / Real.pi = 2 * (1 / Real.pi) := by ring
  have hd3 : (4 : ℝ) / (3 * Real.pi) = (4 / 3 : ℝ) * (1 / Real.pi) := by ring
  have ht1 : ((1 / 8) + (3 / 4) * ((19 / 5 : ℝ) / 2) * (2 / Real.pi) +
      (3 / 2) * ((19 / 5 : ℝ) / 2) ^ 2 * (1 / 2) +
      ((19 / 5 : ℝ) / 2) ^ 3 * (4 / (3 * Real.pi))) / (6 * ((1069 / 20 - 19 / 5 : ℝ) / 2) ^ 2) < 1 / 500 := by
    rw [div_lt_iff₀ (by norm_num), hd2, hd3]
    linarith only [hinv_pi_hi]
  have ht2 : (IubC1 (19 / 5) + 1) / (4 * ((1069 / 20 - 19 / 5 : ℝ) / 2)) < 7 / 200 := by
    rw [div_lt_iff₀ (by norm_num)]
    linarith only [hIub_hi]
  linarith only [hmain, ht1, ht2, hlt0, hldiff, hlM1, hlM2, hlM3, hlM4, hlM5, hlM6, hlM7, hlzc, hlr, hexp]

private lemma disk3_cm_norm (θ : ℝ) :
    ‖circleReflC1 (1069 / 20) (19 / 5) θ‖ ≤ 115 / 2 ∧
    ‖circleReflC1 (1069 / 20) (19 / 5) θ + 1‖ ≤ 288 / 5 ∧
    ‖circleReflC1 (1069 / 20) (19 / 5) θ + 2‖ ≤ 577 / 10 ∧
    ‖circleReflC1 (1069 / 20) (19 / 5) θ + 3‖ ≤ 289 / 5 ∧
    (993 / 20 : ℝ) ≤ (circleReflC1 (1069 / 20) (19 / 5) θ).im := by
  set z := circleReflC1 (1069 / 20) (19 / 5) θ
  have hzre_lo : (1 / 2 : ℝ) ≤ z.re := by
    simp only [z, circleReflC1]; linarith [abs_nonneg (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)]
  have hzre_hi : z.re ≤ 24 / 5 := by
    simp only [z, circleReflC1]
    have htri : |1 / 2 + (19 / 5 : ℝ) * Real.cos θ| ≤ 1 / 2 + (19 / 5 : ℝ) := by
      have h1 : |1 / 2 + (19 / 5 : ℝ) * Real.cos θ| ≤ |1 / 2| + |(19 / 5 : ℝ) * Real.cos θ| := abs_add_le _ _
      have habs_half : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [habs_half, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 19 / 5)] at h1
      nlinarith [Real.abs_cos_le_one θ]
    linarith
  have hzim_hi : z.im ≤ 229 / 4 := by
    simp only [z, circleReflC1]; nlinarith [Real.sin_le_one θ]
  have hzim_lo : (993 / 20 : ℝ) ≤ z.im := by
    simp only [z, circleReflC1]; nlinarith [Real.neg_one_le_sin θ]
  refine ⟨?_, ?_, ?_, ?_, hzim_lo⟩
  · have : ‖z‖ ^ 2 ≤ (115 / 2 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
    nlinarith [norm_nonneg z]
  · have : ‖z + 1‖ ^ 2 ≤ (288 / 5 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    nlinarith [norm_nonneg (z + 1)]
  · have : ‖z + 2‖ ^ 2 ≤ (577 / 10 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    nlinarith [norm_nonneg (z + 2)]
  · have : ‖z + 3‖ ^ 2 ≤ (289 / 5 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    nlinarith [norm_nonneg (z + 3)]

private lemma disk3_band1 : ∀ θ ∈ Icc (-Real.pi / 4) (Real.pi / 4),
    ‖riemannZeta (circleReflC1 (1069 / 20) (19 / 5) θ)‖ ≤ 113 / 100 := by
  intro θ hθ
  have hre : (18 / 5 : ℝ) ≤ (circleReflC1 (1069 / 20) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos (Real.pi / 4) ≤ Real.cos θ := by
      rw [← Real.cos_abs θ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩)
    have habs := le_abs_self (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_pi_div_four_gt]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk3_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 18 / 5) (t_lo := 993 / 20) (S0 := 115 / 2)
    (S1 := 288 / 5) (S2 := 577 / 10) (S3 := 289 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 18 / 5) (r := 83 / 1000) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 18 / 5) (r := 1 / 50) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 18 / 5) (r := 7 / 1000) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 18 / 5) (r := 1 / 250) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 18 / 5) (r := 1 / 500) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 18 / 5) (r := 1 / 1000) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 18 / 5) (r := 1 / 1000) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8s : (8 : ℝ) ^ (-(((18 / 5 : ℝ)) + 3)) = (8 : ℝ) ^ (-(18 / 5 : ℝ)) / 512 := by
    rw [show -(((18 / 5 : ℝ)) + 3) = -(18 / 5 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  linarith only [h, h2, h3, h4, h5, h6, h7, h8]

private lemma disk3_band2 : ∀ θ ∈ Icc (-3 * Real.pi / 8) (3 * Real.pi / 8),
    Real.pi / 4 ≤ |θ| → ‖riemannZeta (circleReflC1 (1069 / 20) (19 / 5) θ)‖ ≤ 7 / 5 := by
  intro θ hθ _
  have hre : (12 / 5 : ℝ) ≤ (circleReflC1 (1069 / 20) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos (3 * Real.pi / 8) ≤ Real.cos θ := by
      rw [← Real.cos_abs θ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩)
    have habs := le_abs_self (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_three_pi_div_eight_ge]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk3_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 12 / 5) (t_lo := 993 / 20) (S0 := 115 / 2)
    (S1 := 288 / 5) (S2 := 577 / 10) (S3 := 289 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 12 / 5) (r := 19 / 100) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 12 / 5) (r := 9 / 125) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 12 / 5) (r := 9 / 250) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 12 / 5) (r := 11 / 500) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 12 / 5) (r := 7 / 500) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 12 / 5) (r := 1 / 100) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 12 / 5) (r := 7 / 1000) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8s : (8 : ℝ) ^ (-(((12 / 5 : ℝ)) + 3)) = (8 : ℝ) ^ (-(12 / 5 : ℝ)) / 512 := by
    rw [show -(((12 / 5 : ℝ)) + 3) = -(12 / 5 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  linarith only [h, h2, h3, h4, h5, h6, h7, h8]

private lemma disk3_band3 : ∀ θ ∈ Icc (-Real.pi / 2) (Real.pi / 2),
    3 * Real.pi / 8 ≤ |θ| → ‖riemannZeta (circleReflC1 (1069 / 20) (19 / 5) θ)‖ ≤ 369 / 100 := by
  intro θ hθ _
  have hre : (1 : ℝ) ≤ (circleReflC1 (1069 / 20) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
    have habs := le_abs_self (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk3_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 1) (t_lo := 993 / 20) (S0 := 115 / 2)
    (S1 := 288 / 5) (S2 := 577 / 10) (S3 := 289 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  have h3 : (3 : ℝ) ^ (-(1 : ℝ)) = 1 / 3 := by rw [Real.rpow_neg_one]; norm_num
  have h4 : (4 : ℝ) ^ (-(1 : ℝ)) = 1 / 4 := by rw [Real.rpow_neg_one]; norm_num
  have h5 : (5 : ℝ) ^ (-(1 : ℝ)) = 1 / 5 := by rw [Real.rpow_neg_one]; norm_num
  have h6 : (6 : ℝ) ^ (-(1 : ℝ)) = 1 / 6 := by rw [Real.rpow_neg_one]; norm_num
  have h7 : (7 : ℝ) ^ (-(1 : ℝ)) = 1 / 7 := by rw [Real.rpow_neg_one]; norm_num
  have h8 : (8 : ℝ) ^ (-(1 : ℝ)) = 1 / 8 := by rw [Real.rpow_neg_one]; norm_num
  have h8s : (8 : ℝ) ^ (-(((1 : ℝ)) + 3)) = (8 : ℝ) ^ (-(1 : ℝ)) / 512 := by
    rw [show -(((1 : ℝ)) + 3) = -(1 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  rw [h2, h3, h4, h5, h6, h7, h8] at h
  linarith only [h]

private lemma disk3_band4 : ∀ θ ∈ Icc (-9 * Real.pi / 16) (9 * Real.pi / 16),
    Real.pi / 2 ≤ |θ| → ‖riemannZeta (circleReflC1 (1069 / 20) (19 / 5) θ)‖ ≤ 15 / 2 := by
  intro θ _ _
  have hre : (1 / 2 : ℝ) ≤ (circleReflC1 (1069 / 20) (19 / 5) θ).re := by
    simp only [circleReflC1]
    linarith [abs_nonneg (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk3_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 1 / 2) (t_lo := 993 / 20) (S0 := 115 / 2)
    (S1 := 288 / 5) (S2 := 577 / 10) (S3 := 289 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 1 / 2) (r := 177 / 250) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 1 / 2) (r := 289 / 500) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    have := rpow_neg_half_bounds (n := 4) (lo := 1 / 2) (hi := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 1 / 2) (r := 56 / 125) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 1 / 2) (r := 409 / 1000) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 1 / 2) (r := 189 / 500) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 1 / 2) (r := 177 / 500) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8s : (8 : ℝ) ^ (-(((1 / 2 : ℝ)) + 3)) = (8 : ℝ) ^ (-(1 / 2 : ℝ)) / 512 := by
    rw [show -(((1 / 2 : ℝ)) + 3) = -(1 / 2 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  rw [h4] at h
  linarith only [h, h2, h3, h5, h6, h7, h8]

private lemma disk3_band5 : ∀ θ ∈ Icc (-5 * Real.pi / 8) (5 * Real.pi / 8),
    9 * Real.pi / 16 ≤ |θ| → ‖riemannZeta (circleReflC1 (1069 / 20) (19 / 5) θ)‖ ≤ 641 / 100 := by
  intro θ hθ hlo
  have hre : (3 / 5 : ℝ) ≤ (circleReflC1 (1069 / 20) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos θ ≤ -Real.cos (7 * Real.pi / 16) := by
      rw [← Real.cos_abs θ, ← Real.cos_pi_sub (7 * Real.pi / 16)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩)
        (by linarith [hlo])
    have habs := neg_le_abs (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_seven_pi_div_sixteen_ge]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk3_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 3 / 5) (t_lo := 993 / 20) (S0 := 115 / 2)
    (S1 := 288 / 5) (S2 := 577 / 10) (S3 := 289 / 5)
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
  have h8s : (8 : ℝ) ^ (-(((3 / 5 : ℝ)) + 3)) = (8 : ℝ) ^ (-(3 / 5 : ℝ)) / 512 := by
    rw [show -(((3 / 5 : ℝ)) + 3) = -(3 / 5 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  linarith only [h, h2, h3, h4, h5, h6, h7, h8]

private lemma disk3_band6 : ∀ θ ∈ Icc (-3 * Real.pi / 4) (3 * Real.pi / 4),
    5 * Real.pi / 8 ≤ |θ| → ‖riemannZeta (circleReflC1 (1069 / 20) (19 / 5) θ)‖ ≤ 61 / 25 := by
  intro θ hθ hlo
  have hre : (7 / 5 : ℝ) ≤ (circleReflC1 (1069 / 20) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos θ ≤ -Real.cos (3 * Real.pi / 8) := by
      rw [← Real.cos_abs θ, ← Real.cos_pi_sub (3 * Real.pi / 8)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩)
        (by linarith [hlo])
    have habs := neg_le_abs (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_three_pi_div_eight_ge]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk3_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 7 / 5) (t_lo := 993 / 20) (S0 := 115 / 2)
    (S1 := 288 / 5) (S2 := 577 / 10) (S3 := 289 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 7 / 5) (r := 379 / 1000) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 7 / 5) (r := 43 / 200) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 7 / 5) (r := 18 / 125) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 7 / 5) (r := 53 / 500) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 7 / 5) (r := 41 / 500) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 7 / 5) (r := 33 / 500) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 7 / 5) (r := 11 / 200) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8s : (8 : ℝ) ^ (-(((7 / 5 : ℝ)) + 3)) = (8 : ℝ) ^ (-(7 / 5 : ℝ)) / 512 := by
    rw [show -(((7 / 5 : ℝ)) + 3) = -(7 / 5 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  linarith only [h, h2, h3, h4, h5, h6, h7, h8]

private lemma disk3_band7 : ∀ θ ∈ Icc (-Real.pi) Real.pi,
    3 * Real.pi / 4 ≤ |θ| → ‖riemannZeta (circleReflC1 (1069 / 20) (19 / 5) θ)‖ ≤ 33 / 25 := by
  intro θ hθ hlo
  have hre : (13 / 5 : ℝ) ≤ (circleReflC1 (1069 / 20) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos θ ≤ -Real.cos (Real.pi / 4) := by
      rw [← Real.cos_abs θ, ← Real.cos_pi_sub (Real.pi / 4)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩)
        (by linarith [hlo])
    have habs := neg_le_abs (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_pi_div_four_gt]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk3_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 13 / 5) (t_lo := 993 / 20) (S0 := 115 / 2)
    (S1 := 288 / 5) (S2 := 577 / 10) (S3 := 289 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 13 / 5) (r := 33 / 200) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 13 / 5) (r := 29 / 500) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 13 / 5) (r := 7 / 250) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 13 / 5) (r := 2 / 125) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 13 / 5) (r := 1 / 100) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 13 / 5) (r := 7 / 1000) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 13 / 5) (r := 1 / 200) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8s : (8 : ℝ) ^ (-(((13 / 5 : ℝ)) + 3)) = (8 : ℝ) ^ (-(13 / 5 : ℝ)) / 512 := by
    rw [show -(((13 / 5 : ℝ)) + 3) = -(13 / 5 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  linarith only [h, h2, h3, h4, h5, h6, h7, h8]

private lemma disk3_zero_free {ρ : ℂ} (hρ_gt : 1 / 2 < ρ.re) (hρ_lt : ρ.re < 1)
    (him_gt : 2641 / 50 < ρ.im) (him_le : ρ.im ≤ 5407 / 100) : riemannZeta ρ ≠ 0 := by
  have him_abs : |ρ.im - (1069 / 20)| ≤ 63 / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact jensen_disk_zero_free_c1 (t₀ := 1069 / 20) (R := 19 / 5) (P₀ := 149 / 200) (h := 63 / 100)
    (M₁ := 113 / 100) (M₂ := 7 / 5) (M₃ := 369 / 100) (M₄ := 15 / 2)
    (M₅ := 641 / 100) (M₆ := 61 / 25) (M₇ := 33 / 25) (zc := 869 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_zeta_c3_ge disk3_band1 disk3_band2 disk3_band3 disk3_band4
    disk3_band5 disk3_band6 disk3_band7 disk3_hbound hρ_gt hρ_lt him_abs


private lemma c4_trig_2 :
    (2231 / 2500 : ℝ) ≤ Real.cos ((1101 / 20 : ℝ) * Real.log 2) ∧ Real.cos ((1101 / 20 : ℝ) * Real.log 2) ≤ 2243 / 2500 ∧
    (4423 / 10000 : ℝ) ≤ Real.sin ((1101 / 20 : ℝ) * Real.log 2) ∧ Real.sin ((1101 / 20 : ℝ) * Real.log 2) ≤ 4429 / 10000 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  let u := (1101 / 20 : ℝ) * Real.log 2 - (24 : ℝ) * Real.pi / 2
  have hshift : (1101 / 20 : ℝ) * Real.log 2 = u + (6 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1101 / 20 : ℝ) * Real.log 2) = Real.cos u := by rw [hshift, cos_add_int_mul_two_pi]
  have hsin_eq : Real.sin ((1101 / 20 : ℝ) * Real.log 2) = Real.sin u := by rw [hshift, sin_add_int_mul_two_pi]
  have hu_lo : (2293 / 5000 : ℝ) ≤ u := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hu_hi : u ≤ 4587 / 10000 := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 4587 / 10000) (umin := 2293 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith only [hu_lo])]; exact hu_lo)
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c4_trig_3 :
    (-(7057 / 10000) : ℝ) ≤ Real.cos ((1101 / 20 : ℝ) * Real.log 3) ∧ Real.cos ((1101 / 20 : ℝ) * Real.log 3) ≤ -(6993 / 10000) ∧
    (-(3569 / 5000) : ℝ) ≤ Real.sin ((1101 / 20 : ℝ) * Real.log 3) ∧ Real.sin ((1101 / 20 : ℝ) * Real.log 3) ≤ -(3371 / 5000) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  obtain ⟨hl3_lo, hl3_hi⟩ := log_3_bounds
  let u := (1101 / 20 : ℝ) * Real.log 3 - (39 : ℝ) * Real.pi / 2
  have hshift : (1101 / 20 : ℝ) * Real.log 3 = (u - Real.pi / 2) + (10 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1101 / 20 : ℝ) * Real.log 3) = Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  have hsin_eq : Real.sin ((1101 / 20 : ℝ) * Real.log 3) = -Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.sin_neg, Real.sin_pi_div_two_sub]
  have hu_lo : (-(3913 / 5000) : ℝ) ≤ u := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl3_lo, hl3_hi]
  have hu_hi : u ≤ -(391 / 500) := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl3_lo, hl3_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 3913 / 5000) (umin := 391 / 500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonpos (by linarith only [hu_hi])]; linarith only [hu_hi])
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c4_trig_4 :
    (6057 / 10000 : ℝ) ≤ Real.cos ((1101 / 20 : ℝ) * Real.log 4) ∧ Real.cos ((1101 / 20 : ℝ) * Real.log 4) ≤ 6083 / 10000 ∧
    (971 / 1250 : ℝ) ≤ Real.sin ((1101 / 20 : ℝ) * Real.log 4) ∧ Real.sin ((1101 / 20 : ℝ) * Real.log 4) ≤ 7961 / 10000 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  let u := (1101 / 20 : ℝ) * Real.log 4 - (49 : ℝ) * Real.pi / 2
  have hshift : (1101 / 20 : ℝ) * Real.log 4 = (u + Real.pi / 2) + (12 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1101 / 20 : ℝ) * Real.log 4) = -Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring, Real.cos_pi_div_two_sub, Real.sin_neg]
  have hsin_eq : Real.sin ((1101 / 20 : ℝ) * Real.log 4) = Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring, Real.sin_pi_div_two_sub, Real.cos_neg]
  have hu_lo : (-(817 / 1250) : ℝ) ≤ u := by dsimp only [u]; rw [hl4]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hu_hi : u ≤ -(3267 / 5000) := by dsimp only [u]; rw [hl4]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 817 / 1250) (umin := 3267 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonpos (by linarith only [hu_hi])]; linarith only [hu_hi])
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c4_trig_5 :
    (3949 / 5000 : ℝ) ≤ Real.cos ((1101 / 20 : ℝ) * Real.log 5) ∧ Real.cos ((1101 / 20 : ℝ) * Real.log 5) ≤ 1009 / 1250 ∧
    (1477 / 2500 : ℝ) ≤ Real.sin ((1101 / 20 : ℝ) * Real.log 5) ∧ Real.sin ((1101 / 20 : ℝ) * Real.log 5) ≤ 1187 / 2000 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  obtain ⟨hl5_lo, hl5_hi⟩ := log_5_bounds
  let u := (1101 / 20 : ℝ) * Real.log 5 - (56 : ℝ) * Real.pi / 2
  have hshift : (1101 / 20 : ℝ) * Real.log 5 = u + (14 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1101 / 20 : ℝ) * Real.log 5) = Real.cos u := by rw [hshift, cos_add_int_mul_two_pi]
  have hsin_eq : Real.sin ((1101 / 20 : ℝ) * Real.log 5) = Real.sin u := by rw [hshift, sin_add_int_mul_two_pi]
  have hu_lo : (1269 / 2000 : ℝ) ≤ u := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl5_lo, hl5_hi]
  have hu_hi : u ≤ 6351 / 10000 := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl5_lo, hl5_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 6351 / 10000) (umin := 1269 / 2000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith only [hu_lo])]; exact hu_lo)
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c4_trig_6 :
    (-(199 / 625) : ℝ) ≤ Real.cos ((1101 / 20 : ℝ) * Real.log 6) ∧ Real.cos ((1101 / 20 : ℝ) * Real.log 6) ≤ -(397 / 1250) ∧
    (-(2371 / 2500) : ℝ) ≤ Real.sin ((1101 / 20 : ℝ) * Real.log 6) ∧ Real.sin ((1101 / 20 : ℝ) * Real.log 6) ≤ -(9469 / 10000) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  obtain ⟨hl3_lo, hl3_hi⟩ := log_3_bounds
  have hl6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  let u := (1101 / 20 : ℝ) * Real.log 6 - (63 : ℝ) * Real.pi / 2
  have hshift : (1101 / 20 : ℝ) * Real.log 6 = (u - Real.pi / 2) + (16 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1101 / 20 : ℝ) * Real.log 6) = Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  have hsin_eq : Real.sin ((1101 / 20 : ℝ) * Real.log 6) = -Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.sin_neg, Real.sin_pi_div_two_sub]
  have hu_lo : (-(81 / 250) : ℝ) ≤ u := by dsimp only [u]; rw [hl6]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl3_lo, hl3_hi]
  have hu_hi : u ≤ -(3233 / 10000) := by dsimp only [u]; rw [hl6]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl3_lo, hl3_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 81 / 250) (umin := 3233 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonpos (by linarith only [hu_hi])]; linarith only [hu_hi])
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c4_trig_7 :
    (4759 / 5000 : ℝ) ≤ Real.cos ((1101 / 20 : ℝ) * Real.log 7) ∧ Real.cos ((1101 / 20 : ℝ) * Real.log 7) ≤ 9531 / 10000 ∧
    (3031 / 10000 : ℝ) ≤ Real.sin ((1101 / 20 : ℝ) * Real.log 7) ∧ Real.sin ((1101 / 20 : ℝ) * Real.log 7) ≤ 38 / 125 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  obtain ⟨hl7_lo, hl7_hi⟩ := log_7_bounds
  let u := (1101 / 20 : ℝ) * Real.log 7 - (68 : ℝ) * Real.pi / 2
  have hshift : (1101 / 20 : ℝ) * Real.log 7 = u + (17 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1101 / 20 : ℝ) * Real.log 7) = Real.cos u := by rw [hshift, cos_add_int_mul_two_pi]
  have hsin_eq : Real.sin ((1101 / 20 : ℝ) * Real.log 7) = Real.sin u := by rw [hshift, sin_add_int_mul_two_pi]
  have hu_lo : (3081 / 10000 : ℝ) ≤ u := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl7_lo, hl7_hi]
  have hu_hi : u ≤ 193 / 625 := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl7_lo, hl7_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 193 / 625) (umin := 3081 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith only [hu_lo])]; exact hu_lo)
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c4_trig_8 :
    (387 / 2000 : ℝ) ≤ Real.cos ((1101 / 20 : ℝ) * Real.log 8) ∧ Real.cos ((1101 / 20 : ℝ) * Real.log 8) ≤ 1937 / 10000 ∧
    (9809 / 10000 : ℝ) ≤ Real.sin ((1101 / 20 : ℝ) * Real.log 8) ∧ Real.sin ((1101 / 20 : ℝ) * Real.log 8) ≤ 2453 / 2500 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  have hl8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  let u := (1101 / 20 : ℝ) * Real.log 8 - (73 : ℝ) * Real.pi / 2
  have hshift : (1101 / 20 : ℝ) * Real.log 8 = (u + Real.pi / 2) + (18 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1101 / 20 : ℝ) * Real.log 8) = -Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring, Real.cos_pi_div_two_sub, Real.sin_neg]
  have hsin_eq : Real.sin ((1101 / 20 : ℝ) * Real.log 8) = Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring, Real.sin_pi_div_two_sub, Real.cos_neg]
  have hu_lo : (-(1949 / 10000) : ℝ) ≤ u := by dsimp only [u]; rw [hl8]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hu_hi : u ≤ -(487 / 2500) := by dsimp only [u]; rw [hl8]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 1949 / 10000) (umin := 487 / 2500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonpos (by linarith only [hu_hi])]; linarith only [hu_hi])
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c4_trig_9 :
    (-(17 / 2500) : ℝ) ≤ Real.cos ((1101 / 20 : ℝ) * Real.log 9) ∧ Real.cos ((1101 / 20 : ℝ) * Real.log 9) ≤ -(11 / 2000) ∧
    (9999 / 10000 : ℝ) ≤ Real.sin ((1101 / 20 : ℝ) * Real.log 9) ∧ Real.sin ((1101 / 20 : ℝ) * Real.log 9) ≤ 1 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  obtain ⟨hl3_lo, hl3_hi⟩ := log_3_bounds
  have hl9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  let u := (1101 / 20 : ℝ) * Real.log 9 - (77 : ℝ) * Real.pi / 2
  have hshift : (1101 / 20 : ℝ) * Real.log 9 = (u + Real.pi / 2) + (19 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1101 / 20 : ℝ) * Real.log 9) = -Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring, Real.cos_pi_div_two_sub, Real.sin_neg]
  have hsin_eq : Real.sin ((1101 / 20 : ℝ) * Real.log 9) = Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring, Real.sin_pi_div_two_sub, Real.cos_neg]
  have hu_lo : (7 / 1250 : ℝ) ≤ u := by dsimp only [u]; rw [hl9]; linarith only [hpi_lo, hpi_hi, hl3_lo, hl3_hi]
  have hu_hi : u ≤ 17 / 2500 := by dsimp only [u]; rw [hl9]; linarith only [hpi_lo, hpi_hi, hl3_lo, hl3_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 17 / 2500) (umin := 7 / 1250)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith only [hu_lo])]; exact hu_lo)
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c4_trig_10 :
    (2293 / 5000 : ℝ) ≤ Real.cos ((1101 / 20 : ℝ) * Real.log 10) ∧ Real.cos ((1101 / 20 : ℝ) * Real.log 10) ≤ 2299 / 5000 ∧
    (8831 / 10000 : ℝ) ≤ Real.sin ((1101 / 20 : ℝ) * Real.log 10) ∧ Real.sin ((1101 / 20 : ℝ) * Real.log 10) ≤ 889 / 1000 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  obtain ⟨hl5_lo, hl5_hi⟩ := log_5_bounds
  have hl10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  let u := (1101 / 20 : ℝ) * Real.log 10 - (81 : ℝ) * Real.pi / 2
  have hshift : (1101 / 20 : ℝ) * Real.log 10 = (u + Real.pi / 2) + (20 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1101 / 20 : ℝ) * Real.log 10) = -Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring, Real.cos_pi_div_two_sub, Real.sin_neg]
  have hsin_eq : Real.sin ((1101 / 20 : ℝ) * Real.log 10) = Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring, Real.sin_pi_div_two_sub, Real.cos_neg]
  have hu_lo : (-(4777 / 10000) : ℝ) ≤ u := by dsimp only [u]; rw [hl10]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl5_lo, hl5_hi]
  have hu_hi : u ≤ -(477 / 1000) := by dsimp only [u]; rw [hl10]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl5_lo, hl5_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 4777 / 10000) (umin := 477 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonpos (by linarith only [hu_hi])]; linarith only [hu_hi])
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c4_trig_11 :
    (9983 / 10000 : ℝ) ≤ Real.cos ((1101 / 20 : ℝ) * Real.log 11) ∧ Real.cos ((1101 / 20 : ℝ) * Real.log 11) ≤ 624 / 625 ∧
    (71 / 1250 : ℝ) ≤ Real.sin ((1101 / 20 : ℝ) * Real.log 11) ∧ Real.sin ((1101 / 20 : ℝ) * Real.log 11) ≤ 36 / 625 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  obtain ⟨hl11_lo, hl11_hi⟩ := log_11_bounds
  let u := (1101 / 20 : ℝ) * Real.log 11 - (84 : ℝ) * Real.pi / 2
  have hshift : (1101 / 20 : ℝ) * Real.log 11 = u + (21 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1101 / 20 : ℝ) * Real.log 11) = Real.cos u := by rw [hshift, cos_add_int_mul_two_pi]
  have hsin_eq : Real.sin ((1101 / 20 : ℝ) * Real.log 11) = Real.sin u := by rw [hshift, sin_add_int_mul_two_pi]
  have hu_lo : (569 / 10000 : ℝ) ≤ u := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl11_lo, hl11_hi]
  have hu_hi : u ≤ 36 / 625 := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl11_lo, hl11_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 36 / 625) (umin := 569 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith only [hu_lo])]; exact hu_lo)
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c4_trig_12 :
    (1341 / 10000 : ℝ) ≤ Real.cos ((1101 / 20 : ℝ) * Real.log 12) ∧ Real.cos ((1101 / 20 : ℝ) * Real.log 12) ≤ 1349 / 10000 ∧
    (-(991 / 1000) : ℝ) ≤ Real.sin ((1101 / 20 : ℝ) * Real.log 12) ∧ Real.sin ((1101 / 20 : ℝ) * Real.log 12) ≤ -(2477 / 2500) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  obtain ⟨hl3_lo, hl3_hi⟩ := log_3_bounds
  have hl12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = 2 ^ (2 : ℕ) * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  let u := (1101 / 20 : ℝ) * Real.log 12 - (87 : ℝ) * Real.pi / 2
  have hshift : (1101 / 20 : ℝ) * Real.log 12 = (u - Real.pi / 2) + (22 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((1101 / 20 : ℝ) * Real.log 12) = Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  have hsin_eq : Real.sin ((1101 / 20 : ℝ) * Real.log 12) = -Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.sin_neg, Real.sin_pi_div_two_sub]
  have hu_lo : (673 / 5000 : ℝ) ≤ u := by dsimp only [u]; rw [hl12]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl3_lo, hl3_hi]
  have hu_hi : u ≤ 1353 / 10000 := by dsimp only [u]; rw [hl12]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl3_lo, hl3_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 1353 / 10000) (umin := 673 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith only [hu_lo])]; exact hu_lo)
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma norm_zeta_c4_ge : (83 / 50 : ℝ) ≤ ‖riemannZeta ⟨1, 1101 / 20⟩‖ := by
  let s : ℂ := ⟨1, 1101 / 20⟩
  have hs_pos : 0 < s.re := by simp [s]
  have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.im h; simp [s] at this
  have hEM := riemannZeta_eq_eulerMaclaurin4_from12 hs_pos hs1
  have htrig2 := c4_trig_2
  have htrig3 := c4_trig_3
  have htrig4 := c4_trig_4
  have htrig5 := c4_trig_5
  have htrig6 := c4_trig_6
  have htrig7 := c4_trig_7
  have htrig8 := c4_trig_8
  have htrig9 := c4_trig_9
  have htrig10 := c4_trig_10
  have htrig11 := c4_trig_11
  have htrig12 := c4_trig_12
  let w : ℂ := 12 / (s - 1) + 1 / 2 + s / 144
  have hw_re : w.re = (73 / 144 : ℝ) := by
    dsimp only [w, s]
    simp only [Complex.add_re, Complex.one_re, div_eq_mul_inv, Complex.mul_re,
      Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_im,
      Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  have hw_im : w.im = (57889 / 352320 : ℝ) := by
    dsimp only [w, s]
    simp only [Complex.add_im, Complex.one_im, div_eq_mul_inv, Complex.mul_im,
      Complex.inv_im, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  let p12 : ℂ := 1 + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) + (4 : ℂ) ^ (-s) + (5 : ℂ) ^ (-s) + (6 : ℂ) ^ (-s) + (7 : ℂ) ^ (-s) + (8 : ℂ) ^ (-s) + (9 : ℂ) ^ (-s) + (10 : ℂ) ^ (-s) + (11 : ℂ) ^ (-s) + (12 : ℂ) ^ (-s) * w
  have hp12_re : (351 / 200 : ℝ) ≤ p12.re := by
    have hre : p12.re = 1 + (1 / 2 : ℝ) * Real.cos ((1101 / 20 : ℝ) * Real.log 2) +
        (1 / 3 : ℝ) * Real.cos ((1101 / 20 : ℝ) * Real.log 3) +
        (1 / 4 : ℝ) * Real.cos ((1101 / 20 : ℝ) * Real.log 4) +
        (1 / 5 : ℝ) * Real.cos ((1101 / 20 : ℝ) * Real.log 5) +
        (1 / 6 : ℝ) * Real.cos ((1101 / 20 : ℝ) * Real.log 6) +
        (1 / 7 : ℝ) * Real.cos ((1101 / 20 : ℝ) * Real.log 7) +
        (1 / 8 : ℝ) * Real.cos ((1101 / 20 : ℝ) * Real.log 8) +
        (1 / 9 : ℝ) * Real.cos ((1101 / 20 : ℝ) * Real.log 9) +
        (1 / 10 : ℝ) * Real.cos ((1101 / 20 : ℝ) * Real.log 10) +
        (1 / 11 : ℝ) * Real.cos ((1101 / 20 : ℝ) * Real.log 11) +
        (1 / 12 : ℝ) * (Real.cos ((1101 / 20 : ℝ) * Real.log 12) * w.re + Real.sin ((1101 / 20 : ℝ) * Real.log 12) * w.im) := by
      dsimp only [p12]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re]
      have c2 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 2) s
      have c3 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 3) s
      have c4 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 4) s
      have c5 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 5) s
      have c6 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 6) s
      have c7 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 7) s
      have c8 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 8) s
      have c9 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 9) s
      have c10 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 10) s
      have c11 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 11) s
      have c12 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 12) s
      have s12 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 12) s
      simp only [s] at c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 s12
      have rp2 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
      have rp3 : (3 : ℝ) ^ (-(1 : ℝ)) = 1 / 3 := by rw [Real.rpow_neg_one]; norm_num
      have rp4 : (4 : ℝ) ^ (-(1 : ℝ)) = 1 / 4 := by rw [Real.rpow_neg_one]; norm_num
      have rp5 : (5 : ℝ) ^ (-(1 : ℝ)) = 1 / 5 := by rw [Real.rpow_neg_one]; norm_num
      have rp6 : (6 : ℝ) ^ (-(1 : ℝ)) = 1 / 6 := by rw [Real.rpow_neg_one]; norm_num
      have rp7 : (7 : ℝ) ^ (-(1 : ℝ)) = 1 / 7 := by rw [Real.rpow_neg_one]; norm_num
      have rp8 : (8 : ℝ) ^ (-(1 : ℝ)) = 1 / 8 := by rw [Real.rpow_neg_one]; norm_num
      have rp9 : (9 : ℝ) ^ (-(1 : ℝ)) = 1 / 9 := by rw [Real.rpow_neg_one]; norm_num
      have rp10 : (10 : ℝ) ^ (-(1 : ℝ)) = 1 / 10 := by rw [Real.rpow_neg_one]; norm_num
      have rp11 : (11 : ℝ) ^ (-(1 : ℝ)) = 1 / 11 := by rw [Real.rpow_neg_one]; norm_num
      have rp12 : (12 : ℝ) ^ (-(1 : ℝ)) = 1 / 12 := by rw [Real.rpow_neg_one]; norm_num
      rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, rp2] at c2
      rw [show ((3 : ℝ) : ℂ) = (3 : ℂ) by norm_num, rp3] at c3
      rw [show ((4 : ℝ) : ℂ) = (4 : ℂ) by norm_num, rp4] at c4
      rw [show ((5 : ℝ) : ℂ) = (5 : ℂ) by norm_num, rp5] at c5
      rw [show ((6 : ℝ) : ℂ) = (6 : ℂ) by norm_num, rp6] at c6
      rw [show ((7 : ℝ) : ℂ) = (7 : ℂ) by norm_num, rp7] at c7
      rw [show ((8 : ℝ) : ℂ) = (8 : ℂ) by norm_num, rp8] at c8
      rw [show ((9 : ℝ) : ℂ) = (9 : ℂ) by norm_num, rp9] at c9
      rw [show ((10 : ℝ) : ℂ) = (10 : ℂ) by norm_num, rp10] at c10
      rw [show ((11 : ℝ) : ℂ) = (11 : ℂ) by norm_num, rp11] at c11
      rw [show ((12 : ℝ) : ℂ) = (12 : ℂ) by norm_num, rp12] at c12 s12
      rw [c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, s12]; ring
    rw [hre, hw_re, hw_im]
    linarith only [htrig2.1, htrig2.2.1, htrig3.1, htrig3.2.1, htrig4.1, htrig4.2.1, htrig5.1, htrig5.2.1, htrig6.1, htrig6.2.1, htrig7.1, htrig7.2.1, htrig8.1, htrig8.2.1, htrig9.1, htrig9.2.1, htrig10.1, htrig10.2.1, htrig11.1, htrig11.2.1, htrig12.1, htrig12.2.1, htrig12.2.2.1, htrig12.2.2.2]
  have hp12_im : p12.im ≤ -(58 / 125) := by
    have him : p12.im = -((1 / 2 : ℝ) * Real.sin ((1101 / 20 : ℝ) * Real.log 2)) -
        (1 / 3 : ℝ) * Real.sin ((1101 / 20 : ℝ) * Real.log 3) -
        (1 / 4 : ℝ) * Real.sin ((1101 / 20 : ℝ) * Real.log 4) -
        (1 / 5 : ℝ) * Real.sin ((1101 / 20 : ℝ) * Real.log 5) -
        (1 / 6 : ℝ) * Real.sin ((1101 / 20 : ℝ) * Real.log 6) -
        (1 / 7 : ℝ) * Real.sin ((1101 / 20 : ℝ) * Real.log 7) -
        (1 / 8 : ℝ) * Real.sin ((1101 / 20 : ℝ) * Real.log 8) -
        (1 / 9 : ℝ) * Real.sin ((1101 / 20 : ℝ) * Real.log 9) -
        (1 / 10 : ℝ) * Real.sin ((1101 / 20 : ℝ) * Real.log 10) -
        (1 / 11 : ℝ) * Real.sin ((1101 / 20 : ℝ) * Real.log 11) +
        (1 / 12 : ℝ) * (Real.cos ((1101 / 20 : ℝ) * Real.log 12) * w.im - Real.sin ((1101 / 20 : ℝ) * Real.log 12) * w.re) := by
      dsimp only [p12]
      simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im]
      have s2 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 2) s
      have s3 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 3) s
      have s4 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 4) s
      have s5 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 5) s
      have s6 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 6) s
      have s7 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 7) s
      have s8 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 8) s
      have s9 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 9) s
      have s10 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 10) s
      have s11 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 11) s
      have s12 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 12) s
      have c12 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 12) s
      simp only [s] at s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 c12
      have rp2 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
      have rp3 : (3 : ℝ) ^ (-(1 : ℝ)) = 1 / 3 := by rw [Real.rpow_neg_one]; norm_num
      have rp4 : (4 : ℝ) ^ (-(1 : ℝ)) = 1 / 4 := by rw [Real.rpow_neg_one]; norm_num
      have rp5 : (5 : ℝ) ^ (-(1 : ℝ)) = 1 / 5 := by rw [Real.rpow_neg_one]; norm_num
      have rp6 : (6 : ℝ) ^ (-(1 : ℝ)) = 1 / 6 := by rw [Real.rpow_neg_one]; norm_num
      have rp7 : (7 : ℝ) ^ (-(1 : ℝ)) = 1 / 7 := by rw [Real.rpow_neg_one]; norm_num
      have rp8 : (8 : ℝ) ^ (-(1 : ℝ)) = 1 / 8 := by rw [Real.rpow_neg_one]; norm_num
      have rp9 : (9 : ℝ) ^ (-(1 : ℝ)) = 1 / 9 := by rw [Real.rpow_neg_one]; norm_num
      have rp10 : (10 : ℝ) ^ (-(1 : ℝ)) = 1 / 10 := by rw [Real.rpow_neg_one]; norm_num
      have rp11 : (11 : ℝ) ^ (-(1 : ℝ)) = 1 / 11 := by rw [Real.rpow_neg_one]; norm_num
      have rp12 : (12 : ℝ) ^ (-(1 : ℝ)) = 1 / 12 := by rw [Real.rpow_neg_one]; norm_num
      rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, rp2] at s2
      rw [show ((3 : ℝ) : ℂ) = (3 : ℂ) by norm_num, rp3] at s3
      rw [show ((4 : ℝ) : ℂ) = (4 : ℂ) by norm_num, rp4] at s4
      rw [show ((5 : ℝ) : ℂ) = (5 : ℂ) by norm_num, rp5] at s5
      rw [show ((6 : ℝ) : ℂ) = (6 : ℂ) by norm_num, rp6] at s6
      rw [show ((7 : ℝ) : ℂ) = (7 : ℂ) by norm_num, rp7] at s7
      rw [show ((8 : ℝ) : ℂ) = (8 : ℂ) by norm_num, rp8] at s8
      rw [show ((9 : ℝ) : ℂ) = (9 : ℂ) by norm_num, rp9] at s9
      rw [show ((10 : ℝ) : ℂ) = (10 : ℂ) by norm_num, rp10] at s10
      rw [show ((11 : ℝ) : ℂ) = (11 : ℂ) by norm_num, rp11] at s11
      rw [show ((12 : ℝ) : ℂ) = (12 : ℂ) by norm_num, rp12] at c12 s12
      rw [s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, c12]; ring
    rw [him, hw_re, hw_im]
    linarith only [htrig2.2.2.1, htrig2.2.2.2, htrig3.2.2.1, htrig3.2.2.2, htrig4.2.2.1, htrig4.2.2.2, htrig5.2.2.1, htrig5.2.2.2, htrig6.2.2.1, htrig6.2.2.2, htrig7.2.2.1, htrig7.2.2.2, htrig8.2.2.1, htrig8.2.2.2, htrig9.2.2.1, htrig9.2.2.2, htrig10.2.2.1, htrig10.2.2.2, htrig11.2.2.1, htrig11.2.2.2, htrig12.2.2.1, htrig12.2.2.2, htrig12.1, htrig12.2.1]
  have hp12_norm : (363 / 200 : ℝ) ≤ ‖p12‖ := by
    have hsq : (363 / 200 : ℝ) ^ 2 ≤ ‖p12‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith only [hp12_re, hp12_im]
    nlinarith only [hsq, norm_nonneg p12]
  have hrem : ‖(s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail12 s‖ ≤ 31 / 200 := by
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have hc12 := norm_cTerm4Tail12_le hs_pos
    have h12pow : (12 : ℝ) ^ (-(s.re + 3)) = 1 / 20736 := by
      rw [show -(s.re + 3 : ℝ) = ((-4 : ℤ) : ℝ) by simp [s]; norm_num, Real.rpow_intCast]
      norm_num
    rw [h12pow] at hc12
    have hn0 : ‖s‖ ≤ 551 / 10 := by
      have hsq : ‖s‖ ^ 2 ≤ (551 / 10 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; norm_num
      nlinarith only [hsq, norm_nonneg s]
    have hn1 : ‖s + 1‖ ≤ 551 / 10 := by
      have hsq : ‖s + 1‖ ^ 2 ≤ (551 / 10 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; norm_num
      nlinarith only [hsq, norm_nonneg (s + 1)]
    have hn2 : ‖s + 2‖ ≤ 276 / 5 := by
      have hsq : ‖s + 2‖ ^ 2 ≤ (276 / 5 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; norm_num
      nlinarith only [hsq, norm_nonneg (s + 2)]
    have hn3 : ‖s + 3‖ ≤ 276 / 5 := by
      have hsq : ‖s + 3‖ ^ 2 ≤ (276 / 5 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; norm_num
      nlinarith only [hsq, norm_nonneg (s + 3)]
    have hprod : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤ (551 / 10) * (551 / 10) * (276 / 5) * (276 / 5) := by
      have p01 := mul_le_mul hn0 hn1 (norm_nonneg _) (by norm_num)
      have p23 := mul_le_mul hn2 hn3 (norm_nonneg _) (by norm_num)
      have hp := mul_le_mul p01 p23 (by positivity) (by positivity)
      linarith only [hp]
    have hc12' : ‖cTerm4Tail12 s‖ ≤ (1 / 120) * (1 / 20736) := by
      have hre : 30 * (s.re + 3) = 120 := by simp [s]; norm_num
      rw [hre] at hc12
      exact hc12
    have hmul := mul_le_mul (div_le_div_of_nonneg_right hprod (by norm_num : (0 : ℝ) ≤ 24))
      hc12' (norm_nonneg _) (by positivity)
    linarith only [hmul]
  have htri := norm_sub_norm_le p12 ((s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail12 s)
  change (83 / 50 : ℝ) ≤ ‖riemannZeta s‖
  rw [hEM]
  change (83 / 50 : ℝ) ≤ ‖p12 - (s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail12 s‖
  linarith only [hp12_norm, hrem, htri]

private lemma disk4_hbound :
    ((IubC1 (19 / 5) - 1 / 2) / 2) * (Real.log (1101 / 20 / 2) - Real.log Real.pi) +
    ((1 / 8) + (3 / 4) * ((19 / 5 : ℝ) / 2) * (2 / Real.pi) +
      (3 / 2) * ((19 / 5 : ℝ) / 2) ^ 2 * (1 / 2) +
      ((19 / 5 : ℝ) / 2) ^ 3 * (4 / (3 * Real.pi))) / (6 * ((1101 / 20 - 19 / 5 : ℝ) / 2) ^ 2) +
    (1 / 4) * (Real.log (1101 / 20 / 2) - (1 / 2) * Real.log ((1101 / 20 / 2 : ℝ) ^ 2 - ((19 / 5 : ℝ) / 2) ^ 2)) +
    (IubC1 (19 / 5) + 1) / (4 * ((1101 / 20 - 19 / 5 : ℝ) / 2)) +
    (1 / 2) * Real.exp (-Real.pi * (1101 / 20)) +
    ((1 / 4) * Real.log (113 / 100) + (1 / 8) * Real.log (7 / 5) +
      (1 / 8) * Real.log (19 / 5) + (1 / 16) * Real.log (393 / 50) +
      (1 / 16) * Real.log (669 / 100) + (1 / 8) * Real.log (62 / 25) +
      (1 / 4) * Real.log (133 / 100)) -
    Real.log (83 / 50) < Real.log ((19 / 5 : ℝ) ^ 2 / (1373 / 1000)) := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hinv_pi_lo : (10000 / 31416 : ℝ) < 1 / Real.pi := by
    have h1 : (10000 / 31416 : ℝ) = 1 / (31416 / 10000) := by norm_num
    rw [h1]; exact one_div_lt_one_div_of_lt Real.pi_pos hpi_hi
  have hinv_pi_hi : 1 / Real.pi < 10000 / 31415 := by
    have h1 : (10000 / 31415 : ℝ) = 1 / (31415 / 10000) := by norm_num
    rw [h1]; exact one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 31415 / 10000) hpi_lo
  have hIub_hi : IubC1 (19 / 5) < 2441 / 1000 := by
    dsimp only [IubC1]
    have hc : (2 * (19 / 5 : ℝ) + 1 / (4 * (19 / 5 : ℝ)) + 1 / (32 * (19 / 5 : ℝ) ^ 3)) = 8413369 / 1097440 := by norm_num
    have hdiv : (8413369 / 1097440 : ℝ) / Real.pi = (8413369 / 1097440 : ℝ) * (1 / Real.pi) := by ring
    rw [hc, hdiv]
    linarith only [hinv_pi_hi]
  have hIub_lo : (1 / 2 : ℝ) < IubC1 (19 / 5) := by
    dsimp only [IubC1]
    have hc : (2 * (19 / 5 : ℝ) + 1 / (4 * (19 / 5 : ℝ)) + 1 / (32 * (19 / 5 : ℝ) ^ 3)) = 8413369 / 1097440 := by norm_num
    have hdiv : (8413369 / 1097440 : ℝ) / Real.pi = (8413369 / 1097440 : ℝ) * (1 / Real.pi) := by ring
    rw [hc, hdiv]
    linarith only [hinv_pi_lo]
  have hlpi : (143 / 125 : ℝ) < Real.log Real.pi := by
    have h1 : (143 / 125 : ℝ) < Real.log (31415 / 10000) :=
      lt_log_of_exp_div_lt (k := 2) (r := 443 / 250) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
    exact h1.trans (Real.log_lt_log (by norm_num) hpi_lo)
  have hlt0 : Real.log (1101 / 20 / 2 : ℝ) < 3317 / 1000 := by
    rw [show (1101 / 20 / 2 : ℝ) = 1101 / 40 by norm_num]
    exact log_lt_of_exp_div_gt (k := 3) (r := 151 / 50) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hldiff : (828 / 125 : ℝ) < Real.log ((1101 / 20 / 2 : ℝ) ^ 2 - ((19 / 5 : ℝ) / 2) ^ 2) := by
    rw [show (1101 / 20 / 2 : ℝ) ^ 2 - ((19 / 5 : ℝ) / 2) ^ 2 = 48257 / 64 by norm_num]
    exact lt_log_of_exp_div_lt (k := 7) (r := 25763 / 10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hlM1 : Real.log (113 / 100 : ℝ) < 31 / 250 :=
    log_lt_of_exp_div_gt (k := 1) (r := 283 / 250) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM2 : Real.log (7 / 5 : ℝ) < 169 / 500 :=
    log_lt_of_exp_div_gt (k := 1) (r := 701 / 500) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM3 : Real.log (19 / 5 : ℝ) < 1337 / 1000 :=
    log_lt_of_exp_div_gt (k := 1) (r := 3803 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM4 : Real.log (393 / 50 : ℝ) < 2063 / 1000 :=
    log_lt_of_exp_div_gt (k := 2) (r := 701 / 250) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM5 : Real.log (669 / 100 : ℝ) < 951 / 500 :=
    log_lt_of_exp_div_gt (k := 2) (r := 647 / 250) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM6 : Real.log (62 / 25 : ℝ) < 91 / 100 :=
    log_lt_of_exp_div_gt (k := 1) (r := 2483 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM7 : Real.log (133 / 100 : ℝ) < 287 / 1000 :=
    log_lt_of_exp_div_gt (k := 1) (r := 333 / 250) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlzc : (101 / 200 : ℝ) < Real.log (83 / 50) :=
    lt_log_of_exp_div_lt (k := 1) (r := 829 / 500) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hlr : (294 / 125 : ℝ) < Real.log ((19 / 5 : ℝ) ^ 2 / (1373 / 1000)) := by
    rw [show (19 / 5 : ℝ) ^ 2 / (1373 / 1000) = 14440 / 1373 by norm_num]
    exact lt_log_of_exp_div_lt (k := 3) (r := 4381 / 2000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hexp : Real.exp (-Real.pi * (1101 / 20)) < 1 / 1000 := by
    rw [show -Real.pi * (1101 / 20) = -(Real.pi * (1101 / 20)) by ring, Real.exp_neg,
      inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have h1 : (1000 : ℝ) < Real.exp 10 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 9
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have h2 : Real.exp 10 < Real.exp (Real.pi * (1101 / 20)) := Real.exp_lt_exp.mpr (by linarith only [hpi_lo])
    norm_num
    linarith only [h1, h2]
  have hlog_sub_pos : 0 < Real.log (1101 / 20 / 2 : ℝ) - Real.log Real.pi := by
    have hlt : Real.pi < (1101 / 20 / 2 : ℝ) := by linarith only [hpi_hi]
    linarith [Real.log_lt_log Real.pi_pos hlt]
  have hmain : ((IubC1 (19 / 5) - 1 / 2) / 2) * (Real.log (1101 / 20 / 2 : ℝ) - Real.log Real.pi) <
      ((2441 / 1000 - 1 / 2) / 2) * (3317 / 1000 - 143 / 125) :=
    mul_lt_mul'' (by linarith only [hIub_hi]) (by linarith only [hlt0, hlpi])
      (by linarith only [hIub_lo]) hlog_sub_pos.le
  have hd2 : (2 : ℝ) / Real.pi = 2 * (1 / Real.pi) := by ring
  have hd3 : (4 : ℝ) / (3 * Real.pi) = (4 / 3 : ℝ) * (1 / Real.pi) := by ring
  have ht1 : ((1 / 8) + (3 / 4) * ((19 / 5 : ℝ) / 2) * (2 / Real.pi) +
      (3 / 2) * ((19 / 5 : ℝ) / 2) ^ 2 * (1 / 2) +
      ((19 / 5 : ℝ) / 2) ^ 3 * (4 / (3 * Real.pi))) / (6 * ((1101 / 20 - 19 / 5 : ℝ) / 2) ^ 2) < 1 / 500 := by
    rw [div_lt_iff₀ (by norm_num), hd2, hd3]
    linarith only [hinv_pi_hi]
  have ht2 : (IubC1 (19 / 5) + 1) / (4 * ((1101 / 20 - 19 / 5 : ℝ) / 2)) < 17 / 500 := by
    rw [div_lt_iff₀ (by norm_num)]
    linarith only [hIub_hi]
  linarith only [hmain, ht1, ht2, hlt0, hldiff, hlM1, hlM2, hlM3, hlM4, hlM5, hlM6, hlM7, hlzc, hlr, hexp]

private lemma disk4_cm_norm (θ : ℝ) :
    ‖circleReflC1 (1101 / 20) (19 / 5) θ‖ ≤ 591 / 10 ∧
    ‖circleReflC1 (1101 / 20) (19 / 5) θ + 1‖ ≤ 296 / 5 ∧
    ‖circleReflC1 (1101 / 20) (19 / 5) θ + 2‖ ≤ 593 / 10 ∧
    ‖circleReflC1 (1101 / 20) (19 / 5) θ + 3‖ ≤ 297 / 5 ∧
    (205 / 4 : ℝ) ≤ (circleReflC1 (1101 / 20) (19 / 5) θ).im := by
  set z := circleReflC1 (1101 / 20) (19 / 5) θ
  have hzre_lo : (1 / 2 : ℝ) ≤ z.re := by
    simp only [z, circleReflC1]; linarith [abs_nonneg (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)]
  have hzre_hi : z.re ≤ 24 / 5 := by
    simp only [z, circleReflC1]
    have htri : |1 / 2 + (19 / 5 : ℝ) * Real.cos θ| ≤ 1 / 2 + (19 / 5 : ℝ) := by
      have h1 : |1 / 2 + (19 / 5 : ℝ) * Real.cos θ| ≤ |1 / 2| + |(19 / 5 : ℝ) * Real.cos θ| := abs_add_le _ _
      have habs_half : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [habs_half, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 19 / 5)] at h1
      nlinarith [Real.abs_cos_le_one θ]
    linarith
  have hzim_hi : z.im ≤ 1177 / 20 := by
    simp only [z, circleReflC1]; nlinarith [Real.sin_le_one θ]
  have hzim_lo : (205 / 4 : ℝ) ≤ z.im := by
    simp only [z, circleReflC1]; nlinarith [Real.neg_one_le_sin θ]
  refine ⟨?_, ?_, ?_, ?_, hzim_lo⟩
  · have : ‖z‖ ^ 2 ≤ (591 / 10 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
    nlinarith [norm_nonneg z]
  · have : ‖z + 1‖ ^ 2 ≤ (296 / 5 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    nlinarith [norm_nonneg (z + 1)]
  · have : ‖z + 2‖ ^ 2 ≤ (593 / 10 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    nlinarith [norm_nonneg (z + 2)]
  · have : ‖z + 3‖ ^ 2 ≤ (297 / 5 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    nlinarith [norm_nonneg (z + 3)]

private lemma disk4_band1 : ∀ θ ∈ Icc (-Real.pi / 4) (Real.pi / 4),
    ‖riemannZeta (circleReflC1 (1101 / 20) (19 / 5) θ)‖ ≤ 113 / 100 := by
  intro θ hθ
  have hre : (18 / 5 : ℝ) ≤ (circleReflC1 (1101 / 20) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos (Real.pi / 4) ≤ Real.cos θ := by
      rw [← Real.cos_abs θ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩)
    have habs := le_abs_self (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_pi_div_four_gt]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk4_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 18 / 5) (t_lo := 205 / 4) (S0 := 591 / 10)
    (S1 := 296 / 5) (S2 := 593 / 10) (S3 := 297 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 18 / 5) (r := 83 / 1000) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 18 / 5) (r := 1 / 50) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 18 / 5) (r := 7 / 1000) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 18 / 5) (r := 1 / 250) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 18 / 5) (r := 1 / 500) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 18 / 5) (r := 1 / 1000) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 18 / 5) (r := 1 / 1000) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8s : (8 : ℝ) ^ (-(((18 / 5 : ℝ)) + 3)) = (8 : ℝ) ^ (-(18 / 5 : ℝ)) / 512 := by
    rw [show -(((18 / 5 : ℝ)) + 3) = -(18 / 5 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  linarith only [h, h2, h3, h4, h5, h6, h7, h8]

private lemma disk4_band2 : ∀ θ ∈ Icc (-3 * Real.pi / 8) (3 * Real.pi / 8),
    Real.pi / 4 ≤ |θ| → ‖riemannZeta (circleReflC1 (1101 / 20) (19 / 5) θ)‖ ≤ 7 / 5 := by
  intro θ hθ _
  have hre : (12 / 5 : ℝ) ≤ (circleReflC1 (1101 / 20) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos (3 * Real.pi / 8) ≤ Real.cos θ := by
      rw [← Real.cos_abs θ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩)
    have habs := le_abs_self (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_three_pi_div_eight_ge]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk4_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 12 / 5) (t_lo := 205 / 4) (S0 := 591 / 10)
    (S1 := 296 / 5) (S2 := 593 / 10) (S3 := 297 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 12 / 5) (r := 19 / 100) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 12 / 5) (r := 9 / 125) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 12 / 5) (r := 9 / 250) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 12 / 5) (r := 11 / 500) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 12 / 5) (r := 7 / 500) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 12 / 5) (r := 1 / 100) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 12 / 5) (r := 7 / 1000) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8s : (8 : ℝ) ^ (-(((12 / 5 : ℝ)) + 3)) = (8 : ℝ) ^ (-(12 / 5 : ℝ)) / 512 := by
    rw [show -(((12 / 5 : ℝ)) + 3) = -(12 / 5 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  linarith only [h, h2, h3, h4, h5, h6, h7, h8]

private lemma disk4_band3 : ∀ θ ∈ Icc (-Real.pi / 2) (Real.pi / 2),
    3 * Real.pi / 8 ≤ |θ| → ‖riemannZeta (circleReflC1 (1101 / 20) (19 / 5) θ)‖ ≤ 19 / 5 := by
  intro θ hθ _
  have hre : (1 : ℝ) ≤ (circleReflC1 (1101 / 20) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
    have habs := le_abs_self (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk4_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 1) (t_lo := 205 / 4) (S0 := 591 / 10)
    (S1 := 296 / 5) (S2 := 593 / 10) (S3 := 297 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  have h3 : (3 : ℝ) ^ (-(1 : ℝ)) = 1 / 3 := by rw [Real.rpow_neg_one]; norm_num
  have h4 : (4 : ℝ) ^ (-(1 : ℝ)) = 1 / 4 := by rw [Real.rpow_neg_one]; norm_num
  have h5 : (5 : ℝ) ^ (-(1 : ℝ)) = 1 / 5 := by rw [Real.rpow_neg_one]; norm_num
  have h6 : (6 : ℝ) ^ (-(1 : ℝ)) = 1 / 6 := by rw [Real.rpow_neg_one]; norm_num
  have h7 : (7 : ℝ) ^ (-(1 : ℝ)) = 1 / 7 := by rw [Real.rpow_neg_one]; norm_num
  have h8 : (8 : ℝ) ^ (-(1 : ℝ)) = 1 / 8 := by rw [Real.rpow_neg_one]; norm_num
  have h8s : (8 : ℝ) ^ (-(((1 : ℝ)) + 3)) = (8 : ℝ) ^ (-(1 : ℝ)) / 512 := by
    rw [show -(((1 : ℝ)) + 3) = -(1 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  rw [h2, h3, h4, h5, h6, h7, h8] at h
  linarith only [h]

private lemma disk4_band4 : ∀ θ ∈ Icc (-9 * Real.pi / 16) (9 * Real.pi / 16),
    Real.pi / 2 ≤ |θ| → ‖riemannZeta (circleReflC1 (1101 / 20) (19 / 5) θ)‖ ≤ 393 / 50 := by
  intro θ _ _
  have hre : (1 / 2 : ℝ) ≤ (circleReflC1 (1101 / 20) (19 / 5) θ).re := by
    simp only [circleReflC1]
    linarith [abs_nonneg (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk4_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 1 / 2) (t_lo := 205 / 4) (S0 := 591 / 10)
    (S1 := 296 / 5) (S2 := 593 / 10) (S3 := 297 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 1 / 2) (r := 177 / 250) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 1 / 2) (r := 289 / 500) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    have := rpow_neg_half_bounds (n := 4) (lo := 1 / 2) (hi := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 1 / 2) (r := 56 / 125) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 1 / 2) (r := 409 / 1000) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 1 / 2) (r := 189 / 500) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 1 / 2) (r := 177 / 500) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8s : (8 : ℝ) ^ (-(((1 / 2 : ℝ)) + 3)) = (8 : ℝ) ^ (-(1 / 2 : ℝ)) / 512 := by
    rw [show -(((1 / 2 : ℝ)) + 3) = -(1 / 2 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  rw [h4] at h
  linarith only [h, h2, h3, h5, h6, h7, h8]

private lemma disk4_band5 : ∀ θ ∈ Icc (-5 * Real.pi / 8) (5 * Real.pi / 8),
    9 * Real.pi / 16 ≤ |θ| → ‖riemannZeta (circleReflC1 (1101 / 20) (19 / 5) θ)‖ ≤ 669 / 100 := by
  intro θ hθ hlo
  have hre : (3 / 5 : ℝ) ≤ (circleReflC1 (1101 / 20) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos θ ≤ -Real.cos (7 * Real.pi / 16) := by
      rw [← Real.cos_abs θ, ← Real.cos_pi_sub (7 * Real.pi / 16)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩)
        (by linarith [hlo])
    have habs := neg_le_abs (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_seven_pi_div_sixteen_ge]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk4_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 3 / 5) (t_lo := 205 / 4) (S0 := 591 / 10)
    (S1 := 296 / 5) (S2 := 593 / 10) (S3 := 297 / 5)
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
  have h8s : (8 : ℝ) ^ (-(((3 / 5 : ℝ)) + 3)) = (8 : ℝ) ^ (-(3 / 5 : ℝ)) / 512 := by
    rw [show -(((3 / 5 : ℝ)) + 3) = -(3 / 5 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  linarith only [h, h2, h3, h4, h5, h6, h7, h8]

private lemma disk4_band6 : ∀ θ ∈ Icc (-3 * Real.pi / 4) (3 * Real.pi / 4),
    5 * Real.pi / 8 ≤ |θ| → ‖riemannZeta (circleReflC1 (1101 / 20) (19 / 5) θ)‖ ≤ 62 / 25 := by
  intro θ hθ hlo
  have hre : (7 / 5 : ℝ) ≤ (circleReflC1 (1101 / 20) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos θ ≤ -Real.cos (3 * Real.pi / 8) := by
      rw [← Real.cos_abs θ, ← Real.cos_pi_sub (3 * Real.pi / 8)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩)
        (by linarith [hlo])
    have habs := neg_le_abs (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_three_pi_div_eight_ge]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk4_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 7 / 5) (t_lo := 205 / 4) (S0 := 591 / 10)
    (S1 := 296 / 5) (S2 := 593 / 10) (S3 := 297 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 7 / 5) (r := 379 / 1000) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 7 / 5) (r := 43 / 200) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 7 / 5) (r := 18 / 125) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 7 / 5) (r := 53 / 500) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 7 / 5) (r := 41 / 500) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 7 / 5) (r := 33 / 500) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 7 / 5) (r := 11 / 200) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8s : (8 : ℝ) ^ (-(((7 / 5 : ℝ)) + 3)) = (8 : ℝ) ^ (-(7 / 5 : ℝ)) / 512 := by
    rw [show -(((7 / 5 : ℝ)) + 3) = -(7 / 5 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  linarith only [h, h2, h3, h4, h5, h6, h7, h8]

private lemma disk4_band7 : ∀ θ ∈ Icc (-Real.pi) Real.pi,
    3 * Real.pi / 4 ≤ |θ| → ‖riemannZeta (circleReflC1 (1101 / 20) (19 / 5) θ)‖ ≤ 133 / 100 := by
  intro θ hθ hlo
  have hre : (13 / 5 : ℝ) ≤ (circleReflC1 (1101 / 20) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos θ ≤ -Real.cos (Real.pi / 4) := by
      rw [← Real.cos_abs θ, ← Real.cos_pi_sub (Real.pi / 4)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩)
        (by linarith [hlo])
    have habs := neg_le_abs (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_pi_div_four_gt]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk4_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 13 / 5) (t_lo := 205 / 4) (S0 := 591 / 10)
    (S1 := 296 / 5) (S2 := 593 / 10) (S3 := 297 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 13 / 5) (r := 33 / 200) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 13 / 5) (r := 29 / 500) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 13 / 5) (r := 7 / 250) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 13 / 5) (r := 2 / 125) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 13 / 5) (r := 1 / 100) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 13 / 5) (r := 7 / 1000) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 13 / 5) (r := 1 / 200) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8s : (8 : ℝ) ^ (-(((13 / 5 : ℝ)) + 3)) = (8 : ℝ) ^ (-(13 / 5 : ℝ)) / 512 := by
    rw [show -(((13 / 5 : ℝ)) + 3) = -(13 / 5 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  linarith only [h, h2, h3, h4, h5, h6, h7, h8]

private lemma disk4_zero_free {ρ : ℂ} (hρ_gt : 1 / 2 < ρ.re) (hρ_lt : ρ.re < 1)
    (him_gt : 5407 / 100 < ρ.im) (him_le : ρ.im ≤ 2801 / 50) : riemannZeta ρ ≠ 0 := by
  have him_abs : |ρ.im - (1101 / 20)| ≤ 49 / 50 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact jensen_disk_zero_free_c1 (t₀ := 1101 / 20) (R := 19 / 5) (P₀ := 1373 / 1000) (h := 49 / 50)
    (M₁ := 113 / 100) (M₂ := 7 / 5) (M₃ := 19 / 5) (M₄ := 393 / 50)
    (M₅ := 669 / 100) (M₆ := 62 / 25) (M₇ := 133 / 100) (zc := 83 / 50)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_zeta_c4_ge disk4_band1 disk4_band2 disk4_band3 disk4_band4
    disk4_band5 disk4_band6 disk4_band7 disk4_hbound hρ_gt hρ_lt him_abs


private lemma c5_trig_2 :
    (1753 / 10000 : ℝ) ≤ Real.cos ((282 / 5 : ℝ) * Real.log 2) ∧ Real.cos ((282 / 5 : ℝ) * Real.log 2) ≤ 439 / 2500 ∧
    (9843 / 10000 : ℝ) ≤ Real.sin ((282 / 5 : ℝ) * Real.log 2) ∧ Real.sin ((282 / 5 : ℝ) * Real.log 2) ≤ 4923 / 5000 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  let u := (282 / 5 : ℝ) * Real.log 2 - (25 : ℝ) * Real.pi / 2
  have hshift : (282 / 5 : ℝ) * Real.log 2 = (u + Real.pi / 2) + (6 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((282 / 5 : ℝ) * Real.log 2) = -Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring, Real.cos_pi_div_two_sub, Real.sin_neg]
  have hsin_eq : Real.sin ((282 / 5 : ℝ) * Real.log 2) = Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring, Real.sin_pi_div_two_sub, Real.cos_neg]
  have hu_lo : (-(353 / 2000) : ℝ) ≤ u := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hu_hi : u ≤ -(1763 / 10000) := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 353 / 2000) (umin := 1763 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonpos (by linarith only [hu_hi])]; linarith only [hu_hi])
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c5_trig_3 :
    (1283 / 2000 : ℝ) ≤ Real.cos ((282 / 5 : ℝ) * Real.log 3) ∧ Real.cos ((282 / 5 : ℝ) * Real.log 3) ≤ 1291 / 2000 ∧
    (-(7673 / 10000) : ℝ) ≤ Real.sin ((282 / 5 : ℝ) * Real.log 3) ∧ Real.sin ((282 / 5 : ℝ) * Real.log 3) ≤ -(1483 / 2000) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  obtain ⟨hl3_lo, hl3_hi⟩ := log_3_bounds
  let u := (282 / 5 : ℝ) * Real.log 3 - (39 : ℝ) * Real.pi / 2
  have hshift : (282 / 5 : ℝ) * Real.log 3 = (u - Real.pi / 2) + (10 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((282 / 5 : ℝ) * Real.log 3) = Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  have hsin_eq : Real.sin ((282 / 5 : ℝ) * Real.log 3) = -Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.sin_neg, Real.sin_pi_div_two_sub]
  have hu_lo : (1401 / 2000 : ℝ) ≤ u := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl3_lo, hl3_hi]
  have hu_hi : u ≤ 1753 / 2500 := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl3_lo, hl3_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 1753 / 2500) (umin := 1401 / 2000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith only [hu_lo])]; exact hu_lo)
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c5_trig_4 :
    (-(9387 / 10000) : ℝ) ≤ Real.cos ((282 / 5 : ℝ) * Real.log 4) ∧ Real.cos ((282 / 5 : ℝ) * Real.log 4) ≤ -(9369 / 10000) ∧
    (3453 / 10000 : ℝ) ≤ Real.sin ((282 / 5 : ℝ) * Real.log 4) ∧ Real.sin ((282 / 5 : ℝ) * Real.log 4) ≤ 3457 / 10000 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  let u := (282 / 5 : ℝ) * Real.log 4 - (50 : ℝ) * Real.pi / 2
  have hshift : (282 / 5 : ℝ) * Real.log 4 = (u + Real.pi) + (12 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((282 / 5 : ℝ) * Real.log 4) = -Real.cos u := by rw [hshift, cos_add_int_mul_two_pi, Real.cos_add_pi]
  have hsin_eq : Real.sin ((282 / 5 : ℝ) * Real.log 4) = -Real.sin u := by rw [hshift, sin_add_int_mul_two_pi, Real.sin_add_pi]
  have hu_lo : (-(3529 / 10000) : ℝ) ≤ u := by dsimp only [u]; rw [hl4]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hu_hi : u ≤ -(3527 / 10000) := by dsimp only [u]; rw [hl4]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 3529 / 10000) (umin := 3527 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonpos (by linarith only [hu_hi])]; linarith only [hu_hi])
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c5_trig_5 :
    (-(189 / 200) : ℝ) ≤ Real.cos ((282 / 5 : ℝ) * Real.log 5) ∧ Real.cos ((282 / 5 : ℝ) * Real.log 5) ≤ -(4717 / 5000) ∧
    (1637 / 5000 : ℝ) ≤ Real.sin ((282 / 5 : ℝ) * Real.log 5) ∧ Real.sin ((282 / 5 : ℝ) * Real.log 5) ≤ 3283 / 10000 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  obtain ⟨hl5_lo, hl5_hi⟩ := log_5_bounds
  let u := (282 / 5 : ℝ) * Real.log 5 - (58 : ℝ) * Real.pi / 2
  have hshift : (282 / 5 : ℝ) * Real.log 5 = (u + Real.pi) + (14 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((282 / 5 : ℝ) * Real.log 5) = -Real.cos u := by rw [hshift, cos_add_int_mul_two_pi, Real.cos_add_pi]
  have hsin_eq : Real.sin ((282 / 5 : ℝ) * Real.log 5) = -Real.sin u := by rw [hshift, sin_add_int_mul_two_pi, Real.sin_add_pi]
  have hu_lo : (-(209 / 625) : ℝ) ≤ u := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl5_lo, hl5_hi]
  have hu_hi : u ≤ -(3337 / 10000) := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl5_lo, hl5_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 209 / 625) (umin := 3337 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonpos (by linarith only [hu_hi])]; linarith only [hu_hi])
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c5_trig_6 :
    (8583 / 10000 : ℝ) ≤ Real.cos ((282 / 5 : ℝ) * Real.log 6) ∧ Real.cos ((282 / 5 : ℝ) * Real.log 6) ≤ 8667 / 10000 ∧
    (4997 / 10000 : ℝ) ≤ Real.sin ((282 / 5 : ℝ) * Real.log 6) ∧ Real.sin ((282 / 5 : ℝ) * Real.log 6) ≤ 1253 / 2500 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  obtain ⟨hl3_lo, hl3_hi⟩ := log_3_bounds
  have hl6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  let u := (282 / 5 : ℝ) * Real.log 6 - (64 : ℝ) * Real.pi / 2
  have hshift : (282 / 5 : ℝ) * Real.log 6 = u + (16 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((282 / 5 : ℝ) * Real.log 6) = Real.cos u := by rw [hshift, cos_add_int_mul_two_pi]
  have hsin_eq : Real.sin ((282 / 5 : ℝ) * Real.log 6) = Real.sin u := by rw [hshift, sin_add_int_mul_two_pi]
  have hu_lo : (5241 / 10000 : ℝ) ≤ u := by dsimp only [u]; rw [hl6]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl3_lo, hl3_hi]
  have hu_hi : u ≤ 328 / 625 := by dsimp only [u]; rw [hl6]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl3_lo, hl3_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 328 / 625) (umin := 5241 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith only [hu_lo])]; exact hu_lo)
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c5_trig_7 :
    (-(979 / 1000) : ℝ) ≤ Real.cos ((282 / 5 : ℝ) * Real.log 7) ∧ Real.cos ((282 / 5 : ℝ) * Real.log 7) ≤ -(1957 / 2000) ∧
    (2043 / 10000 : ℝ) ≤ Real.sin ((282 / 5 : ℝ) * Real.log 7) ∧ Real.sin ((282 / 5 : ℝ) * Real.log 7) ≤ 2051 / 10000 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  obtain ⟨hl7_lo, hl7_hi⟩ := log_7_bounds
  let u := (282 / 5 : ℝ) * Real.log 7 - (70 : ℝ) * Real.pi / 2
  have hshift : (282 / 5 : ℝ) * Real.log 7 = (u + Real.pi) + (17 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((282 / 5 : ℝ) * Real.log 7) = -Real.cos u := by rw [hshift, cos_add_int_mul_two_pi, Real.cos_add_pi]
  have hsin_eq : Real.sin ((282 / 5 : ℝ) * Real.log 7) = -Real.sin u := by rw [hshift, sin_add_int_mul_two_pi, Real.sin_add_pi]
  have hu_lo : (-(413 / 2000) : ℝ) ≤ u := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl7_lo, hl7_hi]
  have hu_hi : u ≤ -(1029 / 5000) := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl7_lo, hl7_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 413 / 2000) (umin := 1029 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonpos (by linarith only [hu_hi])]; linarith only [hu_hi])
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c5_trig_8 :
    (-(5051 / 10000) : ℝ) ≤ Real.cos ((282 / 5 : ℝ) * Real.log 8) ∧ Real.cos ((282 / 5 : ℝ) * Real.log 8) ≤ -(5039 / 10000) ∧
    (-(4321 / 5000) : ℝ) ≤ Real.sin ((282 / 5 : ℝ) * Real.log 8) ∧ Real.sin ((282 / 5 : ℝ) * Real.log 8) ≤ -(4279 / 5000) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  have hl8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  let u := (282 / 5 : ℝ) * Real.log 8 - (75 : ℝ) * Real.pi / 2
  have hshift : (282 / 5 : ℝ) * Real.log 8 = (u - Real.pi / 2) + (19 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((282 / 5 : ℝ) * Real.log 8) = Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  have hsin_eq : Real.sin ((282 / 5 : ℝ) * Real.log 8) = -Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.sin_neg, Real.sin_pi_div_two_sub]
  have hu_lo : (-(5293 / 10000) : ℝ) ≤ u := by dsimp only [u]; rw [hl8]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hu_hi : u ≤ -(5291 / 10000) := by dsimp only [u]; rw [hl8]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 5293 / 10000) (umin := 5291 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonpos (by linarith only [hu_hi])]; linarith only [hu_hi])
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c5_trig_9 :
    (-(169 / 1000) : ℝ) ≤ Real.cos ((282 / 5 : ℝ) * Real.log 9) ∧ Real.cos ((282 / 5 : ℝ) * Real.log 9) ≤ -(1677 / 10000) ∧
    (-(9859 / 10000) : ℝ) ≤ Real.sin ((282 / 5 : ℝ) * Real.log 9) ∧ Real.sin ((282 / 5 : ℝ) * Real.log 9) ≤ -(1971 / 2000) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  obtain ⟨hl3_lo, hl3_hi⟩ := log_3_bounds
  have hl9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  let u := (282 / 5 : ℝ) * Real.log 9 - (79 : ℝ) * Real.pi / 2
  have hshift : (282 / 5 : ℝ) * Real.log 9 = (u - Real.pi / 2) + (20 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((282 / 5 : ℝ) * Real.log 9) = Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  have hsin_eq : Real.sin ((282 / 5 : ℝ) * Real.log 9) = -Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.sin_neg, Real.sin_pi_div_two_sub]
  have hu_lo : (-(849 / 5000) : ℝ) ≤ u := by dsimp only [u]; rw [hl9]; linarith only [hpi_lo, hpi_hi, hl3_lo, hl3_hi]
  have hu_hi : u ≤ -(337 / 2000) := by dsimp only [u]; rw [hl9]; linarith only [hpi_lo, hpi_hi, hl3_lo, hl3_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 849 / 5000) (umin := 337 / 2000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonpos (by linarith only [hu_hi])]; linarith only [hu_hi])
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c5_trig_10 :
    (-(489 / 1000) : ℝ) ≤ Real.cos ((282 / 5 : ℝ) * Real.log 10) ∧ Real.cos ((282 / 5 : ℝ) * Real.log 10) ≤ -(1219 / 2500) ∧
    (-(1747 / 2000) : ℝ) ≤ Real.sin ((282 / 5 : ℝ) * Real.log 10) ∧ Real.sin ((282 / 5 : ℝ) * Real.log 10) ≤ -(8659 / 10000) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  obtain ⟨hl5_lo, hl5_hi⟩ := log_5_bounds
  have hl10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  let u := (282 / 5 : ℝ) * Real.log 10 - (83 : ℝ) * Real.pi / 2
  have hshift : (282 / 5 : ℝ) * Real.log 10 = (u - Real.pi / 2) + (21 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((282 / 5 : ℝ) * Real.log 10) = Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  have hsin_eq : Real.sin ((282 / 5 : ℝ) * Real.log 10) = -Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring, Real.sin_neg, Real.sin_pi_div_two_sub]
  have hu_lo : (-(1277 / 2500) : ℝ) ≤ u := by dsimp only [u]; rw [hl10]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl5_lo, hl5_hi]
  have hu_hi : u ≤ -(5101 / 10000) := by dsimp only [u]; rw [hl10]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl5_lo, hl5_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 1277 / 2500) (umin := 5101 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonpos (by linarith only [hu_hi])]; linarith only [hu_hi])
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c5_trig_11 :
    (-(1977 / 2000) : ℝ) ≤ Real.cos ((282 / 5 : ℝ) * Real.log 11) ∧ Real.cos ((282 / 5 : ℝ) * Real.log 11) ≤ -(4941 / 5000) ∧
    (-(1527 / 10000) : ℝ) ≤ Real.sin ((282 / 5 : ℝ) * Real.log 11) ∧ Real.sin ((282 / 5 : ℝ) * Real.log 11) ≤ -(759 / 5000) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  obtain ⟨hl11_lo, hl11_hi⟩ := log_11_bounds
  let u := (282 / 5 : ℝ) * Real.log 11 - (86 : ℝ) * Real.pi / 2
  have hshift : (282 / 5 : ℝ) * Real.log 11 = (u + Real.pi) + (21 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((282 / 5 : ℝ) * Real.log 11) = -Real.cos u := by rw [hshift, cos_add_int_mul_two_pi, Real.cos_add_pi]
  have hsin_eq : Real.sin ((282 / 5 : ℝ) * Real.log 11) = -Real.sin u := by rw [hshift, sin_add_int_mul_two_pi, Real.sin_add_pi]
  have hu_lo : (381 / 2500 : ℝ) ≤ u := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl11_lo, hl11_hi]
  have hu_hi : u ≤ 383 / 2500 := by dsimp only [u]; linarith only [hpi_lo, hpi_hi, hl11_lo, hl11_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 383 / 2500) (umin := 381 / 2500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith only [hu_lo])]; exact hu_lo)
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma c5_trig_12 :
    (-(683 / 2000) : ℝ) ≤ Real.cos ((282 / 5 : ℝ) * Real.log 12) ∧ Real.cos ((282 / 5 : ℝ) * Real.log 12) ≤ -(1703 / 5000) ∧
    (1877 / 2000 : ℝ) ≤ Real.sin ((282 / 5 : ℝ) * Real.log 12) ∧ Real.sin ((282 / 5 : ℝ) * Real.log 12) ≤ 2351 / 2500 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  obtain ⟨hl3_lo, hl3_hi⟩ := log_3_bounds
  have hl12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = 2 ^ (2 : ℕ) * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  let u := (282 / 5 : ℝ) * Real.log 12 - (89 : ℝ) * Real.pi / 2
  have hshift : (282 / 5 : ℝ) * Real.log 12 = (u + Real.pi / 2) + (22 : ℕ) * (2 * Real.pi) := by dsimp only [u]; push_cast; ring
  have hcos_eq : Real.cos ((282 / 5 : ℝ) * Real.log 12) = -Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring, Real.cos_pi_div_two_sub, Real.sin_neg]
  have hsin_eq : Real.sin ((282 / 5 : ℝ) * Real.log 12) = Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring, Real.sin_pi_div_two_sub, Real.cos_neg]
  have hu_lo : (3477 / 10000 : ℝ) ≤ u := by dsimp only [u]; rw [hl12]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl3_lo, hl3_hi]
  have hu_hi : u ≤ 871 / 2500 := by dsimp only [u]; rw [hl12]; linarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, hl3_lo, hl3_hi]
  have hb := cos_sin_small_bounds hu_lo hu_hi (umax := 871 / 2500) (umin := 3477 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith only [hu_lo])]; exact hu_lo)
  norm_num at hb
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2],
    by linarith only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]⟩

private lemma norm_zeta_c5_ge : (21 / 40 : ℝ) ≤ ‖riemannZeta ⟨1, 282 / 5⟩‖ := by
  let s : ℂ := ⟨1, 282 / 5⟩
  have hs_pos : 0 < s.re := by simp [s]
  have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.im h; simp [s] at this
  have hEM := riemannZeta_eq_eulerMaclaurin4_from12 hs_pos hs1
  have htrig2 := c5_trig_2
  have htrig3 := c5_trig_3
  have htrig4 := c5_trig_4
  have htrig5 := c5_trig_5
  have htrig6 := c5_trig_6
  have htrig7 := c5_trig_7
  have htrig8 := c5_trig_8
  have htrig9 := c5_trig_9
  have htrig10 := c5_trig_10
  have htrig11 := c5_trig_11
  have htrig12 := c5_trig_12
  let w : ℂ := 12 / (s - 1) + 1 / 2 + s / 144
  have hw_re : w.re = (73 / 144 : ℝ) := by
    dsimp only [w, s]
    simp only [Complex.add_re, Complex.one_re, div_eq_mul_inv, Complex.mul_re,
      Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_im,
      Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  have hw_im : w.im = (1009 / 5640 : ℝ) := by
    dsimp only [w, s]
    simp only [Complex.add_im, Complex.one_im, div_eq_mul_inv, Complex.mul_im,
      Complex.inv_im, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  let p12 : ℂ := 1 + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) + (4 : ℂ) ^ (-s) + (5 : ℂ) ^ (-s) + (6 : ℂ) ^ (-s) + (7 : ℂ) ^ (-s) + (8 : ℂ) ^ (-s) + (9 : ℂ) ^ (-s) + (10 : ℂ) ^ (-s) + (11 : ℂ) ^ (-s) + (12 : ℂ) ^ (-s) * w
  have hp12_re : (659 / 1000 : ℝ) ≤ p12.re := by
    have hre : p12.re = 1 + (1 / 2 : ℝ) * Real.cos ((282 / 5 : ℝ) * Real.log 2) +
        (1 / 3 : ℝ) * Real.cos ((282 / 5 : ℝ) * Real.log 3) +
        (1 / 4 : ℝ) * Real.cos ((282 / 5 : ℝ) * Real.log 4) +
        (1 / 5 : ℝ) * Real.cos ((282 / 5 : ℝ) * Real.log 5) +
        (1 / 6 : ℝ) * Real.cos ((282 / 5 : ℝ) * Real.log 6) +
        (1 / 7 : ℝ) * Real.cos ((282 / 5 : ℝ) * Real.log 7) +
        (1 / 8 : ℝ) * Real.cos ((282 / 5 : ℝ) * Real.log 8) +
        (1 / 9 : ℝ) * Real.cos ((282 / 5 : ℝ) * Real.log 9) +
        (1 / 10 : ℝ) * Real.cos ((282 / 5 : ℝ) * Real.log 10) +
        (1 / 11 : ℝ) * Real.cos ((282 / 5 : ℝ) * Real.log 11) +
        (1 / 12 : ℝ) * (Real.cos ((282 / 5 : ℝ) * Real.log 12) * w.re + Real.sin ((282 / 5 : ℝ) * Real.log 12) * w.im) := by
      dsimp only [p12]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re]
      have c2 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 2) s
      have c3 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 3) s
      have c4 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 4) s
      have c5 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 5) s
      have c6 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 6) s
      have c7 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 7) s
      have c8 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 8) s
      have c9 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 9) s
      have c10 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 10) s
      have c11 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 11) s
      have c12 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 12) s
      have s12 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 12) s
      simp only [s] at c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 s12
      have rp2 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
      have rp3 : (3 : ℝ) ^ (-(1 : ℝ)) = 1 / 3 := by rw [Real.rpow_neg_one]; norm_num
      have rp4 : (4 : ℝ) ^ (-(1 : ℝ)) = 1 / 4 := by rw [Real.rpow_neg_one]; norm_num
      have rp5 : (5 : ℝ) ^ (-(1 : ℝ)) = 1 / 5 := by rw [Real.rpow_neg_one]; norm_num
      have rp6 : (6 : ℝ) ^ (-(1 : ℝ)) = 1 / 6 := by rw [Real.rpow_neg_one]; norm_num
      have rp7 : (7 : ℝ) ^ (-(1 : ℝ)) = 1 / 7 := by rw [Real.rpow_neg_one]; norm_num
      have rp8 : (8 : ℝ) ^ (-(1 : ℝ)) = 1 / 8 := by rw [Real.rpow_neg_one]; norm_num
      have rp9 : (9 : ℝ) ^ (-(1 : ℝ)) = 1 / 9 := by rw [Real.rpow_neg_one]; norm_num
      have rp10 : (10 : ℝ) ^ (-(1 : ℝ)) = 1 / 10 := by rw [Real.rpow_neg_one]; norm_num
      have rp11 : (11 : ℝ) ^ (-(1 : ℝ)) = 1 / 11 := by rw [Real.rpow_neg_one]; norm_num
      have rp12 : (12 : ℝ) ^ (-(1 : ℝ)) = 1 / 12 := by rw [Real.rpow_neg_one]; norm_num
      rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, rp2] at c2
      rw [show ((3 : ℝ) : ℂ) = (3 : ℂ) by norm_num, rp3] at c3
      rw [show ((4 : ℝ) : ℂ) = (4 : ℂ) by norm_num, rp4] at c4
      rw [show ((5 : ℝ) : ℂ) = (5 : ℂ) by norm_num, rp5] at c5
      rw [show ((6 : ℝ) : ℂ) = (6 : ℂ) by norm_num, rp6] at c6
      rw [show ((7 : ℝ) : ℂ) = (7 : ℂ) by norm_num, rp7] at c7
      rw [show ((8 : ℝ) : ℂ) = (8 : ℂ) by norm_num, rp8] at c8
      rw [show ((9 : ℝ) : ℂ) = (9 : ℂ) by norm_num, rp9] at c9
      rw [show ((10 : ℝ) : ℂ) = (10 : ℂ) by norm_num, rp10] at c10
      rw [show ((11 : ℝ) : ℂ) = (11 : ℂ) by norm_num, rp11] at c11
      rw [show ((12 : ℝ) : ℂ) = (12 : ℂ) by norm_num, rp12] at c12 s12
      rw [c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, s12]; ring
    rw [hre, hw_re, hw_im]
    linarith only [htrig2.1, htrig2.2.1, htrig3.1, htrig3.2.1, htrig4.1, htrig4.2.1, htrig5.1, htrig5.2.1, htrig6.1, htrig6.2.1, htrig7.1, htrig7.2.1, htrig8.1, htrig8.2.1, htrig9.1, htrig9.2.1, htrig10.1, htrig10.2.1, htrig11.1, htrig11.2.1, htrig12.1, htrig12.2.1, htrig12.2.2.1, htrig12.2.2.2]
  have hp12_im : p12.im ≤ -(113 / 500) := by
    have him : p12.im = -((1 / 2 : ℝ) * Real.sin ((282 / 5 : ℝ) * Real.log 2)) -
        (1 / 3 : ℝ) * Real.sin ((282 / 5 : ℝ) * Real.log 3) -
        (1 / 4 : ℝ) * Real.sin ((282 / 5 : ℝ) * Real.log 4) -
        (1 / 5 : ℝ) * Real.sin ((282 / 5 : ℝ) * Real.log 5) -
        (1 / 6 : ℝ) * Real.sin ((282 / 5 : ℝ) * Real.log 6) -
        (1 / 7 : ℝ) * Real.sin ((282 / 5 : ℝ) * Real.log 7) -
        (1 / 8 : ℝ) * Real.sin ((282 / 5 : ℝ) * Real.log 8) -
        (1 / 9 : ℝ) * Real.sin ((282 / 5 : ℝ) * Real.log 9) -
        (1 / 10 : ℝ) * Real.sin ((282 / 5 : ℝ) * Real.log 10) -
        (1 / 11 : ℝ) * Real.sin ((282 / 5 : ℝ) * Real.log 11) +
        (1 / 12 : ℝ) * (Real.cos ((282 / 5 : ℝ) * Real.log 12) * w.im - Real.sin ((282 / 5 : ℝ) * Real.log 12) * w.re) := by
      dsimp only [p12]
      simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im]
      have s2 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 2) s
      have s3 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 3) s
      have s4 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 4) s
      have s5 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 5) s
      have s6 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 6) s
      have s7 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 7) s
      have s8 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 8) s
      have s9 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 9) s
      have s10 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 10) s
      have s11 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 11) s
      have s12 := cpow_neg_im_eq (by norm_num : (0 : ℝ) < 12) s
      have c12 := cpow_neg_re_eq (by norm_num : (0 : ℝ) < 12) s
      simp only [s] at s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 c12
      have rp2 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
      have rp3 : (3 : ℝ) ^ (-(1 : ℝ)) = 1 / 3 := by rw [Real.rpow_neg_one]; norm_num
      have rp4 : (4 : ℝ) ^ (-(1 : ℝ)) = 1 / 4 := by rw [Real.rpow_neg_one]; norm_num
      have rp5 : (5 : ℝ) ^ (-(1 : ℝ)) = 1 / 5 := by rw [Real.rpow_neg_one]; norm_num
      have rp6 : (6 : ℝ) ^ (-(1 : ℝ)) = 1 / 6 := by rw [Real.rpow_neg_one]; norm_num
      have rp7 : (7 : ℝ) ^ (-(1 : ℝ)) = 1 / 7 := by rw [Real.rpow_neg_one]; norm_num
      have rp8 : (8 : ℝ) ^ (-(1 : ℝ)) = 1 / 8 := by rw [Real.rpow_neg_one]; norm_num
      have rp9 : (9 : ℝ) ^ (-(1 : ℝ)) = 1 / 9 := by rw [Real.rpow_neg_one]; norm_num
      have rp10 : (10 : ℝ) ^ (-(1 : ℝ)) = 1 / 10 := by rw [Real.rpow_neg_one]; norm_num
      have rp11 : (11 : ℝ) ^ (-(1 : ℝ)) = 1 / 11 := by rw [Real.rpow_neg_one]; norm_num
      have rp12 : (12 : ℝ) ^ (-(1 : ℝ)) = 1 / 12 := by rw [Real.rpow_neg_one]; norm_num
      rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, rp2] at s2
      rw [show ((3 : ℝ) : ℂ) = (3 : ℂ) by norm_num, rp3] at s3
      rw [show ((4 : ℝ) : ℂ) = (4 : ℂ) by norm_num, rp4] at s4
      rw [show ((5 : ℝ) : ℂ) = (5 : ℂ) by norm_num, rp5] at s5
      rw [show ((6 : ℝ) : ℂ) = (6 : ℂ) by norm_num, rp6] at s6
      rw [show ((7 : ℝ) : ℂ) = (7 : ℂ) by norm_num, rp7] at s7
      rw [show ((8 : ℝ) : ℂ) = (8 : ℂ) by norm_num, rp8] at s8
      rw [show ((9 : ℝ) : ℂ) = (9 : ℂ) by norm_num, rp9] at s9
      rw [show ((10 : ℝ) : ℂ) = (10 : ℂ) by norm_num, rp10] at s10
      rw [show ((11 : ℝ) : ℂ) = (11 : ℂ) by norm_num, rp11] at s11
      rw [show ((12 : ℝ) : ℂ) = (12 : ℂ) by norm_num, rp12] at c12 s12
      rw [s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, c12]; ring
    rw [him, hw_re, hw_im]
    linarith only [htrig2.2.2.1, htrig2.2.2.2, htrig3.2.2.1, htrig3.2.2.2, htrig4.2.2.1, htrig4.2.2.2, htrig5.2.2.1, htrig5.2.2.2, htrig6.2.2.1, htrig6.2.2.2, htrig7.2.2.1, htrig7.2.2.2, htrig8.2.2.1, htrig8.2.2.2, htrig9.2.2.1, htrig9.2.2.2, htrig10.2.2.1, htrig10.2.2.2, htrig11.2.2.1, htrig11.2.2.2, htrig12.2.2.1, htrig12.2.2.2, htrig12.1, htrig12.2.1]
  have hp12_norm : (87 / 125 : ℝ) ≤ ‖p12‖ := by
    have hsq : (87 / 125 : ℝ) ^ 2 ≤ ‖p12‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith only [hp12_re, hp12_im]
    nlinarith only [hsq, norm_nonneg p12]
  have hrem : ‖(s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail12 s‖ ≤ 171 / 1000 := by
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have hc12 := norm_cTerm4Tail12_le hs_pos
    have h12pow : (12 : ℝ) ^ (-(s.re + 3)) = 1 / 20736 := by
      rw [show -(s.re + 3 : ℝ) = ((-4 : ℤ) : ℝ) by simp [s]; norm_num, Real.rpow_intCast]
      norm_num
    rw [h12pow] at hc12
    have hn0 : ‖s‖ ≤ 113 / 2 := by
      have hsq : ‖s‖ ^ 2 ≤ (113 / 2 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; norm_num
      nlinarith only [hsq, norm_nonneg s]
    have hn1 : ‖s + 1‖ ≤ 113 / 2 := by
      have hsq : ‖s + 1‖ ^ 2 ≤ (113 / 2 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; norm_num
      nlinarith only [hsq, norm_nonneg (s + 1)]
    have hn2 : ‖s + 2‖ ≤ 113 / 2 := by
      have hsq : ‖s + 2‖ ^ 2 ≤ (113 / 2 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; norm_num
      nlinarith only [hsq, norm_nonneg (s + 2)]
    have hn3 : ‖s + 3‖ ≤ 283 / 5 := by
      have hsq : ‖s + 3‖ ^ 2 ≤ (283 / 5 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; norm_num
      nlinarith only [hsq, norm_nonneg (s + 3)]
    have hprod : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤ (113 / 2) * (113 / 2) * (113 / 2) * (283 / 5) := by
      have p01 := mul_le_mul hn0 hn1 (norm_nonneg _) (by norm_num)
      have p23 := mul_le_mul hn2 hn3 (norm_nonneg _) (by norm_num)
      have hp := mul_le_mul p01 p23 (by positivity) (by positivity)
      linarith only [hp]
    have hc12' : ‖cTerm4Tail12 s‖ ≤ (1 / 120) * (1 / 20736) := by
      have hre : 30 * (s.re + 3) = 120 := by simp [s]; norm_num
      rw [hre] at hc12
      exact hc12
    have hmul := mul_le_mul (div_le_div_of_nonneg_right hprod (by norm_num : (0 : ℝ) ≤ 24))
      hc12' (norm_nonneg _) (by positivity)
    linarith only [hmul]
  have htri := norm_sub_norm_le p12 ((s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail12 s)
  change (21 / 40 : ℝ) ≤ ‖riemannZeta s‖
  rw [hEM]
  change (21 / 40 : ℝ) ≤ ‖p12 - (s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail12 s‖
  linarith only [hp12_norm, hrem, htri]

private lemma disk5_hbound :
    ((IubC1 (19 / 5) - 1 / 2) / 2) * (Real.log (282 / 5 / 2) - Real.log Real.pi) +
    ((1 / 8) + (3 / 4) * ((19 / 5 : ℝ) / 2) * (2 / Real.pi) +
      (3 / 2) * ((19 / 5 : ℝ) / 2) ^ 2 * (1 / 2) +
      ((19 / 5 : ℝ) / 2) ^ 3 * (4 / (3 * Real.pi))) / (6 * ((282 / 5 - 19 / 5 : ℝ) / 2) ^ 2) +
    (1 / 4) * (Real.log (282 / 5 / 2) - (1 / 2) * Real.log ((282 / 5 / 2 : ℝ) ^ 2 - ((19 / 5 : ℝ) / 2) ^ 2)) +
    (IubC1 (19 / 5) + 1) / (4 * ((282 / 5 - 19 / 5 : ℝ) / 2)) +
    (1 / 2) * Real.exp (-Real.pi * (282 / 5)) +
    ((1 / 4) * Real.log (113 / 100) + (1 / 8) * Real.log (141 / 100) +
      (1 / 8) * Real.log (39 / 10) + (1 / 16) * Real.log (817 / 100) +
      (1 / 16) * Real.log (347 / 50) + (1 / 8) * Real.log (63 / 25) +
      (1 / 4) * Real.log (133 / 100)) -
    Real.log (21 / 40) < Real.log ((19 / 5 : ℝ) ^ 2 / (407 / 1000)) := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hinv_pi_lo : (10000 / 31416 : ℝ) < 1 / Real.pi := by
    have h1 : (10000 / 31416 : ℝ) = 1 / (31416 / 10000) := by norm_num
    rw [h1]; exact one_div_lt_one_div_of_lt Real.pi_pos hpi_hi
  have hinv_pi_hi : 1 / Real.pi < 10000 / 31415 := by
    have h1 : (10000 / 31415 : ℝ) = 1 / (31415 / 10000) := by norm_num
    rw [h1]; exact one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 31415 / 10000) hpi_lo
  have hIub_hi : IubC1 (19 / 5) < 2441 / 1000 := by
    dsimp only [IubC1]
    have hc : (2 * (19 / 5 : ℝ) + 1 / (4 * (19 / 5 : ℝ)) + 1 / (32 * (19 / 5 : ℝ) ^ 3)) = 8413369 / 1097440 := by norm_num
    have hdiv : (8413369 / 1097440 : ℝ) / Real.pi = (8413369 / 1097440 : ℝ) * (1 / Real.pi) := by ring
    rw [hc, hdiv]
    linarith only [hinv_pi_hi]
  have hIub_lo : (1 / 2 : ℝ) < IubC1 (19 / 5) := by
    dsimp only [IubC1]
    have hc : (2 * (19 / 5 : ℝ) + 1 / (4 * (19 / 5 : ℝ)) + 1 / (32 * (19 / 5 : ℝ) ^ 3)) = 8413369 / 1097440 := by norm_num
    have hdiv : (8413369 / 1097440 : ℝ) / Real.pi = (8413369 / 1097440 : ℝ) * (1 / Real.pi) := by ring
    rw [hc, hdiv]
    linarith only [hinv_pi_lo]
  have hlpi : (143 / 125 : ℝ) < Real.log Real.pi := by
    have h1 : (143 / 125 : ℝ) < Real.log (31415 / 10000) :=
      lt_log_of_exp_div_lt (k := 2) (r := 443 / 250) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
    exact h1.trans (Real.log_lt_log (by norm_num) hpi_lo)
  have hlt0 : Real.log (282 / 5 / 2 : ℝ) < 3341 / 1000 := by
    rw [show (282 / 5 / 2 : ℝ) = 141 / 5 by norm_num]
    exact log_lt_of_exp_div_gt (k := 3) (r := 609 / 200) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hldiff : (6673 / 1000 : ℝ) < Real.log ((282 / 5 / 2 : ℝ) ^ 2 - ((19 / 5 : ℝ) / 2) ^ 2) := by
    rw [show (282 / 5 / 2 : ℝ) ^ 2 - ((19 / 5 : ℝ) / 2) ^ 2 = 79163 / 100 by norm_num]
    exact lt_log_of_exp_div_lt (k := 7) (r := 3243 / 1250) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hlM1 : Real.log (113 / 100 : ℝ) < 31 / 250 :=
    log_lt_of_exp_div_gt (k := 1) (r := 283 / 250) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM2 : Real.log (141 / 100 : ℝ) < 69 / 200 :=
    log_lt_of_exp_div_gt (k := 1) (r := 1411 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM3 : Real.log (39 / 10 : ℝ) < 681 / 500 :=
    log_lt_of_exp_div_gt (k := 1) (r := 3901 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM4 : Real.log (817 / 100 : ℝ) < 1051 / 500 :=
    log_lt_of_exp_div_gt (k := 2) (r := 143 / 50) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM5 : Real.log (347 / 50 : ℝ) < 1939 / 1000 :=
    log_lt_of_exp_div_gt (k := 2) (r := 659 / 250) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM6 : Real.log (63 / 25 : ℝ) < 463 / 500 :=
    log_lt_of_exp_div_gt (k := 1) (r := 2523 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM7 : Real.log (133 / 100 : ℝ) < 287 / 1000 :=
    log_lt_of_exp_div_gt (k := 1) (r := 333 / 250) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlzc : (-(323 / 500) : ℝ) < Real.log (21 / 40) := by
    have hinv : Real.log (40 / 21 : ℝ) < 323 / 500 :=
      log_lt_of_exp_div_gt (k := 1) (r := 1907 / 1000) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
    have heq : Real.log (21 / 40 : ℝ) = -Real.log (40 / 21 : ℝ) := by
      rw [show (21 / 40 : ℝ) = (40 / 21 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith only [hinv, heq]
  have hlr : (3567 / 1000 : ℝ) < Real.log ((19 / 5 : ℝ) ^ 2 / (407 / 1000)) := by
    rw [show (19 / 5 : ℝ) ^ 2 / (407 / 1000) = 14440 / 407 by norm_num]
    exact lt_log_of_exp_div_lt (k := 4) (r := 61 / 25) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hexp : Real.exp (-Real.pi * (282 / 5)) < 1 / 1000 := by
    rw [show -Real.pi * (282 / 5) = -(Real.pi * (282 / 5)) by ring, Real.exp_neg,
      inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have h1 : (1000 : ℝ) < Real.exp 10 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 9
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have h2 : Real.exp 10 < Real.exp (Real.pi * (282 / 5)) := Real.exp_lt_exp.mpr (by linarith only [hpi_lo])
    norm_num
    linarith only [h1, h2]
  have hlog_sub_pos : 0 < Real.log (282 / 5 / 2 : ℝ) - Real.log Real.pi := by
    have hlt : Real.pi < (282 / 5 / 2 : ℝ) := by linarith only [hpi_hi]
    linarith [Real.log_lt_log Real.pi_pos hlt]
  have hmain : ((IubC1 (19 / 5) - 1 / 2) / 2) * (Real.log (282 / 5 / 2 : ℝ) - Real.log Real.pi) <
      ((2441 / 1000 - 1 / 2) / 2) * (3341 / 1000 - 143 / 125) :=
    mul_lt_mul'' (by linarith only [hIub_hi]) (by linarith only [hlt0, hlpi])
      (by linarith only [hIub_lo]) hlog_sub_pos.le
  have hd2 : (2 : ℝ) / Real.pi = 2 * (1 / Real.pi) := by ring
  have hd3 : (4 : ℝ) / (3 * Real.pi) = (4 / 3 : ℝ) * (1 / Real.pi) := by ring
  have ht1 : ((1 / 8) + (3 / 4) * ((19 / 5 : ℝ) / 2) * (2 / Real.pi) +
      (3 / 2) * ((19 / 5 : ℝ) / 2) ^ 2 * (1 / 2) +
      ((19 / 5 : ℝ) / 2) ^ 3 * (4 / (3 * Real.pi))) / (6 * ((282 / 5 - 19 / 5 : ℝ) / 2) ^ 2) < 1 / 500 := by
    rw [div_lt_iff₀ (by norm_num), hd2, hd3]
    linarith only [hinv_pi_hi]
  have ht2 : (IubC1 (19 / 5) + 1) / (4 * ((282 / 5 - 19 / 5 : ℝ) / 2)) < 33 / 1000 := by
    rw [div_lt_iff₀ (by norm_num)]
    linarith only [hIub_hi]
  linarith only [hmain, ht1, ht2, hlt0, hldiff, hlM1, hlM2, hlM3, hlM4, hlM5, hlM6, hlM7, hlzc, hlr, hexp]

private lemma disk5_cm_norm (θ : ℝ) :
    ‖circleReflC1 (282 / 5) (19 / 5) θ‖ ≤ 302 / 5 ∧
    ‖circleReflC1 (282 / 5) (19 / 5) θ + 1‖ ≤ 121 / 2 ∧
    ‖circleReflC1 (282 / 5) (19 / 5) θ + 2‖ ≤ 303 / 5 ∧
    ‖circleReflC1 (282 / 5) (19 / 5) θ + 3‖ ≤ 304 / 5 ∧
    (263 / 5 : ℝ) ≤ (circleReflC1 (282 / 5) (19 / 5) θ).im := by
  set z := circleReflC1 (282 / 5) (19 / 5) θ
  have hzre_lo : (1 / 2 : ℝ) ≤ z.re := by
    simp only [z, circleReflC1]; linarith [abs_nonneg (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)]
  have hzre_hi : z.re ≤ 24 / 5 := by
    simp only [z, circleReflC1]
    have htri : |1 / 2 + (19 / 5 : ℝ) * Real.cos θ| ≤ 1 / 2 + (19 / 5 : ℝ) := by
      have h1 : |1 / 2 + (19 / 5 : ℝ) * Real.cos θ| ≤ |1 / 2| + |(19 / 5 : ℝ) * Real.cos θ| := abs_add_le _ _
      have habs_half : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [habs_half, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 19 / 5)] at h1
      nlinarith [Real.abs_cos_le_one θ]
    linarith
  have hzim_hi : z.im ≤ 301 / 5 := by
    simp only [z, circleReflC1]; nlinarith [Real.sin_le_one θ]
  have hzim_lo : (263 / 5 : ℝ) ≤ z.im := by
    simp only [z, circleReflC1]; nlinarith [Real.neg_one_le_sin θ]
  refine ⟨?_, ?_, ?_, ?_, hzim_lo⟩
  · have : ‖z‖ ^ 2 ≤ (302 / 5 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
    nlinarith [norm_nonneg z]
  · have : ‖z + 1‖ ^ 2 ≤ (121 / 2 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    nlinarith [norm_nonneg (z + 1)]
  · have : ‖z + 2‖ ^ 2 ≤ (303 / 5 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    nlinarith [norm_nonneg (z + 2)]
  · have : ‖z + 3‖ ^ 2 ≤ (304 / 5 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    nlinarith [norm_nonneg (z + 3)]

private lemma disk5_band1 : ∀ θ ∈ Icc (-Real.pi / 4) (Real.pi / 4),
    ‖riemannZeta (circleReflC1 (282 / 5) (19 / 5) θ)‖ ≤ 113 / 100 := by
  intro θ hθ
  have hre : (18 / 5 : ℝ) ≤ (circleReflC1 (282 / 5) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos (Real.pi / 4) ≤ Real.cos θ := by
      rw [← Real.cos_abs θ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩)
    have habs := le_abs_self (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_pi_div_four_gt]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk5_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 18 / 5) (t_lo := 263 / 5) (S0 := 302 / 5)
    (S1 := 121 / 2) (S2 := 303 / 5) (S3 := 304 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 18 / 5) (r := 83 / 1000) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 18 / 5) (r := 1 / 50) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 18 / 5) (r := 7 / 1000) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 18 / 5) (r := 1 / 250) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 18 / 5) (r := 1 / 500) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 18 / 5) (r := 1 / 1000) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 18 / 5) (r := 1 / 1000) (p := 18) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8s : (8 : ℝ) ^ (-(((18 / 5 : ℝ)) + 3)) = (8 : ℝ) ^ (-(18 / 5 : ℝ)) / 512 := by
    rw [show -(((18 / 5 : ℝ)) + 3) = -(18 / 5 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  linarith only [h, h2, h3, h4, h5, h6, h7, h8]

private lemma disk5_band2 : ∀ θ ∈ Icc (-3 * Real.pi / 8) (3 * Real.pi / 8),
    Real.pi / 4 ≤ |θ| → ‖riemannZeta (circleReflC1 (282 / 5) (19 / 5) θ)‖ ≤ 141 / 100 := by
  intro θ hθ _
  have hre : (12 / 5 : ℝ) ≤ (circleReflC1 (282 / 5) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos (3 * Real.pi / 8) ≤ Real.cos θ := by
      rw [← Real.cos_abs θ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩)
    have habs := le_abs_self (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_three_pi_div_eight_ge]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk5_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 12 / 5) (t_lo := 263 / 5) (S0 := 302 / 5)
    (S1 := 121 / 2) (S2 := 303 / 5) (S3 := 304 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 12 / 5) (r := 19 / 100) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 12 / 5) (r := 9 / 125) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 12 / 5) (r := 9 / 250) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 12 / 5) (r := 11 / 500) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 12 / 5) (r := 7 / 500) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 12 / 5) (r := 1 / 100) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 12 / 5) (r := 7 / 1000) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8s : (8 : ℝ) ^ (-(((12 / 5 : ℝ)) + 3)) = (8 : ℝ) ^ (-(12 / 5 : ℝ)) / 512 := by
    rw [show -(((12 / 5 : ℝ)) + 3) = -(12 / 5 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  linarith only [h, h2, h3, h4, h5, h6, h7, h8]

private lemma disk5_band3 : ∀ θ ∈ Icc (-Real.pi / 2) (Real.pi / 2),
    3 * Real.pi / 8 ≤ |θ| → ‖riemannZeta (circleReflC1 (282 / 5) (19 / 5) θ)‖ ≤ 39 / 10 := by
  intro θ hθ _
  have hre : (1 : ℝ) ≤ (circleReflC1 (282 / 5) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
    have habs := le_abs_self (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk5_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 1) (t_lo := 263 / 5) (S0 := 302 / 5)
    (S1 := 121 / 2) (S2 := 303 / 5) (S3 := 304 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  have h3 : (3 : ℝ) ^ (-(1 : ℝ)) = 1 / 3 := by rw [Real.rpow_neg_one]; norm_num
  have h4 : (4 : ℝ) ^ (-(1 : ℝ)) = 1 / 4 := by rw [Real.rpow_neg_one]; norm_num
  have h5 : (5 : ℝ) ^ (-(1 : ℝ)) = 1 / 5 := by rw [Real.rpow_neg_one]; norm_num
  have h6 : (6 : ℝ) ^ (-(1 : ℝ)) = 1 / 6 := by rw [Real.rpow_neg_one]; norm_num
  have h7 : (7 : ℝ) ^ (-(1 : ℝ)) = 1 / 7 := by rw [Real.rpow_neg_one]; norm_num
  have h8 : (8 : ℝ) ^ (-(1 : ℝ)) = 1 / 8 := by rw [Real.rpow_neg_one]; norm_num
  have h8s : (8 : ℝ) ^ (-(((1 : ℝ)) + 3)) = (8 : ℝ) ^ (-(1 : ℝ)) / 512 := by
    rw [show -(((1 : ℝ)) + 3) = -(1 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  rw [h2, h3, h4, h5, h6, h7, h8] at h
  linarith only [h]

private lemma disk5_band4 : ∀ θ ∈ Icc (-9 * Real.pi / 16) (9 * Real.pi / 16),
    Real.pi / 2 ≤ |θ| → ‖riemannZeta (circleReflC1 (282 / 5) (19 / 5) θ)‖ ≤ 817 / 100 := by
  intro θ _ _
  have hre : (1 / 2 : ℝ) ≤ (circleReflC1 (282 / 5) (19 / 5) θ).re := by
    simp only [circleReflC1]
    linarith [abs_nonneg (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk5_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 1 / 2) (t_lo := 263 / 5) (S0 := 302 / 5)
    (S1 := 121 / 2) (S2 := 303 / 5) (S3 := 304 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 1 / 2) (r := 177 / 250) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 1 / 2) (r := 289 / 500) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    have := rpow_neg_half_bounds (n := 4) (lo := 1 / 2) (hi := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 1 / 2) (r := 56 / 125) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 1 / 2) (r := 409 / 1000) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 1 / 2) (r := 189 / 500) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 1 / 2) (r := 177 / 500) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8s : (8 : ℝ) ^ (-(((1 / 2 : ℝ)) + 3)) = (8 : ℝ) ^ (-(1 / 2 : ℝ)) / 512 := by
    rw [show -(((1 / 2 : ℝ)) + 3) = -(1 / 2 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  rw [h4] at h
  linarith only [h, h2, h3, h5, h6, h7, h8]

private lemma disk5_band5 : ∀ θ ∈ Icc (-5 * Real.pi / 8) (5 * Real.pi / 8),
    9 * Real.pi / 16 ≤ |θ| → ‖riemannZeta (circleReflC1 (282 / 5) (19 / 5) θ)‖ ≤ 347 / 50 := by
  intro θ hθ hlo
  have hre : (3 / 5 : ℝ) ≤ (circleReflC1 (282 / 5) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos θ ≤ -Real.cos (7 * Real.pi / 16) := by
      rw [← Real.cos_abs θ, ← Real.cos_pi_sub (7 * Real.pi / 16)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩)
        (by linarith [hlo])
    have habs := neg_le_abs (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_seven_pi_div_sixteen_ge]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk5_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 3 / 5) (t_lo := 263 / 5) (S0 := 302 / 5)
    (S1 := 121 / 2) (S2 := 303 / 5) (S3 := 304 / 5)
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
  have h8s : (8 : ℝ) ^ (-(((3 / 5 : ℝ)) + 3)) = (8 : ℝ) ^ (-(3 / 5 : ℝ)) / 512 := by
    rw [show -(((3 / 5 : ℝ)) + 3) = -(3 / 5 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  linarith only [h, h2, h3, h4, h5, h6, h7, h8]

private lemma disk5_band6 : ∀ θ ∈ Icc (-3 * Real.pi / 4) (3 * Real.pi / 4),
    5 * Real.pi / 8 ≤ |θ| → ‖riemannZeta (circleReflC1 (282 / 5) (19 / 5) θ)‖ ≤ 63 / 25 := by
  intro θ hθ hlo
  have hre : (7 / 5 : ℝ) ≤ (circleReflC1 (282 / 5) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos θ ≤ -Real.cos (3 * Real.pi / 8) := by
      rw [← Real.cos_abs θ, ← Real.cos_pi_sub (3 * Real.pi / 8)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩)
        (by linarith [hlo])
    have habs := neg_le_abs (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_three_pi_div_eight_ge]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk5_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 7 / 5) (t_lo := 263 / 5) (S0 := 302 / 5)
    (S1 := 121 / 2) (S2 := 303 / 5) (S3 := 304 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 7 / 5) (r := 379 / 1000) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 7 / 5) (r := 43 / 200) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 7 / 5) (r := 18 / 125) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 7 / 5) (r := 53 / 500) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 7 / 5) (r := 41 / 500) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 7 / 5) (r := 33 / 500) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 7 / 5) (r := 11 / 200) (p := 7) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8s : (8 : ℝ) ^ (-(((7 / 5 : ℝ)) + 3)) = (8 : ℝ) ^ (-(7 / 5 : ℝ)) / 512 := by
    rw [show -(((7 / 5 : ℝ)) + 3) = -(7 / 5 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  linarith only [h, h2, h3, h4, h5, h6, h7, h8]

private lemma disk5_band7 : ∀ θ ∈ Icc (-Real.pi) Real.pi,
    3 * Real.pi / 4 ≤ |θ| → ‖riemannZeta (circleReflC1 (282 / 5) (19 / 5) θ)‖ ≤ 133 / 100 := by
  intro θ hθ hlo
  have hre : (13 / 5 : ℝ) ≤ (circleReflC1 (282 / 5) (19 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos θ ≤ -Real.cos (Real.pi / 4) := by
      rw [← Real.cos_abs θ, ← Real.cos_pi_sub (Real.pi / 4)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩)
        (by linarith [hlo])
    have habs := neg_le_abs (1 / 2 + (19 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_pi_div_four_gt]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := disk5_cm_norm θ
  have h := norm_riemannZeta_em4_from8_le (σ₀ := 13 / 5) (t_lo := 263 / 5) (S0 := 302 / 5)
    (S1 := 121 / 2) (S2 := 303 / 5) (S3 := 304 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 13 / 5) (r := 33 / 200) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 13 / 5) (r := 29 / 500) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 13 / 5) (r := 7 / 250) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 13 / 5) (r := 2 / 125) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 13 / 5) (r := 1 / 100) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 13 / 5) (r := 7 / 1000) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 13 / 5) (r := 1 / 200) (p := 13) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8s : (8 : ℝ) ^ (-(((13 / 5 : ℝ)) + 3)) = (8 : ℝ) ^ (-(13 / 5 : ℝ)) / 512 := by
    rw [show -(((13 / 5 : ℝ)) + 3) = -(13 / 5 : ℝ) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
    norm_num [Real.rpow_neg]
    try ring
  rw [h8s] at h
  linarith only [h, h2, h3, h4, h5, h6, h7, h8]

private lemma disk5_zero_free {ρ : ℂ} (hρ_gt : 1 / 2 < ρ.re) (hρ_lt : ρ.re < 1)
    (him_gt : 2801 / 50 < ρ.im) (him_le : ρ.im ≤ 113 / 2) : riemannZeta ρ ≠ 0 := by
  have him_abs : |ρ.im - (282 / 5)| ≤ 19 / 50 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact jensen_disk_zero_free_c1 (t₀ := 282 / 5) (R := 19 / 5) (P₀ := 407 / 1000) (h := 19 / 50)
    (M₁ := 113 / 100) (M₂ := 141 / 100) (M₃ := 39 / 10) (M₄ := 817 / 100)
    (M₅ := 347 / 50) (M₆ := 63 / 25) (M₇ := 133 / 100) (zc := 21 / 40)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_zeta_c5_ge disk5_band1 disk5_band2 disk5_band3 disk5_band4
    disk5_band5 disk5_band6 disk5_band7 disk5_hbound hρ_gt hρ_lt him_abs


end OMA.P_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3

theorem OMA.solution : OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  open OMA.P_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3 in
  intro s hs_gt hs_lt him_gt him_le
  by_cases h1 : s.im ≤ 5129 / 100
  · exact disk1_zero_free hs_gt hs_lt him_gt h1
  · have h1' : 5129 / 100 < s.im := not_le.mp h1
    by_cases h2 : s.im ≤ 2641 / 50
    · exact disk2_zero_free hs_gt hs_lt h1' h2
    · have h2' : 2641 / 50 < s.im := not_le.mp h2
      by_cases h3 : s.im ≤ 5407 / 100
      · exact disk3_zero_free hs_gt hs_lt h2' h3
      · have h3' : 5407 / 100 < s.im := not_le.mp h3
        by_cases h4 : s.im ≤ 2801 / 50
        · exact disk4_zero_free hs_gt hs_lt h3' h4
        · have h4' : 2801 / 50 < s.im := not_le.mp h4
          exact disk5_zero_free hs_gt hs_lt h4' him_le
