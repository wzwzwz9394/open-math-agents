import OMAReductions.R_mo_295430_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_295430_R1_H2_R1_H1_R1.H2 := by
  open OMA.S_mo_295430 Set Filter Pointwise in
  rintro n z hn hz - - - - ⟨δ, hδ, hsep⟩ - hper ⟨r, hr, hloc⟩ ⟨M₀, hM, hM₀⟩
  rw [iUnion_add_left_image] at *
  set U₀ := (fun y => z * y) '' integers n z + tile n z
  have h1 : (1 : ℝ) < ‖z‖ := (one_lt_sq_iff₀ (norm_nonneg z)).1 (by rw [hz]; exact_mod_cast hn)
  have hn0 : (0 : ℝ) < n := by norm_cast; omega
  have hU₀c : IsClosed U₀ := (isClosedMap_smul₀ z _ (Metric.isClosed_of_pairwise_le_dist hδ
    fun a ha b hb h => (hsep a ha b hb h).trans_eq (dist_eq_norm a b).symm)).add_right_of_isCompact
    (isCompact_range (continuous_tsum (fun j => by fun_prop) ((summable_geometric_of_lt_one
    (by positivity) (inv_lt_one_of_one_lt₀ h1)).mul_left (n * ‖z‖⁻¹)) fun j d => by
      rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast, pow_succ', ← mul_assoc]
      gcongr
      exact_mod_cast (d j).2.le))
  have key : ∀ m : ℕ, ∃ k ≥ m, ∃ v ∈ Metric.closedBall 0 (n + M₀ + 1) ∩ {c : ℂ | 1 ≤ |c.im|},
      ∀ x, |x.im| + n + M₀ + 1 < r * ‖z‖ ^ k → (x ∈ U₀ ↔ v + x ∈ U₀) := fun m => by
    obtain ⟨k, hk, y₁, hy₁, y₂, hy₂, ha, hb⟩ := hM₀ (m + 1)
    generalize hw : z ^ k * (y₁ - y₂) = w at ha hb
    have Q : ∀ j : ℕ, ∀ x, |x.im| + n + j * |w.im| < r * ‖z‖ ^ k → (x ∈ U₀ ↔ j • w + x ∈ U₀) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro x hx
        have := abs_add_le w.im x.im
        have := mul_nonneg j.cast_nonneg (abs_nonneg w.im)
        push_cast at hx
        rw [succ_nsmul, add_assoc, ← ih (w + x) (by rw [Complex.add_im]; linarith),
          hloc k (by omega) _ hy₁ x (by linarith),
          hloc k (by omega) _ hy₂ (w + x) (by rw [Complex.add_im]; linarith), ← hw]
        congr! 1
        ring
    obtain ⟨q, hq1, hq2⟩ : ∃ q : ℕ, 1 ≤ q * |w.im| ∧ q * |w.im| ≤ M₀ + 1 :=
      ⟨⌈|w.im|⁻¹⌉₊, by nlinarith [Nat.le_ceil |w.im|⁻¹, inv_mul_cancel₀ ha.ne'],
        by nlinarith [Nat.ceil_lt_add_one (inv_nonneg.2 ha.le), inv_mul_cancel₀ ha.ne']⟩
    obtain ⟨s, hs⟩ := (existsUnique_add_zsmul_mem_Ico hn0 (q • w).re 0).exists
    have h6 : |(s • (n : ℂ) + q • w).re| ≤ n := by
      simp at hs ⊢
      exact abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h7 : |(s • (n : ℂ) + q • w).im| = q * |w.im| := by simp [abs_mul]
    refine ⟨k, by omega, s • (n : ℂ) + q • w, ⟨mem_closedBall_zero_iff.2
      ((Complex.norm_le_abs_re_add_abs_im _).trans (by rw [h7]; linarith)), hq1.trans_eq h7.symm⟩,
      fun x hx => ?_⟩
    rw [Q q x (by linarith), ← vadd_mem_vadd_set_iff (a := s • (n : ℂ)),
      ((AddAction.stabilizer ℂ U₀).zsmul_mem hper s : s • (n : ℂ) +ᵥ U₀ = U₀), vadd_eq_add,
      add_assoc]
  choose k hk v hv hiff using key
  obtain ⟨v₀, hv₀, φ, hφ, hlim⟩ := ((isCompact_closedBall 0 _).inter_right
    (isClosed_le continuous_const Complex.continuous_im.abs)).tendsto_subseq hv
  have hmem : ∀ x ∈ U₀, v₀ + x ∈ U₀ ∧ -v₀ + x ∈ U₀ := fun x hx => by
    obtain ⟨J, hJ⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h1).const_mul_atTop hr
      |>.eventually_gt_atTop (|x.im| + 2 * (n + M₀ + 1))).exists_forall_of_atTop
    have H : ∀ j ≥ J, v (φ j) + x ∈ U₀ ∧ -v (φ j) + x ∈ U₀ := fun j hj => by
      have := hJ _ (le_trans hj ((hφ.id_le j).trans (hk _)))
      have := (Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.1 (hv (φ j)).1)
      have := abs_add_le (-(v (φ j)).im) x.im
      exact ⟨(hiff _ x (by linarith)).1 hx, (hiff (φ j) _ (by
        rw [Complex.add_im, Complex.neg_im]; linarith [abs_neg (v (φ j)).im])).2 (by simpa)⟩
    exact ⟨hU₀c.mem_of_tendsto (hlim.add_const x) (eventually_atTop.2 ⟨J, fun j hj => (H j hj).1⟩),
      hU₀c.mem_of_tendsto (hlim.neg.add_const x) (eventually_atTop.2 ⟨J, fun j hj => (H j hj).2⟩)⟩
  exact ⟨v₀, abs_pos.1 (one_pos.trans_le hv₀.2),
    (image_subset_iff.2 fun x hx => (hmem x hx).1).antisymm
      fun x hx => ⟨-v₀ + x, (hmem x hx).2, add_neg_cancel_left v₀ x⟩⟩
