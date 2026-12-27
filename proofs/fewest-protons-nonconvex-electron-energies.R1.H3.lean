import OMAReductions.R_fewest_protons_nonconvex_electron_energies_R1

-- Step fewest-protons-nonconvex-electron-energies.R1.H3: hypothesis H3 of reduction fewest-protons-nonconvex-electron-energies.R1
-- Credit: @derek1403
-- The trial function is the determinant of N smooth bumps with disjoint supports, the same for every
-- spin configuration. At the point formed by the N centres the matrix is the identity.

open OMA.S_fewest_protons_nonconvex_electron_energies

theorem OMA.solution : OMA.R_fewest_protons_nonconvex_electron_energies_R1.H3 := by
  intro N
  let c : Fin N → E3 := fun j => EuclideanSpace.single 0 (3 * (j : ℝ))
  let b : (j : Fin N) → ContDiffBump (c j) := fun j => ⟨1, 2, by norm_num, by norm_num⟩
  let D : (Fin N → E3) → ℂ := fun x => Matrix.det (Matrix.of fun i j => ((b j (x i) : ℝ) : ℂ))
  have smooth : ContDiff ℝ 1 D := by
    simp only [D, Matrix.det_apply, Matrix.of_apply]
    refine ContDiff.sum fun σ _ => ContDiff.const_smul _ (contDiff_prod fun i _ => ?_)
    exact Complex.ofRealCLM.contDiff.comp ((b i).contDiff.comp (contDiff_apply ℝ E3 (σ i)))
  have compact : HasCompactSupport D := by
    refine HasCompactSupport.intro
      (isCompact_univ_pi fun _ : Fin N => isCompact_closedBall (0 : E3) (3 * N + 2)) ?_
    intro x hx
    simp only [Set.mem_univ_pi, not_forall, Metric.mem_closedBall, not_le] at hx
    obtain ⟨i, hi⟩ := hx
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
    have hc : dist (c j) 0 ≤ 3 * N := by
      have hj : (j : ℝ) ≤ N := by exact_mod_cast j.2.le
      rw [dist_zero_right, EuclideanSpace.norm_single, Real.norm_of_nonneg (by positivity)]
      linarith
    have far : (b j).rOut ≤ dist (x i) (c j) := by
      have := dist_triangle (x i) (c j) 0
      change (2 : ℝ) ≤ _
      linarith
    simp [(b j).zero_of_le_dist far]
  have centre : D c = 1 := by
    have : (Matrix.of fun i j => ((b j (c i) : ℝ) : ℂ)) = 1 := by
      ext i j
      by_cases h : i = j
      · subst h
        have : b i (c i) = 1 := (b i).one_of_mem_closedBall
          (Metric.mem_closedBall_self (b i).rIn_pos.le)
        simp [this]
      · have far : (b j).rOut ≤ dist (c i) (c j) := by
          have ne : (i : ℤ) - j ≠ 0 := by
            intro e; exact h (Fin.ext (by omega))
          have one : (1 : ℝ) ≤ |(i : ℝ) - j| := by exact_mod_cast Int.one_le_abs ne
          change (2 : ℝ) ≤ _
          rw [EuclideanSpace.dist_single_same, Real.dist_eq, ← mul_sub, abs_mul]
          norm_num
          linarith
        simp [(b j).zero_of_le_dist far, h]
    change Matrix.det _ = 1
    rw [this, Matrix.det_one]
  refine ⟨fun _ => D, ⟨fun _ => ⟨smooth, compact⟩, ?_⟩, ?_⟩
  · intro σ s x
    exact Matrix.det_permute σ (Matrix.of fun i j => ((b j (x i) : ℝ) : ℂ))
  · have pos : 0 < ∫ x, ‖D x‖ ^ 2 := by
      refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := c)
        (smooth.continuous.norm.pow 2) ?_ (fun x => by positivity) (by simp [centre])
      exact compact.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
    unfold normSq
    exact (Finset.sum_pos (fun _ _ => pos) Finset.univ_nonempty).ne'
