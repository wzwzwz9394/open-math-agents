import OMAStatements.S_mo_266038
open Matrix NormedSpace ProbabilityTheory OMA.S_mo_266038 Norms.Operator Finset Fintype Fin
theorem OMA.solution : type_of% @OMA.S_mo_266038.main := by
  intro I _ _ k w l Λ a b c
  let L (f : I → ℝ) := ((mulVecBilin ℝ ℝ (m := I)).flip f).toContinuousLinearMap
  set P := clockTransition k Λ
  set G := tiltedGenerator k w l
  have p i j : 0 ≤ P i j :=
    dite_nonneg (fun _ => sub_nonneg.2 (div_le_one_of_le₀ (c i) Λ.2)) fun h => div_nonneg (a i j h) Λ.2
  have q i : ∑ j, P i j = 1 := by
    simp [P, clockTransition, exitRate, sum_ite, filter_eq, filter_ne, ← sum_div]
  have s P l f n : tiltedStep P w l ^ n *ᵥ f = stepExpectation P w l f n := by
    induction' n <;> ext <;> simp [pow_succ', ← mulVec_mulVec, *] <;> simp [mulVec_apply_eq_sum, stepExpectation, pathProbability, pathAction, terminal, ← (consEquiv _).sum_comp, sum_prod_type, mul_sum, tiltedStep, mul_add, Real.exp_add]; ac_rfl
  refine ⟨p, q, fun n i => by
      simpa [stepExpectation, funext₂ (tiltedStep.eq_1 _ _ _), (pow_mem (mem_rowStochastic_iff_sum.2 ⟨p, q⟩) n).2] using congrFun (s P 0 1 n).symm i,
    fun f n => (s _ l f n).symm, ?h, fun f t => mulVec_mulVec f G _ ▸ (L f).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' G t),
    fun g i => by simp [mulVec, dotProduct, G, tiltedGenerator, exitRate, sum_ite, filter_eq, filter_ne, ← sum_mul]; ring,
    (by simpa using (?h · 0 |>.2))⟩
  intro f t
  set M := tiltedStep P w l
  set r : ℝ := Λ*t
  have H := (L f).hasSum
    ((exp_series_hasSum_exp' (𝕂 := ℝ) (r • M)).const_smul (Real.exp (-r)))
  rw [show (t:ℝ) • G = -r • 1 + r • M by
      ext i j; by_cases i = j <;> simp [M, P, G, tiltedGenerator, tiltedStep, clockTransition, action, *] <;> field,
    exp_add_of_commute _ _ (.smul_left (.one_left _) _), smul_one_eq_diagonal, exp_diagonal, Pi.exp_def, ← smul_eq_diagonal_mul, ← Real.exp_eq_exp_ℝ]
  exact ⟨integrable_poissonMeasure_iff.2 (H.summable.norm.congr fun n => by simp [← s, r, L, norm_smul, smul_pow]; ring),
    (integral_poissonMeasure _ _).trans (H.congr_fun fun n => by simp [← s, r, L, M, smul_pow, smul_smul]; ring_nf).tsum_eq⟩
