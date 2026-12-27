import OMAReductions.R_arxiv_2609_15591_R1_H2_R2_H4_R1

-- Step arxiv-2609.15591.R1.H2.R2.H4.R1.H2: hypothesis H2 of reduction arxiv-2609.15591.R1.H2.R2.H4.R1
-- Credit: @benfavre
-- The Paley signing of K5 (+1 when j - i is a square mod 5). Its columns sum to zero, so
-- |A x|^2 = 5 |x|^2 - (sum x)^2 and every eigenvalue satisfies mu^2 <= 5.

theorem OMA.solution : OMA.R_arxiv_2609_15591_R1_H2_R2_H4_R1.H2 := by
  let σ : Fin 5 → Fin 5 → ℝ := ![![0, 1, -1, -1, 1], ![1, 0, 1, -1, -1], ![-1, 1, 0, 1, -1],
    ![-1, -1, 1, 0, 1], ![1, -1, -1, 1, 0]]
  refine ⟨σ, ⟨fun u v => ?_, fun u v huv => ?_⟩, fun μ hμ => ?_⟩
  · fin_cases u <;> fin_cases v <;> simp [σ]
  · fin_cases u <;> fin_cases v <;> simp [σ] at huv ⊢
  · rw [OMA.R_arxiv_2609_15591_R1_H2_R2.hasEig_iff] at hμ
    obtain ⟨x, hx, h⟩ := hμ
    have e : ∀ i, (OMA.S_arxiv_2609_15591.signedAdj ⊤ σ).mulVec x i = μ * x i := fun i => by
      rw [h, Pi.smul_apply, smul_eq_mul]
    have e0 : x 1 - x 2 - x 3 + x 4 = μ * x 0 := by
      have := e 0
      simp [Matrix.mulVec, dotProduct, OMA.S_arxiv_2609_15591.signedAdj, Fin.sum_univ_five, σ]
        at this
      linarith
    have e1 : x 0 + x 2 - x 3 - x 4 = μ * x 1 := by
      have := e 1
      simp [Matrix.mulVec, dotProduct, OMA.S_arxiv_2609_15591.signedAdj, Fin.sum_univ_five, σ]
        at this
      linarith
    have e2 : -x 0 + x 1 + x 3 - x 4 = μ * x 2 := by
      have := e 2
      simp [Matrix.mulVec, dotProduct, OMA.S_arxiv_2609_15591.signedAdj, Fin.sum_univ_five, σ]
        at this
      linarith
    have e3 : -x 0 - x 1 + x 2 + x 4 = μ * x 3 := by
      have := e 3
      simp [Matrix.mulVec, dotProduct, OMA.S_arxiv_2609_15591.signedAdj, Fin.sum_univ_five, σ]
        at this
      linarith
    have e4 : x 0 - x 1 - x 2 + x 3 = μ * x 4 := by
      have := e 4
      simp [Matrix.mulVec, dotProduct, OMA.S_arxiv_2609_15591.signedAdj, Fin.sum_univ_five, σ]
        at this
      linarith
    have hS : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by
      by_contra hle
      apply hx
      funext i
      fin_cases i <;> simp <;>
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3),
          sq_nonneg (x 4)]
    have key : μ ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) =
        5 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) -
          (x 0 + x 1 + x 2 + x 3 + x 4) ^ 2 := by
      have hsq : μ ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) =
          (μ * x 0) ^ 2 + (μ * x 1) ^ 2 + (μ * x 2) ^ 2 + (μ * x 3) ^ 2 + (μ * x 4) ^ 2 := by
        ring
      rw [hsq, ← e0, ← e1, ← e2, ← e3, ← e4]
      ring
    have hμ5 : μ ^ 2 ≤ 5 := by
      by_contra hlt
      push_neg at hlt
      nlinarith [sq_nonneg (x 0 + x 1 + x 2 + x 3 + x 4)]
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
