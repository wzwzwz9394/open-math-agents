import OMAReductions.R_arxiv_2006_11634_R1_H1_R1_H2_R1

-- Step arxiv-2006.11634.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction arxiv-2006.11634.R1.H1.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ x : ℝ, x ≤ 0 → 52 ≤ x → 1/2 ≤ Int.fract x → 1/2 ≤ Int.fract (step x) →     (∀ t : ℕ, t ≤ 12 → x-1 < step^[t] x) →     ∃ k : ℕ, 0 < k ∧       (∑ i ∈ Finset.range (8*k), if 1/2 ≤ Int.fract (step^[i] x) then 1 else 0) ≤ 5*k

theorem OMA.solution : OMA.R_arxiv_2006_11634_R1_H1_R1_H2_R1.H1 := by
  intro x hx h52
  have hImpossible : ¬ (52 : ℝ) ≤ 0 := by norm_num
  exact (hImpossible (h52.trans hx)).elim
