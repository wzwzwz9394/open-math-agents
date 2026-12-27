import OMAReductions.R_mo_152929_R1_H1_R1

open OMA.S_mo_152929 Filter
open scoped Topology

theorem OMA.solution : OMA.R_mo_152929_R1_H1_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro κ N
    unfold proportion
    refine ⟨by positivity, ?_⟩
    have hfin : {p : ℕ | p ≤ N ∧ p.Prime}.Finite :=
      (Set.finite_le_nat N).subset (fun _ hp => hp.1)
    have hsub : {p : ℕ | p ≤ N ∧ p.Prime ∧ p ≠ 2 ∧ (orderOf (2 : ZMod p) : ℝ) < κ * (p : ℝ)} ⊆
        {p : ℕ | p ≤ N ∧ p.Prime} := fun _ hp => ⟨hp.1, hp.2.1⟩
    have hle : ({p : ℕ | p ≤ N ∧ p.Prime ∧ p ≠ 2 ∧ (orderOf (2 : ZMod p) : ℝ) < κ * (p : ℝ)}.ncard : ℝ) ≤
        ({p : ℕ | p ≤ N ∧ p.Prime}.ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hsub hfin
    by_cases hden : ({p : ℕ | p ≤ N ∧ p.Prime}.ncard : ℝ) = 0
    · rw [hden, div_zero]; norm_num
    · have hpos : 0 < ({p : ℕ | p ≤ N ∧ p.Prime}.ncard : ℝ) :=
        lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hden)
      exact (div_le_one hpos).mpr hle
  · rintro f ⟨C, hC0, hseq⟩
    suffices hle : Filter.liminf (fun κ => ENNReal.ofReal (f κ / κ))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) ≤ ENNReal.ofReal C from
      lt_of_le_of_lt hle ENNReal.ofReal_lt_top
    apply Filter.liminf_le_of_frequently_le'
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    rcases hU with ⟨V, hVopen, h0V, hVU⟩
    rw [Metric.isOpen_iff] at hVopen
    obtain ⟨ε, hε, hball⟩ := hVopen 0 h0V
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨κ, ⟨hκ_pos, hκ_hi⟩, hfκ⟩ := hseq m
    have hκ_lt_ε : κ < ε := by
      have h1 : 1 / ((m : ℝ) + 2) < 1 / ((m : ℝ) + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      linarith
    have hκU : κ ∈ U := by
      apply hVU
      refine ⟨hball ?_, hκ_pos⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hκ_pos]
      exact hκ_lt_ε
    refine ⟨κ, hκU, ?_⟩
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hκ_pos).mpr hfκ)
