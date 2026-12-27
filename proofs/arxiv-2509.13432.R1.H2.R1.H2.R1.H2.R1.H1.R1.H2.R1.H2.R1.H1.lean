import OMAReductions.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Step arxiv-2509.13432.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction arxiv-2509.13432.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @leonardofz

theorem OMA.solution : OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n _hn F h
  rcases h with ⟨k, m, _hk1, _hkn, _hm1, e, q, hq, L, hLG, hL1, D, hDG, hD1, hDtrans, hcov⟩
  refine ⟨fun r => L (e r).1 * D (e r).2, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    exact Subgroup.mul_mem _ (hLG (e r).1) (hDG (e r).2)
  · intro x y
    obtain ⟨i, hi, hi_uniq⟩ := hq (e x).1 (e y).1
    have hsame : (e x).1 = (e ((L i)⁻¹ y)).1 := by
      apply (q i).injective
      calc
        q i (e x).1 = (e y).1 := hi
        _ = (e (L i ((L i)⁻¹ y))).1 := by simp
        _ = q i (e ((L i)⁻¹ y)).1 := hL1 i ((L i)⁻¹ y)
    obtain ⟨j, hj, hj_uniq⟩ := hDtrans x ((L i)⁻¹ y) hsame
    refine ⟨e.symm (i, j), ?_, ?_⟩
    · simp [Equiv.Perm.mul_apply, hj]
    · intro r hr
      have hr1 : (e r).1 = i := by
        apply hi_uniq
        calc
          q (e r).1 (e x).1 = q (e r).1 (e (D (e r).2 x)).1 := by rw [hD1]
          _ = (e (L (e r).1 (D (e r).2 x))).1 := (hL1 (e r).1 (D (e r).2 x)).symm
          _ = (e y).1 := by simpa [Equiv.Perm.mul_apply] using congrArg (fun z => (e z).1) hr
      have hr2 : (e r).2 = j := by
        apply hj_uniq
        have hmul : L i (D (e r).2 x) = y := by
          simpa [hr1, Equiv.Perm.mul_apply] using hr
        have hinv := congrArg (fun z => (L i)⁻¹ z) hmul
        simpa using hinv
      apply e.injective
      rw [Equiv.apply_symm_apply]
      exact Prod.ext hr1 hr2
  · obtain ⟨i, j, hij⟩ := hcov 1 (Or.inl rfl)
    exact ⟨e.symm (i, j), by simp [hij]⟩
  · obtain ⟨i, j, hij⟩ := hcov (F 0) (Or.inr (Or.inl rfl))
    exact ⟨e.symm (i, j), by simp [hij]⟩
  · obtain ⟨i, j, hij⟩ := hcov (F 1) (Or.inr (Or.inr rfl))
    exact ⟨e.symm (i, j), by simp [hij]⟩
