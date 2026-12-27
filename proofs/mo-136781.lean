import OMAStatements.S_mo_136781

open scoped BigOperators

-- The prefix property is a case of Neill's linear-time subset scanning theorem
-- (doi:10.1111/j.1467-9868.2011.01014.x, Theorem 1).
theorem OMA.solution : type_of% @OMA.S_mo_136781.main := by
  intro ι _ _ _ a b γ hγ₀ hγ₁ ha hb
  classical
  let candidates : Finset (Finset ι) := Finset.univ.filter Finset.Nonempty
  have mem_candidates (T : Finset ι) : T ∈ candidates ↔ T.Nonempty := by
    simp [candidates]
  have hcandidates : candidates.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨{i}, (mem_candidates _).2 (Finset.singleton_nonempty i)⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image candidates
    (OMA.S_mo_136781.score a b γ) hcandidates
  have hSne := (mem_candidates S).1 hS
  refine ⟨S, hSne, fun T hT => hmax T ((mem_candidates T).2 hT), ?_⟩

  let A := ∑ k ∈ S, a k
  let B := ∑ k ∈ S, b k
  let value := OMA.S_mo_136781.score a b γ S
  let bound (x : ℝ) := value * x ^ γ
  have hbpos (T : Finset ι) (hT : T.Nonempty) : 0 < ∑ k ∈ T, b k :=
    Finset.sum_pos (fun k _ => hb k) hT
  have hB : 0 < B := hbpos S hSne
  have hpowB : 0 < B ^ γ := Real.rpow_pos_of_pos hB _
  have hvalue : 0 ≤ value :=
    (div_pos (Finset.sum_pos (fun k _ => ha k) hSne) hpowB).le
  have hcontact : bound B = A := div_mul_cancel₀ _ hpowB.ne'

  -- The best score bounds the numerator of every subset at its denominator sum.
  have hbound (T : Finset ι) : (∑ k ∈ T, a k) ≤ bound (∑ k ∈ T, b k) := by
    by_cases hT : T.Nonempty
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos (hbpos T hT) γ)).1
        (hmax T ((mem_candidates T).2 hT))
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      simp [hT, bound, Real.zero_rpow hγ₀.ne']
  have hconcave : ConcaveOn ℝ (Set.Ici 0) bound := by
    simpa [bound, Pi.smul_apply, smul_eq_mul] using
      ConcaveOn.smul hvalue (Real.concaveOn_rpow hγ₀.le hγ₁.le)

  -- Compare the slopes from deleting a selected index and adding an unselected one.
  intro i hi j hj
  have herase (f : ι → ℝ) :
      (∑ k ∈ S.erase i, f k) = (∑ k ∈ S, f k) - f i := by
    linarith only [Finset.sum_erase_add S f hi]
  have hleft := hbound (S.erase i)
  rw [herase a, herase b] at hleft
  change A - a i ≤ bound (B - b i) at hleft
  have hright : A + a j ≤ bound (B + b j) := by
    simpa [A, B, Finset.sum_insert hj, add_comm] using hbound (insert j S)
  have hleft_mem : B - b i ∈ Set.Ici (0 : ℝ) := by
    change 0 ≤ (∑ k ∈ S, b k) - b i
    rw [← herase b]
    exact Finset.sum_nonneg fun k _ => (hb k).le
  have hright_mem : B + b j ∈ Set.Ici (0 : ℝ) :=
    (add_pos hB (hb j)).le
  have hslopes := hconcave.slope_anti_adjacent hleft_mem hright_mem
    (sub_lt_self B (hb i)) (lt_add_of_pos_right B (hb j))
  have hright_width : B + b j - B = b j := by ring
  have hleft_width : B - (B - b i) = b i := by ring
  rw [hcontact, hright_width, hleft_width] at hslopes
  calc
    a j / b j ≤ (bound (B + b j) - A) / b j :=
      div_le_div_of_nonneg_right (by linarith only [hright]) (hb j).le
    _ ≤ (A - bound (B - b i)) / b i := hslopes
    _ ≤ a i / b i :=
      div_le_div_of_nonneg_right (by linarith only [hleft]) (hb i).le
