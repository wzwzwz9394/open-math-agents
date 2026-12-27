import OMAReductions.R_aist_arithmetic_kakeya_conjecture_R3

-- Step aist-arithmetic-kakeya-conjecture.R3.H1: hypothesis H1 of reduction aist-arithmetic-kakeya-conjecture.R3
-- Credit: @amp2600
-- H1 := ∀ B : ℝ, 0 ≤ B → ∀ (L : ℝ → ℕ) (δ : ℝ → ℝ),     (∀ c ∈ Set.Icc 0 B, 0 < δ c) →     ∃ N : ℕ, ∀ f : ℕ → ℝ, (∀ j ≤ N, f j ∈ Set.Icc 0 B) →       ∃ c ∈ Set.Icc 0 B, ∃ a d : ℕ, 0 < d ∧         ∀ i ≤ L c, a + d * i ≤ N ∧ |f (a + d * i) - c| < δ c



theorem OMA.solution : OMA.R_aist_arithmetic_kakeya_conjecture_R3.H1 := by
  intro B _ L δ hδ
  classical
  let U := fun c : Set.Icc 0 B => Metric.ball c.val (δ c.val)
  have cover : Set.Icc 0 B ⊆ ⋃ c, U c := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x,hx⟩, Metric.mem_ball_self (hδ x hx)⟩
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => Metric.isOpen_ball) cover
  let K := t.sup (fun c => L c.val)
  obtain ⟨ι, inst, hj⟩ :=
    Combinatorics.Line.exists_mono_in_high_dimension (Fin (K+1)) t
  let total (w : ι → Fin (K+1)) := ∑ j, (w j).val
  have bound (w : ι → Fin (K+1)) : total w ≤ Fintype.card ι * K := by
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => Nat.le_of_lt_succ (w j).isLt)
  refine ⟨Fintype.card ι * K, ?_⟩
  intro f hf
  have pick (w : ι → Fin (K+1)) : ∃ c : t, f (total w) ∈ U c.val := by
    obtain ⟨c,hc⟩ := Set.mem_iUnion.mp (ht (hf _ (bound w)))
    obtain ⟨h,hu⟩ := Set.mem_iUnion.mp hc
    exact ⟨⟨c,h⟩,hu⟩
  choose C hC using pick
  obtain ⟨l,c,hl⟩ := hj C
  let S : Finset ι := Finset.univ.filter (fun j => l.idxFun j = none)
  let a := ∑ j ∈ Sᶜ, ((l.idxFun j).getD 0).val
  obtain ⟨j,hj⟩ := l.proper
  refine ⟨c.val.val, c.val.property, a, S.card,
    Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩, ?_⟩
  intro i hi
  have hi' : i ≤ K := hi.trans (Finset.le_sup (f := fun x => L x.val) c.property)
  let z : Fin (K+1) := ⟨i, Nat.lt_succ_of_le hi'⟩
  have eq : total (l z) = a + S.card * i := by
    unfold total
    rw [← Finset.sum_add_sum_compl S, add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro u hu
      have h : l.idxFun u ≠ none := by simpa [S] using hu
      change ((l.idxFun u).getD z).val = ((l.idxFun u).getD 0).val
      cases he : l.idxFun u with
      | none => exact absurd he h
      | some _ => rfl
    · rw [← smul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro u hu
      rw [l.apply_none z u (Finset.mem_filter.mp hu).2]
  rw [← eq]
  have h := hC (l z)
  rw [hl] at h
  exact ⟨bound _, by simpa only [U, Metric.mem_ball, Real.dist_eq] using h⟩
