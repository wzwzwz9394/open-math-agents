import OMAStatements.S_g_nonmonotone_submodular_matroid_ratio

section
open OMA.S_g_nonmonotone_submodular_matroid_ratio

private lemma sm {n : ℕ} {f : Finset (Fin n) → ℝ} (hf : IsNonnegSubmodular f)
    (A B C D : Finset (Fin n)) (h1 : A ∪ B = C) (h2 : A ∩ B = D) : f C + f D ≤ f A + f B :=
  h1 ▸ h2 ▸ hf.2 A B

private lemma submod_union_le {n : ℕ} {f : Finset (Fin n) → ℝ} (hf : IsNonnegSubmodular f)
    (S D : Finset (Fin n)) : f (S ∪ D) - f S ≤ ∑ y ∈ D, (f (insert y S) - f S) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert y D' hy ih =>
    rw [Finset.sum_insert hy]
    linarith [sm hf (insert y S) (S ∪ D') (S ∪ insert y D') S (by grind) (by grind)]

private lemma submod_sdiff_le {n : ℕ} {f : Finset (Fin n) → ℝ} (hf : IsNonnegSubmodular f)
    (S D : Finset (Fin n)) : f (S \ D) - f S ≤ ∑ x ∈ D, (f (S.erase x) - f S) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert x D' hx ih =>
    rw [Finset.sum_insert hx]
    linarith [sm hf (S \ D') (S.erase x) S (S \ insert x D') (by grind) (by grind)]

private lemma local_opt_bound (n : ℕ) (M : FinMatroid n) (f : Finset (Fin n) → ℝ)
    (hf : IsNonnegSubmodular f) (R S OPT : Finset (Fin n))
    (hloc : IsLocalOpt M f R S) (hOPTR : OPT ⊆ R) (hOPT : M.indep OPT) :
    f (S ∪ OPT) + f (S ∩ OPT) ≤ 2 * f S := by
  classical
  obtain ⟨-, hS, hdel, hins, hexch⟩ := hloc
  have hOR : OPT \ S ⊆ R \ S := Finset.sdiff_subset_sdiff hOPTR subset_rfl
  let U := (OPT \ S).filter fun y => ¬M.indep (insert y S)
  let t := fun y => (S \ OPT).filter fun x => M.indep (insert y (S.erase x))
  obtain ⟨φ, hφ, hφt⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective fun y : U => t y).1 fun s => by
    let A := s.image Subtype.val
    have hA : ∀ y ∈ A, y ∈ OPT \ S ∧ ¬M.indep (insert y S) := fun y hy => by
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_filter.1 u.2
    obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun I => A ∪ S ∩ OPT ⊆ I ∧ I ⊆ S ∪ A ∧ M.indep I) Finset.card
      ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, subset_rfl, by grind, M.indep_subset
        (Finset.union_subset (fun y hy => (Finset.mem_sdiff.1 (hA y hy).1).1)
          Finset.inter_subset_right) hOPT⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI hmax
    obtain ⟨h1, h2, hI⟩ := hI
    have hIA : ∀ z ∈ I, z ∉ S → z ∈ A := fun z hz => (Finset.mem_union.1 (h2 hz)).resolve_left
    have hc : I.card = S.card := by
      refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
      · obtain ⟨z, hz, hzS⟩ := M.indep_aug hS hI h
        rw [Finset.mem_sdiff] at hz
        exact (hA z (hIA z hz.1 hz.2)).2 hzS
      · obtain ⟨x, hx, hxI⟩ := M.indep_aug hI hS h
        rw [Finset.mem_sdiff] at hx
        exact (hmax _ ⟨h1.trans (Finset.subset_insert _ _), Finset.insert_subset
          (Finset.mem_union_left _ hx.1) h2, hxI⟩).not_gt
          (Finset.card_lt_card (Finset.ssubset_insert hx.2))
    calc s.card = A.card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (I \ S).card := Finset.card_le_card fun z hz =>
          Finset.mem_sdiff.2 ⟨h1 (Finset.mem_union_left _ hz), (Finset.mem_sdiff.1 (hA z hz).1).2⟩
      _ = (S \ I).card := Finset.card_sdiff_comm hc
      _ ≤ (A.biUnion t).card := Finset.card_le_card fun x hx => by
          rw [Finset.mem_sdiff] at hx
          obtain ⟨z, hz, hzx⟩ := M.indep_aug (M.indep_subset (Finset.erase_subset x S) hS) hI
            ((Finset.card_erase_lt_of_mem hx.1).trans_eq hc.symm)
          rw [Finset.mem_sdiff, Finset.mem_erase] at hz
          exact Finset.mem_biUnion.2 ⟨z, hIA z hz.1 fun h => hz.2 ⟨fun e => hx.2 (e ▸ hz.1), h⟩,
            Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hx.1, fun h => hx.2 (h1
              (Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hx.1, h⟩)))⟩, hzx⟩⟩
      _ = _ := by rw [Finset.image_biUnion]
  have h3 : ∑ y ∈ OPT \ S, (f (insert y S) - f S) + ∑ x ∈ S \ OPT, (f (S.erase x) - f S) ≤ 0 := by
    refine le_trans (add_le_add (Finset.sum_le_sum_of_subset_of_nonpos' (s := U)
      (Finset.filter_subset _ _) fun y hy hyU => sub_nonpos.2 (hins y (hOR hy)
        (not_not.1 fun h => hyU (Finset.mem_filter.2 ⟨hy, h⟩))))
      (Finset.sum_le_sum_of_subset_of_nonpos' (s := U.attach.image φ)
        (Finset.image_subset_iff.2 fun y _ => (Finset.mem_filter.1 (hφt y)).1)
        fun x hx _ => sub_nonpos.2 (hdel x (Finset.mem_sdiff.1 hx).1))) ?_
    rw [← Finset.sum_attach U, Finset.sum_image hφ.injOn, ← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun y _ => ?_
    have hy := (Finset.mem_filter.1 y.2).1
    have hx := Finset.mem_filter.1 (hφt y)
    linarith [hexch _ (Finset.mem_sdiff.1 hx.1).1 _ (hOR hy) hx.2,
      sm hf (insert y.1 (S.erase (φ y))) S (insert y.1 S) (S.erase (φ y)) (by grind) (by grind)]
  have h1 := submod_union_le hf S (OPT \ S)
  have h2 := submod_sdiff_le hf S (S \ OPT)
  rw [Finset.union_sdiff_self_eq_union] at h1
  rw [Finset.sdiff_sdiff_self_left] at h2
  linarith

private lemma exists_local_opt {n : ℕ} (M : FinMatroid n) (f : Finset (Fin n) → ℝ)
    (R : Finset (Fin n)) : ∃ S, IsLocalOpt M f R S := by
  classical
  obtain ⟨S, hS, hmax⟩ :=
    Finset.exists_max_image (R.powerset.filter M.indep) f ⟨∅, by simp [M.indep_empty]⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hS hmax
  exact ⟨S, hS.1, hS.2, fun x _ => hmax _ ⟨(Finset.erase_subset x S).trans hS.1,
    M.indep_subset (Finset.erase_subset x S) hS.2⟩,
    fun y hy h => hmax _ ⟨Finset.insert_subset (Finset.mem_sdiff.1 hy).1 hS.1, h⟩,
    fun x _ y hy h => hmax _ ⟨Finset.insert_subset (Finset.mem_sdiff.1 hy).1
      ((Finset.erase_subset x S).trans hS.1), h⟩⟩

theorem OMA.solution : type_of% @OMA.S_g_nonmonotone_submodular_matroid_ratio.main := by
  refine ⟨local_opt_bound, fun n M f hf => ⟨⟨_, _, (exists_local_opt M f _).choose_spec,
    (exists_local_opt M f _).choose_spec⟩, fun S₁ S₂ OPT h1 h2 hOPT => ?_⟩, fun n f hf OPT => ?_⟩
  · have := h2.1
    linarith [local_opt_bound n M f hf _ _ OPT h1 (Finset.subset_univ _) hOPT,
      local_opt_bound n M f hf _ _ (OPT \ S₁) h2
        (Finset.sdiff_subset_sdiff (Finset.subset_univ _) subset_rfl)
        (M.indep_subset Finset.sdiff_subset hOPT),
      sm hf (S₁ ∪ OPT) (S₂ ∪ OPT \ S₁) _ (OPT \ S₁) rfl (by grind),
      sm hf (OPT \ S₁) (S₁ ∩ OPT) OPT ∅ (by grind) (by grind),
      hf.1 (S₁ ∪ OPT ∪ (S₂ ∪ OPT \ S₁)), hf.1 (S₂ ∩ (OPT \ S₁)), hf.1 ∅,
      le_max_left (f S₁) (f S₂), le_max_right (f S₁) (f S₂)]
  · have hs : ∀ C : Finset (Fin n), ∑ R, f (symmDiff R C) = ∑ R, f R := fun C =>
      Equiv.sum_comp ((symmDiff_left_involutive C).toPerm _) f
    have := Finset.sum_le_sum fun R (_ : R ∈ Finset.univ) =>
      show f ∅ + f OPT + f (Finset.univ \ OPT) + f Finset.univ ≤ f R +
        f (symmDiff R (Finset.univ \ OPT)) + f (symmDiff R OPT) + f (symmDiff R Finset.univ) by
      linarith [sm hf R (symmDiff R (Finset.univ \ OPT)) (R ∩ OPT ∪ Finset.univ \ OPT) (R ∩ OPT)
          (by grind [Finset.mem_symmDiff]) (by grind [Finset.mem_symmDiff]),
        sm hf (symmDiff R OPT) (symmDiff R Finset.univ) (OPT \ R ∪ Finset.univ \ OPT) (OPT \ R)
          (by grind [Finset.mem_symmDiff]) (by grind [Finset.mem_symmDiff]),
        sm hf (R ∩ OPT) (OPT \ R) OPT ∅ (by grind) (by grind),
        sm hf (R ∩ OPT ∪ Finset.univ \ OPT) (OPT \ R ∪ Finset.univ \ OPT) Finset.univ
          (Finset.univ \ OPT) (by grind) (by grind)]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, hs] at this
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith

end
