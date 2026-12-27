import OMAStatements.S_mo_506974

theorem OMA.solution : type_of% @OMA.S_mo_506974.main := by
  refine ⟨fun V _ _ Sq1 Sq2 heven hadem k x => ?_, fun K W _ _ _ _ N grad D hG hD => ?_,
    fun d hd k ⟨h0, h⟩ => by rcases h with h | h <;> omega,
    fun d hd ⟨m, hm⟩ k => ⟨fun ⟨h0, h⟩ => by rcases h with h | h <;> omega,
      fun ⟨h, e⟩ => ⟨by omega, Or.inr (by omega)⟩⟩,
    fun _ _ _ _ k h => by
      rcases h with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h : k - -1 = 0⟩ <;> omega⟩
  · have : Sq1 k x = 0 := by
      by_cases hk : Even k
      · exact @Subsingleton.elim _ (heven _ fun h => Int.even_add_one.1 h hk) _ _
      · rw [@Subsingleton.elim _ (heven k hk) x 0, map_zero]
    rw [hadem, this, map_zero, map_zero, cast_eq_iff_heq]
    exact congr_arg_heq (fun a => (0 : V a)) (by ring)
  let Z : ℕ → Submodule K W := fun k => grad k ⊓ LinearMap.ker D
  have hZG : ∀ k, Z k ≤ grad k := fun _ => inf_le_left
  choose A hA_disj hA_sup using fun k => IsModularLattice.exists_disjoint_and_sup_eq (hZG k)
  have hA_le : ∀ k, A k ≤ grad k := fun k => le_sup_right.trans_eq (hA_sup k)
  let B : ℕ → Submodule K W := fun | 0 => ⊥ | m + 1 => (A m).map D
  have hBZ : ∀ k, B k ≤ Z k := fun
    | 0 => bot_le
    | m + 1 => by rintro _ ⟨x, hx, rfl⟩; exact ⟨hD.maps_deg m x (hA_le m hx), hD.sq_zero x⟩
  choose C hC_disj hC_sup using fun k => IsModularLattice.exists_disjoint_and_sup_eq (hBZ k)
  have hC_le : ∀ k, C k ≤ Z k := fun k => le_sup_right.trans_eq (hC_sup k)
  let bA := fun k => Module.finBasis K (A k)
  let bC := fun k => Module.finBasis K (C k)
  let ιA := Σ k : Fin N, Fin (Module.finrank K (A k))
  let ιC := Σ k : Fin N, Fin (Module.finrank K (C k))
  let a : ιA → W := fun i => bA i.1 i.2
  let c : ιC → W := fun j => bC j.1 j.2
  let v : (ιA ⊕ ιA) ⊕ ιC → W := Sum.elim (Sum.elim a fun i => D (a i)) c
  have ha_memA : ∀ i : ιA, a i ∈ A i.1 := fun i => (bA _ _).2
  have hc_memC : ∀ j : ιC, c j ∈ C j.1 := fun j => (bC _ _).2
  have hspan_v : Submodule.span K (Set.range v) = ⊤ := by
    have hP : ∀ (P T : Submodule K W) n (b : Module.Basis (Fin n) K P),
        (∀ r, (b r : W) ∈ T) → P ≤ T := fun P T n b h x hx => by
      obtain ⟨c', rfl⟩ := b.mem_submodule_iff'.1 hx
      exact T.sum_mem fun r _ => T.smul_mem _ (h r)
    rw [eq_top_iff, ← hG.span_top, iSup_le_iff]
    intro k
    obtain hk | hk := Nat.lt_or_ge k N
    · rw [← hA_sup, ← hC_sup]
      refine sup_le (sup_le ?_ (hP _ _ _ (bC k) fun r => Submodule.subset_span ⟨.inr ⟨⟨k, hk⟩, r⟩, rfl⟩))
        (hP _ _ _ (bA k) fun r => Submodule.subset_span ⟨.inl (.inl ⟨⟨k, hk⟩, r⟩), rfl⟩)
      rcases k with _ | m
      · exact bot_le
      · exact Submodule.map_le_iff_le_comap.2 (hP _ _ _ (bA m) fun r =>
          Submodule.mem_comap.2 (Submodule.subset_span ⟨.inl (.inr ⟨⟨m, by omega⟩, r⟩), rfl⟩))
    · exact (hG.vanish k hk).trans_le bot_le
  have hli_v : LinearIndependent K v := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    let termA : Fin N → W := fun m => ∑ r, g (.inl (.inl ⟨m, r⟩)) • a ⟨m, r⟩
    let termC : Fin N → W := fun m => ∑ r, g (.inr ⟨m, r⟩) • c ⟨m, r⟩
    let fB : Fin N → W := fun k => ∑ r, g (.inl (.inr ⟨k, r⟩)) • D (a ⟨k, r⟩)
    let termB : Fin N → W := fun m => fB ((finRotate N).symm m)
    have htermA_mem : ∀ m : Fin N, termA m ∈ A m := fun m =>
      Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (ha_memA ⟨m, r⟩)
    have htermC_mem : ∀ m : Fin N, termC m ∈ C m := fun m =>
      Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hc_memC ⟨m, r⟩)
    have hfB : ∀ k : Fin N, fB k ∈ B (k.1 + 1) := fun k =>
      Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ⟨_, ha_memA ⟨k, r⟩, rfl⟩
    have htermB_mem : ∀ m : Fin N, termB m ∈ B m := by
      cases N with
      | zero => exact fun m => m.elim0
      | succ n =>
        intro m
        obtain ⟨k, rfl⟩ := (finRotate _).surjective m
        simp only [termB, Equiv.symm_apply_apply]
        rw [coe_finRotate]
        split_ifs with h
        · subst h
          have := hZG _ (hBZ (n + 1) (hfB (Fin.last n)))
          rwa [hG.vanish _ le_rfl] at this
        · exact hfB k
    have hsumA : ∑ m, termA m = ∑ i : ιA, g (.inl (.inl i)) • a i :=
      (Fintype.sum_sigma fun i : ιA => g (.inl (.inl i)) • a i).symm
    have hsumC : ∑ m, termC m = ∑ j : ιC, g (.inr j) • c j :=
      (Fintype.sum_sigma fun j : ιC => g (.inr j) • c j).symm
    have hsumB : ∑ m, termB m = ∑ i : ιA, g (.inl (.inr i)) • D (a i) :=
      (Equiv.sum_comp _ fB).trans (Fintype.sum_sigma fun i : ιA => g (.inl (.inr i)) • D (a i)).symm
    have htotal : ∑ m, (termB m + termC m + termA m) = 0 := by
      rw [← hg]
      simp only [Finset.sum_add_distrib, hsumA, hsumB, hsumC, v, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr]
      abel
    have hdeg_zero : ∀ m, termB m + termC m + termA m = 0 := fun m =>
      (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1
        (iSupIndep.comp hG.disjoint_rest Fin.val_injective) _ (fun m => termB m + termC m + termA m)
        (fun m _ => add_mem (add_mem (hZG _ (hBZ m (htermB_mem m))) (hZG _ (hC_le _ (htermC_mem m))))
          (hA_le _ (htermA_mem m))) htotal m (Finset.mem_univ m)
    have key : ∀ {P Q : Submodule K W} {x y : W}, Disjoint P Q → x ∈ P → y ∈ Q → x + y = 0 → y = 0 :=
      fun h hx hy e => Submodule.disjoint_def.1 h _ (neg_eq_of_add_eq_zero_right e ▸ neg_mem hx) hy
    have hA0 : ∀ m, termA m = 0 := fun m =>
      key (hA_disj m) (add_mem (hBZ m (htermB_mem m)) (hC_le _ (htermC_mem m))) (htermA_mem m)
        (hdeg_zero m)
    have hC0 : ∀ m, termC m = 0 := fun m =>
      key (hC_disj m) (htermB_mem m) (htermC_mem m) (by simpa [hA0 m] using hdeg_zero m)
    rintro ((i | i) | j)
    · exact Fintype.linearIndependent_iff.1
        ((bA i.1).linearIndependent.map' _ (Submodule.ker_subtype _)) _ (hA0 i.1) i.2
    · have := hdeg_zero (finRotate N i.1)
      simp only [termB, Equiv.symm_apply_apply, hA0, hC0, add_zero] at this
      exact Fintype.linearIndependent_iff.1 ((bA i.1).linearIndependent.map' (D ∘ₗ Submodule.subtype _)
        (LinearMap.ker_eq_bot'.2 fun x hx => Subtype.ext
          (Submodule.disjoint_def.1 (hA_disj i.1) _ ⟨hA_le _ x.2, hx⟩ x.2))) _ this i.2
    · exact Fintype.linearIndependent_iff.1
        ((bC j.1).linearIndependent.map' _ (Submodule.ker_subtype _)) _ (hC0 j.1) j.2
  exact ⟨ιA, ιC, inferInstance, inferInstance, (·.1), (·.1), a, c, fun i => hA_le _ (ha_memA i),
    fun j => hZG _ (hC_le _ (hc_memC j)), fun i => hD.sq_zero _, fun j => (hC_le _ (hc_memC j)).2,
    ⟨.mk hli_v hspan_v.ge⟩, hli_v, hspan_v⟩
