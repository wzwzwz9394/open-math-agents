import OMAStatements.S_mo_116033

open Finsupp OMA.S_mo_116033 in
theorem OMA.solution : type_of% @OMA.S_mo_116033.main := by
  intro R _ n
  have eps_s : ∀ (i : Fin n) (S : Finset (Fin n)) (m : Multiset (Fin n)) (r : R),
      eps i (single (S, m) r) = if i ∈ S then 0 else single (insert i S, m) (r * sgn R i S) := by
    intro i S m r
    simp only [eps, linearCombination_single]
    split_ifs <;> simp [smul_single]
  have del_s : ∀ (i : Fin n) (S : Finset (Fin n)) (m : Multiset (Fin n)) (r : R),
      del i (single (S, m) r) = if i ∈ m then single (S, m.erase i) r else 0 := by
    intro i S m r
    simp only [del, linearCombination_single]
    split_ifs <;> simp [smul_single]
  have ext : ∀ f g : Koszul R n →ₗ[R] Koszul R n,
      (∀ S m, f (single (S, m) 1) = g (single (S, m) 1)) → f = g :=
    fun f g h => lhom_ext' fun b => LinearMap.ext_ring (h b.1 b.2)
  have sins : ∀ (i j : Fin n) (S : Finset (Fin n)), j ∉ S →
      sgn R i (insert j S) = (if j < i then -1 else 1) * sgn R i S := by
    intro i j S hj
    simp only [sgn, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp [hj]), pow_succ, mul_comm]
    · rw [one_mul]
  have s1 : ∀ (i : Fin n) (T : Finset (Fin n)), (∀ j ∈ T, i ≤ j) → sgn R i T = 1 := fun i T h => by
    simp [sgn, Finset.filter_eq_empty_iff.2 fun j hj => not_lt_of_ge (h j hj)]
  have e2 : ∀ i : Fin n, eps (R := R) i ∘ₗ eps i = 0 := fun i =>
    ext _ _ fun S m => by by_cases h : i ∈ S <;> simp [h, eps_s]
  have eac : ∀ i j : Fin n, eps (R := R) i ∘ₗ eps j = -(eps (R := R) j ∘ₗ eps i) := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · rw [e2]; exact (neg_zero (G := Koszul R n →ₗ[R] Koszul R n)).symm
    refine ext _ _ fun S m => ?_
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj, eps_s, hij, hij.symm]
    rw [Finset.insert_comm, ← Finsupp.single_mul, ← Finsupp.single_mul, ← single_neg,
      sins i j S hj, sins j i S hi]
    congr 1
    rcases lt_or_gt_of_ne hij with h | h <;> simp [h, lt_asymm h] <;> ring
  have dc : ∀ i j : Fin n, del (R := R) i ∘ₗ del j = del j ∘ₗ del i := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · rfl
    exact ext _ _ fun S m => by
      by_cases hi : i ∈ m <;> by_cases hj : j ∈ m <;>
        simp [hi, hj, del_s, Multiset.mem_erase_of_ne hij, Multiset.mem_erase_of_ne hij.symm,
          Multiset.erase_comm]
  have de : ∀ i j (x : Koszul R n), del i (eps j x) = eps j (del i x) := fun i j =>
    LinearMap.congr_fun (ext (del i ∘ₗ eps j) (eps j ∘ₗ del i) fun S m => by
      by_cases hj : j ∈ S <;> by_cases hi : i ∈ m <;> simp [hi, hj, eps_s, del_s])
  have dif_ap : ∀ x : Koszul R n, dif x = ∑ i, eps i (del i x) := fun x => by simp [dif]
  let h : Koszul R n →ₗ[R] Koszul R n := linearCombination R fun b =>
    if hT : (b.1 ∪ b.2.toFinset).Nonempty then
      let i := (b.1 ∪ b.2.toFinset).min' hT
      if i ∈ b.1 then single (b.1.erase i, i ::ₘ b.2) 1 else 0
    else 0
  have h_s : ∀ (S : Finset (Fin n)) (m : Multiset (Fin n)) (r : R) i0, i0 ∈ S ∪ m.toFinset →
      (∀ j ∈ S ∪ m.toFinset, i0 ≤ j) →
      h (single (S, m) r) = if i0 ∈ S then single (S.erase i0, i0 ::ₘ m) r else 0 := by
    intro S m r i0 h0 hmin
    have hT : (S ∪ m.toFinset).Nonempty := ⟨i0, h0⟩
    simp only [h, linearCombination_single, dif_pos hT,
      le_antisymm (Finset.min'_le _ _ h0) (Finset.le_min' _ _ _ hmin)]
    split_ifs <;> simp [smul_single]
  refine ⟨e2, eac, fun S m => ?_, fun i => LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_,
    ⟨h, ext _ _ fun S m => ?_⟩, fun x => ?_, fun i => LinearMap.ext fun x => ?_, dc, fun l => ?_,
    fun k => by rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin]⟩
  · induction S using Finset.induction_on_min with
    | empty => simp
    | insert a s ha ih =>
      have has : a ∉ s := fun h => (ha a h).false
      rw [Finset.sort_insert (· ≤ ·) (fun b hb => (ha b hb).le) has, List.map_cons,
        List.prod_cons, Module.End.mul_apply, ih, eps_s, if_neg has,
        s1 a s fun b hb => (ha b hb).le, one_mul]
  · simp only [LinearMap.neg_apply, LinearMap.comp_apply, dif_ap, map_sum, de,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => LinearMap.congr_fun (eac j i) (del j x)
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply, dif_ap, map_sum, de]
    rw [← Finset.sum_product']
    refine Finset.sum_ninvolution Prod.swap (fun p => ?_) (fun p hp h => hp ?_) (by simp)
      Prod.swap_swap
    · rw [Prod.fst_swap, Prod.snd_swap, ← LinearMap.comp_apply (del p.2) (del p.1), dc,
        LinearMap.comp_apply, ← LinearMap.comp_apply (eps p.2) (eps p.1), eac,
        LinearMap.neg_apply, LinearMap.comp_apply, add_neg_cancel]
    · rw [show p.1 = p.2 from congrArg Prod.snd h]
      simpa using LinearMap.congr_fun (e2 p.2) (del p.2 (del p.2 x))
  · rcases (S ∪ m.toFinset).eq_empty_or_nonempty with hT | hT
    · simp at hT
      obtain ⟨rfl, rfl⟩ := hT
      simp [augm, h, linearCombination_single, dif_ap, del_s]
    obtain ⟨i0, h0, hmin⟩ := (S ∪ m.toFinset).exists_min_image id hT
    have hmn : ∀ j, i0 ≤ j → ∀ k ∈ insert j S ∪ (m.erase j).toFinset, i0 ≤ k :=
      fun j hj k hk => by
        simp only [Finset.mem_union, Finset.mem_insert, Multiset.mem_toFinset] at hk
        rcases hk with (rfl | hk) | hk
        exacts [hj, hmin k (by simp [hk]), hmin k (by simp [Multiset.mem_of_mem_erase hk])]
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, h_s S m 1 i0 h0 hmin, dif_ap (single (S, m) 1), map_sum,
      show augm (single (S, m) (1 : R)) = 0 by
        simp only [augm, linearCombination_single]
        rw [if_neg, smul_zero]
        rintro ⟨rfl, rfl⟩
        simp at h0, sub_zero]
    by_cases hiS : i0 ∈ S
    · rw [if_pos hiS, dif_ap, ← Finset.sum_add_distrib, Fintype.sum_eq_single i0]
      · by_cases him : i0 ∈ m <;> simp [del_s, eps_s, hiS, him,
          s1 i0 (S.erase i0) fun j hj => hmin j (by simp [Finset.mem_of_mem_erase hj])]
      intro j hj
      by_cases hjm : j ∈ m
      · have hlt : i0 < j := lt_of_le_of_ne (hmin j (by simp [hjm])) (Ne.symm hj)
        by_cases hjS : j ∈ S
        · simp [del_s, eps_s, hjm, hjS, hj]
        have sg := sins j i0 _ (Finset.notMem_erase i0 S)
        rw [Finset.insert_erase hiS, if_pos hlt, neg_one_mul] at sg
        rw [del_s, del_s, if_pos (Multiset.mem_cons_of_mem hjm), if_pos hjm,
          Multiset.erase_cons_tail _ (Ne.symm hj), eps_s, eps_s,
          if_neg (fun c => hjS (Finset.mem_of_mem_erase c)), if_neg hjS,
          h_s _ _ _ i0 (by simp [hiS]) (hmn j hlt.le), if_pos (Finset.mem_insert_of_mem hiS),
          Finset.erase_insert_of_ne hj, sg, mul_neg, single_neg, add_neg_cancel]
      · simp [del_s, hjm, hj]
    have him : i0 ∈ m := by simpa [hiS] using h0
    rw [if_neg hiS, map_zero, zero_add, Fintype.sum_eq_single i0]
    · rw [del_s, if_pos him, eps_s, if_neg hiS, h_s _ _ _ i0 (by simp) (hmn i0 le_rfl),
        if_pos (Finset.mem_insert_self _ _), Finset.erase_insert hiS, Multiset.cons_erase him,
        one_mul, s1 i0 S fun j hj => hmin j (by simp [hj])]
    intro j hj
    by_cases hjm : j ∈ m
    · by_cases hjS : j ∈ S
      · simp [del_s, eps_s, hjm, hjS]
      rw [del_s, if_pos hjm, eps_s, if_neg hjS,
        h_s _ _ _ i0 (by simp [Multiset.mem_erase_of_ne (Ne.symm hj), him])
          (hmn j (hmin j (by simp [hjm]))), if_neg (by simp [hiS, Ne.symm hj])]
    · simp [del_s, hjm]
  · rw [dif_ap]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨_, rfl⟩
  · simp only [LinearMap.comp_apply, dif_ap, map_sum, de]
    exact Finset.sum_congr rfl fun j _ => congr_arg (eps j) (LinearMap.congr_fun (dc j i) x)
  · induction l using List.reverseRecOn with
    | nil => intro m hm; simp [Multiset.card_eq_zero.1 hm]
    | append_singleton l a ih =>
      intro m hm
      simp only [List.map_append, List.prod_append, Module.End.mul_apply, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, del_s, ← Multiset.coe_add,
        Multiset.coe_singleton, eq_comm (a := m), Multiset.add_singleton_eq_iff]
      by_cases ha : a ∈ m
      · rw [if_pos ha, ih _ (by simp [ha, hm])]
        simp [ha, eq_comm]
      · simp [ha]
