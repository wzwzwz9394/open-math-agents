import OMAStatements.S_mo_401743

namespace P401743

open OMA.S_mo_401743 Finset

variable (k : Type) [CommRing k]

noncomputable def homMon (b : Mon) : Mon →₀ k :=
  if H : (b.1.support ∪ b.2).Nonempty then
    let i := (b.1.support ∪ b.2).min' H
    if i ∈ b.2 then 0 else Finsupp.single (b.1 - Finsupp.single i 1, insert i b.2) 1
  else 0

noncomputable def hom : (Mon →₀ k) →ₗ[k] (Mon →₀ k) := Finsupp.linearCombination k (homMon k)

lemma bock_single (b : Mon) (c : k) : bock k (Finsupp.single b c) = c • bockMon k b :=
  Finsupp.linearCombination_single _ _ _

lemma hom_single (b : Mon) (c : k) : hom k (Finsupp.single b c) = c • homMon k b :=
  Finsupp.linearCombination_single _ _ _

lemma homMon_eq (b : Mon) (i : ℕ) (mem : i ∈ b.1.support ∪ b.2)
    (le : ∀ j ∈ b.1.support ∪ b.2, i ≤ j) :
    homMon k b = if i ∈ b.2 then 0 else Finsupp.single (b.1 - Finsupp.single i 1, insert i b.2) 1 := by
  have H : (b.1.support ∪ b.2).Nonempty := ⟨i, mem⟩
  simp only [homMon, dif_pos H, le_antisymm (min'_le _ _ mem) (le_min' _ _ _ le)]

lemma sq (b : Mon) : bock k (bockMon k b) = 0 := by
  obtain ⟨m, S⟩ := b
  have key : ∀ j ∈ S, ∀ l ∈ S, j < l →
      (-1 : k) ^ #(S.filter (· < j)) * (-1) ^ #((S.erase j).filter (· < l)) +
      (-1) ^ #(S.filter (· < l)) * (-1) ^ #((S.erase l).filter (· < j)) = 0 := by
    intro j hj l _ h
    rw [filter_erase, filter_erase,
      erase_eq_of_notMem (show l ∉ S.filter (· < j) by simp [lt_asymm h]),
      ← card_erase_add_one (mem_filter.2 ⟨hj, h⟩ : j ∈ S.filter (· < l)), pow_succ]
    ring
  simp only [bockMon, map_sum, bock_single, smul_sum, Finsupp.smul_single, smul_eq_mul]
  rw [sum_sigma']
  refine sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ fun _ _ => rfl <;> rintro ⟨j, l⟩ h <;>
    obtain ⟨hj, ne, hl⟩ : j ∈ S ∧ l ≠ j ∧ l ∈ S := by simpa using h
  · dsimp only
    rw [erase_right_comm, add_right_comm m, ← Finsupp.single_add, Finsupp.single_eq_zero]
    rcases lt_or_gt_of_ne ne with c | c
    · rw [add_comm]; exact key _ hl _ hj c
    · exact key _ hj _ hl c
  · exact fun _ c => ne (congrArg Sigma.fst c)
  · exact mem_sigma.2 ⟨hl, mem_erase.2 ⟨ne.symm, hj⟩⟩

lemma bock_bock (x : Mon →₀ k) : bock k (bock k x) = 0 :=
  x.induction_linear (by simp) (fun _ _ h h' => by simp [h, h']) fun b c => by
    simp [bock_single, sq]

lemma sle (m : ℕ →₀ ℕ) (i : ℕ) (h : m i ≠ 0) : Finsupp.single i 1 ≤ m :=
  Finsupp.single_le_iff.2 (by omega)

lemma homotopy (b : Mon) (hb : b ≠ (0, ∅)) :
    bock k (homMon k b) + hom k (bockMon k b) = Finsupp.single b 1 := by
  obtain ⟨m, S⟩ := b
  obtain ⟨i, mem, le⟩ : ∃ i ∈ m.support ∪ S, ∀ j ∈ m.support ∪ S, i ≤ j :=
    ⟨_, min'_mem _ (by contrapose! hb; simp_all), fun j => min'_le _ j⟩
  -- the pivot survives in every term of the boundary
  have supp : ∀ j ∈ S, ∀ x ∈ (m + Finsupp.single j 1).support ∪ S.erase j, i ≤ x :=
    fun j hj x hx => le x (by
      rcases eq_or_ne x j with rfl | h
      · exact mem_union_right _ hj
      · simpa [Finsupp.single_apply, h, h.symm] using hx)
  simp only [bockMon, map_sum, hom_single]
  by_cases hS : i ∈ S
  · rw [homMon_eq k (m, S) i mem le, if_pos hS, map_zero, zero_add, sum_eq_single_of_mem i hS]
    · rw [homMon_eq k _ i (by simp) (supp i hS), if_neg (notMem_erase i S),
        filter_false_of_mem fun x hx => not_lt.2 (le x (mem_union_right _ hx)), card_empty,
        pow_zero, one_smul, add_tsub_cancel_right, insert_erase hS]
    · intro j hj ji
      have h' : i ∈ S.erase j := mem_erase.2 ⟨ji.symm, hS⟩
      rw [homMon_eq k _ i (mem_union_right _ h') (supp j hj), if_pos h', smul_zero]
  · have mi : m i ≠ 0 := by simpa [hS] using mem
    have low : ∀ x ∈ S, i < x := fun x hx =>
      (le x (mem_union_right _ hx)).lt_of_ne fun c => hS (c ▸ hx)
    rw [homMon_eq k (m, S) i mem le, if_neg hS, bock_single, one_smul]
    simp only [bockMon]
    rw [sum_insert hS, filter_insert, if_neg (lt_irrefl i),
      filter_false_of_mem fun x hx => not_lt.2 (low x hx).le, card_empty, pow_zero,
      erase_insert hS, tsub_add_cancel_of_le (sle m i mi), add_assoc, ← sum_add_distrib,
      sum_eq_zero, add_zero]
    intro j hj
    rw [homMon_eq k _ i (by simp [mi]) (supp j hj), if_neg (notMem_mono (erase_subset j S) hS),
      erase_insert_of_ne (low j hj).ne, filter_insert, if_pos (low j hj), card_insert_of_notMem,
      tsub_add_eq_add_tsub (sle m i mi), Finsupp.smul_single, smul_eq_mul, mul_one, pow_succ,
      ← Finsupp.single_add, Finsupp.single_eq_zero]
    · ring
    · simp [hS]

lemma deg_add (p : ℕ) (m : ℕ →₀ ℕ) (S : Finset ℕ) (j c : ℕ) :
    deg p (m + Finsupp.single j c, S) = deg p (m, S) + c * (2 * p ^ (j + 1) - 2) := by
  simp only [deg]
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring),
    Finsupp.sum_single_index (by simp)]
  omega

lemma deg_mem (p : ℕ) (m : ℕ →₀ ℕ) (S : Finset ℕ) (j : ℕ) (hj : j ∈ S) :
    deg p (m, S) = deg p (m, S.erase j) + (2 * p ^ (j + 1) - 1) := by
  simp only [deg]
  rw [← add_sum_erase _ _ hj]
  omega

lemma deg_sub (p : ℕ) (m : ℕ →₀ ℕ) (S : Finset ℕ) (j : ℕ) (h : m j ≠ 0) :
    deg p (m - Finsupp.single j 1, S) + 1 * (2 * p ^ (j + 1) - 2) = deg p (m, S) := by
  rw [← deg_add, tsub_add_cancel_of_le (sle m j h)]

lemma wt (p j : ℕ) (hp : 2 ≤ p) : j + 2 ≤ 2 * p ^ (j + 1) - 2 := by
  have := Nat.lt_pow_self (n := j + 1) hp
  omega

lemma pind (f : (Mon →₀ k) →ₗ[k] (Mon →₀ k)) (P : Submodule k (Mon →₀ k)) (p n : ℕ)
    (h : ∀ b, deg p b = n → f (Finsupp.single b 1) ∈ P) {x} (hx : x ∈ part k p n) : f x ∈ P := by
  suffices part k p n ≤ P.comap f from this hx
  rw [part, Finsupp.supported_eq_span_single, Submodule.span_le, Set.image_subset_iff]
  exact h

lemma part_bock (p : ℕ) (hp : 2 ≤ p) (n : ℕ) (x : Mon →₀ k) (hx : x ∈ part k p (n + 1)) :
    bock k x ∈ part k p n := by
  refine pind k _ _ p _ ?_ hx
  rintro ⟨m, S⟩ h
  simp only [bock_single, one_smul, bockMon]
  refine sum_mem fun j hj => Finsupp.single_mem_supported _ _ ?_
  have := deg_mem p m S j hj
  have := wt p j hp
  show deg p _ = _
  rw [deg_add]
  omega

lemma part_hom (p : ℕ) (hp : 2 ≤ p) (n : ℕ) (x : Mon →₀ k) (hx : x ∈ part k p n) :
    hom k x ∈ part k p (n + 1) := by
  refine pind k _ _ p n ?_ hx
  rintro ⟨m, S⟩ h
  simp only [hom_single, one_smul, homMon]
  split_ifs with H hS <;> try exact zero_mem _
  refine Finsupp.single_mem_supported _ _ ?_
  have mi := min'_mem _ H
  set i := (m.support ∪ S).min' H
  have := deg_sub p m S i (by simpa [hS] using mi)
  have := deg_mem p (m - Finsupp.single i 1) (insert i S) i (mem_insert_self i S)
  rw [erase_insert hS] at this
  have := wt p i hp
  show deg p _ = _
  omega

lemma part_one (p : ℕ) (hp : 2 ≤ p) : part k p 1 = ⊥ := by
  refine eq_bot_iff.2 fun x hx => pind k LinearMap.id ⊥ p 1 ?_ hx
  rintro ⟨m, S⟩ h
  rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · rcases eq_or_ne m 0 with rfl | hm
    · simp [deg] at h
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hm
    have := deg_sub p m ∅ j hj
    have := wt p j hp
    omega
  have := deg_mem p m S j hj
  have := wt p j hp
  omega

lemma exactness (p : ℕ) (hp : 2 ≤ p) (n : ℕ) (hn : 1 ≤ n) (x : Mon →₀ k) (hx : x ∈ part k p n)
    (d0 : bock k x = 0) : ∃ y ∈ part k p (n + 1), bock k y = x := by
  refine ⟨hom k x, part_hom k p hp n x hx, ?_⟩
  have := pind k ((bock k).comp (hom k) + (hom k).comp (bock k) - LinearMap.id) ⊥ p n
    (fun b h => by
      simp [bock_single, hom_single, homotopy k b (by rintro rfl; simp [deg] at h; omega)]) hx
  simpa [d0, sub_eq_zero] using this

lemma fin (p : ℕ) (hp : 2 ≤ p) (n : ℕ) : {b : Mon | deg p b = n}.Finite := by
  refine (((range (n + 1)).finsupp fun _ => range (n + 1)) ×ˢ
    (range (n + 1)).powerset).finite_toSet.subset ?_
  rintro ⟨m, S⟩ (h : deg p (m, S) = n)
  simp only [mem_coe, mem_product, mem_finsupp_iff, mem_powerset, subset_iff, mem_range,
    Finsupp.mem_support_iff]
  refine ⟨⟨fun j hj => ?_, fun j _ => ?_⟩, fun j hj => ?_⟩ <;> have := wt p j hp
  · have := deg_sub p m S j hj
    omega
  · rw [← Finsupp.erase_add_single j m, deg_add] at h
    have := Nat.le_mul_of_pos_right (m j) (by omega : 0 < 2 * p ^ (j + 1) - 2)
    omega
  · have := deg_mem p m S j hj
    omega

lemma dim (F : Type) [Field F] (p : ℕ) (hp : 2 ≤ p) (n : ℕ) :
    Module.Finite F (part F p n) ∧
      Module.finrank F (part F p n) = Nat.card {b : Mon // deg p b = n} := by
  have := (fin p hp n).to_subtype
  have b : Module.Basis _ F (part F p n) :=
    Finsupp.basisSingleOne.map (Finsupp.supportedEquivFinsupp _).symm
  exact ⟨.of_basis b, Module.finrank_eq_nat_card_basis b⟩

lemma ranks (F : Type) [Field F] (p : ℕ) (hp : 2 ≤ p) (n : ℕ) :
    rk F p (n + 1) + rk F p n = Nat.card {b : Mon // deg p b = n + 1} := by
  have := (dim F p hp (n + 1)).1
  rw [← (dim F p hp (n + 1)).2]
  have RN := LinearMap.finrank_range_add_finrank_ker (K := F) (V := part F p (n + 1))
    (V₂ := Mon →₀ F) ((bock F).domRestrict (part F p (n + 1)))
  have K : LinearMap.ker ((bock F).domRestrict (part F p (n + 1))) =
      ((part F p (n + 1 + 1)).map (bock F)).comap (part F p (n + 1)).subtype := by
    ext ⟨x, hx⟩
    change bock F x = 0 ↔ ∃ y ∈ part F p (n + 1 + 1), bock F y = x
    exact ⟨exactness F p hp _ (by omega) x hx, by rintro ⟨y, _, rfl⟩; exact bock_bock F y⟩
  have le : (part F p (n + 1 + 1)).map (bock F) ≤ part F p (n + 1) := by
    rintro _ ⟨y, hy, rfl⟩
    exact part_bock F p hp (n + 1) y hy
  rw [LinearMap.range_domRestrict, K, (Submodule.comapSubtypeEquivOfLe le).finrank_eq] at RN
  unfold rk
  omega

end P401743

theorem OMA.solution : type_of% @OMA.S_mo_401743.main := by
  intro p hp
  exact ⟨fun k _ => ⟨P401743.bock_bock k, P401743.part_bock k p hp, P401743.exactness k p hp,
    fun x hx => by rwa [P401743.part_one k p hp, Submodule.mem_bot] at hx⟩,
    fun F _ => ⟨by rw [OMA.S_mo_401743.rk, zero_add, P401743.part_one F p hp, Submodule.map_bot,
      finrank_bot], fun n => (P401743.dim F p hp n).2, P401743.ranks F p hp⟩⟩
