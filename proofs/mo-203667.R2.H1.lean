import OMAReductions.R_mo_203667_R2

-- Step mo-203667.R2.H1: hypothesis H1 of reduction mo-203667.R2
-- Credit: @chrisneeley

open scoped Classical

namespace OMA.P_mo_203667_R2_H1

/-- Neumann's lemma: if a group is covered by finitely many left cosets of finitely many subgroups,
then at least one of those subgroups has finite index. -/
private lemma neumann_cover {G : Type*} [Group G] :
    ∀ (l : List (Subgroup G × Finset G)),
      (∀ g : G, ∃ p ∈ l, ∃ a ∈ p.2, a⁻¹ * g ∈ p.1) →
      ∃ p ∈ l, p.1.index ≠ 0
  | [], h => by
      obtain ⟨p, hp, _⟩ := h 1
      simp at hp
  | (K, S) :: rest, h => by
      by_cases hK : K.index ≠ 0
      · exact ⟨(K, S), List.mem_cons_self .., hK⟩
      · push Not at hK
        have hinf : Infinite (G ⧸ K) := by
          have hcard : Nat.card (G ⧸ K) = 0 := hK
          rcases Nat.card_eq_zero.mp hcard with h | h
          · exact False.elim (not_isEmpty_iff.mpr ⟨QuotientGroup.mk (1 : G)⟩ h)
          · exact h
        obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset (S.image (fun a : G => QuotientGroup.mk (s := K) a))
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
        have hbk : ∀ k ∈ K, ∃ p ∈ rest, ∃ c ∈ p.2, c⁻¹ * (b * k) ∈ p.1 := by
          intro k hk
          obtain ⟨p, hp, a, ha, hag⟩ := h (b * k)
          rcases List.mem_cons.mp hp with rfl | hmem
          · exfalso
            apply hq
            refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
            have h1 : QuotientGroup.mk (s := K) a = QuotientGroup.mk (b * k) := QuotientGroup.eq.mpr hag
            have h2 : QuotientGroup.mk (s := K) (b * k) = QuotientGroup.mk b := by
              rw [QuotientGroup.eq]
              simpa [mul_assoc] using K.inv_mem hk
            exact h1.trans h2
          · exact ⟨p, hmem, a, ha, hag⟩
        let rest' := rest.map (fun p => (p.1, p.2 ∪ S.biUnion (fun a => p.2.image (fun c => a * b⁻¹ * c))))
        have hcov' : ∀ g : G, ∃ p ∈ rest', ∃ c ∈ p.2, c⁻¹ * g ∈ p.1 := by
          intro g
          obtain ⟨p, hp, a, ha, hag⟩ := h g
          rcases List.mem_cons.mp hp with rfl | hmem
          · obtain ⟨p', hp', c, hc, hcg⟩ := hbk (a⁻¹ * g) hag
            refine ⟨(p'.1, p'.2 ∪ S.biUnion (fun a' => p'.2.image (fun c' => a' * b⁻¹ * c'))),
              List.mem_map.mpr ⟨p', hp', rfl⟩, a * b⁻¹ * c, ?_, ?_⟩
            · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩)
            · have heq : (a * b⁻¹ * c)⁻¹ * g = c⁻¹ * (b * (a⁻¹ * g)) := by group
              rw [heq]
              exact hcg
          · refine ⟨(p.1, p.2 ∪ S.biUnion (fun a' => p.2.image (fun c' => a' * b⁻¹ * c'))),
              List.mem_map.mpr ⟨p, hmem, rfl⟩, a, Finset.mem_union_left _ ha, hag⟩
        obtain ⟨p', hp', hidx⟩ := neumann_cover rest' hcov'
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
        exact ⟨p, List.mem_cons_of_mem _ hp, hidx⟩
termination_by l => l.length
decreasing_by simp

/-- A finite-index subgroup cannot be covered by finitely many left cosets of infinite-index
subgroups. -/
private lemma exists_mem_not_covered {G : Type*} [Group G] (H : Subgroup G) (hH : H.index ≠ 0)
    (l : List (Subgroup G × Finset G)) (hl : ∀ p ∈ l, p.1.index = 0) :
    ∃ g ∈ H, ∀ p ∈ l, ∀ a ∈ p.2, a⁻¹ * g ∉ p.1 := by
  by_contra h
  push Not at h
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero hH
  haveI : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let T : Finset G := Finset.univ.image (fun q : G ⧸ H => Quotient.out q)
  let l' := l.map (fun p => (p.1, T.biUnion (fun t => p.2.image (fun a => t * a))))
  have hcov : ∀ g : G, ∃ p ∈ l', ∃ c ∈ p.2, c⁻¹ * g ∈ p.1 := by
    intro g
    let t := Quotient.out (QuotientGroup.mk (s := H) g)
    have ht : t ∈ T := Finset.mem_image.mpr ⟨QuotientGroup.mk g, Finset.mem_univ _, rfl⟩
    have htg : t⁻¹ * g ∈ H := by
      rw [← QuotientGroup.eq]
      exact Quotient.out_eq (QuotientGroup.mk g)
    obtain ⟨p, hp, a, ha, hag⟩ := h (t⁻¹ * g) htg
    refine ⟨(p.1, T.biUnion (fun t' => p.2.image (fun a' => t' * a'))),
      List.mem_map.mpr ⟨p, hp, rfl⟩, t * a, ?_, ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
    · have heq : (t * a)⁻¹ * g = a⁻¹ * (t⁻¹ * g) := by group
      rw [heq]
      exact hag
  obtain ⟨p', hp', hidx⟩ := neumann_cover l' hcov
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
  exact hidx (hl p hp)

/-- A torsion-free group whose center has finite index is abelian (via the transfer map). -/
private lemma mul_comm_of_torsionFree_finiteIndex_center {D : Type*} [Group D]
    (htf : ∀ d : D, d ≠ 1 → orderOf d = 0)
    (hZ : (Subgroup.center D).index ≠ 0) (x y : D) : x * y = y * x := by
  let Z := Subgroup.center D
  letI : CommGroup Z := { (inferInstance : Group Z) with
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.2 a.1) }
  have : Finite (D ⧸ Z) := Nat.finite_of_card_ne_zero hZ
  haveI : Fintype (D ⧸ Z) := Fintype.ofFinite (D ⧸ Z)
  let sec : D ⧸ Z → D := Quotient.out
  have hsec : ∀ q : D ⧸ Z, QuotientGroup.mk (s := Z) (sec q) = q := fun q => Quotient.out_eq q
  let σ : D → D ⧸ Z → D ⧸ Z := fun g q => QuotientGroup.mk (s := Z) (g * sec q)
  have hσ_mul : ∀ g h q, σ (g * h) q = σ g (σ h q) := by
    intro g h q
    simp [σ, hsec, mul_assoc]
  have hσ_one : ∀ q, σ 1 q = q := by
    intro q
    dsimp [σ]
    rw [one_mul, hsec]
  let σEquiv : D → Equiv.Perm (D ⧸ Z) := fun g =>
    { toFun := σ g
      invFun := σ g⁻¹
      left_inv := fun q => by rw [← hσ_mul, inv_mul_cancel, hσ_one]
      right_inv := fun q => by rw [← hσ_mul, mul_inv_cancel, hσ_one] }
  have hz_mem : ∀ g q, (sec (σ g q))⁻¹ * (g * sec q) ∈ Z := by
    intro g q
    rw [← QuotientGroup.eq, hsec]
  let z : D → D ⧸ Z → Z := fun g q => ⟨(sec (σ g q))⁻¹ * (g * sec q), hz_mem g q⟩
  have hz_mul : ∀ g h q, z (g * h) q = z g (σ h q) * z h q := by
    intro g h q
    apply Subtype.ext
    change (sec (σ (g * h) q))⁻¹ * ((g * h) * sec q) =
      ((sec (σ g (σ h q)))⁻¹ * (g * sec (σ h q))) * ((sec (σ h q))⁻¹ * (h * sec q))
    rw [hσ_mul]
    group
  let ver : D →* Z :=
    { toFun := fun g => ∏ q : D ⧸ Z, z g q
      map_one' := by
        apply Finset.prod_eq_one
        intro q _
        apply Subtype.ext
        change (sec (σ 1 q))⁻¹ * (1 * sec q) = 1
        rw [hσ_one, one_mul, inv_mul_cancel]
      map_mul' := fun g h => by
        simp only [hz_mul, Finset.prod_mul_distrib]
        congr 1
        exact Equiv.prod_comp (σEquiv h) (fun q => z g q) }
  have hver_center : ∀ c : Z, ver c = c ^ Fintype.card (D ⧸ Z) := by
    intro c
    have hσc : ∀ q, σ (c : D) q = q := by
      intro q
      simp [σ, (QuotientGroup.eq_one_iff (c : D)).mpr c.2, hsec]
    have hzc : ∀ q, z (c : D) q = c := by
      intro q
      apply Subtype.ext
      change (sec (σ (c : D) q))⁻¹ * ((c : D) * sec q) = (c : D)
      rw [hσc, ← Subgroup.mem_center_iff.mp c.2 (sec q)]
      group
    change (∏ q : D ⧸ Z, z (c : D) q) = c ^ Fintype.card (D ⧸ Z)
    simp [hzc]
  let n := Fintype.card (D ⧸ Z)
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨QuotientGroup.mk (1 : D)⟩
  let c : D := x * y * x⁻¹ * y⁻¹
  have hver_c : ver c = 1 := by
    dsimp [c]
    simp only [map_mul, map_inv]
    rw [mul_comm (ver x) (ver y)]
    group
  have hcn_mem : c ^ n ∈ Z := by
    have hq : (QuotientGroup.mk (s := Z) c) ^ n = 1 := pow_card_eq_one
    rw [← QuotientGroup.mk_pow] at hq
    exact (QuotientGroup.eq_one_iff _).mp hq
  have hpow : c ^ (n * n) = 1 := by
    have h1 : ver (c ^ n) = 1 := by rw [map_pow, hver_c, one_pow]
    have h2 : ver (c ^ n) = (⟨c ^ n, hcn_mem⟩ : Z) ^ n := hver_center ⟨c ^ n, hcn_mem⟩
    have h3 : ((⟨c ^ n, hcn_mem⟩ : Z) ^ n : D) = 1 := by
      have := h2.symm.trans h1
      exact congrArg Subtype.val this
    simpa [pow_mul] using h3
  have hc1 : c = 1 := by
    by_contra hc
    have hord := htf c hc
    have hpos : 0 < orderOf c := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n * n, by positivity, hpow⟩)
    omega
  have hxy : x * y * x⁻¹ * y⁻¹ = 1 := hc1
  calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
    _ = 1 * (y * x) := by rw [hxy]
    _ = y * x := one_mul _

/-- A finitely generated torsion-free commutative group has UniqueProds. -/
private lemma uniqueProds_of_fg_torsionFree_commGroup {D : Type*} [CommGroup D]
    (hfg : Group.FG D) (htf : ∀ d : D, d ≠ 1 → orderOf d = 0) : UniqueProds D := by
  have : AddGroup.FG (Additive D) := by
    obtain ⟨T, hT⟩ := hfg
    refine ⟨T.image Additive.ofMul, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hall : ∀ d ∈ Subgroup.closure (T : Set D),
        Additive.ofMul d ∈ AddSubgroup.closure ((T.image Additive.ofMul : Finset (Additive D)) : Set (Additive D)) := by
      intro d hd
      induction hd using Subgroup.closure_induction with
      | mem y hy => exact AddSubgroup.subset_closure (Finset.mem_image_of_mem _ hy)
      | one => exact AddSubgroup.zero_mem _
      | mul y z _ _ ihy ihz => exact AddSubgroup.add_mem _ ihy ihz
      | inv y _ ihy => exact AddSubgroup.neg_mem _ ihy
    exact hall (Additive.toMul x) (by rw [hT]; trivial)
  have : Module.Finite ℤ (Additive D) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have : NoZeroSMulDivisors ℤ (Additive D) := by
    constructor
    intro n x hnx
    by_contra h
    push Not at h
    rcases h with ⟨hn0, hx0⟩
    have hd : Additive.toMul x ≠ 1 := fun hd => hx0 (by simpa using hd)
    have hpow : (Additive.toMul x) ^ n = 1 := by
      simpa [zsmul_eq_smul] using congrArg Additive.toMul hnx
    have hnat : (Additive.toMul x) ^ n.natAbs = 1 := by
      rcases Int.natAbs_eq n with heq | heq
      · rwa [heq, zpow_natCast] at hpow
      · rw [heq, zpow_neg, zpow_natCast, inv_eq_one] at hpow
        exact hpow
    have hpos : 0 < orderOf (Additive.toMul x) :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n.natAbs, Int.natAbs_pos.mpr hn0, hnat⟩)
    have := htf (Additive.toMul x) hd
    omega
  have : Module.Free ℤ (Additive D) := Module.free_of_finite_type_torsion_free'
  let ι := Module.Free.ChooseBasisIndex ℤ (Additive D)
  haveI : Fintype ι := Module.Free.ChooseBasisIndex.fintype ℤ (Additive D)
  let b := Module.Free.chooseBasis ℤ (Additive D)
  let eFin := Fintype.equivFin ι
  let eAdd : Additive D ≃+ Lex (Fin (Fintype.card ι) → ℤ) :=
    { toFun := fun x => toLex (fun i => b.equivFun x (eFin.symm i))
      invFun := fun v => b.equivFun.symm (fun j => ofLex v (eFin j))
      left_inv := fun x => by
        apply b.equivFun.injective
        ext j
        rw [LinearEquiv.apply_symm_apply]
        simp [eFin]
      right_inv := fun v => by
        apply ofLex.injective
        ext i
        change b.equivFun (b.equivFun.symm (fun j => ofLex v (eFin j))) (eFin.symm i) = ofLex v i
        rw [LinearEquiv.apply_symm_apply]
        simp [eFin]
      map_add' := fun x y => by
        apply ofLex.injective
        ext i
        change b.equivFun (x + y) (eFin.symm i) = b.equivFun x (eFin.symm i) + b.equivFun y (eFin.symm i)
        rw [map_add]
        rfl }
  let e : D ≃* Multiplicative (Lex (Fin (Fintype.card ι) → ℤ)) :=
    { toFun := fun d => Multiplicative.ofAdd (eAdd (Additive.ofMul d))
      invFun := fun m => Additive.toMul (eAdd.symm (Multiplicative.toAdd m))
      left_inv := fun d => by simp
      right_inv := fun m => by simp
      map_mul' := fun x y => by simp [ofMul_mul, map_add, ofAdd_add] }
  have : UniqueProds (Multiplicative (Lex (Fin (Fintype.card ι) → ℤ))) := inferInstance
  constructor
  intro A B hA hB
  obtain ⟨x, hx, y, hy, huniq⟩ :=
    UniqueProds.uniqueMul_of_nonempty (hA.image e) (hB.image e)
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  refine ⟨a, ha, b, hb, fun a' b' ha' hb' heq => ?_⟩
  have heq' : e a' * e b' = e a * e b := by rw [← map_mul, ← map_mul, heq]
  have ⟨h1, h2⟩ := huniq (Finset.mem_image_of_mem e ha') (Finset.mem_image_of_mem e hb') heq'
  exact ⟨e.injective h1, e.injective h2⟩

private lemma coeff_single_one_mul {G K : Type*} [Group G] [Semiring K]
    (g : G) (a : MonoidAlgebra K G) (z : G) :
    (MonoidAlgebra.single g (1 : K) * a).coeff z = a.coeff (g⁻¹ * z) := by
  rw [MonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum]
  have hsupp : (MonoidAlgebra.single g (1 : K)).coeff.support ⊆ {g} := by
    intro x hx
    rw [Finset.mem_singleton]
    by_contra hne
    exact (Finsupp.mem_support_iff.mp hx) (by simp [MonoidAlgebra.coeff_single, hne])
  rw [Finset.sum_subset hsupp]
  · rw [Finset.sum_singleton]
    by_cases hmem : g⁻¹ * z ∈ a.coeff.support
    · rw [Finset.sum_eq_single (g⁻¹ * z)]
      · simp [MonoidAlgebra.coeff_single]
      · intro y _ hy
        rw [if_neg]
        intro heq
        apply hy
        calc y = g⁻¹ * (g * y) := by group
          _ = g⁻¹ * z := by rw [heq]
      · intro hnot; exact False.elim (hnot hmem)
    · have h0 : a.coeff (g⁻¹ * z) = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [h0]
      refine Finset.sum_eq_zero (fun y hy => ?_)
      rw [if_neg]
      intro heq
      apply hmem
      have : g⁻¹ * z = y := by rw [← heq]; group
      rwa [this]
  · intro x _ hx
    have hx0 : (MonoidAlgebra.single g (1 : K)).coeff x = 0 := Finsupp.notMem_support_iff.mp hx
    refine Finset.sum_eq_zero (fun y _ => ?_)
    rw [hx0, zero_mul, ite_self]

private lemma coeff_mul_single_one {G K : Type*} [Group G] [Semiring K]
    (a : MonoidAlgebra K G) (g : G) (z : G) :
    (a * MonoidAlgebra.single g (1 : K)).coeff z = a.coeff (z * g⁻¹) := by
  rw [MonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum]
  have hsupp : (MonoidAlgebra.single g (1 : K)).coeff.support ⊆ {g} := by
    intro x hx
    rw [Finset.mem_singleton]
    by_contra hne
    exact (Finsupp.mem_support_iff.mp hx) (by simp [MonoidAlgebra.coeff_single, hne])
  have hinner : ∀ x, ∑ y ∈ (MonoidAlgebra.single g (1 : K)).coeff.support,
      (if x * y = z then a.coeff x * (MonoidAlgebra.single g (1 : K)).coeff y else 0) =
      if x * g = z then a.coeff x else 0 := by
    intro x
    rw [Finset.sum_subset hsupp]
    · rw [Finset.sum_singleton]
      simp [MonoidAlgebra.coeff_single]
    · intro y _ hy
      have hy0 : (MonoidAlgebra.single g (1 : K)).coeff y = 0 := Finsupp.notMem_support_iff.mp hy
      rw [hy0, mul_zero, ite_self]
  simp_rw [hinner]
  by_cases hmem : z * g⁻¹ ∈ a.coeff.support
  · rw [Finset.sum_eq_single (z * g⁻¹)]
    · simp
    · intro x _ hx
      rw [if_neg]
      intro heq
      apply hx
      calc x = (x * g) * g⁻¹ := by group
        _ = z * g⁻¹ := by rw [heq]
    · intro hnot; exact False.elim (hnot hmem)
  · have h0 : a.coeff (z * g⁻¹) = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [h0]
    refine Finset.sum_eq_zero (fun x hx => ?_)
    rw [if_neg]
    intro heq
    apply hmem
    have : z * g⁻¹ = x := by rw [← heq]; group
    rwa [this]

private lemma index_ne_zero_of_le {G : Type*} [Group G] {K L : Subgroup G}
    (hle : K ≤ L) (hK : K.index ≠ 0) : L.index ≠ 0 := by
  have : Finite (G ⧸ K) := Nat.finite_of_card_ne_zero hK
  let f : G ⧸ K → G ⧸ L := Quotient.lift (fun g => QuotientGroup.mk (s := L) g) (fun a b hab => by
    have hab' : a⁻¹ * b ∈ K := QuotientGroup.leftRel_apply.mp hab
    exact QuotientGroup.eq.mpr (hle hab'))
  have hsurj : Function.Surjective f := fun q => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨QuotientGroup.mk g, rfl⟩
  have : Finite (G ⧸ L) := Finite.of_surjective f hsurj
  exact Nat.card_pos.ne'

end OMA.P_mo_203667_R2_H1

open OMA.P_mo_203667_R2_H1 in
theorem OMA.solution : OMA.R_mo_203667_R2.H1 := by
  intro G _ htf K _ a b ha hb
  have ha_coeff : a.coeff ≠ 0 := fun h => ha (by ext g; exact congrArg (fun f => f g) h)
  have hb_coeff : b.coeff ≠ 0 := fun h => hb (by ext g; exact congrArg (fun f => f g) h)
  obtain ⟨x₀, hx₀⟩ := Finsupp.support_nonempty_iff.mpr ha_coeff
  obtain ⟨y₀, hy₀⟩ := Finsupp.support_nonempty_iff.mpr hb_coeff
  let a' : MonoidAlgebra K G := MonoidAlgebra.single x₀⁻¹ 1 * a
  let b' : MonoidAlgebra K G := b * MonoidAlgebra.single y₀⁻¹ 1
  suffices h : ∃ c : MonoidAlgebra K G, a' * c * b' ≠ 0 by
    obtain ⟨c, hc⟩ := h
    refine ⟨c, fun h0 => hc ?_⟩
    calc a' * c * b' = MonoidAlgebra.single x₀⁻¹ 1 * (a * c * b) * MonoidAlgebra.single y₀⁻¹ 1 := by
          simp only [a', b', mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  have ha'_one : a'.coeff 1 ≠ 0 := by
    simp only [a', coeff_single_one_mul, mul_one, inv_inv]
    exact Finsupp.mem_support_iff.mp hx₀
  have hb'_one : b'.coeff 1 ≠ 0 := by
    simp only [b', coeff_mul_single_one, one_mul, inv_inv]
    exact Finsupp.mem_support_iff.mp hy₀
  let inDelta : G → Prop := fun g => (Subgroup.centralizer ({g} : Set G)).index ≠ 0
  let a₀ : MonoidAlgebra K G := ⟨a'.coeff.filter inDelta⟩
  let b₀ : MonoidAlgebra K G := ⟨b'.coeff.filter inDelta⟩
  have h1_delta : inDelta 1 := by
    dsimp [inDelta]
    have htop : Subgroup.centralizer ({(1 : G)} : Set G) = ⊤ := by
      ext g; simp [Subgroup.mem_centralizer_iff]
    rw [htop, Subgroup.index_top]
    omega
  have ha₀_ne : a₀ ≠ 0 := by
    intro h0
    have := congrArg (fun f : MonoidAlgebra K G => f.coeff 1) h0
    simp [a₀, h1_delta] at this
    exact ha'_one this
  have hb₀_ne : b₀ ≠ 0 := by
    intro h0
    have := congrArg (fun f : MonoidAlgebra K G => f.coeff 1) h0
    simp [b₀, h1_delta] at this
    exact hb'_one this
  let S : Finset G := a₀.coeff.support ∪ b₀.coeff.support
  let D : Subgroup G := Subgroup.closure (S : Set G)
  have hD_fg : Group.FG D := by
    let gen : Finset D := S.attach.image (fun x => ⟨x.1, Subgroup.subset_closure x.2⟩)
    refine ⟨gen, ?_⟩
    rw [eq_top_iff]
    rintro ⟨d, hd⟩ _
    refine Subgroup.closure_induction (p := fun d hd => (⟨d, hd⟩ : D) ∈ Subgroup.closure (gen : Set D))
      ?_ ?_ ?_ ?_ hd
    · intro x hx
      exact Subgroup.subset_closure (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩)
    · exact Subgroup.one_mem _
    · intro x y _ _ ihx ihy
      exact Subgroup.mul_mem _ ihx ihy
    · intro x _ ihx
      exact Subgroup.inv_mem _ ihx
  let H : Subgroup G := ⨅ s ∈ S, Subgroup.centralizer ({s} : Set G)
  have hH_idx : H.index ≠ 0 := by
    have : ∀ (T : Finset G), (∀ s ∈ T, inDelta s) →
        (⨅ s ∈ T, Subgroup.centralizer ({s} : Set G)).index ≠ 0 := by
      intro T
      induction T using Finset.induction with
      | empty =>
          intro _
          simp [Subgroup.index_top]
      | insert x T hx ih =>
          intro hT
          rw [Finset.iInf_insert]
          have h1 : (Subgroup.centralizer ({x} : Set G)).index ≠ 0 := hT x (Finset.mem_insert_self x T)
          have h2 : (⨅ s ∈ T, Subgroup.centralizer ({s} : Set G)).index ≠ 0 :=
            ih (fun s hs => hT s (Finset.mem_insert_of_mem hs))
          exact Subgroup.index_inf_ne_zero h1 h2
    refine this S (fun s hs => ?_)
    rcases Finset.mem_union.mp hs with hs | hs
    · by_contra hn
      exact (Finsupp.mem_support_iff.mp hs) (by change (a'.coeff.filter inDelta) _ = 0; rw [Finsupp.filter_apply_neg]; exact fun h => h hn)
    · by_contra hn
      exact (Finsupp.mem_support_iff.mp hs) (by change (b'.coeff.filter inDelta) _ = 0; rw [Finsupp.filter_apply_neg]; exact fun h => h hn)
  have hHD : ∀ d ∈ D, ∀ h ∈ H, h * d = d * h := by
    intro d hd h hh
    induction hd using Subgroup.closure_induction with
    | mem x hx =>
        have hx' : h ∈ Subgroup.centralizer ({x} : Set G) := by
          have := Subgroup.mem_iInf.mp hh x
          exact Subgroup.mem_iInf.mp this hx
        exact (Subgroup.mem_centralizer_iff.mp hx' x rfl).symm
    | one => simp
    | mul x y _ _ ihx ihy =>
        calc h * (x * y) = (h * x) * y := by rw [mul_assoc]
          _ = (x * h) * y := by rw [ihx]
          _ = x * (h * y) := by rw [mul_assoc]
          _ = x * (y * h) := by rw [ihy]
          _ = (x * y) * h := by rw [mul_assoc]
    | inv x _ ihx =>
        calc h * x⁻¹ = x⁻¹ * (x * h) * x⁻¹ := by group
          _ = x⁻¹ * (h * x) * x⁻¹ := by rw [← ihx]
          _ = x⁻¹ * h := by group
  have hZ_idx : (Subgroup.center D).index ≠ 0 := by
    let HD : Subgroup D := H.subgroupOf D
    have hHD_le : HD ≤ Subgroup.center D := by
      rintro ⟨h, hhD⟩ hhH
      rw [Subgroup.mem_center_iff]
      rintro ⟨d, hdD⟩
      exact Subtype.ext (hHD d hdD h hhH).symm
    have hHD_idx : HD.index ≠ 0 := by
      have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero hH_idx
      let f : D ⧸ HD → G ⧸ H := Quotient.lift (fun d : D => QuotientGroup.mk (s := H) (d : G)) (fun a b hab => by
        have hab' : a⁻¹ * b ∈ HD := QuotientGroup.leftRel_apply.mp hab
        exact QuotientGroup.eq.mpr hab')
      have hinj : Function.Injective f := by
        intro q1 q2 hq
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q1
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q2
        change QuotientGroup.mk (s := H) (x : G) = QuotientGroup.mk (y : G) at hq
        rw [QuotientGroup.eq]
        simpa [HD, Subgroup.mem_subgroupOf] using QuotientGroup.eq.mp hq
      have : Finite (D ⧸ HD) := Finite.of_injective f hinj
      exact Nat.card_pos.ne'
    exact index_ne_zero_of_le hHD_le hHD_idx
  have hD_tf : ∀ d : D, d ≠ 1 → orderOf d = 0 := by
    intro d hd
    have hd1 : (d : G) ≠ 1 := fun h => hd (Subtype.ext h)
    rw [← orderOf_injective D.subtype Subtype.val_injective d]
    exact htf (d : G) hd1
  have hD_comm : ∀ x y : D, x * y = y * x :=
    mul_comm_of_torsionFree_finiteIndex_center hD_tf hZ_idx
  letI : CommGroup D := { (inferInstance : Group D) with mul_comm := hD_comm }
  have : UniqueProds D := uniqueProds_of_fg_torsionFree_commGroup hD_fg hD_tf
  have ha₀b₀_ne : a₀ * b₀ ≠ 0 := by
    have hi : Function.Injective D.subtype := Subtype.val_injective
    have hsa : (↑a₀.coeff.support : Set G) ⊆ Set.range D.subtype := fun g hg =>
      ⟨⟨g, Subgroup.subset_closure (Finset.mem_union_left _ hg)⟩, rfl⟩
    have hsb : (↑b₀.coeff.support : Set G) ⊆ Set.range D.subtype := fun g hg =>
      ⟨⟨g, Subgroup.subset_closure (Finset.mem_union_right _ hg)⟩, rfl⟩
    have ea := MonoidAlgebra.mapDomain_comapDomain hsa hi
    have eb := MonoidAlgebra.mapDomain_comapDomain hsb hi
    have h1 : MonoidAlgebra.comapDomain D.subtype hi a₀ ≠ 0 := fun h =>
      ha₀_ne (by rw [← ea, h, MonoidAlgebra.mapDomain_zero])
    have h2 : MonoidAlgebra.comapDomain D.subtype hi b₀ ≠ 0 := fun h =>
      hb₀_ne (by rw [← eb, h, MonoidAlgebra.mapDomain_zero])
    have hprod : MonoidAlgebra.comapDomain D.subtype hi a₀ * MonoidAlgebra.comapDomain D.subtype hi b₀ ≠ 0 :=
      mul_ne_zero h1 h2
    intro h0
    apply hprod
    apply MonoidAlgebra.mapDomain_injective hi
    rw [MonoidAlgebra.mapDomain_mul, ea, eb, h0, MonoidAlgebra.mapDomain_zero]
  have ha₀b₀_coeff : (a₀ * b₀).coeff ≠ 0 := fun h => ha₀b₀_ne (by ext g; exact congrArg (fun f => f g) h)
  obtain ⟨w, hw⟩ := Finsupp.support_nonempty_iff.mpr ha₀b₀_coeff
  have hw_mem : w ∈ D := by
    have hne := Finsupp.mem_support_iff.mp hw
    rw [MonoidAlgebra.coeff_mul] at hne
    simp only [Finsupp.sum] at hne
    obtain ⟨x, hx, hsum⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨y, hy, hxy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    split_ifs at hxy with heq
    · subst heq
      exact D.mul_mem (Subgroup.subset_closure (Finset.mem_union_left _ hx))
        (Subgroup.subset_closure (Finset.mem_union_right _ hy))
    · exact False.elim (hxy rfl)
  let badPairs : List (G × G) :=
    ((a'.coeff.support.filter (fun x => ¬ inDelta x)).product b'.coeff.support).toList
  let badCosets : List (Subgroup G × Finset G) :=
    badPairs.filterMap fun p =>
      if h : ∃ g₀ : G, g₀⁻¹ * p.1 * g₀ = w * p.2⁻¹ then
        some (Subgroup.centralizer ({w * p.2⁻¹} : Set G), {h.choose})
      else none
  have hbad_idx : ∀ p ∈ badCosets, p.1.index = 0 := by
    intro p hp
    obtain ⟨⟨x, y⟩, hxy, hsome⟩ := List.mem_filterMap.mp hp
    split_ifs at hsome with hex
    · cases hsome
      have hx : ¬ inDelta x := by
        have hmem := Finset.mem_toList.mp hxy
        exact (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
      dsimp [inDelta] at hx
      push Not at hx
      let g₀ := hex.choose
      have hg₀ : g₀⁻¹ * x * g₀ = w * y⁻¹ := hex.choose_spec
      let Cx := Subgroup.centralizer ({x} : Set G)
      let Cy := Subgroup.centralizer ({w * y⁻¹} : Set G)
      have hmap1 : ∀ u ∈ Cx, g₀⁻¹ * u * g₀ ∈ Cy := by
        intro u hu
        rw [Subgroup.mem_centralizer_iff]
        rintro _ rfl
        have hu' : x * u = u * x := Subgroup.mem_centralizer_iff.mp hu x rfl
        calc w * y⁻¹ * (g₀⁻¹ * u * g₀) = g₀⁻¹ * (x * u) * g₀ := by rw [← hg₀]; group
          _ = g₀⁻¹ * (u * x) * g₀ := by rw [hu']
          _ = g₀⁻¹ * u * g₀ * (w * y⁻¹) := by rw [← hg₀]; group
      have hmap2 : ∀ z ∈ Cy, g₀ * z * g₀⁻¹ ∈ Cx := by
        intro z hz
        rw [Subgroup.mem_centralizer_iff]
        intro c hc
        rw [Set.mem_singleton_iff] at hc
        rw [hc]
        have hz' : w * y⁻¹ * z = z * (w * y⁻¹) := Subgroup.mem_centralizer_iff.mp hz (w * y⁻¹) rfl
        calc x * (g₀ * z * g₀⁻¹) = g₀ * (w * y⁻¹ * z) * g₀⁻¹ := by rw [← hg₀]; group
          _ = g₀ * (z * (w * y⁻¹)) * g₀⁻¹ := by rw [hz']
          _ = g₀ * z * g₀⁻¹ * x := by rw [← hg₀]; group
      let hEq : (G ⧸ Cy) ≃ (G ⧸ Cx) :=
        { toFun := Quotient.lift (fun u => QuotientGroup.mk (s := Cx) (g₀ * u * g₀⁻¹)) (fun a b hab => by
            have hab' : a⁻¹ * b ∈ Cy := QuotientGroup.leftRel_apply.mp hab
            rw [QuotientGroup.eq]
            have heq : (g₀ * a * g₀⁻¹)⁻¹ * (g₀ * b * g₀⁻¹) = g₀ * (a⁻¹ * b) * g₀⁻¹ := by group
            rw [heq]
            exact hmap2 _ hab')
          invFun := Quotient.lift (fun u => QuotientGroup.mk (s := Cy) (g₀⁻¹ * u * g₀)) (fun a b hab => by
            have hab' : a⁻¹ * b ∈ Cx := QuotientGroup.leftRel_apply.mp hab
            rw [QuotientGroup.eq]
            have heq : (g₀⁻¹ * a * g₀)⁻¹ * (g₀⁻¹ * b * g₀) = g₀⁻¹ * (a⁻¹ * b) * g₀ := by group
            rw [heq]
            exact hmap1 _ hab')
          left_inv := fun q => by
            obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
            change QuotientGroup.mk (s := Cy) (g₀⁻¹ * (g₀ * u * g₀⁻¹) * g₀) = QuotientGroup.mk u
            congr 1; group
          right_inv := fun q => by
            obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
            change QuotientGroup.mk (s := Cx) (g₀ * (g₀⁻¹ * u * g₀) * g₀⁻¹) = QuotientGroup.mk u
            congr 1; group }
      change Nat.card (G ⧸ Cy) = 0
      rw [Nat.card_congr hEq]
      exact hx
  obtain ⟨g, hgH, hg_good⟩ := exists_mem_not_covered H hH_idx badCosets hbad_idx
  refine ⟨MonoidAlgebra.single g 1, ?_⟩
  intro hzero
  have hcoeff := congrArg (fun f : MonoidAlgebra K G => f.coeff (g * w)) hzero
  rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  have hval : (a' * MonoidAlgebra.single g 1 * b').coeff (g * w) = (a₀ * b₀).coeff w := by
    rw [MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    have hmul_single : ∀ z, (a' * MonoidAlgebra.single g 1).coeff z = a'.coeff (z * g⁻¹) :=
      coeff_mul_single_one a' g
    have hLHS : ∑ x ∈ (a' * MonoidAlgebra.single g 1).coeff.support,
        ∑ y ∈ b'.coeff.support, (if x * y = g * w then (a' * MonoidAlgebra.single g 1).coeff x * b'.coeff y else 0) =
        ∑ x ∈ a'.coeff.support, ∑ y ∈ b'.coeff.support, if x * g * y = g * w then a'.coeff x * b'.coeff y else 0 := by
      have hsupp : (a' * MonoidAlgebra.single g 1).coeff.support = a'.coeff.support.image (· * g) := by
        ext z
        simp only [Finsupp.mem_support_iff, hmul_single, Finset.mem_image]
        constructor
        · intro hz; exact ⟨z * g⁻¹, hz, by group⟩
        · rintro ⟨u, hu, rfl⟩; simpa using hu
      rw [hsupp, Finset.sum_image (fun u _ v _ h => mul_right_cancel h)]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
      rw [hmul_single, mul_inv_cancel_right]
    rw [hLHS]
    have ha₀_sub : a₀.coeff.support ⊆ a'.coeff.support := by
      change (a'.coeff.filter inDelta).support ⊆ a'.coeff.support
      rw [Finsupp.support_filter]
      exact Finset.filter_subset _ _
    have hb₀_sub : b₀.coeff.support ⊆ b'.coeff.support := by
      change (b'.coeff.filter inDelta).support ⊆ b'.coeff.support
      rw [Finsupp.support_filter]
      exact Finset.filter_subset _ _
    rw [← Finset.sum_subset ha₀_sub]
    · refine Finset.sum_congr rfl (fun x hx => ?_)
      have hxD : x ∈ D := Subgroup.subset_closure (Finset.mem_union_left _ hx)
      have hx_comm : g * x = x * g := hHD x hxD g hgH
      have hx_delta : inDelta x := by
        by_contra hn
        exact (Finsupp.mem_support_iff.mp hx) (by change (a'.coeff.filter inDelta) _ = 0; rw [Finsupp.filter_apply_neg]; exact fun h => h hn)
      rw [← Finset.sum_subset hb₀_sub]
      · refine Finset.sum_congr rfl (fun y hy => ?_)
        have hy_delta : inDelta y := by
          by_contra hn
          exact (Finsupp.mem_support_iff.mp hy) (by change (b'.coeff.filter inDelta) _ = 0; rw [Finsupp.filter_apply_neg]; exact fun h => h hn)
        have hiff : x * g * y = g * w ↔ x * y = w := by
          rw [← hx_comm, mul_assoc]
          exact mul_left_cancel_iff
        simp only [hiff, a₀, b₀, Finsupp.filter_apply_pos inDelta a'.coeff hx_delta,
          Finsupp.filter_apply_pos inDelta b'.coeff hy_delta]
      · intro y hy hy0
        rw [if_neg]
        intro heq
        have hy_eq : x * y = w := by
          rw [← hx_comm, mul_assoc] at heq
          exact mul_left_cancel heq
        have hyD : y ∈ D := by
          have : y = x⁻¹ * w := by rw [← hy_eq]; group
          rw [this]
          exact D.mul_mem (D.inv_mem hxD) hw_mem
        have hy_delta : inDelta y := by
          have hle : H ≤ Subgroup.centralizer ({y} : Set G) := by
            intro h hh
            rw [Subgroup.mem_centralizer_iff]
            intro c hc
            rw [Set.mem_singleton_iff] at hc
            rw [hc]
            exact (hHD y hyD h hh).symm
          exact index_ne_zero_of_le hle hH_idx
        exact hy0 (Finsupp.mem_support_iff.mpr (by
          simp only [b₀, Finsupp.filter_apply_pos inDelta b'.coeff hy_delta]
          exact Finsupp.mem_support_iff.mp hy))
    · intro x hx hx0
      refine Finset.sum_eq_zero (fun y hy => ?_)
      rw [if_neg]
      intro heq
      have hx_ndelta : ¬ inDelta x := by
        intro hd
        exact hx0 (Finsupp.mem_support_iff.mpr (by
          simp only [a₀, Finsupp.filter_apply_pos inDelta a'.coeff hd]
          exact Finsupp.mem_support_iff.mp hx))
      have hconj : g⁻¹ * x * g = w * y⁻¹ := by
        calc g⁻¹ * x * g = g⁻¹ * (x * g * y) * y⁻¹ := by group
          _ = g⁻¹ * (g * w) * y⁻¹ := by rw [heq]
          _ = w * y⁻¹ := by group
      have hpair : (x, y) ∈ badPairs :=
        Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx, hx_ndelta⟩, hy⟩)
      have hex : ∃ g₀ : G, g₀⁻¹ * x * g₀ = w * y⁻¹ := ⟨g, hconj⟩
      have hmem_bad : (Subgroup.centralizer ({w * y⁻¹} : Set G), {hex.choose}) ∈ badCosets := by
        refine List.mem_filterMap.mpr ⟨(x, y), hpair, ?_⟩
        simp [hex]
      have hnot := hg_good _ hmem_bad hex.choose (Finset.mem_singleton_self _)
      apply hnot
      rw [Subgroup.mem_centralizer_iff]
      rintro _ rfl
      have hg₀ := hex.choose_spec
      calc w * y⁻¹ * (hex.choose⁻¹ * g) = (hex.choose⁻¹ * x * hex.choose) * (hex.choose⁻¹ * g) := by
            rw [hg₀]
        _ = hex.choose⁻¹ * (g * (g⁻¹ * x * g)) := by group
        _ = hex.choose⁻¹ * (g * (w * y⁻¹)) := by rw [hconj]
        _ = hex.choose⁻¹ * g * (w * y⁻¹) := by group
  rw [hval] at hcoeff
  exact Finsupp.mem_support_iff.mp hw hcoeff
