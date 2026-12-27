import OMAReductions.R_mo_514726_R1
import Mathlib

-- Proof of step H2 of reduction mo-514726.R1
-- Credit: @bigdegenenergy

namespace OMA.P_mo_514726_R1_H2

open OMA.R_mo_514726_R1

private lemma exists_minimal_nonsolvable (G : Type) [Group G] [Finite G]
    (hns : ¬ IsSolvable G) :
    ∃ H : Subgroup G, ¬ IsSolvable H ∧ ∀ K : Subgroup H, K ≠ ⊤ → IsSolvable K := by
  classical
  have hex : ∃ n : ℕ, ∃ H : Subgroup G, ¬ IsSolvable H ∧ Nat.card H = n := by
    refine ⟨Nat.card (⊤ : Subgroup G), ⊤, ?_, rfl⟩
    intro htop
    haveI : Group.IsSolvable (⊤ : Subgroup G) := htop
    exact hns (Group.isSolvable_of_surjective (f := (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).toMonoidHom)
      Subgroup.topEquiv.surjective)
  let n₀ := Nat.find hex
  obtain ⟨H, hHns, hHcard⟩ := Nat.find_spec hex
  refine ⟨H, hHns, fun K hK => ?_⟩
  by_contra hKns
  let K' : Subgroup G := K.map H.subtype
  have hK'ns : ¬ IsSolvable K' := by
    intro h
    haveI : Group.IsSolvable K' := h
    let e : K ≃* K' := K.equivMapOfInjective H.subtype H.subtype_injective
    exact hKns (Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective)
  have hlt : Nat.card K' < Nat.card H := by
    have hK'le : K' < H := by
      refine lt_of_le_of_ne ?_ ?_
      · rintro x ⟨y, _, rfl⟩; exact y.2
      · intro heq
        apply hK
        ext y
        simp only [Subgroup.mem_top, iff_true]
        have hy : (y : G) ∈ K' := heq.symm ▸ y.2
        rcases hy with ⟨z, hz, hzy⟩
        exact Subtype.ext hzy ▸ hz
    haveI : Fintype G := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    refine Fintype.card_lt_of_injective_not_surjective
      (fun x : K' => (⟨x.1, hK'le.le x.2⟩ : H))
      (fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab)) ?_
    intro hsurj
    obtain ⟨y, hyH, hyK'⟩ := Set.exists_of_ssubset hK'le
    obtain ⟨z, hz⟩ := hsurj ⟨y, hyH⟩
    have hzy : z.1 = y := congrArg Subtype.val hz
    exact hyK' (hzy ▸ z.2)
  have hle : n₀ ≤ Nat.card K' := Nat.find_min' hex ⟨K', hK'ns, rfl⟩
  omega

private lemma exists_maximal_proper_normal (H : Type) [Group H] [Finite H]
    (hHns : ¬ IsSolvable H) :
    ∃ N : Subgroup H, N.Normal ∧ N ≠ ⊤ ∧
      ∀ M : Subgroup H, M.Normal → N ≤ M → M = N ∨ M = ⊤ := by
  classical
  haveI : Fintype H := Fintype.ofFinite H
  have hne : (⊤ : Subgroup H) ≠ ⊥ := by
    intro h
    apply hHns
    have hsub : ∀ a b : H, a = b := fun a b => by
      have ha : a ∈ (⊥ : Subgroup H) := h ▸ Subgroup.mem_top a
      have hb : b ∈ (⊥ : Subgroup H) := h ▸ Subgroup.mem_top b
      rw [Subgroup.mem_bot] at ha hb
      rw [ha, hb]
    letI : CommGroup H := { (inferInstance : Group H) with mul_comm := fun a b => hsub _ _ }
    exact (inferInstance : Group.IsSolvable H)
  let S : Finset (Subgroup H) :=
    Finset.univ.filter (fun N : Subgroup H => N.Normal ∧ N ≠ ⊤)
  have hS : S.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inferInstance, hne.symm⟩⟩
  obtain ⟨N, hNmem, hNmax⟩ := Finset.exists_max_image S (fun N => Nat.card N) hS
  have hNprop := (Finset.mem_filter.mp hNmem).2
  refine ⟨N, hNprop.1, hNprop.2, fun M hM hNM => ?_⟩
  by_cases hMtop : M = ⊤
  · exact Or.inr hMtop
  · left
    have hMmem : M ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM, hMtop⟩
    have hle : Nat.card M ≤ Nat.card N := hNmax M hMmem
    by_contra hneMN
    have hlt : N < M := lt_of_le_of_ne hNM (Ne.symm hneMN)
    have hclt : Nat.card N < Nat.card M := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      refine Fintype.card_lt_of_injective_not_surjective
        (fun x : N => (⟨x.1, hlt.le x.2⟩ : M))
        (fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab)) ?_
      intro hsurj
      obtain ⟨y, hyM, hyN⟩ := Set.exists_of_ssubset hlt
      obtain ⟨z, hz⟩ := hsurj ⟨y, hyM⟩
      have hzy : z.1 = y := congrArg Subtype.val hz
      exact hyN (hzy ▸ z.2)
    omega

private lemma isSimple_quotient_of_maximal_normal {H : Type} [Group H] [Finite H]
    {N : Subgroup H} [N.Normal] (hNne : N ≠ ⊤)
    (hNmax : ∀ M : Subgroup H, M.Normal → N ≤ M → M = N ∨ M = ⊤) :
    IsSimpleGroup (H ⧸ N) := by
  haveI : Nontrivial (H ⧸ N) := by
    have ⟨x, hx⟩ : ∃ x : H, x ∉ N := by
      by_contra h; push_neg at h
      exact hNne (eq_top_iff.mpr fun x _ => h x)
    exact ⟨⟨QuotientGroup.mk' N x, 1, fun h => hx ((QuotientGroup.eq_one_iff x).mp h)⟩⟩
  refine ⟨fun K hK => ?_⟩
  let M : Subgroup H := K.comap (QuotientGroup.mk' N)
  have hMnorm : M.Normal := Subgroup.Normal.comap hK (QuotientGroup.mk' N)
  have hNle : N ≤ M := by
    intro x hx
    change QuotientGroup.mk' N x ∈ K
    have : QuotientGroup.mk' N x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [this]
    exact K.one_mem
  rcases hNmax M hMnorm hNle with hMN | hMtop
  · left
    ext q
    induction q using QuotientGroup.induction_on with
    | H x =>
      simp only [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
      change x ∈ M ↔ x ∈ N
      rw [hMN]
  · right
    ext q
    induction q using QuotientGroup.induction_on with
    | H x =>
      simp only [Subgroup.mem_top, iff_true]
      have : x ∈ M := hMtop ▸ Subgroup.mem_top x
      exact this

private lemma frattini_normal_sylow {H : Type} [Group H] [Finite H]
    (hHns : ¬ IsSolvable H) (hMinH : ∀ K : Subgroup H, K ≠ ⊤ → IsSolvable K)
    {N : Subgroup H} [N.Normal] (hNne : N ≠ ⊤)
    {p : ℕ} [Fact p.Prime] (P : Sylow p N) :
    (P.toSubgroup.map N.subtype).Normal := by
  let Q : Subgroup H := P.toSubgroup.map N.subtype
  have hQleN : Q ≤ N := by
    rintro x ⟨y, _, rfl⟩; exact y.2
  have hFrat : ∀ g : H, ∃ n ∈ N, ∃ k ∈ Subgroup.normalizer (Q : Set H), g = n * k := by
    intro g
    -- Conjugate P inside N by g using normality of N
    let conjN : N ≃* N :=
      { toFun := fun y => ⟨g * y.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance y.1 y.2 g⟩
        invFun := fun y => ⟨g⁻¹ * y.1 * g, Subgroup.Normal.conj_mem' inferInstance y.1 y.2 g⟩
        left_inv := fun y => by ext; change g⁻¹ * (g * y.1 * g⁻¹) * g = y.1; group
        right_inv := fun y => by ext; change g * (g⁻¹ * y.1 * g) * g⁻¹ = y.1; group
        map_mul' := fun a b => by
          ext; change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group }
    let P' : Sylow p N :=
      { toSubgroup := P.toSubgroup.map conjN.toMonoidHom
        isPGroup' := P.isPGroup'.map conjN.toMonoidHom
        is_maximal' := fun {R} hRp hle => by
          have hle2 : P.toSubgroup ≤ R.map conjN.symm.toMonoidHom := by
            intro x hx
            exact ⟨conjN x, hle ⟨x, hx, rfl⟩, conjN.symm_apply_apply x⟩
          have heq : R.map conjN.symm.toMonoidHom = P.toSubgroup :=
            P.is_maximal' (hRp.map conjN.symm.toMonoidHom) hle2
          exact le_antisymm
            (fun y hy => ⟨conjN.symm y, heq ▸ ⟨y, hy, rfl⟩, conjN.apply_symm_apply y⟩) hle }
    obtain ⟨n, hn⟩ := MulAction.exists_smul_eq N P' P
    refine ⟨n.1⁻¹, N.inv_mem n.2, n.1 * g, ?_, by group⟩
    rw [Subgroup.mem_normalizer_iff]
    intro x
    constructor
    · intro hx
      rcases hx with ⟨y, hy, rfl⟩
      have h1 : conjN y ∈ P' := ⟨y, hy, rfl⟩
      have h2 : n * conjN y * n⁻¹ ∈ P := by
        rw [← hn]
        exact ⟨conjN y, h1, rfl⟩
      refine ⟨n * conjN y * n⁻¹, h2, ?_⟩
      change n.1 * (g * y.1 * g⁻¹) * n.1⁻¹ = (n.1 * g) * y.1 * (n.1 * g)⁻¹
      group
    · intro hx
      rcases hx with ⟨z, hz, hzeq⟩
      have h1 : n⁻¹ * z * n ∈ P' := by
        rw [← hn] at hz
        rcases hz with ⟨w, hw, hweq⟩
        have hweq' : n * w * n⁻¹ = z := hweq
        have : n⁻¹ * z * n = w := by rw [← hweq']; group
        rw [this]; exact hw
      rcases h1 with ⟨y, hy, hyeq⟩
      refine ⟨y, hy, ?_⟩
      have h3 : (n.1 * g) * y.1 * (n.1 * g)⁻¹ = (n.1 * g) * x * (n.1 * g)⁻¹ := by
        have hy1 : (conjN y).1 = (n⁻¹ * z * n).1 := congrArg Subtype.val hyeq
        change g * y.1 * g⁻¹ = n.1⁻¹ * z.1 * n.1 at hy1
        calc (n.1 * g) * y.1 * (n.1 * g)⁻¹
            = n.1 * (g * y.1 * g⁻¹) * n.1⁻¹ := by group
          _ = n.1 * (n.1⁻¹ * z.1 * n.1) * n.1⁻¹ := by rw [hy1]
          _ = z.1 := by group
          _ = (n.1 * g) * x * (n.1 * g)⁻¹ := hzeq
      have h4 : y.1 = x := by
        have := congrArg (fun u => (n.1 * g)⁻¹ * u * (n.1 * g)) h3
        simpa [mul_assoc] using this
      exact h4
  have hnorm_top : Subgroup.normalizer (Q : Set H) = ⊤ := by
    by_contra hne
    haveI : Group.IsSolvable (Subgroup.normalizer (Q : Set H)) := hMinH _ hne
    have hsurj : Function.Surjective
        ((QuotientGroup.mk' N).comp (Subgroup.normalizer (Q : Set H)).subtype) := by
      intro q
      induction q using QuotientGroup.induction_on with
      | H g =>
        obtain ⟨n, hn, k, hk, rfl⟩ := hFrat g
        refine ⟨⟨k, hk⟩, ?_⟩
        have hn1 : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
        change QuotientGroup.mk' N k = QuotientGroup.mk' N (n * k)
        rw [map_mul, hn1, one_mul]
    haveI : Group.IsSolvable (H ⧸ N) := Group.isSolvable_of_surjective hsurj
    haveI : Group.IsSolvable N := hMinH N hNne
    exact hHns (Group.isSolvable_of_ker_le_range N.subtype (QuotientGroup.mk' N)
      (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype]))
  constructor
  intro a ha g
  exact (Subgroup.mem_normalizer_iff.mp (hnorm_top ▸ Subgroup.mem_top g) a).mp ha

theorem H2_proof : H2 := by
  intro G _ _ hns
  obtain ⟨H, hHns, hMinH⟩ := exists_minimal_nonsolvable G hns
  obtain ⟨N, hNnorm, hNne, hNmax⟩ := exists_maximal_proper_normal H hHns
  haveI : N.Normal := hNnorm
  have hSimple : IsSimpleGroup (H ⧸ N) := isSimple_quotient_of_maximal_normal hNne hNmax
  have hQns : ¬ Group.IsSolvable (H ⧸ N) := by
    intro hsolQ
    haveI : Group.IsSolvable N := hMinH N hNne
    exact hHns (Group.isSolvable_of_ker_le_range N.subtype (QuotientGroup.mk' N)
      (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype]))
  have hMinQ : ∀ K : Subgroup (H ⧸ N), K ≠ ⊤ → Group.IsSolvable K := by
    intro K hKne
    let M : Subgroup H := K.comap (QuotientGroup.mk' N)
    have hMne : M ≠ ⊤ := by
      intro htop
      apply hKne
      ext q
      induction q using QuotientGroup.induction_on with
      | H x =>
        simp only [Subgroup.mem_top, iff_true]
        have : x ∈ M := htop ▸ Subgroup.mem_top x
        exact this
    haveI : Group.IsSolvable M := hMinH M hMne
    let f : M →* K :=
      { toFun := fun x => ⟨QuotientGroup.mk' N x.1, x.2⟩
        map_one' := by ext; simp
        map_mul' := fun a b => by ext; simp }
    have hf : Function.Surjective f := by
      rintro ⟨q, hq⟩
      induction q using QuotientGroup.induction_on with
      | H x => exact ⟨⟨x, hq⟩, rfl⟩
    exact Group.isSolvable_of_surjective hf
  have hNilN : Group.IsNilpotent N := by
    have hiff := (Group.isNilpotent_of_finite_tfae (G := N)).out 0 3
    rw [hiff]
    intro p hp P
    have hQnorm : (P.toSubgroup.map N.subtype).Normal :=
      frattini_normal_sylow hHns hMinH hNne P
    constructor
    intro a ha g
    have hmem : g.1 * a.1 * g.1⁻¹ ∈ P.toSubgroup.map N.subtype :=
      hQnorm.conj_mem a.1 ⟨a, ha, rfl⟩ g.1
    rcases hmem with ⟨b, hb, hbeq⟩
    have : g * a * g⁻¹ = b := Subtype.ext hbeq.symm
    exact this ▸ hb
  have hPrimes : ∀ p : ℕ, p.Prime → p ∣ Nat.card N → p ∣ Nat.card (H ⧸ N) := by
    intro p hp hdvdN
    by_contra hndvdQ
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p N))
    let Q : Subgroup H := P.toSubgroup.map N.subtype
    have hQnorm : Q.Normal := frattini_normal_sylow hHns hMinH hNne P
    have hQcard : Nat.card Q = Nat.card P := by
      exact Nat.card_congr
        { toFun := fun x => ⟨x.2.choose, x.2.choose_spec.1⟩
          invFun := fun y => ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
          left_inv := fun x => Subtype.ext x.2.choose_spec.2
          right_inv := fun y => Subtype.ext (Subtype.ext (by
            have h := (⟨y.1, y.2, rfl⟩ : ∃ z ∈ P.toSubgroup, z.1 = y.1.1).choose_spec.2
            exact h)) }
    have hQp : IsPGroup p Q := by
      rw [IsPGroup.iff_card]
      obtain ⟨k, hk⟩ := (IsPGroup.iff_card (G := P)).mp P.isPGroup'
      exact ⟨k, hQcard.trans hk⟩
    have hQne : Q ≠ ⊥ := by
      intro hbot
      have hPcard1 : Nat.card P = 1 := by
        rw [← hQcard, hbot]
        simp
      have hdvdP : p ∣ Nat.card P := by
        have hidx : ¬ p ∣ P.toSubgroup.index := P.not_dvd_index
        have hmul : Nat.card P * P.toSubgroup.index = Nat.card N :=
          Subgroup.card_mul_index P.toSubgroup
        exact (hp.dvd_mul.mp (hmul ▸ hdvdN)).resolve_right hidx
      rw [hPcard1] at hdvdP
      exact hp.not_dvd_one hdvdP
    have hcop : Nat.Coprime (Nat.card Q) Q.index := by
      obtain ⟨k, hk⟩ := (IsPGroup.iff_card (G := Q)).mp hQp
      rw [hk]
      refine Nat.Coprime.pow_left k ?_
      rw [hp.coprime_iff_not_dvd]
      intro hpdvd
      have hidx_eq : Q.index = P.toSubgroup.index * Nat.card (H ⧸ N) := by
        have h1 : Nat.card Q * Q.index = Nat.card H := Subgroup.card_mul_index Q
        have h2 : Nat.card N * Nat.card (H ⧸ N) = Nat.card H := by
          rw [← Subgroup.index_eq_card, Subgroup.card_mul_index N]
        have h3 : Nat.card P * P.toSubgroup.index = Nat.card N :=
          Subgroup.card_mul_index P.toSubgroup
        have hpos : 0 < Nat.card P := Nat.card_pos
        rw [hQcard] at h1
        nlinarith
      rw [hidx_eq] at hpdvd
      rcases hp.dvd_mul.mp hpdvd with h1 | h2
      · exact P.not_dvd_index h1
      · exact hndvdQ h2
    obtain ⟨K, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    have hKne : K ≠ ⊤ := by
      intro htop
      apply hQne
      ext x
      simp only [Subgroup.mem_bot]
      constructor
      · intro hx
        have hxK : x ∈ K := htop ▸ Subgroup.mem_top x
        have heq : (⟨x, hx⟩ : Q).1 * (1 : K).1 = (1 : Q).1 * (⟨x, hxK⟩ : K).1 := by simp
        have hpair : (⟨x, hx⟩, (1 : K)) = ((1 : Q), ⟨x, hxK⟩) := hcomp.1 heq
        exact congrArg (fun p => p.1.1) hpair
      · rintro rfl; exact Q.one_mem
    have hsolK : Group.IsSolvable K := hMinH K hKne
    have hNilQ : Group.IsNilpotent Q := hQp.isNilpotent
    have hsolQ : Group.IsSolvable Q := inferInstance
    have hsolHQ : Group.IsSolvable (H ⧸ Q) := by
      have e : H ⧸ Q ≃* K := (hcomp.symm).QuotientMulEquiv
      exact Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
    exact hHns (Group.isSolvable_of_ker_le_range Q.subtype (QuotientGroup.mk' Q)
      (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype]))
  exact ⟨H, N, hNnorm, hNilN, hPrimes, hSimple, hQns, hMinQ⟩

end OMA.P_mo_514726_R1_H2

theorem OMA.solution : OMA.R_mo_514726_R1.H2 := OMA.P_mo_514726_R1_H2.H2_proof
