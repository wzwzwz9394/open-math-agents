import OMAReductions.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1

-- Step mo-474516.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H3.R1.H1
-- Credit: @ebastos

namespace OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1

open MonoidAlgebra

private lemma chain_mono {G : Type} [Group G] {K : ℕ → Subgroup G}
    (hK : ∀ n, K n < K (n + 1)) : Monotone K :=
  monotone_nat_of_le_succ fun n => (hK n).le

private lemma chain_relIndex_ne_zero {G : Type} [Group G] {K : ℕ → Subgroup G}
    (hK : ∀ n, K n < K (n + 1)) (hfin : ∀ n, (K n).relIndex (K (n + 1)) ≠ 0) :
    ∀ a b, a ≤ b → (K a).relIndex (K b) ≠ 0 := by
  intro a b hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero =>
    simp [Subgroup.relIndex_self]
  | succ d ih =>
    have hle1 : K a ≤ K (a + d) := chain_mono hK (Nat.le_add_right a d)
    have hle2 : K (a + d) ≤ K (a + (d + 1)) := chain_mono hK (by omega)
    have hmul := Subgroup.relIndex_mul_relIndex (K a) (K (a + d)) (K (a + (d + 1))) hle1 hle2
    rw [← hmul]
    exact mul_ne_zero ih (hfin (a + d))

private lemma relIndex_ge_two {G : Type} [Group G] {H L : Subgroup G}
    (hHL : H < L) (hfin : H.relIndex L ≠ 0) : 2 ≤ H.relIndex L := by
  have h1 : H.relIndex L ≠ 1 := by
    intro h
    rw [Subgroup.relIndex_eq_one] at h
    exact (lt_of_lt_of_le hHL h).false
  omega

private def inSet {G : Type} [Group G] (KM KM1 : Subgroup G) (g : G) : Prop :=
  ((QuotientGroup.mk g : G ⧸ KM1).out)⁻¹ * g ∈ KM

private lemma inSet_mul_KM {G : Type} [Group G] {KM KM1 : Subgroup G}
    (hM : KM ≤ KM1) (g u : G) (hu : u ∈ KM) :
    inSet KM KM1 (g * u) ↔ inSet KM KM1 g := by
  have huM1 : u ∈ KM1 := hM hu
  have hmk : (QuotientGroup.mk (g * u) : G ⧸ KM1) = QuotientGroup.mk g := by
    rw [QuotientGroup.eq]
    have : (g * u)⁻¹ * g = u⁻¹ := by group
    rw [this]
    exact KM1.inv_mem huM1
  dsimp only [inSet]
  rw [hmk, ← mul_assoc]
  exact KM.mul_mem_cancel_right hu

private lemma card_filter_inSet {G : Type} [Group G]
    (K0 KM KM1 Kn : Subgroup G)
    (h0M : K0 ≤ KM) (hMM1 : KM ≤ KM1) (hM1n : KM1 ≤ Kn)
    (hfin_M1n : KM1.relIndex Kn ≠ 0)
    [Fintype (Kn ⧸ K0.subgroupOf Kn)] [Fintype (KM ⧸ K0.subgroupOf KM)]
    [DecidablePred (inSet KM KM1)]
    (h : G) :
    (Finset.univ.filter fun q : Kn ⧸ K0.subgroupOf Kn => inSet KM KM1 (h * (q.out : G))).card =
      KM1.relIndex Kn * Fintype.card (KM ⧸ K0.subgroupOf KM) := by
  classical
  let H0n : Subgroup Kn := K0.subgroupOf Kn
  let H0M : Subgroup KM := K0.subgroupOf KM
  let HM1 : Subgroup Kn := KM1.subgroupOf Kn
  have hfi_M1 : HM1.FiniteIndex := ⟨hfin_M1n⟩
  have : Finite (Kn ⧸ HM1) := inferInstance
  let _ : Fintype (Kn ⧸ HM1) := Fintype.ofFinite (Kn ⧸ HM1)
  have hcard_M1 : Fintype.card (Kn ⧸ HM1) = KM1.relIndex Kn := by
    rw [← Nat.card_eq_fintype_card]; rfl
  rw [← hcard_M1]
  let rOf (w : Kn) : G := (QuotientGroup.mk (h * (w : G)) : G ⧸ KM1).out
  have hrOf_mem : ∀ w : Kn, (rOf w)⁻¹ * (h * (w : G)) ∈ KM1 := fun w =>
    QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk (h * (w : G)) : G ⧸ KM1))
  let u0 (w : Kn) : Kn := ⟨((rOf w)⁻¹ * (h * (w : G)))⁻¹, hM1n (KM1.inv_mem (hrOf_mem w))⟩
  have hu0_M1 : ∀ w : Kn, (u0 w : G) ∈ KM1 := fun w => KM1.inv_mem (hrOf_mem w)
  have hu0_eq : ∀ w : Kn, (rOf w)⁻¹ * (h * ((w : G) * (u0 w : G))) = 1 := fun w => by
    dsimp only [u0]; group
  have hrOf_eq : ∀ w₁ w₂ : Kn, (w₁ : G)⁻¹ * (w₂ : G) ∈ KM1 → rOf w₁ = rOf w₂ := by
    intro w₁ w₂ hmem
    dsimp only [rOf]
    congr 1
    rw [QuotientGroup.eq]
    have : (h * (w₁ : G))⁻¹ * (h * (w₂ : G)) = (w₁ : G)⁻¹ * (w₂ : G) := by group
    rw [this]
    exact hmem
  have hto_mem : ∀ q : Kn ⧸ H0n, inSet KM KM1 (h * (q.out : G)) →
      let a : Kn ⧸ HM1 := QuotientGroup.mk q.out
      ((a.out * u0 a.out : Kn) : G)⁻¹ * (q.out : G) ∈ KM := by
    intro q hq a
    have hdiff_sub : a.out⁻¹ * q.out ∈ HM1 :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' a)
    have hdiff : ((a.out : Kn) : G)⁻¹ * (q.out : G) ∈ KM1 := hdiff_sub
    have hr : rOf a.out = rOf q.out := hrOf_eq a.out q.out hdiff
    have hcalc : ((a.out * u0 a.out : Kn) : G)⁻¹ * (q.out : G) =
        (rOf q.out)⁻¹ * (h * (q.out : G)) := by
      rw [← hr]
      dsimp only [u0]
      simp only [Subgroup.coe_mul]
      group
    rw [hcalc]
    exact hq
  let mkZ (a : Kn ⧸ HM1) (b : KM ⧸ H0M) : Kn :=
    a.out * u0 a.out * ⟨(b.out : G), hM1n (hMM1 b.out.2)⟩
  have hinv_mem : ∀ (a : Kn ⧸ HM1) (b : KM ⧸ H0M),
      inSet KM KM1 (h * ((QuotientGroup.mk (mkZ a b) : Kn ⧸ H0n).out : G)) := by
    intro a b
    let z : Kn := mkZ a b
    let q : Kn ⧸ H0n := QuotientGroup.mk z
    have hk0_sub : z⁻¹ * q.out ∈ H0n :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' q).symm
    have hk0 : (z : G)⁻¹ * (q.out : G) ∈ K0 := hk0_sub
    have hstep1 : inSet KM KM1 (h * (q.out : G)) ↔ inSet KM KM1 (h * (z : G)) := by
      have : h * (q.out : G) = (h * (z : G)) * ((z : G)⁻¹ * (q.out : G)) := by group
      rw [this]
      exact inSet_mul_KM hMM1 _ _ (h0M hk0)
    rw [hstep1]
    have hz_M1 : ((a.out : Kn) : G)⁻¹ * (z : G) ∈ KM1 := by
      have : ((a.out : Kn) : G)⁻¹ * (z : G) = (u0 a.out : G) * (b.out : G) := by
        simp only [z, mkZ, Subgroup.coe_mul]; group
      rw [this]
      exact KM1.mul_mem (hu0_M1 a.out) (hMM1 b.out.2)
    have hr : rOf a.out = rOf z := hrOf_eq a.out z hz_M1
    dsimp only [inSet]
    change (rOf z)⁻¹ * (h * (z : G)) ∈ KM
    rw [← hr]
    have hcalc : (rOf a.out)⁻¹ * (h * (z : G)) = (b.out : G) := by
      have h1 := hu0_eq a.out
      simp only [z, mkZ, Subgroup.coe_mul]
      calc (rOf a.out)⁻¹ * (h * ((a.out : G) * (u0 a.out : G) * (b.out : G)))
          = ((rOf a.out)⁻¹ * (h * ((a.out : G) * (u0 a.out : G)))) * (b.out : G) := by group
        _ = 1 * (b.out : G) := by rw [h1]
        _ = (b.out : G) := one_mul _
    rw [hcalc]
    exact b.out.2
  let toFun : { q : Kn ⧸ H0n // inSet KM KM1 (h * (q.out : G)) } → (Kn ⧸ HM1) × (KM ⧸ H0M) :=
    fun ⟨q, hq⟩ =>
      let a : Kn ⧸ HM1 := QuotientGroup.mk q.out
      (a, QuotientGroup.mk ⟨((a.out * u0 a.out : Kn) : G)⁻¹ * (q.out : G), hto_mem q hq⟩)
  let invFun : (Kn ⧸ HM1) × (KM ⧸ H0M) → { q : Kn ⧸ H0n // inSet KM KM1 (h * (q.out : G)) } :=
    fun ⟨a, b⟩ => ⟨QuotientGroup.mk (mkZ a b), hinv_mem a b⟩
  have hleft : Function.LeftInverse invFun toFun := by
    rintro ⟨q, hq⟩
    apply Subtype.ext
    let a : Kn ⧸ HM1 := QuotientGroup.mk q.out
    let xM : KM := ⟨((a.out * u0 a.out : Kn) : G)⁻¹ * (q.out : G), hto_mem q hq⟩
    let b : KM ⧸ H0M := QuotientGroup.mk xM
    change (QuotientGroup.mk (mkZ a b) : Kn ⧸ H0n) = q
    have hbout_sub : b.out⁻¹ * xM ∈ H0M :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' b)
    have hbout : (b.out : G)⁻¹ * (xM : G) ∈ K0 := hbout_sub
    have hgoal : (QuotientGroup.mk (mkZ a b) : Kn ⧸ H0n) = QuotientGroup.mk q.out := by
      rw [QuotientGroup.eq]
      change ((mkZ a b : Kn) : G)⁻¹ * (q.out : G) ∈ K0
      have : ((mkZ a b : Kn) : G)⁻¹ * (q.out : G) = (b.out : G)⁻¹ * (xM : G) := by
        simp only [mkZ, xM, Subgroup.coe_mul]; group
      rw [this]
      exact hbout
    exact hgoal.trans (QuotientGroup.out_eq' q)
  have hright : Function.RightInverse invFun toFun := by
    rintro ⟨a, b⟩
    let z : Kn := mkZ a b
    let q : Kn ⧸ H0n := QuotientGroup.mk z
    let a' : Kn ⧸ HM1 := QuotientGroup.mk q.out
    change (a', QuotientGroup.mk
      ⟨((a'.out * u0 a'.out : Kn) : G)⁻¹ * (q.out : G), hto_mem q (hinv_mem a b)⟩) = (a, b)
    have hk0_sub : z⁻¹ * q.out ∈ H0n :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' q).symm
    have hk0 : (z : G)⁻¹ * (q.out : G) ∈ K0 := hk0_sub
    have ha_eq : a' = a := by
      have h1 : a' = QuotientGroup.mk z := by
        rw [QuotientGroup.eq]
        change (q.out : G)⁻¹ * (z : G) ∈ KM1
        have : (q.out : G)⁻¹ * (z : G) = ((z : G)⁻¹ * (q.out : G))⁻¹ := by group
        rw [this]
        exact KM1.inv_mem (hMM1 (h0M hk0))
      have h2 : (QuotientGroup.mk z : Kn ⧸ HM1) = QuotientGroup.mk a.out := by
        rw [QuotientGroup.eq]
        change (z : G)⁻¹ * (a.out : G) ∈ KM1
        have : (z : G)⁻¹ * (a.out : G) = ((u0 a.out : G) * (b.out : G))⁻¹ := by
          simp only [z, mkZ, Subgroup.coe_mul]; group
        rw [this]
        exact KM1.inv_mem (KM1.mul_mem (hu0_M1 a.out) (hMM1 b.out.2))
      exact h1.trans (h2.trans (QuotientGroup.out_eq' a))
    refine Prod.ext ha_eq ?_
    have ha_out_eq : a'.out = a.out := congrArg Quotient.out ha_eq
    have hb_eq : (QuotientGroup.mk
        ⟨((a'.out * u0 a'.out : Kn) : G)⁻¹ * (q.out : G), hto_mem q (hinv_mem a b)⟩ : KM ⧸ H0M) =
        QuotientGroup.mk b.out := by
      rw [QuotientGroup.eq]
      change ((((a'.out * u0 a'.out : Kn) : G)⁻¹ * (q.out : G))⁻¹ * (b.out : G)) ∈ K0
      rw [ha_out_eq]
      have : (((a.out * u0 a.out : Kn) : G)⁻¹ * (q.out : G))⁻¹ * (b.out : G) =
          ((z : G)⁻¹ * (q.out : G))⁻¹ := by
        simp only [z, mkZ, Subgroup.coe_mul]; group
      rw [this]
      exact K0.inv_mem hk0
    exact hb_eq.trans (QuotientGroup.out_eq' b)
  let e : { q : Kn ⧸ H0n // inSet KM KM1 (h * (q.out : G)) } ≃ (Kn ⧸ HM1) × (KM ⧸ H0M) :=
    ⟨toFun, invFun, hleft, hright⟩
  have hsub : (Finset.univ.filter fun q : Kn ⧸ H0n => inSet KM KM1 (h * (q.out : G))).card =
      Fintype.card { q : Kn ⧸ H0n // inSet KM KM1 (h * (q.out : G)) } :=
    (Fintype.card_subtype _).symm
  rw [hsub, Fintype.card_congr e, Fintype.card_prod]

private theorem h1_proof :
    OMA.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
  classical
  intro G _ hfg K hK_lt hK_fin
  have hmono : Monotone K := chain_mono hK_lt
  have hrel_ne : ∀ a b, a ≤ b → (K a).relIndex (K b) ≠ 0 :=
    chain_relIndex_ne_zero hK_lt hK_fin
  let H0 (n : ℕ) : Subgroup (K n) := (K 0).subgroupOf (K n)
  let Q (n : ℕ) := (K n) ⧸ (H0 n)
  have hfi : ∀ n, (H0 n).FiniteIndex := fun n => ⟨hrel_ne 0 n (Nat.zero_le n)⟩
  have hfinQ : ∀ n, Finite (Q n) := fun n => by
    have := hfi n
    infer_instance
  let _ : ∀ n, Fintype (Q n) := fun n => Fintype.ofFinite (Q n)
  let D (n : ℕ) : ℕ := Fintype.card (Q n)
  have hD_eq : ∀ n, D n = (K 0).relIndex (K n) := fun n => by
    change Fintype.card ((K n) ⧸ (H0 n)) = (H0 n).index
    rw [← Nat.card_eq_fintype_card]
    rfl
  let x (n : ℕ) : MonoidAlgebra ℤ G :=
    (D n : ℤ) • (1 : MonoidAlgebra ℤ G) - ∑ q : Q n, single (q.out : G) (1 : ℤ)
  let L : Ideal (MonoidAlgebra ℤ G) := Ideal.span (Set.range x)
  let I : Ideal (MonoidAlgebra ℤ G) :=
    Ideal.span {z : MonoidAlgebra ℤ G | ∃ g : G, z = single g (1 : ℤ) - 1}
  obtain ⟨s, hsL, hcov⟩ := hfg L
  let Lm (m : ℕ) : Ideal (MonoidAlgebra ℤ G) :=
    Ideal.span {z | ∃ n ≤ m, z = x n}
  have hLm_mono : Monotone Lm := fun a b hab =>
    Ideal.span_mono fun z ⟨n, hn, hz⟩ => ⟨n, hn.trans hab, hz⟩
  have hL_le_iSup : L ≤ ⨆ m : ℕ, Lm m := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨n, rfl⟩
    exact Submodule.mem_iSup_of_mem n (Ideal.subset_span ⟨n, le_rfl, rfl⟩)
  have hmem_Lm : ∀ z ∈ s, ∃ m : ℕ, z ∈ Lm m := fun z hz =>
    (Submodule.mem_iSup_of_directed Lm hLm_mono.directed_le).mp (hL_le_iSup (hsL z hz))
  choose idx hidx using fun z : s => hmem_Lm z.1 z.2
  let M : ℕ := s.attach.sup idx
  have hs_le_LM : ∀ z ∈ s, z ∈ Lm M := fun z hz =>
    hLm_mono (Finset.le_sup (f := idx) (Finset.mem_attach s ⟨z, hz⟩)) (hidx ⟨z, hz⟩)
  have hxM1_mem : x (M + 1) ∈ L := Ideal.subset_span ⟨M + 1, rfl⟩
  obtain ⟨y, hy_span, hw_mem⟩ := hcov (x (M + 1)) hxM1_mem
  have hy_LM : y ∈ Lm M := by
    have hsub : Submodule.span ℤ (s : Set (MonoidAlgebra ℤ G)) ≤ (Lm M).restrictScalars ℤ :=
      Submodule.span_le.mpr fun z hz => hs_le_LM z hz
    exact hsub hy_span
  let inS : G → Prop := inSet (K M) (K (M + 1))
  let φ : MonoidAlgebra ℤ G →ₗ[ℤ] ZMod (D (M + 1)) :=
    (Finsupp.lsum ℤ fun g =>
      if inS g then (Int.castAddHom (ZMod (D (M + 1)))).toIntLinearMap else 0).comp
      (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap
  have hφ_single : ∀ g c, φ (single g c) = if inS g then (c : ZMod (D (M + 1))) else 0 := by
    intro g c
    change (Finsupp.lsum ℤ (fun g =>
      if inS g then (Int.castAddHom (ZMod (D (M + 1)))).toIntLinearMap else 0))
      ((single g c).coeff) = _
    rw [MonoidAlgebra.coeff_single, Finsupp.lsum_single]
    split_ifs <;> simp
  have hφ_hx : ∀ (h : G) (n : ℕ),
      φ (single h (1 : ℤ) * x n) =
        (if inS h then (D n : ZMod (D (M + 1))) else 0) -
        ((Finset.univ.filter fun q : Q n => inS (h * (q.out : G))).card : ZMod (D (M + 1))) := by
    intro h n
    have h1 : single h (1 : ℤ) * x n =
        (D n : ℤ) • single h (1 : ℤ) - ∑ q : Q n, single (h * (q.out : G)) (1 : ℤ) := by
      dsimp only [x]
      rw [mul_sub, mul_smul_comm, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [MonoidAlgebra.single_mul_single, one_mul]
    rw [h1, map_sub, map_zsmul, hφ_single, map_sum]
    congr 1
    · split_ifs <;> simp
    · simp_rw [hφ_single]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
      simp
  have hφ_le : ∀ n ≤ M, ∀ h : G, φ (single h (1 : ℤ) * x n) = 0 := by
    intro n hn h
    rw [hφ_hx]
    have hiff : ∀ q : Q n, inS (h * (q.out : G)) ↔ inS h := fun q =>
      inSet_mul_KM (hmono (Nat.le_succ M)) h (q.out : G) (hmono hn q.out.2)
    by_cases hh : inS h
    · rw [if_pos hh]
      have hflt : (Finset.univ.filter fun q : Q n => inS (h * (q.out : G))) = Finset.univ := by
        ext q; simp [hiff q, hh]
      rw [hflt, Finset.card_univ]
      exact sub_self _
    · rw [if_neg hh]
      have hflt : (Finset.univ.filter fun q : Q n => inS (h * (q.out : G))) = ∅ := by
        ext q; simp [hiff q, hh]
      rw [hflt, Finset.card_empty, Nat.cast_zero, sub_self]
  have hφ_ge : ∀ n, M + 1 ≤ n → ∀ h : G,
      φ (single h (1 : ℤ) * x n) = -(((K (M + 1)).relIndex (K n) * D M : ℕ) : ZMod (D (M + 1))) := by
    intro n hn h
    rw [hφ_hx]
    have hcard := card_filter_inSet (K 0) (K M) (K (M + 1)) (K n)
      (hmono (Nat.zero_le M)) (hmono (Nat.le_succ M)) (hmono hn)
      (hrel_ne (M + 1) n hn) h
    rw [hcard]
    have hdvd : D (M + 1) ∣ D n := by
      rw [hD_eq (M + 1), hD_eq n]
      exact ⟨(K (M + 1)).relIndex (K n),
        (Subgroup.relIndex_mul_relIndex (K 0) (K (M + 1)) (K n)
          (hmono (Nat.zero_le _)) (hmono hn)).symm⟩
    have hzero : (D n : ZMod (D (M + 1))) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [hzero, ite_self, zero_sub]
  let KillIdeal : Ideal (MonoidAlgebra ℤ G) := {
    carrier := {b | ∀ h : G, φ (single h (1 : ℤ) * b) = 0}
    add_mem' := fun ha hb h => by rw [mul_add, map_add, ha h, hb h, add_zero]
    zero_mem' := fun h => by simp
    smul_mem' := fun r b hb h => by
      change φ (single h (1 : ℤ) * (r * b)) = 0
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add r₁ r₂ ih₁ ih₂ => rw [add_mul, mul_add, map_add, ih₁, ih₂, add_zero]
      | single g c =>
        have h1 : single h (1 : ℤ) * (single g c * b) = c • (single (h * g) (1 : ℤ) * b) := by
          rw [← mul_assoc, MonoidAlgebra.single_mul_single, one_mul, ← smul_mul_assoc,
            smul_single', mul_one]
        rw [h1, map_zsmul, hb (h * g), smul_zero]
  }
  have hLM_kill : Lm M ≤ KillIdeal := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨n, hn, rfl⟩
    exact hφ_le n hn
  have hφ_y : φ y = 0 := by
    have h1 := hLM_kill hy_LM (1 : G)
    rwa [← MonoidAlgebra.one_def, one_mul] at h1
  let InvIdeal : Ideal (MonoidAlgebra ℤ G) := {
    carrier := {b | ∀ h : G, φ (single h (1 : ℤ) * b) = φ b}
    add_mem' := fun ha hb h => by rw [mul_add, map_add, map_add, ha h, hb h]
    zero_mem' := fun h => by simp
    smul_mem' := fun r b hb h => by
      change φ (single h (1 : ℤ) * (r * b)) = φ (r * b)
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add r₁ r₂ ih₁ ih₂ => rw [add_mul, mul_add, map_add, map_add, ih₁, ih₂]
      | single g c =>
        have h1 : single h (1 : ℤ) * (single g c * b) = c • (single (h * g) (1 : ℤ) * b) := by
          rw [← mul_assoc, MonoidAlgebra.single_mul_single, one_mul, ← smul_mul_assoc,
            smul_single', mul_one]
        have h2 : single g c * b = c • (single g (1 : ℤ) * b) := by
          rw [← smul_mul_assoc, smul_single', mul_one]
        rw [h1, h2, map_zsmul, map_zsmul, hb (h * g), hb g]
  }
  have hL_inv : L ≤ InvIdeal := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨n, rfl⟩ h
    by_cases hn : n ≤ M
    · have h1 := hφ_le n hn h
      have h2 := hφ_le n hn 1
      rw [← MonoidAlgebra.one_def, one_mul] at h2
      exact h1.trans h2.symm
    · have hn' : M + 1 ≤ n := by omega
      have h1 := hφ_ge n hn' h
      have h2 := hφ_ge n hn' 1
      rw [← MonoidAlgebra.one_def, one_mul] at h2
      exact h1.trans h2.symm
  have hφ_IL : ∀ w ∈ I * L, φ w = 0 := by
    intro w hw
    refine Submodule.mul_induction_on hw ?_ (fun _ _ ha hb => by rw [map_add, ha, hb, add_zero])
    intro a ha b hb
    let AnnIdeal : Ideal (MonoidAlgebra ℤ G) := {
      carrier := {u | φ (u * b) = 0}
      add_mem' := fun h1 h2 => by
        change φ ((_ + _) * b) = 0
        rw [add_mul, map_add, h1, h2, add_zero]
      zero_mem' := by simp
      smul_mem' := fun r u hu => by
        change φ ((r * u) * b) = 0
        rw [mul_assoc]
        have hub : u * b ∈ L := L.mul_mem_left u hb
        induction r using MonoidAlgebra.induction_linear with
        | zero => simp
        | add r₁ r₂ ih₁ ih₂ => rw [add_mul, map_add, ih₁, ih₂, add_zero]
        | single g c =>
          have h1 : single g c * (u * b) = c • (single g (1 : ℤ) * (u * b)) := by
            rw [← smul_mul_assoc, smul_single', mul_one]
          rw [h1, map_zsmul, hL_inv hub g, hu, smul_zero]
    }
    have hI_le : I ≤ AnnIdeal := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨g, rfl⟩
      change φ ((single g (1 : ℤ) - 1) * b) = 0
      rw [sub_mul, one_mul, map_sub, hL_inv hb g, sub_self]
    exact hI_le ha
  have hφ_zero : φ (x (M + 1)) = 0 := by
    have h1 := hφ_IL (x (M + 1) - y) hw_mem
    rw [map_sub, hφ_y, sub_zero] at h1
    exact h1
  have hφ_val : φ (x (M + 1)) = -(D M : ZMod (D (M + 1))) := by
    have h1 := hφ_ge (M + 1) le_rfl 1
    rw [← MonoidAlgebra.one_def, one_mul, Subgroup.relIndex_self, one_mul] at h1
    exact h1
  have hDM_zero : (D M : ZMod (D (M + 1))) = 0 := by
    rw [hφ_val, neg_eq_zero] at hφ_zero
    exact hφ_zero
  have hdvd_bad : D (M + 1) ∣ D M := (ZMod.natCast_eq_zero_iff _ _).mp hDM_zero
  have hDM_pos : 0 < D M := by
    rw [hD_eq M]
    exact Nat.pos_of_ne_zero (hrel_ne 0 M (Nat.zero_le M))
  have hDM_lt : D M < D (M + 1) := by
    rw [hD_eq M, hD_eq (M + 1),
      ← Subgroup.relIndex_mul_relIndex (K 0) (K M) (K (M + 1)) (hmono (Nat.zero_le M)) (hK_lt M).le]
    have hge2 : 2 ≤ (K M).relIndex (K (M + 1)) := relIndex_ge_two (hK_lt M) (hK_fin M)
    have h0pos : 0 < (K 0).relIndex (K M) := Nat.pos_of_ne_zero (hrel_ne 0 M (Nat.zero_le M))
    nlinarith
  exact (not_le_of_gt hDM_lt) (Nat.le_of_dvd hDM_pos hdvd_bad)

end OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 :=
  OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1.h1_proof
