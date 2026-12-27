import OMAReductions.R_Erdos1160_erdos_1160_R2_H4_R2
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Sylow
import Mathlib.FieldTheory.Finite.Basic

-- Step Erdos1160.erdos_1160.R2.H4.R2.H2: hypothesis H2 of reduction Erdos1160.erdos_1160.R2.H4.R2
-- Credit: @Pampasgras
-- Source: `g_two_mul_odd_prime_le_two` (a group of order 2p, p an odd prime, is cyclic or dihedral) is copied from
-- reductions/Erdos1160.erdos_1160.R1.H2.R1.lean (credit @drdedge); `residual_add_g` is the `decomposition` step
-- of reductions/Erdos1160.erdos_1160.R2.H4.R2.lean (credit @bennybuoy), stated as a lemma.
-- With g p ≥ 1 (the cyclic group of order p) this gives residual p = g (2p) - g p ≤ 2 - 1.

namespace OMA.P_Erdos1160_erdos_1160_R2_H4_R2_H2

open OMA.R_Erdos1160_erdos_1160_R2

/-- Groups of order `2n` without a direct `C₂` factor, counted with the classes of order `n`. -/
lemma residual_add_g (n : ℕ) :
    ((Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = 2 * n}) \
      ((fun G : FiniteGrp.{0} => Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})
          (FiniteGrp.of (G × Multiplicative (ZMod 2)))) ''
        {G : FiniteGrp.{0} | Nat.card G = n})).ncard + Erdos1160.g n = Erdos1160.g (2 * n) := by
  let classes (k : ℕ) : Set (Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})) :=
    Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = k}
  let doubleClass : Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) →
      Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) :=
    Quotient.lift
      (fun G => Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})
        (FiniteGrp.of (G × Multiplicative (ZMod 2))))
      (fun G H ⟨e⟩ => by
        apply Quotient.sound
        obtain ⟨eMul⟩ := mulEquiv_of_finiteGrp_iso e
        exact finiteGrp_iso_of_mulEquiv
          (eMul.prodCongr (MulEquiv.refl (Multiplicative (ZMod 2)))))
  have hmaps : Set.MapsTo doubleClass (classes n) (classes (2 * n)) := by
    rintro _ ⟨G, hG, rfl⟩
    refine ⟨FiniteGrp.of (G × Multiplicative (ZMod 2)), ?_, rfl⟩
    change Nat.card (G × Multiplicative (ZMod 2)) = 2 * n
    rw [Nat.card_prod, hG]
    have h2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    rw [h2, mul_comm]
  have hinj : Set.InjOn doubleClass (classes n) := by
    rintro _ ⟨G, _, rfl⟩ _ ⟨H, _, rfl⟩ heq
    have ⟨e⟩ := Quotient.exact heq
    obtain ⟨eMul⟩ := mulEquiv_of_finiteGrp_iso e
    obtain ⟨eGH⟩ := finite_group_prod_cancel eMul
    exact Quotient.sound (finiteGrp_iso_of_mulEquiv eGH)
  have sub : doubleClass '' classes n ⊆ classes (2 * n) := Set.image_subset_iff.mpr hmaps
  have h := Set.ncard_sdiff_add_ncard_of_subset sub (finite_groups_of_order _)
  rw [hinj.ncard_image] at h
  have im : doubleClass '' classes n =
      (fun G : FiniteGrp.{0} => Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})
        (FiniteGrp.of (G × Multiplicative (ZMod 2)))) ''
        {G : FiniteGrp.{0} | Nat.card G = n} := by
    unfold classes
    rw [Set.image_image]
    rfl
  rw [im] at h
  exact h

/-- The cyclic group of order `p` gives at least one class. -/
lemma one_le_g_prime {p : ℕ} (hp : p.Prime) : 1 ≤ Erdos1160.g p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hc : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  unfold Erdos1160.g
  exact (Set.ncard_pos (finite_groups_of_order p)).2
    ⟨_, FiniteGrp.of (Multiplicative (ZMod p)), hc, rfl⟩

lemma g_two_mul_odd_prime_le_two {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Erdos1160.g (2 * p) ≤ 2 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let M₁ : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod (2 * p)))
  let M₂ : FiniteGrp.{0} := FiniteGrp.of (DihedralGroup p)
  let c₁ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) M₁
  let c₂ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) M₂
  have hsub : Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2 * p} ⊆ {c₁, c₂} := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases hcyc : IsCyclic G
    · left
      apply Quotient.sound
      have e : Multiplicative (ZMod (2 * p)) ≃* G := hG ▸ zmodCyclicMulEquiv hcyc
      exact OMA.R_Erdos1160_erdos_1160_R2.finiteGrp_iso_of_mulEquiv e.symm
    · right
      rw [Set.mem_singleton_iff]
      apply Quotient.sound
      have hne : p ≠ 2 := by omega
      let P : Sylow p G := Classical.arbitrary (Sylow p G)
      have hcardP : Nat.card P = p := by
        rw [Sylow.card_eq_multiplicity, hG,
          Nat.factorization_mul two_ne_zero hp.ne_zero, Finsupp.add_apply,
          hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd
            ((Nat.prime_two.dvd_iff_eq hp.ne_one).not.mpr hne.symm), zero_add, pow_one]
      have hindP : P.1.index = 2 := by
        have hm := Subgroup.index_mul_card P.1
        rw [hG] at hm
        change P.1.index * Nat.card P = 2 * p at hm
        rw [hcardP] at hm
        exact Nat.eq_of_mul_eq_mul_right hp.pos hm
      have hnP : Nat.card (Sylow p G) = 1 := by
        have hdvd : Nat.card (Sylow p G) ∣ 2 := hindP ▸ Sylow.card_dvd_index P
        rcases Nat.prime_two.eq_one_or_self_of_dvd _ hdvd with h1 | h2
        · exact h1
        · have hmod := card_sylow_modEq_one p G
          rw [h2] at hmod
          have hdp : p ∣ 2 - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
          have hle : p ≤ 1 := Nat.le_of_dvd (by omega) hdp
          omega
      letI : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp hnP).1
      have hPN : P.1.Normal := Sylow.normal_of_subsingleton P
      obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [hG]; exact dvd_mul_right 2 p)
      have hs2 : s * s = 1 := by
        rw [← sq, ← hs, pow_orderOf_eq_one]
      have hsinv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs2
      have hsnotP : s ∉ P.1 := by
        intro hsP
        let sP : P.1 := ⟨s, hsP⟩
        have hoP : orderOf sP = 2 := by
          rw [← Subgroup.orderOf_coe sP]
          exact hs
        have hdvd : 2 ∣ p := by
          have h : orderOf sP ∣ Nat.card P.1 := orderOf_dvd_natCard sP
          have hc : Nat.card P.1 = p := hcardP
          rwa [hoP, hc] at h
        rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | h2 <;> omega
      have hcardP1 : Nat.card P.1 = p := hcardP
      have zmodEq {a b : ℕ} (hab : a = b) : Multiplicative (ZMod a) ≃* Multiplicative (ZMod b) :=
        hab ▸ MulEquiv.refl _
      have eP : Multiplicative (ZMod p) ≃* P.1 :=
        (zmodEq hcardP1.symm).trans (zmodCyclicMulEquiv (isCyclic_of_prime_card hcardP1))
      let ρ : ZMod p → G := fun i => (eP (Multiplicative.ofAdd i) : G)
      have hρ0 : ρ 0 = 1 := by simp [ρ]
      have hρ_add : ∀ i j : ZMod p, ρ (i + j) = ρ i * ρ j := fun i j => by
        simp [ρ, ofAdd_add, map_mul]
      have hρ_mem : ∀ i : ZMod p, ρ i ∈ P.1 := fun i => (eP (Multiplicative.ofAdd i)).2
      have hρ_inj : Function.Injective ρ := fun i j hij =>
        Multiplicative.ofAdd.injective (eP.injective (Subtype.ext hij))
      let conjP : P.1 →* P.1 :=
        { toFun := fun x => ⟨s * x.1 * s⁻¹, hPN.conj_mem x.1 x.2 s⟩
          map_one' := Subtype.ext (by simp)
          map_mul' := fun x y => Subtype.ext (by simp [mul_assoc]) }
      let ψ : ZMod p →+ ZMod p :=
        { toFun := fun i => Multiplicative.toAdd (eP.symm (conjP (eP (Multiplicative.ofAdd i))))
          map_zero' := by simp
          map_add' := fun i j => by simp [ofAdd_add, map_mul, toAdd_mul] }
      have hψ_spec : ∀ i : ZMod p, ρ (ψ i) = s * ρ i * s⁻¹ := fun i => by
        dsimp [ρ, ψ]
        rw [eP.apply_symm_apply]
        rfl
      have hψ_mul : ∀ i : ZMod p, ψ i = i * ψ 1 := fun i => by
        obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
        calc ψ (k : ZMod p) = ψ (k • (1 : ZMod p)) := by rw [zsmul_eq_mul, mul_one]
          _ = k • ψ 1 := map_zsmul ψ k 1
          _ = (k : ZMod p) * ψ 1 := zsmul_eq_mul (ψ 1) k
      have hψ_inv : ψ (ψ 1) = 1 := by
        apply hρ_inj
        rw [hψ_spec, hψ_spec, hsinv]
        calc s * (s * ρ 1 * s) * s = (s * s) * ρ 1 * (s * s) := by group
          _ = ρ 1 := by rw [hs2, one_mul, mul_one]
      have hsq1 : ψ 1 * ψ 1 = 1 := by
        have h := hψ_mul (ψ 1)
        rw [hψ_inv] at h
        exact h.symm
      have hc_neg : ψ 1 = -1 := by
        rcases mul_self_eq_one_iff.mp hsq1 with hc1 | hcm1
        · exfalso
          have hcomm_rs : Commute (ρ 1) s := by
            have h1 := hψ_spec 1
            rw [hc1, hsinv] at h1
            have h2 : s * ρ 1 = ρ 1 * s := by
              calc s * ρ 1 = (s * ρ 1 * s) * s := by rw [mul_assoc, hs2, mul_one]
                _ = ρ 1 * s := by rw [← h1]
            exact h2.symm
          have ho_r1 : orderOf (ρ 1) = p := by
            have ho_sub : orderOf (eP (Multiplicative.ofAdd (1 : ZMod p))) = p := by
              rw [MulEquiv.orderOf_eq]
              change addOrderOf (1 : ZMod p) = p
              exact ZMod.addOrderOf_one p
            dsimp only [ρ]
            rw [Subgroup.orderOf_coe]
            exact ho_sub
          have hcop : Nat.Coprime (orderOf (ρ 1)) (orderOf s) := by
            rw [ho_r1, hs]
            exact hp.coprime_iff_not_dvd.mpr (fun hd => by
              have hle := Nat.le_of_dvd (by omega) hd
              omega)
          have ho_prod : orderOf (ρ 1 * s) = Nat.card G := by
            rw [hcomm_rs.orderOf_mul_eq_mul_orderOf_of_coprime hcop, ho_r1, hs, hG, mul_comm]
          exact hcyc (isCyclic_of_orderOf_eq_card (ρ 1 * s) ho_prod)
        · exact hcm1
      have hconj : ∀ i : ZMod p, ρ i * s = s * ρ (-i) := fun i => by
        have h1 := hψ_spec i
        rw [hψ_mul i, hc_neg, mul_neg_one] at h1
        calc ρ i * s = (s * s) * (ρ i * s) := by rw [hs2, one_mul]
          _ = s * (s * ρ i * s⁻¹) * (s * s) := by group
          _ = s * ρ (-i) := by rw [← h1, hs2, mul_one]
      let φ : DihedralGroup p →* G :=
        { toFun := fun x => match x with
            | DihedralGroup.r i => ρ i
            | DihedralGroup.sr i => s * ρ i
          map_one' := hρ0
          map_mul' := fun x y => by
            rcases x with i | i <;> rcases y with j | j
            · dsimp
              exact hρ_add i j
            · dsimp
              rw [← mul_assoc, hconj i, mul_assoc, ← hρ_add (-i) j, neg_add_eq_sub]
            · dsimp
              rw [mul_assoc, ← hρ_add i j]
            · dsimp
              symm
              calc (s * ρ i) * (s * ρ j)
                  = s * (ρ i * s) * ρ j := by group
                _ = s * (s * ρ (-i)) * ρ j := by rw [hconj i]
                _ = (s * s) * (ρ (-i) * ρ j) := by group
                _ = ρ (j - i) := by rw [hs2, one_mul, ← hρ_add (-i) j, neg_add_eq_sub] }
      have hinj : Function.Injective φ := by
        rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
        rintro (i | i) hx
        · rw [MonoidHom.mem_ker] at hx
          have hi0 : i = 0 := hρ_inj (hx.trans hρ0.symm)
          subst hi0
          rfl
        · rw [MonoidHom.mem_ker] at hx
          exfalso
          have hseq : s = (ρ i)⁻¹ := eq_inv_of_mul_eq_one_left hx
          exact hsnotP (hseq ▸ P.1.inv_mem (hρ_mem i))
      have hbij : Function.Bijective φ := by
        letI : Fintype G := Fintype.ofFinite G
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨hinj, ?_⟩
        rw [DihedralGroup.card, ← Nat.card_eq_fintype_card, hG]
      exact OMA.R_Erdos1160_erdos_1160_R2.finiteGrp_iso_of_mulEquiv (MulEquiv.ofBijective φ hbij).symm
  exact (Set.ncard_le_ncard hsub (Set.toFinite {c₁, c₂})).trans
    ((Set.ncard_insert_le c₁ {c₂}).trans (by simp))

end OMA.P_Erdos1160_erdos_1160_R2_H4_R2_H2

open OMA.P_Erdos1160_erdos_1160_R2_H4_R2_H2 in
theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R2_H4_R2.H2 := by
  show ∀ p : ℕ, p.Prime → Odd p →
    ((Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = 2 * p}) \
      ((fun G : FiniteGrp.{0} => Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})
          (FiniteGrp.of (G × Multiplicative (ZMod 2)))) ''
        {G : FiniteGrp.{0} | Nat.card G = p})).ncard ≤ 1
  intro p hp hodd
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    obtain ⟨k, hk⟩ := hodd
    omega
  have hdec := residual_add_g p
  have hle := g_two_mul_odd_prime_le_two hp hp3
  have hge := one_le_g_prime hp
  omega
