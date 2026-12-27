import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H1_R1_H4_R1_H4_R1
import Mathlib

/-
# 2-generation of every finite nonabelian simple group of order 360

Let `S` be a finite nonabelian simple group with `|S| = 360`.
1. Every proper subgroup `M < S` has index `[S : M] ≥ 6` (otherwise the faithful left-coset
   action embeds `S` into `S_5`, contradicting `360 ∤ 120`).
2. If some subgroup `M` has index `6`, the faithful action `S ↪ S_6` lands in `A_6` by simplicity
   of `S`, yielding `S ≃* A_6`. Explicitly, `(0 1 2 3 4)` and `(0 1 5)` generate `A_6`.
3. Otherwise every proper subgroup `M < S` has `|M| < 60`. For any Sylow `5`-subgroup `Q = ⟨u⟩`
   of `S`, every proper subgroup `M` containing `Q` has order in `{5, 10, 15, 20, 30, 40, 45}`,
   forcing `Q ⊴ M` (via Sylow counting; for order `30`, `n_5 = 6` and `n_3 = 10` exceed `30`
   elements, so `P_3 ⊴ M`, forcing a normal index-2 subgroup `P_3 ⊔ Q` of order `15` containing
   every Sylow `5`-subgroup). Hence `M ≤ N_S(Q) < S`, so any `v ∉ N_S(Q)` gives `⟨u, v⟩ = S`.
-/

namespace Erdos1160Order360TwoGen

open Subgroup Equiv

private lemma factorization_eq_one_of_dvd_not_sq {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (h1 : p ∣ n) (h2 : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have hge : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization hn).mp h1
  have hlt : ¬ 2 ≤ n.factorization p := fun h => h2 ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  omega

private lemma sylow_card_prime {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (h1 : p ∣ Nat.card G) (h2 : ¬ p ^ 2 ∣ Nat.card G) (P : Sylow p G) :
    Nat.card P = p := by
  have hpos : Nat.card G ≠ 0 := Nat.card_pos.ne'
  rw [P.card_eq_multiplicity, factorization_eq_one_of_dvd_not_sq Fact.out hpos h1 h2, pow_one]

private lemma action_injective_of_ne_top {S : Type*} [Group S] [IsSimpleGroup S]
    {M : Subgroup S} (hM : M ≠ ⊤) :
    Function.Injective (MulAction.toPermHom S (S ⧸ M)) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  have hnorm : (MulAction.toPermHom S (S ⧸ M)).ker.Normal := MonoidHom.normal_ker _
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hnorm with hbot | htop
  · exact hbot
  · exfalso
    apply hM
    rw [eq_top_iff]
    intro g _
    have hg : g ∈ (MulAction.toPermHom S (S ⧸ M)).ker := by rw [htop]; trivial
    rw [MonoidHom.mem_ker] at hg
    have h1 : (MulAction.toPermHom S (S ⧸ M) g) (QuotientGroup.mk (1 : S) : S ⧸ M) =
        (QuotientGroup.mk (1 : S) : S ⧸ M) := by
      rw [hg]; rfl
    change (QuotientGroup.mk (g * 1 : S) : S ⧸ M) = QuotientGroup.mk (1 : S) at h1
    rw [mul_one, QuotientGroup.eq] at h1
    simpa using M.inv_mem h1

private lemma index_ge_six {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hcard : Nat.card S = 360) {M : Subgroup S} (hM : M ≠ ⊤) : 6 ≤ M.index := by
  classical
  have hinj := action_injective_of_ne_top hM
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (S ⧸ M) := Fintype.ofFinite (S ⧸ M)
  have hdvd : Nat.card S ∣ Nat.card (Equiv.Perm (S ⧸ M)) := by
    have hrange : Nat.card (MulAction.toPermHom S (S ⧸ M)).range = Nat.card S :=
      Nat.card_congr (Equiv.ofInjective _ hinj).symm
    rw [← hrange]
    exact Subgroup.card_subgroup_dvd_card _
  have hperm : Nat.card (Equiv.Perm (S ⧸ M)) = M.index.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card,
      Subgroup.index_eq_card]
  rw [hcard, hperm] at hdvd
  by_contra hlt
  push Not at hlt
  have hle : M.index ≤ 5 := by omega
  interval_cases h : M.index <;> simp [Nat.factorial] at hdvd

-- Explicit 2-generation of alternatingGroup (Fin 6) by u = (0 1 2 3 4) and v = (0 1 5).
private def pU : Perm (Fin 6) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4

private def pV : Perm (Fin 6) :=
  Equiv.swap 0 1 * Equiv.swap 1 5

private lemma pU_mem : pU ∈ alternatingGroup (Fin 6) :=
  Equiv.Perm.mem_alternatingGroup.mpr (by decide)

private lemma pV_mem : pV ∈ alternatingGroup (Fin 6) :=
  Equiv.Perm.mem_alternatingGroup.mpr (by decide)

private def genU : alternatingGroup (Fin 6) := ⟨pU, pU_mem⟩
private def genV : alternatingGroup (Fin 6) := ⟨pV, pV_mem⟩

private def H6 : Subgroup (alternatingGroup (Fin 6)) :=
  Subgroup.closure ({genU, genV} : Set (alternatingGroup (Fin 6)))

private lemma genU_mem_H6 : genU ∈ H6 := Subgroup.subset_closure (by simp)
private lemma genV_mem_H6 : genV ∈ H6 := Subgroup.subset_closure (by simp)

private lemma mem_H6_of_eq {g w : alternatingGroup (Fin 6)}
    (hw : w ∈ H6) (heq : w.val = g.val) : g ∈ H6 := by
  have : w = g := Subtype.ext heq
  rwa [← this]

private def c012 : alternatingGroup (Fin 6) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def c013 : alternatingGroup (Fin 6) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def c014 : alternatingGroup (Fin 6) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 4, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def c015 : alternatingGroup (Fin 6) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 5, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def c123 : alternatingGroup (Fin 6) :=
  ⟨Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def c234 : alternatingGroup (Fin 6) :=
  ⟨Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def c340 : alternatingGroup (Fin 6) :=
  ⟨Equiv.swap 3 4 * Equiv.swap 4 0, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def c401 : alternatingGroup (Fin 6) :=
  ⟨Equiv.swap 4 0 * Equiv.swap 0 1, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def c125 : alternatingGroup (Fin 6) :=
  ⟨Equiv.swap 1 2 * Equiv.swap 2 5, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def c235 : alternatingGroup (Fin 6) :=
  ⟨Equiv.swap 2 3 * Equiv.swap 3 5, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def c345 : alternatingGroup (Fin 6) :=
  ⟨Equiv.swap 3 4 * Equiv.swap 4 5, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def c405 : alternatingGroup (Fin 6) :=
  ⟨Equiv.swap 4 0 * Equiv.swap 0 5, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private lemma c015_mem : c015 ∈ H6 := mem_H6_of_eq genV_mem_H6 (by decide)

private lemma c125_mem : c125 ∈ H6 :=
  mem_H6_of_eq (H6.mul_mem (H6.mul_mem genU_mem_H6 genV_mem_H6) (H6.inv_mem genU_mem_H6))
    (by decide)

private lemma c235_mem : c235 ∈ H6 :=
  mem_H6_of_eq (H6.mul_mem (H6.mul_mem genU_mem_H6 c125_mem) (H6.inv_mem genU_mem_H6))
    (by decide)

private lemma c345_mem : c345 ∈ H6 :=
  mem_H6_of_eq (H6.mul_mem (H6.mul_mem genU_mem_H6 c235_mem) (H6.inv_mem genU_mem_H6))
    (by decide)

private lemma c405_mem : c405 ∈ H6 :=
  mem_H6_of_eq (H6.mul_mem (H6.mul_mem genU_mem_H6 c345_mem) (H6.inv_mem genU_mem_H6))
    (by decide)

private lemma c012_mem : c012 ∈ H6 :=
  mem_H6_of_eq
    (H6.inv_mem (H6.mul_mem (H6.mul_mem c125_mem c015_mem) (H6.inv_mem c125_mem)))
    (by decide)

private lemma c123_mem : c123 ∈ H6 :=
  mem_H6_of_eq (H6.mul_mem (H6.mul_mem genU_mem_H6 c012_mem) (H6.inv_mem genU_mem_H6))
    (by decide)

private lemma c234_mem : c234 ∈ H6 :=
  mem_H6_of_eq (H6.mul_mem (H6.mul_mem genU_mem_H6 c123_mem) (H6.inv_mem genU_mem_H6))
    (by decide)

private lemma c340_mem : c340 ∈ H6 :=
  mem_H6_of_eq (H6.mul_mem (H6.mul_mem genU_mem_H6 c234_mem) (H6.inv_mem genU_mem_H6))
    (by decide)

private lemma c401_mem : c401 ∈ H6 :=
  mem_H6_of_eq (H6.mul_mem (H6.mul_mem genU_mem_H6 c340_mem) (H6.inv_mem genU_mem_H6))
    (by decide)

private lemma c013_mem : c013 ∈ H6 := by
  let c023 : alternatingGroup (Fin 6) :=
    ⟨Equiv.swap 0 2 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have h023 : c023 ∈ H6 :=
    mem_H6_of_eq (H6.mul_mem (H6.mul_mem c123_mem c012_mem) (H6.inv_mem c123_mem)) (by decide)
  exact mem_H6_of_eq
    (H6.inv_mem (H6.mul_mem (H6.mul_mem c012_mem h023) (H6.inv_mem c012_mem)))
    (by decide)

private lemma c014_mem : c014 ∈ H6 :=
  mem_H6_of_eq c401_mem (by decide)

-- Elements fixing 2, 3, 4, 5 in A_6 must be the identity.
private lemma eq_one_of_fix2345 (σ : alternatingGroup (Fin 6))
    (h2 : σ.val 2 = 2) (h3 : σ.val 3 = 3) (h4 : σ.val 4 = 4) (h5 : σ.val 5 = 5) : σ = 1 := by
  have h1_ne : ∀ j : Fin 6, j ≠ 0 → j ≠ 1 → σ.val 1 ≠ j := by
    intro j hj0 hj1 h
    have hfix : σ.val j = j := by
      fin_cases j
      · exact absurd rfl hj0
      · exact absurd rfl hj1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
    exact hj1 (σ.val.injective (h.trans hfix.symm)).symm
  have h0_ne : ∀ j : Fin 6, j ≠ 0 → j ≠ 1 → σ.val 0 ≠ j := by
    intro j hj0 hj1 h
    have hfix : σ.val j = j := by
      fin_cases j
      · exact absurd rfl hj0
      · exact absurd rfl hj1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
    exact hj0 (σ.val.injective (h.trans hfix.symm)).symm
  generalize hk1 : σ.val 1 = k1
  fin_cases k1
  · -- σ(1) = 0 forces σ(0) = 1, so σ = swap 0 1, contradicting sign σ = 1.
    exfalso
    have h01 : σ.val 0 = 1 := by
      generalize hk0 : σ.val 0 = k0
      fin_cases k0
      · exact absurd (σ.val.injective (hk0.trans hk1.symm)) (by decide)
      · rfl
      · exact absurd hk0 (h0_ne 2 (by decide) (by decide))
      · exact absurd hk0 (h0_ne 3 (by decide) (by decide))
      · exact absurd hk0 (h0_ne 4 (by decide) (by decide))
      · exact absurd hk0 (h0_ne 5 (by decide) (by decide))
    have hsw : σ.val = Equiv.swap (0 : Fin 6) 1 := by
      ext i
      fin_cases i <;> simp [h01, hk1, h2, h3, h4, h5] <;> decide
    have hsign := Equiv.Perm.mem_alternatingGroup.mp σ.prop
    rw [hsw] at hsign
    exact absurd hsign (by decide)
  · -- σ(1) = 1 forces σ(0) = 0, so σ = 1.
    have h00 : σ.val 0 = 0 := by
      generalize hk0 : σ.val 0 = k0
      fin_cases k0
      · rfl
      · exact absurd (σ.val.injective (hk0.trans hk1.symm)) (by decide)
      · exact absurd hk0 (h0_ne 2 (by decide) (by decide))
      · exact absurd hk0 (h0_ne 3 (by decide) (by decide))
      · exact absurd hk0 (h0_ne 4 (by decide) (by decide))
      · exact absurd hk0 (h0_ne 5 (by decide) (by decide))
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [h00, hk1, h2, h3, h4, h5]
  · exact absurd hk1 (h1_ne 2 (by decide) (by decide))
  · exact absurd hk1 (h1_ne 3 (by decide) (by decide))
  · exact absurd hk1 (h1_ne 4 (by decide) (by decide))
  · exact absurd hk1 (h1_ne 5 (by decide) (by decide))

-- Elements fixing 3, 4, 5 in A_6 lie in H6.
private lemma mem_H6_of_fix345 (σ : alternatingGroup (Fin 6))
    (h3 : σ.val 3 = 3) (h4 : σ.val 4 = 4) (h5 : σ.val 5 = 5) : σ ∈ H6 := by
  have hne3 : σ.val 2 ≠ 3 := fun h =>
    absurd (σ.val.injective (h.trans h3.symm)) (by decide)
  have hne4 : σ.val 2 ≠ 4 := fun h =>
    absurd (σ.val.injective (h.trans h4.symm)) (by decide)
  have hne5 : σ.val 2 ≠ 5 := fun h =>
    absurd (σ.val.injective (h.trans h5.symm)) (by decide)
  have hmul : ∀ g ∈ H6, (g * σ).val 2 = 2 → (g * σ).val 3 = 3 → (g * σ).val 4 = 4 →
      (g * σ).val 5 = 5 → σ ∈ H6 := by
    intro g hg h2' h3' h4' h5'
    have hgs1 : g * σ = 1 := eq_one_of_fix2345 (g * σ) h2' h3' h4' h5'
    have hinv := H6.mul_mem (H6.inv_mem hg) (hgs1 ▸ H6.one_mem)
    simpa [mul_assoc] using hinv
  generalize hk : σ.val 2 = k
  fin_cases k
  · exact hmul c012⁻¹ (H6.inv_mem c012_mem)
      (by change c012⁻¹.val (σ.val 2) = 2; rw [hk]; decide)
      (by change c012⁻¹.val (σ.val 3) = 3; rw [h3]; decide)
      (by change c012⁻¹.val (σ.val 4) = 4; rw [h4]; decide)
      (by change c012⁻¹.val (σ.val 5) = 5; rw [h5]; decide)
  · exact hmul c012 c012_mem
      (by change c012.val (σ.val 2) = 2; rw [hk]; decide)
      (by change c012.val (σ.val 3) = 3; rw [h3]; decide)
      (by change c012.val (σ.val 4) = 4; rw [h4]; decide)
      (by change c012.val (σ.val 5) = 5; rw [h5]; decide)
  · rw [eq_one_of_fix2345 σ hk h3 h4 h5]; exact H6.one_mem
  · exact absurd hk hne3
  · exact absurd hk hne4
  · exact absurd hk hne5

private lemma mem_H6_of_fix45 (σ : alternatingGroup (Fin 6))
    (h4 : σ.val 4 = 4) (h5 : σ.val 5 = 5) : σ ∈ H6 := by
  have hne4 : σ.val 3 ≠ 4 := fun h =>
    absurd (σ.val.injective (h.trans h4.symm)) (by decide)
  have hne5 : σ.val 3 ≠ 5 := fun h =>
    absurd (σ.val.injective (h.trans h5.symm)) (by decide)
  have hmul : ∀ g ∈ H6, (g * σ).val 3 = 3 → (g * σ).val 4 = 4 → (g * σ).val 5 = 5 → σ ∈ H6 := by
    intro g hg h3' h4' h5'
    have hgs : g * σ ∈ H6 := mem_H6_of_fix345 (g * σ) h3' h4' h5'
    have hinv := H6.mul_mem (H6.inv_mem hg) hgs
    simpa [mul_assoc] using hinv
  generalize hk : σ.val 3 = k
  fin_cases k
  · exact hmul c013⁻¹ (H6.inv_mem c013_mem)
      (by change c013⁻¹.val (σ.val 3) = 3; rw [hk]; decide)
      (by change c013⁻¹.val (σ.val 4) = 4; rw [h4]; decide)
      (by change c013⁻¹.val (σ.val 5) = 5; rw [h5]; decide)
  · exact hmul c013 c013_mem
      (by change c013.val (σ.val 3) = 3; rw [hk]; decide)
      (by change c013.val (σ.val 4) = 4; rw [h4]; decide)
      (by change c013.val (σ.val 5) = 5; rw [h5]; decide)
  · exact hmul c123 c123_mem
      (by change c123.val (σ.val 3) = 3; rw [hk]; decide)
      (by change c123.val (σ.val 4) = 4; rw [h4]; decide)
      (by change c123.val (σ.val 5) = 5; rw [h5]; decide)
  · exact mem_H6_of_fix345 σ hk h4 h5
  · exact absurd hk hne4
  · exact absurd hk hne5

private lemma mem_H6_of_fix5 (σ : alternatingGroup (Fin 6)) (h5 : σ.val 5 = 5) : σ ∈ H6 := by
  have hne5 : σ.val 4 ≠ 5 := fun h =>
    absurd (σ.val.injective (h.trans h5.symm)) (by decide)
  have hmul : ∀ g ∈ H6, (g * σ).val 4 = 4 → (g * σ).val 5 = 5 → σ ∈ H6 := by
    intro g hg h4' h5'
    have hgs : g * σ ∈ H6 := mem_H6_of_fix45 (g * σ) h4' h5'
    have hinv := H6.mul_mem (H6.inv_mem hg) hgs
    simpa [mul_assoc] using hinv
  generalize hk : σ.val 4 = k
  fin_cases k
  · exact hmul c014⁻¹ (H6.inv_mem c014_mem)
      (by change c014⁻¹.val (σ.val 4) = 4; rw [hk]; decide)
      (by change c014⁻¹.val (σ.val 5) = 5; rw [h5]; decide)
  · exact hmul c014 c014_mem
      (by change c014.val (σ.val 4) = 4; rw [hk]; decide)
      (by change c014.val (σ.val 5) = 5; rw [h5]; decide)
  · exact hmul c234⁻¹ (H6.inv_mem c234_mem)
      (by change c234⁻¹.val (σ.val 4) = 4; rw [hk]; decide)
      (by change c234⁻¹.val (σ.val 5) = 5; rw [h5]; decide)
  · exact hmul c234 c234_mem
      (by change c234.val (σ.val 4) = 4; rw [hk]; decide)
      (by change c234.val (σ.val 5) = 5; rw [h5]; decide)
  · exact mem_H6_of_fix45 σ hk h5
  · exact absurd hk hne5

private lemma H6_eq_top : H6 = ⊤ := by
  rw [eq_top_iff]
  intro σ _
  have hmul : ∀ g ∈ H6, (g * σ).val 5 = 5 → σ ∈ H6 := by
    intro g hg h5'
    have hgs : g * σ ∈ H6 := mem_H6_of_fix5 (g * σ) h5'
    have hinv := H6.mul_mem (H6.inv_mem hg) hgs
    simpa [mul_assoc] using hinv
  generalize hk : σ.val 5 = k
  fin_cases k
  · exact hmul c015⁻¹ (H6.inv_mem c015_mem) (by change c015⁻¹.val (σ.val 5) = 5; rw [hk]; decide)
  · exact hmul c015 c015_mem (by change c015.val (σ.val 5) = 5; rw [hk]; decide)
  · exact hmul c125 c125_mem (by change c125.val (σ.val 5) = 5; rw [hk]; decide)
  · exact hmul c235 c235_mem (by change c235.val (σ.val 5) = 5; rw [hk]; decide)
  · exact hmul c345 c345_mem (by change c345.val (σ.val 5) = 5; rw [hk]; decide)
  · exact mem_H6_of_fix5 σ hk

private lemma card_alternatingGroup_fin6 : Nat.card (alternatingGroup (Fin 6)) = 360 := by
  have hsurj : Function.Surjective (Equiv.Perm.sign : Perm (Fin 6) →* ℤˣ) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨Equiv.swap 0 1, Equiv.Perm.sign_swap (by decide)⟩
  have heq : alternatingGroup (Fin 6) = Equiv.Perm.sign.ker := rfl
  have hidx : (alternatingGroup (Fin 6)).index = 2 := by
    rw [Subgroup.index_eq_card, heq]
    have hq : Nat.card (Perm (Fin 6) ⧸ (Equiv.Perm.sign : Perm (Fin 6) →* ℤˣ).ker) = Nat.card ℤˣ :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv
    rw [hq, Nat.card_eq_fintype_card]
    decide
  have hmul := (alternatingGroup (Fin 6)).card_mul_index
  have hperm : Nat.card (Perm (Fin 6)) = 720 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  rw [hidx, hperm] at hmul
  omega

private lemma two_gen_of_index_six {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hcard : Nat.card S = 360) {M : Subgroup S} (hidx : M.index = 6) :
    ∃ u v : S, Subgroup.closure ({u, v} : Set S) = ⊤ := by
  have hMne : M ≠ ⊤ := fun h => by rw [h, Subgroup.index_top] at hidx; omega
  have hinj := action_injective_of_ne_top hMne
  have hqcard : Nat.card (S ⧸ M) = 6 := by rw [← Subgroup.index_eq_card, hidx]
  let _ : Fintype (S ⧸ M) := Fintype.ofFinite (S ⧸ M)
  obtain ⟨e⟩ : Nonempty (S ⧸ M ≃ Fin 6) :=
    Fintype.card_eq.mp (by rw [← Nat.card_eq_fintype_card, hqcard, Fintype.card_fin])
  let congrHom : Perm (S ⧸ M) →* Perm (Fin 6) :=
    { toFun := e.permCongr
      map_one' := by ext x; simp
      map_mul' := fun a b => by ext x; simp }
  let ψ : S →* Perm (Fin 6) := congrHom.comp (MulAction.toPermHom S (S ⧸ M))
  have hψinj : Function.Injective ψ := e.permCongr.injective.comp hinj
  have hsign : ∀ s : S, Equiv.Perm.sign (ψ s) = 1 := by
    let f : S →* ℤˣ := Equiv.Perm.sign.comp ψ
    have hnorm : f.ker.Normal := MonoidHom.normal_ker f
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hnorm with hbot | htop
    · exfalso
      have hfinj : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp hbot
      have hle : Nat.card S ≤ Nat.card ℤˣ := Nat.card_le_card_of_injective f hfinj
      have hz2 : Nat.card ℤˣ = 2 := by
        rw [Nat.card_eq_fintype_card]; decide
      omega
    · intro s
      have hs : s ∈ f.ker := by rw [htop]; trivial
      exact MonoidHom.mem_ker.mp hs
  let ψ' : S →* alternatingGroup (Fin 6) :=
    ψ.codRestrict (alternatingGroup (Fin 6)) (fun s => Equiv.Perm.mem_alternatingGroup.mpr (hsign s))
  have hψ'inj : Function.Injective ψ' := fun a b hab =>
    hψinj (congrArg Subtype.val hab)
  have hψ'bij : Function.Bijective ψ' := by
    let _ : Fintype S := Fintype.ofFinite S
    exact (Fintype.bijective_iff_injective_and_card ψ').mpr
      ⟨hψ'inj, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard,
          card_alternatingGroup_fin6]⟩
  let iso : S ≃* alternatingGroup (Fin 6) := MulEquiv.ofBijective ψ' hψ'bij
  refine ⟨iso.symm genU, iso.symm genV, ?_⟩
  apply Subgroup.map_injective iso.injective
  rw [MonoidHom.map_closure, Set.image_pair]
  change Subgroup.closure ({iso (iso.symm genU), iso (iso.symm genV)} : Set (alternatingGroup (Fin 6))) =
    Subgroup.map iso.toMonoidHom ⊤
  rw [iso.apply_symm_apply, iso.apply_symm_apply]
  change H6 = Subgroup.map iso.toMonoidHom ⊤
  rw [H6_eq_top, ← MonoidHom.range_eq_map]
  exact (MonoidHom.range_eq_top.mpr iso.surjective).symm

-- Count non-identity elements in distinct subgroups of prime order p.
private lemma card_sUnion_sylow_prime {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {p : ℕ} [Fact p.Prime] (hcard : ∀ P : Sylow p G, Nat.card P = p) :
    (Finset.univ.biUnion fun P : Sylow p G =>
      @Finset.filter G (fun g => g ∈ (P : Subgroup G) ∧ g ≠ 1) (Classical.decPred _) Finset.univ).card =
      Fintype.card (Sylow p G) * (p - 1) := by
  classical
  rw [Finset.card_biUnion]
  · have hsum : (∑ P : Sylow p G,
        (@Finset.filter G (fun g => g ∈ (P : Subgroup G) ∧ g ≠ 1) (Classical.decPred _) Finset.univ).card) =
        ∑ _P : Sylow p G, (p - 1) := by
      apply Finset.sum_congr rfl
      intro P _
      let sP : Finset G := @Finset.filter G (fun g => g ∈ (P : Subgroup G)) (Classical.decPred _) Finset.univ
      have hP : sP.card = p := by
        have := hcard P
        rw [Nat.card_eq_fintype_card] at this
        simpa [sP, Fintype.card_subtype] using this
      have h1 : (1 : G) ∈ sP := by simp [sP]
      have hsplit : @Finset.filter G (fun g => g ∈ (P : Subgroup G) ∧ g ≠ 1) (Classical.decPred _) Finset.univ =
          sP.erase 1 := by
        ext g; simp [sP, and_comm]
      rw [hsplit, Finset.card_erase_of_mem h1, hP]
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  · intro P _ Q _ hPQ
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro g hgP hgQ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgP hgQ
    apply hPQ
    ext x
    let I : Subgroup G := (P : Subgroup G) ⊓ (Q : Subgroup G)
    have hne : I ≠ ⊥ := by
      intro hbot
      have hmem : g ∈ I := ⟨hgP.1, hgQ.1⟩
      rw [hbot, Subgroup.mem_bot] at hmem
      exact hgP.2 hmem
    have hcard_inf : Nat.card I = p := by
      have hd : Nat.card I ∣ Nat.card (P : Subgroup G) :=
        Subgroup.card_dvd_of_le inf_le_left
      rw [hcard P] at hd
      rcases (Nat.dvd_prime Fact.out).mp hd with h1 | hp
      · exfalso; exact hne ((Subgroup.card_eq_one).mp h1)
      · exact hp
    have hPeq : I = (P : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hcard_inf, hcard P])
    have hQeq : I = (Q : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hcard_inf, hcard Q])
    have heq : (P : Subgroup G) = (Q : Subgroup G) := hPeq.symm.trans hQeq
    simp [heq]

private lemma sylow5_unique_of_card_30 {M : Type*} [Group M] [Finite M]
    (hcard : Nat.card M = 30) : Nat.card (Sylow 5 M) = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fintype M := Fintype.ofFinite M
  classical
  have hM : Fintype.card M = 30 := by rw [← Nat.card_eq_fintype_card, hcard]
  have h5card : ∀ P : Sylow 5 M, Nat.card P = 5 :=
    sylow_card_prime (by rw [hcard]; decide) (by rw [hcard]; decide)
  have h3card : ∀ P : Sylow 3 M, Nat.card P = 3 :=
    sylow_card_prime (by rw [hcard]; decide) (by rw [hcard]; decide)
  have hn5_mod : Nat.card (Sylow 5 M) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 M
  have hn5_dvd : Nat.card (Sylow 5 M) ∣ 6 := by
    obtain ⟨P5⟩ := (inferInstance : Nonempty (Sylow 5 M))
    have hd := Sylow.card_dvd_index P5
    have hidx : (P5 : Subgroup M).index = 6 := by
      have hm := (P5 : Subgroup M).card_mul_index
      rw [h5card P5, hcard] at hm; omega
    rwa [hidx] at hd
  have hn5_cases : Nat.card (Sylow 5 M) = 1 ∨ Nat.card (Sylow 5 M) = 6 := by
    have hle : Nat.card (Sylow 5 M) ≤ 6 := Nat.le_of_dvd (by decide) hn5_dvd
    have hpos : 0 < Nat.card (Sylow 5 M) := Nat.card_pos
    interval_cases h : Nat.card (Sylow 5 M) <;> simp_all [Nat.ModEq]
  rcases hn5_cases with h1 | h6
  · exact h1
  · exfalso
    have hn3_mod : Nat.card (Sylow 3 M) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 M
    have hn3_dvd : Nat.card (Sylow 3 M) ∣ 10 := by
      obtain ⟨P3⟩ := (inferInstance : Nonempty (Sylow 3 M))
      have hd := Sylow.card_dvd_index P3
      have hidx : (P3 : Subgroup M).index = 10 := by
        have hm := (P3 : Subgroup M).card_mul_index
        rw [h3card P3, hcard] at hm; omega
      rwa [hidx] at hd
    have hn3_cases : Nat.card (Sylow 3 M) = 1 ∨ Nat.card (Sylow 3 M) = 10 := by
      have hle : Nat.card (Sylow 3 M) ≤ 10 := Nat.le_of_dvd (by decide) hn3_dvd
      have hpos : 0 < Nat.card (Sylow 3 M) := Nat.card_pos
      interval_cases h : Nat.card (Sylow 3 M) <;> simp_all [Nat.ModEq]
    have hn3_one : Nat.card (Sylow 3 M) = 1 := by
      rcases hn3_cases with h31 | h310
      · exact h31
      · exfalso
        let S5 : Finset M := Finset.univ.biUnion fun P : Sylow 5 M =>
          @Finset.filter M (fun g => g ∈ (P : Subgroup M) ∧ g ≠ 1) (Classical.decPred _) Finset.univ
        let S3 : Finset M := Finset.univ.biUnion fun P : Sylow 3 M =>
          @Finset.filter M (fun g => g ∈ (P : Subgroup M) ∧ g ≠ 1) (Classical.decPred _) Finset.univ
        have hc5 : S5.card = 24 := by
          have := card_sUnion_sylow_prime h5card
          rw [← Nat.card_eq_fintype_card, h6] at this; exact this
        have hc3 : S3.card = 20 := by
          have := card_sUnion_sylow_prime h3card
          rw [← Nat.card_eq_fintype_card, h310] at this; exact this
        have hdisj : Disjoint S5 S3 := by
          rw [Finset.disjoint_left]
          intro g hg5 hg3
          simp only [S5, S3, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and] at hg5 hg3
          obtain ⟨P5, hP5, hne⟩ := hg5
          obtain ⟨P3, hP3, _⟩ := hg3
          have hd5 : orderOf g ∣ 5 := by
            have := orderOf_dvd_natCard (⟨g, hP5⟩ : (P5 : Subgroup M))
            rwa [Subgroup.orderOf_mk, h5card P5] at this
          have hd3 : orderOf g ∣ 3 := by
            have := orderOf_dvd_natCard (⟨g, hP3⟩ : (P3 : Subgroup M))
            rwa [Subgroup.orderOf_mk, h3card P3] at this
          have ho1 : orderOf g = 1 := Nat.eq_one_of_dvd_one (by simpa using Nat.dvd_gcd hd5 hd3)
          exact hne (orderOf_eq_one_iff.mp ho1)
        have hle : (S5 ∪ S3).card ≤ Fintype.card M := Finset.card_le_univ _
        rw [Finset.card_union_of_disjoint hdisj, hc5, hc3, hM] at hle
        omega
    have : Subsingleton (Sylow 3 M) :=
      Finite.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨P3⟩ := (inferInstance : Nonempty (Sylow 3 M))
    have hP3norm : (P3 : Subgroup M).Normal := P3.normal_of_subsingleton
    obtain ⟨Q0⟩ := (inferInstance : Nonempty (Sylow 5 M))
    let H15 : Subgroup M := (P3 : Subgroup M) ⊔ (Q0 : Subgroup M)
    have hinf : (P3 : Subgroup M) ⊓ (Q0 : Subgroup M) = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      intro g ⟨hg3, hg5⟩
      have hd3 : orderOf g ∣ 3 := by
        have := orderOf_dvd_natCard (⟨g, hg3⟩ : (P3 : Subgroup M))
        rwa [Subgroup.orderOf_mk, h3card P3] at this
      have hd5 : orderOf g ∣ 5 := by
        have := orderOf_dvd_natCard (⟨g, hg5⟩ : (Q0 : Subgroup M))
        rwa [Subgroup.orderOf_mk, h5card Q0] at this
      have ho1 : orderOf g = 1 := Nat.eq_one_of_dvd_one (by simpa using Nat.dvd_gcd hd3 hd5)
      exact orderOf_eq_one_iff.mp ho1
    have hH15_card : Nat.card H15 = 15 := by
      have hP3le : (P3 : Subgroup M) ≤ H15 := le_sup_left
      have hQ0le : (Q0 : Subgroup M) ≤ H15 := le_sup_right
      let φ : P3 × Q0 → H15 := fun ab =>
        ⟨ab.1.1 * ab.2.1, H15.mul_mem (hP3le ab.1.2) (hQ0le ab.2.2)⟩
      have hφ_inj : Function.Injective φ := by
        intro ⟨a1, b1⟩ ⟨a2, b2⟩ hab
        have heq : a1.1 * b1.1 = a2.1 * b2.1 := congrArg Subtype.val hab
        have hrel : a2.1⁻¹ * a1.1 = b2.1 * b1.1⁻¹ := by
          calc a2.1⁻¹ * a1.1 = a2.1⁻¹ * (a1.1 * b1.1) * b1.1⁻¹ := by group
            _ = a2.1⁻¹ * (a2.1 * b2.1) * b1.1⁻¹ := by rw [heq]
            _ = b2.1 * b1.1⁻¹ := by group
        have hmem : a2.1⁻¹ * a1.1 ∈ (P3 : Subgroup M) ⊓ (Q0 : Subgroup M) := by
          refine ⟨(P3 : Subgroup M).mul_mem ((P3 : Subgroup M).inv_mem a2.2) a1.2, ?_⟩
          rw [hrel]
          exact (Q0 : Subgroup M).mul_mem b2.2 ((Q0 : Subgroup M).inv_mem b1.2)
        rw [hinf, Subgroup.mem_bot] at hmem
        have ha : a1 = a2 := Subtype.ext (by
          calc a1.1 = a2.1 * (a2.1⁻¹ * a1.1) := by group
            _ = a2.1 * 1 := by rw [hmem]
            _ = a2.1 := mul_one _)
        have hb : b1 = b2 := Subtype.ext (by
          have hb' : b2.1 * b1.1⁻¹ = 1 := hrel.symm.trans hmem
          calc b1.1 = (b2.1 * b1.1⁻¹)⁻¹ * b2.1 := by group
            _ = 1⁻¹ * b2.1 := by rw [hb']
            _ = b2.1 := by simp)
        exact Prod.ext ha hb
      have hφ_surj : Function.Surjective φ := by
        let K : Subgroup M :=
          { carrier := {x : M | ∃ a ∈ (P3 : Subgroup M), ∃ b ∈ (Q0 : Subgroup M), x = a * b}
            one_mem' := ⟨1, (P3 : Subgroup M).one_mem, 1, (Q0 : Subgroup M).one_mem, (mul_one 1).symm⟩
            mul_mem' := by
              rintro _ _ ⟨a1, ha1, b1, hb1, rfl⟩ ⟨a2, ha2, b2, hb2, rfl⟩
              refine ⟨a1 * (b1 * a2 * b1⁻¹),
                (P3 : Subgroup M).mul_mem ha1 (hP3norm.conj_mem a2 ha2 b1),
                b1 * b2, (Q0 : Subgroup M).mul_mem hb1 hb2, ?_⟩
              group
            inv_mem' := by
              rintro _ ⟨a, ha, b, hb, rfl⟩
              refine ⟨b⁻¹ * a⁻¹ * b,
                by simpa using hP3norm.conj_mem a⁻¹ ((P3 : Subgroup M).inv_mem ha) b⁻¹,
                b⁻¹, (Q0 : Subgroup M).inv_mem hb, ?_⟩
              group }
        have hHleK : H15 ≤ K := sup_le
          (fun a ha => ⟨a, ha, 1, (Q0 : Subgroup M).one_mem, (mul_one a).symm⟩)
          (fun b hb => ⟨1, (P3 : Subgroup M).one_mem, b, hb, (one_mul b).symm⟩)
        intro ⟨x, hx⟩
        obtain ⟨a, ha, b, hb, rfl⟩ := hHleK hx
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
      have hbij : Function.Bijective φ := ⟨hφ_inj, hφ_surj⟩
      rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_prod, h3card P3, h5card Q0]
    have hH15_idx : H15.index = 2 := by
      have hm := H15.card_mul_index
      rw [hH15_card, hcard] at hm; omega
    have hH15_norm : H15.Normal := Subgroup.normal_of_index_eq_two hH15_idx
    have hQ_le : ∀ Q : Sylow 5 M, (Q : Subgroup M) ≤ H15 := by
      intro Q g hg
      have hord : orderOf g ∣ 5 := by
        have := orderOf_dvd_natCard (⟨g, hg⟩ : (Q : Subgroup M))
        rwa [Subgroup.orderOf_mk, h5card Q] at this
      have hqord : orderOf (QuotientGroup.mk g : M ⧸ H15) ∣ 5 :=
        (orderOf_map_dvd (QuotientGroup.mk' H15) g).trans hord
      have hq2 : orderOf (QuotientGroup.mk g : M ⧸ H15) ∣ 2 := by
        have := orderOf_dvd_natCard (QuotientGroup.mk g : M ⧸ H15)
        rwa [← Subgroup.index_eq_card, hH15_idx] at this
      have hq1 : orderOf (QuotientGroup.mk g : M ⧸ H15) = 1 :=
        Nat.eq_one_of_dvd_one (by simpa using Nat.dvd_gcd hqord hq2)
      exact (QuotientGroup.eq_one_iff g).mp (orderOf_eq_one_iff.mp hq1)
    have hn5_H15 : Nat.card (Sylow 5 H15) = 1 := by
      have hm : Nat.card (Sylow 5 H15) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 H15
      obtain ⟨R⟩ := (inferInstance : Nonempty (Sylow 5 H15))
      have hd := Sylow.card_dvd_index R
      have hR : Nat.card R = 5 :=
        sylow_card_prime (by rw [hH15_card]; decide) (by rw [hH15_card]; decide) R
      have hRidx : (R : Subgroup H15).index = 3 := by
        have := (R : Subgroup H15).card_mul_index; rw [hR, hH15_card] at this; omega
      rw [hRidx] at hd
      have hle : Nat.card (Sylow 5 H15) ≤ 3 := Nat.le_of_dvd (by decide) hd
      have hpos : 0 < Nat.card (Sylow 5 H15) := Nat.card_pos
      interval_cases h : Nat.card (Sylow 5 H15) <;> simp_all [Nat.ModEq]
    have : Subsingleton (Sylow 5 H15) :=
      Finite.card_le_one_iff_subsingleton.mp (by omega)
    have hsubM : Subsingleton (Sylow 5 M) := by
      refine ⟨fun Q1 Q2 => ?_⟩
      let f : Sylow 5 M → Sylow 5 H15 := fun Q =>
        Sylow.ofCard ((Q : Subgroup M).subgroupOf H15) (by
          have hcardQ : Nat.card ((Q : Subgroup M).subgroupOf H15) = Nat.card Q :=
            Nat.card_congr
              { toFun := fun x => ⟨x.1.1, x.2⟩
                invFun := fun x => ⟨⟨x.1, hQ_le Q x.2⟩, x.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          rw [hcardQ, h5card Q, hH15_card,
            factorization_eq_one_of_dvd_not_sq (by decide) (by decide) (by decide) (by decide),
            pow_one])
      have heq : f Q1 = f Q2 := Subsingleton.elim _ _
      ext g
      constructor
      · intro hg
        have h1 : (⟨g, hQ_le Q1 hg⟩ : H15) ∈ (f Q1 : Subgroup H15) := hg
        rw [heq] at h1
        exact h1
      · intro hg
        have h2 : (⟨g, hQ_le Q2 hg⟩ : H15) ∈ (f Q2 : Subgroup H15) := hg
        rw [← heq] at h2
        exact h2
    have hle1 : Nat.card (Sylow 5 M) ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr hsubM
    omega

private lemma sylow5_unique_of_index_small {M : Type*} [Group M] [Finite M]
    (h5 : 5 ∣ Nat.card M) (h25 : ¬ 25 ∣ Nat.card M)
    (hidx_cases : Nat.card M / 5 = 1 ∨ Nat.card M / 5 = 2 ∨ Nat.card M / 5 = 3 ∨
      Nat.card M / 5 = 4 ∨ Nat.card M / 5 = 8 ∨ Nat.card M / 5 = 9) :
    Nat.card (Sylow 5 M) = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hm : Nat.card (Sylow 5 M) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 M
  obtain ⟨R⟩ := (inferInstance : Nonempty (Sylow 5 M))
  have hd := Sylow.card_dvd_index R
  have hR : Nat.card R = 5 := sylow_card_prime h5 h25 R
  have hidx : (R : Subgroup M).index = Nat.card M / 5 := by
    have := (R : Subgroup M).card_mul_index
    rw [hR] at this
    omega
  rw [hidx] at hd
  have hpos : 0 < Nat.card (Sylow 5 M) := Nat.card_pos
  rcases hidx_cases with hk | hk | hk | hk | hk | hk <;>
    (rw [hk] at hd; have hle := Nat.le_of_dvd (by omega) hd;
     interval_cases hn : Nat.card (Sylow 5 M) <;> simp_all [Nat.ModEq])

private lemma le_normalizer_of_card_lt_60 {S : Type*} [Group S] [Finite S]
    (hcard : Nat.card S = 360) (Q : Sylow 5 S) {M : Subgroup S}
    (hQM : (Q : Subgroup S) ≤ M) (hlt : Nat.card M < 60) :
    M ≤ Subgroup.normalizer ((Q : Subgroup S) : Set S) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hQcard : Nat.card Q = 5 :=
    sylow_card_prime (by rw [hcard]; decide) (by rw [hcard]; decide) Q
  have hdvd360 : Nat.card M ∣ 360 := by rw [← hcard]; exact Subgroup.card_subgroup_dvd_card M
  have h5dvd : 5 ∣ Nat.card M := by rw [← hQcard]; exact Subgroup.card_dvd_of_le hQM
  have h25ndvd : ¬ 25 ∣ Nat.card M := fun h25 =>
    (by decide : ¬ 25 ∣ 360) (h25.trans hdvd360)
  have hMcases : Nat.card M = 5 ∨ Nat.card M = 10 ∨ Nat.card M = 15 ∨ Nat.card M = 20 ∨
      Nat.card M = 30 ∨ Nat.card M = 40 ∨ Nat.card M = 45 := by
    have hpos : 0 < Nat.card M := Nat.card_pos
    have hle : Nat.card M ≤ 59 := by omega
    interval_cases h : Nat.card M <;> omega
  have hmult : Nat.factorization (Nat.card M) 5 = 1 :=
    factorization_eq_one_of_dvd_not_sq (by decide) Nat.card_pos.ne' h5dvd h25ndvd
  have hn5_one : Nat.card (Sylow 5 M) = 1 := by
    rcases hMcases with h | h | h | h | h | h | h
    · exact sylow5_unique_of_index_small h5dvd h25ndvd (by omega)
    · exact sylow5_unique_of_index_small h5dvd h25ndvd (by omega)
    · exact sylow5_unique_of_index_small h5dvd h25ndvd (by omega)
    · exact sylow5_unique_of_index_small h5dvd h25ndvd (by omega)
    · exact sylow5_unique_of_card_30 h
    · exact sylow5_unique_of_index_small h5dvd h25ndvd (by omega)
    · exact sylow5_unique_of_index_small h5dvd h25ndvd (by omega)
  have : Subsingleton (Sylow 5 M) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  let QM : Sylow 5 M := Sylow.ofCard ((Q : Subgroup S).subgroupOf M) (by
    have hcardQ : Nat.card ((Q : Subgroup S).subgroupOf M) = Nat.card Q :=
      Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hQM x.2⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hcardQ, hQcard, hmult, pow_one])
  have hnorm : (QM : Subgroup M).Normal := QM.normal_of_subsingleton
  intro m hm
  rw [Subgroup.mem_normalizer_iff]
  intro q
  constructor
  · intro hq
    exact hnorm.conj_mem ⟨q, hQM hq⟩ hq ⟨m, hm⟩
  · intro hq
    have hconj : ((⟨m, hm⟩ : M)⁻¹ * ⟨m * q * m⁻¹, hQM hq⟩ * ((⟨m, hm⟩ : M)⁻¹)⁻¹ : M) ∈ (QM : Subgroup M) :=
      hnorm.conj_mem ⟨m * q * m⁻¹, hQM hq⟩ hq (⟨m, hm⟩ : M)⁻¹
    have hval : (((⟨m, hm⟩ : M)⁻¹ * ⟨m * q * m⁻¹, hQM hq⟩ * ((⟨m, hm⟩ : M)⁻¹)⁻¹ : M) : S) = q := by
      simp [mul_assoc]
    change (((⟨m, hm⟩ : M)⁻¹ * ⟨m * q * m⁻¹, hQM hq⟩ * ((⟨m, hm⟩ : M)⁻¹)⁻¹ : M) : S) ∈ (Q : Subgroup S) at hconj
    rwa [hval] at hconj

theorem solution_impl :
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro S _ _ _ _ hcard
  by_cases hex6 : ∃ M : Subgroup S, M.index = 6
  · obtain ⟨M, hidx⟩ := hex6
    exact two_gen_of_index_six hcard hidx
  · push Not at hex6
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow 5 S))
    have hQcard : Nat.card Q = 5 :=
      sylow_card_prime (by rw [hcard]; decide) (by rw [hcard]; decide) Q
    have hQne_bot : (Q : Subgroup S) ≠ ⊥ := fun h => by
      rw [h, Subgroup.card_bot] at hQcard; omega
    obtain ⟨u, huQ, hu1⟩ : ∃ u ∈ (Q : Subgroup S), u ≠ 1 := by
      by_contra h
      push Not at h
      exact hQne_bot ((Subgroup.eq_bot_iff_forall _).mpr h)
    have hQeq : Subgroup.closure ({u} : Set S) = (Q : Subgroup S) := by
      have hle : Subgroup.closure ({u} : Set S) ≤ (Q : Subgroup S) :=
        (Subgroup.closure_le (Q : Subgroup S)).mpr (Set.singleton_subset_iff.mpr huQ)
      have hd := Subgroup.card_dvd_of_le hle
      rw [hQcard] at hd
      rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd with h1 | h5
      · exfalso
        have hbot := (Subgroup.card_eq_one).mp h1
        have : u ∈ (⊥ : Subgroup S) := by rw [← hbot]; exact Subgroup.subset_closure (by simp)
        exact hu1 (Subgroup.mem_bot.mp this)
      · exact Subgroup.eq_of_le_of_card_ge hle (by rw [h5, hQcard])
    have hN_ne_top : Subgroup.normalizer ((Q : Subgroup S) : Set S) ≠ ⊤ := by
      intro htop
      have hnorm : (Q : Subgroup S).Normal := Subgroup.normalizer_eq_top_iff.mp htop
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hnorm with hbot | hQtop
      · exact hQne_bot hbot
      · rw [hQtop, Subgroup.card_top, hcard] at hQcard; omega
    obtain ⟨v, hv⟩ : ∃ v : S, v ∉ Subgroup.normalizer ((Q : Subgroup S) : Set S) := by
      by_contra h
      push Not at h
      exact hN_ne_top (eq_top_iff.mpr fun x _ => h x)
    refine ⟨u, v, ?_⟩
    by_contra hne
    let M := Subgroup.closure ({u, v} : Set S)
    have hidx6 : 6 ≤ M.index := index_ge_six hcard hne
    have hidx7 : 7 ≤ M.index := by
      have := hex6 M; omega
    have hMlt : Nat.card M < 60 := by
      have hm := M.card_mul_index
      rw [hcard] at hm
      nlinarith
    have hQM : (Q : Subgroup S) ≤ M := by
      rw [← hQeq]
      exact Subgroup.closure_mono (by simp)
    have hMN : M ≤ Subgroup.normalizer ((Q : Subgroup S) : Set S) :=
      le_normalizer_of_card_lt_60 hcard Q hQM hMlt
    exact hv (hMN (Subgroup.subset_closure (by simp)))

end Erdos1160Order360TwoGen

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H1_R1_H4_R1_H4_R1.H3 :=
  Erdos1160Order360TwoGen.solution_impl
