import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.P_HasseWeil_SplitCyclotomic

open Polynomial NumberField Ideal IsDedekindDomain
open scoped Classical

private lemma prod_one_sub_pow_eq_prime {L : Type*} [Field L] {l : ℕ} [Fact l.Prime]
    {ζ : L} (hζ : IsPrimitiveRoot ζ l) :
    ∏ k ∈ Finset.Ico 1 l, ((1 : L) - ζ ^ k) = (l : L) := by
  have hl : l.Prime := Fact.out
  have hpoly : (Polynomial.X ^ l - 1 : Polynomial L) =
      ∏ k ∈ Finset.range l, (Polynomial.X - Polynomial.C (ζ ^ k)) := by
    have hdeg : (∏ k ∈ Finset.range l, (Polynomial.X - Polynomial.C (ζ ^ k))).natDegree = l := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C _)]
      simp_rw [Polynomial.natDegree_X_sub_C]
      simp
    have hmon1 : (Polynomial.X ^ l - 1 : Polynomial L).Monic :=
      Polynomial.monic_X_pow_sub_C 1 hl.ne_zero
    have hmon2 : (∏ k ∈ Finset.range l, (Polynomial.X - Polynomial.C (ζ ^ k))).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C _)
    have hdvd : (∏ k ∈ Finset.range l, (Polynomial.X - Polynomial.C (ζ ^ k))) ∣
        (Polynomial.X ^ l - 1 : Polynomial L) := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro i hi j hj hij
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hij (hζ.injOn_pow hi hj h))))
      · intro k _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon2 hmon1 hdvd
      (by rw [hdeg, ← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C])
  have hgeom : (Polynomial.X ^ l - 1 : Polynomial L) =
      (Polynomial.X - 1) * ∑ k ∈ Finset.range l, Polynomial.X ^ k := by
    rw [mul_comm, geom_sum_mul]
  have hsplit : (∏ k ∈ Finset.range l, (Polynomial.X - Polynomial.C (ζ ^ k))) =
      (Polynomial.X - 1) * ∏ k ∈ Finset.Ico 1 l, (Polynomial.X - Polynomial.C (ζ ^ k)) := by
    have hrange : Finset.range l = insert 0 (Finset.Ico 1 l) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      have := hl.pos; omega
    rw [hrange, Finset.prod_insert (by simp), pow_zero, map_one]
  have hcancel : (∑ k ∈ Finset.range l, Polynomial.X ^ k : Polynomial L) =
      ∏ k ∈ Finset.Ico 1 l, (Polynomial.X - Polynomial.C (ζ ^ k)) := by
    have hne : (Polynomial.X - 1 : Polynomial L) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
    exact mul_left_cancel₀ hne (hgeom.symm.trans (hpoly.trans hsplit))
  have hev := congrArg (Polynomial.eval (1 : L)) hcancel
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C] at hev
  exact hev.symm

private lemma split_cyclotomic_rep
    (v : HeightOneSpectrum (𝓞 ℚ)) (l : ℕ) [Fact l.Prime]
    (hlv : (l : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ≠ 0)
    (D : Type) [Field D] [NumberField D] :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (_ : Algebra D L)
      (τ : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) (ZMod l))
      (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver v.asIdeal),
      (∀ i ∈ Q.inertia (L ≃ₐ[ℚ] L), (τ i).trace = 2 ∧ (τ i).det = 1) ∧
      ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q →
        ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
          (_ : Finite (𝓞 L ⧸ Q)),
        let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
        (τ g).trace = 1 + (q : ZMod l) ∧ (τ g).det = (q : ZMod l) := by
  have hl : l.Prime := Fact.out
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ D
  let P : Polynomial ℚ := minpoly ℚ α * Polynomial.cyclotomic l ℚ
  let L := P.SplittingField
  have hP_ne : P ≠ 0 := mul_ne_zero
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral α))
    (Polynomial.cyclotomic_ne_zero l ℚ)
  have hfinL : FiniteDimensional ℚ L := inferInstance
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := hfinL }
  have : IsGalois ℚ L := by
    have : Normal ℚ L := Polynomial.SplittingField.instNormal P
    exact IsGalois.mk
  have hsplitsP : (P.map (algebraMap ℚ L)).Splits :=
    Polynomial.SplittingField.splits P
  have hPmap_ne : P.map (algebraMap ℚ L) ≠ 0 := by
    simpa [Polynomial.map_eq_zero_iff (algebraMap ℚ L).injective] using hP_ne
  have hsplits_min : ((minpoly ℚ α).map (algebraMap ℚ L)).Splits :=
    Polynomial.Splits.of_dvd hsplitsP hPmap_ne
      (Polynomial.map_dvd (algebraMap ℚ L) (dvd_mul_right _ _))
  have hsplits_cyc : ((Polynomial.cyclotomic l ℚ).map (algebraMap ℚ L)).Splits :=
    Polynomial.Splits.of_dvd hsplitsP hPmap_ne
      (Polynomial.map_dvd (algebraMap ℚ L) (dvd_mul_left _ _))
  -- Embed D into L via the primitive element α
  have hdeg_min : 0 < ((minpoly ℚ α).map (algebraMap ℚ L)).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ L).injective]
    exact minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α)
  obtain ⟨β, hβ⟩ := Polynomial.Splits.exists_eval_eq_zero hsplits_min (by
    intro h0
    have : ((minpoly ℚ α).map (algebraMap ℚ L)).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega)
  have hβ_aeval : Polynomial.aeval β (minpoly ℚ α) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact hβ
  let eD : IntermediateField.adjoin ℚ ({α} : Set D) ≃ₐ[ℚ] D :=
    (IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv
  let embD : D →ₐ[ℚ] L :=
    ((AdjoinRoot.liftAlgHom (minpoly ℚ α) (Algebra.ofId ℚ L) β hβ_aeval).comp
      (IntermediateField.adjoinRootEquivAdjoin ℚ (Algebra.IsIntegral.isIntegral α)).symm.toAlgHom).comp
      eD.symm.toAlgHom
  let algDL : Algebra D L := embD.toRingHom.toAlgebra
  -- Extract a primitive l-th root of unity ζ ∈ L
  have hdeg_cyc : 0 < ((Polynomial.cyclotomic l ℚ).map (algebraMap ℚ L)).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ L).injective,
      Polynomial.natDegree_cyclotomic]
    exact Nat.totient_pos.mpr hl.pos
  obtain ⟨ζ, hζ_root⟩ := Polynomial.Splits.exists_eval_eq_zero hsplits_cyc (by
    intro h0
    have : ((Polynomial.cyclotomic l ℚ).map (algebraMap ℚ L)).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega)
  have hζ_cyc : Polynomial.IsRoot (Polynomial.cyclotomic l L) ζ := by
    rwa [Polynomial.map_cyclotomic] at hζ_root
  have hζ : IsPrimitiveRoot ζ l :=
    (Polynomial.isRoot_cyclotomic_iff).mp hζ_cyc
  have hζ_int : IsIntegral ℤ ζ := by
    refine ⟨Polynomial.X ^ l - 1, Polynomial.monic_X_pow_sub_C 1 hl.ne_zero, ?_⟩
    simp [hζ.pow_eq_one]
  let ζO : 𝓞 L := ⟨ζ, hζ_int⟩
  have hζO_pow : ζO ^ l = 1 := Subtype.ext hζ.pow_eq_one
  -- Cyclotomic character χ : Gal(L/ℚ) →* (ZMod l)ˣ
  have hgal_pow : ∀ σ : L ≃ₐ[ℚ] L, ∃ k : (ZMod l)ˣ, σ ζ = ζ ^ (k : ZMod l).val := by
    intro σ
    have hpow : (σ ζ) ^ l = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
    obtain ⟨m, hm_lt, hm_eq⟩ := hζ.eq_pow_of_pow_eq_one hpow
    have hm_ne : m ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hm_eq
      have h1 : σ ζ = σ 1 := hm_eq.symm.trans (map_one σ).symm
      exact hζ.ne_one hl.one_lt (σ.injective h1)
    have hzm_ne : (m : ZMod l) ≠ 0 := by
      intro h0
      have hdvd : l ∣ m := (ZMod.natCast_eq_zero_iff m l).mp h0
      have hle : l ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm_ne) hdvd
      omega
    refine ⟨Units.mk0 (m : ZMod l) hzm_ne, ?_⟩
    have hval : (m : ZMod l).val = m := ZMod.val_natCast_of_lt hm_lt
    simpa [hval] using hm_eq.symm
  let χf : (L ≃ₐ[ℚ] L) → (ZMod l)ˣ := fun σ => Classical.choose (hgal_pow σ)
  have hχf : ∀ σ : L ≃ₐ[ℚ] L, σ ζ = ζ ^ (χf σ : ZMod l).val :=
    fun σ => Classical.choose_spec (hgal_pow σ)
  have hpow_zmod : ∀ (a b : ZMod l), ζ ^ a.val = ζ ^ b.val → a = b := by
    intro a b hab
    have hlt1 : a.val < l := ZMod.val_lt a
    have hlt2 : b.val < l := ZMod.val_lt b
    have hveq : a.val = b.val := hζ.injOn_pow (Finset.mem_range.mpr hlt1) (Finset.mem_range.mpr hlt2) hab
    exact ZMod.val_injective l hveq
  have hpow_add_zmod : ∀ (a b : ZMod l), ζ ^ (a * b).val = (ζ ^ a.val) ^ b.val := by
    intro a b
    rw [← pow_mul]
    have hmod : (a * b).val = (a.val * b.val) % l := by
      rw [← ZMod.val_natCast (n := l) (a.val * b.val)]
      simp
    rw [hmod]
    have hdiv : a.val * b.val = l * (a.val * b.val / l) + (a.val * b.val) % l :=
      (Nat.div_add_mod _ _).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  let χ : (L ≃ₐ[ℚ] L) →* (ZMod l)ˣ :=
    { toFun := χf
      map_one' := by
        apply Units.ext
        apply hpow_zmod
        have h1 := hχf 1
        simp only [AlgEquiv.one_apply, Units.val_one] at h1 ⊢
        have hval1 : (1 : ZMod l).val = 1 := ZMod.val_one l
        rw [hval1, pow_one]
        exact h1.symm
      map_mul' := fun σ₁ σ₂ => by
        apply Units.ext
        apply hpow_zmod
        have h12 := hχf (σ₁ * σ₂)
        rw [AlgEquiv.mul_apply, hχf σ₂, map_pow, hχf σ₁, ← pow_mul] at h12
        rw [Units.val_mul, hpow_add_zmod, ← pow_mul]
        exact h12.symm }
  let τ : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) (ZMod l) :=
    { toFun := fun σ => !![1, 0; 0, (χ σ : ZMod l)]
      map_one' := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      map_mul' := fun σ₁ σ₂ => by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] }
  -- Key lemma: if l ∉ Q then ζO^a ≡ ζO^b (mod Q) implies a = b
  have hsep : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime], ((l : ℤ) : 𝓞 L) ∉ Q →
      ∀ (a b : ZMod l), ζO ^ a.val - ζO ^ b.val ∈ Q → a = b := by
    intro Q hQp hlQ a b hmem
    by_contra hne
    let c : ZMod l := a - b
    have hc_ne : c ≠ 0 := sub_ne_zero.mpr hne
    have hc_pos : 0 < c.val := Nat.pos_of_ne_zero (fun h0 => hc_ne (by
      rw [← ZMod.natCast_zmod_val c, h0]; simp))
    have hc_lt : c.val < l := ZMod.val_lt c
    have hprod : ∏ k ∈ Finset.Ico 1 l, ((1 : 𝓞 L) - ζO ^ k) = ((l : ℤ) : 𝓞 L) := by
      apply Subtype.ext
      change algebraMap (𝓞 L) L (∏ k ∈ Finset.Ico 1 l, ((1 : 𝓞 L) - ζO ^ k)) =
        algebraMap (𝓞 L) L ((l : ℤ) : 𝓞 L)
      simp only [map_prod, map_sub, map_one, map_pow, Int.cast_natCast]
      exact prod_one_sub_pow_eq_prime hζ
    have hfactor : ζO ^ a.val - ζO ^ b.val = -(ζO ^ b.val * (1 - ζO ^ c.val)) := by
      apply Subtype.ext
      change algebraMap (𝓞 L) L (ζO ^ a.val - ζO ^ b.val) =
        algebraMap (𝓞 L) L (-(ζO ^ b.val * (1 - ζO ^ c.val)))
      simp only [map_sub, map_neg, map_mul, map_pow, map_one]
      change ζ ^ a.val - ζ ^ b.val = -(ζ ^ b.val * (1 - ζ ^ c.val))
      have hbc : ζ ^ b.val * ζ ^ c.val = ζ ^ a.val := by
        rw [← pow_add]
        have hmod : (b + c).val = (b.val + c.val) % l := by
          rw [← ZMod.val_natCast (n := l) (b.val + c.val)]
          simp
        have hba : b + c = a := add_sub_cancel b a
        rw [← hba, hmod]
        have hdiv : b.val + c.val = l * ((b.val + c.val) / l) + (b.val + c.val) % l :=
          (Nat.div_add_mod _ _).symm
        conv_lhs => rw [hdiv, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
      linear_combination -hbc
    rw [hfactor] at hmem
    have hmul_mem : ζO ^ b.val * (1 - ζO ^ c.val) ∈ Q := neg_mem_iff.mp hmem
    have h1sub : (1 : 𝓞 L) - ζO ^ c.val ∈ Q := by
      rcases hQp.mem_or_mem hmul_mem with hzb | h1c
      · exfalso
        have h1mem : (1 : 𝓞 L) ∈ Q := by
          have : (ζO ^ b.val) ^ l = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζO_pow, one_pow]
          rw [← this]
          exact Ideal.pow_mem_of_mem Q hzb l hl.pos
        exact hQp.ne_top (Ideal.eq_top_of_isUnit_mem Q h1mem isUnit_one)
      · exact h1c
    have hcmem : c.val ∈ Finset.Ico 1 l := Finset.mem_Ico.mpr ⟨hc_pos, hc_lt⟩
    have hl_mem : ((l : ℤ) : 𝓞 L) ∈ Q := by
      rw [← hprod, ← Finset.mul_prod_erase _ _ hcmem]
      exact Q.mul_mem_right _ h1sub
    exact hlQ hl_mem
  -- Pick a prime Q of 𝓞 L lying over v.asIdeal
  have hv_prime : v.asIdeal.IsPrime := v.isPrime
  have hinj_QL : Function.Injective (algebraMap (𝓞 ℚ) (𝓞 L)) := by
    intro x y hxy
    have := congrArg (algebraMap (𝓞 L) L) hxy
    simpa [← IsScalarTower.algebraMap_apply] using this
  have hint_QL : Algebra.IsIntegral (𝓞 ℚ) (𝓞 L) :=
    ⟨fun x => IsIntegral.tower_top (R := ℤ) (A := 𝓞 ℚ) (Algebra.IsIntegral.isIntegral x)⟩
  obtain ⟨Qv, _, hQv_prime, hQv_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral v.asIdeal (⊥ : Ideal (𝓞 L))
      (by simp [Ideal.comap_bot_of_injective _ hinj_QL])
  have : Qv.IsPrime := hQv_prime
  have hQv_lies : Qv.LiesOver v.asIdeal := ⟨hQv_over.symm⟩
  -- Show (l : 𝓞 L) ∉ Qv from hlv
  have hl_not_Qv : ((l : ℤ) : 𝓞 L) ∉ Qv := by
    intro hlQv
    have hl_v : (l : 𝓞 ℚ) ∈ v.asIdeal := by
      have hcast : ((l : ℤ) : 𝓞 L) = algebraMap (𝓞 ℚ) (𝓞 L) (l : 𝓞 ℚ) := by simp
      rw [hcast, ← Ideal.mem_comap, hQv_over] at hlQv
      exact hlQv
    have hlt : v.intValuation (l : 𝓞 ℚ) < 1 :=
      (HeightOneSpectrum.intValuation_lt_one_iff_mem v (l : 𝓞 ℚ)).mpr hl_v
    have hval_lt : Valued.v ((l : v.adicCompletionIntegers ℚ).1) < 1 := by
      have h1 : ((l : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
          algebraMap (𝓞 ℚ) (v.adicCompletion ℚ) (l : 𝓞 ℚ) := by simp
      have h2 := HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := ℚ) v (l : 𝓞 ℚ)
      have h3 : Valued.v (algebraMap (𝓞 ℚ) (v.adicCompletion ℚ) (l : 𝓞 ℚ)) = v.intValuation (l : 𝓞 ℚ) := by
        calc Valued.v (algebraMap (𝓞 ℚ) (v.adicCompletion ℚ) (l : 𝓞 ℚ))
            = v.valuation ℚ (algebraMap (𝓞 ℚ) ℚ (l : 𝓞 ℚ)) := h2
          _ = v.intValuation (l : 𝓞 ℚ) := HeightOneSpectrum.valuation_of_algebraMap v (l : 𝓞 ℚ)
      rw [h1, h3]
      exact hlt
    have hnot_unit : ¬ IsUnit (l : v.adicCompletionIntegers ℚ) := by
      rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
      exact ne_of_lt hval_lt
    have hmem_m : (l : v.adicCompletionIntegers ℚ) ∈
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnot_unit
    have hzero : (l : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = 0 := by
      have hres := (IsLocalRing.residue_eq_zero_iff _).mpr hmem_m
      simpa using hres
    exact hlv hzero
  refine ⟨L, inferInstance, inferInstance, inferInstance, algDL, τ, Qv, hQv_prime, hQv_lies, ?_, ?_⟩
  · intro i hi
    have hmem : i • ζO - ζO ∈ Qv := (AddSubgroup.mem_inertia.mp hi) ζO
    have hsmul : i • ζO = ζO ^ (χ i : ZMod l).val := by
      apply Subtype.ext
      exact hχf i
    have h1val : (1 : ZMod l).val = 1 := ZMod.val_one l
    have hmem' : ζO ^ (χ i : ZMod l).val - ζO ^ (1 : ZMod l).val ∈ Qv := by
      rw [h1val, pow_one, ← hsmul]
      exact hmem
    have hχ1 : (χ i : ZMod l) = 1 := hsep Qv hl_not_Qv (χ i : ZMod l) 1 hmem'
    constructor
    · simp [τ, hχ1, Matrix.trace, Fin.sum_univ_two]; ring
    · simp [τ, hχ1, Matrix.det_fin_two]
  · refine ⟨l, ?_⟩
    intro q hq hgt Q hQp hQL hfin
    have : Q.IsPrime := hQp
    have : Q.LiesOver (Ideal.span {(q : ℤ)}) := hQL
    have : Finite (𝓞 L ⧸ Q) := hfin
    have : NeZero q := ⟨hq.ne_zero⟩
    have hl_not_Q : ((l : ℤ) : 𝓞 L) ∉ Q := by
      intro hlQ
      have hl_under : (l : ℤ) ∈ Ideal.span {(q : ℤ)} := by
        rw [hQL.over]
        exact hlQ
      have hqdvd : (q : ℤ) ∣ (l : ℤ) := Ideal.mem_span_singleton.mp hl_under
      have hqn : q ∣ l := Int.ofNat_dvd.mp hqdvd
      have hle : q ≤ l := Nat.le_of_dvd hl.pos hqn
      omega
    let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
    have hfrob : IsArithFrobAt ℤ g Q := IsArithFrobAt.arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
    have hcard_q : Nat.card (ℤ ⧸ Q.under ℤ) = q := by
      rw [← hQL.over]
      have e : (ℤ ⧸ Ideal.span {(q : ℤ)}) ≃+* ZMod q := Int.quotientSpanNatEquivZMod q
      rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
    have hmem_frob : g • ζO - ζO ^ q ∈ Q := by
      have h := hfrob ζO
      rw [hcard_q] at h
      exact h
    have hsmul : g • ζO = ζO ^ (χ g : ZMod l).val := by
      apply Subtype.ext
      exact hχf g
    have hpow_q : ζO ^ q = ζO ^ (q : ZMod l).val := by
      have hmod : (q : ZMod l).val = q % l := ZMod.val_natCast (n := l) q
      rw [hmod]
      have hdiv : q = l * (q / l) + q % l := (Nat.div_add_mod q l).symm
      conv_lhs => rw [hdiv, pow_add, pow_mul, hζO_pow, one_pow, one_mul]
    rw [hsmul, hpow_q] at hmem_frob
    have hχq : (χ g : ZMod l) = (q : ZMod l) := hsep Q hl_not_Q (χ g : ZMod l) (q : ZMod l) hmem_frob
    constructor
    · simp only [τ, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace, Matrix.diag_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one]
      congr 1
    · simp only [τ, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.det_fin_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_zero, sub_zero]
      exact hχq

end OMA.P_HasseWeil_SplitCyclotomic

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 :=
  OMA.P_HasseWeil_SplitCyclotomic.split_cyclotomic_rep
