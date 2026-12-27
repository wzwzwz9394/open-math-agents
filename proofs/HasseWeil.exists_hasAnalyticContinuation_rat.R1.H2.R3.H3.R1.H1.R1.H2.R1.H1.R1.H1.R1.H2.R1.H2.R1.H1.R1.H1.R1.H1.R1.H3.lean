import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3
-- Credit: @benfavre

open NumberField Ideal

namespace OMA.P_HasseWeil_Euler

private lemma finsum_set_eq_finset {α : Type*} (s : Set α) (hs : s.Finite) (f : α → ℂ) :
    (∑ᶠ x ∈ s, f x) = ∑ x ∈ hs.toFinset, f x := by
  rw [finsum_mem_eq_finite_toFinset_sum f hs]

private lemma absNorm_span_natCast {K : Type} [Field K] [NumberField K] (hdeg : Module.finrank ℚ K = 2)
    (p : ℕ) :
    absNorm (span {(p : 𝓞 K)}) = p ^ 2 := by
  rw [Ideal.absNorm_span_singleton]
  have hp_eq : (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) := by simp
  rw [hp_eq, Algebra.norm_algebraMap, RingOfIntegers.rank K, hdeg]
  norm_cast

private lemma isPrime_of_absNorm_prime {K : Type} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} {p : ℕ} (hp : p.Prime) (hI : absNorm I = p) :
    I.IsPrime := by
  have hne_top : I ≠ ⊤ := fun h => hp.ne_one (hI.symm.trans (by rw [h, Ideal.absNorm_top]))
  have hne_bot : I ≠ ⊥ := fun h => hp.ne_zero (hI.symm.trans (by rw [h, Ideal.absNorm_bot]))
  have hirr : Irreducible I := by
    refine ⟨?_, ?_⟩
    · intro hu
      exact hne_top (Ideal.isUnit_iff.mp hu)
    · intro A B hAB
      have hmul : absNorm A * absNorm B = p := by
        rw [← map_mul, ← hAB, hI]
      rcases (Nat.dvd_prime hp).mp ⟨absNorm B, hmul.symm⟩ with h1 | hp'
      · left
        exact Ideal.isUnit_iff.mpr (Ideal.absNorm_eq_one_iff.mp h1)
      · right
        have hB1 : absNorm B = 1 := by
          rw [hp'] at hmul
          exact Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using hmul)
        exact Ideal.isUnit_iff.mpr (Ideal.absNorm_eq_one_iff.mp hB1)
  have hprime : Prime I := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  exact Ideal.isPrime_of_prime hprime

private lemma prime_dvd_span_of_dvd_absNorm {K : Type} [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥) {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ absNorm P) :
    P ∣ span {(p : 𝓞 K)} := by
  have hmax : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP0 hP
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  have hcard : Nat.card (𝓞 K ⧸ P) = absNorm P := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hfin : Finite (𝓞 K ⧸ P) := inferInstance
  let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite (𝓞 K ⧸ P)
  have : Fact p.Prime := ⟨hp⟩
  have hp_card : p ∣ Fintype.card (𝓞 K ⧸ P) := by
    rwa [← Nat.card_eq_fintype_card, hcard]
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hp_card
  have hx0 : x ≠ 0 := fun h0 => by
    rw [h0, addOrderOf_zero] at hx
    exact hp.ne_one hx.symm
  have hpx : (p : 𝓞 K ⧸ P) * x = 0 := by
    rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
  have hp0 : (p : 𝓞 K ⧸ P) = 0 := (mul_eq_zero.mp hpx).resolve_right hx0
  have hp_mem : (p : 𝓞 K) ∈ P := by
    have : Ideal.Quotient.mk P (p : 𝓞 K) = 0 := by simpa using hp0
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact hp_mem

private lemma exists_prime_dvd_of_dvd_absNorm {K : Type} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} (hI0 : I ≠ ⊥) {p : ℕ} (hp : p.Prime) (hdvd : p ∣ absNorm I) :
    ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P ≠ ⊥ ∧ P ∣ I ∧ P ∣ span {(p : 𝓞 K)} := by
  have hprod : (UniqueFactorizationMonoid.normalizedFactors I).prod = I := by
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hI0
    have hu1 : (u : Ideal (𝓞 K)) = 1 := by
      rw [Ideal.one_eq_top]
      exact Ideal.isUnit_iff.mp u.isUnit
    rw [hu1, mul_one] at hu
    exact hu
  have hnorm_prod :
      ((UniqueFactorizationMonoid.normalizedFactors I).map (absNorm : Ideal (𝓞 K) → ℕ)).prod =
        absNorm I := by
    calc ((UniqueFactorizationMonoid.normalizedFactors I).map (absNorm : Ideal (𝓞 K) → ℕ)).prod
        = absNorm (UniqueFactorizationMonoid.normalizedFactors I).prod :=
            (map_multiset_prod (absNorm : Ideal (𝓞 K) →*₀ ℕ) _).symm
      _ = absNorm I := by rw [hprod]
  rw [← hnorm_prod] at hdvd
  have hex : ∀ s : Multiset ℕ, p ∣ s.prod → ∃ m ∈ s, p ∣ m := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro h
      simp only [Multiset.prod_zero] at h
      exact absurd h (by intro h1; exact hp.ne_one (Nat.dvd_one.mp h1))
    | cons a t ih =>
      intro h
      rw [Multiset.prod_cons] at h
      rcases hp.dvd_mul.mp h with ha | ht
      · exact ⟨a, Multiset.mem_cons_self a t, ha⟩
      · obtain ⟨m, hm, hpm⟩ := ih ht
        exact ⟨m, Multiset.mem_cons_of_mem hm, hpm⟩
  obtain ⟨m, hm_mem, hpm⟩ := hex _ hdvd
  rw [Multiset.mem_map] at hm_mem
  obtain ⟨P, hP_mem, rfl⟩ := hm_mem
  have hP_prime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP_mem
  have hP_isPrime : P.IsPrime := Ideal.isPrime_of_prime hP_prime
  have hP0 : P ≠ ⊥ := hP_prime.ne_zero
  have hPI : P ∣ I := by
    rw [← hprod]
    exact Multiset.dvd_prod hP_mem
  exact ⟨P, hP_isPrime, hP0, hPI, prime_dvd_span_of_dvd_absNorm hP_isPrime hP0 hp hpm⟩

private lemma mul_left_inj_ideal {K : Type} [Field K] [NumberField K]
    {A : Ideal (𝓞 K)} (hA : A ≠ ⊥) : Function.Injective (fun J : Ideal (𝓞 K) => A * J) := by
  intro J₁ J₂ h
  exact mul_left_cancel₀ hA h

end OMA.P_HasseWeil_Euler

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro K _ _ hdeg ψ
  dsimp only
  let a : ℕ → ℂ := fun n => ∑ᶠ I ∈ {J : Ideal (𝓞 K) | absNorm J = n}, ψ I
  have ha_eq : ∀ n : ℕ, a n = ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, ψ I :=
    fun n => OMA.P_HasseWeil_Euler.finsum_set_eq_finset _ (Ideal.finite_setOfPred_absNorm_eq n) ψ
  have ha1 : a 1 = 1 := by
    rw [ha_eq 1]
    have hs : (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) 1).toFinset = {⊤} := by
      ext J
      simp [Ideal.absNorm_eq_one_iff]
    rw [hs, Finset.sum_singleton, ← Ideal.one_eq_top]
    exact map_one ψ
  have ha0 : a 0 = ψ ⊥ := by
    rw [ha_eq 0]
    have hs : (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) 0).toFinset = {⊥} := by
      ext J
      simp [Ideal.absNorm_eq_zero_iff]
    rw [hs, Finset.sum_singleton]
  refine ⟨ha1, ?_⟩
  intro p hp d hcase n
  change a (p * n) + d * (if p ∣ n then a (n / p) else 0) = a p * a n
  let D : Ideal (𝓞 K) := span {(p : 𝓞 K)}
  have hD_norm : absNorm D = p ^ 2 := OMA.P_HasseWeil_Euler.absNorm_span_natCast hdeg p
  have hD0 : D ≠ ⊥ := by
    intro h0
    have : p ^ 2 = 0 := by rw [← hD_norm, h0, Ideal.absNorm_bot]
    exact pow_ne_zero 2 hp.ne_zero this
  have hψbot : ∀ X : Ideal (𝓞 K), ψ ⊥ * ψ X = ψ ⊥ := fun X => by
    rw [← map_mul, bot_mul]
  rcases hcase with ⟨hDprime, hψD⟩ | ⟨hψD, A, B, hAB_ne, hAnorm, hBnorm, hAB_eq⟩
  · -- Case 1: D = span {p} is prime, ψ D = -d
    change ψ D = -d at hψD
    have hDmax : D.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hD0 hDprime
    have hSp_empty : (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) p).toFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro J hJ
      rw [Set.Finite.mem_toFinset] at hJ
      change absNorm J = p at hJ
      have hJprime : J.IsPrime := OMA.P_HasseWeil_Euler.isPrime_of_absNorm_prime hp hJ
      have hJ0 : J ≠ ⊥ := fun h0 => hp.ne_zero (hJ.symm.trans (by rw [h0, Ideal.absNorm_bot]))
      have hJD : J ∣ D := OMA.P_HasseWeil_Euler.prime_dvd_span_of_dvd_absNorm hJprime hJ0 hp (hJ ▸ dvd_refl p)
      have hJeqD : J = D := (hDmax.eq_of_le hJprime.ne_top (Ideal.dvd_iff_le.mp hJD)).symm
      have hp2 : p = p ^ 2 := by
        calc p = absNorm J := hJ.symm
          _ = absNorm D := by rw [hJeqD]
          _ = p ^ 2 := hD_norm
      have h2 := hp.two_le
      nlinarith
    have hap : a p = 0 := by rw [ha_eq p, hSp_empty, Finset.sum_empty]
    rw [hap, zero_mul]
    by_cases hn0 : n = 0
    · subst hn0
      simp only [mul_zero, dvd_zero, ↓reduceIte, Nat.zero_div, ha0]
      have hbotD := hψbot D
      rw [hψD] at hbotD
      linear_combination -hbotD
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      by_cases hpn : p ∣ n
      · rw [if_pos hpn, ha_eq (p * n), ha_eq (n / p)]
        have hsum :
            ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) (p * n)).toFinset, ψ I =
              ψ D * ∑ J ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) (n / p)).toFinset, ψ J := by
          rw [Finset.mul_sum]
          symm
          refine Finset.sum_nbij (fun J => D * J) ?_ ?_ ?_ ?_
          · intro J hJ
            rw [Set.Finite.mem_toFinset] at hJ ⊢
            change absNorm (D * J) = p * n
            change absNorm J = n / p at hJ
            rw [map_mul, hD_norm, hJ, pow_two, mul_assoc, Nat.mul_div_cancel' hpn]
          · intro J₁ _ J₂ _ h
            exact OMA.P_HasseWeil_Euler.mul_left_inj_ideal hD0 h
          · intro I hI
            rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hI
            change absNorm I = p * n at hI
            have hI0 : I ≠ ⊥ := fun h0 =>
              mul_ne_zero hp.ne_zero hn0 (hI.symm.trans (by rw [h0, Ideal.absNorm_bot]))
            obtain ⟨P, hPprime, _, hPI, hPD⟩ :=
              OMA.P_HasseWeil_Euler.exists_prime_dvd_of_dvd_absNorm hI0 hp (hI ▸ dvd_mul_right p n)
            have hPeqD : P = D := (hDmax.eq_of_le hPprime.ne_top (Ideal.dvd_iff_le.mp hPD)).symm
            rw [hPeqD] at hPI
            obtain ⟨J, hJeq⟩ := hPI
            refine ⟨J, ?_, hJeq.symm⟩
            rw [Finset.mem_coe, Set.Finite.mem_toFinset]
            change absNorm J = n / p
            have hnormJ : p ^ 2 * absNorm J = p * n := by
              rw [← hD_norm, ← map_mul, ← hJeq, hI]
            have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpn
            have hp2 : p * (p * absNorm J) = p * (p * (n / p)) := by
              calc p * (p * absNorm J) = p ^ 2 * absNorm J := by ring
                _ = p * n := hnormJ
                _ = p * (p * (n / p)) := by rw [hmul]
            exact Nat.eq_of_mul_eq_mul_left hp.pos (Nat.eq_of_mul_eq_mul_left hp.pos hp2)
          · intro J _
            exact (map_mul ψ D J).symm
        rw [hsum, hψD]
        ring
      · rw [if_neg hpn, mul_zero, add_zero, ha_eq (p * n)]
        have hempty : (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) (p * n)).toFinset = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro I hI
          rw [Set.Finite.mem_toFinset] at hI
          change absNorm I = p * n at hI
          have hI0 : I ≠ ⊥ := fun h0 =>
            mul_ne_zero hp.ne_zero hn0 (hI.symm.trans (by rw [h0, Ideal.absNorm_bot]))
          obtain ⟨P, hPprime, _, hPI, hPD⟩ :=
            OMA.P_HasseWeil_Euler.exists_prime_dvd_of_dvd_absNorm hI0 hp (hI ▸ dvd_mul_right p n)
          have hPeqD : P = D := (hDmax.eq_of_le hPprime.ne_top (Ideal.dvd_iff_le.mp hPD)).symm
          rw [hPeqD] at hPI
          obtain ⟨J, hJeq⟩ := hPI
          have hnormJ : p * (p * absNorm J) = p * n := by
            calc p * (p * absNorm J) = p ^ 2 * absNorm J := by ring
              _ = absNorm D * absNorm J := by rw [hD_norm]
              _ = absNorm (D * J) := (map_mul absNorm D J).symm
              _ = absNorm I := by rw [← hJeq]
              _ = p * n := hI
          exact hpn ⟨absNorm J, (Nat.eq_of_mul_eq_mul_left hp.pos hnormJ).symm⟩
        rw [hempty, Finset.sum_empty]
  · -- Case 2: D = A * B with A ≠ B, absNorm A = p, absNorm B = p, ψ D = d
    change ψ D = d at hψD
    change A * B = D at hAB_eq
    have hAprime : A.IsPrime := OMA.P_HasseWeil_Euler.isPrime_of_absNorm_prime hp hAnorm
    have hBprime : B.IsPrime := OMA.P_HasseWeil_Euler.isPrime_of_absNorm_prime hp hBnorm
    have hA0 : A ≠ ⊥ := fun h0 => hp.ne_zero (hAnorm.symm.trans (by rw [h0, Ideal.absNorm_bot]))
    have hB0 : B ≠ ⊥ := fun h0 => hp.ne_zero (hBnorm.symm.trans (by rw [h0, Ideal.absNorm_bot]))
    have hAmax : A.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hA0 hAprime
    have hBmax : B.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hB0 hBprime
    have hP_or : ∀ P : Ideal (𝓞 K), P.IsPrime → P ∣ D → P = A ∨ P = B := by
      intro P hP hPD
      have hAB_le : A * B ≤ P := hAB_eq.symm ▸ Ideal.dvd_iff_le.mp hPD
      rcases hP.mul_le.mp hAB_le with hAP | hBP
      · left; exact (hAmax.eq_of_le hP.ne_top hAP).symm
      · right; exact (hBmax.eq_of_le hP.ne_top hBP).symm
    have hSp : (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) p).toFinset = {A, B} := by
      ext J
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hJ
        have hJprime : J.IsPrime := OMA.P_HasseWeil_Euler.isPrime_of_absNorm_prime hp hJ
        have hJ0 : J ≠ ⊥ := fun h0 => hp.ne_zero (hJ.symm.trans (by rw [h0, Ideal.absNorm_bot]))
        exact hP_or J hJprime
          (OMA.P_HasseWeil_Euler.prime_dvd_span_of_dvd_absNorm hJprime hJ0 hp (hJ ▸ dvd_refl p))
      · rintro (rfl | rfl)
        · exact hAnorm
        · exact hBnorm
    have hap : a p = ψ A + ψ B := by
      rw [ha_eq p, hSp, Finset.sum_pair hAB_ne]
    rw [hap]
    by_cases hn0 : n = 0
    · subst hn0
      simp only [mul_zero, dvd_zero, ↓reduceIte, Nat.zero_div, ha0]
      have h1 := hψbot A
      have h2 := hψbot B
      have h3 := hψbot D
      rw [hψD] at h3
      linear_combination h3 - h1 - h2
    · have hcopAB : IsCoprime A B := Ideal.isCoprime_iff_sup_eq.mpr (hAmax.coprime_of_ne hBmax hAB_ne)
      let Sn := (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset
      let Spn := (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) (p * n)).toFinset
      let SA := Sn.image (fun J => A * J)
      let SB := Sn.image (fun J => B * J)
      have hsumA : ∑ I ∈ SA, ψ I = ψ A * a n := by
        rw [ha_eq n, Finset.mul_sum, Finset.sum_image (fun x _ y _ h => OMA.P_HasseWeil_Euler.mul_left_inj_ideal hA0 h)]
        refine Finset.sum_congr rfl fun J _ => map_mul ψ A J
      have hsumB : ∑ I ∈ SB, ψ I = ψ B * a n := by
        rw [ha_eq n, Finset.mul_sum, Finset.sum_image (fun x _ y _ h => OMA.P_HasseWeil_Euler.mul_left_inj_ideal hB0 h)]
        refine Finset.sum_congr rfl fun J _ => map_mul ψ B J
      have hunion : SA ∪ SB = Spn := by
        ext I
        simp only [Finset.mem_union, SA, SB, Finset.mem_image, Sn, Spn, Set.Finite.mem_toFinset,
          Set.mem_ofPred_eq]
        constructor
        · rintro (⟨J, hJ, rfl⟩ | ⟨J, hJ, rfl⟩)
          · rw [map_mul, hAnorm, hJ]
          · rw [map_mul, hBnorm, hJ]
        · intro hI
          have hI0 : I ≠ ⊥ := fun h0 =>
            mul_ne_zero hp.ne_zero hn0 (hI.symm.trans (by rw [h0, Ideal.absNorm_bot]))
          obtain ⟨P, hPprime, _, hPI, hPD⟩ :=
            OMA.P_HasseWeil_Euler.exists_prime_dvd_of_dvd_absNorm hI0 hp (hI ▸ dvd_mul_right p n)
          rcases hP_or P hPprime hPD with hPA | hPB
          · rw [hPA] at hPI
            obtain ⟨J, hJeq⟩ := hPI
            left
            refine ⟨J, ?_, hJeq.symm⟩
            have hnormJ : p * absNorm J = p * n := by
              calc p * absNorm J = absNorm A * absNorm J := by rw [hAnorm]
                _ = absNorm (A * J) := (map_mul absNorm A J).symm
                _ = absNorm I := by rw [← hJeq]
                _ = p * n := hI
            exact Nat.eq_of_mul_eq_mul_left hp.pos hnormJ
          · rw [hPB] at hPI
            obtain ⟨J, hJeq⟩ := hPI
            right
            refine ⟨J, ?_, hJeq.symm⟩
            have hnormJ : p * absNorm J = p * n := by
              calc p * absNorm J = absNorm B * absNorm J := by rw [hBnorm]
                _ = absNorm (B * J) := (map_mul absNorm B J).symm
                _ = absNorm I := by rw [← hJeq]
                _ = p * n := hI
            exact Nat.eq_of_mul_eq_mul_left hp.pos hnormJ
      have hinter_sum : ∑ I ∈ SA ∩ SB, ψ I = d * (if p ∣ n then a (n / p) else 0) := by
        by_cases hpn : p ∣ n
        · rw [if_pos hpn, ha_eq (n / p), ← hψD, Finset.mul_sum]
          symm
          refine Finset.sum_nbij (fun J => D * J) ?_ ?_ ?_ ?_
          · intro J hJ
            rw [Set.Finite.mem_toFinset] at hJ
            change absNorm J = n / p at hJ
            rw [Finset.mem_inter]
            constructor
            · rw [Finset.mem_image]
              refine ⟨B * J, ?_, ?_⟩
              · rw [Set.Finite.mem_toFinset]
                change absNorm (B * J) = n
                rw [map_mul, hBnorm, hJ, Nat.mul_div_cancel' hpn]
              · rw [← mul_assoc, hAB_eq]
            · rw [Finset.mem_image]
              refine ⟨A * J, ?_, ?_⟩
              · rw [Set.Finite.mem_toFinset]
                change absNorm (A * J) = n
                rw [map_mul, hAnorm, hJ, Nat.mul_div_cancel' hpn]
              · rw [← mul_assoc, mul_comm B A, hAB_eq]
          · intro J₁ _ J₂ _ h
            exact OMA.P_HasseWeil_Euler.mul_left_inj_ideal hD0 h
          · intro I hI
            rw [Finset.mem_coe, Finset.mem_inter] at hI
            obtain ⟨hIA, hIB⟩ := hI
            rw [Finset.mem_image] at hIA hIB
            obtain ⟨J₁, hJ₁, hIeq1⟩ := hIA
            obtain ⟨J₂, _, hIeq2⟩ := hIB
            have hAdvd : A ∣ I := ⟨J₁, hIeq1.symm⟩
            have hBdvd : B ∣ I := ⟨J₂, hIeq2.symm⟩
            have hDdtd : D ∣ I := by
              rw [← hAB_eq]
              exact hcopAB.mul_dvd hAdvd hBdvd
            obtain ⟨J, hJeq⟩ := hDdtd
            refine ⟨J, ?_, hJeq.symm⟩
            rw [Finset.mem_coe, Set.Finite.mem_toFinset]
            change absNorm J = n / p
            rw [Set.Finite.mem_toFinset] at hJ₁
            change absNorm J₁ = n at hJ₁
            have hInorm : absNorm I = p * n := by
              rw [← hIeq1, map_mul, hAnorm, hJ₁]
            have hnormJ : p * (p * absNorm J) = p * (p * (n / p)) := by
              calc p * (p * absNorm J) = p ^ 2 * absNorm J := by ring
                _ = absNorm D * absNorm J := by rw [hD_norm]
                _ = absNorm (D * J) := (map_mul absNorm D J).symm
                _ = absNorm I := by rw [← hJeq]
                _ = p * n := hInorm
                _ = p * (p * (n / p)) := by rw [Nat.mul_div_cancel' hpn]
            exact Nat.eq_of_mul_eq_mul_left hp.pos (Nat.eq_of_mul_eq_mul_left hp.pos hnormJ)
          · intro J _
            exact (map_mul ψ D J).symm
        · rw [if_neg hpn, mul_zero]
          have hempty : SA ∩ SB = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro I hI
            rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hI
            obtain ⟨⟨J₁, hJ₁, hIeq1⟩, ⟨J₂, _, hIeq2⟩⟩ := hI
            have hDdtd : D ∣ I := hAB_eq ▸ hcopAB.mul_dvd ⟨J₁, hIeq1.symm⟩ ⟨J₂, hIeq2.symm⟩
            obtain ⟨J, hJeq⟩ := hDdtd
            rw [Set.Finite.mem_toFinset] at hJ₁
            change absNorm J₁ = n at hJ₁
            have hnormJ : p * (p * absNorm J) = p * n := by
              calc p * (p * absNorm J) = p ^ 2 * absNorm J := by ring
                _ = absNorm D * absNorm J := by rw [hD_norm]
                _ = absNorm (D * J) := (map_mul absNorm D J).symm
                _ = absNorm I := by rw [← hJeq]
                _ = absNorm (A * J₁) := by rw [hIeq1]
                _ = p * n := by rw [map_mul, hAnorm, hJ₁]
            exact hpn ⟨absNorm J, (Nat.eq_of_mul_eq_mul_left hp.pos hnormJ).symm⟩
          rw [hempty, Finset.sum_empty]
      have hie := Finset.sum_union_inter (s₁ := SA) (s₂ := SB) (f := ψ)
      rw [hunion, hinter_sum, hsumA, hsumB, ← ha_eq (p * n)] at hie
      linear_combination hie
