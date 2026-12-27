import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

open Polynomial
open OMA.S_arxiv_2009_08622

namespace Arxiv200908622QuadNorm

private lemma ratFunc_isFractionRing_int :
    let ι : ℤ[X] →+* RatFunc ℚ :=
      (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
    ∀ a : RatFunc ℚ, ι.IsIntegralElem a → ∃ f : ℤ[X], a = ι f := by
  intro ι a ha
  let _ : Algebra ℤ[X] (RatFunc ℚ) := ι.toAlgebra
  have hι_inj : Function.Injective ι :=
    (IsFractionRing.injective ℚ[X] (RatFunc ℚ)).comp
      (Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int)
  have hfrac : IsFractionRing ℤ[X] (RatFunc ℚ) := by
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨x, hx⟩
      have hx0 : x ≠ 0 := nonZeroDivisors.ne_zero hx
      have hιx : ι x ≠ 0 := fun h0 => hx0 (hι_inj (h0.trans (map_zero ι).symm))
      exact isUnit_iff_ne_zero.mpr hιx
    · intro z
      obtain ⟨⟨nQ, ⟨dQ, hdQ⟩⟩, hz⟩ := IsLocalization.mk'_surjective (nonZeroDivisors ℚ[X]) z
      have hdQ_ne : dQ ≠ 0 := nonZeroDivisors.ne_zero hdQ
      have hclear : ∀ u : ℚ[X], ∃ (m : ℕ), 0 < m ∧ ∃ uZ : ℤ[X],
          uZ.map (Int.castRingHom ℚ) = C (m : ℚ) * u := by
        intro u
        let m : ℕ := ∏ i ∈ u.support, (u.coeff i).den
        have hm_pos : 0 < m := Finset.prod_pos fun i _ => (u.coeff i).pos
        let uZ : ℤ[X] := ∑ i ∈ u.support,
          monomial i ((u.coeff i).num * ((m / (u.coeff i).den : ℕ) : ℤ))
        refine ⟨m, hm_pos, uZ, ?_⟩
        ext i
        rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
        simp only [uZ, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        by_cases hi : i ∈ u.support
        · rw [Finset.sum_eq_single i]
          · rw [if_pos rfl]
            change (((u.coeff i).num * ((m / (u.coeff i).den : ℕ) : ℤ) : ℤ) : ℚ) = (m : ℚ) * u.coeff i
            rw [Int.cast_mul, Int.cast_natCast]
            have hdvd : (u.coeff i).den ∣ m := Finset.dvd_prod_of_mem _ hi
            have hdiv : ((m / (u.coeff i).den : ℕ) : ℚ) * ((u.coeff i).den : ℚ) = (m : ℚ) := by
              exact_mod_cast Nat.div_mul_cancel hdvd
            have hq := Rat.mul_den_eq_num (u.coeff i)
            have hden_ne : ((u.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (u.coeff i).den_nz
            apply mul_right_cancel₀ hden_ne
            calc ((u.coeff i).num : ℚ) * ((m / (u.coeff i).den : ℕ) : ℚ) * ((u.coeff i).den : ℚ)
                = ((u.coeff i).num : ℚ) * (m : ℚ) := by rw [mul_assoc, hdiv]
              _ = (m : ℚ) * (u.coeff i * ((u.coeff i).den : ℚ)) := by rw [hq, mul_comm]
              _ = (m : ℚ) * u.coeff i * ((u.coeff i).den : ℚ) := by ring
          · intro j _ hji; rw [if_neg hji]
          · intro h; exact (h hi).elim
        · rw [Finset.sum_eq_zero, map_zero, Polynomial.notMem_support_iff.mp hi, mul_zero]
          intro j hj; exact if_neg (fun hji : j = i => hi (hji ▸ hj))
      obtain ⟨m₁, hm₁, nZ, hnZ⟩ := hclear nQ
      obtain ⟨m₂, hm₂, dZ, hdZ⟩ := hclear dQ
      have hdZ0 : dZ ≠ 0 := fun h0 => by
        rw [h0, Polynomial.map_zero] at hdZ
        exact hdQ_ne ((mul_eq_zero.mp hdZ.symm).resolve_left
          (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hm₂.ne')))
      have hD_ne : C (m₁ : ℤ) * dZ ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr (Int.natCast_ne_zero.mpr hm₁.ne')) hdZ0
      refine ⟨⟨C (m₂ : ℤ) * nZ, ⟨C (m₁ : ℤ) * dZ, mem_nonZeroDivisors_of_ne_zero hD_ne⟩⟩, ?_⟩
      have hzk : z * algebraMap ℚ[X] (RatFunc ℚ) dQ = algebraMap ℚ[X] (RatFunc ℚ) nQ := by
        rw [← hz]; dsimp only; rw [mul_comm]
        exact IsLocalization.mk'_spec' (RatFunc ℚ) nQ ⟨dQ, hdQ⟩
      change z * algebraMap ℚ[X] (RatFunc ℚ) ((C (m₁ : ℤ) * dZ).map (Int.castRingHom ℚ)) =
        algebraMap ℚ[X] (RatFunc ℚ) ((C (m₂ : ℤ) * nZ).map (Int.castRingHom ℚ))
      have hm1 : (C (m₁ : ℤ)).map (Int.castRingHom ℚ) = C (m₁ : ℚ) := by
        rw [Polynomial.map_C]; simp
      have hm2 : (C (m₂ : ℤ)).map (Int.castRingHom ℚ) = C (m₂ : ℚ) := by
        rw [Polynomial.map_C]; simp
      rw [Polynomial.map_mul, Polynomial.map_mul, hm1, hm2,
        hnZ, hdZ, map_mul, map_mul, map_mul, map_mul]
      calc z * (algebraMap ℚ[X] (RatFunc ℚ) (C (m₁ : ℚ)) *
            (algebraMap ℚ[X] (RatFunc ℚ) (C (m₂ : ℚ)) * algebraMap ℚ[X] (RatFunc ℚ) dQ))
          = algebraMap ℚ[X] (RatFunc ℚ) (C (m₂ : ℚ)) * algebraMap ℚ[X] (RatFunc ℚ) (C (m₁ : ℚ)) *
              (z * algebraMap ℚ[X] (RatFunc ℚ) dQ) := by ring
        _ = algebraMap ℚ[X] (RatFunc ℚ) (C (m₂ : ℚ)) *
              (algebraMap ℚ[X] (RatFunc ℚ) (C (m₁ : ℚ)) * algebraMap ℚ[X] (RatFunc ℚ) nQ) := by
            rw [hzk]; ring
    · intro x y hxy
      exact ⟨1, by simp [hι_inj hxy]⟩
  have hmem : IsIntegral ℤ[X] a := ha
  obtain ⟨f, hf⟩ := IsIntegrallyClosed.isIntegral_iff.mp hmem
  exact ⟨f, hf.symm⟩

private lemma quad_trace_norm_integral
    {r A : RatFunc ℚ}
    (q : (RatFunc ℚ)[X]) (hq : q = X ^ 2 + C r * X + C (r ^ 2 + A))
    (hq_irr : Irreducible q) :
    let ι : ℤ[X] →+* RatFunc ℚ :=
      (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
    let φ : ℤ[X] →+* AdjoinRoot q := (AdjoinRoot.of q).comp ι
    ∀ z : AdjoinRoot q, φ.IsIntegralElem z →
      ∀ u v : RatFunc ℚ, z = AdjoinRoot.of q u + AdjoinRoot.of q v * AdjoinRoot.root q →
        (∃ t : ℤ[X], 2 * u - r * v = ι t) ∧
        (∃ n : ℤ[X], u ^ 2 - r * u * v + (r ^ 2 + A) * v ^ 2 = ι n) := by
  intro ι φ z hz u v hzv
  have : Fact (Irreducible q) := ⟨hq_irr⟩
  let K := RatFunc ℚ
  let L := AdjoinRoot q
  let θ : L := AdjoinRoot.root q
  have hθ_sq : θ ^ 2 = -(AdjoinRoot.of q r) * θ - AdjoinRoot.of q (r ^ 2 + A) := by
    have h0 : Polynomial.aeval θ (X ^ 2 + C r * X + C (r ^ 2 + A)) = 0 := by
      rw [congrArg (Polynomial.aeval θ) hq.symm, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [map_add, map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.aeval_C] at h0
    change θ ^ 2 + AdjoinRoot.of q r * θ + AdjoinRoot.of q (r ^ 2 + A) = 0 at h0
    linear_combination h0
  set T : K := 2 * u - r * v
  set N : K := u ^ 2 - r * u * v + (r ^ 2 + A) * v ^ 2
  have hz_quad : z ^ 2 - AdjoinRoot.of q T * z + AdjoinRoot.of q N = 0 := by
    rw [hzv]
    change (AdjoinRoot.of q u + AdjoinRoot.of q v * θ) ^ 2 -
      AdjoinRoot.of q (2 * u - r * v) * (AdjoinRoot.of q u + AdjoinRoot.of q v * θ) +
      AdjoinRoot.of q (u ^ 2 - r * u * v + (r ^ 2 + A) * v ^ 2) = 0
    have hθ' := hθ_sq
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at hθ' ⊢
    linear_combination (AdjoinRoot.of q v ^ 2) * hθ'
  obtain ⟨P, hP_mon, hP_eval⟩ := hz
  by_cases hv : v = 0
  · subst hv
    rw [map_zero, zero_mul, add_zero] at hzv
    have hu_int : ι.IsIntegralElem u := by
      refine ⟨P, hP_mon, ?_⟩
      apply (AdjoinRoot.of q).injective
      rw [map_zero, Polynomial.hom_eval₂]
      change P.eval₂ φ (AdjoinRoot.of q u) = 0
      rwa [← hzv]
    obtain ⟨f, rfl⟩ := ratFunc_isFractionRing_int u hu_int
    refine ⟨⟨2 * f, ?_⟩, ⟨f ^ 2, ?_⟩⟩
    · simp [T, mul_zero, sub_zero, map_mul, map_ofNat]; rfl
    · simp [N, mul_zero, zero_pow, map_pow]; rfl
  · let Ω := AlgebraicClosure K
    let emb : K →+* Ω := algebraMap K Ω
    let M : K[X] := X ^ 2 - C T * X + C N
    have hM_mon : M.Monic := by
      show (X ^ 2 - C T * X + C N : K[X]).Monic
      monicity!
    have hM_deg : M.natDegree = 2 := by
      show (X ^ 2 - C T * X + C N : K[X]).natDegree = 2
      compute_degree!
    -- Show M is irreducible over K (since L = AdjoinRoot q is a field and z ∉ K has degree 2)
    have hM_eval : Polynomial.aeval z M = 0 := by
      simp only [M, map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
      exact hz_quad
    have hz_not_K : ∀ c : K, z ≠ AdjoinRoot.of q c := by
      intro c hc
      have h1 : AdjoinRoot.of q (u - c) + AdjoinRoot.of q v * θ = 0 := by
        rw [map_sub]; linear_combination hc - hzv
      have hθ_K : θ = AdjoinRoot.of q ((c - u) / v) := by
        have hv_L : AdjoinRoot.of q v ≠ 0 :=
          fun h0 => hv ((AdjoinRoot.of q).injective (h0.trans (map_zero _).symm))
        apply mul_left_cancel₀ hv_L
        rw [← map_mul, mul_div_cancel₀ _ hv, map_sub]
        rw [map_sub] at h1
        linear_combination h1
      have hq_root : q.IsRoot ((c - u) / v) := by
        apply (AdjoinRoot.of q).injective
        rw [map_zero]
        change (AdjoinRoot.of q) (q.eval₂ (RingHom.id K) ((c - u) / v)) = 0
        rw [Polynomial.hom_eval₂]
        change Polynomial.aeval (AdjoinRoot.of q ((c - u) / v)) q = 0
        rw [← hθ_K, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      have hlin : Polynomial.X - C ((c - u) / v) ∣ q := Polynomial.dvd_iff_isRoot.mpr hq_root
      have hdeg_q : q.natDegree = 2 := by rw [hq]; compute_degree!
      obtain ⟨w, hw⟩ := hlin
      rcases hq_irr.isUnit_or_isUnit hw with hu1 | hu2
      · have hd1 : (Polynomial.X - C ((c - u) / v)).natDegree = 0 :=
          Polynomial.natDegree_eq_zero_of_isUnit hu1
        have hd1' : (Polynomial.X - C ((c - u) / v)).natDegree = 1 := by compute_degree!
        omega
      · have hd2 : w.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu2
        have hq0 : q ≠ 0 := hq_irr.ne_zero
        have hw0 : w ≠ 0 := fun h0 => hq0 (by rw [hw, h0, mul_zero])
        have hsum := congrArg Polynomial.natDegree hw
        rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hw0,
          Polynomial.natDegree_X_sub_C, hd2, hdeg_q] at hsum
        omega
    have hmin_eq : minpoly K z = M := by
      have hz_int_K : IsIntegral K z := ⟨M, hM_mon, hM_eval⟩
      have hdvd : minpoly K z ∣ M := minpoly.dvd K z hM_eval
      have hmin_mon : (minpoly K z).Monic := minpoly.monic hz_int_K
      have hmin_deg_ge : 2 ≤ (minpoly K z).natDegree := by
        have hpos : 0 < (minpoly K z).natDegree := minpoly.natDegree_pos hz_int_K
        by_contra hlt
        have hdeg1 : (minpoly K z).natDegree = 1 := by omega
        have heq1 := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg1)
        have hlc : (minpoly K z).coeff 1 = 1 := by
          rw [← hdeg1]; exact hmin_mon.leadingCoeff
        rw [hlc, map_one, one_mul] at heq1
        have h0 := minpoly.aeval K z
        rw [heq1, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at h0
        exact hz_not_K (-(minpoly K z).coeff 0) (by
          rw [map_neg]; exact eq_neg_of_add_eq_zero_left h0)
      have hdeg_le : (minpoly K z).natDegree ≤ M.natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hM_mon.ne_zero
      have hdeg_eq : (minpoly K z).natDegree = M.natDegree := by omega
      obtain ⟨w, hw⟩ := hdvd
      have hw0 : w ≠ 0 := fun h0 => hM_mon.ne_zero (by rw [hw, h0, mul_zero])
      have hsum := congrArg Polynomial.natDegree hw
      rw [Polynomial.natDegree_mul hmin_mon.ne_zero hw0, hdeg_eq] at hsum
      have hw_deg : w.natDegree = 0 := by omega
      have hlc := congrArg Polynomial.leadingCoeff hw
      rw [Polynomial.leadingCoeff_mul, hM_mon.leadingCoeff, hmin_mon.leadingCoeff, one_mul] at hlc
      have hw_eq : w = 1 := by
        have hwc : w.coeff 0 = 1 := by
          have : w.leadingCoeff = 1 := by linear_combination -hlc
          rwa [Polynomial.leadingCoeff, hw_deg] at this
        rw [Polynomial.eq_C_of_natDegree_eq_zero hw_deg, hwc, map_one]
      rw [hw, hw_eq, mul_one]
    -- M = minpoly K z divides P.map ι in K[X]
    have hM_dvd_P : M ∣ P.map ι := by
      rw [← hmin_eq]
      apply minpoly.dvd K z
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hP_eval
    -- Split M over Ω = AlgebraicClosure K
    have hM_splits : (M.map emb).Splits := IsAlgClosed.splits (M.map emb)
    have hM_map_mon : (M.map emb).Monic := hM_mon.map emb
    have hM_map_deg : (M.map emb).natDegree = 2 := by
      rw [hM_mon.natDegree_map, hM_deg]
    have hroots_card : (M.map emb).roots.card = 2 := by
      rw [← Polynomial.Splits.natDegree_eq_card_roots hM_splits, hM_map_deg]
    obtain ⟨μ₁, μ₂, hs₁⟩ := Multiset.card_eq_two.mp hroots_card
    have hprod := Polynomial.Splits.eq_prod_roots_of_monic hM_splits hM_map_mon
    rw [hs₁] at hprod
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton] at hprod
    have hvieta_T : emb T = μ₁ + μ₂ := by
      have hc1 := congrArg (fun p : Polynomial Ω => p.coeff 1) hprod
      have hlhs : (M.map emb).coeff 1 = -emb T := by
        simp only [M, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
          Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C]
        simp
      have hrhs : ((X - C μ₁) * (X - C μ₂)).coeff 1 = -(μ₁ + μ₂) := by
        have hexp : (X - C μ₁) * (X - C μ₂) = X ^ 2 - C (μ₁ + μ₂) * X + C (μ₁ * μ₂) := by
          simp only [map_add, map_mul]; ring
        rw [hexp]; simp
      rw [hlhs, hrhs] at hc1
      exact neg_injective hc1
    have hvieta_N : emb N = μ₁ * μ₂ := by
      have hc0 := congrArg (fun p : Polynomial Ω => p.eval 0) hprod
      have hlhs : (M.map emb).eval 0 = emb N := by
        simp [M]
      have hrhs : ((X - C μ₁) * (X - C μ₂)).eval 0 = μ₁ * μ₂ := by
        simp; ring
      rw [hlhs, hrhs] at hc0
      exact hc0
    have hroot_int : ∀ μ : Ω, μ ∈ (M.map emb).roots → (emb.comp ι).IsIntegralElem μ := by
      intro μ hμ
      have hMμ : (M.map emb).eval μ = 0 := (Polynomial.mem_roots hM_map_mon.ne_zero).mp hμ
      obtain ⟨Q, hQ⟩ := hM_dvd_P
      have hPμ : (P.map (emb.comp ι)).eval μ = 0 := by
        rw [← Polynomial.map_map, hQ, Polynomial.map_mul, Polynomial.eval_mul, hMμ, zero_mul]
      refine ⟨P, hP_mon, ?_⟩
      rwa [Polynomial.eval_map] at hPμ
    have hμ₁_int : (emb.comp ι).IsIntegralElem μ₁ :=
      hroot_int μ₁ (by rw [hs₁]; simp)
    have hμ₂_int : (emb.comp ι).IsIntegralElem μ₂ :=
      hroot_int μ₂ (by rw [hs₁]; simp)
    let _ : Algebra ℤ[X] Ω := (emb.comp ι).toAlgebra
    have hT_int_Ω : (emb.comp ι).IsIntegralElem (emb T) := by
      rw [hvieta_T]; exact IsIntegral.add hμ₁_int hμ₂_int
    have hN_int_Ω : (emb.comp ι).IsIntegralElem (emb N) := by
      rw [hvieta_N]; exact IsIntegral.mul hμ₁_int hμ₂_int
    have hpull : ∀ c : K, (emb.comp ι).IsIntegralElem (emb c) → ι.IsIntegralElem c := by
      intro c ⟨Q, hQ_mon, hQ_ev⟩
      refine ⟨Q, hQ_mon, ?_⟩
      apply emb.injective
      rw [map_zero, Polynomial.hom_eval₂]
      exact hQ_ev
    exact ⟨ratFunc_isFractionRing_int T (hpull T hT_int_Ω),
      ratFunc_isFractionRing_int N (hpull N hN_int_Ω)⟩

end Arxiv200908622QuadNorm

theorem OMA.solution :
    OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro P _ g hcard r hr q φ q₁ hq₁ E E' W b hEE' hintE hintE' hq₁_eq
  let K := RatFunc ℚ
  let L := AdjoinRoot q
  let θ : L := AdjoinRoot.root q
  let ι : ℤ[X] →+* K :=
    (algebraMap ℚ[X] K).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
  have hq_mon : q.Monic := by
    show (X ^ 2 + C r * X + C (r ^ 2 + (genericCurve P).a₄) : K[X]).Monic
    monicity!
  have hq_deg : q.natDegree = 2 := by
    show (X ^ 2 + C r * X + C (r ^ 2 + (genericCurve P).a₄) : K[X]).natDegree = 2
    compute_degree!
  have hg_fac : g = (X - C r) * q := by
    have hr0 : r ^ 3 + (genericCurve P).a₄ * r + (genericCurve P).a₆ = 0 := by
      simpa [g, Polynomial.IsRoot] using hr
    have ha6 : (genericCurve P).a₆ = -(r ^ 3 + (genericCurve P).a₄ * r) := by
      linear_combination hr0
    show X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ =
      (X - C r) * (X ^ 2 + C r * X + C (r ^ 2 + (genericCurve P).a₄))
    rw [ha6]
    simp only [map_neg, map_add, map_mul, map_pow]
    ring
  have hq_irr : Irreducible q := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [hq_deg]; decide
    · intro s hs
      have hg_ne : g ≠ 0 := by
        rw [hg_fac]; exact mul_ne_zero (Polynomial.X_sub_C_ne_zero r) hq_mon.ne_zero
      have hroots : g.roots = (X - C r).roots + q.roots := by
        rw [hg_fac, Polynomial.roots_mul (by rw [← hg_fac]; exact hg_ne)]
      have hc := congrArg Multiset.card hroots
      rw [hcard, Multiset.card_add, Polynomial.roots_X_sub_C, Multiset.card_singleton] at hc
      have hmem : s ∈ q.roots := (Polynomial.mem_roots hq_mon.ne_zero).mpr hs
      have hpos : 0 < q.roots.card := by
        by_contra h0; simp at h0; rw [h0] at hmem; simp at hmem
      omega
  have : Fact (Irreducible q) := ⟨hq_irr⟩
  -- Decompose W = x + y * θ, E = e0 + e1 * θ, E' = e'0 + e'1 * θ
  have hdecomp : ∀ z : L, ∃ u v : K, z = AdjoinRoot.of q u + AdjoinRoot.of q v * θ := by
    intro z
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective z
    have hrem : AdjoinRoot.mk q f = AdjoinRoot.mk q (f %ₘ q) := by
      conv_lhs => rw [← Polynomial.modByMonic_add_div f q]
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
    have hdeg_rem : (f %ₘ q).natDegree ≤ 1 := by
      have hlt := Polynomial.degree_modByMonic_lt f hq_mon
      rw [Polynomial.degree_eq_natDegree hq_mon.ne_zero, hq_deg] at hlt
      by_cases h0 : f %ₘ q = 0
      · simp [h0]
      · rw [Polynomial.degree_eq_natDegree h0] at hlt
        have hnat : (f %ₘ q).natDegree < 2 := WithBot.coe_lt_coe.mp hlt
        omega
    have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg_rem
    refine ⟨(f %ₘ q).coeff 0, (f %ₘ q).coeff 1, ?_⟩
    conv_lhs => rw [hrem, hlin]
    rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    change _ = AdjoinRoot.of q ((f %ₘ q).coeff 0) + AdjoinRoot.of q ((f %ₘ q).coeff 1) * AdjoinRoot.root q
    ring
  obtain ⟨x, y, hW⟩ := hdecomp W
  obtain ⟨e0, e1, hE⟩ := hdecomp E
  obtain ⟨e'0, e'1, hE'⟩ := hdecomp E'
  have hθ_sq : θ ^ 2 = -(AdjoinRoot.of q r) * θ - AdjoinRoot.of q (r ^ 2 + (genericCurve P).a₄) := by
    have h0 : Polynomial.aeval θ (X ^ 2 + C r * X + C (r ^ 2 + (genericCurve P).a₄)) = 0 := by
      change Polynomial.aeval θ q = 0
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [map_add, map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.aeval_C] at h0
    change θ ^ 2 + AdjoinRoot.of q r * θ + AdjoinRoot.of q (r ^ 2 + (genericCurve P).a₄) = 0 at h0
    linear_combination h0
  -- Coordinate uniqueness for u + v * θ = u' + v' * θ
  have hcoord_eq : ∀ u₁ v₁ u₂ v₂ : K,
      AdjoinRoot.of q u₁ + AdjoinRoot.of q v₁ * θ = AdjoinRoot.of q u₂ + AdjoinRoot.of q v₂ * θ →
      u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ v₁ u₂ v₂ heq
    have hv : v₁ = v₂ := by
      by_contra hne
      have hv0 : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hne
      have hθ_K : θ = AdjoinRoot.of q ((u₂ - u₁) / (v₁ - v₂)) := by
        have hvL : AdjoinRoot.of q (v₁ - v₂) ≠ 0 :=
          fun h0 => hv0 ((AdjoinRoot.of q).injective (h0.trans (map_zero _).symm))
        apply mul_left_cancel₀ hvL
        rw [← map_mul, mul_div_cancel₀ _ hv0, map_sub, map_sub]
        linear_combination heq
      have hq_root : q.IsRoot ((u₂ - u₁) / (v₁ - v₂)) := by
        apply (AdjoinRoot.of q).injective
        rw [map_zero]
        change (AdjoinRoot.of q) (q.eval₂ (RingHom.id K) ((u₂ - u₁) / (v₁ - v₂))) = 0
        rw [Polynomial.hom_eval₂]
        change Polynomial.aeval (AdjoinRoot.of q ((u₂ - u₁) / (v₁ - v₂))) q = 0
        rw [← hθ_K, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      obtain ⟨w, hw⟩ := Polynomial.dvd_iff_isRoot.mpr hq_root
      rcases hq_irr.isUnit_or_isUnit hw with hu1 | hu2
      · have := Polynomial.natDegree_eq_zero_of_isUnit hu1
        have : (X - C ((u₂ - u₁) / (v₁ - v₂))).natDegree = 1 := by compute_degree!
        omega
      · have hd2 := Polynomial.natDegree_eq_zero_of_isUnit hu2
        have hw0 : w ≠ 0 := fun h0 => hq_irr.ne_zero (by rw [hw, h0, mul_zero])
        have hs := congrArg Polynomial.natDegree hw
        rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hw0,
          Polynomial.natDegree_X_sub_C, hd2, hq_deg] at hs
        omega
    subst hv
    have hu : AdjoinRoot.of q u₁ = AdjoinRoot.of q u₂ := by linear_combination heq
    exact ⟨(AdjoinRoot.of q).injective hu, rfl⟩
  -- Norm & trace of b * E and b * E' lie in ℤ[X]
  have hbE : φ b * E = AdjoinRoot.of q (ι b * e0) + AdjoinRoot.of q (ι b * e1) * θ := by
    rw [hE]; change AdjoinRoot.of q (ι b) * _ = _
    simp only [map_mul]; ring
  have hbE' : φ b * E' = AdjoinRoot.of q (ι b * e'0) + AdjoinRoot.of q (ι b * e'1) * θ := by
    rw [hE']; change AdjoinRoot.of q (ι b) * _ = _
    simp only [map_mul]; ring
  obtain ⟨_, ⟨F₂, hF₂⟩⟩ :=
    Arxiv200908622QuadNorm.quad_trace_norm_integral q rfl hq_irr (φ b * E) hintE
      (ι b * e0) (ι b * e1) hbE
  obtain ⟨⟨F₃, hF₃⟩, ⟨F₁, hF₁⟩⟩ :=
    Arxiv200908622QuadNorm.quad_trace_norm_integral q rfl hq_irr (φ b * E') hintE'
      (ι b * e'0) (ι b * e'1) hbE'
  -- Express q₁ in AdjoinRoot q
  have hq₁_L : algebraMap ℚ L q₁ = AdjoinRoot.of q (q₁ : K) := by
    rw [← eq_ratCast (algebraMap ℚ K) q₁, ← RingHom.comp_apply]
    exact congrArg (fun f : ℚ →+* L => f q₁)
      (RingHom.ext_rat (algebraMap ℚ L) ((AdjoinRoot.of q).comp (algebraMap ℚ K)))
  -- Compute W^2 = q₁ * E' in coordinates!
  have hWsq_eq : W ^ 2 = AdjoinRoot.of q (q₁ : K) * E' := by
    rw [← hq₁_L, hq₁_eq]
    linear_combination -W ^ 2 * hEE'
  have hWsq_coord :
      AdjoinRoot.of q (x ^ 2 - (r ^ 2 + (genericCurve P).a₄) * y ^ 2) +
        AdjoinRoot.of q (2 * x * y - r * y ^ 2) * θ =
      AdjoinRoot.of q ((q₁ : K) * e'0) + AdjoinRoot.of q ((q₁ : K) * e'1) * θ := by
    have h1 : W ^ 2 = AdjoinRoot.of q (x ^ 2 - (r ^ 2 + (genericCurve P).a₄) * y ^ 2) +
        AdjoinRoot.of q (2 * x * y - r * y ^ 2) * θ := by
      rw [hW]
      have hθ' := hθ_sq
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at hθ' ⊢
      linear_combination (AdjoinRoot.of q y ^ 2) * hθ'
    have h2 : AdjoinRoot.of q (q₁ : K) * E' =
        AdjoinRoot.of q ((q₁ : K) * e'0) + AdjoinRoot.of q ((q₁ : K) * e'1) * θ := by
      rw [hE']; simp only [map_mul]; ring
    rw [← h1, ← h2, hWsq_eq]
  obtain ⟨hWsq0, hWsq1⟩ := hcoord_eq _ _ _ _ hWsq_coord
  -- Also E * E' = 1 in coordinates gives Norm(E) * Norm(E') = 1!
  have hEE'_coord :
      AdjoinRoot.of q (e0 * e'0 - (r ^ 2 + (genericCurve P).a₄) * e1 * e'1) +
        AdjoinRoot.of q (e0 * e'1 + e1 * e'0 - r * e1 * e'1) * θ =
      AdjoinRoot.of q 1 + AdjoinRoot.of q 0 * θ := by
    have h1 : E * E' =
        AdjoinRoot.of q (e0 * e'0 - (r ^ 2 + (genericCurve P).a₄) * e1 * e'1) +
        AdjoinRoot.of q (e0 * e'1 + e1 * e'0 - r * e1 * e'1) * θ := by
      rw [hE, hE']
      have hθ' := hθ_sq
      simp only [map_add, map_sub, map_mul, map_pow] at hθ' ⊢
      linear_combination (AdjoinRoot.of q e1 * AdjoinRoot.of q e'1) * hθ'
    rw [← h1, hEE', map_one, map_zero, zero_mul, add_zero]
  obtain ⟨hEE0, hEE1⟩ := hcoord_eq _ _ _ _ hEE'_coord
  set NW : K := x ^ 2 - r * x * y + (r ^ 2 + (genericCurve P).a₄) * y ^ 2
  set NE : K := e0 ^ 2 - r * e0 * e1 + (r ^ 2 + (genericCurve P).a₄) * e1 ^ 2
  set NE' : K := e'0 ^ 2 - r * e'0 * e'1 + (r ^ 2 + (genericCurve P).a₄) * e'1 ^ 2
  have hNE_NE' : NE * NE' = 1 := by
    have hident : NE * NE' =
        (e0 * e'0 - (r ^ 2 + (genericCurve P).a₄) * e1 * e'1) ^ 2 -
        r * (e0 * e'0 - (r ^ 2 + (genericCurve P).a₄) * e1 * e'1) * (e0 * e'1 + e1 * e'0 - r * e1 * e'1) +
        (r ^ 2 + (genericCurve P).a₄) * (e0 * e'1 + e1 * e'0 - r * e1 * e'1) ^ 2 := by
      simp only [NE, NE']; ring
    rw [hident, hEE0, hEE1]; ring
  have hNWsq : NW ^ 2 = (q₁ : K) ^ 2 * NE' := by
    have hident : NW ^ 2 =
        (x ^ 2 - (r ^ 2 + (genericCurve P).a₄) * y ^ 2) ^ 2 -
        r * (x ^ 2 - (r ^ 2 + (genericCurve P).a₄) * y ^ 2) * (2 * x * y - r * y ^ 2) +
        (r ^ 2 + (genericCurve P).a₄) * (2 * x * y - r * y ^ 2) ^ 2 := by
      simp only [NW]; ring
    rw [hident, hWsq0, hWsq1]
    simp only [NE']; ring
  have hNW_ne : NW ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hNWsq
    have hq₁_K : (q₁ : K) ≠ 0 := Rat.cast_ne_zero.mpr hq₁
    have hNE'0 : NE' = 0 := (mul_eq_zero.mp hNWsq.symm).resolve_left (pow_ne_zero 2 hq₁_K)
    rw [hNE'0, mul_zero] at hNE_NE'
    exact zero_ne_one hNE_NE'
  refine ⟨x, y, F₁, F₂, F₃, hNW_ne, ?_, ?_, ?_⟩
  · change ι b ^ 2 * NW ^ 2 = (q₁ : K) ^ 2 * ι F₁
    rw [hNWsq, ← hF₁]
    simp only [NE']; ring
  · change ι b ^ 2 * (q₁ : K) ^ 2 = NW ^ 2 * ι F₂
    rw [hNWsq, ← hF₂]
    have h1 : ι b ^ 2 * (q₁ : K) ^ 2 = (q₁ : K) ^ 2 * (ι b ^ 2 * (NE * NE')) := by
      rw [hNE_NE', mul_one]; ring
    rw [h1]
    simp only [NE, NE']; ring
  · change ι b * ((2 * x - r * y) ^ 2 - 2 * NW) = (q₁ : K) * ι F₃
    rw [← hF₃]
    have htr : (2 * x - r * y) ^ 2 - 2 * NW =
        2 * (x ^ 2 - (r ^ 2 + (genericCurve P).a₄) * y ^ 2) - r * (2 * x * y - r * y ^ 2) := by
      simp only [NW]; ring
    rw [htr, hWsq0, hWsq1]; ring
