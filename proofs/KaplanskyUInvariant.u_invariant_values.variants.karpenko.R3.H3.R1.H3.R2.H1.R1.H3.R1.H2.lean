import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1

-- Credit: @bigdegenenergy

open scoped BigOperators

namespace OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H2

private def value {S : Type*} [CommRing S] {d : ℕ} (a x : Fin d → S) : S :=
  ∑ j, a j * x j ^ 2

private def pairing {S : Type*} [CommRing S] {d : ℕ} (a x y : Fin d → S) : S :=
  ∑ j, a j * x j * y j

private def HasPair {S : Type*} [CommRing S] {d : ℕ} (a : Fin d → S) (p : S) : Prop :=
  ∃ u v, value a u = p * value a v ∧ pairing a u v = 0 ∧ value a v ≠ 0

private theorem leadingPair {K : Type*} [Field K] {d : ℕ} (a : Fin d → K)
    (ha : ∀ x, value a x = 0 → x = 0)
    (p : Polynomial K) (hp : p ≠ 0)
    (h : HasPair (Polynomial.C ∘ a) p) : HasPair a p.leadingCoeff := by
  classical
  let q := value ((Polynomial.C : K →+* Polynomial K) ∘ a)
  obtain ⟨U, V, hUV, hOrth, hV⟩ := h
  change q U = p * q V at hUV
  have hU : q U ≠ 0 := by rw [hUV]; exact mul_ne_zero hp hV
  have hd (W : Fin d → Polynomial K) (hW : q W ≠ 0) :
      ∃ D : ℕ, (∀ j, (W j).natDegree ≤ D) ∧
        (q W).leadingCoeff = value a (fun j => (W j).coeff D) := by
    have hn : (Finset.univ.filter (fun j => W j ≠ 0)).Nonempty := by
      by_contra h
      apply hW
      have hZ (j : Fin d) : W j = 0 := by
        by_contra hj
        exact h ⟨j, by simp [hj]⟩
      simp [q, value, hZ]
    obtain ⟨i, him, hi⟩ := Finset.exists_max_image _ (fun j => (W j).natDegree) hn
    let D := (W i).natDegree
    have hD (j) : (W j).natDegree ≤ D := by
      by_cases hj : W j = 0
      · simp [hj]
      · exact hi j (by simp [hj])
    refine ⟨D, hD, ?_⟩
    have hWi : W i ≠ 0 := (Finset.mem_filter.mp him).2
    have hval : (q W).coeff (D + D) = value a (fun j => (W j).coeff D) := by
      simp only [q, value, Polynomial.finsetSum_coeff, Function.comp_apply, Polynomial.coeff_C_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_two, Polynomial.coeff_mul_add_eq_of_natDegree_le (hD j) (hD j), pow_two]
    have hne : (q W).coeff (D + D) ≠ 0 := by
      rw [hval]
      intro h0
      have h0i := congrFun (ha _ h0) i
      apply hWi
      apply Polynomial.leadingCoeff_eq_zero.mp
      simpa only [D, Polynomial.coeff_natDegree, Pi.zero_apply] using h0i
    have hle : (q W).natDegree ≤ D + D := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro j _
      refine Polynomial.natDegree_mul_le.trans ?_
      simp only [Function.comp_apply, Polynomial.natDegree_C, zero_add, pow_two]
      exact Polynomial.natDegree_mul_le.trans (add_le_add (hD j) (hD j))
    rw [← Polynomial.coeff_natDegree, Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle hne, hval]
  obtain ⟨D, hD, hleadU⟩ := hd U hU
  obtain ⟨E, hE, hleadV⟩ := hd V hV
  refine ⟨fun j => (U j).coeff D, fun j => (V j).coeff E, ?_, ?_, ?_⟩
  · rw [← hleadU, ← hleadV, hUV, Polynomial.leadingCoeff_mul]
  · have hc := congrArg (fun z : Polynomial K => z.coeff (D + E)) hOrth
    rw [Polynomial.coeff_zero] at hc
    change _ = 0 at hc
    rw [← hc]
    simp only [pairing, Function.comp_apply, Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc (Polynomial.C (a j)), Polynomial.coeff_C_mul,
      Polynomial.coeff_mul_add_eq_of_natDegree_le (hD j) (hE j), mul_assoc]
  · rw [← hleadV]
    exact Polynomial.leadingCoeff_ne_zero.mpr hV

private theorem linePair {K : Type*} [Field K] [Infinite K] {n d : ℕ}
    (a : Fin d → K) (ha : ∀ x, value a x = 0 → x = 0)
    (c0 : K) (c w : Fin n → K) (hw : value c w ≠ 0)
    (h : HasPair (MvPolynomial.C ∘ a)
      (MvPolynomial.C c0 + ∑ k, MvPolynomial.C (c k) * MvPolynomial.X k ^ 2)) :
    HasPair a (value c w) := by
  classical
  obtain ⟨u, v, hEq, hOrth, hv⟩ := h
  let qV := value ((MvPolynomial.C : K →+* MvPolynomial (Fin n) K) ∘ a) v
  obtain ⟨y, hy⟩ : ∃ y, MvPolynomial.eval y qV ≠ 0 := by
    by_contra! h
    exact hv (MvPolynomial.funext fun y => by simpa using h y)
  let e := MvPolynomial.eval₂Hom Polynomial.C
    (fun k : Fin n => Polynomial.C (w k) * Polynomial.X + Polynomial.C (y k))
  have hx (p : MvPolynomial (Fin n) K) : (e p).eval 0 = MvPolynomial.eval y p := by
    change (Polynomial.evalRingHom 0).comp e p = MvPolynomial.eval y p
    congr 1
    apply MvPolynomial.ringHom_ext <;> intros <;> simp [e]
  let P := MvPolynomial.C c0 + ∑ k, MvPolynomial.C (c k) * MvPolynomial.X k ^ 2
  have heC (t : K) : e (MvPolynomial.C t) = Polynomial.C t := MvPolynomial.eval₂Hom_C _ _ _
  have hV : e qV ≠ 0 := by
    intro h0
    exact hy (by simpa [h0] using (hx qV).symm)
  have hLead : (e P).leadingCoeff = value c w := by
    have heP : e P = Polynomial.C (value c w) * Polynomial.X ^ 2 +
        Polynomial.C (∑ k, 2 * c k * w k * y k) * Polynomial.X +
        Polynomial.C (c0 + value c y) := by
      simp only [P, map_add, map_sum, map_mul, map_pow, heC, value, Finset.sum_mul]
      simp only [e, MvPolynomial.eval₂Hom_X']
      have hexpand (i : Fin n) :
          Polynomial.C (c i) * (Polynomial.C (w i) * Polynomial.X + Polynomial.C (y i)) ^ 2 =
            (Polynomial.C (c i) * Polynomial.C (w i) ^ 2) * Polynomial.X ^ 2 +
            (Polynomial.C 2 * Polynomial.C (c i) * Polynomial.C (w i) * Polynomial.C (y i)) *
              Polynomial.X + Polynomial.C (c i) * Polynomial.C (y i) ^ 2 := by
        simp only [map_ofNat]
        ring
      simp only [hexpand, Finset.sum_add_distrib]
      ring
    rw [heP, Polynomial.leadingCoeff_quadratic hw]
  rw [← hLead]
  apply leadingPair a ha (e P)
  · apply Polynomial.leadingCoeff_ne_zero.mp
    rwa [hLead]
  refine ⟨e ∘ u, e ∘ v, ?_, ?_, ?_⟩
  · have hEq' := congrArg e hEq
    simpa only [P, value, map_sum, map_mul, map_pow, Function.comp_apply, heC] using hEq'
  · have hOrth' := congrArg e hOrth
    simpa only [pairing, map_sum, map_mul, map_zero, Function.comp_apply, heC] using hOrth'
  · simpa only [qV, value, map_sum, map_mul, map_pow, Function.comp_apply, heC] using hV

private theorem solved : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1.H2 := by
  intro K hK hInf a ha c0 c h w hw
  exact linePair a ha c0 c w hw h

end OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1.H2 := OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H2.solved
