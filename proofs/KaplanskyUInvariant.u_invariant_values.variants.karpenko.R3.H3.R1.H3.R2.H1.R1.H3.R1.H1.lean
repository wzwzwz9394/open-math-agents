import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1

-- Credit: @bigdegenenergy

open scoped BigOperators

namespace OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H1

private def value {S : Type*} [CommRing S] {d : ℕ} (a x : Fin d → S) : S :=
  ∑ j, a j * x j ^ 2

private def pairing {S : Type*} [CommRing S] {d : ℕ} (a x y : Fin d → S) : S :=
  ∑ j, a j * x j * y j

private def HasPair {S : Type*} [CommRing S] {d : ℕ} (a : Fin d → S) (p : S) : Prop :=
  ∃ u v, value a u = p * value a v ∧ pairing a u v = 0 ∧ value a v ≠ 0

private theorem clearPair {R : Type*} [CommRing R] [IsDomain R] {L : Type*}
    [Field L] [Algebra R L] [IsFractionRing R L] {d : ℕ} (a : Fin d → R) (p : R)
    (h : HasPair ((algebraMap R L) ∘ a) (algebraMap R L p)) : HasPair a p := by
  classical
  obtain ⟨u, v, heq, horth, hv⟩ := h
  let inc := algebraMap R L
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors R) (Sum.elim u v)
  choose w hw using hb
  let u' := w ∘ Sum.inl
  let v' := w ∘ Sum.inr
  have hmapu (i : Fin d) : inc (u' i) = inc (b : R) * u i := by
    simpa only [inc, u', Function.comp_apply, Algebra.smul_def, Sum.elim_inl] using hw (Sum.inl i)
  have hmapv (i : Fin d) : inc (v' i) = inc (b : R) * v i := by
    simpa only [inc, v', Function.comp_apply, Algebra.smul_def, Sum.elim_inr] using hw (Sum.inr i)
  have hval (x : Fin d → R) (y : Fin d → L)
      (hxy : ∀ i, inc (x i) = inc (b : R) * y i) :
      inc (value a x) = (inc (b : R)) ^ 2 * value (inc ∘ a) y := by
    simp only [value, map_sum, map_mul, map_pow, hxy, Finset.mul_sum, Function.comp_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hdot : inc (pairing a u' v') =
      (inc (b : R)) ^ 2 * pairing (inc ∘ a) u v := by
    simp only [pairing, map_sum, map_mul, hmapu, hmapv, Finset.mul_sum, Function.comp_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨u', v', (IsFractionRing.injective R L) ?_,
    (IsFractionRing.injective R L) ?_, ?_⟩
  · change inc (value a u') = inc (p * value a v')
    rw [hval _ _ hmapu, map_mul, hval _ _ hmapv, heq]
    ring
  · change inc (pairing a u' v') = inc 0
    rw [hdot, horth, mul_zero, map_zero]
  · intro hv'
    have hbn : inc (b : R) ≠ 0 := fun h0 =>
      nonZeroDivisors.ne_zero b.2 ((IsFractionRing.injective R L) (h0.trans inc.map_zero.symm))
    have ht := hval v' v hmapv
    rw [hv', map_zero] at ht
    exact (mul_ne_zero (pow_ne_zero _ hbn) hv) ht.symm


private theorem solved : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1.H1 := by
  intro K hK a p h
  exact clearPair (L := FractionRing (MvPolynomial (Fin 8) K)) (MvPolynomial.C ∘ a) p h

end OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1.H1 := OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H1.solved
