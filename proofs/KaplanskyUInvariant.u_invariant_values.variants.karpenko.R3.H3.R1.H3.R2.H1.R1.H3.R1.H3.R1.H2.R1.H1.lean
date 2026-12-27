import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1

-- Credit: @damred
-- Context: Karpenko (2026), u-invariants of fields.
-- Clear the denominators as in the parent reduction (by @bigdegenenergy).
-- Pointwise anisotropy then kills the polynomial vector at every K-valued point.
theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  classical
  intro K _ _ a ha x hx
  let R := MvPolynomial (Fin 8) K
  let L := FractionRing R
  let f := algebraMap R L
  change Fin 9 → L at x
  change (∑ i, algebraMap K L (a i) * x i ^ 2) = 0 at hx
  change ∀ y : Fin 9 → K, (∑ i, a i * y i ^ 2) = 0 → y = 0 at ha
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors R) x
  choose v hv using hb
  have hm (i : Fin 9) : f (v i) = f (b : R) * x i := by
    simpa only [f, Algebra.smul_def] using hv i
  have hC (t : K) : f (MvPolynomial.C t) = algebraMap K L t :=
    rfl
  have hpoly : (∑ i, MvPolynomial.C (a i) * v i ^ 2 : R) = 0 := by
    apply IsFractionRing.injective R L
    change f (∑ i, MvPolynomial.C (a i) * v i ^ 2) = f 0
    rw [map_zero]
    calc
      _ = f (b : R) ^ 2 * (∑ i, algebraMap K L (a i) * x i ^ 2) := by
        simp only [map_sum, map_mul, map_pow, hC, hm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hx, mul_zero]
  have hz (i : Fin 9) : v i = 0 := by
    apply MvPolynomial.funext
    intro z
    have he : (fun j => MvPolynomial.eval z (v j)) = 0 := by
      apply ha
      simpa only [map_sum, map_mul, map_pow, MvPolynomial.eval_C, map_zero] using
        congrArg (MvPolynomial.eval z) hpoly
    rw [map_zero]
    exact congrFun he i
  have hne : f (b : R) ≠ 0 := by
    intro h
    exact nonZeroDivisors.ne_zero b.2 (IsFractionRing.injective R L (h.trans f.map_zero.symm))
  funext i
  have h := hm i
  rw [hz i, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hne
