import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Polynomial OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
open scoped Pointwise

namespace OMA.P_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2

private theorem solvableSpecializationAt {F : Type} [Field F] (f : F[X][X]) (a : F)
    (hf : f.Monic) (hsep : (f.map (algebraMap F[X] (RatFunc F))).Separable)
    (hsol : Group.IsSolvable (f.map (algebraMap F[X] (RatFunc F))).Gal) :
    Group.IsSolvable (f.map (evalRingHom a)).Gal := by
  classical
  let R := F[X]
  let K := RatFunc F
  let v := f.map (algebraMap R K)
  let L := v.SplittingField
  let S := integralClosure R L
  let G := v.Gal
  let eva : R →ₐ[F] F := aeval a
  let P := RingHom.ker eva.toRingHom
  have heva : Function.Surjective eva := fun b ↦ ⟨C b, aeval_C a b⟩
  have : P.IsMaximal := RingHom.ker_isMaximal_of_surjective eva.toRingHom heva
  have : IsGalois K L := IsGalois.of_separable_splitting_field hsep
  have : IsFractionRing S L := integralClosure.isFractionRing_of_finite_extension K L
  let : MulSemiringAction G S := IsIntegralClosure.MulSemiringAction R K L S
  have : Algebra.IsInvariant R S G := Algebra.isInvariant_of_isGalois R K L S
  have : SMulCommClass G R S := ⟨fun g r s ↦ by
    change galRestrict R K L S g (r • s) = r • galRestrict R K L S g s
    exact map_smul (galRestrict R K L S g) r s⟩
  have hRinj : Function.Injective (algebraMap R S) := by
    apply Function.Injective.of_comp (f := algebraMap S L)
    change Function.Injective ((algebraMap S L).comp (algebraMap R S))
    rw [← IsScalarTower.algebraMap_eq R S L, IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (RatFunc.algebraMap_injective F)
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 hRinj
  obtain ⟨Q, hmax, hover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := S) P
  have : Q.IsMaximal := hmax
  have : Q.LiesOver P := hover
  let U := R ⧸ P
  let V := S ⧸ Q
  let : Field U := Ideal.Quotient.field P
  let : Field V := Ideal.Quotient.field Q
  let e : U ≃ₐ[F] F := Ideal.quotientKerAlgEquivOfSurjective heva
  have hUsurj : Function.Surjective (algebraMap F U) := by
    intro b
    refine ⟨e b, e.injective ?_⟩
    simp
  let : Algebra F V := ((algebraMap U V).comp (algebraMap F U)).toAlgebra
  have : IsScalarTower F U V := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hVnormal : Normal U V := Ideal.Quotient.normal G P Q
  have : Normal F V := by
    apply Normal.of_equiv_equiv (f := e.toRingEquiv) (g := RingEquiv.refl V)
    apply RingHom.ext
    intro u
    change algebraMap F V (e u) = algebraMap U V u
    obtain ⟨b, rfl⟩ := hUsurj u
    rw [e.commutes]
    exact IsScalarTower.algebraMap_apply F U V b
  have : Group.IsSolvable G := hsol
  have : Group.IsSolvable (MulAction.stabilizer G Q) := inferInstance
  have : Group.IsSolvable (V ≃ₐ[U] V) :=
    Group.isSolvable_of_surjective (Ideal.Quotient.stabilizerHom_surjective G P Q)
  have : Group.IsSolvable (V ≃ₐ[F] V) :=
    let eAut := AlgEquiv.extendScalarsHomOfSurjective (A := V) hUsurj
    Group.isSolvable_of_surjective (f := eAut.symm.toMonoidHom) eAut.symm.surjective
  have hsplitL : (f.map (algebraMap R L)).Splits := by
    rw [IsScalarTower.algebraMap_eq R K L, ← Polynomial.map_map]
    exact SplittingField.splits v
  have hsplitS : (f.map (algebraMap R S)).Splits := by
    apply Splits.of_splits_map_of_injective (i := algebraMap S L) (IsFractionRing.injective S L)
    · rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    · intro root hroot
      have hz : (f.map (algebraMap R L)).eval root = 0 := by
        rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at hroot
        exact (Polynomial.isRoot_of_mem_roots hroot).eq_zero
      have hi : IsIntegral R root := by
        refine ⟨f, hf, ?_⟩
        change f.eval₂ (algebraMap R L) root = 0
        rwa [eval_map] at hz
      exact ⟨⟨root, hi⟩, rfl⟩
  have hmap : (algebraMap F V).comp (evalRingHom a) =
      (algebraMap S V).comp (algebraMap R S) := by
    apply RingHom.ext
    intro r
    change algebraMap F V (eva r) = (algebraMap S V) (algebraMap R S r)
    have hEval : algebraMap F U (eva r) = Ideal.Quotient.mk P r := by
      apply e.injective
      rw [e.commutes]
      exact (Ideal.quotientKerAlgEquivOfSurjective_mk heva r).symm
    rw [IsScalarTower.algebraMap_apply F U V, hEval, ← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply R U V, IsScalarTower.algebraMap_apply R S V]
  have : Fact (((f.map (evalRingHom a)).map (algebraMap F V)).Splits) := ⟨by
    rw [Polynomial.map_map, hmap, ← Polynomial.map_map]
    exact hsplitS.map _⟩
  exact Group.isSolvable_of_surjective (Gal.restrict_surjective (f.map (evalRingHom a)) V)

private noncomputable abbrev generic {F : Type} [Field F] (f : F[X][X]) :=
  f.map (algebraMap F[X] (RatFunc F))

private theorem separableSpecialization (F : Type) [Field F] [Infinite F]
    (f : F[X][X]) (d : F[X]) (hsep : (generic f).Separable) (hd : d ≠ 0) :
    ∃ a : F, d.eval a ≠ 0 ∧ (f.map (evalRingHom a)).Separable := by
  let K := RatFunc F
  let M := nonZeroDivisors F[X]
  let j := algebraMap F[X] K
  obtain ⟨u, v, huv⟩ := hsep
  let u' := IsLocalization.integerNormalization M u
  let v' := IsLocalization.integerNormalization M v
  obtain ⟨s, hs, hsu⟩ := IsLocalization.integerNormalization_spec M u
  obtain ⟨t, ht, htv⟩ := IsLocalization.integerNormalization_spec M v
  have hBezout : C t * u' * f + C s * v' * derivative f = C (s * t) := by
    apply Polynomial.map_injective j (RatFunc.algebraMap_injective F)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← derivative_map,
      show u'.map j = s • u from hsu, show v'.map j = t • v from htv]
    change C (j t) * (s • u) * generic f + C (j s) * (t • v) * (generic f).derivative =
      C (j (s * t))
    simp only [Algebra.smul_def, map_mul]
    linear_combination (C (j s) * C (j t)) * huv
  obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_natDegree_lt_card (d * (s * t))
    (mul_ne_zero hd (mul_ne_zero (nonZeroDivisors.ne_zero hs) (nonZeroDivisors.ne_zero ht)))
    (Cardinal.natCast_lt_aleph0.trans_le (Cardinal.aleph0_le_mk F))
  let φ := Polynomial.evalRingHom a
  have ha' : φ d * φ (s*t) ≠ 0 := by simpa [φ, eval_mul] using ha
  refine ⟨a, left_ne_zero_of_mul ha', ?_⟩
  rw [separable_def]
  have hUnit : IsUnit (C (φ (s*t))) := (right_ne_zero_of_mul ha').isUnit.map C
  have hEval := congrArg (Polynomial.mapRingHom φ) hBezout
  simp only [Polynomial.coe_mapRingHom, map_add, map_mul, Polynomial.map_C,
    ← derivative_map] at hEval
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hUnit
  refine ⟨w * C (φ t) * u'.map φ, w * C (φ s) * v'.map φ, ?_⟩
  simp only [map_mul] at hw
  linear_combination w * hEval + hw

private theorem solvableFiber (F : Type) [Field F] [Infinite F]
    (f : F[X][X]) (d : F[X]) (hf : f.Monic) (hsep : (generic f).Separable)
    (hsol : Group.IsSolvable (generic f).Gal) (hd : d ≠ 0) :
    ∃ a : F, d.eval a ≠ 0 ∧ (f.map (evalRingHom a)).Separable ∧
      Group.IsSolvable (f.map (evalRingHom a)).Gal := by
  obtain ⟨a, ha, hs⟩ := separableSpecialization F f d hsep hd
  exact ⟨a, ha, hs, solvableSpecializationAt f a hf hsep hsol⟩

end OMA.P_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 :=
  OMA.P_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2.solvableFiber
