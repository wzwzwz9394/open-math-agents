import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.R_mo_500472_R1_H1_R1_H1_R1

namespace OMA.P_mo_500472_R1_H1_R1_H1_R1_H1

open scoped TensorProduct
open Algebra TensorProduct Polynomial

theorem tensorFractionDomain (F E A : Type) [Field F] [Field E] [Algebra F E]
    [CommRing A] [IsDomain A] [Algebra F A] [IsDomain (E ⊗[F] A)] :
    IsDomain (E ⊗[F] FractionRing A) := by
  let K := FractionRing A
  let B := E ⊗[F] A
  let L := E ⊗[F] K
  let M := nonZeroDivisors A
  let φ : B →ₐ[E] L :=
    Algebra.TensorProduct.map (.id E E) (IsScalarTower.toAlgHom F A K)
  let : Algebra B L := φ.toAlgebra
  have : IsScalarTower E B L := .of_algebraMap_eq' φ.comp_algebraMap.symm
  let i : A →ₐ[F] B := Algebra.TensorProduct.includeRight
  have : IsLocalization (M.map i) L :=
    IsLocalization.tensorProduct_tensorProduct_right F E M K (by
      apply RingHom.ext
      intro x
      change φ ((1 : E) ⊗ₜ[F] x) = (1 : E) ⊗ₜ[F] (algebraMap A K x)
      exact Algebra.TensorProduct.map_tmul _ _ _ _)
  apply IsLocalization.isDomain_of_le_nonZeroDivisors (M := M.map i)
  exact map_le_nonZeroDivisors_of_injective i
    (Algebra.TensorProduct.includeRight_injective (algebraMap F E).injective) le_rfl

theorem independentPowers (F K : Type) [Field F] [Field K] [Algebra F K]
    (p : ℕ) [Fact p.Prime] [CharP F p] [IsDomain (AlgebraicClosure F ⊗[F] K)]
    (s : Finset K) (hs : LinearIndepOn F id (s : Set K)) :
    LinearIndepOn F (· ^ p) (s : Set K) := by
  classical
  let E := AlgebraicClosure F
  let T := E ⊗[F] K
  have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  have : CharP T p := charP_of_injective_algebraMap (algebraMap E T).injective p
  have hIndependent : LinearIndependent E (fun i : (s : Set K) ↦ (1 : E) ⊗ₜ[F] (i : K)) :=
    Module.Flat.linearIndependent_one_tmul hs
  change LinearIndependent F (fun i : (s : Set K) ↦ (i : K) ^ p)
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  choose b hb using fun i ↦ surjective_frobenius E p (algebraMap F E (c i))
  have hsum : (∑ i, b i • ((1 : E) ⊗ₜ[F] (i : K))) ^ p = (0 : T) := by
    rw [sum_pow_char]
    have hhc := congrArg (Algebra.TensorProduct.includeRight (R := F) (A := E) (B := K)) hc
    rw [map_zero, map_sum] at hhc
    convert hhc using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.TensorProduct.tmul_pow,
      show b i ^ p = algebraMap F E (c i) from hb i]
    simp [Algebra.TensorProduct.includeRight_apply, ← TensorProduct.tmul_smul,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have hb0 := Fintype.linearIndependent_iff.mp hIndependent b (eq_zero_of_pow_eq_zero hsum)
  intro i
  apply (algebraMap F E).injective
  rw [← hb i, hb0 i, map_zero, map_zero]

theorem dimLEOfIntegral (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] (h : Function.Injective (algebraMap R S)) :
    ringKrullDim R ≤ ringKrullDim S := by
  change Order.krullDim (PrimeSpectrum R) ≤ Order.krullDim (PrimeSpectrum S)
  unfold Order.krullDim at ⊢
  refine iSup_le fun l ↦ ?_
  have : l.head.asIdeal.IsPrime := l.head.isPrime
  obtain ⟨Q, _, hQ, hOver⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal (⊥ : Ideal S)
      (by rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp h]; exact bot_le)
  have : Q.LiesOver l.head.asIdeal := (Ideal.liesOver_iff _ _).mpr hOver.symm
  obtain ⟨L, hlen, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q
  rw [← hlen]
  exact le_iSup (fun (p : LTSeries (PrimeSpectrum S)) ↦ (p.length : WithBot ℕ∞)) L

theorem normalizationRankOne (F E A : Type) [Field F] [Field E] [Algebra F E]
    [Algebra.IsAlgebraic F E] [CommRing A] [Algebra F A] [Algebra.FiniteType F A]
    [IsDomain (E ⊗[F] A)] (hDim : ringKrullDim (E ⊗[F] A) ≤ 1)
    (hField : ¬ IsField (E ⊗[F] A)) :
    ∃ g : F[X] →ₐ[F] A, Function.Injective g ∧ g.IsIntegral := by
  let B := E ⊗[F] A
  let : Algebra A B := Algebra.TensorProduct.rightAlgebra
  have hi : Function.Injective (algebraMap A B) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap F E).injective
  have : IsDomain A := hi.isDomain (algebraMap A B)
  have : Algebra.IsIntegral A B := Algebra.IsPushout.isIntegral (R := F) (S := E) (A := A) (SA := B)
  have hbound : ringKrullDim A ≤ 1 := (dimLEOfIntegral A B hi).trans hDim
  obtain ⟨n, g, hg, hInt⟩ := exists_integral_inj_algHom_of_fg F A
  let R := MvPolynomial (Fin n) F
  let : Algebra R A := g.toAlgebra
  have : Algebra.IsIntegral R A := ⟨fun x ↦ hInt x⟩
  have hn : ringKrullDim R ≤ 1 := (dimLEOfIntegral R A hg).trans hbound
  have hn' : (n : WithBot ℕ∞) ≤ 1 := by
    simpa [R, MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
      using hn
  have hnle : n ≤ 1 := by
    exact_mod_cast hn'
  have hnzero : n ≠ 0 := by
    intro h
    subst n
    have : Subsingleton (Fin 0) := inferInstance
    have hSurj : Function.Surjective (algebraMap F R) := fun x ↦
      ⟨_, (MvPolynomial.eq_C_of_isEmpty x).symm⟩
    have : IsScalarTower F R A := .of_algebraMap_eq' g.comp_algebraMap.symm
    have : Algebra.IsIntegral F R := Algebra.isIntegral_of_surjective hSurj
    have : Algebra.IsIntegral F A := .trans R
    have : Algebra.IsIntegral E B := inferInstance
    exact hField (isField_of_isIntegral_of_isField' (Field.toIsField E))
  have hn1 : n = 1 := by omega
  subst n
  let e := (MvPolynomial.uniqueAlgEquiv (Fin 1) (R := F)).symm
  exact ⟨g.comp e.toAlgHom, hg.comp e.injective,
    (RingHom.isIntegral_of_surjective e.toRingEquiv.toRingHom e.surjective).trans _ _ hInt⟩

open scoped IntermediateField

noncomputable abbrev generic {F : Type} [Field F] (f : F[X][X]) :=
  f.map (algebraMap F[X] (RatFunc F))

noncomputable abbrev geometricGeneric {F : Type} [Field F] (f : F[X][X]) :=
  f.map ((algebraMap (AlgebraicClosure F)[X] (RatFunc (AlgebraicClosure F))).comp
    (Polynomial.mapRingHom (algebraMap F (AlgebraicClosure F))))

private noncomputable def polynomialToSimple (F L : Type) [Field F] [Field L] [Algebra F L]
    (t : L) : F[X] →ₐ[F] F⟮t⟯ :=
  Polynomial.aeval ⟨t, IntermediateField.subset_adjoin F {t} (Set.mem_singleton t)⟩

private theorem polynomialToSimple_eq (F L : Type) [Field F] [Field L] [Algebra F L]
    (t : L) (p : F[X]) : (polynomialToSimple F L t p : L) = Polynomial.aeval t p := by
  change (IntermediateField.adjoin F {t}).val (Polynomial.aeval _ p) = _
  exact (Polynomial.aeval_algHom_apply (IntermediateField.adjoin F {t}).val _ _).symm

private theorem polynomialToSimple_injective (F L : Type) [Field F] [Field L] [Algebra F L]
    (t : L) (ht : Transcendental F t) : Function.Injective (polynomialToSimple F L t) := by
  intro x y h
  apply (transcendental_iff_injective.mp ht)
  rw [← polynomialToSimple_eq, ← polynomialToSimple_eq]
  exact congrArg Subtype.val h

noncomputable def rationalToSimple (F L : Type) [Field F] [Field L] [Algebra F L]
    (t : L) (ht : Transcendental F t) : RatFunc F ≃ₐ[F] F⟮t⟯ := by
  let j := polynomialToSimple F L t
  have hInj := polynomialToSimple_injective F L t ht
  let k := RatFunc.liftAlgHom j (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hInj)
  refine AlgEquiv.ofBijective k ⟨k.injective, ?_⟩
  intro x
  obtain ⟨p, q, h⟩ := (IntermediateField.mem_adjoin_simple_iff F (x : L)).mp x.2
  refine ⟨algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q, ?_⟩
  apply Subtype.val_injective
  rw [show k (_ / _) = _ from RatFunc.liftAlgHom_apply_div j _ p q]
  change (j p : L) / (j q : L) = x
  rw [polynomialToSimple_eq, polynomialToSimple_eq, ← h]

theorem rationalToSimple_algebraMap (F L : Type) [Field F] [Field L] [Algebra F L]
    (t : L) (ht : Transcendental F t) (p : F[X]) :
    (rationalToSimple F L t ht (algebraMap F[X] (RatFunc F) p) : L) = aeval t p := by
  rw [← polynomialToSimple_eq F L]
  let j := polynomialToSimple F L t
  have hj := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective j
    (polynomialToSimple_injective F L t ht)
  change (RatFunc.liftAlgHom j hj (algebraMap F[X] (RatFunc F) p) : L) = (j p : L)
  exact congrArg Subtype.val (by
    simpa only [map_one, div_one] using RatFunc.liftAlgHom_apply_div j hj p 1)

theorem exists_separating_rational (F A : Type) [Field F] [CommRing A] [IsDomain A]
    [Algebra F A] [Algebra.FiniteType F A]
    [IsDomain (AlgebraicClosure F ⊗[F] A)]
    (hDim : ringKrullDim (AlgebraicClosure F ⊗[F] A) ≤ 1)
    (hField : ¬ IsField (AlgebraicClosure F ⊗[F] A))
    (p : ℕ) [Fact p.Prime] [CharP F p] :
    let L := FractionRing A
    ∃ t : L, Transcendental F t ∧ Algebra.IsSeparable F⟮t⟯ L := by
  classical
  intro L
  have : IsDomain (AlgebraicClosure F ⊗[F] L) := tensorFractionDomain F _ A
  have : Algebra.EssFiniteType A L := Algebra.EssFiniteType.of_isLocalization L (nonZeroDivisors A)
  have : Algebra.EssFiniteType F L := .comp F A L
  have ht : Algebra.trdeg F L = 1 := by
    obtain ⟨g, hgi, hInt⟩ := normalizationRankOne F (AlgebraicClosure F) A hDim hField
    let R := Polynomial F
    let : Algebra R A := g.toAlgebra
    have : IsScalarTower F R A := .of_algebraMap_eq' g.comp_algebraMap.symm
    have : IsScalarTower R A L := inferInstance
    have hInjective : Function.Injective (algebraMap R L) :=
      by
        rw [IsScalarTower.algebraMap_eq R A L]
        exact (IsFractionRing.injective A L).comp hgi
    have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr hInjective
    have : Module.IsTorsionFree R L :=
      (Module.isTorsionFree_iff_algebraMap_injective (R := R) (A := L)).mpr hInjective
    have : IsScalarTower F R L := .of_algebraMap_eq' (by
      rw [IsScalarTower.algebraMap_eq F A L, IsScalarTower.algebraMap_eq R A L,
        RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq F R A])
    have : Algebra.IsIntegral R A := ⟨fun x ↦ hInt x⟩
    have : Algebra.IsAlgebraic R L := (IsFractionRing.isAlgebraic_iff' R A L).mp inferInstance
    have h := (IsTranscendenceBasis.polynomial Unit F).algebraMap_comp (A := L)
    simpa using h.cardinalMk_eq_trdeg.symm
  obtain ⟨s, hs, hsep⟩ :=
    exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType p
      (Fact.out : p.Prime) (independentPowers F L p)
  have hc : s.card = 1 := by
    have heq : Cardinal.mk (↥(s : Set L)) = 1 := by
      simpa using hs.cardinalMk_eq_trdeg.trans ht
    simpa [Cardinal.mk_fintype] using heq
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp hc
  refine ⟨t, hs.1.transcendental ⟨t, by simp⟩, ?_⟩
  change Algebra.IsSeparable (IntermediateField.adjoin F (↑({t} : Finset L) : Set L)) L at hsep
  rw [Finset.coe_singleton] at hsep
  exact hsep

open scoped TensorProduct IntermediateField
open Polynomial Algebra

private noncomputable def baseChangeRoot (F E : Type) [Field F] [Field E]
    [Algebra F E] (f : F[X][X]) :
    E ⊗[F] AdjoinRoot f ≃ₐ[E]
      AdjoinRoot (f.map (Polynomial.mapRingHom (algebraMap F E))) := by
  let η : E ⊗[F] F[X] ≃ₐ[E] E[X] := (polyEquivTensor' F E).symm
  let i : F[X] →ₐ[F] E ⊗[F] F[X] := Algebra.TensorProduct.includeRight
  let fT : Polynomial (E ⊗[F] F[X]) := f.map i.toRingHom
  let fE : E[X][X] := f.map (Polynomial.mapRingHom (algebraMap F E))
  have hη : η.toRingHom.comp i.toRingHom = Polynomial.mapRingHom (algebraMap F E) := by
    apply RingHom.ext
    intro q
    change η ((1 : E) ⊗ₜ[F] q) = q.map (algebraMap F E)
    simp only [η, coe_polyEquivTensor'_symm, polyEquivTensor_symm_apply_tmul_eq_smul, one_smul]
  have hmap : fT.map η.toRingHom = fE := by
    change (f.map i.toRingHom).map η.toRingHom = fE
    rw [Polynomial.map_map, hη]
  let e1 : E ⊗[F] AdjoinRoot f ≃ₐ[E] AdjoinRoot fT :=
    AdjoinRoot.tensorAlgEquiv (R := F) (T := E) f fT rfl
  let e2 : AdjoinRoot fT ≃ₐ[E] AdjoinRoot fE :=
    AdjoinRoot.mapAlgEquiv η fT fE (by
      change Associated (fT.map η.toRingHom) fE
      rw [hmap])
  exact e1.trans e2

private theorem geometricIrreducibleOfEmbedding (F L : Type) [Field F] [Field L]
    [Algebra F L] [IsDomain (AlgebraicClosure F ⊗[F] L)]
    (f : F[X][X]) (hf : f.Monic)
    (φ : AdjoinRoot f →ₐ[F] L) (hφ : Function.Injective φ) :
    Irreducible (geometricGeneric f) := by
  let E := AlgebraicClosure F
  let B := AdjoinRoot f
  let ψ : E ⊗[F] B →ₐ[F] E ⊗[F] L := Algebra.TensorProduct.map (.id F E) φ
  have hinj : Function.Injective ψ :=
    TensorProduct.map_injective_of_flat_flat (AlgHom.id F E).toLinearMap φ.toLinearMap
      Function.injective_id hφ
  have : IsDomain (E ⊗[F] B) := hinj.isDomain ψ.toRingHom
  let fE : E[X][X] := f.map (Polynomial.mapRingHom (algebraMap F E))
  let e : E ⊗[F] B ≃ₐ[E] AdjoinRoot fE := baseChangeRoot F E f
  have : IsDomain (AdjoinRoot fE) := e.symm.toMulEquiv.isDomain _
  have hp : (Ideal.span ({fE} : Set E[X][X])).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp ‹IsDomain (AdjoinRoot fE)›
  have hfE : fE.Monic := hf.map _
  have hPrime : Prime fE := (Ideal.span_singleton_prime hfE.ne_zero).mp hp
  have hIr := (hfE.irreducible_iff_irreducible_map_fraction_map (K := RatFunc E)).mp
    hPrime.irreducible
  simpa only [fE, geometricGeneric, Polynomial.map_map] using hIr

private theorem integralPrimitive (F L : Type) [Field F] [Field L]
    [Algebra F L] [Algebra F[X] L] [IsScalarTower F F[X] L]
    [Algebra (RatFunc F) L] [IsScalarTower F[X] (RatFunc F) L]
    [FiniteDimensional (RatFunc F) L] [Algebra.IsSeparable (RatFunc F) L] :
    ∃ z : L, IsIntegral F[X] z ∧ (RatFunc F)⟮z⟯ = ⊤ := by
  obtain ⟨z, hz⟩ := Field.exists_primitive_element (RatFunc F) L
  obtain ⟨b, hb⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (Rₘ := RatFunc F) (nonZeroDivisors F[X]) z (Algebra.IsIntegral.isIntegral z)
  refine ⟨b • z, hb, ?_⟩
  rw [← top_le_iff, ← hz, IntermediateField.adjoin_le_iff]
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst x
  let c := algebraMap F[X] (RatFunc F) b
  have hc : c ≠ 0 := RatFunc.algebraMap_ne_zero (nonZeroDivisors.ne_zero b.2)
  have hgen : b • z ∈ (RatFunc F)⟮(b • z : L)⟯ :=
    IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  have hm := mul_mem (IntermediateField.algebraMap_mem ((RatFunc F)⟮(b • z : L)⟯) c⁻¹) hgen
  simpa [Submonoid.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply F[X] (RatFunc F) L,
    ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, c] using hm

theorem planeOfSeparatingProjection (F L : Type) [Field F] [Field L]
    [Algebra F L] [Algebra F[X] L] [IsScalarTower F F[X] L]
    [Algebra (RatFunc F) L] [IsScalarTower F[X] (RatFunc F) L]
    [FiniteDimensional (RatFunc F) L] [Algebra.IsSeparable (RatFunc F) L]
    [IsDomain (AlgebraicClosure F ⊗[F] L)] :
    ∃ f : F[X][X], f.Monic ∧ 0 < f.natDegree ∧
      Irreducible (geometricGeneric f) ∧ (generic f).Separable ∧
      Nonempty (L ≃ₐ[F] AdjoinRoot (generic f)) := by
  have : IsScalarTower F (RatFunc F) L := .to₁₃₄ F F[X] (RatFunc F) L
  obtain ⟨z, hz, hgen⟩ := integralPrimitive F L
  let f := minpoly F[X] z
  have hf : f.Monic := minpoly.monic hz
  have hmp : minpoly (RatFunc F) z = generic f :=
    minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc F) hz
  have hpos : 0 < f.natDegree := by
    rw [← hf.natDegree_map (algebraMap F[X] (RatFunc F))]
    change 0 < (generic f).natDegree
    rw [← hmp]
    exact minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral z)
  have : Module.IsTorsionFree F[X] L := (Module.isTorsionFree_iff_algebraMap_injective (R := F[X]) (A := L)).mpr (by
    rw [IsScalarTower.algebraMap_eq F[X] (RatFunc F) L]
    exact (algebraMap (RatFunc F) L).injective.comp (RatFunc.algebraMap_injective F))
  let e := minpoly.equivAdjoin hz
  let φ := ((Algebra.adjoin F[X] {z}).val.comp e.toAlgHom).restrictScalars F
  have hφ : Function.Injective φ := Subtype.val_injective.comp e.injective
  refine ⟨f, hf, hpos, geometricIrreducibleOfEmbedding F L f hf φ hφ,
    hmp ▸ Algebra.IsSeparable.isSeparable (RatFunc F) z, ?_⟩
  let K := RatFunc F
  let pb : PowerBasis K L :=
    (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral z)).map
      ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv)
  have hp : pb.gen = z := rfl
  let e' : AdjoinRoot (generic f) ≃ₐ[K] L :=
    AdjoinRoot.equiv' (generic f) pb
      (by rw [hp, hmp, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
      (by rw [hp, ← hmp, minpoly.aeval])
  exact ⟨e'.symm.restrictScalars F⟩
open scoped TensorProduct IntermediateField

set_option maxHeartbeats 1000000 in
theorem curvePlaneModel : OMA.R_mo_500472_R1_H1_R1_H1_R1.H1 := by
  intro p _ F _ _ n m r I hI hMax hDim
  let E := AlgebraicClosure F
  let P := MvPolynomial (Fin n) F
  let Q := MvPolynomial (Fin n) E
  let J : Ideal P := Ideal.span (Set.range r)
  let A := P ⧸ J
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) F E
  let i : P →+* E ⊗[F] P := Algebra.TensorProduct.includeRight.toRingHom
  have he : e.toRingHom.comp i = MvPolynomial.map (algebraMap F E) := by
    apply RingHom.ext
    intro a
    change e ((1 : E) ⊗ₜ[F] a) = a.map (algebraMap F E)
    simp [e, MvPolynomial.algebraTensorAlgEquiv_tmul]
  let eA : E ⊗[F] A ≃ₐ[E] Q ⧸ I :=
    (Algebra.TensorProduct.tensorQuotientEquiv (R := F) E P E J).trans
      (Ideal.quotientEquivAlg _ _ e (show I = (J.map i).map e.toRingHom by
        rw [Ideal.map_map, he]
        simp only [J, I, Ideal.map_span, ← Set.range_comp, Function.comp_def] <;> rfl))
  have : IsDomain (Q ⧸ I) := (Ideal.Quotient.isDomain_iff_prime _).mpr hI
  have : IsDomain (E ⊗[F] A) := eA.toMulEquiv.isDomain _
  let inc : A →ₐ[F] E ⊗[F] A := Algebra.TensorProduct.includeRight
  have hInc : Function.Injective inc :=
    Algebra.TensorProduct.includeRight_injective (algebraMap F E).injective
  have : IsDomain A := hInc.isDomain inc.toRingHom
  have hDimB : ringKrullDim (E ⊗[F] A) ≤ 1 := eA.toRingEquiv.ringKrullDim.trans_le hDim
  have hFieldB : ¬ IsField (E ⊗[F] A) := fun h ↦
    hMax ((Ideal.Quotient.maximal_ideal_iff_isField_quotient I).mpr (eA.symm.toMulEquiv.isField h))
  let L := FractionRing A
  obtain ⟨t, ht, hSep⟩ := exists_separating_rational F A hDimB hFieldB p
  have : IsDomain (E ⊗[F] L) := tensorFractionDomain F E A
  let T := RatFunc F
  let j := rationalToSimple F L t ht
  let η : T →ₐ[F] L := (IntermediateField.adjoin F {t}).val.comp j.toAlgHom
  let : Algebra T L := η.toAlgebra
  have : IsScalarTower F T L := .of_algebraMap_eq' η.comp_algebraMap.symm
  let : Algebra F[X] L := (Polynomial.aeval t).toAlgebra
  have : IsScalarTower F F[X] L := .of_algebraMap_eq' (Polynomial.aeval t).comp_algebraMap.symm
  have : IsScalarTower F[X] T L := .of_algebraMap_eq fun x ↦
    (rationalToSimple_algebraMap F L t ht x).symm
  have hCompat : (algebraMap T L).comp j.symm.toRingEquiv.toRingHom =
      (RingEquiv.refl L).toRingHom.comp (algebraMap F⟮t⟯ L) := by
    apply RingHom.ext
    intro x
    change (j (j.symm x) : L) = (x : L)
    rw [j.apply_symm_apply]
  have : Algebra.IsSeparable T L :=
    Algebra.IsSeparable.of_equiv_equiv j.symm.toRingEquiv (RingEquiv.refl L) hCompat
  have : Algebra.EssFiniteType A L := Algebra.EssFiniteType.of_isLocalization L (nonZeroDivisors A)
  have : Algebra.EssFiniteType F L := .comp F A L
  have : Algebra.EssFiniteType T L := .of_comp F T L
  have : FiniteDimensional T L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨f, hf, hPos, hIr, hSep', ⟨eL⟩⟩ := planeOfSeparatingProjection F L
  let ev : P →ₐ[F] AdjoinRoot (generic f) :=
    eL.toAlgHom.comp ((IsScalarTower.toAlgHom F A L).comp (Ideal.Quotient.mkₐ F J))
  let y : Fin n → AdjoinRoot (generic f) := fun i ↦ ev (MvPolynomial.X i)
  have hEval : MvPolynomial.aeval y = ev := by ext i; simp [y]
  refine ⟨f, hf, hPos, hIr, hSep', y, fun i ↦ ?_⟩
  rw [hEval]
  have hi : r i ∈ J := Ideal.subset_span ⟨i, rfl⟩
  change eL (algebraMap A L (Ideal.Quotient.mk J (r i))) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hi, map_zero, map_zero]

end OMA.P_mo_500472_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_500472_R1_H1_R1_H1_R1.H1 :=
  OMA.P_mo_500472_R1_H1_R1_H1_R1_H1.curvePlaneModel
