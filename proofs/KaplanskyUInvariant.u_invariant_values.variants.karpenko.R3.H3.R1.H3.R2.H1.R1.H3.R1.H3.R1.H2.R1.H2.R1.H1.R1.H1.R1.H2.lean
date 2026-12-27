import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib


-- Credit: @bigdegenenergy
-- Rational descent and Clifford base change adapted from the OMA proof
-- KaplanskyUInvariant.u_invariant_values.variants.nine.R3.H4.

namespace OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2

namespace KaplanskyNineWittBaseChange

open TensorProduct QuadraticMap
open scoped TensorProduct

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Invertible (2 : F)]

noncomputable def baseChangeDiagonal {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → F) :
    (QuadraticForm.baseChange E (weightedSumSquares F a)).IsometryEquiv
      (weightedSumSquares E (fun i => algebraMap F E (a i))) where
  toLinearEquiv := TensorProduct.piScalarRight F E E I
  map_app' := by
    have h : (weightedSumSquares E (fun i => algebraMap F E (a i))).comp
        (TensorProduct.piScalarRight F E E I).toLinearMap = QuadraticForm.baseChange E (weightedSumSquares F a) := by
      apply baseChange_ext
      intro v
      simp [weightedSumSquares_apply, Algebra.smul_def, map_sum, map_mul,
        TensorProduct.piScalarRightHom_tmul]
    intro v
    exact congrArg (fun p : QuadraticForm E (E ⊗[F] (I → F)) => p v) h

end KaplanskyNineWittBaseChange

namespace KaplanskyNineCliffordIndex

open TensorProduct
open scoped TensorProduct

/-- Over an infinite field, a polynomial tensor product with a division
algebra has no zero divisors. Nonzero coordinates from two factors can be
kept simultaneously nonzero by evaluating at a suitable base-field point. -/
theorem noZeroDivisors_polynomialTensor {F D J : Type*}
    [Field F] [Infinite F] [DivisionRing D] [Algebra F D] [FiniteDimensional F D] :
    NoZeroDivisors (MvPolynomial J F ⊗[F] D) := by
  classical
  let R := MvPolynomial J F
  let ι := Module.Free.ChooseBasisIndex F D
  let b : Module.Basis ι F D := Module.Free.chooseBasis F D
  let _ : Fintype ι := Fintype.ofFinite ι
  let c := b.baseChange R
  let specialize (p : J → F) : R ⊗[F] D →ₐ[F] D :=
    (Algebra.TensorProduct.lid F D).toAlgHom.comp
      (Algebra.TensorProduct.map (MvPolynomial.aeval p) (AlgHom.id F D))
  have eval_coeff (p : J → F) (z : R ⊗[F] D) (i : ι) :
      b.repr (specialize p z) i = MvPolynomial.eval p (c.repr z i) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul r d =>
      change b.repr (MvPolynomial.eval p r • d) i =
        MvPolynomial.eval p ((b.baseChange R).repr (r ⊗ₜ[F] d) i)
      rw [Module.Basis.baseChange_repr_tmul, MvPolynomial.smul_eval, map_smul,
        Finsupp.smul_apply, smul_eq_mul, mul_comm]
    | add x y hx hy => simp [map_add, hx, hy]
  have coord (z : R ⊗[F] D) (hz : z ≠ 0) : ∃ i, c.repr z i ≠ 0 := by
    by_contra! h
    apply hz
    apply c.repr.injective
    ext i
    simp [h]
  constructor
  intro x y hxy
  by_contra! hn
  obtain ⟨i, hi⟩ := coord x hn.1
  obtain ⟨j, hj⟩ := coord y hn.2
  let r := c.repr x i * c.repr y j
  obtain ⟨p, hp⟩ : ∃ p : J → F, MvPolynomial.eval p r ≠ 0 := by
    by_contra! h
    exact (mul_ne_zero hi hj) (MvPolynomial.funext fun p => by rw [map_zero]; exact h p)
  have hpx : specialize p x ≠ 0 := by
    intro hz
    have he := eval_coeff p x i
    rw [hz, map_zero, Finsupp.zero_apply] at he
    exact hp (by simp [r, ← he])
  have hpy : specialize p y ≠ 0 := by
    intro hz
    have he := eval_coeff p y j
    rw [hz, map_zero, Finsupp.zero_apply] at he
    exact hp (by simp [r, ← he])
  exact (mul_ne_zero hpx hpy) (by simpa only [map_mul, map_zero] using congrArg (specialize p) hxy)

/-- A division algebra stays division over a multivariate rational function
field over an infinite base field. -/
theorem isUnit_rationalFunction_tensor {F E D J : Type*}
    [Field F] [Infinite F] [Field E] [Algebra F E]
    [Algebra (MvPolynomial J F) E] [IsScalarTower F (MvPolynomial J F) E]
    [IsFractionRing (MvPolynomial J F) E]
    [DivisionRing D] [Algebra F D] [FiniteDimensional F D] :
    ∀ x : E ⊗[F] D, x ≠ 0 → IsUnit x := by
  classical
  let R := MvPolynomial J F
  let T := R ⊗[F] D
  let A := E ⊗[F] D
  let _ : NoZeroDivisors T := noZeroDivisors_polynomialTensor
  let ι := Module.Free.ChooseBasisIndex F D
  let b : Module.Basis ι F D := Module.Free.chooseBasis F D
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : FiniteDimensional E A := Module.Finite.of_basis (b.baseChange E)
  let f : T →ₐ[F] A :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom F R E) (AlgHom.id F D)
  have hf : Function.Injective f := by
    have hmap : f.toLinearMap = ((IsScalarTower.toAlgHom F R E).toLinearMap).rTensor D := by
      ext r d
      rfl
    have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := D)
      (IsScalarTower.toAlgHom F R E).toLinearMap (IsFractionRing.injective R E)
    rw [← hmap] at hinj
    exact hinj
  have clear (x : A) : ∃ d : E, d ≠ 0 ∧ ∃ z : T, f z = d • x := by
    let v (i : ι) := (b.baseChange E).repr x i
    let S := nonZeroDivisors R
    let d := IsLocalization.commonDenom S Finset.univ v
    let r (i : ι) := IsLocalization.integerMultiple S Finset.univ v ⟨i, Finset.mem_univ i⟩
    have hr (i : ι) : algebraMap R E (r i) = algebraMap R E (d : R) * v i := by
      simpa only [r, d, S, Submonoid.smul_def, Algebra.smul_def] using
        IsLocalization.map_integerMultiple S Finset.univ v ⟨i, Finset.mem_univ i⟩
    refine ⟨algebraMap R E (d : R),
      (map_ne_zero_iff _ (IsFractionRing.injective R E)).2 (nonZeroDivisors.ne_zero d.2),
      ∑ i, r i ⊗ₜ[F] b i, ?_⟩
    have hterm (i : ι) : f (r i ⊗ₜ[F] b i) =
        algebraMap R E (d : R) • (v i • (b.baseChange E) i) := by
      change algebraMap R E (r i) ⊗ₜ[F] b i = _
      rw [hr, Module.Basis.baseChange_apply, smul_tmul', smul_tmul']
      simp
    simp only [map_sum, hterm, ← Finset.smul_sum, v, (b.baseChange E).sum_repr]
  let _ : NoZeroDivisors A := ⟨by
    intro x y hxy
    obtain ⟨d, hd, z, hz⟩ := clear x
    obtain ⟨e, he, w, hw⟩ := clear y
    have hp : z * w = 0 := by
      apply hf
      rw [map_mul, hz, hw, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hxy, smul_zero,
        smul_zero, map_zero]
    rcases mul_eq_zero.mp hp with h | h
    · exact Or.inl ((smul_eq_zero.mp (hz.symm.trans (h ▸ map_zero f))).resolve_left hd)
    · exact Or.inr ((smul_eq_zero.mp (hw.symm.trans (h ▸ map_zero f))).resolve_left he)⟩
  let _ : IsDomain A := NoZeroDivisors.to_isDomain A
  let _ : DivisionRing A := divisionRingOfFiniteDimensional E A
  intro x hx
  exact isUnit_iff_ne_zero.mpr hx

/-- A division algebra stays division under a unirational extension, meaning
a field extension embedded in a purely transcendental extension. -/
theorem isUnit_unirational_tensor {F E G D J : Type*}
    [Field F] [Infinite F] [Field E] [Algebra F E] [Field G] [Algebra F G]
    [Algebra (MvPolynomial J F) G] [IsScalarTower F (MvPolynomial J F) G]
    [IsFractionRing (MvPolynomial J F) G]
    [DivisionRing D] [Algebra F D] [FiniteDimensional F D] (emb : E →ₐ[F] G) :
    ∀ x : E ⊗[F] D, x ≠ 0 → IsUnit x := by
  let A := E ⊗[F] D
  let f : A →ₐ[F] G ⊗[F] D := Algebra.TensorProduct.map emb (AlgHom.id F D)
  have hf : Function.Injective f := by
    have hmap : f.toLinearMap = emb.toLinearMap.rTensor D := by
      ext r d
      rfl
    have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := D)
      emb.toLinearMap emb.injective
    rw [← hmap] at hinj
    exact hinj
  let _ : NoZeroDivisors A := ⟨by
    intro x y hxy
    by_cases hx : x = 0
    · exact Or.inl hx
    · right
      have hfx : f x ≠ 0 := by simpa only [map_zero] using hf.ne hx
      obtain ⟨u, hu⟩ := isUnit_rationalFunction_tensor (J := J) (f x) hfx
      have hp : (↑u : G ⊗[F] D) * f y = 0 := by
        rw [hu, ← map_mul, hxy, map_zero]
      have hz : f y = 0 := by
        have h := congrArg (fun t => (↑u⁻¹ : G ⊗[F] D) * t) hp
        simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using h
      exact hf (hz.trans (map_zero f).symm)⟩
  let _ : IsDomain A := NoZeroDivisors.to_isDomain A
  let _ : FiniteDimensional E A :=
    Module.Finite.of_basis ((Module.Free.chooseBasis F D).baseChange E)
  let _ : DivisionRing A := divisionRingOfFiniteDimensional E A
  intro x hx
  exact isUnit_iff_ne_zero.mpr hx

end KaplanskyNineCliffordIndex

namespace KaplanskyNineEvenCliffordBaseChange

open CliffordAlgebra TensorProduct
open scoped TensorProduct

variable {F V : Type*} [Field F] [Invertible (2 : F)] [AddCommGroup V] [Module F V]

private theorem eq_of_add_self_eq_add_self {K M : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup M] [Module K M] {x y : M} (h : x + x = y + y) : x = y := by
  rw [← two_smul K, ← two_smul K] at h
  exact (smul_right_injective _ (Invertible.ne_zero (2 : K))) h

private noncomputable def evenProjection (q : QuadraticForm F V) :
    CliffordAlgebra q →ₗ[F] CliffordAlgebra.even q :=
  (LinearMap.fst F (evenOdd q 0) (evenOdd q 1)).comp
    (Submodule.prodEquivOfIsCompl (evenOdd q 0) (evenOdd q 1) (evenOdd_isCompl q)).symm.toLinearMap

omit [Invertible (2 : F)] in
private theorem evenProjection_left (q : QuadraticForm F V) (x : even q) :
    evenProjection q (x : CliffordAlgebra q) = x := by
  let y : evenOdd q 0 := ⟨x.val, x.2⟩
  exact congrArg Prod.fst (Submodule.prodEquivOfIsCompl_symm_apply_left
    (evenOdd q 0) (evenOdd q 1) (evenOdd_isCompl q) y)

omit [Invertible (2 : F)] in
private theorem evenProjection_double (q : QuadraticForm F V) (x : CliffordAlgebra q) :
    (↑(evenProjection q x) : CliffordAlgebra q) + ↑(evenProjection q x) = x + involute x := by
  let e := Submodule.prodEquivOfIsCompl (evenOdd q 0) (evenOdd q 1) (evenOdd_isCompl q)
  obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective x
  have h : evenProjection q (e (u, v)) = u := by
    change (e.symm (e (u, v))).1 = u
    rw [e.symm_apply_apply]
  rw [h, Submodule.coe_prodEquivOfIsCompl', map_add,
    involute_eq_of_mem_even u.2, involute_eq_of_mem_odd v.2]
  abel

/-- In characteristic different from two, the even algebra is the fixed
subalgebra of the grading involution. -/
theorem mem_even_iff_involute_eq (q : QuadraticForm F V) (x : CliffordAlgebra q) :
    x ∈ even q ↔ involute x = x := by
  constructor
  · exact fun h => involute_eq_of_mem_even h
  · intro h
    have hd := evenProjection_double q x
    rw [h] at hd
    have he : (↑(evenProjection q x) : CliffordAlgebra q) = x :=
      eq_of_add_self_eq_add_self (K := F) hd
    exact he ▸ (evenProjection q x).2

omit [Invertible (2 : F)] in
private theorem isometry_involute {W : Type*} [AddCommGroup W] [Module F W]
    {q : QuadraticForm F V} {r : QuadraticForm F W} (e : q.IsometryEquiv r)
    (x : CliffordAlgebra q) :
    equivOfIsometry e (involute x) = involute (equivOfIsometry e x) := by
  let f := (equivOfIsometry e).toAlgHom
  have h : f.comp involute = involute.comp f := by
    apply CliffordAlgebra.hom_ext
    ext v
    change equivOfIsometry e (involute (ι q v)) = involute (equivOfIsometry e (ι q v))
    simp [equivOfIsometry_apply, map_apply_ι]
  exact AlgHom.congr_fun h x

/-- An isometry of forms induces an algebra equivalence of their even
Clifford algebras. -/
noncomputable def evenEquivOfIsometry {W : Type*} [AddCommGroup W] [Module F W]
    {q : QuadraticForm F V} {r : QuadraticForm F W} (e : q.IsometryEquiv r) :
    even q ≃ₐ[F] even r := by
  let f := equivOfIsometry e
  have hf (x : even q) : f x.val ∈ even r := by
    apply (mem_even_iff_involute_eq _ _).2
    rw [← isometry_involute e, involute_eq_of_mem_even x.2]
  let g := (f.toAlgHom.comp (even q).val).codRestrict (even r) hf
  apply AlgEquiv.ofBijective g
  constructor
  · intro x y h
    apply Subtype.ext
    apply f.injective
    exact congrArg Subtype.val h
  · intro y
    have hy : f.symm y.val ∈ even q := by
      apply (mem_even_iff_involute_eq _ _).2
      rw [show f.symm = equivOfIsometry e.symm from equivOfIsometry_symm e,
        ← isometry_involute e.symm, involute_eq_of_mem_even y.2]
    exact ⟨⟨f.symm y.val, hy⟩, Subtype.ext (f.apply_symm_apply _)⟩

private def evenHomScale (q r : QuadraticForm F V) (u : F) (hu : u ≠ 0)
    (hr : r = u • q) : even q →ₐ[F] even r :=
  even.lift q
    { bilin := u⁻¹ • (even.ι r).bilin
      contract := fun x => by
        change u⁻¹ • (even.ι r).bilin x x = _
        rw [(even.ι r).contract, hr]
        change u⁻¹ • algebraMap F (even (u • q)) (u * q x) =
          algebraMap F (even (u • q)) (q x)
        rw [Algebra.smul_def, ← map_mul, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]
      contract_mid := fun x y z => by
        change (u⁻¹ • (even.ι r).bilin x y) * (u⁻¹ • (even.ι r).bilin y z) =
          q y • (u⁻¹ • (even.ι r).bilin x z)
        rw [smul_mul_smul_comm, (even.ι r).contract_mid, hr]
        change (u⁻¹ * u⁻¹) • ((u * q y) • (even.ι (u • q)).bilin x z) =
          q y • (u⁻¹ • (even.ι (u • q)).bilin x z)
        rw [smul_smul, smul_smul]
        congr 1
        field_simp }

omit [Invertible (2 : F)] in
private theorem evenHomScale_ι (q r : QuadraticForm F V) (u : F) (hu : u ≠ 0)
    (hr : r = u • q) (x y : V) :
    evenHomScale q r u hu hr ((even.ι q).bilin x y) = u⁻¹ • (even.ι r).bilin x y :=
  even.lift_ι _ _ _ _

omit [Invertible (2 : F)] in
private theorem evenHomScale_inverse (q r : QuadraticForm F V) (u v : F)
    (hu : u ≠ 0) (hv : v ≠ 0) (hr : r = u • q) (hq : q = v • r)
    (huv : u * v = 1) :
    (evenHomScale r q v hv hq).comp (evenHomScale q r u hu hr) = AlgHom.id F _ := by
  apply even.algHom_ext
  apply EvenHom.ext
  ext x y : 2
  change evenHomScale r q v hv hq (evenHomScale q r u hu hr ((even.ι q).bilin x y)) =
    (even.ι q).bilin x y
  rw [evenHomScale_ι, map_smul, evenHomScale_ι, smul_smul, ← mul_inv, huv, inv_one, one_smul]

/-- Multiplying a quadratic form by a nonzero scalar preserves its even
Clifford algebra. -/
noncomputable def evenEquivOfScale (q : QuadraticForm F V) (u : F) (hu : u ≠ 0) :
    even q ≃ₐ[F] even (u • q) := by
  have hq : q = u⁻¹ • (u • q) := by rw [smul_smul, inv_mul_cancel₀ hu, one_smul]
  let h := evenHomScale q (u • q) u hu rfl
  let g := evenHomScale (u • q) q u⁻¹ (inv_ne_zero hu) hq
  exact AlgEquiv.ofAlgHom h g
    (evenHomScale_inverse _ _ _ _ (inv_ne_zero hu) hu hq rfl (inv_mul_cancel₀ hu))
    (evenHomScale_inverse _ _ _ _ hu (inv_ne_zero hu) rfl hq (mul_inv_cancel₀ hu))

variable {E : Type*} [Field E] [Algebra F E] [Invertible (2 : E)]

/-- The even Clifford algebra of a scalar-extended form is the scalar
extension of its even Clifford algebra. -/
noncomputable def evenEquivBaseChange (q : QuadraticForm F V) :
    (E ⊗[F] even q) ≃ₐ[E] even (q.baseChange E) := by
  let f : E ⊗[F] even q →ₐ[E] E ⊗[F] CliffordAlgebra q :=
    Algebra.TensorProduct.map (AlgHom.id E E) (even q).val
  let σ : E ⊗[F] CliffordAlgebra q →ₗ[E] E ⊗[F] CliffordAlgebra q :=
    TensorProduct.AlgebraTensorModule.map (LinearMap.id : E →ₗ[E] E) involute.toLinearMap
  let p : E ⊗[F] CliffordAlgebra q →ₗ[E] E ⊗[F] even q :=
    TensorProduct.AlgebraTensorModule.map (LinearMap.id : E →ₗ[E] E) (evenProjection q)
  have hleft (z : E ⊗[F] even q) : p (f z) = z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a x => simp [f, p, evenProjection_left]
    | add x y hx hy => simp [map_add, hx, hy]
  have hfixed (z : E ⊗[F] even q) : σ (f z) = f z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
      have hx : involute (x : CliffordAlgebra q) = x := involute_eq_of_mem_even x.2
      simp [f, σ, hx]
    | add x y hx hy => simp [map_add, hx, hy]
  have hdouble (z : E ⊗[F] CliffordAlgebra q) : f (p z) + f (p z) = z + σ z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
      simp only [f, p, σ, TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Subalgebra.val_apply,
        AlgHom.toLinearMap_apply, ← TensorProduct.tmul_add, evenProjection_double]
    | add x y hx hy =>
      simp only [map_add] at *
      calc
        _ = (f (p x) + f (p x)) + (f (p y) + f (p y)) := by abel
        _ = _ := by rw [hx, hy]; abel
  have hcommute (x : CliffordAlgebra (q.baseChange E)) :
      toBaseChange E q (involute x) = σ (toBaseChange E q x) := by
    exact toBaseChange_involute E q x
  let g := (ofBaseChange E q).comp f
  have hg (z : E ⊗[F] even q) : g z ∈ even (q.baseChange E) := by
    apply (mem_even_iff_involute_eq _ _).2
    apply (equivBaseChange E q).injective
    change toBaseChange E q (involute (ofBaseChange E q (f z))) =
      toBaseChange E q (ofBaseChange E q (f z))
    rw [hcommute, toBaseChange_ofBaseChange, hfixed]
  let g' := g.codRestrict (even (q.baseChange E)) hg
  apply AlgEquiv.ofBijective g'
  constructor
  · intro x y h
    have he := congrArg (fun z : even (q.baseChange E) => toBaseChange E q z.val) h
    change toBaseChange E q (ofBaseChange E q (f x)) =
      toBaseChange E q (ofBaseChange E q (f y)) at he
    rw [toBaseChange_ofBaseChange, toBaseChange_ofBaseChange] at he
    simpa only [hleft] using congrArg p he
  · intro x
    let z := toBaseChange E q (x : CliffordAlgebra (q.baseChange E))
    have hz : σ z = z := by
      rw [← hcommute, involute_eq_of_mem_even x.2]
    have hd := hdouble z
    rw [hz] at hd
    have he := eq_of_add_self_eq_add_self (K := E) hd
    refine ⟨p z, Subtype.ext ?_⟩
    change ofBaseChange E q (f (p z)) = x.val
    rw [he]
    exact ofBaseChange_toBaseChange E q x.val

/-- Base change for the diagonal forms used by the reductions. -/
noncomputable def evenDiagonalEquivBaseChange {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → F) :
    (E ⊗[F] even (QuadraticMap.weightedSumSquares F a)) ≃ₐ[E]
      even (QuadraticMap.weightedSumSquares E (fun i => algebraMap F E (a i))) :=
  (evenEquivBaseChange (E := E) (QuadraticMap.weightedSumSquares F a)).trans
    (evenEquivOfIsometry (KaplanskyNineWittBaseChange.baseChangeDiagonal (E := E) a))

end KaplanskyNineEvenCliffordBaseChange

namespace KaplanskyNineSkewPolynomial

open Polynomial
open scoped Polynomial

variable {D B I : Type*} [DivisionRing D] [Ring B]

/-- Over a division ring, two polynomials in a central variable generate a
principal right ideal. -/
private theorem right_span_generator (d n : D[X]) (hd : d ≠ 0) :
    ∃ p a b : D[X], p ≠ 0 ∧ p = d * a + n * b ∧
      ∀ x y : D[X], ∃ z : D[X], d * x + n * y = p * z := by
  classical
  let S : Set D[X] := {p | p ≠ 0 ∧ ∃ a b, p = d * a + n * b}
  have hS : S.Nonempty := ⟨d, hd, 1, 0, by simp⟩
  obtain ⟨q, hq, hmin⟩ := (measure (fun p : D[X] => p.natDegree)).wf.has_min S hS
  obtain ⟨hq0, a, b, hab⟩ := hq
  let c := C q.leadingCoeff⁻¹
  let p := q * c
  have hlead : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
  have hc : q.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero hlead
  have hp : p.Monic := by
    change (q * c).leadingCoeff = 1
    rw [leadingCoeff_mul_C_of_isUnit (isUnit_iff_ne_zero.mpr hc), mul_inv_cancel₀ hlead]
  have hpdeg : p.natDegree = q.natDegree := natDegree_mul_C hc
  have hrep : p = d * (a * c) + n * (b * c) := by
    change q * c = _
    rw [hab, add_mul, mul_assoc, mul_assoc]
  refine ⟨p, a * c, b * c, hp.ne_zero, hrep, fun x y => ?_⟩
  let r := d * x + n * y
  let z := r /ₘ p
  have hdiv : r %ₘ p + p * z = r := modByMonic_add_div r p
  have hvanish : r %ₘ p = 0 := by
    by_contra hrem
    have hremdeg := degree_modByMonic_lt r hp
    rw [degree_eq_natDegree hrem, degree_eq_natDegree hp.ne_zero,
      Nat.cast_lt, hpdeg] at hremdeg
    apply hmin _ (show r %ₘ p ∈ S from ⟨hrem, x - (a * c) * z, y - (b * c) * z, ?_⟩)
    · exact hremdeg
    · calc
        r %ₘ p = r - p * z := eq_sub_of_add_eq hdiv
        _ = d * (x - (a * c) * z) + n * (y - (b * c) * z) := by
          rw [hrep]
          dsimp [r]
          noncomm_ring
  exact ⟨z, by simpa only [hvanish, zero_add] using hdiv.symm⟩

/-- A central denominator for a square-central rational element can be removed
by a common conjugation, preserving integrality of constant anticommuting
elements. The two generators are the denominator and its product with the
rational element. -/
theorem conjugate_into_polynomials
    (f : D[X] →+* B) (w : B) (k : D[X]) (hw : w * w = f k)
    (d n : D[X]) (hd : d ≠ 0) (hdc : ∀ z : B, Commute (f d) z)
    (hn : w * f d = f n) (y : I → D[X])
    (hy : ∀ i, f (y i) * w = -(w * f (y i))) :
    ∃ (p u : D[X]) (v : I → D[X]), p ≠ 0 ∧
      w * f p = f p * f u ∧ ∀ i, f (y i) * f p = f p * f (v i) := by
  classical
  obtain ⟨p, a, b, hp, hrep, hdiv⟩ := right_span_generator d n hd
  have hright : ∀ g x y' : D[X], g = d * x + n * y' → ∃ z, f g = f p * f z := by
    intro g x y' hg
    obtain ⟨z, hz⟩ := hdiv x y'
    exact ⟨z, by rw [hg, hz, map_mul]⟩
  have hwN : w * f n = f d * f k := by
    rw [← hn, ← mul_assoc, hw, (hdc (f k)).eq]
  have hW : w * f p = f (d * (k * b) + n * a) := by
    rw [hrep]
    simp only [map_add, map_mul, mul_add, ← mul_assoc, hn, hwN]
    abel
  obtain ⟨u, hu⟩ := hright _ (k * b) a rfl
  have hY (i : I) : ∃ v, f (y i) * f p = f p * f v := by
    let c := y i
    have hN : f c * f n = -(f n * f c) := by
      rw [← hn, ← mul_assoc, hy i, neg_mul, mul_assoc, ← (hdc (f c)).eq, ← mul_assoc]
    have h : f c * f p = f (d * (c * a) + n * (-(c * b))) := by
      rw [hrep]
      simp only [map_add, map_mul, map_neg, mul_add, ← mul_assoc, ← (hdc (f c)).eq, hN,
        neg_mul, mul_neg]
    obtain ⟨v, hv⟩ := hright _ (c * a) (-(c * b)) rfl
    exact ⟨v, h.trans hv⟩
  choose v hv using hY
  exact ⟨p, u, v, hp, hW.trans hu, hv⟩

private theorem coefficients_of_polynomial_roots (a b : D) (c : I → D)
    (U : D[X]) (V : I → D[X])
    (hUs : U * U = C b * X ^ 2 + C a)
    (hVs : ∀ i, V i * V i = C (c i))
    (hVU : ∀ i, V i * U = -(U * V i))
    (hVV : ∀ i j, i ≠ j → V i * V j = -(V j * V i)) :
    ∃ (u v : D) (y' : I → D),
      u * u = a ∧ v * v = b ∧ u * v = -(v * u) ∧
      (∀ i, y' i * y' i = c i) ∧
      (∀ i, y' i * u = -(u * y' i) ∧ y' i * v = -(v * y' i)) ∧
      ∀ i j, i ≠ j → y' i * y' j = -(y' j * y' i) := by
  have hUdeg : U.natDegree ≤ 1 := by
    by_cases h : U = 0
    · simp [h]
    have hd := natDegree_add_le (C b * X ^ 2) (C a)
    have hbdeg := natDegree_C_mul_X_pow_le b 2
    rw [← hUs, natDegree_mul (by exact h) (by exact h)] at hd
    simp only [natDegree_C, Nat.max_zero] at hd
    omega
  have hVconst (i : I) : V i = C ((V i).coeff 0) := by
    by_cases h : V i = 0
    · simp [h]
    apply eq_C_of_natDegree_eq_zero
    have hd := congrArg natDegree (hVs i)
    rw [natDegree_mul h h, natDegree_C] at hd
    omega
  let u := U.coeff 0
  let v := U.coeff 1
  let y' (i : I) := (V i).coeff 0
  have hUs0 := congrArg (fun P : D[X] => P.coeff 0) hUs
  have hUs1 := congrArg (fun P : D[X] => P.coeff 1) hUs
  have hUs2 := congrArg (fun P : D[X] => P.coeff 2) hUs
  have hU2 : U.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨u, v, y', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [u, coeff_mul, Finset.Nat.antidiagonal_zero] using hUs0
  · simpa [v, coeff_mul, Finset.Nat.antidiagonal_succ, hU2] using hUs2
  · apply eq_neg_of_add_eq_zero_left
    simpa [u, v, coeff_mul, Finset.Nat.antidiagonal_succ, add_comm (U.coeff 1 * U.coeff 0)]
      using hUs1
  · intro i
    have h := congrArg (fun P : D[X] => P.coeff 0) (hVs i)
    rw [hVconst i] at h
    simpa [y'] using h
  · intro i
    have h₀ := congrArg (fun P : D[X] => P.coeff 0) (hVU i)
    have h₁ := congrArg (fun P : D[X] => P.coeff 1) (hVU i)
    rw [hVconst i] at h₀ h₁
    exact ⟨by simpa [u, y', coeff_C_mul, coeff_mul_C] using h₀,
      by simpa [v, y', coeff_C_mul, coeff_mul_C] using h₁⟩
  · intro i j hij
    have h := congrArg (fun P : D[X] => P.coeff 0) (hVV i j hij)
    rw [hVconst i, hVconst j] at h
    simpa [y'] using h

/-- Descend across a single rational variable. The coefficient of its square
becomes a new anticommuting generator, and the remaining central part stays
represented by a square. Existing generators are carried along. -/
theorem peel_variable [NoZeroDivisors B]
    (f : D[X] →+* B) (hf : Function.Injective f) (w : B) (a b : D)
    (hw : w * w = f (C b * X ^ 2 + C a))
    (hwc : ∀ z : B, Commute (f (C b * X ^ 2 + C a)) z)
    (d n : D[X]) (hd : d ≠ 0) (hdc : ∀ z : B, Commute (f d) z)
    (hn : w * f d = f n)
    (y : I → D) (c : I → D)
    (hys : ∀ i, y i * y i = c i)
    (hyc : ∀ i (z : B), Commute (f (C (c i))) z)
    (hyw : ∀ i, f (C (y i)) * w = -(w * f (C (y i))))
    (hyy : ∀ i j, i ≠ j → y i * y j = -(y j * y i)) :
    ∃ (u v : D) (y' : I → D),
      u * u = a ∧ v * v = b ∧ u * v = -(v * u) ∧
      (∀ i, y' i * y' i = c i) ∧
      (∀ i, y' i * u = -(u * y' i) ∧ y' i * v = -(v * y' i)) ∧
      ∀ i j, i ≠ j → y' i * y' j = -(y' j * y' i) := by
  obtain ⟨p, U, V, hp, hU, hV⟩ := conjugate_into_polynomials f w _ hw d n hd hdc hn (fun i => C (y i)) hyw
  have hP : f p ≠ 0 := (map_ne_zero_iff f hf).2 hp
  have cancel {x y : B} (h : f p * x = f p * y) : x = y := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show f p * (x - y) = 0 by rw [mul_sub, h, sub_self])).resolve_left hP
  have transport_square (x : B) (Y k : D[X])
      (hx : x * f p = f p * f Y) (hs : x * x = f k)
      (hc : Commute (f k) (f p)) : Y * Y = k := by
    apply hf
    apply cancel
    rw [map_mul, ← mul_assoc, ← hx, mul_assoc, ← hx, ← mul_assoc, hs, hc.eq]
  have transport_anti (x y₀ : B) (Y Z : D[X])
      (hx : x * f p = f p * f Y) (hy : y₀ * f p = f p * f Z)
      (ha : x * y₀ = -(y₀ * x)) : Y * Z = -(Z * Y) := by
    apply hf
    apply cancel
    rw [map_neg, map_mul, map_mul, mul_neg, ← mul_assoc, ← mul_assoc, ← hx, ← hy,
      mul_assoc, mul_assoc, ← hy, ← hx, ← mul_assoc, ← mul_assoc, ← neg_mul, ← ha]
  have hUs := transport_square w U _ hU hw (hwc _)
  have hVs (i : I) : V i * V i = C (c i) := by
    apply transport_square _ _ _ (hV i) _ (hyc i _)
    rw [← map_mul, ← map_mul, hys]
  have hVU (i : I) : V i * U = -(U * V i) :=
    transport_anti _ _ _ _ (hV i) hU (hyw i)
  have hVV (i j : I) (hij : i ≠ j) : V i * V j = -(V j * V i) := by
    apply transport_anti _ _ _ _ (hV i) (hV j)
    rw [← map_mul, ← map_mul, ← map_mul, ← map_neg, hyy i j hij, map_neg, map_mul]
  exact coefficients_of_polynomial_roots a b c U V hUs hVs hVU hVV

/-- A finite anticommuting family of elements with central polynomial
squares can be conjugated into the coefficient-polynomial ring. -/
theorem simultaneous_polynomial_roots [Fintype I]
    (f : D[X] →+* B) (hf : Function.Injective f)
    (units : ∀ z : B, z ≠ 0 → IsUnit z)
    (denom : ∀ w : B, ∃ d n : D[X], d ≠ 0 ∧
      (∀ z : B, Commute (f d) z) ∧ w * f d = f n)
    (x : I → B) (P : I → D[X])
    (hs : ∀ i, x i * x i = f (P i))
    (hc : ∀ i z, Commute (f (P i)) z)
    (ha : ∀ i j, i ≠ j → x i * x j = -(x j * x i)) :
    ∃ (y : I → D[X]), (∀ i, y i * y i = P i) ∧
      ∀ i j, i ≠ j → y i * y j = -(y j * y i) := by
  classical
  have integrate (s : Finset I) : ∃ x' : I → B,
      (∀ i, x' i * x' i = f (P i)) ∧
      (∀ i j, i ≠ j → x' i * x' j = -(x' j * x' i)) ∧
      ∀ j ∈ s, ∃ Q : D[X], f Q = x' j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x, hs, ha, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨x', hs', ha', hx'⟩ := ih
      obtain ⟨d, n, hd, hdc, hn⟩ := denom (x' i)
      have hpol (j : s) : ∃ Q : D[X], f Q = x' j := hx' j j.property
      choose y hy using hpol
      have hanti (j : s) : f (y j) * x' i = -(x' i * f (y j)) := by
        rw [hy j]
        exact ha' j i (fun h => hi (h ▸ j.property))
      obtain ⟨p, u, v, hp, hu, hv⟩ :=
        conjugate_into_polynomials f _ _ (hs' i) d n hd hdc hn y hanti
      have hp' : f p ≠ 0 := (map_ne_zero_iff f hf).mpr hp
      obtain ⟨t, ht⟩ := units (f p) hp'
      let transform (w : B) : B := (↑t⁻¹ : B) * w * (↑t : B)
      have hmul (a b : B) : transform a * transform b = transform (a * b) := by
        simp only [transform, mul_assoc]
        rw [← mul_assoc (↑t : B) (↑t⁻¹ : B), Units.mul_inv, one_mul]
      have hcentral (i : I) : transform (f (P i)) = f (P i) := by
        dsimp [transform]
        rw [mul_assoc, (hc i _).eq, ← mul_assoc, Units.inv_mul, one_mul]
      have hneg (w : B) : transform (-w) = -(transform w) := by
        simp [transform]
      have hnorm (w : B) (Q : D[X]) (h : w * f p = f p * f Q) : f Q = transform w := by
        dsimp [transform]
        rw [← ht] at h
        rw [mul_assoc, h, ← mul_assoc, Units.inv_mul, one_mul]
      refine ⟨transform ∘ x', ?_, ?_, ?_⟩
      · intro j
        change transform (x' j) * transform (x' j) = _
        rw [hmul, hs' j, hcentral]
      · intro j k hjk
        change transform (x' j) * transform (x' k) = -(transform (x' k) * transform (x' j))
        rw [hmul, hmul, ha' j k hjk, hneg]
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact ⟨u, hnorm _ _ hu⟩
        · have ht := hv ⟨j, hjs⟩
          rw [hy ⟨j, hjs⟩] at ht
          exact ⟨v ⟨j, hjs⟩, hnorm _ _ ht⟩
  obtain ⟨x', hs', ha', hx'⟩ := integrate Finset.univ
  choose y hy using fun i => hx' i (Finset.mem_univ i)
  refine ⟨y, ?_, ?_⟩
  · intro i
    apply hf
    rw [map_mul, hy, hs']
  · intro i j hij
    apply hf
    rw [map_mul, map_neg, map_mul, hy, hy, ha' i j hij]

/-- Descend across one variable while carrying a finite family of
anticommuting rational elements whose squares are constant in that variable. -/
theorem peel_rational_family [Fintype I]
    (f : D[X] →+* B) (hf : Function.Injective f)
    (units : ∀ z : B, z ≠ 0 → IsUnit z)
    (denom : ∀ w : B, ∃ d n : D[X], d ≠ 0 ∧
      (∀ z : B, Commute (f d) z) ∧ w * f d = f n)
    (w : B) (a b : D)
    (hw : w * w = f (C b * X ^ 2 + C a))
    (hwc : ∀ z : B, Commute (f (C b * X ^ 2 + C a)) z)
    (y : I → B) (c : I → D)
    (hys : ∀ i, y i * y i = f (C (c i)))
    (hyc : ∀ i (z : B), Commute (f (C (c i))) z)
    (hyw : ∀ i, y i * w = -(w * y i))
    (hyy : ∀ i j, i ≠ j → y i * y j = -(y j * y i)) :
    ∃ (u v : D) (y' : I → D),
      u * u = a ∧ v * v = b ∧ u * v = -(v * u) ∧
      (∀ i, y' i * y' i = c i) ∧
      (∀ i, y' i * u = -(u * y' i) ∧ y' i * v = -(v * y' i)) ∧
      ∀ i j, i ≠ j → y' i * y' j = -(y' j * y' i) := by
  let x : Option I → B := fun i => i.elim w y
  let P : Option I → D[X] := fun i => i.elim (C b * X ^ 2 + C a) (fun j => C (c j))
  have hs : ∀ i, x i * x i = f (P i) := by
    rintro (_ | i)
    · exact hw
    · exact hys i
  have hc : ∀ i z, Commute (f (P i)) z := by
    rintro (_ | i)
    · exact hwc
    · exact hyc i
  have ha : ∀ i j, i ≠ j → x i * x j = -(x j * x i) := by
    rintro (_ | i) (_ | j) h
    · exact (h rfl).elim
    · change w * y j = -(y j * w)
      rw [hyw j, neg_neg]
    · exact hyw i
    · exact hyy i j (fun hij => h (congrArg some hij))
  obtain ⟨Q, hQsq, hQanti⟩ := simultaneous_polynomial_roots f hf units denom x P hs hc ha
  exact coefficients_of_polynomial_roots a b c (Q none) (fun i => Q (some i))
    (hQsq none) (fun i => hQsq (some i)) (fun i => hQanti (some i) none (by simp))
    (fun i j h => hQanti (some i) (some j) (by simpa using h))

end KaplanskyNineSkewPolynomial

/- A rational function with division-algebra coefficients has a central
denominator and a polynomial numerator. -/

namespace KaplanskyNineDivisionRational

open Polynomial TensorProduct
open scoped Polynomial TensorProduct

variable {F E D : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra F[X] E] [IsScalarTower F F[X] E] [IsFractionRing F[X] E]
    [DivisionRing D] [Algebra F D]

/-- Evaluate the central variable at the image of the base polynomial variable. -/
noncomputable def polynomialInTensor : D[X] →ₐ[F] E ⊗[F] D :=
  Polynomial.eval₂AlgHom Algebra.TensorProduct.includeRight
    (algebraMap E (E ⊗[F] D) (algebraMap F[X] E X))
    (fun d => (Algebra.commutes _ (Algebra.TensorProduct.includeRight d)).symm)

omit [IsScalarTower F F[X] E] [IsFractionRing F[X] E] in
@[simp]
theorem polynomialInTensor_C (d : D) :
    polynomialInTensor (F := F) (E := E) (C d) = (1 : E) ⊗ₜ[F] d := by
  simp [polynomialInTensor, Algebra.TensorProduct.includeRight_apply]

omit [IsFractionRing F[X] E] in
theorem polynomialInTensor_map (p : F[X]) :
    polynomialInTensor (F := F) (E := E) (p.map (algebraMap F D)) =
      algebraMap E (E ⊗[F] D) (algebraMap F[X] E p) := by
  let f := polynomialInTensor (F := F) (E := E) (D := D)
  let g := Polynomial.mapAlgHom (Algebra.ofId F D)
  let h : F[X] →ₐ[F] E ⊗[F] D :=
    (IsScalarTower.toAlgHom F E (E ⊗[F] D)).comp (IsScalarTower.toAlgHom F F[X] E)
  have he : f.comp g = h := by
    apply Polynomial.algHom_ext
    simp [f, g, h, polynomialInTensor]
  exact AlgHom.congr_fun he p

private noncomputable def coordinatePolynomial {I : Type*} (b : Module.Basis I F D) (i : I) (p : D[X]) :
    F[X] :=
  ofFinsupp (AddMonoidAlgebra.ofCoeff
    (Finsupp.mapRange (fun d => b.repr d i) (by simp) p.toFinsupp.coeff))

private theorem coordinatePolynomial_coeff {I : Type*} (b : Module.Basis I F D) (i : I)
    (p : D[X]) (n : ℕ) : (coordinatePolynomial b i p).coeff n = b.repr (p.coeff n) i := by
  simp [coordinatePolynomial, Polynomial.coeff]

omit [IsFractionRing F[X] E] in
private theorem tensor_polynomial_coordinate {I : Type*} (b : Module.Basis I F D)
    (i : I) (p : D[X]) :
    (b.baseChange E).repr (polynomialInTensor p) i =
      algebraMap F[X] E (coordinatePolynomial b i p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : coordinatePolynomial b i (p + q) =
        coordinatePolynomial b i p + coordinatePolynomial b i q := by
      ext n
      simp [coordinatePolynomial_coeff]
    simp [h, hp, hq]
  | monomial n d =>
    have h : coordinatePolynomial b i (monomial n d) = monomial n (b.repr d i) := by
      classical
      ext m
      simp only [coordinatePolynomial_coeff, coeff_monomial]
      split_ifs <;> simp
    have he : polynomialInTensor (F := F) (E := E) (monomial n d) =
        ((algebraMap F[X] E X) ^ n) ⊗ₜ[F] d := by
      simp [polynomialInTensor, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, eval₂_monomial]
    rw [he, h, Module.Basis.baseChange_repr_tmul, ← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    simp [IsScalarTower.algebraMap_apply F F[X] E, Algebra.smul_def]

theorem polynomialInTensor_injective :
    Function.Injective (polynomialInTensor (F := F) (E := E) (D := D)) := by
  intro p q hpq
  let b := Module.Free.chooseBasis F D
  ext n
  apply b.repr.injective
  ext i
  have h := congrArg (fun z => (b.baseChange E).repr z i) hpq
  rw [tensor_polynomial_coordinate b i p, tensor_polynomial_coordinate b i q] at h
  have h' := congrArg (fun r : F[X] => r.coeff n) ((IsFractionRing.injective _ _ ) h)
  simpa [coordinatePolynomial_coeff] using h'

theorem exists_polynomial_denominator [FiniteDimensional F D] (w : E ⊗[F] D) :
    ∃ d : F[X], d ≠ 0 ∧ ∃ n : D[X],
      w * polynomialInTensor (d.map (algebraMap F D)) = polynomialInTensor n := by
  classical
  let I := Module.Free.ChooseBasisIndex F D
  let b : Module.Basis I F D := Module.Free.chooseBasis F D
  let _ := Fintype.ofFinite I
  let v (i : I) := (b.baseChange E).repr w i
  let S := nonZeroDivisors F[X]
  let d := IsLocalization.commonDenom S Finset.univ v
  let r (i : I) := IsLocalization.integerMultiple S Finset.univ v ⟨i, Finset.mem_univ i⟩
  have hr (i : I) : algebraMap F[X] E (r i) = algebraMap F[X] E (d : F[X]) * v i := by
    simpa only [r, d, S, Submonoid.smul_def, Algebra.smul_def] using
      IsLocalization.map_integerMultiple S Finset.univ v ⟨i, Finset.mem_univ i⟩
  refine ⟨d, nonZeroDivisors.ne_zero d.2,
    ∑ i, ((r i).map (algebraMap F D)) * C (b i), ?_⟩
  rw [polynomialInTensor_map, ← Algebra.commutes, ← Algebra.smul_def, map_sum]
  have hterm (i : I) :
      polynomialInTensor (F := F) (E := E) (((r i).map (algebraMap F D)) * C (b i)) =
        (algebraMap F[X] E (d : F[X]) * v i) • (b.baseChange E) i := by
    rw [map_mul, polynomialInTensor_map, polynomialInTensor_C, hr, ← Algebra.smul_def]
    rw [Module.Basis.baseChange_apply]
  simp only [hterm, mul_smul, ← Finset.smul_sum, v, (b.baseChange E).sum_repr]

/-- The rational-function form of one-variable polynomial descent. -/
theorem peel_variable_tensor {I : Type*} [Fintype I] [FiniteDimensional F D]
    (units : ∀ z : E ⊗[F] D, z ≠ 0 → IsUnit z)
    (w : E ⊗[F] D) (a b : F)
    (hw : w * w = algebraMap E (E ⊗[F] D)
      ((algebraMap F E b) * (algebraMap F[X] E X) ^ 2 + algebraMap F E a))
    (y : I → E ⊗[F] D) (c : I → F)
    (hys : ∀ i, y i * y i = algebraMap E (E ⊗[F] D) (algebraMap F E (c i)))
    (hyw : ∀ i, y i * w = -(w * y i))
    (hyy : ∀ i j, i ≠ j → y i * y j = -(y j * y i)) :
    ∃ (u v : D) (y' : I → D),
      u * u = algebraMap F D a ∧ v * v = algebraMap F D b ∧ u * v = -(v * u) ∧
      (∀ i, y' i * y' i = algebraMap F D (c i)) ∧
      (∀ i, y' i * u = -(u * y' i) ∧ y' i * v = -(v * y' i)) ∧
      ∀ i j, i ≠ j → y' i * y' j = -(y' j * y' i) := by
  let f := polynomialInTensor (F := F) (E := E) (D := D)
  have hcoeff (p : F[X]) : f (p.map (algebraMap F D)) =
      algebraMap E (E ⊗[F] D) (algebraMap F[X] E p) := polynomialInTensor_map p
  have hcentral (p : F[X]) (z : E ⊗[F] D) :
      Commute (f (p.map (algebraMap F D))) z := by
    rw [hcoeff]
    exact Algebra.commutes _ _
  let P : F[X] := C b * X ^ 2 + C a
  have hP : P.map (algebraMap F D) = C (algebraMap F D b) * X ^ 2 + C (algebraMap F D a) := by
    simp [P]
  have hwP : w * w = f (P.map (algebraMap F D)) := by
    rw [hcoeff, hw]
    simp [P, IsScalarTower.algebraMap_apply F F[X] E]
  have denom (w' : E ⊗[F] D) : ∃ d n : D[X], d ≠ 0 ∧
      (∀ z : E ⊗[F] D, Commute (f d) z) ∧ w' * f d = f n := by
    obtain ⟨d, hd, n, hn⟩ := exists_polynomial_denominator w'
    refine ⟨d.map (algebraMap F D), n, ?_, hcentral d, hn⟩
    intro h
    apply hd
    exact (Polynomial.map_injective (algebraMap F D) (algebraMap F D).injective)
      (h.trans (Polynomial.map_zero _).symm)
  refine KaplanskyNineSkewPolynomial.peel_rational_family f.toRingHom
    polynomialInTensor_injective units denom w _ _ (by rwa [← hP]) (by
      intro z
      change Commute (f (C (algebraMap F D b) * X ^ 2 + C (algebraMap F D a))) z
      rw [← hP]
      exact hcentral P z) y (fun i => algebraMap F D (c i)) ?_ ?_ hyw hyy
  · intro i
    change y i * y i = f (C (algebraMap F D (c i)))
    rw [← Polynomial.map_C, hcoeff]
    change y i * y i = algebraMap E (E ⊗[F] D) (algebraMap F[X] E (algebraMap F F[X] (c i)))
    rw [← IsScalarTower.algebraMap_apply F F[X] E]
    exact hys i
  · intro i z
    change Commute (f (C (algebraMap F D (c i)))) z
    simpa using hcentral (C (c i)) z

end KaplanskyNineDivisionRational

/- Iterated descent of anticommuting square roots from a rational function field. -/

namespace KaplanskyNineRationalDescent

open Polynomial IntermediateField TensorProduct
open scoped Polynomial TensorProduct

private theorem fraction_of_transcendental_generator
    {E L : Type*} [Field E] [Field L] [Algebra E L]
    (x : L) (hx : Transcendental E x) (hxgen : IntermediateField.adjoin E {x} = ⊤)
    [Algebra E[X] L] (hmap : ∀ p : E[X], algebraMap E[X] L p = Polynomial.aeval x p) :
    IsFractionRing E[X] L := by
  let g := (RatFunc.algEquivOfTranscendental x hx).trans
    ((IntermediateField.equivOfEq hxgen).trans IntermediateField.topEquiv)
  let e : RatFunc E ≃ₐ[E[X]] L :=
    { g.toRingEquiv with
      commutes' := fun p => by
        change g (algebraMap E[X] (RatFunc E) p) = _
        rw [hmap p]
        change (↑(RatFunc.algEquivOfTranscendental x hx (algebraMap E[X] (RatFunc E) p)) : L) = _
        rw [RatFunc.algEquivOfTranscendental_algebraMap]
        have hh : (IntermediateField.adjoin E {x}).val.comp
            (Polynomial.aeval (IntermediateField.AdjoinSimple.gen E x)) = Polynomial.aeval x := by
          apply Polynomial.algHom_ext
          simp [IntermediateField.AdjoinSimple.gen]
        exact AlgHom.congr_fun hh p }
  exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors E[X]) e

private noncomputable def cancelBaseChange
    (F E L D : Type*) [Field F] [Field E] [Field L] [Ring D]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L] [Algebra F D] :
    (L ⊗[F] D) ≃ₐ[L] L ⊗[E] (E ⊗[F] D) :=
  AlgEquiv.ofLinearEquiv (TensorProduct.AlgebraTensorModule.cancelBaseChange F E L L D).symm
    (by simp [Algebra.TensorProduct.one_def])
    (LinearMap.map_mul_of_map_mul_tmul (fun _ _ _ _ => by simp))

theorem generators_adjoin_top {F L J : Type*} [Field F] [Field L] [Algebra F L]
    (t : J → L) :
    let E := IntermediateField.adjoin F (Set.range t)
    let t' : J → E := fun i => ⟨t i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
    IntermediateField.adjoin F (Set.range t') = ⊤ := by
  dsimp only
  let E := IntermediateField.adjoin F (Set.range t)
  apply IntermediateField.map_injective E.val
  rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map]
  rw [← Set.range_comp, IntermediateField.fieldRange_val]
  rfl

private theorem units_of_generators
    {F L D : Type*} [Field F] [Infinite F] [Field L] [Algebra F L]
    [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
    {J : Type*} (t : J → L) (ht : AlgebraicIndependent F t)
    (hgen : IntermediateField.adjoin F (Set.range t) = ⊤) :
    ∀ w : L ⊗[F] D, w ≠ 0 → IsUnit w := by
  let e := (IntermediateField.equivOfEq hgen).trans
    (IntermediateField.topEquiv (F := F) (E := L))
  exact KaplanskyNineCliffordIndex.isUnit_unirational_tensor (J := J)
    (e.symm.trans ht.aevalEquivField.symm).toAlgHom

set_option maxHeartbeats 1600000 in
/-- If a diagonal quadratic polynomial has a square root in the rational
extension of a division algebra, its nonconstant diagonal coefficients have
pairwise anticommuting square roots in the original division algebra. The
auxiliary family is preserved through the descent. -/
theorem roots_of_diagonal_square
    {F D L I : Type*} [Field F] [Infinite F] [DivisionRing D] [Algebra F D]
    [FiniteDimensional F D] [Field L] [Algebra F L] [Fintype I]
    (n : ℕ) (t : Fin n → L) (ht : AlgebraicIndependent F t)
    (hgen : IntermediateField.adjoin F (Set.range t) = ⊤)
    (a : F) (b : Fin n → F) (c : I → F)
    (w : L ⊗[F] D) (y : I → L ⊗[F] D)
    (hw : w * w = algebraMap L (L ⊗[F] D)
      (∑ i, algebraMap F L (b i) * t i ^ 2 + algebraMap F L a))
    (hys : ∀ i, y i * y i = algebraMap F (L ⊗[F] D) (c i))
    (hyw : ∀ i, y i * w = -(w * y i))
    (hyy : ∀ i j, i ≠ j → y i * y j = -(y j * y i)) :
    ∃ (r₀ : D) (r : Fin n ⊕ I → D),
      r₀ * r₀ = algebraMap F D a ∧
      (∀ i, r i * r₀ = -(r₀ * r i)) ∧
      (∀ i, r i * r i = algebraMap F D (i.elim b c)) ∧
      ∀ i j, i ≠ j → r i * r j = -(r j * r i) := by
  classical
  induction n generalizing L I with
  | zero =>
    have he : (⊥ : IntermediateField F L) = ⊤ := by simpa using hgen
    let e := (IntermediateField.topEquiv (F := F) (E := L)).symm.trans
      ((IntermediateField.equivOfEq he.symm).trans (IntermediateField.botEquiv F L))
    let f := (Algebra.TensorProduct.congr e (AlgEquiv.refl : D ≃ₐ[F] D)).trans
      (Algebra.TensorProduct.lid F D)
    refine ⟨f w, fun i => i.elim (fun j => Fin.elim0 j) (fun j => f (y j)), ?_, ?_, ?_, ?_⟩
    · simpa only [Finset.univ_eq_empty, Finset.sum_empty, zero_add,
        ← IsScalarTower.algebraMap_apply, map_mul, AlgEquiv.commutes] using congrArg f hw
    · rintro (i | i)
      · exact Fin.elim0 i
      · simpa only [Sum.elim_inr, map_mul, map_neg] using congrArg f (hyw i)
    · rintro (i | i)
      · exact Fin.elim0 i
      · simpa only [Sum.elim_inr, map_mul, AlgEquiv.commutes] using congrArg f (hys i)
    · rintro (i | i) (j | j) h
      · exact Fin.elim0 i
      · exact Fin.elim0 i
      · exact Fin.elim0 j
      · simpa only [Sum.elim_inr, map_mul, map_neg] using
          congrArg f (hyy i j (fun hij => h (congrArg Sum.inr hij)))
  | succ n ih =>
    let E := IntermediateField.adjoin F (Set.range (Fin.tail t))
    let t' (i : Fin n) : E := ⟨t i.succ,
      IntermediateField.subset_adjoin F (Set.range (Fin.tail t)) ⟨i, rfl⟩⟩
    have ht' : AlgebraicIndependent F t' := by
      apply AlgebraicIndependent.of_comp E.val
      exact ht.comp Fin.succ (Fin.succ_injective n)
    have hgen' : IntermediateField.adjoin F (Set.range t') = ⊤ :=
      generators_adjoin_top (Fin.tail t)
    have htrans : Transcendental E (t 0) := by
      have h := ht.transcendental_adjoin (i := 0) (s := ({0} : Set (Fin (n + 1)))ᶜ) (by simp)
      have he : Set.range (Fin.tail t) = t '' ({0} : Set (Fin (n + 1)))ᶜ := by
        change Set.range (t ∘ Fin.succ) = _
        rw [Set.range_comp, Fin.range_succ]
      dsimp only [E]
      apply (IntermediateField.transcendental_adjoin_iff (F := F)).mpr
      exact Eq.mpr (congrArg (fun s : Set L => Transcendental (Algebra.adjoin F s) (t 0)) he) h
    have htgen : IntermediateField.adjoin E {t 0} = ⊤ := by
      apply IntermediateField.restrictScalars_injective F
      rw [IntermediateField.restrictScalars_adjoin_eq_sup, IntermediateField.restrictScalars_top]
      rw [Fin.range_fin_succ, ← Set.singleton_union, IntermediateField.adjoin_union, sup_comm] at hgen
      exact hgen
    let _ : Algebra E[X] L := (Polynomial.aeval (t 0) : E[X] →ₐ[E] L).toRingHom.toAlgebra
    let _ : IsScalarTower E E[X] L := IsScalarTower.of_algebraMap_eq fun x => by
      change _ = Polynomial.aeval (t 0) (Polynomial.C x)
      simp
    have hmap (p : E[X]) : algebraMap E[X] L p = Polynomial.aeval (t 0) p := rfl
    have hf : IsFractionRing E[X] L :=
      fraction_of_transcendental_generator (t 0) htrans htgen hmap
    let D' := E ⊗[F] D
    let _ : Algebra E D' := inferInstanceAs (Algebra E (E ⊗[F] D))
    let _ : Algebra F D' := inferInstanceAs (Algebra F (E ⊗[F] D))
    let _ : IsScalarTower F E D' := inferInstanceAs (IsScalarTower F E (E ⊗[F] D))
    have hunit' := KaplanskyNineCliffordIndex.isUnit_unirational_tensor (J := Fin n)
      (ht.comp Fin.succ (Fin.succ_injective n)).aevalEquivField.symm.toAlgHom (D := D)
    let _ : FiniteDimensional E D' :=
      Module.Finite.of_basis ((Module.Free.chooseBasis F D).baseChange E)
    let _ : NoZeroDivisors D' := ⟨by
      intro x y h
      by_cases hx : x = 0
      · exact Or.inl hx
      · exact Or.inr ((hunit' x hx).mul_left_cancel (h.trans (mul_zero x).symm))⟩
    let _ : IsDomain D' := NoZeroDivisors.to_isDomain D'
    let _ : DivisionRing D' := divisionRingOfFiniteDimensional E D'
    let e := cancelBaseChange F E L D
    have hunit : ∀ z : L ⊗[E] D', z ≠ 0 → IsUnit z := by
      intro z hz
      have hz' : e.symm z ≠ 0 := fun h => hz (by simpa using congrArg e h)
      simpa using (units_of_generators t ht hgen (e.symm z) hz').map e.toAlgHom
    let a' : E := ∑ i, algebraMap F E (b i.succ) * t' i ^ 2 + algebraMap F E a
    have hws : e w * e w = algebraMap L (L ⊗[E] D')
        (algebraMap E L (algebraMap F E (b 0)) * (algebraMap E[X] L X) ^ 2 + algebraMap E L a') := by
      rw [← map_mul, hw, e.commutes]
      congr 1
      simp only [Fin.sum_univ_succ, a', map_add, map_sum, map_mul, map_pow,
        ← IsScalarTower.algebraMap_apply F E L]
      rw [hmap, Polynomial.aeval_X, add_assoc]
      rfl
    have hys' (i : I) : e (y i) * e (y i) = algebraMap L (L ⊗[E] D')
        (algebraMap E L (algebraMap F E (c i))) := by
      rw [← map_mul, hys i, ← IsScalarTower.algebraMap_apply F E L,
        IsScalarTower.algebraMap_apply F L (L ⊗[F] D), e.commutes]
    have hyw' (i : I) : e (y i) * e w = -(e w * e (y i)) := by
      simpa only [map_mul, map_neg] using congrArg e (hyw i)
    have hyy' (i j : I) (hij : i ≠ j) : e (y i) * e (y j) = -(e (y j) * e (y i)) := by
      simpa only [map_mul, map_neg] using congrArg e (hyy i j hij)
    obtain ⟨u, v, y', hu, hv, huv, hy', hyuv, hyy⟩ :=
      KaplanskyNineDivisionRational.peel_variable_tensor hunit (e w) a'
        (algebraMap F E (b 0)) hws (fun i => e (y i)) (fun i => algebraMap F E (c i))
        hys' hyw' hyy'
    let c' : Option I → F := fun i => i.elim (b 0) c
    let z' : Option I → D' := fun i => i.elim v y'
    have hzsq : ∀ i, z' i * z' i = algebraMap F D' (c' i) := by
      rintro (_ | i)
      · rw [IsScalarTower.algebraMap_apply F E D']
        exact hv
      · rw [IsScalarTower.algebraMap_apply F E D']
        exact hy' i
    have hzu : ∀ i, z' i * u = -(u * z' i) := by
      rintro (_ | i)
      · change v * u = -(u * v)
        rw [huv, neg_neg]
      · exact (hyuv i).1
    have hzz : ∀ i j, i ≠ j → z' i * z' j = -(z' j * z' i) := by
      rintro (_ | i) (_ | j) h
      · exact (h rfl).elim
      · change v * y' j = -(y' j * v)
        rw [(hyuv j).2, neg_neg]
      · exact (hyuv i).2
      · exact hyy i j (fun hij => h (congrArg some hij))
    obtain ⟨r₀, r, hr₀, hanti, hrs, hra⟩ := ih t' ht' hgen' (Fin.tail b) c' u z' hu hzsq hzu hzz
    let idx : Fin (n + 1) ⊕ I → Fin n ⊕ Option I :=
      fun i => i.elim (Fin.cases (.inr none) (fun j => .inl j)) (fun j => .inr (some j))
    have hinj : Function.Injective idx := by
      rintro (i | i) (j | j) h
      · cases i using Fin.cases <;> cases j using Fin.cases <;> simp [idx] at h ⊢ <;> assumption
      · cases i using Fin.cases <;> simp [idx] at h
      · cases j using Fin.cases <;> simp [idx] at h
      · simpa [idx] using h
    refine ⟨r₀, r ∘ idx, hr₀, fun i => hanti (idx i), ?_, fun i j hij => hra (idx i) (idx j) (hinj.ne hij)⟩
    rintro (i | i)
    · exact Fin.cases (hrs (.inr none)) (fun j => hrs (.inl j)) i
    · exact hrs (.inr (some i))

end KaplanskyNineRationalDescent

namespace KaplanskyNineCliffordGenerators

open CliffordAlgebra QuadraticMap

variable {F D : Type*} [Field F] [Ring D] [Algebra F D]

private theorem sum_mul_self (n : ℕ) (a : Fin n → F) (x : Fin n → D)
    (hx : ∀ i, x i * x i = algebraMap F D (a i))
    (ha : ∀ i j, i ≠ j → x i * x j = -(x j * x i)) (v : Fin n → F) :
    (∑ i, v i • x i) * (∑ i, v i • x i) =
      algebraMap F D (∑ i, a i * (v i * v i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Fin.sum_univ_succ]
    let h := v 0 • x 0
    let t := ∑ i : Fin n, v i.succ • x i.succ
    have hsq : h * h = algebraMap F D (a 0 * (v 0 * v 0)) := by
      dsimp [h]
      rw [smul_mul_smul_comm, hx 0, Algebra.smul_def, ← map_mul, mul_comm]
    have htsq : t * t = algebraMap F D (∑ i : Fin n, a i.succ * (v i.succ * v i.succ)) :=
      ih (fun i => a i.succ) (fun i => x i.succ) (fun i => hx i.succ)
        (fun i j h => ha i.succ j.succ (fun e => h (Fin.succ_inj.mp e))) (fun i => v i.succ)
    have hanti : h * t = -(t * h) := by
      dsimp only [h, t]
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_mul_smul_comm, smul_mul_smul_comm, ha 0 i.succ (Fin.succ_ne_zero i).symm,
        smul_neg, mul_comm (v 0) (v i.succ)]
    change (h + t) * (h + t) = _
    rw [add_mul, mul_add, mul_add, hsq, htsq, hanti, map_add]
    abel

def homOfGenerators (n : ℕ) (a : Fin n → F) (x : Fin n → D)
    (hx : ∀ i, x i * x i = algebraMap F D (a i))
    (ha : ∀ i j, i ≠ j → x i * x j = -(x j * x i)) :
    CliffordAlgebra (weightedSumSquares F a) →ₐ[F] D := by
  let f : (Fin n → F) →ₗ[F] D :=
    ∑ i, (LinearMap.toSpanSingleton F D (x i)).comp (LinearMap.proj i)
  refine CliffordAlgebra.lift _ ⟨f, fun v => ?_⟩
  rw [show f v = ∑ i, v i • x i by simp [f], sum_mul_self n a x hx ha]
  simp [weightedSumSquares_apply, smul_eq_mul]

end KaplanskyNineCliffordGenerators


open scoped TensorProduct
open TensorProduct QuadraticAlgebra

namespace ChartTensor

theorem noZeroDivisors_of_noSquareRoot {L B : Type} [Field L] [DivisionRing B]
    [Algebra L B] (δ : L) (h : ∀ w : B, w * w ≠ algebraMap L B δ) :
    NoZeroDivisors (QuadraticAlgebra L δ 0 ⊗[L] B) := by
  let Q := QuadraticAlgebra L δ 0
  let A := Q ⊗[L] B
  let φ : B →ₐ[L] A := Algebra.TensorProduct.includeRight
  let z : A := (ω : Q) ⊗ₜ[L] (1 : B)
  have hz (v : B) : Commute z (φ v) := by
    change ((ω : Q) ⊗ₜ[L] (1 : B)) * ((1 : Q) ⊗ₜ[L] v) =
      ((1 : Q) ⊗ₜ[L] v) * ((ω : Q) ⊗ₜ[L] (1 : B))
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    simp
  have hzsq : z * z = φ (algebraMap L B δ) := by
    change ((ω : Q) ⊗ₜ[L] (1 : B)) * ((ω : Q) ⊗ₜ[L] (1 : B)) =
      (1 : Q) ⊗ₜ[L] algebraMap L B δ
    rw [Algebra.TensorProduct.tmul_mul_tmul, omega_mul_omega_eq_algebraMap]
    simp [Algebra.algebraMap_eq_smul_one, smul_tmul]
  have decompose (x : A) : ∃ u v : B, x = φ u + z * φ v := by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | tmul q b =>
      obtain ⟨r, s⟩ := q
      refine ⟨r • b, s • b, ?_⟩
      change (⟨r, s⟩ : Q) ⊗ₜ[L] b =
        (1 : Q) ⊗ₜ[L] (r • b) + ((ω : Q) ⊗ₜ[L] (1 : B)) * ((1 : Q) ⊗ₜ[L] (s • b))
      rw [mk_eq_add_smul_omega, add_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      simp [Algebra.algebraMap_eq_smul_one, smul_tmul]
    | add x y hx hy =>
      obtain ⟨u, v, rfl⟩ := hx
      obtain ⟨r, s, rfl⟩ := hy
      exact ⟨u + r, v + s, by simp only [map_add, mul_add]; abel⟩
  constructor
  intro x y hxy
  obtain ⟨u, v, rfl⟩ := decompose x
  by_cases hv : v = 0
  · subst v
    simp only [map_zero, mul_zero, add_zero] at hxy ⊢
    by_cases hu : u = 0
    · exact Or.inl (by simp [hu])
    · exact Or.inr (((isUnit_iff_ne_zero.mpr hu).map φ).mul_left_cancel
        (hxy.trans (mul_zero _).symm))
  · right
    let w := u * v⁻¹
    have hx : φ u + z * φ v = (φ w + z) * φ v := by
      rw [add_mul, ← map_mul]
      simp [w, hv]
    have hsquare : (φ w - z) * (φ w + z) = φ (w * w - algebraMap L B δ) := by
      have hd : φ w * z = z * φ w := (hz w).eq.symm
      calc
        _ = φ w * φ w + φ w * z - (z * φ w + z * z) := by
          rw [sub_mul, mul_add, mul_add]
        _ = _ := by
          rw [hd, add_comm (z * φ w) (z * z), add_sub_add_right_eq_sub, hzsq, map_sub]
          exact congrArg (fun t => t - φ (algebraMap L B δ)) (map_mul φ w w).symm
    have hprod : φ (w * w - algebraMap L B δ) * (φ v * y) = 0 := by
      rw [← hsquare, mul_assoc, ← mul_assoc (φ w + z), ← hx, hxy, mul_zero]
    have hne : w * w - algebraMap L B δ ≠ 0 := sub_ne_zero.mpr (h w)
    have hvy := ((isUnit_iff_ne_zero.mpr hne).map φ).mul_left_cancel
      (hprod.trans (mul_zero _).symm)
    exact ((isUnit_iff_ne_zero.mpr hv).map φ).mul_left_cancel (hvy.trans (mul_zero _).symm)

end ChartTensor

private abbrev Anisotropic {K : Type} [Field K] {n : ℕ} (a : Fin n → K) : Prop :=
  ∀ x : Fin n → K, (∑ j, a j * x j ^ 2) = 0 → x = 0

private theorem coeff_ne_zero {K : Type} [Field K] {n : ℕ} {a : Fin n → K}
    (ha : Anisotropic a) (i : Fin n) : a i ≠ 0 := by
  classical
  intro h
  have hz : Pi.single i (1 : K) = 0 := ha _ (by
    rw [Finset.sum_eq_single i]
    · simp [h]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp)
  exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun hz i)

private abbrev R (K : Type) [Field K] := MvPolynomial (Fin 8) K
private abbrev pivot : Fin 10 := Fin.castSucc (Fin.last 8)

private noncomputable def chartPolynomial {K : Type} [Field K] (b : Fin 10 → K) : R K :=
  MvPolynomial.C ((b pivot)⁻¹ * b (Fin.last 9)) + ∑ k : Fin 8,
    MvPolynomial.C ((b pivot)⁻¹ * b k.castSucc.castSucc) * MvPolynomial.X k ^ 2

private noncomputable def equation {K : Type} [Field K] (b : Fin 10 → K) :
    Polynomial (R K) :=
  Polynomial.X ^ 2 - Polynomial.C (-chartPolynomial b)

private abbrev CoordinateRing {K : Type} [Field K] (b : Fin 10 → K) :=
  AdjoinRoot (equation b)

private theorem chartPolynomial_map_neg {K : Type} [Field K] (b : Fin 10 → K) :
    let L := FractionRing (R K)
    algebraMap (R K) L (-chartPolynomial b) =
      - (algebraMap K L (b pivot))⁻¹ *
        (algebraMap K L (b (Fin.last 9)) +
          ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
            (algebraMap (R K) L (MvPolynomial.X k)) ^ 2) := by
  dsimp only
  have hC (x : K) : algebraMap (R K) (FractionRing (R K)) (MvPolynomial.C x) =
      algebraMap K (FractionRing (R K)) x := rfl
  simp only [chartPolynomial, map_neg, map_add, map_sum, map_mul, hC, map_inv₀, map_pow,
    neg_mul, mul_add, Finset.mul_sum, mul_assoc]
  simp only [neg_add_rev, Finset.sum_neg_distrib, add_comm]

private theorem injective_adjoinRoot_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) (p : Polynomial R) (hp : p.Monic) :
    Function.Injective (AdjoinRoot.map f p (p.map f) dvd_rfl) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
  change AdjoinRoot.lift _ _ _ (AdjoinRoot.mk p q) = 0 at hx
  rw [AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.algebraMap_eq,
    ← Polynomial.aeval_def, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at hx
  exact AdjoinRoot.mk_eq_zero.mpr ((Polynomial.map_dvd_map f hf hp).mp hx)

private abbrev ChartField {K : Type} [Field K] (b : Fin 10 → K) :=
  FractionRing (CoordinateRing b)

private noncomputable def lifted {K : Type} [Field K] (b : Fin 10 → K) (a : Fin 9 → K) :
    Fin 9 → ChartField b :=
  algebraMap (CoordinateRing b) (ChartField b) ∘ algebraMap K (CoordinateRing b) ∘ a

private abbrev Even {S : Type} [CommRing S] {n : ℕ} (a : Fin n → S) :=
  CliffordAlgebra.even (QuadraticMap.weightedSumSquares S a)


open scoped TensorProduct BigOperators
open TensorProduct CliffordAlgebra QuadraticAlgebra
open KaplanskyNineEvenCliffordBaseChange KaplanskyNineCliffordGenerators
open ChartTensor

private noncomputable def evenEquivDeleteFirst {K : Type} [Field K] [Invertible (2 : K)]
    {n : ℕ} (a : Fin (n + 1) → K) (ha : a 0 ≠ 0) :
    even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
      CliffordAlgebra (QuadraticMap.weightedSumSquares K
        (fun i : Fin n => -((a 0)⁻¹) * a i.succ)) := by
  let u := -((a 0)⁻¹)
  have hu : u ≠ 0 := neg_ne_zero.mpr (inv_ne_zero ha)
  have hu0 : u * a 0 = -1 := by rw [show u = -((a 0)⁻¹) from rfl, neg_mul, inv_mul_cancel₀ ha]
  let q := QuadraticMap.weightedSumSquares K (fun i : Fin n => u * a i.succ)
  let r := QuadraticMap.weightedSumSquares K a
  let l := (LinearEquiv.prodComm K (Fin n → K) K).trans
    (Fin.consLinearEquiv K fun _ : Fin (n + 1) => K)
  have hmap (t : (Fin n → K) × K) :
      (u • r) (l t) = CliffordAlgebra.EquivEven.Q' q t := by
    rw [CliffordAlgebra.EquivEven.Q'_apply]
    have hl : l t = Fin.cons (α := fun _ : Fin (n + 1) => K) t.2 t.1 := rfl
    rw [hl]
    simp only [r, q, smul_apply, QuadraticMap.weightedSumSquares_apply,
      smul_eq_mul, Fin.sum_univ_succ (n := n), Fin.cons_zero, Fin.cons_succ]
    rw [mul_add, ← mul_assoc, hu0, neg_one_mul, Finset.mul_sum]
    have hsum :
        ∑ i : Fin n, u * (a i.succ * (t.1 i * t.1 i)) =
          ∑ i : Fin n, u * a i.succ * (t.1 i * t.1 i) :=
      Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    rw [hsum]
    ring
  let iso : (CliffordAlgebra.EquivEven.Q' q).IsometryEquiv (u • r) := ⟨l, hmap⟩
  exact (evenEquivOfScale r u hu).trans
    ((evenEquivOfIsometry iso).symm.trans (CliffordAlgebra.equivEven q).symm)

private noncomputable def evenEquivDelete {K : Type} [Field K] [Invertible (2 : K)]
    {n : ℕ} (a : Fin (n + 1) → K) (p : Fin (n + 1)) (ha : a p ≠ 0) :
    even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
      CliffordAlgebra (QuadraticMap.weightedSumSquares K
        (fun i : Fin n => -((a p)⁻¹) * a (p.succAbove i))) := by
  let σ := (finSuccEquiv n).trans (finSuccEquiv' p).symm
  have h0 : σ 0 = p := by simp [σ, finSuccEquiv_zero, finSuccEquiv'_symm_none]
  have hs (i : Fin n) : σ i.succ = p.succAbove i := by
    simp [σ, finSuccEquiv_succ, finSuccEquiv'_symm_some]
  let e : (Fin (n + 1) → K) ≃ₗ[K] (Fin (n + 1) → K) :=
    { toFun := fun x i => x (σ.symm i)
      invFun := fun x i => x (σ i)
      left_inv := fun x => funext fun i => by simp
      right_inv := fun x => funext fun i => by simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let iso : (QuadraticMap.weightedSumSquares K (a ∘ σ)).IsometryEquiv
      (QuadraticMap.weightedSumSquares K a) := ⟨e, fun x => by
    simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
    change (∑ j, a j * ((e x) j * (e x) j)) =
      ∑ i, a (σ i) * (x i * x i)
    have he (i : Fin (n + 1)) : e x (σ i) = x i := by
      change x (σ.symm (σ i)) = x i
      rw [σ.symm_apply_apply]
    simpa only [he] using
      (Equiv.sum_comp σ (fun j => a j * ((e x) j * (e x) j))).symm⟩
  have ha0 : (a ∘ σ) 0 ≠ 0 := by simpa only [Function.comp_apply, h0] using ha
  have h : (fun i : Fin n => -(((a ∘ σ) 0)⁻¹) * (a ∘ σ) i.succ) =
      (fun i : Fin n => -((a p)⁻¹) * a (p.succAbove i)) := by
    funext i
    simp only [Function.comp_apply, h0, hs]
  rw [← h]
  exact (evenEquivOfIsometry iso).symm.trans (evenEquivDeleteFirst _ ha0)

private theorem pivot_succAbove_castSucc (k : Fin 8) :
    pivot.succAbove k.castSucc = k.castSucc.castSucc := by
  apply Fin.succAbove_of_castSucc_lt
  exact k.isLt

private theorem pivot_succAbove_last : pivot.succAbove (Fin.last 8) = Fin.last 9 := by decide

private noncomputable def chartCoeffs {K : Type} [Field K] (b : Fin 10 → K) :
    Fin 9 → K := fun i => -((b pivot)⁻¹) * b (pivot.succAbove i)

private theorem chartNeg_value {K : Type} [Field K] (b : Fin 10 → K) :
    let L := FractionRing (R K)
    algebraMap (R K) L (-chartPolynomial b) =
      (∑ i : Fin 8, algebraMap K L (chartCoeffs b i.castSucc) *
        (algebraMap (R K) L (MvPolynomial.X i)) ^ 2) +
          algebraMap K L (chartCoeffs b (Fin.last 8)) := by
  dsimp only
  have hC (a : K) : algebraMap (R K) (FractionRing (R K)) (MvPolynomial.C a) =
      algebraMap K (FractionRing (R K)) a := rfl
  simp only [chartPolynomial, chartCoeffs, pivot_succAbove_castSucc, pivot_succAbove_last,
    map_neg, map_add, map_sum, map_mul, map_pow, hC, neg_mul, neg_add_rev,
    Finset.sum_neg_distrib]

private theorem chartGenerators {K : Type} [Field K] :
    let L := FractionRing (R K)
    let t (i : Fin 8) : L := algebraMap (R K) L (MvPolynomial.X i)
    AlgebraicIndependent K t ∧ IntermediateField.adjoin K (Set.range t) = ⊤ := by
  dsimp only
  let L := FractionRing (R K)
  let t (i : Fin 8) : L := algebraMap (R K) L (MvPolynomial.X i)
  change AlgebraicIndependent K t ∧ IntermediateField.adjoin K (Set.range t) = ⊤
  let f : R K →ₐ[K] L := IsScalarTower.toAlgHom K (R K) L
  refine ⟨(MvPolynomial.algebraicIndependent_X (Fin 8) K).map' (f := f)
    (IsFractionRing.injective (R K) L), ?_⟩
  rw [eq_top_iff]
  intro x _
  let S := IntermediateField.adjoin K (Set.range t)
  have hx (i : Fin 8) : t i ∈ S := IntermediateField.subset_adjoin K _ ⟨i, rfl⟩
  have hmap (p : R K) : algebraMap (R K) L p ∈ S := by
    induction p using MvPolynomial.induction_on with
    | C x => exact S.algebraMap_mem x
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact S.mul_mem hp (hx i)
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := R K) x
  exact S.div_mem (hmap p) (hmap q)

private theorem hom_of_chart_generators {K D : Type} [Field K] [Invertible (2 : K)]
    [Ring D] [Algebra K D] (b : Fin 10 → K) (hb : b pivot ≠ 0)
    (v : D) (r : Fin 8 → D)
    (hv : v * v = algebraMap K D (chartCoeffs b (Fin.last 8)))
    (hvAnti : ∀ j, r j * v = -(v * r j))
    (hr : ∀ j, r j * r j = algebraMap K D (chartCoeffs b j.castSucc))
    (hAnti : ∀ i j, i ≠ j → r i * r j = -(r j * r i)) :
    Nonempty (even (QuadraticMap.weightedSumSquares K b) →ₐ[K] D) := by
  let g : Fin 9 → D := Fin.lastCases v r
  have hsq (i : Fin 9) : g i * g i = algebraMap K D (chartCoeffs b i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [g, Fin.lastCases_last] using hv
    · simpa only [g, Fin.lastCases_castSucc] using hr j
  have ha (i j : Fin 9) (hn : i ≠ j) : g i * g j = -(g j * g i) := by
    revert hn
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · exact fun hn => (hn rfl).elim
      · intro _
        simpa only [g, Fin.lastCases_last, Fin.lastCases_castSucc, neg_neg] using
          congrArg Neg.neg (hvAnti j').symm
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _
        simpa only [g, Fin.lastCases_last, Fin.lastCases_castSucc] using hvAnti i'
      · intro hne
        simpa only [g, Fin.lastCases_castSucc] using
          hAnti i' j' (fun he => hne (congrArg Fin.castSucc he))
  exact ⟨(homOfGenerators 9 (chartCoeffs b) g hsq ha).comp
    (evenEquivDelete b pivot hb).toAlgHom⟩

private theorem noSquareRoot_of_noHom {K : Type} [Field K] [CharZero K]
    [Invertible (2 : K)] (b : Fin 10 → K) (hb : b pivot ≠ 0)
    (D : Type) [DivisionRing D] [Algebra K D] [FiniteDimensional K D]
    (h : ¬ Nonempty (even (QuadraticMap.weightedSumSquares K b) →ₐ[K] D)) :
    ∀ w : FractionRing (R K) ⊗[K] D,
      w * w ≠ algebraMap (FractionRing (R K)) _ (algebraMap (R K) _ (-chartPolynomial b)) := by
  intro w hw
  let L := FractionRing (R K)
  let t (i : Fin 8) : L := algebraMap (R K) L (MvPolynomial.X i)
  let c := chartCoeffs b
  obtain ⟨ht, hgen⟩ := chartGenerators (K := K)
  rw [chartNeg_value b] at hw
  obtain ⟨v, r, hv, hvAnti, hr, hAnti⟩ := KaplanskyNineRationalDescent.roots_of_diagonal_square
    (F := K) (D := D) (L := L) (I := Fin 0)
    8 t ht hgen (c (Fin.last 8)) (c ∘ Fin.castSucc) (fun i => Fin.elim0 i)
    w (fun i => Fin.elim0 i) hw (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  apply h
  exact hom_of_chart_generators b hb v (fun i => r (.inl i)) hv
    (fun i => hvAnti (.inl i)) (fun i => hr (.inl i))
    (fun i j hne => hAnti (.inl i) (.inl j) (fun he => hne (Sum.inl.inj he)))

private theorem tensor_noZeroDivisors_of_embedding
    {K F Q D : Type} [Field K] [Field F] [Field Q] [Ring D]
    [Algebra K F] [Algebra K Q] [Algebra K D]
    (j : F →ₐ[K] Q) [NoZeroDivisors (Q ⊗[K] D)] :
    NoZeroDivisors (F ⊗[K] D) := by
  let f : F ⊗[K] D →ₐ[K] Q ⊗[K] D := Algebra.TensorProduct.map j (AlgHom.id K D)
  have hinj : Function.Injective f := by
    have hmap : f.toLinearMap = j.toLinearMap.rTensor D := by ext x d; rfl
    have h := Module.Flat.rTensor_preserves_injective_linearMap (M := D)
      j.toLinearMap j.injective
    rw [← hmap] at h
    exact h
  exact Function.Injective.noZeroDivisors f hinj (map_zero f) (map_mul f)

private theorem preservation_of_noHom {K : Type} [Field K] [CharZero K]
    (a : Fin 9 → K) (b : Fin 10 → K) [IsDomain (CoordinateRing b)]
    (_ha : Anisotropic a) (hEven : NoZeroDivisors (Even a)) (hb : Anisotropic b)
    (hHom : ¬ Nonempty (Even b →ₐ[K] Even a)) :
    NoZeroDivisors (Even (lifted b a)) := by
  classical
  let Ec := CoordinateRing b
  let F := ChartField b
  let R₀ := R K
  let L := FractionRing R₀
  let δ : L := algebraMap R₀ L (-chartPolynomial b)
  let Q := QuadraticAlgebra L δ 0
  let _ : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  let _ : NeZero (2 : K) := ⟨by norm_num⟩
  have hns' : ∀ x : FractionRing (R K), x ^ 2 ≠
      algebraMap (R K) (FractionRing (R K)) (-chartPolynomial b) := by
    rw [chartPolynomial_map_neg b]
    intro x hx
    exact (OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3.quadric_radicand_not_sq_gen
      7 b (coeff_ne_zero hb) x) (by simpa only [zero_mul, add_zero] using hx)
  have hns : ∀ x : L, x ^ 2 ≠ δ := hns'
  let _ : Fact (∀ x : L, x ^ 2 ≠ δ + 0 * x) := ⟨by simpa only [zero_mul, add_zero] using hns⟩
  let p := equation b
  let f : R₀ →+* L := algebraMap R₀ L
  have hmonic : p.Monic := Polynomial.monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0)
  have hp : p.map f = Polynomial.X ^ 2 - Polynomial.C δ := by
    simp [p, equation, δ, f]
  have hirr : Irreducible (p.map f) := by
    rw [hp]
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [Polynomial.natDegree_X_pow_sub_C]
      decide
    · intro x hx
      have hzero : x ^ 2 - δ = 0 := by simpa [Polynomial.IsRoot] using hx
      exact hns x (sub_eq_zero.mp hzero)
  let _ : Fact (Irreducible (p.map f)) := ⟨hirr⟩
  have hroot : (ω : Q) * ω = algebraMap L Q δ := by
    rw [omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
  let g : AdjoinRoot (p.map f) →+* Q :=
    AdjoinRoot.lift (algebraMap L Q) (ω : Q) (by rw [hp]; simp [pow_two, hroot])
  let i : Ec →+* Q := g.comp (AdjoinRoot.map f p (p.map f) dvd_rfl)
  have hi : Function.Injective i := g.injective.comp
    (injective_adjoinRoot_map f (IsFractionRing.injective R₀ L) p hmonic)
  let j : F →+* Q := IsFractionRing.lift hi
  let k : K →+* F := algebraMap K F
  let jAlg : F →ₐ[K] Q :=
    { j with
      commutes' := fun c => by
        change j (algebraMap K F c) = algebraMap K Q c
        rw [IsScalarTower.algebraMap_apply K Ec F, IsFractionRing.lift_algebraMap]
        change g (AdjoinRoot.map f p (p.map f) dvd_rfl (AdjoinRoot.of p (MvPolynomial.C c))) =
          algebraMap K Q c
        rw [AdjoinRoot.map_of]
        change AdjoinRoot.lift _ _ _ (AdjoinRoot.of (p.map f) (f (MvPolynomial.C c))) = _
        rw [AdjoinRoot.lift_of]
        rfl }
  let _ : Invertible (2 : F) := invertibleOfNonzero (NeZero.nat_of_injective (n := 2) k.injective).out
  let D : Type := Even a
  let Qₐ := QuadraticMap.weightedSumSquares K a
  let _ : Nontrivial (CliffordAlgebra Qₐ) := inferInstance
  let _ : Nontrivial D := inferInstanceAs (Nontrivial (even Qₐ))
  let _ : NoZeroDivisors D := hEven
  let _ : IsDomain D := NoZeroDivisors.to_isDomain D
  let _ : FiniteDimensional K (CliffordAlgebra Qₐ) :=
    .of_basis ((Module.finBasis K (Fin 9 → K)).ExteriorAlgebra.map
      (CliffordAlgebra.equivExterior Qₐ).symm)
  let _ : FiniteDimensional K D :=
    Module.Finite.of_injective (even Qₐ).val.toLinearMap Subtype.val_injective
  let _ : DivisionRing D := divisionRingOfFiniteDimensional K D
  let B := L ⊗[K] D
  have hu : ∀ x : B, x ≠ 0 → IsUnit x :=
    KaplanskyNineCliffordIndex.isUnit_rationalFunction_tensor (J := Fin 8)
  let _ : NoZeroDivisors B := ⟨fun {x y} h => by
    by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr ((hu x hx).mul_left_cancel (h.trans (mul_zero x).symm))⟩
  let _ : IsDomain B := NoZeroDivisors.to_isDomain B
  let _ : FiniteDimensional L B := Module.Finite.of_basis ((Module.Free.chooseBasis K D).baseChange L)
  let _ : DivisionRing B := divisionRingOfFiniteDimensional L B
  have hbSquare : ∀ w : B, w * w ≠ algebraMap L B δ :=
    noSquareRoot_of_noHom b (coeff_ne_zero hb pivot) D hHom
  let _ : NoZeroDivisors (Q ⊗[L] B) := noZeroDivisors_of_noSquareRoot δ hbSquare
  let cancel : Q ⊗[K] D ≃ₐ[Q] Q ⊗[L] B :=
    AlgEquiv.ofLinearEquiv (TensorProduct.AlgebraTensorModule.cancelBaseChange K L Q Q D).symm
      (by simp [B, Algebra.TensorProduct.one_def])
      (LinearMap.map_mul_of_map_mul_tmul fun _ _ _ _ => by simp [B])
  let _ : NoZeroDivisors (Q ⊗[K] D) :=
    Function.Injective.noZeroDivisors cancel cancel.injective (map_zero cancel) (map_mul cancel)
  let _ : NoZeroDivisors (F ⊗[K] D) := tensor_noZeroDivisors_of_embedding (D := D) jAlg
  let eq := (evenDiagonalEquivBaseChange (E := F) a).symm
  exact Function.Injective.noZeroDivisors eq eq.injective (map_zero eq) (map_mul eq)

end OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro K _ _ a b hD ha hEven hb hHom
  change IsDomain (OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2.CoordinateRing b) at hD
  let _ := hD
  exact OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2.preservation_of_noHom a b ha hEven hb hHom
