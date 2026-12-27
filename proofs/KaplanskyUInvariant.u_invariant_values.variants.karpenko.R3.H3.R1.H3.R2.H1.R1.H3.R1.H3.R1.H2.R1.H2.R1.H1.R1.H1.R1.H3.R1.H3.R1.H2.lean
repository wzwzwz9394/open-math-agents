import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace KaplanskyNineWittSplitting

open QuadraticMap

def hyperbolicPlane (F : Type*) [Field F] : QuadraticForm F (F × F) :=
  linMulLin (LinearMap.fst F F F) (LinearMap.snd F F F)

@[simp]
theorem hyperbolicPlane_apply {F : Type*} [Field F] (x : F × F) :
    hyperbolicPlane F x = x.1 * x.2 := rfl

/-- The orthogonal sum of `n` hyperbolic planes. -/
def hyperbolicSum (F : Type*) [Field F] (n : ℕ) :
    QuadraticForm F (Fin n → F × F) :=
  QuadraticMap.pi fun _ => hyperbolicPlane F

end KaplanskyNineWittSplitting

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

/-- Normalize the first diagonal coefficient to minus one and remove it.
This identifies the even Clifford algebra in dimension nine with an ordinary
Clifford algebra in dimension eight. -/
noncomputable def evenNineEquivCliffordEight (a : Fin 9 → F) (ha : a 0 ≠ 0) :
    even (QuadraticMap.weightedSumSquares F a) ≃ₐ[F]
      CliffordAlgebra (QuadraticMap.weightedSumSquares F
        (fun i : Fin 8 => -((a 0)⁻¹) * a i.succ)) := by
  let u := -((a 0)⁻¹)
  have hu : u ≠ 0 := neg_ne_zero.mpr (inv_ne_zero ha)
  have hu0 : u * a 0 = -1 := by rw [show u = -((a 0)⁻¹) from rfl, neg_mul, inv_mul_cancel₀ ha]
  let q := QuadraticMap.weightedSumSquares F (fun i : Fin 8 => u * a i.succ)
  let r := QuadraticMap.weightedSumSquares F a
  let l := (LinearEquiv.prodComm F (Fin 8 → F) F).trans
    (Fin.consLinearEquiv F fun _ : Fin 9 => F)
  have hmap (t : (Fin 8 → F) × F) :
      (u • r) (l t) = CliffordAlgebra.EquivEven.Q' q t := by
    rw [CliffordAlgebra.EquivEven.Q'_apply]
    have hl : l t = Fin.cons (α := fun _ : Fin 9 => F) t.2 t.1 := rfl
    rw [hl]
    simp only [r, q, smul_apply, QuadraticMap.weightedSumSquares_apply,
      smul_eq_mul, Fin.sum_univ_succ (n := 8), Fin.cons_zero, Fin.cons_succ]
    rw [mul_add, ← mul_assoc, hu0, neg_one_mul, Finset.mul_sum]
    have hsum :
        ∑ i : Fin 8, u * (a i.succ * (t.1 i * t.1 i)) =
          ∑ i : Fin 8, u * a i.succ * (t.1 i * t.1 i) :=
      Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    rw [hsum]
    ring
  let iso : (CliffordAlgebra.EquivEven.Q' q).IsometryEquiv (u • r) := ⟨l, hmap⟩
  exact (evenEquivOfScale r u hu).trans
    ((evenEquivOfIsometry iso).symm.trans (CliffordAlgebra.equivEven q).symm)

end KaplanskyNineEvenCliffordBaseChange
namespace KaplanskyNineHyperbolicClifford

open CliffordAlgebra QuadraticMap KaplanskyNineWittSplitting
open scoped Matrix

universe uF

variable {F : Type uF} {V : Type*} [Field F] [Invertible (2 : F)] [AddCommGroup V] [Module F V]

private def generator (q : QuadraticForm F V) :
    V × (F × F) →ₗ[F] Matrix (Fin 2) (Fin 2) (CliffordAlgebra q) where
  toFun x := !![ι q x.1, algebraMap F (CliffordAlgebra q) x.2.1;
    algebraMap F (CliffordAlgebra q) x.2.2, -(ι q x.1)]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [neg_add_rev, add_comm]
  map_smul' a x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Algebra.smul_def, map_mul]

omit [Invertible (2 : F)] in
private theorem generator_square (q : QuadraticForm F V) (x : V × (F × F)) :
    generator q x * generator q x =
      algebraMap F (Matrix (Fin 2) (Fin 2) (CliffordAlgebra q)) ((q.prod (hyperbolicPlane F)) x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [generator, Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_matrix_apply,
      ι_sq_scalar, hyperbolicPlane_apply, map_add, map_mul, mul_comm x.2.1 x.2.2]
  · exact Algebra.commutes _ _
  · rw [Algebra.commutes x.2.1 (ι q x.1)]
    simp
  · rw [Algebra.commutes x.2.2 (ι q x.1)]
    simp
  · exact add_comm _ _

private def matrixRep (q : QuadraticForm F V) :
    CliffordAlgebra (q.prod (hyperbolicPlane F)) →ₐ[F]
      Matrix (Fin 2) (Fin 2) (CliffordAlgebra q) :=
  CliffordAlgebra.lift _ ⟨generator q, generator_square q⟩

omit [Invertible (2 : F)] in
private theorem matrixRep_ι (q : QuadraticForm F V) (x : V × (F × F)) :
    matrixRep q (ι (q.prod (hyperbolicPlane F)) x) = generator q x :=
  CliffordAlgebra.lift_ι_apply _ _ x

private def gradedDiagonal (q : QuadraticForm F V) :
    CliffordAlgebra q →ₐ[F] Matrix (Fin 2) (Fin 2) (CliffordAlgebra q) :=
  (Matrix.diagonalAlgHom F).comp (AlgHom.pi
    (fun i : Fin 2 => if i = 0 then AlgHom.id F _ else involute))

omit [Invertible (2 : F)] in
private theorem gradedDiagonal_in_range (q : QuadraticForm F V) (x : CliffordAlgebra q) :
    gradedDiagonal q x ∈ (matrixRep q).range := by
  let f := CliffordAlgebra.map (QuadraticMap.Isometry.inl q (hyperbolicPlane F))
  have h : (matrixRep q).comp f = gradedDiagonal q := by
    apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    change matrixRep q (f (ι q v)) = gradedDiagonal q (ι q v)
    rw [show f (ι q v) = ι (q.prod (hyperbolicPlane F)) (v, 0) from map_apply_ι _ _,
      matrixRep_ι]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [generator, gradedDiagonal]
  exact ⟨f x, AlgHom.congr_fun h x⟩

omit [Invertible (2 : F)] in
private theorem offDiagonal_in_range (q : QuadraticForm F V) :
    Matrix.single (0 : Fin 2) 1 1 ∈ (matrixRep q).range ∧
      Matrix.single (1 : Fin 2) 0 (1 : CliffordAlgebra q) ∈ (matrixRep q).range := by
  constructor
  · refine ⟨ι (q.prod (hyperbolicPlane F)) (0, (1, 0)), ?_⟩
    change matrixRep q (ι (q.prod (hyperbolicPlane F)) _) = _
    rw [matrixRep_ι]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [generator, Matrix.single]
  · refine ⟨ι (q.prod (hyperbolicPlane F)) (0, (0, 1)), ?_⟩
    change matrixRep q (ι (q.prod (hyperbolicPlane F)) _) = _
    rw [matrixRep_ι]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [generator, Matrix.single]

omit [Invertible (2 : F)] in
private theorem matrixRep_surjective (q : QuadraticForm F V) :
    Function.Surjective (matrixRep q) := by
  let S := (matrixRep q).range
  obtain ⟨h01, h10⟩ := offDiagonal_in_range q
  have h00 : Matrix.single (0 : Fin 2) 0 (1 : CliffordAlgebra q) ∈ S := by
    have h := S.mul_mem h01 h10
    simpa only [Matrix.single_mul_single_same, one_mul] using h
  have hsingle (i j : Fin 2) (x : CliffordAlgebra q) : Matrix.single i j x ∈ S := by
    have hx : Matrix.single (0 : Fin 2) 0 x ∈ S := by
      have h := S.mul_mem (gradedDiagonal_in_range q x) h00
      convert h using 1
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [gradedDiagonal, Matrix.single, Matrix.diagonal_apply, Matrix.mul_apply]
    have h01x : Matrix.single (0 : Fin 2) 1 x ∈ S := by
      simpa only [Matrix.single_mul_single_same, mul_one] using S.mul_mem hx h01
    have h10x : Matrix.single (1 : Fin 2) 0 x ∈ S := by
      simpa only [Matrix.single_mul_single_same, one_mul] using S.mul_mem h10 hx
    have h11x : Matrix.single (1 : Fin 2) 1 x ∈ S := by
      simpa only [Matrix.single_mul_single_same, one_mul] using S.mul_mem h10 h01x
    fin_cases i <;> fin_cases j
    · exact hx
    · exact h01x
    · exact h10x
    · exact h11x
  intro A
  show A ∈ S
  rw [Matrix.matrix_eq_sum_single A]
  exact sum_mem fun i _ => sum_mem fun j _ => hsingle i j (A i j)

private noncomputable def cliffordBasis (q : QuadraticForm F V) [FiniteDimensional F V] :
    Module.Basis (Finset (Fin (Module.finrank F V))) F (CliffordAlgebra q) :=
  (Module.finBasis F V).ExteriorAlgebra.map (CliffordAlgebra.equivExterior q).symm

theorem finrank_clifford (q : QuadraticForm F V) [FiniteDimensional F V] :
    Module.finrank F (CliffordAlgebra q) = 2 ^ Module.finrank F V := by
  rw [Module.finrank_eq_card_basis (cliffordBasis q), Fintype.card_finset, Fintype.card_fin]

/-- Adjoining a hyperbolic plane gives two-by-two matrices over the original Clifford algebra. -/
noncomputable def hyperbolicPlaneEquiv (q : QuadraticForm F V) [FiniteDimensional F V] :
    CliffordAlgebra (q.prod (hyperbolicPlane F)) ≃ₐ[F]
      Matrix (Fin 2) (Fin 2) (CliffordAlgebra q) := by
  letI : FiniteDimensional F (CliffordAlgebra q) := Module.Finite.of_basis (cliffordBasis q)
  letI : FiniteDimensional F (CliffordAlgebra (q.prod (hyperbolicPlane F))) :=
    Module.Finite.of_basis (cliffordBasis (q.prod (hyperbolicPlane F)))
  have hrank : Module.finrank F (CliffordAlgebra (q.prod (hyperbolicPlane F))) =
      Module.finrank F (Matrix (Fin 2) (Fin 2) (CliffordAlgebra q)) := by
    rw [finrank_clifford, Module.finrank_matrix, finrank_clifford, Module.finrank_prod,
      Module.finrank_prod, Module.finrank_self, Fintype.card_fin, pow_add]
    ring
  have hsurj := matrixRep_surjective q
  exact AlgEquiv.ofBijective (matrixRep q)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (matrixRep q).toLinearMap) hrank).mpr hsurj, hsurj⟩

private noncomputable def emptyHyperbolicEquiv :
    (hyperbolicSum F 0).IsometryEquiv (0 : QuadraticForm F Unit) where
  toLinearEquiv :=
    { toFun := fun _ => ()
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_add' := fun _ _ => Subsingleton.elim _ _
      map_smul' := fun _ _ => Subsingleton.elim _ _ }
  map_app' t := by simp [hyperbolicSum, QuadraticMap.pi_apply]

private noncomputable def appendHyperbolic (n : ℕ) :
    ((hyperbolicSum F n).prod (hyperbolicPlane F)).IsometryEquiv (hyperbolicSum F (n + 1)) where
  toLinearEquiv := (LinearEquiv.prodComm F _ _).trans
    (Fin.consLinearEquiv F fun _ : Fin (n + 1) => F × F)
  map_app' t := by
    simp [hyperbolicSum, QuadraticMap.pi_apply, Fin.sum_univ_succ, add_comm]

/-- The Clifford algebra of a split form of dimension `2 * n` is a matrix
algebra of degree `2 ^ n` over the ground field. -/
noncomputable def hyperbolicSumEquiv (n : ℕ) :
    CliffordAlgebra (hyperbolicSum F n) ≃ₐ[F] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) F := by
  induction n with
  | zero =>
    let f := Algebra.ofId F (Matrix (Fin 1) (Fin 1) F)
    have hf : Function.Bijective f := by
      refine ⟨fun a b h => ?_, fun M => ⟨M 0 0, ?_⟩⟩
      · have h' := congrArg (fun M : Matrix (Fin 1) (Fin 1) F => M 0 0) h
        simpa [f, Matrix.algebraMap_matrix_apply] using h'
      · ext i j
        obtain rfl : i = 0 := Subsingleton.elim _ _
        obtain rfl : j = 0 := Subsingleton.elim _ _
        simp [f, Matrix.algebraMap_matrix_apply]
    exact (CliffordAlgebra.equivOfIsometry emptyHyperbolicEquiv).trans
      (CliffordAlgebraRing.equiv.trans (AlgEquiv.ofBijective f hf))
  | succ n ih =>
    let e : Fin 2 × Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) :=
      finProdFinEquiv.trans (finCongr (by rw [pow_succ, Nat.mul_comm]))
    exact (CliffordAlgebra.equivOfIsometry (appendHyperbolic n).symm).trans
      ((hyperbolicPlaneEquiv (hyperbolicSum F n)).trans
        (ih.mapMatrix.trans ((Matrix.compAlgEquiv _ _ _ _).trans
          (Matrix.reindexAlgEquiv F F e))))

theorem hyperbolicSum_nondegenerate (n : ℕ) : (hyperbolicSum F n).Nondegenerate := by
  apply nondegenerate_polar_iff.mp
  apply (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (fun x y => (polar_comm (hyperbolicSum F n) y x).trans)).mpr
  intro x hx
  funext i
  have hfirst := hx (Pi.single i (0, 1))
  have hsecond := hx (Pi.single i (1, 0))
  have hp (y : F × F) : polar (hyperbolicSum F n) x (Pi.single i y) =
      polar (hyperbolicPlane F) (x i) y := by
    rw [hyperbolicSum, QuadraticMap.Ring.polar_pi, Finset.sum_eq_single i, Pi.single_eq_same]
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  rw [polarBilin_apply_apply, hp] at hfirst hsecond
  have h₁ : (x i).1 = 0 := by
    simpa [polar, hyperbolicPlane_apply, mul_add] using hfirst
  have h₂ : (x i).2 = 0 := by
    simpa [polar, hyperbolicPlane_apply, add_mul] using hsecond
  exact Prod.ext h₁ h₂

universe v

theorem clifford_split_of_isAlgClosed {K W : Type v} [Field K] [IsAlgClosed K]
    [Invertible (2 : K)] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (q : QuadraticForm K W) (hq : q.Nondegenerate) (n : ℕ)
    (hd : Module.finrank K W = 2 * n) :
    Nonempty (CliffordAlgebra q ≃ₐ[K] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) K) := by
  have hs : Module.finrank K (Fin n → K × K) = 2 * n := by
    rw [Module.finrank_pi_fintype, Module.finrank_prod, Module.finrank_self]
    simp [Nat.mul_comm]
  obtain ⟨e⟩ := q.equivalent_weightedSumSquares_of_isAlgClosed
    (nondegenerate_associated_iff.mpr hq).1
  obtain ⟨f⟩ := (hyperbolicSum K n).equivalent_weightedSumSquares_of_isAlgClosed
    (nondegenerate_associated_iff.mpr (hyperbolicSum_nondegenerate n)).1
  rw [hd] at e
  rw [hs] at f
  exact ⟨(CliffordAlgebra.equivOfIsometry (e.trans f.symm)).trans (hyperbolicSumEquiv n)⟩

section Descent

open scoped TensorProduct
open TensorProduct

universe u

variable {K E : Type*} {A : Type u} [Field K] [Field E] [Ring A] [Algebra K E] [Algebra K A]

private theorem isSimpleRing_of_baseChange [Nontrivial A] [IsSimpleRing (E ⊗[K] A)] :
    IsSimpleRing A := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => or_iff_not_imp_right.mpr fun hI => ?_
  have inj (B : Type u) [Ring B] [Algebra K B] :
      Function.Injective (Algebra.TensorProduct.includeRight : B →ₐ[K] E ⊗[K] B) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap K E).injective
  let f : A →ₐ[K] I.ringCon.Quotient := I.ringCon.mkₐ (α := K)
  let g := Algebra.TensorProduct.map (AlgHom.id E E) f
  have : Nontrivial I.ringCon.Quotient := by
    refine ⟨⟨f 1, f 0, fun h => hI (I.one_mem_iff.mp ?_)⟩⟩
    let _ := I.ringCon.toSetoid
    change Quotient.mk' (1 : A) = Quotient.mk' 0 at h
    exact (I.mem_iff 1).mpr (Quotient.eq'.mp h)
  have := (inj I.ringCon.Quotient).nontrivial
  have hg : Function.Injective g := g.toRingHom.injective
  rw [← I.ker_ringCon_mk']
  apply (TwoSidedIdeal.ker_eq_bot f.toRingHom).mpr
  intro x y h
  change f x = f y at h
  apply inj A
  apply hg
  change g (1 ⊗ₜ[K] x) = g (1 ⊗ₜ[K] y)
  rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, h]

private theorem isCentral_of_baseChange [Algebra.IsCentral E (E ⊗[K] A)] :
    Algebra.IsCentral K A := by
  constructor
  intro x hx
  let i : A →ₐ[K] E ⊗[K] A := Algebra.TensorProduct.includeRight
  have hi : i x ∈ Subalgebra.center K (E ⊗[K] A) :=
    Algebra.TensorProduct.includeRight_map_center_le K E A
      (Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩)
  have hi' : i x ∈ Subalgebra.center E (E ⊗[K] A) := by
    simpa only [Subalgebra.mem_center_iff] using hi
  obtain ⟨e, he⟩ := Algebra.IsCentral.out (K := E) (D := E ⊗[K] A) hi'
  obtain ⟨r, hr⟩ := ((Algebra.ofId K E).toLinearMap).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K E).injective)
  have hr1 : r 1 = 1 := by simpa using LinearMap.congr_fun hr 1
  let s := (TensorProduct.lid K A).toLinearMap.comp (TensorProduct.map r (LinearMap.id (R := K)))
  have h := congrArg s he
  change s (e ⊗ₜ[K] (1 : A)) = s ((1 : E) ⊗ₜ[K] x) at h
  have h' : r e • (1 : A) = x := by
    simpa [s, TensorProduct.map_tmul, hr1] using h
  exact ⟨r e, (Algebra.algebraMap_eq_smul_one _).trans h'⟩

end Descent

section Diagonal

open scoped TensorProduct

private theorem diagonal_nondegenerate {I : Type*} [Fintype I] (a : I → F)
    (ha : ∀ i, a i ≠ 0) : (weightedSumSquares F a).Nondegenerate := by
  classical
  apply nondegenerate_polar_iff.mp
  apply (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (fun x y => (polar_comm (weightedSumSquares F a) y x).trans)).mpr
  intro x hx
  funext i
  have h := hx (Pi.single i 1)
  rw [polarBilin_apply_apply] at h
  have he : polar (weightedSumSquares F a) x (Pi.single i 1) = 2 * a i * x i := by
    simp only [polar, weightedSumSquares_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.add_apply, Pi.single_eq_same]
      ring
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [he] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (Invertible.ne_zero _) (ha i))

/-- A nondegenerate diagonal form of even dimension has a central simple
Clifford algebra. -/
theorem diagonal_clifford_central_simple (n : ℕ) (a : Fin (2 * n) → F)
    (ha : ∀ i, a i ≠ 0) :
    Algebra.IsCentral F (CliffordAlgebra (weightedSumSquares F a)) ∧
      IsSimpleRing (CliffordAlgebra (weightedSumSquares F a)) := by
  let E := AlgebraicClosure F
  have htwo : (2 : E) ≠ 0 := by
    intro h
    have h' : algebraMap F E (2 : F) = algebraMap F E 0 := by
      simpa only [map_ofNat, map_zero] using h
    exact Invertible.ne_zero (2 : F) ((algebraMap F E).injective h')
  let _ := invertibleOfNonzero htwo
  let q := weightedSumSquares F a
  let b := fun i => algebraMap F E (a i)
  let qE := weightedSumSquares E b
  have hb : ∀ i, b i ≠ 0 := by
    intro i h
    apply ha i
    apply (algebraMap F E).injective
    simpa only [b, map_zero] using h
  have hd : Module.finrank E (Fin (2 * n) → E) = 2 * n := by simp
  obtain ⟨e⟩ := clifford_split_of_isAlgClosed qE (diagonal_nondegenerate b hb) n hd
  let e' := (CliffordAlgebra.equivBaseChange E q).symm.trans
    ((CliffordAlgebra.equivOfIsometry
      (KaplanskyNineWittBaseChange.baseChangeDiagonal (E := E) a)).trans e)
  have : Nonempty (Fin (2 ^ n)) := ⟨⟨0, pow_pos (by decide) n⟩⟩
  have : IsSimpleRing (E ⊗[F] CliffordAlgebra q) :=
    IsSimpleRing.of_ringEquiv e'.symm.toRingEquiv inferInstance
  have : Algebra.IsCentral E (E ⊗[F] CliffordAlgebra q) :=
    Algebra.IsCentral.of_algEquiv E _ _ e'.symm
  exact ⟨isCentral_of_baseChange (E := E), isSimpleRing_of_baseChange (K := F) (E := E)⟩

end Diagonal

/-- The even Clifford algebra of a nondegenerate diagonal nine-dimensional
form is central simple. -/
theorem even_nine_central_simple (a : Fin 9 → F) (ha : ∀ i, a i ≠ 0) :
    Algebra.IsCentral F (even (weightedSumSquares F a)) ∧
      IsSimpleRing (even (weightedSumSquares F a)) := by
  let b : Fin 8 → F := fun i => -((a 0)⁻¹) * a i.succ
  have hb (i : Fin 8) : b i ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (ha 0))) (ha i.succ)
  obtain ⟨hc, hs⟩ := diagonal_clifford_central_simple 4 b hb
  let e := KaplanskyNineEvenCliffordBaseChange.evenNineEquivCliffordEight a (ha 0)
  exact ⟨Algebra.IsCentral.of_algEquiv F _ _ e.symm,
    IsSimpleRing.of_ringEquiv e.symm.toRingEquiv hs⟩

end KaplanskyNineHyperbolicClifford

theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  classical
  intro K _ _ a ha
  let _ : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  have hcoeff (i : Fin 9) : a i ≠ 0 := by
    intro h
    have hz : Pi.single i (1 : K) = 0 := ha _ (by
      simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp [h]
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp)
    exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun hz i)
  exact (KaplanskyNineHyperbolicClifford.even_nine_central_simple a hcoeff).2
