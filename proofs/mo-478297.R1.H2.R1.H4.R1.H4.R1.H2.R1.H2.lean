import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- The tower and comparison lemmas are adapted from OpenAI Math, Apache-2.0.
-- Source revision fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb.

-- TracialDevelopment
namespace OAI

noncomputable section
open scoped ComplexOrder InnerProductSpace
open Complex ContinuousLinearMap UniformSpace Completion

namespace Kadison

namespace TracialGNS

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

variable (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ a b : A, τ (a * b) = τ (b * a))

include hτ in
lemma norm_star_preGNS (a : A) : ‖τ.toPreGNS (star a)‖ = ‖τ.toPreGNS a‖ := by
  simp only [PositiveLinearMap.preGNS_norm_def, PositiveLinearMap.ofPreGNS_toPreGNS,
    star_star]
  rw [hτ]

noncomputable def rightMulPre (a : A) : τ.PreGNS →L[ℂ] τ.PreGNS :=
  (τ.toPreGNS.toLinearMap ∘ₗ LinearMap.mulRight ℂ a ∘ₗ τ.ofPreGNS.toLinearMap).mkContinuous
    ‖a‖ (fun x => by
      change ‖τ.toPreGNS (τ.ofPreGNS x * a)‖ ≤ ‖a‖ * ‖x‖
      calc
        _ = ‖τ.toPreGNS (star (τ.ofPreGNS x * a))‖ :=
          (norm_star_preGNS τ hτ _).symm
        _ = ‖τ.leftMulMapPreGNS (star a) (τ.toPreGNS (star (τ.ofPreGNS x)))‖ := by
          simp only [star_mul, PositiveLinearMap.leftMulMapPreGNS_apply,
            PositiveLinearMap.ofPreGNS_toPreGNS]
        _ ≤ ‖star a‖ * ‖τ.toPreGNS (star (τ.ofPreGNS x))‖ := by
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right
              (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _) (norm_nonneg _))
        _ = ‖a‖ * ‖x‖ := by
          rw [norm_star, norm_star_preGNS τ hτ, PositiveLinearMap.toPreGNS_ofPreGNS])

@[simp] lemma rightMulPre_apply (a : A) (x : τ.PreGNS) :
    rightMulPre τ hτ a x = τ.toPreGNS (τ.ofPreGNS x * a) := rfl

lemma norm_rightMulPre_le (a : A) : ‖rightMulPre τ hτ a‖ ≤ ‖a‖ := by
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

noncomputable def rightMul (a : A) : τ.GNS →L[ℂ] τ.GNS :=
  (rightMulPre τ hτ a).completion

@[simp] lemma rightMul_coe (a : A) (x : τ.PreGNS) :
    rightMul τ hτ a (x : τ.GNS) = (τ.toPreGNS (τ.ofPreGNS x * a) : τ.GNS) := by
  simp [rightMul]

lemma rightMul_mul (a b : A) :
    rightMul τ hτ (a * b) = rightMul τ hτ b * rightMul τ hτ a := by
  ext x
  induction x using Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih x => simp [mul_apply_eq_comp, mul_assoc]

lemma rightMul_one : rightMul τ hτ 1 = 1 := by
  ext x
  induction x using Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih x => simp

lemma left_right_commute (a b : A) :
    τ.gnsStarAlgHom a * rightMul τ hτ b = rightMul τ hτ b * τ.gnsStarAlgHom a := by
  ext x
  induction x using Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih x => simp [mul_apply_eq_comp, PositiveLinearMap.gnsStarAlgHom,
      PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe, mul_assoc]

lemma rightMul_star (a : A) : rightMul τ hτ (star a) = (rightMul τ hτ a).adjoint := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  induction x, y using Completion.induction_on₂ with
  | hp => apply isClosed_eq <;> fun_prop
  | ih x y =>
    simp only [rightMul_coe, Completion.inner_coe, PositiveLinearMap.preGNS_inner_def,
      PositiveLinearMap.ofPreGNS_toPreGNS, star_mul, star_star]
    rw [mul_assoc, hτ, mul_assoc]

noncomputable def vacuum : τ.GNS := (τ.toPreGNS 1 : τ.GNS)

lemma left_vacuum (a : A) : τ.gnsStarAlgHom a (vacuum τ) = (τ.toPreGNS a : τ.GNS) := by
  simp [vacuum, PositiveLinearMap.gnsStarAlgHom]

lemma right_vacuum (a : A) : rightMul τ hτ a (vacuum τ) = (τ.toPreGNS a : τ.GNS) := by
  simp [vacuum]

lemma vacuum_norm_sq : ‖vacuum τ‖ ^ 2 = (τ 1).re := by
  simp only [vacuum, Completion.norm_coe, PositiveLinearMap.preGNS_norm_def,
    PositiveLinearMap.ofPreGNS_toPreGNS, star_one, one_mul]
  exact Real.sq_sqrt (τ.map_nonneg (show (0 : A) ≤ 1 from zero_le_one)).1

lemma vacuum_norm (h1 : τ 1 = 1) : ‖vacuum τ‖ = 1 := by
  have h := vacuum_norm_sq τ
  rw [h1] at h
  have := norm_nonneg (vacuum τ)
  change ‖vacuum τ‖ ^ 2 = 1 at h
  nlinarith

lemma dense_cyclic_orbit : DenseRange (fun a : A => τ.gnsStarAlgHom a (vacuum τ)) := by
  have hd := Completion.denseRange_coe (α := τ.PreGNS)
  have he : (fun a : A => τ.gnsStarAlgHom a (vacuum τ)) =
      (fun x : τ.PreGNS => (x : τ.GNS)) ∘ τ.toPreGNS := by
    funext a
    exact left_vacuum τ a
  rw [he]
  exact hd.comp τ.toPreGNS.surjective.denseRange (Completion.continuous_coe _)

noncomputable def rightStarAlgHom : Aᵐᵒᵖ →⋆ₐ[ℂ] (τ.GNS →L[ℂ] τ.GNS) where
  toFun a := rightMul τ hτ a.unop
  map_one' := rightMul_one τ hτ
  map_zero' := by
    ext x
    induction x using Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x => simp [Completion.coe_zero]
  map_add' a b := by
    ext x
    induction x using Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x => simp [mul_add, Completion.coe_add]
  map_mul' a b := rightMul_mul τ hτ b.unop a.unop
  commutes' c := by
    ext x
    induction x using Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x => simp [Algebra.algebraMap_eq_smul_one, Completion.coe_smul]
  map_star' a := rightMul_star τ hτ a.unop

lemma rightMul_opNorm_le (a : A) : ‖rightMul τ hτ a‖ ≤ ‖a‖ := by
  exact NonUnitalStarAlgHom.norm_apply_le (rightStarAlgHom τ hτ) (MulOpposite.op a)

lemma coe_preGNS_eq_zero_iff
    (hfaith : ∀ a : A, τ (star a * a) = 0 → a = 0) (a : A) :
    (τ.toPreGNS a : τ.GNS) = 0 ↔ a = 0 := by
  constructor
  · intro h
    apply hfaith a
    have hn : ‖τ.toPreGNS a‖ = 0 := by
      rw [← Completion.norm_coe, h, norm_zero]
    have := τ.preGNS_norm_sq (τ.toPreGNS a)
    simpa [hn] using this.symm
  · rintro rfl
    simp [Completion.coe_zero]

lemma left_faithful (hfaith : ∀ a : A, τ (star a * a) = 0 → a = 0) :
    Function.Injective τ.gnsStarAlgHom := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  apply (coe_preGNS_eq_zero_iff τ hfaith a).mp
  rw [← left_vacuum τ a, ha, zero_apply]

lemma right_faithful (hfaith : ∀ a : A, τ (star a * a) = 0 → a = 0) :
    Function.Injective (rightStarAlgHom τ hτ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  apply MulOpposite.unop_injective
  apply (coe_preGNS_eq_zero_iff τ hfaith a.unop).mp
  rw [← right_vacuum τ hτ a.unop]
  change (rightStarAlgHom τ hτ a) (vacuum τ) = 0
  rw [ha, zero_apply]

lemma norm_left_eq (hfaith : ∀ a : A, τ (star a * a) = 0 → a = 0) (a : A) :
    ‖τ.gnsStarAlgHom a‖ = ‖a‖ :=
  NonUnitalStarAlgHom.norm_map _ (left_faithful τ hfaith) a

lemma norm_right_eq (hfaith : ∀ a : A, τ (star a * a) = 0 → a = 0) (a : A) :
    ‖rightMul τ hτ a‖ = ‖a‖ :=
  NonUnitalStarAlgHom.norm_map _ (right_faithful τ hτ hfaith) (MulOpposite.op a)

lemma coe_norm_sq (a : A) : ‖(τ.toPreGNS a : τ.GNS)‖ ^ 2 = (τ (star a * a)).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), Completion.inner_coe]
  rfl

lemma projection_norm_sq {p : A} (hp : IsStarProjection p) :
    ‖(τ.toPreGNS p : τ.GNS)‖ ^ 2 = (τ p).re := by
  rw [coe_norm_sq, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]

lemma norm_right_partial_isometry {v r : A} (hv : star v * v = r)
    {ξ : τ.GNS} (hξ : rightMul τ hτ r ξ = ξ) :
    ‖rightMul τ hτ (star v) ξ‖ = ‖ξ‖ := by
  have hcomp : (rightMul τ hτ (star v)).adjoint.comp (rightMul τ hτ (star v)) =
      rightMul τ hτ r := by
    change (rightMul τ hτ (star v)).adjoint * rightMul τ hτ (star v) = _
    rw [← rightMul_star, star_star, ← rightMul_mul, hv]
  have hs := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left
    (rightMul τ hτ (star v)) ξ
  rw [hcomp, hξ, ← norm_sq_eq_re_inner (𝕜 := ℂ)] at hs
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

@[simp] lemma left_coe (a b : A) :
    τ.gnsStarAlgHom a (τ.toPreGNS b : τ.GNS) = (τ.toPreGNS (a * b) : τ.GNS) := by
  simp [PositiveLinearMap.gnsStarAlgHom]

lemma mem_closure_corner_orbit {e r : A} (her : e * r = r)
    {ξ : τ.GNS} (heξ : τ.gnsStarAlgHom e ξ = ξ)
    (hrξ : rightMul τ hτ r ξ = ξ) :
    ξ ∈ closure (Set.range (fun a : A =>
      τ.gnsStarAlgHom (e * a * e) (τ.toPreGNS r : τ.GNS))) := by
  let F : τ.GNS →L[ℂ] τ.GNS := (τ.gnsStarAlgHom e).comp (rightMul τ hτ r)
  have hF : F ξ = ξ := by
    change τ.gnsStarAlgHom e (rightMul τ hτ r ξ) = ξ
    rw [hrξ, heξ]
  rw [← hF]
  apply map_mem_closure F.continuous (dense_cyclic_orbit τ ξ)
  rintro x ⟨a, rfl⟩
  refine ⟨a, ?_⟩
  change τ.gnsStarAlgHom (e * a * e) (τ.toPreGNS r : τ.GNS) =
    τ.gnsStarAlgHom e (rightMul τ hτ r (τ.gnsStarAlgHom a (vacuum τ)))
  simp only [left_vacuum, rightMul_coe, PositiveLinearMap.ofPreGNS_toPreGNS,
    left_coe, mul_assoc, her]

end TracialGNS

end Kadison
end

end OAI

-- TracialConjugation
namespace OAI

noncomputable section
open scoped ComplexOrder InnerProductSpace
open Complex ContinuousLinearMap UniformSpace Completion

namespace Kadison.TracialGNS

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

variable (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ a b : A, τ (a * b) = τ (b * a))

lemma rightMul_mem_unitary (u : unitary A) :
    rightMul τ hτ (u : A) ∈ unitary (τ.GNS →L[ℂ] τ.GNS) := by
  rw [Unitary.mem_iff]
  constructor
  · change (rightMul τ hτ (u : A)).adjoint * rightMul τ hτ (u : A) = 1
    rw [← rightMul_star, ← rightMul_mul, Unitary.mul_star_self_of_mem u.property, rightMul_one]
  · change rightMul τ hτ (u : A) * (rightMul τ hτ (u : A)).adjoint = 1
    rw [← rightMul_star, ← rightMul_mul, Unitary.coe_star_mul_self, rightMul_one]

noncomputable def conjugation (u : unitary A) : τ.GNS →ₗᵢ[ℂ] τ.GNS where
  toLinearMap := ((τ.gnsStarAlgHom (u : A)).comp
    (rightMul τ hτ (star u : A))).toLinearMap
  norm_map' x := by
    change ‖τ.gnsStarAlgHom (u : A) (rightMul τ hτ (star u : A) x)‖ = ‖x‖
    rw [ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.map_mem _ u.property)]
    exact ContinuousLinearMap.norm_map_of_mem_unitary
      (rightMul_mem_unitary τ hτ (star u)) x

@[simp] lemma conjugation_coe (u : unitary A) (a : A) :
    conjugation τ hτ u (τ.toPreGNS a : τ.GNS) =
      (τ.toPreGNS ((u : A) * a * (star u : A)) : τ.GNS) := by
  change τ.gnsStarAlgHom (u : A) (rightMul τ hτ (star u : A)
    (τ.toPreGNS a : τ.GNS)) = _
  rw [rightMul_coe, PositiveLinearMap.ofPreGNS_toPreGNS, left_coe, mul_assoc]

@[simp] lemma conjugation_vacuum (u : unitary A) :
    conjugation τ hτ u (vacuum τ) = vacuum τ := by
  rw [vacuum, conjugation_coe, mul_one, Unitary.mul_star_self_of_mem u.property]

noncomputable def algebraVector : A →ₗ[ℂ] τ.GNS :=
  (Completion.toComplL : τ.PreGNS →L[ℂ] τ.GNS).toLinearMap.comp τ.toPreGNS.toLinearMap

@[simp] lemma algebraVector_apply (a : A) : algebraVector τ a = (τ.toPreGNS a : τ.GNS) := rfl

lemma inner_algebraVector (a b : A) :
    inner ℂ (algebraVector τ a) (algebraVector τ b) = τ (star a * b) := by
  simp only [algebraVector_apply, Completion.inner_coe, PositiveLinearMap.preGNS_inner_def,
    PositiveLinearMap.ofPreGNS_toPreGNS]

lemma inner_vacuum_algebraVector (a : A) :
    inner ℂ (vacuum τ) (algebraVector τ a) = τ a := by
  change inner ℂ (algebraVector τ 1) (algebraVector τ a) = _
  rw [inner_algebraVector, star_one, one_mul]

lemma algebraVector_dense : DenseRange (algebraVector τ) := by
  have h := dense_cyclic_orbit τ
  change DenseRange (fun a => (τ.toPreGNS a : τ.GNS))
  simpa only [left_vacuum] using h

end Kadison.TracialGNS
end

end OAI

-- MatrixExpectation
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder BigOperators InnerProductSpace

namespace Kadison.MatrixExpectation

open Matrix TracialGNS

variable {A I : Type*} [CStarAlgebra A] [Fintype I] [DecidableEq I]

variable (φ : Matrix I I ℂ →⋆ₐ[ℂ] A)

def expectation : A →ₗ[ℂ] A :=
  (Fintype.card I:ℂ)⁻¹ • ∑ i,∑ j,
    (LinearMap.mulLeft ℂ (φ (single i j 1))).comp (LinearMap.mulRight ℂ (φ (single j i 1)))

lemma expectation_apply (a : A) : expectation φ a=
    (Fintype.card I:ℂ)⁻¹ • ∑ i,∑ j,φ (single i j 1)*a*φ (single j i 1) := by
  simp only [expectation,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply,
    LinearMap.mulLeft_apply,LinearMap.mulRight_apply,mul_assoc]

lemma star_expectation (a : A) : star (expectation φ a)=expectation φ (star a) := by
  rw [expectation_apply,expectation_apply]
  simp only [star_smul,star_sum,star_mul,←map_star,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_single,star_one,star_inv₀,star_natCast,mul_assoc]

lemma selfAdjoint {a : A} (ha : IsSelfAdjoint a) : IsSelfAdjoint (expectation φ a) := by
  change star (expectation φ a)=expectation φ a
  rw [star_expectation,ha.star_eq]

lemma single_left (a : A) (k l : I) :
    φ (single k l 1)*expectation φ a=
      (Fintype.card I:ℂ)⁻¹ • ∑ j,φ (single k j 1)*a*φ (single j l 1) := by
  rw [expectation_apply,mul_smul_comm,Finset.mul_sum]
  simp only [Finset.mul_sum,←mul_assoc,←map_mul]
  rw [Finset.sum_eq_single l]
  · simp only [single_mul_single_same,one_mul]
  · intro i hi hil
    apply Finset.sum_eq_zero
    intro j hj
    rw [single_mul_single_of_ne 1 k l i hil.symm 1,map_zero,zero_mul,zero_mul]
  · simp

lemma single_right (a : A) (k l : I) :
    expectation φ a*φ (single k l 1)=
      (Fintype.card I:ℂ)⁻¹ • ∑ j,φ (single k j 1)*a*φ (single j l 1) := by
  rw [expectation_apply,smul_mul_assoc,Finset.sum_mul]
  simp only [Finset.sum_mul,mul_assoc,←map_mul]
  rw [Finset.sum_eq_single k]
  · simp only [single_mul_single_same,one_mul]
  · intro i hi hik
    apply Finset.sum_eq_zero
    intro j hj
    rw [single_mul_single_of_ne 1 j i k hik 1,map_zero,mul_zero,mul_zero]
  · simp

lemma commutes (a : A) (x : Matrix I I ℂ) : φ x*expectation φ a=expectation φ a*φ x := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single x]
  conv_rhs => rw [Matrix.matrix_eq_sum_single x]
  simp only [map_sum,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  have hs : single k l (x k l)=(x k l) • single k l (1:ℂ) := by simp
  rw [hs,map_smul,smul_mul_assoc,mul_smul_comm,single_left,single_right]

lemma matrixSandwich (x : Matrix I I ℂ) (i j : I) :
    single i j 1*x*single j i 1=x j j • single i i 1 := by
  ext k l
  by_cases hik : i=k
  · subst k
    by_cases hil : i=l
    · subst l; simp [Matrix.mul_apply,Matrix.single,smul_eq_mul]
    · simp [Matrix.mul_apply,Matrix.single,smul_eq_mul,hil]
  · simp [Matrix.mul_apply,Matrix.single,smul_eq_mul,hik]

lemma matrixSum (x : Matrix I I ℂ) :
    (∑ i,∑ j,single i j 1*x*single j i 1)=x.trace • (1:Matrix I I ℂ) := by
  simp only [matrixSandwich,←Finset.sum_smul]
  simp only [Matrix.trace,Matrix.diag,←Finset.smul_sum,Matrix.sum_single_one]

lemma on_matrix (x : Matrix I I ℂ) :
    expectation φ (φ x)=((Fintype.card I:ℂ)⁻¹*x.trace) • (1:A) := by
  rw [expectation_apply]
  simp only [←map_mul,←map_sum]
  rw [matrixSum,map_smul,map_one,smul_smul]

variable [Nonempty I]

omit [DecidableEq I] in
lemma card_ne : (Fintype.card I:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero

lemma fixes (a : A) (ha : ∀ x : Matrix I I ℂ,φ x*a=a*φ x) : expectation φ a=a := by
  rw [expectation_apply]
  have he (i j : I) : φ (single i j 1)*a*φ (single j i 1)=a*φ (single i i 1) := by
    rw [ha,mul_assoc,←map_mul,single_mul_single_same,one_mul]
  have hsum : (∑ i,a*φ (single i i 1))=a := by
    rw [←Finset.mul_sum,←map_sum,Matrix.sum_single_one,map_one,mul_one]
  simp only [he,Finset.sum_const,Finset.card_univ]
  rw [←Finset.smul_sum,hsum,←Nat.cast_smul_eq_nsmul ℂ,smul_smul,
    inv_mul_cancel₀ (card_ne (I:=I)),one_smul]

lemma idempotent (a : A) : expectation φ (expectation φ a)=expectation φ a :=
  fixes φ _ (commutes φ a)

variable [PartialOrder A] [StarOrderedRing A]

variable (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ a b : A,τ (a*b)=τ (b*a))

omit [Nonempty I] in
include hτ in
lemma inner_symm (a b : A) :
    inner ℂ (algebraVector τ (expectation φ a)) (algebraVector τ b)=
      inner ℂ (algebraVector τ a) (algebraVector τ (expectation φ b)) := by
  rw [inner_algebraVector,inner_algebraVector,expectation_apply,expectation_apply]
  simp only [star_smul,star_sum,star_mul,←map_star,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_single,star_one,smul_mul_assoc,mul_smul_comm,
    Finset.sum_mul,Finset.mul_sum,map_smul,map_sum]
  congr 1
  · simp
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    simpa only [mul_assoc] using
      hτ (φ (single j i 1)) (star a*φ (single i j 1)*b)

include hτ in
lemma norm_vector_le (a : A) : ‖algebraVector τ (expectation φ a)‖≤‖algebraVector τ a‖ := by
  have hi := inner_symm φ τ hτ a (expectation φ a)
  rw [idempotent] at hi
  have hr := congrArg (RCLike.re : ℂ → ℝ) hi
  rw [←norm_sq_eq_re_inner (𝕜:=ℂ)] at hr
  have hb := re_inner_le_norm (𝕜:=ℂ) (algebraVector τ a) (algebraVector τ (expectation φ a))
  have h0 := norm_nonneg (algebraVector τ (expectation φ a))
  nlinarith [norm_nonneg (algebraVector τ a)]

include hτ in
lemma trace_preserving (a : A) : τ (expectation φ a)=τ a := by
  have he := fixes φ (1:A) (fun x => by rw [mul_one,one_mul])
  have hi := inner_symm φ τ hτ 1 a
  rw [he] at hi
  simpa only [inner_algebraVector,star_one,one_mul] using hi.symm

include hτ in
lemma on_matrix_trace (hone : τ 1=1) (x : Matrix I I ℂ) :
    expectation φ (φ x)=τ (φ x) • (1:A) := by
  have ht := trace_preserving φ τ hτ (φ x)
  rw [on_matrix,map_smul,hone,smul_eq_mul,mul_one] at ht
  rw [on_matrix,ht]

end Kadison.MatrixExpectation

end

end
end

end OAI

-- MatrixExpectationNested
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder BigOperators InnerProductSpace

namespace Kadison.MatrixExpectation

open TracialGNS

variable {A I J : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J] [Nonempty J]

variable (φ : Matrix I I ℂ →⋆ₐ[ℂ] A) (ψ : Matrix J J ℂ →⋆ₐ[ℂ] A)
  (hsub : φ.range≤ψ.range)

omit [PartialOrder A] [StarOrderedRing A] [Nonempty J] in
include hsub in
lemma nested_fixed (a : A) : expectation φ (expectation ψ a)=expectation ψ a := by
  apply fixes
  intro x
  obtain ⟨y,hy⟩ := hsub (show φ x∈φ.range from ⟨x,rfl⟩)
  change ψ y=φ x at hy
  rw [←hy]
  exact commutes ψ a y

variable (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ a b : A,τ (a*b)=τ (b*a))

omit [Nonempty J] in
include hsub hτ in
lemma nested_vector (a : A) :
    algebraVector τ (expectation ψ (expectation φ a))=algebraVector τ (expectation ψ a) := by
  apply (algebraVector_dense τ).eq_of_inner_left ℂ
  intro b
  rw [inner_symm ψ τ hτ,inner_symm φ τ hτ,nested_fixed φ ψ hsub,inner_symm ψ τ hτ]

omit [PartialOrder A] [StarOrderedRing A] in
lemma fixes_scalar (z : ℂ) : expectation φ (z • (1:A))=z • (1:A) := by
  rw [map_smul,fixes φ 1 (fun x => by rw [mul_one,one_mul])]

include hsub hτ in
lemma nested_norm_le (a : A) (z : ℂ) :
    ‖algebraVector τ (expectation ψ a-z • (1:A))‖≤
      ‖algebraVector τ (expectation φ a-z • (1:A))‖ := by
  have he : algebraVector τ (expectation ψ (expectation φ a-z • (1:A)))=
      algebraVector τ (expectation ψ a-z • (1:A)) := by
    rw [map_sub,fixes_scalar,map_sub,map_sub,nested_vector φ ψ hsub τ hτ]
  rw [←he]
  exact norm_vector_le ψ τ hτ _

end Kadison.MatrixExpectation

end

end
end

end OAI

-- WeakOperatorAlgebra
namespace OAI

noncomputable section

section

noncomputable section

open scoped InnerProductSpace Topology

open Filter

namespace Kadison.WeakOperatorLimit

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {l : Filter ι} [l.NeBot] {T : ι → H →L[ℂ] H} {W : H →L[ℂ] H}

variable (hlim : ∀ x y, Tendsto (fun i => inner ℂ (T i x) y) l (𝓝 (inner ℂ (W x) y)))

include hlim

omit [CompleteSpace H] in
lemma right_eq (A B : H →L[ℂ] H) (h : ∀ᶠ i in l, T i*A=B) : W*A=B := by
  ext x
  apply ext_inner_right ℂ
  intro y
  exact tendsto_nhds_unique (hlim (A x) y) (tendsto_const_nhds.congr' (by
    filter_upwards [h] with i hi
    exact congrArg (fun U : H →L[ℂ] H => inner ℂ (U x) y) hi.symm))

lemma intertwine (A B : H →L[ℂ] H) (h : ∀ᶠ i in l, T i*A=B*T i) : W*A=B*W := by
  ext x
  apply ext_inner_right ℂ
  intro y
  have he : ∀ᶠ i in l, inner ℂ (T i (A x)) y=inner ℂ (T i x) (star B y) := by
    filter_upwards [h] with i hi
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (fun U : H →L[ℂ] H => inner ℂ (U x) y) hi
  have hl := (hlim x (star B y)).congr' (he.mono fun _ hi => hi.symm)
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right] at hl
  exact tendsto_nhds_unique (hlim (A x) y) hl

lemma mem_vonNeumann (M : VonNeumannAlgebra H) (hM : ∀ᶠ i in l, T i∈M) : W∈M := by
  change W∈M.carrier
  rw [←M.centralizer_centralizer']
  intro a ha
  exact (intertwine hlim a a (hM.mono fun i hi => ha (T i) hi)).symm

end Kadison.WeakOperatorLimit

end

end
end

end OAI

-- WeakOperatorLimit
namespace OAI

noncomputable section

section

noncomputable section

open scoped Topology InnerProductSpace

open Filter

namespace Kadison.WeakOperatorLimit

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem exists_ultralimit (ω : Ultrafilter ι) (T : ι → E →L[ℂ] F)
    (C : ℝ) (hC : 0 ≤ C) (hT : ∀ i, ‖T i‖ ≤ C) :
    ∃ V : E →L[ℂ] F, ‖V‖ ≤ C ∧ ∀ x y,
      Tendsto (fun i => inner ℂ (T i x) y) (ω : Filter ι) (𝓝 (inner ℂ (V x) y)) := by
  have he : ∀ x : E, ∀ y : F, ∃ c : ℂ, ‖c‖ ≤ C*‖x‖*‖y‖ ∧
      Tendsto (fun i => inner ℂ (T i x) y) (ω : Filter ι) (𝓝 c) := by
    intro x y
    let f : ι → ℂ := fun i => inner ℂ (T i x) y
    have hf : ∀ i, f i ∈ Metric.closedBall (0 : ℂ) (C*‖x‖*‖y‖) := by
      intro i
      simp only [Metric.mem_closedBall,dist_zero_right]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (((T i).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (hT i) (norm_nonneg x))) (norm_nonneg y))
    obtain ⟨c,hc,hl⟩ := (isCompact_closedBall (0 : ℂ) (C*‖x‖*‖y‖)).ultrafilter_le_nhds
      (ω.map f) (by
        rw [Ultrafilter.coe_map,Filter.map_le_iff_le_comap,Filter.comap_principal]
        exact Filter.le_principal_iff.mpr (Filter.Eventually.of_forall hf))
    exact ⟨c,by simpa only [Metric.mem_closedBall,dist_zero_right] using hc,hl⟩
  choose L hL hlim using he
  have haddY : ∀ x y z, L x (y+z)=L x y+L x z := by
    intro x y z
    apply tendsto_nhds_unique (hlim x (y+z))
    simpa only [inner_add_right] using (hlim x y).add (hlim x z)
  have hsmulY : ∀ x (a : ℂ) y, L x (a • y)=a * L x y := by
    intro x a y
    apply tendsto_nhds_unique (hlim x (a • y))
    simpa only [inner_smul_right] using tendsto_const_nhds.mul (hlim x y)
  let q : E → StrongDual ℂ F := fun x =>
    ({ toFun := L x
       map_add' := haddY x
       map_smul' := fun a y => hsmulY x a y } : F →ₗ[ℂ] ℂ).mkContinuous
      (C*‖x‖) (hL x)
  have hq : ∀ x y, q x y=L x y := fun _ _ => rfl
  have haddX : ∀ x z y, L (x+z) y=L x y+L z y := by
    intro x z y
    apply tendsto_nhds_unique (hlim (x+z) y)
    simpa only [map_add,inner_add_left] using (hlim x y).add (hlim z y)
  have hsmulX : ∀ (a : ℂ) x y, L (a • x) y=star a * L x y := by
    intro a x y
    apply tendsto_nhds_unique (hlim (a • x) y)
    simpa only [map_smul,inner_smul_left,RCLike.star_def] using
      tendsto_const_nhds.mul (hlim x y)
  let V₀ : E →ₗ[ℂ] F :=
    { toFun := fun x => (InnerProductSpace.toDual ℂ F).symm (q x)
      map_add' := by
        intro x z
        apply ext_inner_right ℂ
        intro y
        simp only [inner_add_left,InnerProductSpace.toDual_symm_apply,hq,haddX]
      map_smul' := by
        intro a x
        apply ext_inner_right ℂ
        intro y
        simp only [inner_smul_left,InnerProductSpace.toDual_symm_apply,hq,hsmulX,
          RingHom.id_apply,RCLike.star_def] }
  have hV : ∀ x, ‖V₀ x‖ ≤ C*‖x‖ := by
    intro x
    change ‖(InnerProductSpace.toDual ℂ F).symm (q x)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hC (norm_nonneg x)) (hL x)
  refine ⟨V₀.mkContinuous C hV,LinearMap.mkContinuous_norm_le _ hC hV,?_⟩
  intro x y
  change Tendsto _ _ (𝓝 (inner ℂ ((InnerProductSpace.toDual ℂ F).symm (q x)) y))
  rw [InnerProductSpace.toDual_symm_apply,hq]
  exact hlim x y

omit [CompleteSpace F] in
theorem norm_le_of_tendsto {l : Filter ι} [l.NeBot] {T : ι → E →L[ℂ] F}
    {V : E →L[ℂ] F} (hlim : ∀ x y, Tendsto (fun i => inner ℂ (T i x) y) l
      (𝓝 (inner ℂ (V x) y))) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ᶠ i in l, ‖T i‖ ≤ C) : ‖V‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound V hC
  intro x
  have hi : ‖inner ℂ (V x) (V x)‖ ≤ C*‖x‖*‖V x‖ := by
    apply le_of_tendsto (hlim x (V x)).norm
    filter_upwards [hT] with i hi
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (((T i).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hi (norm_nonneg x))) (norm_nonneg _))
  rw [← inner_self_re_eq_norm,inner_self_eq_norm_mul_norm] at hi
  by_cases hv : ‖V x‖=0
  · rw [hv]; positivity
  · have hp : 0 < ‖V x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
    exact (mul_le_mul_iff_left₀ hp).mp (by simpa [pow_two,mul_comm,mul_left_comm,mul_assoc] using hi)

end Kadison.WeakOperatorLimit

end

end
end

end OAI

-- ProjectionChains
namespace OAI

noncomputable section

section

noncomputable section

open Filter ContinuousLinearMapWOT

open scoped ComplexOrder InnerProductSpace Topology

namespace Kadison.ProjectionChains

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem monotone_ultralimit [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (ω : Ultrafilter ι) (hω : (ω : Filter ι)≤atTop)
    (P : ι → H →L[ℂ] H) (hp : ∀ i, IsStarProjection (P i)) (hmono : Monotone P) :
    ∃ W : H →L[ℂ] H, IsStarProjection W ∧ (∀ i, P i≤W) ∧
      Tendsto (fun i => ofCLM (P i)) (ω : Filter ι) (𝓝 (ofCLM W)) ∧
      ∀ Q : H →L[ℂ] H, IsStarProjection Q → (∀ i, P i≤Q) → W≤Q := by
  obtain ⟨W,_,hlim⟩ := WeakOperatorLimit.exists_ultralimit ω P 1 zero_le_one
    (fun i => (hp i).norm_le (P i))
  have hWot : Tendsto (fun i => ofCLM (P i)) (ω : Filter ι) (𝓝 (ofCLM W)) := by
    apply tendsto_iff_forall_inner_apply_tendsto.mpr
    intro x y
    simpa only [RCLike.star_def,inner_conj_symm,ofCLM_apply] using (hlim x y).star
  have hself : IsSelfAdjoint W := by
    have heq : star (ofCLM W)=ofCLM W := tendsto_nhds_unique hWot.star
      (hWot.congr' (Filter.Eventually.of_forall fun i => by
        change ofCLM (P i)=star (ofCLM (P i))
        apply toCLM_injective
        exact (hp i).isSelfAdjoint.star_eq.symm))
    exact congrArg toCLM heq
  have hWP : ∀ i, W*P i=P i := by
    intro i
    apply WeakOperatorLimit.right_eq hlim
    apply ((eventually_ge_atTop i).filter_mono hω).mono
    intro j hij
    exact ((hp i).le_iff_mul_eq_right (hp j)).mp (hmono hij)
  have hWsq : W*W=W := by
    have hh := WeakOperatorLimit.intertwine hlim 1 W (Filter.Eventually.of_forall
      fun i => by simpa only [mul_one] using (hWP i).symm)
    simpa only [mul_one] using hh.symm
  have hproj : IsStarProjection W := ⟨hWsq,hself⟩
  refine ⟨W,hproj,fun i => ((hp i).le_iff_mul_eq_right hproj).mpr (hWP i),hWot,?_⟩
  intro Q hQ hPQ
  have hh := WeakOperatorLimit.intertwine hlim Q 1 (Filter.Eventually.of_forall
    fun i => by simpa only [one_mul] using ((hp i).le_iff_mul_eq_left hQ).mp (hPQ i))
  apply (hproj.le_iff_mul_eq_left hQ).mpr
  simpa only [one_mul] using hh

variable (M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) →ₚ[ℂ] ℂ)

variable (e : H →L[ℂ] H) (t : ℝ)

abbrev TraceCut := {p : H →L[ℂ] H // p∈M ∧ IsStarProjection p ∧ p≤e ∧ (τ p).re≤t}

theorem cut_chain_upper (he : IsStarProjection e)
    (hτ : Continuous (fun T : H →WOT[ℂ] H => (τ T.toCLM).re))
    (c : Set (TraceCut M τ e t)) (hc : IsChain (·≤·) c) (hne : c.Nonempty) : BddAbove c := by
  let : Nonempty c := hne.to_subtype
  let : IsDirectedOrder c := hc.directedOn.isDirectedOrder
  let ω : Ultrafilter c := Ultrafilter.of atTop
  have hω : (ω : Filter c)≤atTop := Ultrafilter.of_le atTop
  let P : c → H →L[ℂ] H := fun v => v.val.val
  obtain ⟨W,hW,hPW,hlim,hLeast⟩ := monotone_ultralimit ω hω P (fun i => i.val.property.2.1)
    (fun _ _ h => h)
  have hscalar : ∀ x y, Tendsto (fun i => inner ℂ (P i x) y) (ω : Filter c)
      (𝓝 (inner ℂ (W x) y)) := by
    intro x y
    have h := tendsto_iff_forall_inner_apply_tendsto.mp hlim x y
    simpa only [RCLike.star_def,inner_conj_symm,ofCLM_apply] using h.star
  have hWM : W∈M := WeakOperatorLimit.mem_vonNeumann hscalar M
    (Filter.Eventually.of_forall fun i => i.val.property.1)
  have hWe : W≤e := hLeast e he (fun i => i.val.property.2.2.1)
  have htrace : (τ W).re≤t := le_of_tendsto ((hτ.tendsto (ofCLM W)).comp hlim)
    (Filter.Eventually.of_forall fun i : c => i.val.property.2.2.2)
  refine ⟨⟨W,hWM,hW,hWe,htrace⟩,?_⟩
  intro p hp
  exact hPW ⟨p,hp⟩

end Kadison.ProjectionChains

end

end
end

end OAI

-- DiffuseProjection
namespace OAI

noncomputable section

section

noncomputable section

open Filter

open scoped ComplexOrder InnerProductSpace Topology

namespace Kadison.DiffuseProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def HasNoMinimalProjections (M : VonNeumannAlgebra H) : Prop :=
  ∀ p∈M, IsStarProjection p → p≠0 →
    ∃ q∈M, IsStarProjection q ∧ q≠0 ∧ q≠p ∧ q≤p

variable (M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) →ₚ[ℂ] ℂ)

variable (hM : HasNoMinimalProjections M)

include hM

lemma exists_half {p : H →L[ℂ] H} (hpM : p∈M) (hp : IsStarProjection p) (hpn : p≠0) :
    ∃ q∈M, IsStarProjection q ∧ q≠0 ∧ q≤p ∧ (τ q).re≤(τ p).re/2 := by
  obtain ⟨q,hqM,hq,hqn,hqp,hqle⟩ := hM p hpM hp hpn
  by_cases hsmall : (τ q).re≤(τ p).re/2
  · exact ⟨q,hqM,hq,hqn,hqle,hsmall⟩
  · have hr : IsStarProjection (p-q) := hq.sub_of_mul_eq_left hp
      ((hq.le_iff_mul_eq_left hp).mp hqle)
    refine ⟨p-q,M.sub_mem hpM hqM,hr,?_,?_,?_⟩
    · exact fun h => hqp (sub_eq_zero.mp h).symm
    · exact sub_le_self p hq.nonneg
    · rw [map_sub,Complex.sub_re]
      linarith

lemma exists_geometric {p : H →L[ℂ] H} (hpM : p∈M) (hp : IsStarProjection p) (hpn : p≠0)
    (n : ℕ) : ∃ q∈M, IsStarProjection q ∧ q≠0 ∧ q≤p ∧ (τ q).re≤(1/2:ℝ)^n*(τ p).re := by
  induction n with
  | zero => exact ⟨p,hpM,hp,hpn,le_rfl,by simp⟩
  | succ n ih =>
    obtain ⟨q,hqM,hq,hqn,hqle,hqtrace⟩ := ih
    obtain ⟨r,hrM,hr,hrn,hrle,hrtrace⟩ := exists_half M τ hM hqM hq hqn
    refine ⟨r,hrM,hr,hrn,hrle.trans hqle,?_⟩
    rw [pow_succ]
    nlinarith

theorem exists_small {p : H →L[ℂ] H} (hpM : p∈M) (hp : IsStarProjection p) (hpn : p≠0)
    {ε : ℝ} (hε : 0<ε) : ∃ q∈M, IsStarProjection q ∧ q≠0 ∧ q≤p ∧ (τ q).re<ε := by
  have hlim : Tendsto (fun n : ℕ => (1/2:ℝ)^n*(τ p).re) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).mul_const (τ p).re
  obtain ⟨n,hn⟩ := (hlim.eventually_lt_const hε).exists
  obtain ⟨q,hqM,hq,hqn,hqle,hqtrace⟩ := exists_geometric M τ hM hpM hp hpn n
  exact ⟨q,hqM,hq,hqn,hqle,hqtrace.trans_lt hn⟩

theorem exists_prescribed_trace
    (hτ : Continuous (fun T : H →WOT[ℂ] H => (τ T.toCLM).re))
    {e : H →L[ℂ] H} (heM : e∈M) (he : IsStarProjection e)
    {t : ℝ} (ht : 0≤t) (hte : t≤(τ e).re) :
    ∃ p∈M, IsStarProjection p ∧ p≤e ∧ (τ p).re=t := by
  let p0 : ProjectionChains.TraceCut M τ e t :=
    ⟨0,M.zero_mem,IsStarProjection.zero _,he.nonneg,by simpa using ht⟩
  let : Nonempty (ProjectionChains.TraceCut M τ e t) := ⟨p0⟩
  obtain ⟨p,hmax⟩ := zorn_le_nonempty
    (ProjectionChains.cut_chain_upper M τ e t he hτ)
  have hpM := p.property.1
  have hp := p.property.2.1
  have hpe := p.property.2.2.1
  have hpt := p.property.2.2.2
  refine ⟨p.val,hpM,hp,hpe,?_⟩
  apply le_antisymm hpt
  by_contra! hlt
  have hres : IsStarProjection (e-p.val) := hp.sub_of_mul_eq_left he
    ((hp.le_iff_mul_eq_left he).mp hpe)
  have hresM : e-p.val∈M := M.sub_mem heM hpM
  have hresn : e-p.val≠0 := by
    intro hz
    have hpE := sub_eq_zero.mp hz
    rw [hpE] at hte
    exact (not_lt_of_ge hte) hlt
  obtain ⟨q,hqM,hq,hqn,hqle,hqtrace⟩ := exists_small M τ hM hresM hres hresn
    (sub_pos.mpr hlt)
  have hpq : p.val*q=0 := by
    have hqfix := (hq.le_iff_mul_eq_right hres).mp hqle
    have hpefix := (hp.le_iff_mul_eq_left he).mp hpe
    calc
      _=p.val*((e-p.val)*q) := by rw [hqfix]
      _=0 := by rw [←mul_assoc,mul_sub,hpefix,hp.isIdempotentElem.eq,sub_self,zero_mul]
  have hsumproj : IsStarProjection (p.val+q) := hp.add hq hpq
  have hsume : p.val+q≤e := by
    calc
      _≤p.val+(e-p.val) := add_le_add_right hqle _
      _=e := by abel
  have hsumtrace : (τ (p.val+q)).re≤t := by
    rw [map_add,Complex.add_re]
    linarith
  let r : ProjectionChains.TraceCut M τ e t :=
    ⟨p.val+q,M.add_mem hpM hqM,hsumproj,hsume,hsumtrace⟩
  have hpr : p≤r := le_add_of_nonneg_right hq.nonneg
  have heq : r=p := le_antisymm (hmax hpr) hpr
  have hval := congrArg Subtype.val heq
  change p.val+q=p.val at hval
  exact hqn (add_left_cancel (hval.trans (add_zero p.val).symm))

end Kadison.DiffuseProjection

end

end
end

end OAI

-- BicommutantOrbit
namespace OAI

noncomputable section
open scoped ComplexOrder InnerProductSpace
open Complex ContinuousLinearMap UniformSpace Completion
open scoped InnerProductSpace
open scoped TensorProduct
open scoped TensorProduct InnerProductSpace Topology
open UniformSpace Completion Filter
open scoped TensorProduct
open UniformSpace Completion
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kadison

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def orbitSubmodule (S : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) : Submodule ℂ H where
  carrier := {x | ∃ a : H →L[ℂ] H, a ∈ S ∧ a ξ = x}
  zero_mem' := ⟨0, S.zero_mem, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, S.add_mem ha hb, rfl⟩
  smul_mem' := by
    rintro c x ⟨a, ha, rfl⟩
    exact ⟨c • a, S.smul_mem ha c, rfl⟩

def cyclicSubspace (S : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) : Submodule ℂ H :=
  (orbitSubmodule S ξ).topologicalClosure

instance (S : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) : IsClosed ((cyclicSubspace S ξ : Submodule ℂ H) : Set H) :=
  (orbitSubmodule S ξ).isClosed_topologicalClosure

lemma mem_cyclicSubspace_self (S : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) :
    ξ ∈ cyclicSubspace S ξ := by
  exact (orbitSubmodule S ξ).le_topologicalClosure ⟨1, S.one_mem, by simp⟩

lemma cyclicSubspace_invariant (S : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H)
    {a : H →L[ℂ] H} (ha : a ∈ S) :
    ∀ x ∈ cyclicSubspace S ξ, a x ∈ cyclicSubspace S ξ := by
  intro x hx
  apply closure_minimal (t := {x | a x ∈ cyclicSubspace S ξ}) ?_ ?_ hx
  · rintro y ⟨b, hb, rfl⟩
    exact (orbitSubmodule S ξ).le_topologicalClosure
      ⟨a * b, S.mul_mem ha hb, rfl⟩
  · exact (orbitSubmodule S ξ).isClosed_topologicalClosure.preimage a.continuous

lemma projection_commutes_of_invariant (P : Submodule ℂ H) [P.HasOrthogonalProjection]
    (a : H →L[ℂ] H)
    (ha : ∀ x ∈ P, a x ∈ P) (hstar : ∀ x ∈ P, (star a) x ∈ P) :
    P.starProjection * a = a * P.starProjection := by
  ext x
  change P.starProjection (a x) = a (P.starProjection x)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ha _ (P.starProjection_apply_mem x)
  · intro w hw
    rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_right]
    exact Submodule.starProjection_inner_eq_zero x _ (hstar w hw)

lemma cyclic_projection_mem_commutant (S : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) :
    (cyclicSubspace S ξ).starProjection ∈ Set.centralizer (S : Set (H →L[ℂ] H)) := by
  intro a ha
  exact (projection_commutes_of_invariant (cyclicSubspace S ξ) a
    (cyclicSubspace_invariant S ξ ha) (cyclicSubspace_invariant S ξ (star_mem ha))).symm

theorem bicommutant_mem_cyclicSubspace (S : StarSubalgebra ℂ (H →L[ℂ] H))
    {T : H →L[ℂ] H} (hT : T ∈ Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))))
    (ξ : H) : T ξ ∈ cyclicSubspace S ξ := by
  apply Submodule.starProjection_eq_self_iff.mp
  have h := congrArg (fun R : H →L[ℂ] H => R ξ)
    (hT _ (cyclic_projection_mem_commutant S ξ))
  simpa only [mul_apply_eq_comp,
    Submodule.starProjection_eq_self_iff.mpr (mem_cyclicSubspace_self S ξ)] using h

end Kadison
end

end OAI

-- PolarDecomposition
namespace OAI

noncomputable section

section

noncomputable section

open scoped InnerProductSpace ComplexOrder Topology

namespace Kadison.Polar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma norm_abs_apply (T : H →L[ℂ] H) (x : H) : ‖CFC.abs T x‖=‖T x‖ := by
  have hs : star (CFC.abs T)=CFC.abs T := (IsSelfAdjoint.of_nonneg (CFC.abs_nonneg T)).star_eq
  have he : inner ℂ (CFC.abs T x) (CFC.abs T x)=inner ℂ (T x) (T x) := by
    rw [←ContinuousLinearMap.adjoint_inner_right,←ContinuousLinearMap.star_eq_adjoint,hs]
    change inner ℂ x ((CFC.abs T*CFC.abs T) x)=_
    rw [CFC.abs_mul_abs,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hn : ‖CFC.abs T x‖^2=‖T x‖^2 := by
    rw [@norm_sq_eq_re_inner ℂ H _ _,@norm_sq_eq_re_inner ℂ H _ _]
    exact congrArg RCLike.re he
  nlinarith [norm_nonneg (CFC.abs T x),norm_nonneg (T x)]

def initial (T : H →L[ℂ] H) : Submodule ℂ H :=
  (LinearMap.range (CFC.abs T).toLinearMap).topologicalClosure

instance (T : H →L[ℂ] H) : CompleteSpace (initial T) :=
  (LinearMap.range (CFC.abs T).toLinearMap).isClosed_topologicalClosure.completeSpace_coe

def absToInitial (T : H →L[ℂ] H) : H →ₗ[ℂ] initial T :=
  (CFC.abs T).toLinearMap.codRestrict (initial T) (fun x =>
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x))

lemma absToInitial_dense (T : H →L[ℂ] H) : DenseRange (absToInitial T) := by
  let inc : LinearMap.range (CFC.abs T).toLinearMap → initial T :=
    fun x => ⟨x.val,Submodule.le_topologicalClosure _ x.property⟩
  have hi : DenseRange inc := by
    change DenseRange (Set.inclusion (Submodule.le_topologicalClosure _))
    apply (denseRange_inclusion_iff _).2
    exact fun _ h => h
  have hs : Function.Surjective (CFC.abs T).toLinearMap.rangeRestrict := by
    rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩
  exact hi.comp hs.denseRange (continuous_inclusion (Submodule.le_topologicalClosure _))

def initialMap (T : H →L[ℂ] H) : initial T →L[ℂ] H :=
  T.toLinearMap.extendOfNorm (absToInitial T)

lemma initialMap_abs (T : H →L[ℂ] H) (x : H) :
    initialMap T (absToInitial T x)=T x := by
  apply LinearMap.extendOfNorm_eq (absToInitial_dense T)
  refine ⟨1,fun x => ?_⟩
  change ‖T x‖≤1*‖CFC.abs T x‖
  rw [one_mul,norm_abs_apply]

lemma initialMap_norm (T : H →L[ℂ] H) (x : initial T) : ‖initialMap T x‖=‖x‖ := by
  refine (absToInitial_dense T).induction_on x
    (isClosed_eq (initialMap T).continuous.norm continuous_norm) ?_
  intro y
  rw [initialMap_abs]
  exact (norm_abs_apply T y).symm

def partialIsometry (T : H →L[ℂ] H) : H →L[ℂ] H :=
  (initialMap T).comp (initial T).orthogonalProjectionOnto

lemma partialIsometry_mem (T : H →L[ℂ] H) (x : initial T) :
    partialIsometry T x=initialMap T x := by
  exact congrArg (initialMap T)
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x)

lemma factorization (T : H →L[ℂ] H) : partialIsometry T*CFC.abs T=T := by
  ext x
  change partialIsometry T (absToInitial T x)=T x
  rw [partialIsometry_mem,initialMap_abs]

lemma initialMap_adjoint_comp (T : H →L[ℂ] H) :
    (initialMap T).adjoint.comp (initialMap T)=1 :=
  (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp (initialMap_norm T)

lemma partialIsometry_initial (T : H →L[ℂ] H) :
    star (partialIsometry T)*partialIsometry T=(initial T).starProjection := by
  change (partialIsometry T).adjoint.comp (partialIsometry T)=_
  rw [partialIsometry,ContinuousLinearMap.adjoint_comp,Submodule.adjoint_orthogonalProjectionOnto,
    ContinuousLinearMap.comp_assoc,←ContinuousLinearMap.comp_assoc (initialMap T).adjoint,
    initialMap_adjoint_comp]
  simp only [ContinuousLinearMap.one_def,ContinuousLinearMap.id_comp]
  rfl

lemma partialIsometry_mul_initial (T : H →L[ℂ] H) :
    partialIsometry T*(initial T).starProjection=partialIsometry T := by
  ext x
  change initialMap T ((initial T).orthogonalProjectionOnto ((initial T).starProjection x))=_
  rw [Submodule.starProjection_apply,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rfl

lemma partialIsometry_final_projection (T : H →L[ℂ] H) :
    IsStarProjection (partialIsometry T*star (partialIsometry T)) := by
  constructor
  · change (partialIsometry T*star (partialIsometry T))*(partialIsometry T*star (partialIsometry T))=_
    calc
      _=(partialIsometry T*(star (partialIsometry T)*partialIsometry T))*star (partialIsometry T) := by noncomm_ring
      _=partialIsometry T*star (partialIsometry T) := by rw [partialIsometry_initial,partialIsometry_mul_initial]
  · exact IsSelfAdjoint.mul_star_self _

lemma initial_invariant (T B : H →L[ℂ] H) (hB : Commute (CFC.abs T) B) :
    ∀ x∈initial T, B x∈initial T := by
  intro x hx
  apply closure_minimal (t := {x : H | B x∈initial T}) ?_ ?_ hx
  · rintro y ⟨z,rfl⟩
    apply Submodule.le_topologicalClosure
    exact ⟨B z,congrArg (fun R : H →L[ℂ] H => R z) hB.eq⟩
  · exact (LinearMap.range (CFC.abs T).toLinearMap).isClosed_topologicalClosure.preimage B.continuous

lemma projection_commutes (P : Submodule ℂ H) [P.HasOrthogonalProjection]
    (B : H →L[ℂ] H) (hB : ∀ x∈P, B x∈P) (hsB : ∀ x∈P, star B x∈P) :
    P.starProjection*B=B*P.starProjection := by
  ext x
  change P.starProjection (B x)=B (P.starProjection x)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hB _ (P.starProjection_apply_mem x)
  · intro w hw
    rw [←map_sub,←ContinuousLinearMap.adjoint_inner_right]
    exact Submodule.starProjection_inner_eq_zero x _ (hsB w hw)

lemma partialIsometry_commutes (T B : H →L[ℂ] H)
    (hB : Commute T B) (hsB : Commute T (star B)) :
    Commute (partialIsometry T) B := by
  have hab : Commute (CFC.abs T) B := hB.cfcAbs_left hsB
  have habs : Commute (CFC.abs T) (star B) := hsB.cfcAbs_left (by simpa using hB)
  have hp := projection_commutes (initial T) B (initial_invariant T B hab)
    (initial_invariant T (star B) habs)
  have hgen : ∀ x : initial T, partialIsometry T (B x)=B (partialIsometry T x) := by
    intro x
    refine (absToInitial_dense T).induction_on x
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    · intro y
      have haby := congrArg (fun R : H →L[ℂ] H => R y) hab.eq
      change CFC.abs T (B y)=B (CFC.abs T y) at haby
      have ht := congrArg (fun R : H →L[ℂ] H => R y) hB.eq
      change T (B y)=B (T y) at ht
      have hf : ∀ z, partialIsometry T (CFC.abs T z)=T z := fun z =>
        congrArg (fun R : H →L[ℂ] H => R z) (factorization T)
      change partialIsometry T (B (CFC.abs T y))=B (partialIsometry T (CFC.abs T y))
      rw [←haby,hf,hf]
      exact ht
  have hvp : ∀ x : H, partialIsometry T ((initial T).starProjection x)=partialIsometry T x :=
    fun x => congrArg (fun R : H →L[ℂ] H => R x) (partialIsometry_mul_initial T)
  change partialIsometry T*B=B*partialIsometry T
  ext x
  change partialIsometry T (B x)=B (partialIsometry T x)
  rw [←hvp (B x)]
  rw [show (initial T).starProjection (B x)=B ((initial T).starProjection x) from
    congrArg (fun R : H →L[ℂ] H => R x) hp]
  rw [hgen ⟨(initial T).starProjection x,(initial T).starProjection_apply_mem x⟩,hvp]

theorem partialIsometry_mem_vonNeumann (M : VonNeumannAlgebra H)
    {T : H →L[ℂ] H} (hT : T∈M) : partialIsometry T∈M := by
  change partialIsometry T∈M.carrier
  rw [←M.centralizer_centralizer']
  intro B hB
  have hb : Commute T B := hB T hT
  have hs : Commute T (star B) := by
    simpa only [star_star] using (show Commute (star T) B from hB (star T) (star_mem hT)).star_star
  exact (partialIsometry_commutes T B hb hs).eq.symm

end Kadison.Polar

end

end
end

end OAI

-- PolarSupport
namespace OAI

noncomputable section

section

noncomputable section

open scoped InnerProductSpace ComplexOrder Topology

namespace Kadison.Polar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def leftSupport (T : H →L[ℂ] H) : H →L[ℂ] H :=
  partialIsometry T*star (partialIsometry T)

def rightSupport (T : H →L[ℂ] H) : H →L[ℂ] H := (initial T).starProjection

lemma isProjection_leftSupport (T : H →L[ℂ] H) : IsStarProjection (leftSupport T) :=
  partialIsometry_final_projection T

lemma isProjection_rightSupport (T : H →L[ℂ] H) : IsStarProjection (rightSupport T) :=
  isStarProjection_starProjection

lemma initial_mul_abs (T : H →L[ℂ] H) : rightSupport T*CFC.abs T=CFC.abs T := by
  ext x
  apply Submodule.starProjection_eq_self_iff.mpr
  exact (absToInitial T x).property

lemma abs_mul_initial (T : H →L[ℂ] H) : CFC.abs T*rightSupport T=CFC.abs T := by
  have hs : star (CFC.abs T)=CFC.abs T := (IsSelfAdjoint.of_nonneg (CFC.abs_nonneg T)).star_eq
  simpa only [star_mul,hs,(isProjection_rightSupport T).isSelfAdjoint.star_eq] using
    congrArg star (initial_mul_abs T)

lemma mul_rightSupport (T : H →L[ℂ] H) : T*rightSupport T=T := by
  calc
    _=(partialIsometry T*CFC.abs T)*rightSupport T := by rw [factorization]
    _=partialIsometry T*CFC.abs T := by rw [mul_assoc,abs_mul_initial]
    _=T := factorization T

lemma partialIsometry_triple (T : H →L[ℂ] H) :
    partialIsometry T*star (partialIsometry T)*partialIsometry T=partialIsometry T := by
  rw [mul_assoc,partialIsometry_initial,partialIsometry_mul_initial]

lemma leftSupport_mul (T : H →L[ℂ] H) : leftSupport T*T=T := by
  calc
    _=(partialIsometry T*star (partialIsometry T))*(partialIsometry T*CFC.abs T) := by
      rw [factorization]; rfl
    _=partialIsometry T*CFC.abs T := by rw [←mul_assoc,partialIsometry_triple]
    _=T := factorization T

lemma mul_partialIsometry_of_mul (T e : H →L[ℂ] H) (he : e*T=T) :
    e*partialIsometry T=partialIsometry T := by
  have h : ∀ x : initial T, e (initialMap T x)=initialMap T x := by
    intro x
    refine (absToInitial_dense T).induction_on x
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro y
    rw [initialMap_abs]
    exact congrArg (fun R : H →L[ℂ] H => R y) he
  ext x
  exact h ((initial T).orthogonalProjectionOnto x)

lemma leftSupport_le (T e : H →L[ℂ] H) (he : IsStarProjection e) (hT : e*T=T) :
    leftSupport T≤e := by
  apply ((isProjection_leftSupport T).le_iff_mul_eq_right he).mpr
  change e*(partialIsometry T*star (partialIsometry T))=_
  rw [←mul_assoc,mul_partialIsometry_of_mul T e hT]
  rfl

lemma abs_mul_of_mul (T e : H →L[ℂ] H) (hT : T*e=T) : CFC.abs T*e=CFC.abs T := by
  ext x
  have ht : T (e x-x)=0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg (fun R : H →L[ℂ] H => R x) hT)
  have ha : CFC.abs T (e x-x)=0 := by
    apply norm_eq_zero.mp
    rw [norm_abs_apply,ht,norm_zero]
  change CFC.abs T (e x)=CFC.abs T x
  exact sub_eq_zero.mp (by simpa only [map_sub] using ha)

lemma rightSupport_le (T e : H →L[ℂ] H) (he : IsStarProjection e) (hT : T*e=T) :
    rightSupport T≤e := by
  have hs : star (CFC.abs T)=CFC.abs T := (IsSelfAdjoint.of_nonneg (CFC.abs_nonneg T)).star_eq
  have hea : e*CFC.abs T=CFC.abs T := by
    simpa only [star_mul,hs,he.isSelfAdjoint.star_eq] using congrArg star (abs_mul_of_mul T e hT)
  have hfix : ∀ x : initial T, e x=x := by
    intro x
    refine (absToInitial_dense T).induction_on x
      (isClosed_eq (e.continuous.comp continuous_subtype_val) continuous_subtype_val) ?_
    intro y
    exact congrArg (fun R : H →L[ℂ] H => R y) hea
  apply ((isProjection_rightSupport T).le_iff_mul_eq_right he).mpr
  ext x
  exact hfix ⟨(initial T).starProjection x,(initial T).starProjection_apply_mem x⟩

lemma leftSupport_mem (M : VonNeumannAlgebra H) {T : H →L[ℂ] H} (hT : T∈M) :
    leftSupport T∈M :=
  M.mul_mem (partialIsometry_mem_vonNeumann M hT) (M.star_mem' (partialIsometry_mem_vonNeumann M hT))

lemma rightSupport_mem (M : VonNeumannAlgebra H) {T : H →L[ℂ] H} (hT : T∈M) :
    rightSupport T∈M := by
  rw [rightSupport,←partialIsometry_initial]
  exact M.mul_mem (M.star_mem' (partialIsometry_mem_vonNeumann M hT)) (partialIsometry_mem_vonNeumann M hT)

lemma trace_supports (τ : (H →L[ℂ] H) →ₗ[ℂ] ℂ) (M : VonNeumannAlgebra H)
    (hτ : ∀ a∈M, ∀ b∈M, τ (a*b)=τ (b*a)) {T : H →L[ℂ] H} (hT : T∈M) :
    τ (rightSupport T)=τ (leftSupport T) := by
  rw [rightSupport,←partialIsometry_initial,leftSupport]
  exact hτ _ (M.star_mem' (partialIsometry_mem_vonNeumann M hT)) _ (partialIsometry_mem_vonNeumann M hT)

end Kadison.Polar

end

end
end

end OAI

-- FactorCorner
namespace OAI

noncomputable section

section

noncomputable section

open scoped InnerProductSpace ComplexOrder Topology

namespace Kadison.FactorCorner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def supportSpace (M : VonNeumannAlgebra H) (e : H →L[ℂ] H) : Submodule ℂ H :=
  (Submodule.span ℂ {x | ∃ a∈M, ∃ ξ : H, a (e ξ)=x}).topologicalClosure

instance (M : VonNeumannAlgebra H) (e : H →L[ℂ] H) : CompleteSpace (supportSpace M e) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

lemma generator_mem (M : VonNeumannAlgebra H) (e : H →L[ℂ] H)
    {a : H →L[ℂ] H} (ha : a∈M) (ξ : H) : a (e ξ)∈supportSpace M e :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a,ha,ξ,rfl⟩)

lemma supportSpace_invariant (M : VonNeumannAlgebra H) (e B : H →L[ℂ] H)
    (hB : ∀ a∈M, ∀ ξ : H, B (a (e ξ))∈supportSpace M e) :
    ∀ x∈supportSpace M e, B x∈supportSpace M e := by
  intro x hx
  apply closure_minimal (t := {x | B x∈supportSpace M e}) ?_
    ((Submodule.isClosed_topologicalClosure _).preimage B.continuous) hx
  exact (Submodule.span_le.mpr (by rintro y ⟨a,ha,ξ,rfl⟩; exact hB a ha ξ) :
    Submodule.span ℂ {x | ∃ a∈M, ∃ ξ : H, a (e ξ)=x} ≤ (supportSpace M e).comap B.toLinearMap)

lemma invariant_of_mem (M : VonNeumannAlgebra H) (e : H →L[ℂ] H)
    {B : H →L[ℂ] H} (hB : B∈M) :
    ∀ x∈supportSpace M e, B x∈supportSpace M e := by
  apply supportSpace_invariant
  intro a ha ξ
  exact generator_mem M e (M.mul_mem hB ha) ξ

lemma invariant_of_commutant (M : VonNeumannAlgebra H) {e B : H →L[ℂ] H}
    (he : e∈M) (hB : B∈Set.centralizer (M : Set (H →L[ℂ] H))) :
    ∀ x∈supportSpace M e, B x∈supportSpace M e := by
  apply supportSpace_invariant
  intro a ha ξ
  have hba : B*a=a*B := (hB a ha).symm
  have hbe : B*e=e*B := (hB e he).symm
  change B (a (e ξ))∈supportSpace M e
  rw [show B (a (e ξ))=a (B (e ξ)) from congrArg (fun T : H →L[ℂ] H => T (e ξ)) hba,
    show B (e ξ)=e (B ξ) from congrArg (fun T : H →L[ℂ] H => T ξ) hbe]
  exact generator_mem M e ha (B ξ)

lemma projection_commutant (M : VonNeumannAlgebra H) (e : H →L[ℂ] H) :
    (supportSpace M e).starProjection∈Set.centralizer (M : Set (H →L[ℂ] H)) := by
  intro a ha
  exact (projection_commutes_of_invariant _ a (invariant_of_mem M e ha)
    (invariant_of_mem M e (M.star_mem' ha))).symm

lemma projection_mem (M : VonNeumannAlgebra H) {e : H →L[ℂ] H} (he : e∈M) :
    (supportSpace M e).starProjection∈M := by
  change (supportSpace M e).starProjection∈M.carrier
  rw [←M.centralizer_centralizer']
  intro a ha
  have hsa : star a∈Set.centralizer (M : Set (H →L[ℂ] H)) := by
    intro b hb
    simpa only [star_mul,star_star] using congrArg star (ha (star b) (M.star_mem' hb)).symm
  exact (projection_commutes_of_invariant _ a (invariant_of_commutant M he ha)
    (invariant_of_commutant M he hsa)).symm

def IsFactor (M : VonNeumannAlgebra H) : Prop :=
  ∀ z∈M, z∈Set.centralizer (M : Set (H →L[ℂ] H)) → ∃ c : ℂ, z=c • (1 : H →L[ℂ] H)

lemma centralSupport_eq_one (M : VonNeumannAlgebra H) (hf : IsFactor M)
    {e : H →L[ℂ] H} (he : e∈M) (hne : e≠0) :
    (supportSpace M e).starProjection=1 := by
  obtain ⟨c,hc⟩ := hf _ (projection_mem M he) (projection_commutant M e)
  have hex : ∃ ξ : H, e ξ≠0 := by
    by_contra! h
    apply hne
    ext ξ
    exact h ξ
  obtain ⟨ξ,hξ⟩ := hex
  have hg : e ξ∈supportSpace M e := by simpa using generator_mem M e M.one_mem ξ
  have hfix := Submodule.starProjection_eq_self_iff.mpr hg
  rw [hc] at hfix
  change c • e ξ=e ξ at hfix
  have hzero : (c-1) • e ξ=0 := by rw [sub_smul,one_smul,hfix,sub_self]
  have hcone : c=1 := sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hξ)
  rw [hc,hcone,one_smul]

theorem exists_nonzero_corner (M : VonNeumannAlgebra H) (hf : IsFactor M)
    {e f : H →L[ℂ] H} (he : e∈M) (hee : e≠0) (hff : f≠0) :
    ∃ a∈M, f*a*e≠0 := by
  by_contra! h
  have hz : ∀ x∈supportSpace M e, f x=0 := by
    intro x hx
    apply closure_minimal (t := {x | f x=0}) ?_
      (isClosed_eq f.continuous continuous_const) hx
    have hspan : Submodule.span ℂ {x | ∃ a∈M, ∃ ξ : H, a (e ξ)=x} ≤ LinearMap.ker f.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro y ⟨a,ha,ξ,rfl⟩
      exact congrArg (fun T : H →L[ℂ] H => T ξ) (h a ha)
    exact hspan
  apply hff
  ext x
  have hm := (supportSpace M e).starProjection_apply_mem x
  rw [centralSupport_eq_one M hf he hee] at hm
  exact hz x hm

theorem exists_linking_partialIsometry (M : VonNeumannAlgebra H) (hf : IsFactor M)
    {e f : H →L[ℂ] H} (he : e∈M) (hfM : f∈M)
    (hpe : IsStarProjection e) (hpf : IsStarProjection f) (hne : e≠0) (hnf : f≠0) :
    ∃ v∈M, v≠0 ∧ v*star v*v=v ∧ star v*v≤e ∧ v*star v≤f := by
  obtain ⟨a,ha,hna⟩ := exists_nonzero_corner M hf he hne hnf
  let x := f*a*e
  have hx : x∈M := M.mul_mem (M.mul_mem hfM ha) he
  have hfx : f*x=x := by dsimp only [x]; rw [←mul_assoc,←mul_assoc,hpf.isIdempotentElem.eq]
  have hxe : x*e=x := by dsimp only [x]; rw [mul_assoc,hpe.isIdempotentElem.eq]
  refine ⟨Polar.partialIsometry x,Polar.partialIsometry_mem_vonNeumann M hx,?_,
    Polar.partialIsometry_triple x,?_,?_⟩
  · intro hzero
    apply hna
    have hfact := Polar.factorization x
    rw [hzero,zero_mul] at hfact
    exact hfact.symm
  · rw [Polar.partialIsometry_initial]
    exact Polar.rightSupport_le x e hpe hxe
  · exact Polar.leftSupport_le x f hpf hfx

end Kadison.FactorCorner

end

end
end

end OAI

-- BicommutantRange
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexStarModule CStarAlgebra

open ComplexStarModule

namespace Kadison.BicommutantRange

variable {B : Type*} [CStarAlgebra B]

lemma eq_of_selfAdjoint_contractions (S : StarSubalgebra ℂ B)
    (h : ∀ T∈Set.centralizer (Set.centralizer (S : Set B)),
      IsSelfAdjoint T → ‖T‖≤1 → T∈S) :
    Set.centralizer (Set.centralizer (S : Set B))=(S : Set B) := by
  have hs : ∀ T∈Set.centralizer (Set.centralizer (S : Set B)), IsSelfAdjoint T → T∈S := by
    intro T hT hsT
    by_cases hz : T=0
    · rw [hz]; exact S.zero_mem
    have hn : ‖T‖≠0 := norm_ne_zero_iff.mpr hz
    have hm : (‖T‖⁻¹:ℝ) • T∈Set.centralizer (Set.centralizer (S : Set B)) := by
      intro b hb
      simp only [mul_smul_comm,smul_mul_assoc,hT b hb]
    have hs' : IsSelfAdjoint ((‖T‖⁻¹:ℝ) • T) := (IsSelfAdjoint.all _).smul hsT
    have hnorm : ‖(‖T‖⁻¹:ℝ) • T‖≤1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg T)),inv_mul_cancel₀ hn]
    have hd := S.smul_mem (h _ hm hs' hnorm) (‖T‖:ℂ)
    simpa only [Complex.coe_smul,smul_smul,mul_inv_cancel₀ hn,one_smul] using hd
  let D := StarSubalgebra.centralizer ℂ ((StarSubalgebra.centralizer ℂ (S : Set B)) : Set B)
  have he : (D : Set B)=Set.centralizer (Set.centralizer (S : Set B)) := by
    simp only [D,StarSubalgebra.coe_centralizer_centralizer,StarMemClass.star_coe_eq,Set.union_self]
  apply Set.Subset.antisymm
  · intro T hT
    have hTD : T∈D := by rw [←SetLike.mem_coe,he]; exact hT
    let r : ℝ := 2⁻¹
    have hr : (ℜ T : B)∈D := by
      have h := D.smul_mem (D.add_mem hTD (D.star_mem' hTD)) (r:ℂ)
      rw [Complex.coe_smul] at h
      exact h
    have hi : (ℑ T : B)∈D := by
      have h := D.smul_mem (D.smul_mem (D.sub_mem hTD (D.star_mem' hTD)) (r:ℂ)) (-Complex.I)
      rw [Complex.coe_smul] at h
      exact h
    have hr' := hs (ℜ T) (by rw [←he]; exact hr) (ℜ T).property
    have hi' := hs (ℑ T) (by rw [←he]; exact hi) (ℑ T).property
    change T∈S
    have ht : (ℜ T:B)+Complex.I • (ℑ T:B)∈S := S.add_mem hr' (S.smul_mem hi' Complex.I)
    rw [realPart_add_I_smul_imaginaryPart] at ht
    exact ht
  · exact Set.subset_centralizer_centralizer

lemma starHom_range {A : Type*} [CStarAlgebra A] (φ : A →⋆ₐ[ℂ] B)
    (h : ∀ T∈Set.centralizer (Set.centralizer (Set.range φ)),
      IsSelfAdjoint T → ‖T‖≤1 → T∈Set.range φ) :
    Set.centralizer (Set.centralizer (Set.range φ))=Set.range φ :=
  eq_of_selfAdjoint_contractions φ.range h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma operatorHom_range {A : Type*} [CStarAlgebra A] (φ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (h : ∀ T∈Set.centralizer (Set.centralizer (Set.range φ)),
      IsSelfAdjoint T → ‖T‖≤1 → T∈Set.range φ) :
    Set.centralizer (Set.centralizer (Set.range φ))=Set.range φ :=
  starHom_range φ h

def ofStarHom {A : Type*} [CStarAlgebra A] (φ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hφ : Set.centralizer (Set.centralizer (Set.range φ))=Set.range φ) : VonNeumannAlgebra H where
  toStarSubalgebra := φ.range
  centralizer_centralizer' := hφ

end Kadison.BicommutantRange

end

end
end

end OAI

-- KaplanskyRational
namespace OAI

noncomputable section

section

noncomputable section

open scoped InnerProductSpace

namespace Kadison.Kaplansky

def rationalClip (t : ℝ) : ℝ := 2*t/(1+t^2)

def rationalKernel (t : ℝ) : ℝ := (1+t^2)⁻¹

lemma denom_pos (t : ℝ) : 0<1+t^2 := by positivity

lemma continuous_rationalKernel : Continuous rationalKernel := by
  unfold rationalKernel
  exact (continuous_const.add (continuous_id.pow 2)).inv₀ (fun t => ne_of_gt (denom_pos t))

lemma continuous_rationalClip : Continuous rationalClip := by
  unfold rationalClip
  exact (continuous_const.mul continuous_id).div
    (continuous_const.add (continuous_id.pow 2)) (fun t => ne_of_gt (denom_pos t))

lemma rationalKernel_bound (t : ℝ) : ‖rationalKernel t‖≤1 := by
  rw [rationalKernel,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (denom_pos t))]
  exact (inv_le_one₀ (denom_pos t)).mpr (by nlinarith [sq_nonneg t])

lemma rationalClip_bound (t : ℝ) : ‖rationalClip t‖≤1 := by
  rw [rationalClip,Real.norm_eq_abs,abs_div,abs_of_pos (denom_pos t)]
  apply (div_le_one (denom_pos t)).mpr
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith [sq_nonneg (|t|-1),sq_abs t]

def rationalLift (t : ℝ) : ℝ := t/(1+Real.sqrt (1-t^2))

lemma lift_denom_pos (t : ℝ) : 0<1+Real.sqrt (1-t^2) := by positivity

lemma continuous_rationalLift : Continuous rationalLift := by
  unfold rationalLift
  exact continuous_id.div
    (continuous_const.add ((continuous_const.sub (continuous_id.pow 2)).sqrt))
    (fun t => ne_of_gt (lift_denom_pos t))

lemma rationalClip_lift {t : ℝ} (ht : |t|≤1) :
    rationalClip (rationalLift t)=t := by
  have ht2 : 0≤1-t^2 := by
    have := sq_abs t
    nlinarith [abs_nonneg t]
  have hs := Real.sq_sqrt ht2
  have hd := ne_of_gt (lift_denom_pos t)
  unfold rationalClip rationalLift
  apply (div_eq_iff (ne_of_gt (denom_pos _))).mpr
  field_simp
  have he : (1+Real.sqrt (1-t^2))^2+t^2=2*(1+Real.sqrt (1-t^2)) := by nlinarith
  rw [he]
  ring

variable {A : Type*} [CStarAlgebra A]

def kernel (a : A) : A := cfc rationalKernel a

def clip (a : A) : A := cfc rationalClip a

lemma kernel_norm_le (a : A) : ‖kernel a‖≤1 :=
  norm_cfc_le (by norm_num) (fun t _ => rationalKernel_bound t)

lemma clip_norm_le (a : A) : ‖clip a‖≤1 :=
  norm_cfc_le (by norm_num) (fun t _ => rationalClip_bound t)

lemma clip_selfAdjoint (a : A) : IsSelfAdjoint (clip a) := cfc_predicate _ _

lemma kernel_selfAdjoint (a : A) : IsSelfAdjoint (kernel a) := cfc_predicate _ _

lemma clip_formula {a : A} (ha : IsSelfAdjoint a) :
    clip a=(2:ℝ) • (a*kernel a) := by
  unfold clip rationalClip kernel
  have he : (fun t : ℝ => 2*t/(1+t^2))=(fun t => 2*(t*rationalKernel t)) := by
    funext t
    simp only [rationalKernel,div_eq_mul_inv,mul_assoc]
  rw [he,cfc_const_mul (2:ℝ) (fun t => t*rationalKernel t) a
    (continuous_id.mul continuous_rationalKernel).continuousOn,
    cfc_mul (fun t:ℝ=>t) rationalKernel a continuous_id.continuousOn
      continuous_rationalKernel.continuousOn,cfc_id' ℝ a ha]

lemma kernel_commute {a : A} (ha : IsSelfAdjoint a) : Commute a (kernel a) := by
  have h := cfc_commute_cfc (fun t : ℝ => t) rationalKernel a
  rwa [cfc_id' ℝ a ha] at h

lemma kernel_den {a : A} (ha : IsSelfAdjoint a) : kernel a*(1+a*a)=1 := by
  have hden : cfc (fun t : ℝ => 1+t^2) a=1+a*a := by
    rw [cfc_const_add (1:ℝ) (fun t => t^2) a (continuous_id.pow 2).continuousOn ha,
      cfc_pow_id a 2 ha,pow_two,map_one]
  rw [←hden, kernel,←cfc_mul rationalKernel (fun t : ℝ => 1+t^2) a
    continuous_rationalKernel.continuousOn (continuous_const.add (continuous_id.pow 2)).continuousOn]
  have he : (fun t : ℝ => rationalKernel t*(1+t^2))=(fun _ => 1) := by
    funext t
    exact inv_mul_cancel₀ (ne_of_gt (denom_pos t))
  rw [he,cfc_const_one ℝ a ha]

lemma den_kernel {a : A} (ha : IsSelfAdjoint a) : (1+a*a)*kernel a=1 := by
  have h := congrArg star (kernel_den ha)
  simpa only [star_mul,star_add,star_one,ha.star_eq,(kernel_selfAdjoint a).star_eq] using h

lemma clip_difference {a b : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    clip a-clip b=(2:ℝ) • (kernel a*(a-b)*kernel b)-
      clip a*(a-b)*b*kernel b := by
  have hka := kernel_commute ha
  have hab : a*kernel a-b*kernel b=
      kernel a*(a-b)*kernel b-a*kernel a*(a-b)*b*kernel b := by
    calc
      a*kernel a-b*kernel b =
        a*kernel a*((1+b*b)*kernel b)-(kernel a*(1+a*a))*b*kernel b := by
          rw [den_kernel hb,kernel_den ha,mul_one,one_mul]
      _ = _ := by noncomm_ring [hka.eq]
  rw [clip_formula ha,clip_formula hb,←smul_sub,hab,smul_sub]
  simp only [smul_mul_assoc]

def lift (a : A) : A := cfc rationalLift a

lemma lift_selfAdjoint (a : A) : IsSelfAdjoint (lift a) := cfc_predicate _ _

lemma clip_lift {a : A} (ha : IsSelfAdjoint a) (hn : ‖a‖≤1) : clip (lift a)=a := by
  nontriviality A
  rw [clip,lift,←cfc_comp rationalClip rationalLift a ha
    continuous_rationalClip.continuousOn continuous_rationalLift.continuousOn]
  calc
    cfc (rationalClip ∘ rationalLift) a = cfc (fun t:ℝ=>t) a := by
      apply cfc_congr
      intro t ht
      exact rationalClip_lift ((spectrum.norm_le_norm_of_mem ht).trans hn)
    _=a := cfc_id' ℝ a ha

end Kadison.Kaplansky

end

end
end

end OAI

-- CStarRangeLifts
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexStarModule CStarAlgebra

namespace Kadison.CStarRangeLifts

open Kaplansky ComplexStarModule

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

variable (φ : A →⋆ₐ[ℂ] B)

theorem selfAdjoint_contraction {b : B} (hb : IsSelfAdjoint b) (hn : ‖b‖≤1)
    (hr : b∈Set.range φ) : ∃ a : A, IsSelfAdjoint a ∧ ‖a‖≤1 ∧ φ a=b := by
  obtain ⟨a,ha⟩ := hr
  let a₀ : A := ℜ a
  have ha₀ : IsSelfAdjoint a₀ := (ℜ a).property
  have he : φ a₀=b := by rw [show a₀=(ℜ a:A) from rfl,map_realPart,ha,hb.coe_realPart]
  refine ⟨clip (lift a₀),clip_selfAdjoint _,clip_norm_le _,?_⟩
  rw [clip,φ.map_cfc rationalClip (lift a₀) continuous_rationalClip.continuousOn
    (by fun_prop) (lift_selfAdjoint _) ((lift_selfAdjoint a₀).map φ),lift,
    φ.map_cfc rationalLift a₀ continuous_rationalLift.continuousOn (by fun_prop) ha₀ (ha₀.map φ),he]
  exact clip_lift hb hn

theorem contraction {b : B} (hn : ‖b‖≤1) (hr : b∈Set.range φ) :
    ∃ a : A, ‖a‖≤2 ∧ φ a=b := by
  obtain ⟨a,ha⟩ := hr
  obtain ⟨x,hx,hnx,hex⟩ := selfAdjoint_contraction φ (ℜ b).property
    ((realPart.norm_le b).trans hn) ⟨(ℜ a:A),by rw [map_realPart,ha]⟩
  obtain ⟨y,hy,hny,hey⟩ := selfAdjoint_contraction φ (ℑ b).property
    ((imaginaryPart.norm_le b).trans hn) ⟨(ℑ a:A),by rw [map_imaginaryPart,ha]⟩
  refine ⟨x+Complex.I • y,?_,?_⟩
  · calc
      _≤‖x‖+‖Complex.I • y‖ := norm_add_le _ _
      _=‖x‖+‖y‖ := by rw [norm_smul,Complex.norm_I,one_mul]
      _≤2 := by linarith
  · rw [map_add,map_smul,hex,hey,realPart_add_I_smul_imaginaryPart]

end Kadison.CStarRangeLifts

end

end
end

end OAI

-- CyclicMatrix
namespace OAI

noncomputable section

section

noncomputable section

open scoped BigOperators ComplexOrder InnerProductSpace

namespace Kadison.CyclicColumns

variable {A H F ι : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Fintype ι]

local instance : DecidableEq ι := Classical.decEq ι

def matrixAction (X : ι → ι → H →L[ℂ] F) :
    PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => F) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => F)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => ∑ j : ι,
      (X i j).comp (PiLp.proj 2 (fun _ : ι => H) j)))

omit [CompleteSpace H] [CompleteSpace F] in
@[simp] lemma matrixAction_apply (X : ι → ι → H →L[ℂ] F)
    (x : PiLp 2 (fun _ : ι => H)) (i : ι) :
    matrixAction X x i=∑ j, X i j (x j) := by
  simp [matrixAction]

def matrixRepresentation (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    CStarMatrix ι ι A →⋆ₐ[ℂ] (PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H)) where
  toFun X := matrixAction (fun i j => σ (X i j))
  map_zero' := by ext x i; simp
  map_one' := by
    classical
    ext x i
    rw [matrixAction_apply]
    change ∑ j, σ ((1 : CStarMatrix ι ι A) i j) (x j)=x i
    have he (j : ι) : σ ((1 : CStarMatrix ι ι A) i j) (x j)=if i=j then x j else 0 := by
      by_cases h : i=j <;> simp [CStarMatrix.one_apply,h]
    simp_rw [he]
    simp
  map_add' X Y := by
    ext x i
    simp [CStarMatrix.add_apply,Finset.sum_add_distrib]
  map_mul' X Y := by
    ext x i
    simp only [matrixAction_apply,CStarMatrix.mul_apply,map_sum,map_mul,sum_apply,
      mul_apply_eq_comp,map_sum]
    rw [Finset.sum_comm]
  commutes' c := by
    classical
    ext x i
    rw [matrixAction_apply]
    change ∑ j, σ ((algebraMap ℂ (CStarMatrix ι ι A) c) i j) (x j)=c • x i
    have he (j : ι) : σ ((algebraMap ℂ (CStarMatrix ι ι A) c) i j) (x j)=
        if i=j then c • x j else 0 := by
      by_cases h : i=j <;> simp [CStarMatrix.algebraMap_apply,h,Algebra.algebraMap_eq_smul_one]
    simp_rw [he]
    simp
  map_star' X := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro x y
    simp only [PiLp.inner_apply,matrixAction_apply,CStarMatrix.star_apply,map_star,
      ContinuousLinearMap.star_eq_adjoint,sum_inner,
      ContinuousLinearMap.adjoint_inner_left,inner_sum]
    rw [Finset.sum_comm]

lemma matrixRepresentation_norm_le (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (X : CStarMatrix ι ι A) :
    ‖matrixRepresentation σ X‖ ≤ ‖X‖ :=
  NonUnitalStarAlgHom.norm_apply_le (matrixRepresentation σ) X

def columnNorm (v : ι → A) : ℝ :=
  ‖(WithCStarModule.equiv A (ι → A)).symm (fun i => star (v i))‖

lemma columnNorm_sq (v : ι → A) :
    columnNorm v ^ 2 = ‖∑ i, star (v i)*v i‖ := by
  rw [columnNorm,WithCStarModule.pi_norm_sq]
  simp only [WithCStarModule.equiv_symm_pi_apply,WithCStarModule.inner_def,star_star]

lemma columnNorm_nonneg (v : ι → A) : 0 ≤ columnNorm v := norm_nonneg _

lemma columnNorm_le_one (v : ι → A) (hv : (∑ i,star (v i)*v i)≤1) :
    columnNorm v ≤ 1 := by
  have hp : 0 ≤ ∑ i,star (v i)*v i := Finset.sum_nonneg (fun i _ => star_mul_self_nonneg _)
  have hn : ‖∑ i,star (v i)*v i‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ hp).mpr hv
  rw [←columnNorm_sq] at hn
  nlinarith [columnNorm_nonneg v]

lemma columnNorm_matmul_le (X : CStarMatrix ι ι A) (v : ι → A) :
    columnNorm (fun i => ∑ j, X i j*v j) ≤ ‖X‖*columnNorm v := by
  let r := (WithCStarModule.equiv A (ι → A)).symm (fun i => star (v i))
  have heq : (WithCStarModule.equiv A (ι → A)).symm
      (fun i => star (∑ j, X i j*v j)) = CStarMatrix.toCLM (star X) r := by
    ext i
    simp [CStarMatrix.toCLM_apply_eq_sum,CStarMatrix.star_apply,r,star_sum,star_mul]
  dsimp only [columnNorm]
  rw [heq]
  calc ‖CStarMatrix.toCLM (star X) r‖ ≤ ‖CStarMatrix.toCLM (star X)‖*‖r‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖X‖*‖r‖ := by rw [←CStarMatrix.norm_def,norm_star]

end Kadison.CyclicColumns

end

end
end

end OAI

-- OperatorAmplification
namespace OAI

noncomputable section

section

noncomputable section

open scoped BigOperators InnerProductSpace

namespace Kadison.OperatorAmplification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

abbrev SumSpace := PiLp 2 (fun _ : ι => H)

def single (i : ι) : H →L[ℂ] SumSpace (H:=H) ι :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ (fun _ : ι => H) i)

omit [CompleteSpace H] [Fintype ι] in
@[simp] lemma single_apply (i : ι) (x : H) (j : ι) :
    single ι i x j=if j=i then x else 0 := by
  simp [single]

def diagonal : (H →L[ℂ] H) →⋆ₐ[ℂ] (SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) where
  toFun T := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => T.comp (PiLp.proj 2 (fun _ : ι => H) i)))
  map_zero' := by ext x i; simp
  map_one' := by ext x i; simp
  map_add' _ _ := by ext x i; simp
  map_mul' _ _ := by ext x i; simp
  commutes' _ := by ext x i; simp [Algebra.algebraMap_eq_smul_one]
  map_star' T := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro x y
    simp [PiLp.inner_apply,
      ContinuousLinearMap.adjoint_inner_left]

omit [DecidableEq ι] in
@[simp] lemma diagonal_apply (T : H →L[ℂ] H) (x : SumSpace (H:=H) ι) (i : ι) :
    diagonal (H:=H) ι T x i=T (x i) := by simp [diagonal]

lemma diagonal_single (T : H →L[ℂ] H) (i : ι) (x : H) :
    diagonal (H:=H) ι T (single ι i x)=single ι i (T x) := by
  ext j
  by_cases h : j=i <;> simp [h]

omit [CompleteSpace H] in
lemma sum_single (x : SumSpace (H:=H) ι) : ∑ i, single ι i (x i)=x := by
  ext j
  simp

def entry (T : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) (i j : ι) : H →L[ℂ] H :=
  (PiLp.proj 2 (fun _ : ι => H) i).comp (T.comp (single ι j))

omit [CompleteSpace H] [Fintype ι] in
@[simp] lemma entry_apply (T : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)
    (i j : ι) (x : H) : entry ι T i j x=T (single ι j x) i := rfl

omit [CompleteSpace H] in
lemma apply_eq_sum_entries (T : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)
    (x : SumSpace (H:=H) ι) (i : ι) : T x i=∑ j, entry ι T i j (x j) := by
  conv_lhs => rw [←sum_single ι x]
  simp

omit [CompleteSpace H] in
lemma reconstruct (T : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) :
    CyclicColumns.matrixAction (entry ι T)=T := by
  ext x i
  simpa only [CyclicColumns.matrixAction_apply] using (apply_eq_sum_entries ι T x i).symm

lemma entry_commutes (T : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)
    (a : H →L[ℂ] H) (h : diagonal (H:=H) ι a*T=T*diagonal (H:=H) ι a) (i j : ι) :
    a*entry ι T i j=entry ι T i j*a := by
  ext x
  have he := congrArg (fun R : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι => R (single ι j x) i) h
  simpa only [mul_apply_eq_comp,diagonal_apply,diagonal_single,entry_apply] using he

lemma commutes_of_entries (T : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)
    (a : H →L[ℂ] H) (h : ∀ i j, a*entry ι T i j=entry ι T i j*a) :
    diagonal (H:=H) ι a*T=T*diagonal (H:=H) ι a := by
  ext x i
  change a (T x i)=T (diagonal (H:=H) ι a x) i
  rw [apply_eq_sum_entries ι T x,apply_eq_sum_entries ι T]
  simp only [map_sum,diagonal_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun R : H →L[ℂ] H => R (x j)) (h i j)

lemma diagonal_bicommutant (S : StarSubalgebra ℂ (H →L[ℂ] H))
    {T : H →L[ℂ] H} (hT : T ∈ Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H)))) :
    diagonal (H:=H) ι T ∈ Set.centralizer (Set.centralizer ((S.map (diagonal (H:=H) ι)) : Set (SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι))) := by
  intro R hR
  apply (commutes_of_entries ι R T ?_).symm
  intro i j
  apply (hT _ ?_).symm
  intro a ha
  exact entry_commutes ι R a (hR (diagonal (H:=H) ι a) ⟨a,ha,rfl⟩) i j

theorem bicommutant_finite_approx (S : StarSubalgebra ℂ (H →L[ℂ] H))
    {T : H →L[ℂ] H} (hT : T ∈ Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))))
    (x : SumSpace (H:=H) ι) (ε : ℝ) (hε : 0<ε) :
    ∃ a : H →L[ℂ] H, a∈S ∧ ‖diagonal (H:=H) ι a x-diagonal (H:=H) ι T x‖<ε := by
  have h := bicommutant_mem_cyclicSubspace (S.map (diagonal (H:=H) ι))
    (diagonal_bicommutant ι S hT) x
  change diagonal (H:=H) ι T x ∈ closure
    (orbitSubmodule (S.map (diagonal (H:=H) ι)) x : Set (SumSpace (H:=H) ι)) at h
  obtain ⟨y,⟨a,⟨b,hb,hba⟩,hay⟩,hy⟩ := Metric.mem_closure_iff.mp h ε hε
  subst a
  subst y
  refine ⟨b,hb,?_⟩
  rw [dist_eq_norm,norm_sub_rev] at hy
  exact hy

end Kadison.OperatorAmplification

end

end
end

end OAI

-- KaplanskySelfAdjoint
namespace OAI

noncomputable section

section

noncomputable section

open scoped InnerProductSpace BigOperators

namespace Kadison.Kaplansky

open OperatorAmplification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance kaplanskySelfAdjointRealInnerProductSpace : InnerProductSpace ℝ H :=
  InnerProductSpace.rclikeToReal ℂ H

def selfAdjointOrbit (S : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) : Submodule ℝ H where
  carrier := {y | ∃ a : H →L[ℂ] H, a∈S ∧ IsSelfAdjoint a ∧ a x=y}
  zero_mem' := ⟨0,S.zero_mem,IsSelfAdjoint.zero _,rfl⟩
  add_mem' := by
    rintro y z ⟨a,ha,hsa,rfl⟩ ⟨b,hb,hsb,rfl⟩
    exact ⟨a+b,S.add_mem ha hb,hsa.add hsb,rfl⟩
  smul_mem' := by
    rintro c y ⟨a,ha,hsa,rfl⟩
    refine ⟨c • a,?_,(IsSelfAdjoint.all c).smul hsa,rfl⟩
    simpa only [Complex.coe_smul] using S.smul_mem ha (c:ℂ)

def symmetrize (a : H →L[ℂ] H) : H →L[ℂ] H := (1/2:ℝ) • (a+star a)

lemma symmetrize_selfAdjoint (a : H →L[ℂ] H) : IsSelfAdjoint (symmetrize a) := by
  simp [IsSelfAdjoint,symmetrize,star_smul,add_comm]

lemma symmetrize_eq {a : H →L[ℂ] H} (ha : IsSelfAdjoint a) : symmetrize a=a := by
  rw [symmetrize,ha.star_eq,←two_smul ℝ a,smul_smul]
  norm_num

lemma symmetrize_mem (S : StarSubalgebra ℂ (H →L[ℂ] H)) {a : H →L[ℂ] H} (ha : a∈S) :
    symmetrize a∈S := by
  have h := S.smul_mem (S.add_mem ha (S.star_mem' ha)) ((1/2:ℝ):ℂ)
  simpa only [symmetrize, Complex.coe_smul] using h

def pair (x y : H) : SumSpace (H:=H) (Fin 2) := WithLp.toLp 2 ![x,y]

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] in
@[simp] lemma pair_zero (x y : H) : pair x y 0=x := rfl

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] in
@[simp] lemma pair_one (x y : H) : pair x y 1=y := rfl

lemma crossed_pairing (a : H →L[ℂ] H) (x z : H) :
    inner ℝ (pair z x) (diagonal (H:=H) (Fin 2) a (pair x z))=
      2*inner ℝ z (symmetrize a x) := by
  change (inner ℂ (pair z x) (diagonal (H:=H) (Fin 2) a (pair x z))).re =
    2 * (inner ℂ z (symmetrize a x)).re
  simp only [PiLp.inner_apply,Fin.sum_univ_two,diagonal_apply,pair_zero,pair_one,
    symmetrize,smul_apply,add_apply]
  rw [←Complex.coe_smul,inner_smul_right,inner_add_right]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.add_re]
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  have hi := inner_re_symm (𝕜:=ℂ) (a z) x
  dsimp only [RCLike.re_eq_complex_re] at hi
  simpa only [smul_eq_mul] using (by linarith :
    (inner ℂ z (a x)).re + (inner ℂ x (a z)).re =
    2 * ((1/2:ℝ) * ((inner ℂ z (a x)).re + (inner ℂ (a z) x).re)))

lemma selfAdjoint_mem_orbit_closure (S : StarSubalgebra ℂ (H →L[ℂ] H))
    {T : H →L[ℂ] H} (hT : T∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))))
    (hsT : IsSelfAdjoint T) (x : H) :
    T x∈(selfAdjointOrbit S x).topologicalClosure := by
  rw [←Submodule.orthogonal_orthogonal_eq_closure]
  intro z hz
  let X := pair x z
  let Z := pair z x
  have horbit : ∀ b : H →L[ℂ] H, b∈S →
      inner ℝ Z (diagonal (H:=H) (Fin 2) b X)=0 := by
    intro b hb
    rw [crossed_pairing]
    have he := hz (symmetrize b x)
      ⟨symmetrize b,symmetrize_mem S hb,symmetrize_selfAdjoint b,rfl⟩
    rw [real_inner_comm] at he
    rw [he,mul_zero]
  have hcl := bicommutant_mem_cyclicSubspace (S.map (diagonal (H:=H) (Fin 2)))
    (diagonal_bicommutant (Fin 2) S hT) X
  change diagonal (H:=H) (Fin 2) T X∈closure
    (orbitSubmodule (S.map (diagonal (H:=H) (Fin 2))) X : Set (SumSpace (H:=H) (Fin 2))) at hcl
  have hzT : inner ℝ Z (diagonal (H:=H) (Fin 2) T X)=0 := by
    apply (closure_minimal ?_ (isClosed_eq (continuous_const.inner continuous_id) continuous_const)) hcl
    rintro y ⟨a,⟨b,hb,rfl⟩,rfl⟩
    exact horbit b hb
  rw [crossed_pairing] at hzT
  have hs : symmetrize T=T := symmetrize_eq hsT
  rw [hs] at hzT
  linarith

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

theorem selfAdjoint_finite_approx (S : StarSubalgebra ℂ (H →L[ℂ] H))
    {T : H →L[ℂ] H} (hT : T∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))))
    (hsT : IsSelfAdjoint T) (x : SumSpace (H:=H) ι) (ε : ℝ) (hε : 0<ε) :
    ∃ a : H →L[ℂ] H, a∈S ∧ IsSelfAdjoint a ∧
      ‖diagonal (H:=H) ι a x-diagonal (H:=H) ι T x‖<ε := by
  have h := selfAdjoint_mem_orbit_closure (S.map (diagonal (H:=H) ι))
    (diagonal_bicommutant ι S hT) (hsT.map (diagonal (H:=H) ι)) x
  change diagonal (H:=H) ι T x∈closure
    (selfAdjointOrbit (S.map (diagonal (H:=H) ι)) x : Set (SumSpace (H:=H) ι)) at h
  obtain ⟨y,⟨a,⟨b,hb,hba⟩,hsa,hay⟩,hy⟩ := Metric.mem_closure_iff.mp h ε hε
  
  refine ⟨symmetrize b,symmetrize_mem S hb,symmetrize_selfAdjoint b,?_⟩
  change diagonal (H:=H) ι b=a at hba
  have he : diagonal (H:=H) ι (symmetrize b)=a := by
    have : diagonal (H:=H) ι (symmetrize b)=symmetrize (diagonal (H:=H) ι b) := by
      have hs : diagonal (H:=H) ι (star b)=star (diagonal (H:=H) ι b) := map_star _ _
      rw [symmetrize,symmetrize,←hs]
      ext v i
      simp only [diagonal_apply,smul_apply,add_apply,PiLp.smul_apply,PiLp.add_apply]
    rw [this,hba,symmetrize_eq hsa]
  rw [he,hay]
  rwa [dist_eq_norm,norm_sub_rev] at hy

end Kadison.Kaplansky

end

end
end

end OAI

-- KaplanskyDensity
namespace OAI

noncomputable section

section

noncomputable section

open scoped InnerProductSpace

namespace Kadison.Kaplansky

open OperatorAmplification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
lemma contraction_apply {a : H →L[ℂ] H} (ha : ‖a‖≤1) (x : H) : ‖a x‖≤‖x‖ := by
  calc
    ‖a x‖≤‖a‖*‖x‖ := a.le_opNorm x
    _≤1*‖x‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg x)
    _=‖x‖ := one_mul _

lemma clip_difference_apply {a b : H →L[ℂ] H} (ha : IsSelfAdjoint a)
    (hb : IsSelfAdjoint b) (x : H) :
    ‖clip a x-clip b x‖≤2*‖(a-b) (kernel b x)‖+‖(a-b) (b (kernel b x))‖ := by
  rw [←sub_apply,clip_difference ha hb]
  simp only [sub_apply,smul_apply,mul_apply_eq_comp]
  calc
    ‖(2:ℝ) • (kernel a ((a-b) (kernel b x)))-clip a ((a-b) (b (kernel b x)))‖
      ≤‖(2:ℝ) • (kernel a ((a-b) (kernel b x)))‖+
        ‖clip a ((a-b) (b (kernel b x)))‖ := norm_sub_le _ _
    _≤2*‖(a-b) (kernel b x)‖+‖(a-b) (b (kernel b x))‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (contraction_apply (kernel_norm_le a) _) (by norm_num))
        (contraction_apply (clip_norm_le a) _)

lemma cfc_bicommutant (S : StarSubalgebra ℂ (H →L[ℂ] H))
    {T : H →L[ℂ] H} (hT : T∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))))
    (f : ℝ → ℝ) : cfc f T∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))) := by
  intro c hc
  exact ((show Commute c T from hT c hc).symm.cfc_real f).symm.eq

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

theorem selfAdjoint_contraction_finite_approx
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (hS : IsClosed (S : Set (H →L[ℂ] H)))
    {T : H →L[ℂ] H} (hT : T∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))))
    (hsT : IsSelfAdjoint T) (hnT : ‖T‖≤1) (x : ι → H) (ε : ℝ) (hε : 0<ε) :
    ∃ a : H →L[ℂ] H, a∈S ∧ IsSelfAdjoint a ∧ ‖a‖≤1 ∧ ∀ i, ‖a (x i)-T (x i)‖<ε := by
  let : IsClosed (S : Set (H →L[ℂ] H)) := hS
  let b := lift T
  have hb : b∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))) :=
    cfc_bicommutant S hT rationalLift
  have hsb : IsSelfAdjoint b := lift_selfAdjoint T
  have hcb : clip b=T := clip_lift hsT hnT
  let v : SumSpace (H:=H) (ι⊕ι) := WithLp.toLp 2
    (Sum.elim (fun i => kernel b (x i)) (fun i => b (kernel b (x i))))
  obtain ⟨a,ha,hsa,he⟩ := selfAdjoint_finite_approx (ι⊕ι) S hb hsb v (ε/3) (by positivity)
  refine ⟨clip a,?_,clip_selfAdjoint a,clip_norm_le a,?_⟩
  · exact cfc_mem (𝕜:=ℝ) (𝕜':=ℂ) (s:=S) rationalClip ha
  · intro i
    have h₁ : ‖(a-b) (kernel b (x i))‖<ε/3 := by
      have h := (PiLp.norm_apply_le (p:=2)
        (diagonal (H:=H) (ι⊕ι) a v-diagonal (H:=H) (ι⊕ι) b v) (Sum.inl i)).trans_lt he
      simpa only [PiLp.sub_apply,diagonal_apply,v,WithLp.ofLp_toLp,
        Sum.elim_inl,sub_apply] using h
    have h₂ : ‖(a-b) (b (kernel b (x i)))‖<ε/3 := by
      have h := (PiLp.norm_apply_le (p:=2)
        (diagonal (H:=H) (ι⊕ι) a v-diagonal (H:=H) (ι⊕ι) b v) (Sum.inr i)).trans_lt he
      simpa only [PiLp.sub_apply,diagonal_apply,v,WithLp.ofLp_toLp,
        Sum.elim_inr,sub_apply] using h
    rw [←hcb]
    exact (clip_difference_apply hsa hsb (x i)).trans_lt (by linarith)

end Kadison.Kaplansky

end

end
end

end OAI

-- KaplanskyRange
namespace OAI

noncomputable section

section

noncomputable section

open scoped InnerProductSpace CStarAlgebra ComplexStarModule

namespace Kadison.Kaplansky

open OperatorAmplification ComplexStarModule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

theorem selfAdjoint_contraction_finite_approx_of_clip
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (hclip : ∀ a∈S, IsSelfAdjoint a → clip a∈S)
    {T : H →L[ℂ] H} (hT : T∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))))
    (hsT : IsSelfAdjoint T) (hnT : ‖T‖≤1) (x : ι → H) (ε : ℝ) (hε : 0<ε) :
    ∃ a : H →L[ℂ] H, a∈S ∧ IsSelfAdjoint a ∧ ‖a‖≤1 ∧ ∀ i, ‖a (x i)-T (x i)‖<ε := by
  let b := lift T
  have hb : b∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))) :=
    cfc_bicommutant S hT rationalLift
  have hsb : IsSelfAdjoint b := lift_selfAdjoint T
  have hcb : clip b=T := clip_lift hsT hnT
  let v : SumSpace (H:=H) (ι⊕ι) := WithLp.toLp 2
    (Sum.elim (fun i => kernel b (x i)) (fun i => b (kernel b (x i))))
  obtain ⟨a,ha,hsa,he⟩ := selfAdjoint_finite_approx (ι⊕ι) S hb hsb v (ε/3) (by positivity)
  refine ⟨clip a,?_,clip_selfAdjoint a,clip_norm_le a,?_⟩
  · exact hclip a ha hsa
  · intro i
    have h₁ : ‖(a-b) (kernel b (x i))‖<ε/3 := by
      have h := (PiLp.norm_apply_le (p:=2)
        (diagonal (H:=H) (ι⊕ι) a v-diagonal (H:=H) (ι⊕ι) b v) (Sum.inl i)).trans_lt he
      simpa only [PiLp.sub_apply,diagonal_apply,v,WithLp.ofLp_toLp,
        Sum.elim_inl,sub_apply] using h
    have h₂ : ‖(a-b) (b (kernel b (x i)))‖<ε/3 := by
      have h := (PiLp.norm_apply_le (p:=2)
        (diagonal (H:=H) (ι⊕ι) a v-diagonal (H:=H) (ι⊕ι) b v) (Sum.inr i)).trans_lt he
      simpa only [PiLp.sub_apply,diagonal_apply,v,WithLp.ofLp_toLp,
        Sum.elim_inr,sub_apply] using h
    rw [←hcb]
    exact (clip_difference_apply hsa hsb (x i)).trans_lt (by linarith)

variable {A : Type*} [CStarAlgebra A]

variable (φ : A →⋆ₐ[ℂ] (H →L[ℂ] H))

lemma clip_mem_range {b : H →L[ℂ] H} (hb : IsSelfAdjoint b)
    (hr : b∈φ.range) : clip b∈φ.range := by
  obtain ⟨a,ha⟩ := hr
  change φ a=b at ha
  let a₀ : A := ℜ a
  have ha₀ : IsSelfAdjoint a₀ := (ℜ a).property
  have he : φ a₀=b := by rw [show a₀=(ℜ a:A) from rfl,map_realPart,ha,hb.coe_realPart]
  refine ⟨clip a₀,?_⟩
  change φ (clip a₀)=clip b
  rw [clip,φ.map_cfc rationalClip a₀ continuous_rationalClip.continuousOn
    (by fun_prop) ha₀ (ha₀.map φ),he]
  rfl

theorem range_selfAdjoint_contraction_finite_approx
    {T : H →L[ℂ] H} (hT : T∈Set.centralizer (Set.centralizer (φ.range : Set (H →L[ℂ] H))))
    (hsT : IsSelfAdjoint T) (hnT : ‖T‖≤1) (x : ι → H) (ε : ℝ) (hε : 0<ε) :
    ∃ a : A, IsSelfAdjoint a ∧ ‖a‖≤1 ∧ ∀ i, ‖φ a (x i)-T (x i)‖<ε := by
  obtain ⟨b,hb,hsb,hnb,he⟩ := selfAdjoint_contraction_finite_approx_of_clip ι φ.range
    (fun _ hr hs => clip_mem_range φ hs hr) hT hsT hnT x ε hε
  obtain ⟨a,hsa,hna,ha⟩ := CStarRangeLifts.selfAdjoint_contraction φ hsb hnb hb
  exact ⟨a,hsa,hna,by simpa only [ha] using he⟩

end Kadison.Kaplansky

end

end
end

end OAI

-- TracialCommutation
namespace OAI

noncomputable section

section

open scoped ComplexOrder InnerProductSpace

open Complex ContinuousLinearMap UniformSpace Completion

namespace Kadison.TracialGNS

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

variable (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ a b : A, τ (a * b) = τ (b * a))

noncomputable def starPre : τ.PreGNS →L⋆[ℂ] τ.PreGNS :=
  (τ.toPreGNS.toLinearMap.comp
    ((starLinearEquiv ℂ : A ≃ₗ⋆[ℂ] A).toLinearMap.comp τ.ofPreGNS.toLinearMap)).mkContinuous
    1 (fun x => by
      change ‖τ.toPreGNS (star (τ.ofPreGNS x))‖ ≤ 1 * ‖x‖
      rw [norm_star_preGNS τ hτ, PositiveLinearMap.toPreGNS_ofPreGNS, one_mul])

@[simp] lemma starPre_apply (x : τ.PreGNS) :
    starPre τ hτ x = τ.toPreGNS (star (τ.ofPreGNS x)) := rfl

noncomputable def starMap : τ.GNS →L⋆[ℂ] τ.GNS := (starPre τ hτ).completion

@[simp] lemma starMap_algebra (a : A) :
    starMap τ hτ (algebraVector τ a) = algebraVector τ (star a) := by
  simp only [algebraVector_apply, starMap, ContinuousLinearMap.completion_apply_coe,
    starPre_apply, PositiveLinearMap.ofPreGNS_toPreGNS]

lemma starMap_norm (x : τ.GNS) : ‖starMap τ hτ x‖ = ‖x‖ := by
  induction x using Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih a =>
    change ‖starMap τ hτ (algebraVector τ (τ.ofPreGNS a))‖ = ‖(a : τ.GNS)‖
    rw [starMap_algebra]
    simp only [algebraVector_apply, Completion.norm_coe, norm_star_preGNS τ hτ,
      PositiveLinearMap.toPreGNS_ofPreGNS]

lemma starMap_involutive : Function.Involutive (starMap τ hτ) := by
  intro x
  induction x using Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih a =>
    change starMap τ hτ (starMap τ hτ (algebraVector τ (τ.ofPreGNS a))) = _
    rw [starMap_algebra, starMap_algebra, star_star]
    rfl

lemma starMap_inner (x y : τ.GNS) :
    inner ℂ (starMap τ hτ x) (starMap τ hτ y) = inner ℂ y x := by
  induction x, y using Completion.induction_on₂ with
  | hp => apply isClosed_eq <;> fun_prop
  | ih a b =>
    change inner ℂ (starMap τ hτ (algebraVector τ (τ.ofPreGNS a)))
      (starMap τ hτ (algebraVector τ (τ.ofPreGNS b))) = _
    rw [starMap_algebra, starMap_algebra, inner_algebraVector, star_star, hτ]
    simp only [Completion.inner_coe, PositiveLinearMap.preGNS_inner_def]

@[simp] lemma starMap_vacuum : starMap τ hτ (vacuum τ) = vacuum τ := by
  change starMap τ hτ (algebraVector τ 1) = _
  rw [starMap_algebra, star_one]
  rfl

@[simp] lemma starMap_starMap (x : τ.GNS) : starMap τ hτ (starMap τ hτ x)=x :=
  starMap_involutive τ hτ x

noncomputable def operatorConjugate (T : τ.GNS →L[ℂ] τ.GNS) : τ.GNS →L[ℂ] τ.GNS :=
  (starMap τ hτ).comp (T.comp (starMap τ hτ))

@[simp] lemma operatorConjugate_apply (T : τ.GNS →L[ℂ] τ.GNS) (x : τ.GNS) :
    operatorConjugate τ hτ T x=starMap τ hτ (T (starMap τ hτ x)) := rfl

lemma operatorConjugate_involutive : Function.Involutive (operatorConjugate τ hτ) := by
  intro T
  ext x
  simp only [operatorConjugate_apply,starMap_starMap]

lemma commutant_star {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T∈Set.centralizer (Set.range τ.gnsStarAlgHom)) :
    star T∈Set.centralizer (Set.range τ.gnsStarAlgHom) := by
  rintro _ ⟨a,rfl⟩
  have h := congrArg star (hT _ ⟨star a,rfl⟩)
  simpa only [star_mul,map_star,star_star] using h.symm

lemma starMap_commutant_vacuum {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T∈Set.centralizer (Set.range τ.gnsStarAlgHom)) :
    starMap τ hτ (T (vacuum τ))=star T (vacuum τ) := by
  apply (algebraVector_dense τ).eq_of_inner_right ℂ
  intro a
  have hc : τ.gnsStarAlgHom a (T (vacuum τ))=T (algebraVector τ a) := by
    have he := congrArg (fun V : τ.GNS →L[ℂ] τ.GNS => V (vacuum τ)) (hT _ ⟨a,rfl⟩)
    simpa only [mul_apply_eq_comp,left_vacuum,algebraVector_apply] using he
  calc
    _ = inner ℂ (T (vacuum τ)) (starMap τ hτ (algebraVector τ a)) := by
      simpa only [starMap_starMap] using
        (starMap_inner τ hτ (starMap τ hτ (algebraVector τ a)) (T (vacuum τ)))
    _ = inner ℂ (T (vacuum τ)) (τ.gnsStarAlgHom (star a) (vacuum τ)) := by
      rw [starMap_algebra,left_vacuum]; rfl
    _ = inner ℂ (τ.gnsStarAlgHom a (T (vacuum τ))) (vacuum τ) := by
      rw [map_star,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    _ = inner ℂ (T (algebraVector τ a)) (vacuum τ) := by rw [hc]
    _ = inner ℂ (algebraVector τ a) (star T (vacuum τ)) := by
      rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]

lemma operatorConjugate_commutant_orbit {T R : τ.GNS →L[ℂ] τ.GNS}
    (hT : T∈Set.centralizer (Set.range τ.gnsStarAlgHom))
    (hR : R∈Set.centralizer (Set.range τ.gnsStarAlgHom)) :
    operatorConjugate τ hτ T (R (vacuum τ))=R (star T (vacuum τ)) := by
  rw [operatorConjugate_apply,starMap_commutant_vacuum τ hτ hR]
  change starMap τ hτ ((T*star R) (vacuum τ))=_
  rw [starMap_commutant_vacuum τ hτ (Set.mul_mem_centralizer hT (commutant_star τ hR)),star_mul,star_star]
  rfl

lemma rightMul_mem_commutant (a : A) :
    rightMul τ hτ a∈Set.centralizer (Set.range τ.gnsStarAlgHom) := by
  rintro _ ⟨b,rfl⟩
  exact left_right_commute τ hτ b a

theorem operatorConjugate_commutant_mem_bicommutant {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T∈Set.centralizer (Set.range τ.gnsStarAlgHom)) :
    operatorConjugate τ hτ T∈Set.centralizer (Set.centralizer (Set.range τ.gnsStarAlgHom)) := by
  intro R hR
  apply ContinuousLinearMap.ext
  have he : ∀ a : A, (R*operatorConjugate τ hτ T) (algebraVector τ a)=
      (operatorConjugate τ hτ T*R) (algebraVector τ a) := by
    intro a
    rw [←show rightMul τ hτ a (vacuum τ)=algebraVector τ a from right_vacuum τ hτ a]
    have ha := rightMul_mem_commutant τ hτ a
    change R (operatorConjugate τ hτ T (rightMul τ hτ a (vacuum τ)))=
      operatorConjugate τ hτ T ((R*rightMul τ hτ a) (vacuum τ))
    rw [operatorConjugate_commutant_orbit τ hτ hT ha,
      operatorConjugate_commutant_orbit τ hτ hT (Set.mul_mem_centralizer hR ha)]
    rfl
  exact fun x => congrFun ((algebraVector_dense τ).equalizer
    (R*operatorConjugate τ hτ T).continuous (operatorConjugate τ hτ T*R).continuous (funext he)) x

end Kadison.TracialGNS

end
end

end OAI

-- TracialRightClosure
namespace OAI

noncomputable section

section

open scoped ComplexOrder InnerProductSpace

open Complex ContinuousLinearMap UniformSpace Completion

noncomputable section

namespace Kadison.TracialGNS

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

variable (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ a b : A, τ (a*b)=τ (b*a))

lemma operatorConjugate_mul (T R : τ.GNS →L[ℂ] τ.GNS) :
    operatorConjugate τ hτ (T*R)=operatorConjugate τ hτ T*operatorConjugate τ hτ R := by
  ext x
  simp only [operatorConjugate_apply,mul_apply_eq_comp,starMap_starMap]

lemma operatorConjugate_norm_le (T : τ.GNS →L[ℂ] τ.GNS) :
    ‖operatorConjugate τ hτ T‖≤‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  simp only [operatorConjugate_apply,starMap_norm]
  exact (T.le_opNorm _).trans_eq (by rw [starMap_norm])

lemma operatorConjugate_norm (T : τ.GNS →L[ℂ] τ.GNS) :
    ‖operatorConjugate τ hτ T‖=‖T‖ := by
  apply le_antisymm (operatorConjugate_norm_le τ hτ T)
  have h := operatorConjugate_norm_le τ hτ (operatorConjugate τ hτ T)
  rw [operatorConjugate_involutive τ hτ T] at h
  exact h

lemma operatorConjugate_left (a : A) :
    operatorConjugate τ hτ (τ.gnsStarAlgHom a)=rightMul τ hτ (star a) := by
  apply ContinuousLinearMap.ext
  have he : ∀ b : A, operatorConjugate τ hτ (τ.gnsStarAlgHom a) (algebraVector τ b)=
      rightMul τ hτ (star a) (algebraVector τ b) := by
    intro b
    rw [operatorConjugate_apply,starMap_algebra]
    change starMap τ hτ (τ.gnsStarAlgHom a (τ.toPreGNS (star b) : τ.GNS))=_
    rw [left_coe]
    change starMap τ hτ (algebraVector τ (a*star b))=rightMul τ hτ (star a) (τ.toPreGNS b : τ.GNS)
    rw [starMap_algebra,rightMul_coe]
    simp only [star_mul,star_star,PositiveLinearMap.ofPreGNS_toPreGNS,algebraVector_apply]
  exact fun x => congrFun ((algebraVector_dense τ).equalizer
    (operatorConjugate τ hτ (τ.gnsStarAlgHom a)).continuous
    (rightMul τ hτ (star a)).continuous (funext he)) x

lemma operatorConjugate_right (a : A) :
    operatorConjugate τ hτ (rightMul τ hτ a)=τ.gnsStarAlgHom (star a) := by
  have h := congrArg (operatorConjugate τ hτ) (operatorConjugate_left τ hτ (star a))
  simpa only [operatorConjugate_involutive τ hτ _,star_star] using h.symm

lemma bicommutant_star {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T∈Set.centralizer (Set.centralizer (Set.range τ.gnsStarAlgHom))) :
    star T∈Set.centralizer (Set.centralizer (Set.range τ.gnsStarAlgHom)) := by
  intro R hR
  have h := congrArg star (hT _ (commutant_star τ hR))
  simpa only [star_mul,star_star] using h.symm

lemma operatorConjugate_bicommutant_mem_commutant {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T∈Set.centralizer (Set.centralizer (Set.range τ.gnsStarAlgHom))) :
    operatorConjugate τ hτ T∈Set.centralizer (Set.range τ.gnsStarAlgHom) := by
  rintro _ ⟨a,rfl⟩
  have h := congrArg (operatorConjugate τ hτ)
    (hT _ (rightMul_mem_commutant τ hτ (star a)))
  simpa only [operatorConjugate_mul,operatorConjugate_right,star_star] using h

def rightOperator (T : τ.GNS →L[ℂ] τ.GNS) : τ.GNS →L[ℂ] τ.GNS :=
  operatorConjugate τ hτ (star T)

lemma rightOperator_original (a : A) :
    rightOperator τ hτ (τ.gnsStarAlgHom a)=rightMul τ hτ a := by
  rw [rightOperator,←map_star,operatorConjugate_left,star_star]

lemma rightOperator_norm (T : τ.GNS →L[ℂ] τ.GNS) : ‖rightOperator τ hτ T‖=‖T‖ := by
  rw [rightOperator,operatorConjugate_norm]
  exact ContinuousLinearMap.adjoint.norm_map T

lemma rightOperator_mul (T R : τ.GNS →L[ℂ] τ.GNS) :
    rightOperator τ hτ (T*R)=rightOperator τ hτ R*rightOperator τ hτ T := by
  rw [rightOperator,star_mul,operatorConjugate_mul]
  rfl

theorem commutation {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T∈Set.centralizer (Set.range τ.gnsStarAlgHom)) :
    ∃ b : τ.GNS →L[ℂ] τ.GNS,
      b∈Set.centralizer (Set.centralizer (Set.range τ.gnsStarAlgHom)) ∧
      T=rightOperator τ hτ b ∧ ‖b‖=‖T‖ := by
  refine ⟨star (operatorConjugate τ hτ T),
    bicommutant_star τ (operatorConjugate_commutant_mem_bicommutant τ hτ hT),?_,?_⟩
  · simp only [rightOperator,star_star]
    exact (operatorConjugate_involutive τ hτ T).symm
  · change ‖ContinuousLinearMap.adjoint (operatorConjugate τ hτ T)‖=‖T‖
    rw [ContinuousLinearMap.adjoint.norm_map,operatorConjugate_norm]

lemma starMap_bicommutant_vacuum {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T∈Set.centralizer (Set.centralizer (Set.range τ.gnsStarAlgHom))) :
    starMap τ hτ (T (vacuum τ))=star T (vacuum τ) := by
  apply (algebraVector_dense τ).eq_of_inner_right ℂ
  intro a
  have hc : rightMul τ hτ a (T (vacuum τ))=T (algebraVector τ a) := by
    have he := congrArg (fun V : τ.GNS →L[ℂ] τ.GNS => V (vacuum τ))
      (hT _ (rightMul_mem_commutant τ hτ a))
    simpa only [mul_apply_eq_comp,right_vacuum,algebraVector_apply] using he
  calc
    _ = inner ℂ (T (vacuum τ)) (starMap τ hτ (algebraVector τ a)) := by
      simpa only [starMap_starMap] using
        (starMap_inner τ hτ (starMap τ hτ (algebraVector τ a)) (T (vacuum τ)))
    _ = inner ℂ (T (vacuum τ)) (rightMul τ hτ (star a) (vacuum τ)) := by
      rw [starMap_algebra,right_vacuum]; rfl
    _ = inner ℂ (rightMul τ hτ a (T (vacuum τ))) (vacuum τ) := by
      rw [rightMul_star,ContinuousLinearMap.adjoint_inner_right]
    _ = inner ℂ (T (algebraVector τ a)) (vacuum τ) := by rw [hc]
    _ = inner ℂ (algebraVector τ a) (star T (vacuum τ)) := by
      rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]

include hτ in
lemma bicommutant_vacuum_separating {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T∈Set.centralizer (Set.centralizer (Set.range τ.gnsStarAlgHom)))
    (hz : T (vacuum τ)=0) : T=0 := by
  apply ContinuousLinearMap.ext
  have he : ∀ a : A, T (algebraVector τ a)=0 := by
    intro a
    have hh := congrArg (fun V : τ.GNS →L[ℂ] τ.GNS => V (vacuum τ))
      (hT _ (rightMul_mem_commutant τ hτ a))
    simpa only [mul_apply_eq_comp,right_vacuum,algebraVector_apply,hz,map_zero] using hh.symm
  exact fun x => congrFun ((algebraVector_dense τ).equalizer T.continuous continuous_const (funext he)) x

include hτ in
lemma bicommutant_trace {T R : τ.GNS →L[ℂ] τ.GNS}
    (hT : T∈Set.centralizer (Set.centralizer (Set.range τ.gnsStarAlgHom)))
    (hR : R∈Set.centralizer (Set.centralizer (Set.range τ.gnsStarAlgHom))) :
    inner ℂ (vacuum τ) ((T*R) (vacuum τ))=
      inner ℂ (vacuum τ) ((R*T) (vacuum τ)) := by
  calc
    _ = inner ℂ (star T (vacuum τ)) (R (vacuum τ)) := by
      rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
      rfl
    _ = inner ℂ (starMap τ hτ (T (vacuum τ))) (R (vacuum τ)) := by
      rw [starMap_bicommutant_vacuum τ hτ hT]
    _ = inner ℂ (starMap τ hτ (R (vacuum τ))) (T (vacuum τ)) := by
      simpa only [starMap_starMap] using
        (starMap_inner τ hτ (T (vacuum τ)) (starMap τ hτ (R (vacuum τ))))
    _ = inner ℂ (star R (vacuum τ)) (T (vacuum τ)) := by
      rw [starMap_bicommutant_vacuum τ hτ hR]
    _ = _ := by
      rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
      rfl

end Kadison.TracialGNS

end

end
end

end OAI

-- VonNeumannCStar
namespace OAI

noncomputable section

section

noncomputable section

namespace Kadison.VonNeumannCStar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

instance isClosed (M : VonNeumannAlgebra H) : IsClosed (M : Set (H →L[ℂ] H)) := by
  change IsClosed M.carrier
  rw [←M.centralizer_centralizer']
  exact Set.isClosed_centralizer _

instance smulMemClass : SMulMemClass (VonNeumannAlgebra H) ℂ (H →L[ℂ] H) where
  smul_mem {s} c _ hx := s.toStarSubalgebra.smul_mem hx c

instance cstarAlgebra (M : VonNeumannAlgebra H) : CStarAlgebra M :=
  StarSubalgebra.cstarAlgebra M

lemma sqrt_mem (M : VonNeumannAlgebra H) {T : H →L[ℂ] H} (hT : T∈M) : CFC.sqrt T∈M := by
  change CFC.sqrt T∈M.carrier
  rw [←M.centralizer_centralizer']
  intro B hB
  exact ((show Commute T B from hB T hT).cfcₙ_nnreal NNReal.sqrt).eq.symm

instance starOrderedRing (M : VonNeumannAlgebra H) : StarOrderedRing M :=
  StarOrderedRing.of_nonneg_iff' (fun {x y} h z => (show (z : H →L[ℂ] H)+(x : H →L[ℂ] H)≤(z : H →L[ℂ] H)+(y : H →L[ℂ] H) from add_le_add_right (show (x : H →L[ℂ] H)≤(y : H →L[ℂ] H) from h) _)) (by
    intro T
    constructor
    · intro hT
      refine ⟨⟨CFC.sqrt (T : H →L[ℂ] H),sqrt_mem M T.property⟩,?_⟩
      apply Subtype.ext
      change (T : H →L[ℂ] H)=star (CFC.sqrt (T : H →L[ℂ] H))*CFC.sqrt (T : H →L[ℂ] H)
      rw [(CFC.sqrt_nonneg (T : H →L[ℂ] H)).star_eq,CFC.sqrt_mul_sqrt_self (T : H →L[ℂ] H) hT]
    · rintro ⟨S,rfl⟩
      exact (star_mul_self_nonneg (S : H →L[ℂ] H)))

end Kadison.VonNeumannCStar

end

end
end

end OAI

-- NormalGNS
namespace OAI

noncomputable section

section

noncomputable section

open scoped InnerProductSpace Topology ComplexOrder

open Filter ContinuousLinearMapWOT

namespace Kadison.NormalGNS

open TracialGNS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)

def BoundedWOTContinuous : Prop :=
  ∀ C : ℝ, Continuous (fun a : {T : H →WOT[ℂ] H // T.toCLM∈M ∧ ‖T.toCLM‖≤C} =>
    τ ⟨a.val.toCLM,a.property.1⟩)

lemma tendsto_trace (hnormal : BoundedWOTContinuous M τ)
    {ι : Type*} {l : Filter ι} (a : ι → M) (b : M) (C : ℝ)
    (ha : ∀ i, ‖a i‖≤C) (hb : ‖b‖≤C)
    (hlim : ∀ x y, Tendsto (fun i => inner ℂ ((a i : H →L[ℂ] H) x) y) l
      (𝓝 (inner ℂ ((b : H →L[ℂ] H) x) y))) :
    Tendsto (fun i => τ (a i)) l (𝓝 (τ b)) := by
  let f : ι → {T : H →WOT[ℂ] H // T.toCLM∈M ∧ ‖T.toCLM‖≤C} :=
    fun i => ⟨ofCLM (a i), (a i).property, ha i⟩
  let z : {T : H →WOT[ℂ] H // T.toCLM∈M ∧ ‖T.toCLM‖≤C} :=
    ⟨ofCLM b,b.property,hb⟩
  have hf : Tendsto f l (𝓝 z) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_iff_forall_inner_apply_tendsto.mpr
    intro x y
    simpa only [f,z,RCLike.star_def,inner_conj_symm,ofCLM_apply] using (hlim x y).star
  exact ((hnormal C).tendsto z).comp hf

theorem vector_unitball_isClosed (hnormal : BoundedWOTContinuous M τ) :
    IsClosed {x : τ.GNS | ∃ a : M, ‖a‖≤1 ∧ algebraVector τ a=x} := by
  apply IsSeqClosed.isClosed
  intro v x hv hx
  choose a ha hav using hv
  let ω : Ultrafilter ℕ := Ultrafilter.of atTop
  have hω : (ω : Filter ℕ)≤atTop := Ultrafilter.of_le _
  obtain ⟨W,hW,hlim⟩ := WeakOperatorLimit.exists_ultralimit ω
    (fun i => (a i : H →L[ℂ] H)) 1 (by norm_num) ha
  have hWM : W∈M := WeakOperatorLimit.mem_vonNeumann hlim M
    (Eventually.of_forall fun i => (a i).property)
  let b : M := ⟨W,hWM⟩
  refine ⟨b,hW,?_⟩
  apply (algebraVector_dense τ).eq_of_inner_right ℂ
  intro c
  have htr : Tendsto (fun i => τ (star c*a i)) (ω : Filter ℕ) (𝓝 (τ (star c*b))) := by
    apply tendsto_trace M τ hnormal (fun i => star c*a i) (star c*b) ‖c‖
    · intro i
      exact (norm_mul_le _ _).trans (by simpa only [norm_star,mul_one] using mul_le_mul_of_nonneg_left (ha i) (norm_nonneg (star c)))
    · exact (norm_mul_le _ _).trans (by simpa only [norm_star,mul_one] using mul_le_mul_of_nonneg_left (show ‖b‖≤1 from hW) (norm_nonneg (star c)))
    · intro ξ η
      change Tendsto (fun i => inner ℂ ((star (c : H →L[ℂ] H)) ((a i : H →L[ℂ] H) ξ)) η)
        (ω : Filter ℕ) (𝓝 (inner ℂ ((star (c : H →L[ℂ] H)) (W ξ)) η))
      simpa only [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left] using hlim ξ ((c : H →L[ℂ] H) η)
  have hvec : Tendsto (fun i => inner ℂ (algebraVector τ c) (algebraVector τ (a i)))
      (ω : Filter ℕ) (𝓝 (inner ℂ (algebraVector τ c) x)) := by
    have ht : Tendsto (fun z : τ.GNS => inner ℂ (algebraVector τ c) z)
        (𝓝 x) (𝓝 (inner ℂ (algebraVector τ c) x)) :=
      (continuous_const.inner continuous_id).tendsto x
    exact ht.comp ((hx.mono_left hω).congr' (Eventually.of_forall fun i => (hav i).symm))
  rw [inner_algebraVector]
  simp only [inner_algebraVector] at hvec
  exact tendsto_nhds_unique htr hvec

variable (hτ : ∀ a b : M, τ (a*b)=τ (b*a))

include hτ

lemma eq_of_vacuum {S T : τ.GNS →L[ℂ] τ.GNS}
    (hS : S∈Set.centralizer (Set.centralizer (Set.range τ.gnsStarAlgHom)))
    (hT : T∈Set.centralizer (Set.centralizer (Set.range τ.gnsStarAlgHom)))
    (he : S (vacuum τ)=T (vacuum τ)) : S=T := by
  apply sub_eq_zero.mp
  apply bicommutant_vacuum_separating τ hτ
  · intro a ha
    simp only [mul_sub,sub_mul,hS a ha,hT a ha]
  · exact sub_eq_zero.mpr he

theorem bicommutant_selfAdjoint_contraction (hnormal : BoundedWOTContinuous M τ)
    {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T∈Set.centralizer (Set.centralizer (Set.range τ.gnsStarAlgHom)))
    (hsT : IsSelfAdjoint T) (hnT : ‖T‖≤1) :
    ∃ a : M, ‖a‖≤1 ∧ τ.gnsStarAlgHom a=T := by
  have hx : T (vacuum τ)∈closure {x : τ.GNS | ∃ a : M, ‖a‖≤1 ∧ algebraVector τ a=x} := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨a,_,hna,he⟩ := Kaplansky.range_selfAdjoint_contraction_finite_approx
      Unit τ.gnsStarAlgHom hT hsT hnT (fun _ => vacuum τ) ε hε
    refine ⟨algebraVector τ a,⟨a,hna,rfl⟩,?_⟩
    simpa only [dist_eq_norm,norm_sub_rev,left_vacuum,algebraVector_apply] using he ()
  rw [(vector_unitball_isClosed M τ hnormal).closure_eq] at hx
  obtain ⟨a,ha,he⟩ := hx
  refine ⟨a,ha,eq_of_vacuum M τ hτ (Set.subset_centralizer_centralizer (Set.mem_range_self a)) hT ?_⟩
  simpa only [left_vacuum,algebraVector_apply] using he

theorem range_bicommutant (hnormal : BoundedWOTContinuous M τ) :
    Set.centralizer (Set.centralizer (Set.range τ.gnsStarAlgHom))=Set.range τ.gnsStarAlgHom := by
  apply BicommutantRange.operatorHom_range
  intro T hT hsT hnT
  obtain ⟨a,_,ha⟩ := bicommutant_selfAdjoint_contraction M τ hτ hnormal hT hsT hnT
  exact ⟨a,ha⟩

end Kadison.NormalGNS

end

end
end

end OAI

-- TracialSequenceTrace
namespace OAI

noncomputable section

section

noncomputable section

open scoped Topology InnerProductSpace BoundedContinuousFunction ComplexOrder

open Filter UniformSpace Completion

namespace Kadison

namespace VectorFunctional

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def functional (x : H) : (H →L[ℂ] H) →ₚ[ℂ] ℂ where
  toLinearMap := {
    toFun T := inner ℂ x (T x)
    map_add' := by intro S T; simp only [add_apply,inner_add_right]
    map_smul' := by intro c T; simp only [smul_apply,inner_smul_right,smul_eq_mul,RingHom.id_apply] }
  monotone' := by
    intro S T hST
    apply sub_nonneg.mp
    rw [←inner_sub_right,←sub_apply]
    exact ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (sub_nonneg.mpr hST)).inner_nonneg_right x

@[simp] lemma functional_apply (x : H) (T : H →L[ℂ] H) :
    functional x T=inner ℂ x (T x) := rfl

lemma functional_star_mul (x : H) (T : H →L[ℂ] H) :
    functional x (star T*T)=inner ℂ (T x) (T x) := by
  rw [functional_apply,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

omit [CompleteSpace H] in
lemma continuous_functional_wot (x : H) :
    Continuous (fun T : H →WOT[ℂ] H => inner ℂ x (T x)) :=
  ContinuousLinearMapWOT.continuous_dual_apply x (innerSL ℂ x)

end VectorFunctional
end Kadison
end
end
end
end OAI

-- StandardTrace
namespace OAI

noncomputable section

section

noncomputable section

open scoped InnerProductSpace Topology ComplexOrder

namespace Kadison.NormalGNS

open TracialGNS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)

lemma gns_injective (hfaith : ∀ a : M, τ (star a*a)=0 → a=0) :
    Function.Injective τ.gnsStarAlgHom := by
  intro a b hab
  have hz : τ.gnsStarAlgHom (a-b)=0 :=
    (map_sub τ.gnsStarAlgHom a b).trans (sub_eq_zero.mpr hab)
  have hv : algebraVector τ (a-b)=0 := by
    have h := congrArg (fun T : τ.GNS →L[ℂ] τ.GNS => T (vacuum τ)) hz
    simpa only [left_vacuum,algebraVector_apply,zero_apply] using h
  apply sub_eq_zero.mp
  apply hfaith (a-b)
  rw [←inner_algebraVector,hv,inner_zero_left]

lemma gns_norm (hfaith : ∀ a : M, τ (star a*a)=0 → a=0) (a : M) :
    ‖τ.gnsStarAlgHom a‖=‖a‖ :=
  NonUnitalStarAlgHom.norm_map _ (gns_injective M τ hfaith) a

variable (hτ : ∀ a b : M, τ (a*b)=τ (b*a)) (hnormal : BoundedWOTContinuous M τ)

def algebra : VonNeumannAlgebra τ.GNS :=
  BicommutantRange.ofStarHom τ.gnsStarAlgHom (range_bicommutant M τ hτ hnormal)

@[simp] lemma mem_algebra (T : τ.GNS →L[ℂ] τ.GNS) :
    T∈algebra M τ hτ hnormal ↔ ∃ a : M, τ.gnsStarAlgHom a=T := Iff.rfl

def equivalence (hfaith : ∀ a : M, τ (star a*a)=0 → a=0) :
    M ≃⋆ₐ[ℂ] algebra M τ hτ hnormal :=
  StarAlgEquiv.ofInjective τ.gnsStarAlgHom (gns_injective M τ hfaith)

@[simp] lemma equivalence_apply (hfaith : ∀ a : M, τ (star a*a)=0 → a=0) (a : M) :
    (equivalence M τ hτ hnormal hfaith a : τ.GNS →L[ℂ] τ.GNS)=τ.gnsStarAlgHom a := rfl

def trace : (τ.GNS →L[ℂ] τ.GNS) →ₚ[ℂ] ℂ := VectorFunctional.functional (vacuum τ)

@[simp] lemma trace_gns (a : M) : trace M τ (τ.gnsStarAlgHom a)=τ a := by
  change inner ℂ (vacuum τ) (τ.gnsStarAlgHom a (vacuum τ))=τ a
  rw [left_vacuum]
  exact inner_vacuum_algebraVector τ a

lemma trace_continuous : Continuous (fun T : τ.GNS →WOT[ℂ] τ.GNS => trace M τ T.toCLM) :=
  VectorFunctional.continuous_functional_wot (vacuum τ)

include hτ hnormal in
lemma trace_tracial : ∀ S∈algebra M τ hτ hnormal, ∀ T∈algebra M τ hτ hnormal,
    trace M τ (S*T)=trace M τ (T*S) := by
  rintro S ⟨a,rfl⟩ T ⟨b,rfl⟩
  change trace M τ (τ.gnsStarAlgHom a*τ.gnsStarAlgHom b)=
    trace M τ (τ.gnsStarAlgHom b*τ.gnsStarAlgHom a)
  calc
    trace M τ (τ.gnsStarAlgHom a*τ.gnsStarAlgHom b) =
        trace M τ (τ.gnsStarAlgHom (a*b)) :=
      congrArg (trace M τ) (τ.gnsStarAlgHom.map_mul' a b).symm
    _ = τ (a*b) := trace_gns M τ (a*b)
    _ = τ (b*a) := hτ a b
    _ = trace M τ (τ.gnsStarAlgHom (b*a)) := (trace_gns M τ (b*a)).symm
    _ = trace M τ (τ.gnsStarAlgHom b*τ.gnsStarAlgHom a) :=
      congrArg (trace M τ) (τ.gnsStarAlgHom.map_mul' b a)

include hτ hnormal in
lemma trace_faithful : ∀ T∈algebra M τ hτ hnormal, trace M τ (star T*T)=0 → T=0 := by
  intro T hT hz
  have hb : T∈Set.centralizer (Set.centralizer (Set.range τ.gnsStarAlgHom)) := by
    rw [range_bicommutant M τ hτ hnormal]
    exact hT
  apply bicommutant_vacuum_separating τ hτ hb
  rw [trace,VectorFunctional.functional_star_mul] at hz
  exact inner_self_eq_zero.mp hz

lemma trace_one : trace M τ 1=τ 1 := by
    exact (congrArg (trace M τ) τ.gnsStarAlgHom.map_one').symm.trans (trace_gns M τ 1)

include hτ hnormal in
theorem isFactor (hM : FactorCorner.IsFactor M)
    (hfaith : ∀ a : M, τ (star a*a)=0 → a=0) :
    FactorCorner.IsFactor (algebra M τ hτ hnormal) := by
  intro z hz hc
  obtain ⟨a,rfl⟩ := hz
  have hca : (a : H →L[ℂ] H)∈Set.centralizer (M : Set (H →L[ℂ] H)) := by
    intro b hb
    let b' : M := ⟨b,hb⟩
    have he : b'*a=a*b' := by
      apply gns_injective M τ hfaith
      exact (τ.gnsStarAlgHom.map_mul' b' a).trans
        ((hc (τ.gnsStarAlgHom b') ⟨b',rfl⟩).trans (τ.gnsStarAlgHom.map_mul' a b').symm)
    exact congrArg Subtype.val he
  obtain ⟨c,hc⟩ := hM a a.property hca
  have he : a=c • (1 : M) := Subtype.ext hc
  refine ⟨c,?_⟩
  change τ.gnsStarAlgHom a=c • (1 : τ.GNS →L[ℂ] τ.GNS)
  calc
    τ.gnsStarAlgHom a = τ.gnsStarAlgHom (c • (1 : M)) := congrArg τ.gnsStarAlgHom he
    _ = c • τ.gnsStarAlgHom 1 := τ.gnsStarAlgHom.toAlgHom.toLinearMap.map_smul c 1
    _ = c • (1 : τ.GNS →L[ℂ] τ.GNS) :=
      congrArg (fun T : τ.GNS →L[ℂ] τ.GNS => c • T) τ.gnsStarAlgHom.map_one'

end Kadison.NormalGNS

end

end
end

end OAI

-- NormalTraceProjection
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace Topology BigOperators

namespace Kadison.NormalGNS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)

variable (hτ : ∀ a b : M, τ (a*b)=τ (b*a)) (hnormal : BoundedWOTContinuous M τ)

variable (hfaith : ∀ a : M, τ (star a*a)=0 → a=0)

lemma projection_subtype {p : H →L[ℂ] H} (hpM : p∈M) (hp : IsStarProjection p) :
    IsStarProjection (⟨p,hpM⟩ : M) := by
  constructor
  · exact Subtype.ext hp.isIdempotentElem.eq
  · exact Subtype.ext hp.isSelfAdjoint.star_eq

include hfaith in
lemma gns_projection_iff (a : M) :
    IsStarProjection (τ.gnsStarAlgHom a) ↔ IsStarProjection a := by
  constructor
  · intro h
    constructor
    · apply gns_injective M τ hfaith
      simpa only [map_mul τ.gnsStarAlgHom a a] using h.isIdempotentElem.eq
    · apply gns_injective M τ hfaith
      simpa only [map_star τ.gnsStarAlgHom a] using h.isSelfAdjoint.star_eq
  · exact fun h => h.map τ.gnsStarAlgHom

include hfaith in
lemma gns_projection_le_iff {a b : M} (ha : IsStarProjection a) (hb : IsStarProjection b) :
    τ.gnsStarAlgHom a ≤ τ.gnsStarAlgHom b ↔ a≤b := by
  have hsource : a≤b ↔ a*b=a := ha.le_iff_mul_eq_left hb
  have htarget : τ.gnsStarAlgHom a ≤ τ.gnsStarAlgHom b ↔
      τ.gnsStarAlgHom a * τ.gnsStarAlgHom b = τ.gnsStarAlgHom a :=
    (ha.map τ.gnsStarAlgHom).le_iff_mul_eq_left (hb.map τ.gnsStarAlgHom)
  constructor
  · intro hab
    exact hsource.mpr ((gns_injective M τ hfaith)
      ((map_mul τ.gnsStarAlgHom a b).trans (htarget.mp hab)))
  · intro hab
    exact htarget.mpr ((map_mul τ.gnsStarAlgHom a b).symm.trans
      (congrArg τ.gnsStarAlgHom (hsource.mp hab)))

include hfaith in
theorem gns_noMinimal (hM : DiffuseProjection.HasNoMinimalProjections M) :
    DiffuseProjection.HasNoMinimalProjections (algebra M τ hτ hnormal) := by
  let representation := τ.gnsStarAlgHom
  intro p hpM hp hpn
  obtain ⟨a,rfl⟩ := hpM
  have ha := (gns_projection_iff M τ hfaith a).mp hp
  have han : (a : H →L[ℂ] H)≠0 := by
    intro hz
    have haz : a=0 := Subtype.ext hz
    exact hpn (by rw [haz,map_zero])
  have hap : IsStarProjection (a : H →L[ℂ] H) := ha.map M.toStarSubalgebra.subtype
  obtain ⟨q,hqM,hq,hqn,hqa,hqle⟩ := hM a a.property hap han
  let b : M := ⟨q,hqM⟩
  have hb : IsStarProjection b := projection_subtype M hqM hq
  have hble : representation b ≤ representation a :=
    (gns_projection_le_iff M τ hfaith hb ha).mpr hqle
  refine ⟨representation b,⟨b,rfl⟩,hb.map representation,?_,?_,hble⟩
  · intro hz
    have hbz : b=0 := (gns_injective M τ hfaith)
      (hz.trans (map_zero representation).symm)
    exact hqn (congrArg Subtype.val hbz)
  · intro he
    exact hqa (congrArg Subtype.val ((gns_injective M τ hfaith) he))

include hτ hnormal hfaith in
theorem exists_prescribed_projection_trace
    (hM : DiffuseProjection.HasNoMinimalProjections M)
    (e : M) (he : IsStarProjection e) {t : ℝ} (ht : 0≤t) (hte : t≤(τ e).re) :
    ∃ p : M, IsStarProjection p ∧ p≤e ∧ (τ p).re=t := by
  have htG : t≤(trace M τ (τ.gnsStarAlgHom e)).re := by rwa [trace_gns]
  obtain ⟨p,⟨a,ha⟩,hp,hpe,hpt⟩ := DiffuseProjection.exists_prescribed_trace
    (algebra M τ hτ hnormal) (trace M τ)
    (gns_noMinimal M τ hτ hnormal hfaith hM)
    (Complex.continuous_re.comp (trace_continuous M τ))
    (show τ.gnsStarAlgHom e ∈ algebra M τ hτ hnormal from ⟨e,rfl⟩)
    (he.map τ.gnsStarAlgHom) ht htG
  subst p
  have hpa := (gns_projection_iff M τ hfaith a).mp hp
  refine ⟨a,hpa,(gns_projection_le_iff M τ hfaith hpa he).mp hpe,?_⟩
  change (trace M τ (τ.gnsStarAlgHom a)).re=t at hpt
  simpa only [trace_gns] using hpt

include hfaith in
lemma projection_zero_of_trace_re_zero (e : M) (he : IsStarProjection e)
    (ht : (τ e).re=0) : e=0 := by
  apply hfaith
  rw [he.isSelfAdjoint.star_eq,he.isIdempotentElem.eq]
  have hn := τ.map_nonneg he.nonneg
  exact Complex.ext ht hn.2.symm

include hτ hnormal hfaith in
theorem exists_projection_partition (hM : DiffuseProjection.HasNoMinimalProjections M)
    (n : ℕ) (e : M) (he : IsStarProjection e) {t : ℝ} (ht : 0≤t)
    (htrace : (τ e).re=(n:ℝ)*t) :
    ∃ p : Fin n → M, (∀ i, IsStarProjection (p i) ∧ p i≤e ∧ (τ (p i)).re=t) ∧
      (∀ i j, i≠j → p i*p j=0) ∧ ∑ i,p i=e := by
  induction n generalizing e with
  | zero =>
    have hez : e=0 := projection_zero_of_trace_re_zero M τ hfaith e he (by simpa using htrace)
    subst e
    refine ⟨Fin.elim0,?_,?_,?_⟩
    · exact fun i => Fin.elim0 i
    · exact fun i => Fin.elim0 i
    · simp
  | succ n ih =>
    have hte : t≤(τ e).re := by rw [htrace,Nat.cast_succ]; nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    obtain ⟨p,hp,hple,hpt⟩ := exists_prescribed_projection_trace M τ hτ hnormal hfaith hM e he ht hte
    have her : IsStarProjection (e-p) := (hp.le_iff_sub he).mp hple
    have htr : (τ (e-p)).re=(n:ℝ)*t := by
      rw [map_sub,Complex.sub_re,htrace,hpt,Nat.cast_succ]
      ring
    obtain ⟨q,hq,hqq,hqsum⟩ := ih (e-p) her htr
    have hpq : ∀ i, p*q i=0 := by
      intro i
      have hfix := ((hq i).1.le_iff_mul_eq_right her).mp (hq i).2.1
      calc
        _=p*((e-p)*q i) := by rw [hfix]
        _=0 := by rw [←mul_assoc,mul_sub,(hp.le_iff_mul_eq_left he).mp hple,hp.isIdempotentElem.eq,sub_self,zero_mul]
    have hqp : ∀ i, q i*p=0 := by
      intro i
      simpa only [star_mul,hp.isSelfAdjoint.star_eq,(hq i).1.isSelfAdjoint.star_eq,star_zero] using congrArg star (hpq i)
    refine ⟨Fin.cons p q,?_,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨hp,hple,hpt⟩
      · exact ⟨(hq j).1,(hq j).2.1.trans (sub_le_self e hp.nonneg),(hq j).2.2⟩
    · intro i j hij
      revert hij
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j _ => hpq j) j
        exact fun h => (h rfl).elim
      · refine Fin.cases (fun _ => hqp i) (fun j h => hqq i j (by simpa using h)) j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,hqsum]
      abel

end Kadison.NormalGNS

end

end
end

end OAI

-- ProjectionRounding
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace Topology BigOperators

namespace Kadison.NormalGNS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)

variable (hτ : ∀ a b : M, τ (a*b)=τ (b*a)) (hnormal : BoundedWOTContinuous M τ)

variable (hfaith : ∀ a : M, τ (star a*a)=0 → a=0)

include hτ hnormal hfaith in
theorem exists_rational_subprojection (hM : DiffuseProjection.HasNoMinimalProjections M)
    (e : M) (he : IsStarProjection e) (b : ℕ) (hb : 0<b) :
    ∃ (n : ℕ) (p : M), IsStarProjection p ∧ p≤e ∧
      (τ p).re=(n:ℝ)/(b:ℝ) ∧ (τ (e-p)).re<1/(b:ℝ) := by
  let n := ⌊(b:ℝ)*(τ e).re⌋₊
  have hbR : (0:ℝ)<b := Nat.cast_pos.mpr hb
  have he0 : 0≤(τ e).re := (τ.map_nonneg he.nonneg).1
  have hn : (n:ℝ)≤(b:ℝ)*(τ e).re := Nat.floor_le (mul_nonneg hbR.le he0)
  have hnt : (n:ℝ)/(b:ℝ)≤(τ e).re := (div_le_iff₀ hbR).mpr (by simpa only [mul_comm] using hn)
  obtain ⟨p,hp,hpe,hpt⟩ := exists_prescribed_projection_trace M τ hτ hnormal hfaith
    hM e he (div_nonneg (Nat.cast_nonneg _) hbR.le) hnt
  refine ⟨n,p,hp,hpe,hpt,?_⟩
  rw [map_sub,Complex.sub_re,hpt]
  apply (lt_div_iff₀ hbR).mpr
  have hlt : (b:ℝ)*(τ e).re<(n:ℝ)+1 := Nat.lt_floor_add_one _
  have hcancel : (n:ℝ)/(b:ℝ)*(b:ℝ)=(n:ℝ) := div_mul_cancel₀ _ hbR.ne'
  nlinarith

end Kadison.NormalGNS

namespace Kadison.ProjectionSum

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

variable {I : Type*} [Fintype I]

omit [PartialOrder A] [StarOrderedRing A] in
lemma projection_sum (p : I → A) (hp : ∀ i,IsStarProjection (p i))
    (ho : ∀ i j,i≠j → p i*p j=0) : IsStarProjection (∑ i,p i) := by
  classical
  constructor
  · change (∑ i,p i)*(∑ i,p i)=∑ i,p i
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum,Finset.sum_eq_single i]
    · exact (hp i).isIdempotentElem.eq
    · intro j hj hji; exact ho i j hji.symm
    · simp
  · change star (∑ i,p i)=∑ i,p i
    simp only [star_sum]
    exact Finset.sum_congr rfl (fun i _ => (hp i).isSelfAdjoint.star_eq)

lemma subprojections_orthogonal {p q e f : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (hpe : p≤e) (hqf : q≤f) (hef : e*f=0) : p*q=0 := by
  have hb := (hp.le_iff_mul_eq_left he).mp hpe
  have hc := (hq.le_iff_mul_eq_right hf).mp hqf
  calc
    p*q=(p*e)*(f*q) := by rw [hb,hc]
    _=p*(e*f)*q := by simp only [mul_assoc]
    _=0 := by rw [hef,mul_zero,zero_mul]

lemma projection_sum_le (p q : I → A) (h : ∀ i,p i≤q i) : ∑ i,p i≤∑ i,q i :=
  Finset.sum_le_sum (fun i _ => h i)

lemma vector_projection_norm_sq (τ : A →ₚ[ℂ] ℂ) {p : A} (hp : IsStarProjection p) :
    ‖TracialGNS.algebraVector τ p‖^2=(τ p).re := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),TracialGNS.inner_algebraVector,
    hp.isSelfAdjoint.star_eq,hp.isIdempotentElem.eq]
  rfl

end Kadison.ProjectionSum

end

end
end

end OAI

-- EqualTraceRefinement
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder BigOperators

namespace Kadison.NormalGNS

open ProjectionSum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)

variable (hτ : ∀ a b : M, τ (a*b)=τ (b*a)) (hnormal : BoundedWOTContinuous M τ)

variable (hfaith : ∀ a : M, τ (star a*a)=0 → a=0) (hone : τ 1=1)

variable {J : Type} [Fintype J]

include hτ hnormal hfaith hone in
theorem equal_trace_refinement (hM : DiffuseProjection.HasNoMinimalProjections M)
    (p : J → M) (hp : ∀ j,IsStarProjection (p j))
    (horth : ∀ j k,j≠k → p j*p k=0) (hsum : ∑ j,p j=1)
    (b : ℕ) (hb : 0<b) :
    ∃ (I : Type) (_ : Fintype I) (q : I → M) (s : J → M),
      (∀ i,IsStarProjection (q i) ∧ (τ (q i)).re=1/(b:ℝ)) ∧
      (∀ i k,i≠k → q i*q k=0) ∧ (∑ i,q i)=1 ∧
      (∀ j,IsStarProjection (s j) ∧ s j≤p j ∧ (τ (p j-s j)).re<1/(b:ℝ) ∧
        s j∈StarAlgebra.adjoin ℂ (Set.range q)) := by
  classical
  have hbR : (0:ℝ)<b := Nat.cast_pos.mpr hb
  choose n s hs hsp hts herror using fun j =>
    exists_rational_subprojection M τ hτ hnormal hfaith hM (p j) (hp j) b hb
  have hsorth : ∀ j k,j≠k → s j*s k=0 := fun j k hjk =>
    subprojections_orthogonal (hs j) (hs k) (hp j) (hp k) (hsp j) (hsp k) (horth j k hjk)
  let S : M := ∑ j,s j
  have hS : IsStarProjection S := projection_sum s hs hsorth
  have hSle : S≤1 := by simpa only [hsum] using projection_sum_le s p hsp
  have htS : (τ S).re=(∑ j,n j : ℕ)/(b:ℝ) := by
    change (τ (∑ j,s j)).re=_
    rw [map_sum]
    change Complex.reAddGroupHom (∑ j,τ (s j))=_
    rw [map_sum]
    change (∑ j,(τ (s j)).re)=_
    simp only [hts,←Finset.sum_div,Nat.cast_sum]
  have hN : (∑ j,n j)≤b := by
    have hnonneg := (τ.map_nonneg (sub_nonneg.mpr hSle)).1
    rw [map_sub,Complex.sub_re,hone,Complex.one_re,Complex.zero_re,htS] at hnonneg
    have h : ((∑ j,n j : ℕ):ℝ)≤(b:ℝ) := by
      have hh := (div_le_iff₀ hbR).mp (show ((∑ j,n j : ℕ):ℝ)/(b:ℝ)≤1 by linarith)
      simpa only [one_mul] using hh
    exact_mod_cast h
  let m : ℕ := b-∑ j,n j
  have hrem : IsStarProjection (1-S) := hS.one_sub
  have htrem : (τ (1-S)).re=(m:ℝ)*(1/(b:ℝ)) := by
    rw [map_sub,Complex.sub_re,hone,Complex.one_re,htS]
    dsimp [m]
    rw [Nat.cast_sub hN]
    field_simp
  have hpart (j : J) : ∃ r : Fin (n j) → M,
      (∀ k,IsStarProjection (r k) ∧ r k ≤ s j ∧ (τ (r k)).re=1/(b:ℝ)) ∧
      (∀ k l,k≠l → r k*r l=0) ∧ ∑ k,r k=s j := by
    apply exists_projection_partition M τ hτ hnormal hfaith hM (n j) (s j) (hs j)
      (by positivity : (0:ℝ)≤1/(b:ℝ))
    rw [hts]; ring
  choose r hr hrorth hrsum using hpart
  obtain ⟨z,hz,hzorth,hzsum⟩ := exists_projection_partition M τ hτ hnormal hfaith hM
    m (1-S) hrem (by positivity : (0:ℝ)≤1/(b:ℝ)) htrem
  let I := (Σ j : J,Fin (n j)) ⊕ Fin m
  let q : I → M := Sum.elim (fun i => r i.1 i.2) z
  have hleS (j : J) (k : Fin (n j)) : r j k≤S :=
    (hr j k).2.1.trans (Finset.single_le_sum (fun l _ => (hs l).nonneg) (Finset.mem_univ j))
  have hcross (j : J) (k : Fin (n j)) (l : Fin m) : r j k*z l=0 :=
    subprojections_orthogonal (hr j k).1 (hz l).1 hS hrem (hleS j k) (hz l).2.1
      hS.mul_one_sub_self
  refine ⟨I,inferInstance,q,s,?_,?_,?_,?_⟩
  · intro i
    cases i with
    | inl i => exact ⟨(hr i.1 i.2).1,(hr i.1 i.2).2.2⟩
    | inr i => exact ⟨(hz i).1,(hz i).2.2⟩
  · intro i k hik
    cases i with
    | inl i =>
      cases k with
      | inl k =>
        obtain ⟨j,a⟩ := i
        obtain ⟨l,c⟩ := k
        change r j a*r l c=0
        by_cases hjl : j=l
        · subst l
          exact hrorth j a c (fun hac => hik (by subst c; rfl))
        · exact subprojections_orthogonal (hr j a).1 (hr l c).1 (hs j) (hs l)
            (hr j a).2.1 (hr l c).2.1 (hsorth j l hjl)
      | inr k => exact hcross i.1 i.2 k
    | inr i =>
      cases k with
      | inl k =>
        change z i*r k.1 k.2=0
        simpa only [star_mul,(hr k.1 k.2).1.isSelfAdjoint.star_eq,
          (hz i).1.isSelfAdjoint.star_eq,star_zero] using congrArg star (hcross k.1 k.2 i)
      | inr k => exact hzorth i k (fun he => hik (congrArg Sum.inr he))
  · change (∑ i : (Σ j : J,Fin (n j)) ⊕ Fin m,Sum.elim (fun i => r i.1 i.2) z i)=1
    rw [Fintype.sum_sum_type,Fintype.sum_sigma]
    change (∑ j,∑ k,r j k)+(∑ k,z k)=1
    simp only [hrsum,hzsum]
    change S+(1-S)=1
    abel
  · intro j
    refine ⟨hs j,hsp j,herror j,?_⟩
    rw [←hrsum j]
    apply (StarAlgebra.adjoin ℂ (Set.range q)).sum_mem
    intro k hk
    exact StarAlgebra.subset_adjoin ℂ (Set.range q) ⟨Sum.inl ⟨j,k⟩,rfl⟩

end Kadison.NormalGNS

end

end
end

end OAI

-- PartialIsometryOrder
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace Topology

open Filter

namespace Kadison.PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure Link (M : VonNeumannAlgebra H) (e f : H →L[ℂ] H) where
  val : H →L[ℂ] H
  mem : val∈M
  triple : val*star val*val=val
  source_le : star val*val≤e
  target_le : val*star val≤f

namespace Link

variable {M : VonNeumannAlgebra H} {e f : H →L[ℂ] H}

lemma ext {v w : Link M e f} (h : v.val=w.val) : v=w := by
  cases v; cases w; cases h; rfl

def initial (v : Link M e f) : H →L[ℂ] H := star v.val*v.val

def final (v : Link M e f) : H →L[ℂ] H := v.val*star v.val

lemma initial_projection (v : Link M e f) : IsStarProjection v.initial := by
  constructor
  · change (star v.val*v.val)*(star v.val*v.val)=star v.val*v.val
    calc
      _=star v.val*(v.val*star v.val*v.val) := by noncomm_ring
      _=star v.val*v.val := by rw [v.triple]
  · exact IsSelfAdjoint.star_mul_self v.val

lemma final_projection (v : Link M e f) : IsStarProjection v.final := by
  constructor
  · change (v.val*star v.val)*(v.val*star v.val)=v.val*star v.val
    calc
      _=(v.val*star v.val*v.val)*star v.val := by noncomm_ring
      _=v.val*star v.val := by rw [v.triple]
  · exact IsSelfAdjoint.mul_star_self v.val

lemma mul_initial (v : Link M e f) : v.val*v.initial=v.val := by
  rw [initial,←mul_assoc,v.triple]

lemma final_mul (v : Link M e f) : v.final*v.val=v.val := v.triple

lemma norm_le_one (v : Link M e f) : ‖v.val‖≤1 := by
  have h := (v.initial_projection).norm_le v.initial
  change ‖star v.val*v.val‖≤1 at h
  rw [CStarRing.norm_star_mul_self] at h
  nlinarith [norm_nonneg v.val]

lemma mul_source (v : Link M e f) (he : IsStarProjection e) : v.val*e=v.val := by
  have h := (v.initial_projection.le_iff_mul_eq_left he).mp v.source_le
  calc
    _=(v.val*v.initial)*e := by rw [v.mul_initial]
    _=v.val := by rw [mul_assoc,h,v.mul_initial]

lemma target_mul (v : Link M e f) (hf : IsStarProjection f) : f*v.val=v.val := by
  have h := (v.final_projection.le_iff_mul_eq_right hf).mp v.target_le
  calc
    _=f*(v.final*v.val) := by rw [v.final_mul]
    _=v.val := by rw [←mul_assoc,h,v.final_mul]

instance : PartialOrder (Link M e f) where
  le v w := v.initial≤w.initial ∧ w.val*v.initial=v.val
  le_refl v := ⟨le_rfl,v.mul_initial⟩
  le_trans v w u hvw hwu := by
    refine ⟨hvw.1.trans hwu.1,?_⟩
    have h := (v.initial_projection.le_iff_mul_eq_right w.initial_projection).mp hvw.1
    calc
      _=u.val*(w.initial*v.initial) := by rw [h]
      _=v.val := by rw [←mul_assoc,hwu.2,hvw.2]
  le_antisymm v w hvw hwv := by
    apply ext
    have h := le_antisymm hvw.1 hwv.1
    calc
      v.val=w.val*v.initial := hvw.2.symm
      _=w.val := by rw [h,w.mul_initial]

lemma le_def (v w : Link M e f) : v≤w ↔ v.initial≤w.initial ∧ w.val*v.initial=v.val := Iff.rfl

end Link

end Kadison.PartialIsometryOrder

end

end
end

end OAI

-- PolarExtension
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace

namespace Kadison.Polar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma positive_kills_of_compression {D P : H →L[ℂ] H} (hD : 0≤D)
    (hP : IsSelfAdjoint P) (h : P*D*P=0) : D*P=0 := by
  have hs : star (CFC.sqrt D*P)*(CFC.sqrt D*P)=0 := by
    rw [star_mul,hP.star_eq,(CFC.sqrt_nonneg D).star_eq]
    calc
      _=P*(CFC.sqrt D*CFC.sqrt D)*P := by noncomm_ring
      _=0 := by rw [CFC.sqrt_mul_sqrt_self D hD,h]
  have hz := (CStarRing.star_mul_self_eq_zero_iff _).mp hs
  calc
    _=(CFC.sqrt D*CFC.sqrt D)*P := by rw [CFC.sqrt_mul_sqrt_self D hD]
    _=0 := by rw [mul_assoc,hz,mul_zero]

lemma abs_fixes_of_square_fixes {W P : H →L[ℂ] H}
    (h : (star W*W)*P=P) : CFC.abs W*P=P := by
  let A := CFC.abs W
  have hA : 0≤A := CFC.abs_nonneg W
  have hu : IsUnit (A+1) := (IsStrictlyPositive.nonneg_add hA isStrictlyPositive_one).isUnit
  have hsq : A*A=star W*W := CFC.abs_mul_abs W
  have he : (A+1)*(A*P-P)=0 := by
    calc
      _=(A*A)*P-P := by noncomm_ring
      _=0 := by rw [hsq,h,sub_self]
  have hz : A*P-P=0 := by
    exact hu.mul_left_cancel (by simpa using he : (A+1)*(A*P-P)=(A+1)*0)
  exact sub_eq_zero.mp hz

lemma partialIsometry_extends {W V : H →L[ℂ] H} (hW : ‖W‖≤1)
    (hV : V*star V*V=V) (hext : W*(star V*V)=V) :
    partialIsometry W*(star V*V)=V ∧ star V*V≤rightSupport W := by
  let P := star V*V
  have hP : IsStarProjection P := by
    constructor
    · change (star V*V)*(star V*V)=star V*V
      calc
        _=star V*(V*star V*V) := by noncomm_ring
        _=star V*V := by rw [hV]
    · exact IsSelfAdjoint.star_mul_self V
  have hwpos : 0≤1-star W*W := by
    apply sub_nonneg.mpr
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg W)).mp
    rw [CStarRing.norm_star_mul_self]
    nlinarith [norm_nonneg W]
  have hcomp : P*(1-star W*W)*P=0 := by
    have hextstar : P*star W=star V := by
      simpa only [star_mul,star_star] using congrArg star hext
    calc
      _=P*P-(P*star W)*(W*P) := by noncomm_ring
      _=0 := by rw [hP.isIdempotentElem.eq,hextstar,hext]; exact sub_self P
  have hz := positive_kills_of_compression hwpos hP.isSelfAdjoint hcomp
  have hsq : (star W*W)*P=P := by
    rw [sub_mul,one_mul,sub_eq_zero] at hz
    exact hz.symm
  have hAP : CFC.abs W*P=P := abs_fixes_of_square_fixes hsq
  constructor
  · change partialIsometry W*P=V
    calc
      _=partialIsometry W*(CFC.abs W*P) := by rw [hAP]
      _=V := by rw [←mul_assoc,factorization,hext]
  · apply (hP.le_iff_mul_eq_right (isProjection_rightSupport W)).mpr
    change rightSupport W*P=P
    calc
      _=rightSupport W*(CFC.abs W*P) := by rw [hAP]
      _=P := by rw [←mul_assoc,initial_mul_abs,hAP]

end Kadison.Polar

end

end
end

end OAI

-- PartialIsometryMaximal
namespace OAI

noncomputable section

section

noncomputable section

open Filter

open scoped ComplexOrder InnerProductSpace Topology

namespace Kadison.PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (M : VonNeumannAlgebra H) {e f : H →L[ℂ] H}

variable (he : IsStarProjection e) (hf : IsStarProjection f)

include he hf

theorem chain_has_upper (c : Set (Link M e f)) (hc : IsChain (·≤·) c) (hne : c.Nonempty) :
    BddAbove c := by
  let : Nonempty c := hne.to_subtype
  let : IsDirectedOrder c := hc.directedOn.isDirectedOrder
  let ω : Ultrafilter c := Ultrafilter.of atTop
  have hω : (ω : Filter c)≤atTop := Ultrafilter.of_le atTop
  obtain ⟨W,hnW,hlim⟩ := WeakOperatorLimit.exists_ultralimit ω (fun v : c => v.val.val)
    1 zero_le_one (fun v => v.val.norm_le_one)
  have hWM : W∈M := WeakOperatorLimit.mem_vonNeumann hlim M
    (Filter.Eventually.of_forall fun v => v.val.mem)
  have hWe : W*e=W := by
    have h := WeakOperatorLimit.intertwine hlim e 1 (Filter.Eventually.of_forall
      fun v => by simpa only [one_mul] using v.val.mul_source he)
    simpa only [one_mul] using h
  have hfW : f*W=W := by
    have h := WeakOperatorLimit.intertwine hlim 1 f (Filter.Eventually.of_forall
      fun v => by simpa only [mul_one] using (v.val.target_mul hf).symm)
    simpa only [mul_one] using h.symm
  let u : Link M e f :=
    { val := Polar.partialIsometry W
      mem := Polar.partialIsometry_mem_vonNeumann M hWM
      triple := Polar.partialIsometry_triple W
      source_le := by rw [Polar.partialIsometry_initial]; exact Polar.rightSupport_le W e he hWe
      target_le := Polar.leftSupport_le W f hf hfW }
  refine ⟨u,?_⟩
  intro v hv
  have hev : ∀ᶠ w : c in (ω : Filter c), v≤w.val :=
    (Filter.eventually_ge_atTop (⟨v,hv⟩ : c)).filter_mono hω
  have hWv : W*v.initial=v.val := WeakOperatorLimit.right_eq hlim v.initial v.val
    (hev.mono fun w hw => (Link.le_def v w.val).mp hw |>.2)
  have hExt := Polar.partialIsometry_extends hnW v.triple hWv
  apply (Link.le_def v u).mpr
  constructor
  · change v.initial ≤ star (Polar.partialIsometry W)*Polar.partialIsometry W
    rw [Polar.partialIsometry_initial]
    exact hExt.2
  · exact hExt.1

theorem exists_maximal : ∃ v : Link M e f, IsMax v := by
  let v0 : Link M e f :=
    { val := 0
      mem := M.zero_mem
      triple := by simp
      source_le := by simpa using he.nonneg
      target_le := by simpa using hf.nonneg }
  let : Nonempty (Link M e f) := ⟨v0⟩
  exact zorn_le_nonempty (fun c hc hn => chain_has_upper M he hf c hc hn)

end Kadison.PartialIsometryOrder

end

end
end

end OAI

-- FactorComparison
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace Topology

namespace Kadison.PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Link

variable {M : VonNeumannAlgebra H} {e f : H →L[ℂ] H}

lemma residual_source_projection (v : Link M e f) (he : IsStarProjection e) :
    IsStarProjection (e-v.initial) :=
  v.initial_projection.sub_of_mul_eq_left he
    ((v.initial_projection.le_iff_mul_eq_left he).mp v.source_le)

lemma residual_target_projection (v : Link M e f) (hf : IsStarProjection f) :
    IsStarProjection (f-v.final) :=
  v.final_projection.sub_of_mul_eq_left hf
    ((v.final_projection.le_iff_mul_eq_left hf).mp v.target_le)

lemma residual_mul_initial (v : Link M e f) (he : IsStarProjection e)
    (w : Link M (e-v.initial) (f-v.final)) : w.val*v.initial=0 := by
  have hep := (v.initial_projection.le_iff_mul_eq_right he).mp v.source_le
  calc
    _=(w.val*(e-v.initial))*v.initial := by
      rw [w.mul_source (v.residual_source_projection he)]
    _=0 := by rw [mul_assoc,sub_mul,hep,v.initial_projection.isIdempotentElem.eq,sub_self,mul_zero]

lemma final_mul_residual (v : Link M e f) (hf : IsStarProjection f)
    (w : Link M (e-v.initial) (f-v.final)) : v.final*w.val=0 := by
  have hqf := (v.final_projection.le_iff_mul_eq_left hf).mp v.target_le
  calc
    _=v.final*((f-v.final)*w.val) := by
      rw [w.target_mul (v.residual_target_projection hf)]
    _=0 := by rw [←mul_assoc,mul_sub,hqf,v.final_projection.isIdempotentElem.eq,sub_self,zero_mul]

lemma residual_cross (v : Link M e f) (he : IsStarProjection e) (hf : IsStarProjection f)
    (w : Link M (e-v.initial) (f-v.final)) :
    star v.val*w.val=0 ∧ v.val*star w.val=0 := by
  constructor
  · have hstar := congrArg star v.final_mul
    simp only [star_mul,v.final_projection.isSelfAdjoint.star_eq] at hstar
    calc
      _=(star v.val*v.final)*w.val := by rw [hstar]
      _=0 := by rw [mul_assoc,v.final_mul_residual hf w,mul_zero]
  · have hstar := congrArg star (v.residual_mul_initial he w)
    simp only [star_mul,v.initial_projection.isSelfAdjoint.star_eq,star_zero] at hstar
    calc
      _=(v.val*v.initial)*star w.val := by rw [v.mul_initial]
      _=0 := by rw [mul_assoc,hstar,mul_zero]

def extend (v : Link M e f) (he : IsStarProjection e) (hf : IsStarProjection f)
    (w : Link M (e-v.initial) (f-v.final)) : Link M e f := by
  have hvw := (v.residual_cross he hf w).1
  have hvw' := (v.residual_cross he hf w).2
  have hwv : star w.val*v.val=0 := by simpa only [star_mul,star_star,star_zero] using congrArg star hvw
  have hwv' : w.val*star v.val=0 := by simpa only [star_mul,star_star,star_zero] using congrArg star hvw'
  have hinit : star (v.val+w.val)*(v.val+w.val)=v.initial+w.initial := by
    simp only [star_add,add_mul,mul_add,hvw,hwv,add_zero,zero_add,initial]
  have hfinal : (v.val+w.val)*star (v.val+w.val)=v.final+w.final := by
    simp only [star_add,add_mul,mul_add,hvw',hwv',add_zero,zero_add,final]
  refine ⟨v.val+w.val,M.add_mem v.mem w.mem,?_,?_,?_⟩
  · rw [star_add]
    simp only [add_mul,mul_add,hvw',hwv',zero_add,add_zero]
    rw [v.triple,w.triple]
    have h1 : v.val*star v.val*w.val=0 := by rw [mul_assoc,hvw,mul_zero]
    have h2 : w.val*star w.val*v.val=0 := by rw [mul_assoc,hwv,mul_zero]
    rw [h1,h2,add_zero,zero_add]
  · rw [hinit]
    calc
      _ ≤ v.initial+(e-v.initial) := add_le_add_right w.source_le _
      _=e := by abel
  · rw [hfinal]
    calc
      _ ≤ v.final+(f-v.final) := add_le_add_right w.target_le _
      _=f := by abel

@[simp] lemma extend_val (v : Link M e f) (he : IsStarProjection e) (hf : IsStarProjection f)
    (w : Link M (e-v.initial) (f-v.final)) : (v.extend he hf w).val=v.val+w.val := rfl

lemma le_extend (v : Link M e f) (he : IsStarProjection e) (hf : IsStarProjection f)
    (w : Link M (e-v.initial) (f-v.final)) : v≤v.extend he hf w := by
  obtain ⟨hvw,_⟩ := v.residual_cross he hf w
  have hwv : star w.val*v.val=0 := by simpa only [star_mul,star_star,star_zero] using congrArg star hvw
  apply (le_def _ _).mpr
  constructor
  · change v.initial ≤ star (v.val+w.val)*(v.val+w.val)
    simp only [star_add,add_mul,mul_add,hvw,hwv,add_zero,zero_add]
    exact le_add_of_nonneg_right w.initial_projection.nonneg
  · change (v.val+w.val)*v.initial=v.val
    rw [add_mul,v.mul_initial,v.residual_mul_initial he w,add_zero]

end Link

theorem factor_comparison (M : VonNeumannAlgebra H) (hM : FactorCorner.IsFactor M)
    {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (he : IsStarProjection e) (hf : IsStarProjection f) :
    ∃ v : Link M e f, v.initial=e ∨ v.final=f := by
  obtain ⟨v,hv⟩ := exists_maximal M he hf
  refine ⟨v,?_⟩
  by_contra h
  have hresE : e-v.initial≠0 := fun hh => h (Or.inl (sub_eq_zero.mp hh).symm)
  have hresF : f-v.final≠0 := fun hh => h (Or.inr (sub_eq_zero.mp hh).symm)
  have hmemE : e-v.initial∈M := M.sub_mem heM (M.mul_mem (M.star_mem' v.mem) v.mem)
  have hmemF : f-v.final∈M := M.sub_mem hfM (M.mul_mem v.mem (M.star_mem' v.mem))
  obtain ⟨w,hwM,hwn,hwt,hwi,hwf⟩ := FactorCorner.exists_linking_partialIsometry M hM
    hmemE hmemF (v.residual_source_projection he) (v.residual_target_projection hf) hresE hresF
  let w' : Link M (e-v.initial) (f-v.final) := ⟨w,hwM,hwt,hwi,hwf⟩
  have hvu := v.le_extend he hf w'
  have heq : v.extend he hf w'=v := le_antisymm (hv hvu) hvu
  have hval := congrArg Link.val heq
  change v.val+w=v.val at hval
  exact hwn (add_left_cancel (hval.trans (add_zero v.val).symm))

end Kadison.PartialIsometryOrder

end

end
end

end OAI

-- FiniteFactorComparison
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace Topology

namespace Kadison.PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Link

variable {M : VonNeumannAlgebra H} {e f : H →L[ℂ] H}

lemma initial_mem (v : Link M e f) : v.initial∈M := M.mul_mem (M.star_mem' v.mem) v.mem

lemma final_mem (v : Link M e f) : v.final∈M := M.mul_mem v.mem (M.star_mem' v.mem)

lemma trace_initial_final (τ : M →ₚ[ℂ] ℂ) (hτ : ∀ a b : M, τ (a*b)=τ (b*a))
    (v : Link M e f) : τ ⟨v.initial,v.initial_mem⟩=τ ⟨v.final,v.final_mem⟩ :=
  hτ (star (⟨v.val,v.mem⟩ : M)) ⟨v.val,v.mem⟩

end Link

lemma faithful_projection (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
    (hfaith : ∀ a : M, τ (star a*a)=0 → a=0)
    {p : H →L[ℂ] H} (hpM : p∈M) (hp : IsStarProjection p)
    (hz : τ ⟨p,hpM⟩=0) : p=0 := by
  have hsq : star (⟨p,hpM⟩ : M)*⟨p,hpM⟩=⟨p,hpM⟩ := by
    apply Subtype.ext
    change star p*p=p
    rw [hp.isSelfAdjoint.star_eq,hp.isIdempotentElem.eq]
  have hzero := hfaith ⟨p,hpM⟩ (by rw [hsq]; exact hz)
  exact congrArg Subtype.val hzero

theorem finite_factor_comparison (M : VonNeumannAlgebra H) (hM : FactorCorner.IsFactor M)
    (τ : M →ₚ[ℂ] ℂ) (hτ : ∀ a b : M, τ (a*b)=τ (b*a))
    (hfaith : ∀ a : M, τ (star a*a)=0 → a=0)
    {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (hle : τ ⟨e,heM⟩≤τ ⟨f,hfM⟩) :
    ∃ v : Link M e f, v.initial=e := by
  obtain ⟨v,hv⟩ := factor_comparison M hM heM hfM he hf
  refine ⟨v,?_⟩
  rcases hv with hv|hv
  · exact hv
  · have htf : (⟨v.final,v.final_mem⟩ : M)=⟨f,hfM⟩ := Subtype.ext hv
    have hti : τ ⟨v.initial,v.initial_mem⟩=τ ⟨f,hfM⟩ := by
      rw [v.trace_initial_final τ hτ,htf]
    have hmem : e-v.initial∈M := M.sub_mem heM v.initial_mem
    have hnonneg : 0≤τ ⟨e-v.initial,hmem⟩ := τ.map_nonneg
      (show (0 : M)≤⟨e-v.initial,hmem⟩ from sub_nonneg.mpr v.source_le)
    have hzero : τ ⟨e-v.initial,hmem⟩=0 := by
      apply le_antisymm ?_ hnonneg
      change τ ((⟨e,heM⟩ : M)-⟨v.initial,v.initial_mem⟩)≤0
      rw [map_sub,hti]
      exact sub_nonpos.mpr hle
    exact (sub_eq_zero.mp (faithful_projection M τ hfaith hmem
      (v.residual_source_projection he) hzero)).symm

theorem finite_factor_equivalence (M : VonNeumannAlgebra H) (hM : FactorCorner.IsFactor M)
    (τ : M →ₚ[ℂ] ℂ) (hτ : ∀ a b : M, τ (a*b)=τ (b*a))
    (hfaith : ∀ a : M, τ (star a*a)=0 → a=0)
    {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (heq : τ ⟨e,heM⟩=τ ⟨f,hfM⟩) :
    ∃ v∈M, star v*v=e ∧ v*star v=f := by
  obtain ⟨v,hvi⟩ := finite_factor_comparison M hM τ hτ hfaith heM hfM he hf heq.le
  have hti : τ ⟨v.initial,v.initial_mem⟩=τ ⟨e,heM⟩ :=
    congrArg τ (Subtype.ext hvi)
  have htf : τ ⟨v.final,v.final_mem⟩=τ ⟨f,hfM⟩ :=
    (v.trace_initial_final τ hτ).symm.trans (hti.trans heq)
  have hmem : f-v.final∈M := M.sub_mem hfM v.final_mem
  have hzero : τ ⟨f-v.final,hmem⟩=0 := by
    change τ ((⟨f,hfM⟩ : M)-⟨v.final,v.final_mem⟩)=0
    rw [map_sub,htf,sub_self]
  have hvf := (sub_eq_zero.mp (faithful_projection M τ hfaith hmem
    (v.residual_target_projection hf) hzero)).symm
  exact ⟨v.val,v.mem,hvi,hvf⟩

end Kadison.PartialIsometryOrder

end

end
end

end OAI

-- MatrixUnits
namespace OAI

noncomputable section

section

noncomputable section

open scoped BigOperators

namespace Kadison.MatrixUnits

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [StarRing A]
  [Algebra ℂ A] [StarModule ℂ A]

def representation (e : ι → ι → A)
    (hmul : ∀ i j k l, e i j * e k l = if j=k then e i l else 0)
    (hstar : ∀ i j, star (e i j)=e j i)
    (hone : ∑ i,e i i=1) : Matrix ι ι ℂ →⋆ₐ[ℂ] A where
  toFun x := ∑ i,∑ j,x i j • e i j
  map_zero' := by simp
  map_one' := by simpa [Matrix.one_apply] using hone
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_mul' x y := by
    simp only [Matrix.mul_apply,Finset.sum_smul,Finset.sum_mul,Finset.mul_sum,
      smul_mul_smul_comm,hmul,smul_ite,smul_zero]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2
      ext j
      rw [Finset.sum_comm]
    exact Finset.sum_comm
  commutes' c := by
    change (∑ i,∑ j,(algebraMap ℂ (Matrix ι ι ℂ) c) i j • e i j)=_
    simp [Matrix.algebraMap_matrix_apply,←Finset.smul_sum,hone,Algebra.algebraMap_eq_smul_one]
  map_star' x := by
    simp only [Matrix.star_apply,star_sum,star_smul,hstar]
    exact Finset.sum_comm

@[simp] lemma representation_apply (e : ι → ι → A) (hmul) (hstar) (hone)
    (x : Matrix ι ι ℂ) : representation e hmul hstar hone x=∑ i,∑ j,x i j • e i j := rfl

omit [Fintype ι] [Algebra ℂ A] [StarModule ℂ A] in
lemma partialIsometry_cross (q : A) (p v : ι → A)
    (hsource : ∀ i, star (v i)*v i=q)
    (htarget : ∀ i, p i*v i=v i)
    (hself : ∀ i, star (p i)=p i)
    (horth : ∀ i j, i≠j → p i*p j=0) (i j : ι) :
    star (v i)*v j=if i=j then q else 0 := by
  split_ifs with h
  · subst j
    exact hsource i
  · have hleft : star (v i)*p i=star (v i) := by
      simpa only [star_mul,hself] using congrArg star (htarget i)
    calc
      _=(star (v i)*p i)*(p j*v j) := by rw [hleft,htarget]
      _=star (v i)*(p i*p j)*v j := by noncomm_ring
      _=0 := by rw [horth i j h,mul_zero,zero_mul]

def ofPartialIsometries (q : A) (p v : ι → A)
    (hsource : ∀ i, star (v i)*v i=q)
    (hfinal : ∀ i, v i*star (v i)=p i)
    (hfix : ∀ i, v i*q=v i)
    (htarget : ∀ i, p i*v i=v i)
    (hself : ∀ i, star (p i)=p i)
    (horth : ∀ i j, i≠j → p i*p j=0)
    (hone : ∑ i,p i=1) : Matrix ι ι ℂ →⋆ₐ[ℂ] A :=
  representation (fun i j => v i*star (v j)) (by
    intro i j k l
    calc
      _=v i*(star (v j)*v k)*star (v l) := by noncomm_ring
      _=if j=k then v i*star (v l) else 0 := by
        rw [partialIsometry_cross q p v hsource htarget hself horth]
        split_ifs
        · rw [hfix]
        · rw [mul_zero,zero_mul])
    (by intro i j; simp only [star_mul,star_star])
    (by simpa only [hfinal] using hone)

@[simp] lemma ofPartialIsometries_single (q : A) (p v : ι → A)
    (hsource) (hfinal) (hfix) (htarget) (hself) (horth) (hone)
    (i j : ι) :
    ofPartialIsometries q p v hsource hfinal hfix htarget hself horth hone
      (Matrix.single i j (1:ℂ))=v i*star (v j) := by
  classical
  simp [ofPartialIsometries,representation,Matrix.single_apply,ite_and]

end Kadison.MatrixUnits

end

end
end

end OAI

-- FiniteFactorMatrices
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace Topology BigOperators

namespace Kadison.PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem finite_factor_equivalence_link (M : VonNeumannAlgebra H) (hM : FactorCorner.IsFactor M)
    (τ : M →ₚ[ℂ] ℂ) (hτ : ∀ a b : M, τ (a*b)=τ (b*a))
    (hfaith : ∀ a : M, τ (star a*a)=0 → a=0)
    {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (heq : τ ⟨e,heM⟩=τ ⟨f,hfM⟩) :
    ∃ v : Link M e f, v.initial=e ∧ v.final=f := by
  obtain ⟨v,hvi⟩ := finite_factor_comparison M hM τ hτ hfaith heM hfM he hf heq.le
  have hti : τ ⟨v.initial,v.initial_mem⟩=τ ⟨e,heM⟩ := congrArg τ (Subtype.ext hvi)
  have htf : τ ⟨v.final,v.final_mem⟩=τ ⟨f,hfM⟩ :=
    (v.trace_initial_final τ hτ).symm.trans (hti.trans heq)
  have hmem : f-v.final∈M := M.sub_mem hfM v.final_mem
  have hzero : τ ⟨f-v.final,hmem⟩=0 := by
    change τ ((⟨f,hfM⟩ : M)-⟨v.final,v.final_mem⟩)=0
    rw [map_sub,htf,sub_self]
  have hvf := (sub_eq_zero.mp (faithful_projection M τ hfaith hmem
    (v.residual_target_projection hf) hzero)).symm
  exact ⟨v,hvi,hvf⟩

end Kadison.PartialIsometryOrder

namespace Kadison.FiniteFactorMatrices

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem partition_representation (M : VonNeumannAlgebra H) (hM : FactorCorner.IsFactor M)
    (τ : M →ₚ[ℂ] ℂ) (hτ : ∀ a b : M, τ (a*b)=τ (b*a))
    (hfaith : ∀ a : M, τ (star a*a)=0 → a=0)
    (p : I→M) (hp : ∀ i, IsStarProjection (p i))
    (heq : ∀ i j, τ (p i)=τ (p j))
    (horth : ∀ i j, i≠j → p i*p j=0) (hone : ∑ i,p i=1) :
    ∃ φ : Matrix I I ℂ →⋆ₐ[ℂ] M,
      ∀ i, φ (Matrix.single i i (1:ℂ))=p i := by
  let i₀ : I := Classical.choice inferInstance
  have hv : ∀ i, ∃ v : PartialIsometryOrder.Link M (p i₀) (p i),
      v.initial=p i₀ ∧ v.final=p i := by
    intro i
    exact PartialIsometryOrder.finite_factor_equivalence_link M hM τ hτ hfaith
      (p i₀).property (p i).property
      ((hp i₀).map M.toStarSubalgebra.subtype) ((hp i).map M.toStarSubalgebra.subtype)
      (heq i₀ i)
  choose v hvi hvf using hv
  let u : I→M := fun i => ⟨(v i).val,(v i).mem⟩
  have hsource : ∀ i, star (u i)*u i=p i₀ := fun i => Subtype.ext (hvi i)
  have hfinal : ∀ i, u i*star (u i)=p i := fun i => Subtype.ext (hvf i)
  have hfix : ∀ i, u i*p i₀=u i := by
    intro i
    apply Subtype.ext
    change (v i).val*(p i₀ : H →L[ℂ] H)=(v i).val
    simpa only [hvi i] using (v i).mul_initial
  have htarget : ∀ i, p i*u i=u i := by
    intro i
    apply Subtype.ext
    change (p i : H →L[ℂ] H)*(v i).val=(v i).val
    simpa only [hvf i] using (v i).final_mul
  refine ⟨MatrixUnits.ofPartialIsometries (p i₀) p u hsource hfinal hfix htarget
    (fun i => (hp i).isSelfAdjoint.star_eq) horth hone,?_⟩
  intro i
  rw [MatrixUnits.ofPartialIsometries_single,hfinal]

theorem exists_matrix_embedding (M : VonNeumannAlgebra H) (hM : FactorCorner.IsFactor M)
    (τ : M →ₚ[ℂ] ℂ) (hτ : ∀ a b : M, τ (a*b)=τ (b*a))
    (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M, τ (star a*a)=0 → a=0)
    (hone : τ 1=1) (hdiffuse : DiffuseProjection.HasNoMinimalProjections M)
    (n : ℕ) (hn : 0<n) :
    ∃ φ : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] M, Function.Injective φ := by
  have hnR : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have htr : (τ 1).re=(n:ℝ)*(1/(n:ℝ)) := by rw [hone,Complex.one_re]; field_simp
  obtain ⟨p,hp,horth,hpsum⟩ := NormalGNS.exists_projection_partition M τ hτ hnormal hfaith
    hdiffuse n 1 (IsStarProjection.one _) (by positivity : 0≤1/(n:ℝ)) htr
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have heq : ∀ i j, τ (p i)=τ (p j) := by
    intro i j
    apply Complex.ext
    · rw [(hp i).2.2,(hp j).2.2]
    · exact (τ.map_nonneg (hp i).1.nonneg).2.symm.trans (τ.map_nonneg (hp j).1.nonneg).2
  obtain ⟨φ,_⟩ := partition_representation M hM τ hτ hfaith p (fun i => (hp i).1)
    heq horth hpsum
  have hneq : (0:M)≠1 := by
    intro h
    have hbad := congrArg τ h
    rw [map_zero,hone] at hbad
    exact zero_ne_one hbad
  let : Nontrivial M := ⟨⟨0,1,hneq⟩⟩
  exact ⟨φ,φ.toAlgHom.toRingHom.injective⟩

end Kadison.FiniteFactorMatrices

end

end
end

end OAI

-- ProjectionPartition
namespace OAI

noncomputable section

section

noncomputable section

open scoped BigOperators

namespace Kadison.SpectralPartition

variable {R : Type*} [Ring R] [StarRing R]

omit [StarRing R] in
lemma swap_middle (a b c d : R) (hc : Commute b c) :
    (a*b)*(c*d)=(a*c)*(b*d) := by
  calc
    (a*b)*(c*d)=a*((b*c)*d) := by simp only [mul_assoc]
    _=a*((c*b)*d) := by rw [hc.eq]
    _=(a*c)*(b*d) := by simp only [mul_assoc]

def splitPiece (p : R) (b : Bool) : R := if b then p else 1-p

lemma splitPiece_projection {p : R} (hp : IsStarProjection p) (b : Bool) :
    IsStarProjection (splitPiece p b) := by
  cases b
  · exact hp.one_sub
  · exact hp

omit [StarRing R] in
lemma splitPiece_commute {p a : R} (h : Commute a p) (b : Bool) :
    Commute a (splitPiece p b) := by
  cases b
  · exact (Commute.one_right a).sub_right h
  · exact h

lemma splitPiece_orthogonal {p : R} (hp : IsStarProjection p) {b c : Bool} (h : b≠c) :
    splitPiece p b*splitPiece p c=0 := by
  cases b <;> cases c <;> simp_all [splitPiece,mul_sub,sub_mul,hp.isIdempotentElem.eq]

omit [StarRing R] in
lemma splitPiece_sum (p : R) : (∑ b : Bool,splitPiece p b)=1 := by
  simp [splitPiece]

theorem exists_partition (n : ℕ) (p : Fin n → R)
    (hp : ∀ i,IsStarProjection (p i)) (hc : ∀ i j,Commute (p i) (p j)) :
    ∃ (J : Type) (_ : Fintype J) (e : J → R),
      (∀ j,IsStarProjection (e j)) ∧
      (∀ j k,j≠k → e j*e k=0) ∧
      (∑ j,e j)=1 ∧
      (∀ i,∃ χ : J → Bool,p i=∑ j,if χ j then e j else 0) ∧
      (∀ a : R,(∀ i,Commute a (p i)) → ∀ j,Commute a (e j)) := by
  classical
  induction n with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => 1,fun _ => IsStarProjection.one R,?_,?_,?_,?_⟩
    · intro j k h; exact (h (Subsingleton.elim _ _)).elim
    · simp
    · intro i; exact Fin.elim0 i
    · intro a h j; exact Commute.one_right a
  | succ n ih =>
    obtain ⟨J,hJ,e,he,ho,hs,hr,ha⟩ := ih (fun i => p i.succ)
      (fun i => hp i.succ) (fun i j => hc i.succ j.succ)
    let : Fintype J := hJ
    have hpe (j : J) : Commute (p 0) (e j) := ha (p 0) (fun i => hc 0 i.succ) j
    let f : Bool × J → R := fun j => splitPiece (p 0) j.1*e j.2
    refine ⟨Bool×J,inferInstance,f,?_,?_,?_,?_,?_⟩
    · intro j
      exact (splitPiece_projection (hp 0) j.1).mul (he j.2)
        (splitPiece_commute (hpe j.2).symm j.1).symm
    · rintro ⟨b,j⟩ ⟨c,k⟩ h
      change (splitPiece (p 0) b*e j)*(splitPiece (p 0) c*e k)=0
      rw [swap_middle _ _ _ _ (splitPiece_commute (hpe j).symm c)]
      by_cases hj : j=k
      · have hbc : b≠c := fun hb => h (Prod.ext hb hj)
        rw [splitPiece_orthogonal (hp 0) hbc,zero_mul]
      · rw [ho j k hj,mul_zero]
    · change (∑ j : Bool×J,splitPiece (p 0) j.1*e j.2)=1
      rw [Fintype.sum_prod_type]
      simp only [←Finset.mul_sum,hs,mul_one]
      exact splitPiece_sum _
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · refine ⟨fun j => j.1,?_⟩
        change p 0=∑ j : Bool×J,if j.1 then splitPiece (p 0) j.1*e j.2 else 0
        rw [Fintype.sum_prod_type,Fintype.sum_bool]
        simp only [Bool.false_eq_true,↓reduceIte,Finset.sum_const_zero,add_zero,splitPiece]
        rw [←Finset.mul_sum,hs,mul_one]
      · obtain ⟨χ,hχ⟩ := hr i
        refine ⟨fun j => χ j.2,?_⟩
        change p i.succ=∑ j : Bool×J,if χ j.2 then splitPiece (p 0) j.1*e j.2 else 0
        rw [Fintype.sum_prod_type,Fintype.sum_bool]
        simp only [splitPiece,↓reduceIte]
        rw [←Finset.sum_add_distrib,hχ]
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hh : χ j=true
        · simp only [hh,Bool.false_eq_true,↓reduceIte,←add_mul]
          have hz : p 0+(1-p 0)=1 := by abel
          rw [hz,one_mul]
        · simp [hh]
    · intro a h j
      exact (splitPiece_commute (h 0) j.1).mul_right
        (ha a (fun i => h i.succ) j.2)

end Kadison.SpectralPartition

end

end
end

end OAI

-- ProjectionWeighted
namespace OAI

noncomputable section

section

noncomputable section

open scoped BigOperators

namespace Kadison.SpectralPartition

variable {R : Type*} [Ring R] [StarRing R] [Module ℝ R]

theorem exists_weighted_partition (n : ℕ) (p : Fin n → R) (c : Fin n → ℝ)
    (hp : ∀ i,IsStarProjection (p i)) (hc : ∀ i j,Commute (p i) (p j)) :
    ∃ (J : Type) (_ : Fintype J) (e : J → R) (d : J → ℝ),
      (∀ j,IsStarProjection (e j)) ∧
      (∀ j k,j≠k → e j*e k=0) ∧ (∑ j,e j)=1 ∧
      (∑ i,c i • p i)=∑ j,d j • e j ∧
      (∀ a : R,(∀ i,Commute a (p i)) → ∀ j,Commute a (e j)) := by
  classical
  obtain ⟨J,hJ,e,he,ho,hs,hr,ha⟩ := exists_partition n p hp hc
  let : Fintype J := hJ
  choose χ hχ using hr
  refine ⟨J,hJ,e,(fun j => ∑ i,if χ i j then c i else 0),he,ho,hs,?_,ha⟩
  calc
    (∑ i,c i • p i)=∑ i,∑ j,if χ i j then c i • e j else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hχ i,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hh : χ i j=true <;> simp [hh]
    _=∑ j,∑ i,if χ i j then c i • e j else 0 := Finset.sum_comm
    _=∑ j,(∑ i,if χ i j then c i else 0) • e j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hh : χ i j=true <;> simp [hh]

end Kadison.SpectralPartition

end

end
end

end OAI

-- SpectralCutoff
namespace OAI

noncomputable section

section

noncomputable section

open scoped InnerProductSpace ComplexOrder Topology

namespace Kadison.Polar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma partialIsometry_of_nonneg {T : H →L[ℂ] H} (hT : 0≤T) :
    partialIsometry T=rightSupport T := by
  have h : ∀ x : initial T, initialMap T x=(x : H) := by
    intro x
    refine (absToInitial_dense T).induction_on x
      (isClosed_eq (initialMap T).continuous continuous_subtype_val) ?_
    intro y
    rw [initialMap_abs]
    change T y=CFC.abs T y
    rw [CFC.abs_of_nonneg T hT]
  ext x
  exact h ((initial T).orthogonalProjectionOnto x)

lemma mul_rightSupport_eq_zero_of_nonneg {T B : H →L[ℂ] H} (hT : 0≤T)
    (hBT : B*T=0) : B*rightSupport T=0 := by
  have h : ∀ x : initial T, B x=0 := by
    intro x
    refine (absToInitial_dense T).induction_on x
      (isClosed_eq (B.continuous.comp continuous_subtype_val) continuous_const) ?_
    intro y
    change B (CFC.abs T y)=0
    rw [CFC.abs_of_nonneg T hT]
    exact congrArg (fun R : H →L[ℂ] H => R y) hBT
  ext x
  exact h ((initial T).orthogonalProjectionOnto x)

lemma rightSupport_mul_eq_zero_of_nonneg {T B : H →L[ℂ] H} (hT : 0≤T)
    (hTB : T*B=0) : rightSupport T*B=0 := by
  have hs : star B*T=0 := by
    simpa only [star_mul,(IsSelfAdjoint.of_nonneg hT).star_eq,star_zero] using congrArg star hTB
  simpa only [star_mul,star_star,(isProjection_rightSupport T).isSelfAdjoint.star_eq,star_zero] using
    congrArg star (mul_rightSupport_eq_zero_of_nonneg hT hs)

lemma posPart_mem (M : VonNeumannAlgebra H) {T : H →L[ℂ] H} (hT : T∈M) : T⁺∈M := by
  change T⁺∈M.carrier
  rw [←M.centralizer_centralizer']
  intro B hB
  exact ((show Commute T B from hB T hT).cfcₙ_real (·⁺)).eq.symm

def halfCut (T : H →L[ℂ] H) : H →L[ℂ] H :=
  rightSupport (T+T-(1 : H →L[ℂ] H))⁺

lemma isProjection_halfCut (T : H →L[ℂ] H) : IsStarProjection (halfCut T) :=
  isProjection_rightSupport _

lemma halfCut_mem (M : VonNeumannAlgebra H) {T : H →L[ℂ] H} (hT : T∈M) : halfCut T∈M := by
  apply rightSupport_mem M
  apply posPart_mem M
  exact M.toStarSubalgebra.sub_mem (M.add_mem hT hT) M.one_mem

lemma halfCut_mul_shift {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    halfCut T*(T+T-(1 : H →L[ℂ] H))=(T+T-(1 : H →L[ℂ] H))⁺ := by
  let b := T+T-(1 : H →L[ℂ] H)
  have hb : IsSelfAdjoint b := (hT.add hT).sub (IsSelfAdjoint.one _)
  change rightSupport b⁺*b=b⁺
  have hp : rightSupport b⁺*b⁺=b⁺ := by
    simpa only [CFC.abs_of_nonneg _ (CFC.posPart_nonneg b)] using initial_mul_abs b⁺
  have hn : rightSupport b⁺*b⁻=0 :=
    rightSupport_mul_eq_zero_of_nonneg (CFC.posPart_nonneg b) (CFC.posPart_mul_negPart b)
  nth_rw 2 [←CFC.posPart_sub_negPart b hb]
  rw [mul_sub,hp,hn,sub_zero]

lemma halfCut_commute {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) : Commute (halfCut T) T := by
  let b := T+T-(1 : H →L[ℂ] H)
  have hb : Commute b T := ((Commute.refl T).add_left (Commute.refl T)).sub_left (Commute.one_left T)
  have hbp : Commute b⁺ T := hb.cfcₙ_real (·⁺)
  have hs : Commute b⁺ (star T) := by rwa [hT.star_eq]
  change Commute (rightSupport b⁺) T
  simpa only [partialIsometry_of_nonneg (CFC.posPart_nonneg b)] using partialIsometry_commutes b⁺ T hbp hs

lemma halfCut_rounding {T : H →L[ℂ] H} (hT : 0≤T) (hT1 : T≤1) :
    star (halfCut T-T)*(halfCut T-T)≤T-T*T := by
  let b := T+T-(1 : H →L[ℂ] H)
  let q := halfCut T
  have hb : IsSelfAdjoint b := ((IsSelfAdjoint.of_nonneg hT).add (IsSelfAdjoint.of_nonneg hT)).sub (IsSelfAdjoint.one _)
  have hc : Commute b T := ((Commute.refl T).add_left (Commute.refl T)).sub_left (Commute.one_left T)
  have hp : Commute b⁺ T := hc.cfcₙ_real (·⁺)
  have hn : Commute b⁻ T := hc.cfcₙ_real (·⁻)
  have hpos : 0≤(1-T)*b⁺+T*b⁻ := add_nonneg
    (Commute.mul_nonneg (sub_nonneg.mpr hT1) (CFC.posPart_nonneg b)
      ((Commute.one_left b⁺).sub_left hp.symm))
    (Commute.mul_nonneg hT (CFC.negPart_nonneg b) hn.symm)
  have hqb : q*b=b⁺ := halfCut_mul_shift (IsSelfAdjoint.of_nonneg hT)
  have hq : q*q=q := (isProjection_halfCut T).isIdempotentElem.eq
  have hcq : q*T=T*q := (halfCut_commute (IsSelfAdjoint.of_nonneg hT)).eq
  have hnb : b⁻=q*b-b := by
    rw [hqb]
    calc
      b⁻=b⁺-(b⁺-b⁻) := by abel
      _=b⁺-b := by rw [CFC.posPart_sub_negPart b hb]
  have he : T-T*T-(q-T)*(q-T)=(1-T)*b⁺+T*b⁻ := by
    rw [hnb,←hqb]
    dsimp only [b]
    noncomm_ring [hq,hcq]
  rw [star_sub,(isProjection_halfCut T).isSelfAdjoint.star_eq,(IsSelfAdjoint.of_nonneg hT).star_eq]
  exact sub_nonneg.mp (he.symm ▸ hpos)

end Kadison.Polar

end

end
end

end OAI

-- DyadicSpectral
namespace OAI

noncomputable section

section

noncomputable section

open scoped InnerProductSpace ComplexOrder Topology BigOperators

namespace Kadison.Polar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def binaryRemainder (T : H →L[ℂ] H) : H →L[ℂ] H := T+T-halfCut T

lemma binaryRemainder_nonneg {T : H →L[ℂ] H} (hT : 0≤T) : 0≤binaryRemainder T := by
  let p := halfCut T
  have hp := isProjection_halfCut T
  have hc := halfCut_commute (IsSelfAdjoint.of_nonneg hT)
  have he : binaryRemainder T=(T+T-1)⁺+(1-p)*(T+T) := by
    rw [←halfCut_mul_shift (IsSelfAdjoint.of_nonneg hT)]
    change T+T-p=p*(T+T-1)+(1-p)*(T+T)
    noncomm_ring
  rw [he]
  exact add_nonneg (CFC.posPart_nonneg _) (Commute.mul_nonneg
    (sub_nonneg.mpr hp.le_one) (add_nonneg hT hT)
    (((Commute.one_left T).sub_left hc).add_right ((Commute.one_left T).sub_left hc)))

lemma binaryRemainder_le_one {T : H →L[ℂ] H} (hT : 0≤T) (hT1 : T≤1) :
    binaryRemainder T≤1 := by
  let b := T+T-1
  let p := halfCut T
  have hb : IsSelfAdjoint b := ((IsSelfAdjoint.of_nonneg hT).add
    (IsSelfAdjoint.of_nonneg hT)).sub (IsSelfAdjoint.one _)
  have hp := isProjection_halfCut T
  have hc := halfCut_commute (IsSelfAdjoint.of_nonneg hT)
  have hnb : b⁻=p*b-b := by
    rw [show p*b=b⁺ from halfCut_mul_shift (IsSelfAdjoint.of_nonneg hT)]
    calc
      b⁻=b⁺-(b⁺-b⁻) := by abel
      _=b⁺-b := by rw [CFC.posPart_sub_negPart b hb]
  have he : 1-binaryRemainder T=p*((1-T)+(1-T))+b⁻ := by
    rw [hnb]
    change 1-(T+T-p)=p*((1-T)+(1-T))+(p*(T+T-1)-(T+T-1))
    noncomm_ring
  apply sub_nonneg.mp
  rw [he]
  exact add_nonneg (Commute.mul_nonneg hp.nonneg (add_nonneg (sub_nonneg.mpr hT1)
    (sub_nonneg.mpr hT1)) ((Commute.one_right p).sub_right hc |>.add_right
      ((Commute.one_right p).sub_right hc))) (CFC.negPart_nonneg b)

lemma halfCut_commutes {T A : H →L[ℂ] H} (hTA : Commute T A) (hTAstar : Commute T (star A)) :
    Commute (halfCut T) A := by
  let b := T+T-1
  have hb : Commute b A := (hTA.add_left hTA).sub_left (Commute.one_left A)
  have hbs : Commute b (star A) := (hTAstar.add_left hTAstar).sub_left (Commute.one_left (star A))
  change Commute (rightSupport b⁺) A
  simpa only [partialIsometry_of_nonneg (CFC.posPart_nonneg b)] using
    partialIsometry_commutes b⁺ A (hb.cfcₙ_real (·⁺)) (hbs.cfcₙ_real (·⁺))

def dyadicRemainder (T : H →L[ℂ] H) : ℕ → H →L[ℂ] H
  | 0 => T
  | n+1 => binaryRemainder (dyadicRemainder T n)

lemma dyadicRemainder_bounds {T : H →L[ℂ] H} (hT : 0≤T) (hT1 : T≤1) (n : ℕ) :
    0≤dyadicRemainder T n ∧ dyadicRemainder T n≤1 := by
  induction n with
  | zero => exact ⟨hT,hT1⟩
  | succ n ih => exact ⟨binaryRemainder_nonneg ih.1,binaryRemainder_le_one ih.1 ih.2⟩

lemma dyadicRemainder_mem (M : VonNeumannAlgebra H) {T : H →L[ℂ] H} (hT : T∈M) (n : ℕ) :
    dyadicRemainder T n∈M := by
  induction n with
  | zero => exact hT
  | succ n ih => exact M.toStarSubalgebra.sub_mem (M.add_mem ih ih) (halfCut_mem M ih)

def dyadicStep (T : H →L[ℂ] H) (n : ℕ) : H →L[ℂ] H :=
  ∑ i∈Finset.range n, ((2:ℝ)⁻¹^(i+1)) • halfCut (dyadicRemainder T i)

lemma dyadicStep_remainder (T : H →L[ℂ] H) (n : ℕ) :
    T-dyadicStep T n=((2:ℝ)⁻¹^n) • dyadicRemainder T n := by
  induction n with
  | zero => simp [dyadicStep,dyadicRemainder]
  | succ n ih =>
    rw [dyadicStep,Finset.sum_range_succ]
    rw [←dyadicStep]
    change T-(dyadicStep T n+_)=_
    rw [sub_add_eq_sub_sub,ih]
    simp only [dyadicRemainder,binaryRemainder,smul_sub,smul_add,pow_succ]
    module

lemma dyadicStep_norm_error {T : H →L[ℂ] H} (hT : 0≤T) (hT1 : T≤1) (n : ℕ) :
    ‖T-dyadicStep T n‖≤(2:ℝ)⁻¹^n := by
  rw [dyadicStep_remainder,norm_smul,Real.norm_of_nonneg (by positivity)]
  have hb := dyadicRemainder_bounds hT hT1 n
  exact mul_le_of_le_one_right (by positivity) ((CStarAlgebra.norm_le_one_iff_of_nonneg _ hb.1).mpr hb.2)

lemma dyadicRemainder_commutes {T A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hTA : Commute T A) (n : ℕ) : Commute (dyadicRemainder T n) A := by
  induction n with
  | zero => exact hTA
  | succ n ih =>
    exact (ih.add_left ih).sub_left (halfCut_commutes ih (by simpa only [hA.star_eq] using ih))

lemma dyadicCut_commutes_original {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (n : ℕ) :
    Commute (halfCut (dyadicRemainder T n)) T := by
  have hc := dyadicRemainder_commutes hT (Commute.refl T) n
  exact halfCut_commutes hc (by simpa only [hT.star_eq] using hc)

lemma dyadicCuts_commute {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (n m : ℕ) :
    Commute (halfCut (dyadicRemainder T n)) (halfCut (dyadicRemainder T m)) := by
  have hp : IsSelfAdjoint (halfCut (dyadicRemainder T m)) :=
    (isProjection_halfCut _).isSelfAdjoint
  have hc := dyadicRemainder_commutes hp (dyadicCut_commutes_original hT m).symm n
  exact halfCut_commutes hc (by simpa only [hp.star_eq] using hc)

theorem exists_positive_spectral_sum (M : VonNeumannAlgebra H)
    {T : H →L[ℂ] H} (hTM : T∈M) (hT : 0≤T) (hT1 : T≤1) {ε : ℝ} (hε : 0<ε) :
    ∃ n : ℕ, ∃ p : Fin n → H →L[ℂ] H, ∃ c : Fin n → ℝ,
      (∀ i,p i∈M ∧ IsStarProjection (p i)) ∧
      (∀ i j,Commute (p i) (p j)) ∧ ‖T-∑ i,c i • p i‖<ε := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2:ℝ)⁻¹<1)
  refine ⟨n,fun i => halfCut (dyadicRemainder T i.val),fun i => (2:ℝ)⁻¹^(i.val+1),
    fun i => ⟨halfCut_mem M (dyadicRemainder_mem M hTM i.val),isProjection_halfCut _⟩,
    fun i j => dyadicCuts_commute (IsSelfAdjoint.of_nonneg hT) i.val j.val,?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    (2:ℝ)⁻¹^(i+1) • halfCut (dyadicRemainder T i))]
  exact (dyadicStep_norm_error hT hT1 n).trans_lt hn

end Kadison.Polar

end

end
end

end OAI

-- SelfAdjointSpectral
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder BigOperators

namespace Kadison.Polar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma normalized_positive_general {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {T : A} (hT : IsSelfAdjoint T) :
    0≤(2*‖T‖+1)⁻¹ • (T+‖T‖ • (1 : A)) ∧
    (2*‖T‖+1)⁻¹ • (T+‖T‖ • (1 : A))≤1 := by
  have hn : 0<2*‖T‖+1 := by positivity
  have hlo : -(‖T‖ • (1 : A))≤T := by
    simpa only [Algebra.algebraMap_eq_smul_one] using hT.neg_algebraMap_norm_le_self
  have hhi : T≤‖T‖ • (1 : A) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using hT.le_algebraMap_norm_self
  have hpos : 0≤T+‖T‖ • (1 : A) := by
    simpa only [neg_add_cancel] using _root_.add_le_add_left hlo (‖T‖ • (1 : A))
  refine ⟨smul_nonneg (inv_nonneg.mpr hn.le) hpos,?_⟩
  have hbound : T+‖T‖ • (1 : A)≤(2*‖T‖+1) • (1 : A) := by
    calc
      T+‖T‖ • (1 : A)≤‖T‖ • (1 : A)+‖T‖ • (1 : A) := _root_.add_le_add_left hhi _
      _=(2*‖T‖) • (1 : A) := by module
      _≤(2*‖T‖+1) • (1 : A) := smul_le_smul_of_nonneg_right (by linarith) zero_le_one
  have h := smul_le_smul_of_nonneg_left hbound (inv_nonneg.mpr hn.le)
  simpa only [smul_smul,inv_mul_cancel₀ hn.ne',one_smul] using h

theorem exists_selfadjoint_spectral_sum (M : VonNeumannAlgebra H)
    {T : H →L[ℂ] H} (hTM : T∈M) (hT : IsSelfAdjoint T) {ε : ℝ} (hε : 0<ε) :
    ∃ n : ℕ, ∃ p : Fin n → H →L[ℂ] H, ∃ c : Fin n → ℝ,
      (∀ i,p i∈M ∧ IsStarProjection (p i)) ∧
      (∀ i j,Commute (p i) (p j)) ∧ ‖T-∑ i,c i • p i‖<ε := by
  classical
  let r : ℝ := 2*‖T‖+1
  have hr : 0<r := by dsimp [r]; positivity
  let S : H →L[ℂ] H := r⁻¹ • (T+‖T‖ • (1 : H →L[ℂ] H))
  have hh : ‖T‖ • (1 : H →L[ℂ] H)∈M :=
    (M.toSubalgebra.restrictScalars ℝ).smul_mem M.one_mem ‖T‖
  have hSM : S∈M :=
    (M.toSubalgebra.restrictScalars ℝ).smul_mem (M.add_mem hTM hh) r⁻¹
  have hb := normalized_positive_general hT
  obtain ⟨n,p,c,hp,hc,he⟩ := exists_positive_spectral_sum M hSM hb.1 hb.2 (div_pos hε hr)
  let q : Fin (n+1) → H →L[ℂ] H := Fin.cons 1 p
  let d : Fin (n+1) → ℝ := Fin.cons (-‖T‖) (fun i => r*c i)
  refine ⟨n+1,q,d,?_,?_,?_⟩
  · intro i
    refine Fin.cases ⟨M.one_mem,IsStarProjection.one _⟩ (fun j => hp j) i
  · intro i j
    refine Fin.cases (Commute.one_left _) (fun i => ?_) i
    exact Fin.cases (Commute.one_right _) (fun j => hc i j) j
  · have heq : T-∑ i,d i • q i=r • (S-∑ i,c i • p i) := by
      rw [Fin.sum_univ_succ]
      simp only [d,q,Fin.cons_zero,Fin.cons_succ,smul_sub,Finset.smul_sum,smul_smul]
      have hid : r • S=T+‖T‖ • (1 : H →L[ℂ] H) := by
        dsimp [S]; rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
      rw [hid]
      module
    rw [heq,norm_smul,Real.norm_of_nonneg hr.le]
    exact (mul_lt_mul_of_pos_left he hr).trans_eq (mul_div_cancel₀ ε hr.ne')

end Kadison.Polar

end

end
end

end OAI

-- SpectralStep
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder BigOperators

namespace Kadison.SpectralPartition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem exists_spectral_step (M : VonNeumannAlgebra H) (T : H →L[ℂ] H)
    (hTM : T∈M) (hT : IsSelfAdjoint T) {ε : ℝ} (hε : 0<ε) :
    ∃ (J : Type) (_ : Fintype J) (p : J → H →L[ℂ] H) (c : J → ℝ),
      (∀ j,p j∈M ∧ IsStarProjection (p j)) ∧
      (∀ j k,j≠k → p j*p k=0) ∧ (∑ j,p j)=1 ∧
      ‖T-∑ j,c j • p j‖<ε := by
  classical
  obtain ⟨n,p,c,hp,hc,he⟩ := Polar.exists_selfadjoint_spectral_sum M hTM hT hε
  obtain ⟨J,hJ,e,d,hproj,horth,hsum,heq,hcomm⟩ := exists_weighted_partition n p c
    (fun i => (hp i).2) hc
  let : Fintype J := hJ
  refine ⟨J,hJ,e,d,?_,horth,hsum,?_⟩
  · intro j
    refine ⟨?_,hproj j⟩
    change e j∈M.toStarSubalgebra.carrier
    rw [←M.centralizer_centralizer']
    intro a ha
    exact (hcomm a (fun i => (ha (p i) (hp i).1).symm) j).eq
  · rwa [←heq]

theorem exists_spectral_step_subtype (M : VonNeumannAlgebra H) (T : M)
    (hT : IsSelfAdjoint T) {ε : ℝ} (hε : 0<ε) :
    ∃ (J : Type) (_ : Fintype J) (p : J → M) (c : J → ℝ),
      (∀ j,IsStarProjection (p j)) ∧
      (∀ j k,j≠k → p j*p k=0) ∧ (∑ j,p j)=1 ∧
      ‖T-∑ j,(c j:ℂ) • p j‖<ε := by
  classical
  obtain ⟨J,hJ,p,c,hp,ho,hs,he⟩ := exists_spectral_step M T T.property
    (hT.map M.toStarSubalgebra.subtype) hε
  let : Fintype J := hJ
  let q : J → M := fun j => ⟨p j,(hp j).1⟩
  refine ⟨J,hJ,q,c,?_,?_,?_,?_⟩
  · intro j
    constructor
    · exact Subtype.ext (hp j).2.isIdempotentElem.eq
    · exact Subtype.ext (hp j).2.isSelfAdjoint.star_eq
  · intro j k hjk
    exact Subtype.ext (ho j k hjk)
  · apply Subtype.ext
    change M.toStarSubalgebra.subtype (∑ j,q j)=M.toStarSubalgebra.subtype 1
    rw [map_sum,map_one]
    exact hs
  · change ‖(T : H →L[ℂ] H)-((∑ j,(c j:ℂ) • q j : M) : H →L[ℂ] H)‖<ε
    change ‖(T : H →L[ℂ] H)-M.toStarSubalgebra.subtype (∑ j,(c j:ℂ) • q j)‖<ε
    simp only [map_sum,Complex.coe_smul]
    exact he

end Kadison.SpectralPartition

end

end
end

end OAI

-- MatrixApproximation
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder BigOperators

namespace Kadison.MatrixApproximation

open TracialGNS ProjectionSum

section Norm

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

variable (τ : A →ₚ[ℂ] ℂ)

lemma vector_norm_le (hone : τ 1=1) (a : A) : ‖algebraVector τ a‖≤‖a‖ := by
  rw [algebraVector_apply,←left_vacuum]
  calc
    _≤‖τ.gnsStarAlgHom a‖*‖vacuum τ‖ := ContinuousLinearMap.le_opNorm _ _
    _≤‖a‖ := by rw [vacuum_norm τ hone,mul_one]; exact NonUnitalStarAlgHom.norm_apply_le _ a

lemma step_error {J : Type*} [Fintype J] (p s : J → A) (c : J → ℝ)
    (hp : ∀ j,IsStarProjection (p j)) (hs : ∀ j,IsStarProjection (s j))
    (hsp : ∀ j,s j ≤ p j) {d : ℝ} (hd : 0≤d)
    (ht : ∀ j,(τ (p j-s j)).re≤d^2) :
    ‖algebraVector τ ((∑ j,(c j:ℂ) • p j)-(∑ j,(c j:ℂ) • s j))‖≤(∑ j,‖c j‖)*d := by
  have hn (j : J) : ‖algebraVector τ (p j-s j)‖≤d := by
    have hproj := ((hs j).le_iff_sub (hp j)).mp (hsp j)
    have hsq := vector_projection_norm_sq τ hproj
    have hn0 := norm_nonneg (algebraVector τ (p j-s j))
    nlinarith [ht j]
  rw [←Finset.sum_sub_distrib]
  simp only [←smul_sub,map_sum,map_smul]
  calc
    _≤∑ j,‖(c j:ℂ) • algebraVector τ (p j-s j)‖ := norm_sum_le _ _
    _≤∑ j,‖c j‖*d := Finset.sum_le_sum (fun j _ => by
      rw [norm_smul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hn j) (norm_nonneg _))
    _=(∑ j,‖c j‖)*d := (Finset.sum_mul _ _ _).symm

end Norm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)

variable (hτ : ∀ a b : M,τ (a*b)=τ (b*a)) (hnormal : NormalGNS.BoundedWOTContinuous M τ)
  (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (hone : τ 1=1)

include hτ hnormal hfaith hone in
theorem exists_matrix_approximation (hfac : FactorCorner.IsFactor M)
    (hdiffuse : DiffuseProjection.HasNoMinimalProjections M) (y : M) (hy : IsSelfAdjoint y)
    {ε : ℝ} (hε : 0<ε) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Nonempty I)
      (φ : Matrix I I ℂ →⋆ₐ[ℂ] M) (x : Matrix I I ℂ),
      Function.Injective φ ∧ 2≤Fintype.card I ∧ ‖algebraVector τ (y-φ x)‖<ε := by
  classical
  obtain ⟨J,hJ,p,c,hp,ho,hpsum,he⟩ :=
    SpectralPartition.exists_spectral_step_subtype M y hy (half_pos hε)
  let : Fintype J := hJ
  let C : ℝ := ∑ j,‖c j‖
  let d : ℝ := ε/(2*(C+1))
  have hC : 0≤C := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  have hd : 0<d := div_pos hε (by positivity)
  obtain ⟨b,hb⟩ := exists_nat_gt (max (1:ℝ) (1/d^2))
  have hb1 : (1:ℝ)<b := (le_max_left _ _).trans_lt hb
  have hbNat : 1<b := by exact_mod_cast hb1
  have hb0 : 0<b := lt_trans Nat.zero_lt_one hbNat
  have hbR : (0:ℝ)<b := Nat.cast_pos.mpr hb0
  have hbd : 1/(b:ℝ)<d^2 := by
    have hlt : 1/d^2<(b:ℝ) := (le_max_right _ _).trans_lt hb
    have hs : 0<d^2 := sq_pos_of_pos hd
    exact (div_lt_iff₀ hbR).mpr (by
      have hh := (div_lt_iff₀ hs).mp hlt
      nlinarith)
  obtain ⟨I,hI,q,s,hq,hqo,hqs,hs⟩ :=
    NormalGNS.equal_trace_refinement M τ hτ hnormal hfaith hone hdiffuse p hp ho hpsum b hb0
  let : Fintype I := hI
  have hcard : (Fintype.card I:ℝ)/(b:ℝ)=1 := by
    have hh := congrArg (fun a : M => (τ a).re) hqs
    rw [map_sum,hone,Complex.one_re] at hh
    change Complex.reAddGroupHom (∑ i,τ (q i))=1 at hh
    rw [map_sum] at hh
    change (∑ i,(τ (q i)).re)=1 at hh
    simpa only [hq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one_div] using hh
  have hcardNat : Fintype.card I=b := by
    have hh := (div_eq_one_iff_eq (ne_of_gt hbR)).mp hcard
    exact_mod_cast hh
  have hcard0 : 0<Fintype.card I := by rw [hcardNat]; exact hb0
  let : Nonempty I := Fintype.card_pos_iff.mp hcard0
  have heq : ∀ i j,τ (q i)=τ (q j) := by
    intro i j
    apply Complex.ext
    · rw [(hq i).2,(hq j).2]
    · exact (τ.map_nonneg (hq i).1.nonneg).2.symm.trans (τ.map_nonneg (hq j).1.nonneg).2
  obtain ⟨φ,hφ⟩ := FiniteFactorMatrices.partition_representation M hfac τ hτ hfaith q
    (fun i => (hq i).1) heq hqo hqs
  have hadj : StarAlgebra.adjoin ℂ (Set.range q)≤φ.range := by
    apply StarAlgebra.adjoin_le
    rintro a ⟨i,rfl⟩
    exact ⟨Matrix.single i i 1,hφ i⟩
  have hmem : (∑ j,(c j:ℂ) • s j)∈φ.range := by
    apply φ.range.sum_mem
    intro j hj
    exact φ.range.smul_mem (hadj (hs j).2.2.2) _
  obtain ⟨x,hx⟩ := hmem
  change φ x=(∑ j,(c j:ℂ) • s j) at hx
  have hneq : (0:M)≠1 := by
    intro hz
    have ht := congrArg τ hz
    rw [map_zero,hone] at ht
    exact zero_ne_one ht
  let : Nontrivial M := ⟨⟨0,1,hneq⟩⟩
  refine ⟨I,hI,inferInstance,inferInstance,φ,x,φ.toAlgHom.toRingHom.injective,?_,?_⟩
  · rw [hcardNat]; omega
  · rw [hx]
    have herr := step_error τ p s c hp (fun j => (hs j).1) (fun j => (hs j).2.1)
      hd.le (fun j => ((hs j).2.2.1.trans hbd).le)
    have hCd : C*d<ε/2 := by
      have hh : d*(2*(C+1))=ε := div_mul_cancel₀ _ (by positivity)
      nlinarith
    calc
      _≤‖algebraVector τ (y-∑ j,(c j:ℂ) • p j)‖+
          ‖algebraVector τ ((∑ j,(c j:ℂ) • p j)-(∑ j,(c j:ℂ) • s j))‖ := by
        rw [map_sub,map_sub,map_sub]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _≤‖y-∑ j,(c j:ℂ) • p j‖+C*d := add_le_add (vector_norm_le τ hone _) herr
      _<ε := by linarith

end Kadison.MatrixApproximation

end

end
end

end OAI

-- MatrixScalarApproximation
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder BigOperators InnerProductSpace

namespace Kadison.MatrixApproximation

open TracialGNS

section Norm

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

variable (τ : A →ₚ[ℂ] ℂ)

lemma trace_norm_le_vector (hone : τ 1=1) (a : A) : ‖τ a‖≤‖algebraVector τ a‖ := by
  have hi : inner ℂ (algebraVector τ 1) (algebraVector τ a)=τ a := by
    simp only [inner_algebraVector,star_one,one_mul]
  rw [←hi]
  have h1 : ‖algebraVector τ 1‖=1 := by
    exact vacuum_norm τ hone
  simpa only [h1,one_mul] using norm_inner_le_norm (𝕜:=ℂ) (algebraVector τ 1) (algebraVector τ a)

end Norm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)

variable (hτ : ∀ a b : M,τ (a*b)=τ (b*a)) (hnormal : NormalGNS.BoundedWOTContinuous M τ)
  (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (hone : τ 1=1)

include hτ hnormal hfaith hone in
theorem exists_scalar_expectation (hfac : FactorCorner.IsFactor M)
    (hdiffuse : DiffuseProjection.HasNoMinimalProjections M) (y : M) (hy : IsSelfAdjoint y)
    {ε : ℝ} (hε : 0<ε) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Nonempty I)
      (φ : Matrix I I ℂ →⋆ₐ[ℂ] M),
      Function.Injective φ ∧ 2≤Fintype.card I ∧
      ‖algebraVector τ (MatrixExpectation.expectation φ y-τ y • (1:M))‖<ε := by
  obtain ⟨I,hI,hdec,hne,φ,x,hφ,hcard,he⟩ :=
    exists_matrix_approximation M τ hτ hnormal hfaith hone hfac hdiffuse y hy (half_pos hε)
  let : Fintype I := hI
  let : DecidableEq I := hdec
  let : Nonempty I := hne
  refine ⟨I,hI,hdec,hne,φ,hφ,hcard,?_⟩
  have heq : MatrixExpectation.expectation φ y-τ y • (1:M)=
      MatrixExpectation.expectation φ (y-φ x)-τ (y-φ x) • (1:M) := by
    rw [map_sub,MatrixExpectation.on_matrix_trace φ τ hτ hone,map_sub,sub_smul]
    abel
  have hn : ‖algebraVector τ (τ (y-φ x) • (1:M))‖≤‖algebraVector τ (y-φ x)‖ := by
    rw [map_smul,norm_smul]
    have h1 : ‖algebraVector τ (1:M)‖=1 := by
      exact vacuum_norm τ hone
    rw [h1,mul_one]
    exact trace_norm_le_vector τ hone _
  rw [heq,map_sub]
  calc
    _≤‖algebraVector τ (MatrixExpectation.expectation φ (y-φ x))‖+
        ‖algebraVector τ (τ (y-φ x) • (1:M))‖ := norm_sub_le _ _
    _≤2*‖algebraVector τ (y-φ x)‖ := by
      linarith [MatrixExpectation.norm_vector_le φ τ hτ (y-φ x)]
    _<ε := by linarith

end Kadison.MatrixApproximation

end

end
end

end OAI

-- MatrixTensor
namespace OAI

noncomputable section

section

noncomputable section

open scoped BigOperators

namespace Kadison.MatrixTensor

open Matrix

variable {A I J : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable (φ : Matrix I I ℂ →⋆ₐ[ℂ] A) (ψ : Matrix J J ℂ →⋆ₐ[ℂ] A)
  (hc : ∀ x y,Commute (φ x) (ψ y))

omit [StarModule ℂ A] in
include hc in
lemma units_mul (i j k l : I×J) :
    (φ (single i.1 j.1 1)*ψ (single i.2 j.2 1))*(φ (single k.1 l.1 1)*ψ (single k.2 l.2 1))=
      if j=k then φ (single i.1 l.1 1)*ψ (single i.2 l.2 1) else 0 := by
  have he : (φ (single i.1 j.1 1)*ψ (single i.2 j.2 1))*(φ (single k.1 l.1 1)*ψ (single k.2 l.2 1))=
      (φ (single i.1 j.1 1)*φ (single k.1 l.1 1))*(ψ (single i.2 j.2 1)*ψ (single k.2 l.2 1)) := by
    simp only [mul_assoc]
    rw [←mul_assoc (ψ (single i.2 j.2 1)),(hc (single k.1 l.1 1) (single i.2 j.2 1)).eq.symm]
    simp only [mul_assoc]
  rw [he,←map_mul,←map_mul]
  by_cases h1 : j.1=k.1 <;> by_cases h2 : j.2=k.2
  · have hjk : j=k := Prod.ext h1 h2
    subst k
    simp only [single_mul_single_same,one_mul,ite_true]
  · have hjk : j≠k := fun h => h2 (congrArg Prod.snd h)
    rw [single_mul_single_of_ne 1 i.2 j.2 k.2 h2 1,map_zero,mul_zero,if_neg hjk]
  · have hjk : j≠k := fun h => h1 (congrArg Prod.fst h)
    rw [single_mul_single_of_ne 1 i.1 j.1 k.1 h1 1,map_zero,zero_mul,if_neg hjk]
  · have hjk : j≠k := fun h => h1 (congrArg Prod.fst h)
    rw [single_mul_single_of_ne 1 i.1 j.1 k.1 h1 1,map_zero,zero_mul,if_neg hjk]

omit [StarModule ℂ A] in
include hc in
lemma units_star (i j : I×J) :
    star (φ (single i.1 j.1 1)*ψ (single i.2 j.2 1))=
      φ (single j.1 i.1 1)*ψ (single j.2 i.2 1) := by
  simp only [star_mul,←map_star,Matrix.star_eq_conjTranspose,conjTranspose_single,star_one]
  exact (hc _ _).eq.symm

omit [StarModule ℂ A] in
lemma units_one : (∑ i : I×J,φ (single i.1 i.1 1)*ψ (single i.2 i.2 1))=1 := by
  rw [Fintype.sum_prod_type]
  simp only [←Finset.mul_sum,←map_sum,sum_single_one,map_one,mul_one]

def representation : Matrix (I×J) (I×J) ℂ →⋆ₐ[ℂ] A :=
  MatrixUnits.representation (fun i j => φ (single i.1 j.1 1)*ψ (single i.2 j.2 1))
    (units_mul φ ψ hc) (units_star φ ψ hc) (units_one φ ψ)

@[simp] lemma representation_single (i j : I×J) :
    representation φ ψ hc (single i j 1)=φ (single i.1 j.1 1)*ψ (single i.2 j.2 1) := by
  simp [representation,MatrixUnits.representation,Matrix.single_apply,ite_and]

lemma left_mem (x : Matrix I I ℂ) : φ x∈(representation φ ψ hc).range := by
  have hu (i j : I) : φ (single i j 1)∈(representation φ ψ hc).range := by
    have he : φ (single i j 1)=∑ k : J,representation φ ψ hc (single (i,k) (j,k) 1) := by
      simp only [representation_single,←Finset.mul_sum,←map_sum,sum_single_one,map_one,mul_one]
    rw [he]
    exact (representation φ ψ hc).range.sum_mem (fun k _ => ⟨single (i,k) (j,k) 1,rfl⟩)
  rw [Matrix.matrix_eq_sum_single x,map_sum]
  apply (representation φ ψ hc).range.sum_mem
  intro i hi
  rw [map_sum]
  apply (representation φ ψ hc).range.sum_mem
  intro j hj
  have he : single i j (x i j)=x i j • single i j 1 := by simp
  rw [he,map_smul]
  exact (representation φ ψ hc).range.smul_mem (hu i j) _

lemma right_mem (x : Matrix J J ℂ) : ψ x∈(representation φ ψ hc).range := by
  have hu (i j : J) : ψ (single i j 1)∈(representation φ ψ hc).range := by
    have he : ψ (single i j 1)=∑ k : I,representation φ ψ hc (single (k,i) (k,j) 1) := by
      simp only [representation_single,←Finset.sum_mul,←map_sum,sum_single_one,map_one,one_mul]
    rw [he]
    exact (representation φ ψ hc).range.sum_mem (fun k _ => ⟨single (k,i) (k,j) 1,rfl⟩)
  rw [Matrix.matrix_eq_sum_single x,map_sum]
  apply (representation φ ψ hc).range.sum_mem
  intro i hi
  rw [map_sum]
  apply (representation φ ψ hc).range.sum_mem
  intro j hj
  have he : single i j (x i j)=x i j • single i j 1 := by simp
  rw [he,map_smul]
  exact (representation φ ψ hc).range.smul_mem (hu i j) _

end Kadison.MatrixTensor

end

end
end

end OAI

-- NormalSubalgebra
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder Topology InnerProductSpace

namespace Kadison.NormalSubalgebra

open TracialGNS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (M N : VonNeumannAlgebra H) (hNM : N≤M)

def inclusion : N →⋆ₐ[ℂ] M := StarSubalgebra.inclusion hNM

@[simp] lemma inclusion_apply (a : N) : (inclusion M N hNM a:H →L[ℂ] H)=(a:H →L[ℂ] H) := rfl

variable (τ : M →ₚ[ℂ] ℂ)

def trace : N →ₚ[ℂ] ℂ where
  toLinearMap := τ.toLinearMap.comp (inclusion M N hNM).toLinearMap
  monotone' := fun _ _ h => τ.monotone h

@[simp] lemma trace_apply (a : N) : trace M N hNM τ a=τ (inclusion M N hNM a) := rfl

lemma normal (hτ : NormalGNS.BoundedWOTContinuous M τ) :
    NormalGNS.BoundedWOTContinuous N (trace M N hNM τ) := by
  intro C
  let f : {T : H →WOT[ℂ] H // T.toCLM∈N ∧ ‖T.toCLM‖≤C} →
      {T : H →WOT[ℂ] H // T.toCLM∈M ∧ ‖T.toCLM‖≤C} :=
    fun a => ⟨a.val,hNM a.property.1,a.property.2⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  exact (hτ C).comp hf

lemma tracial (hτ : ∀ a b : M,τ (a*b)=τ (b*a)) (a b : N) :
    trace M N hNM τ (a*b)=trace M N hNM τ (b*a) := by
  simpa only [trace_apply,map_mul] using hτ (inclusion M N hNM a) (inclusion M N hNM b)

lemma one (hone : τ 1=1) : trace M N hNM τ 1=1 := by rw [trace_apply,map_one,hone]

lemma faithful (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (a : N)
    (ha : trace M N hNM τ (star a*a)=0) : a=0 := by
  have he := hfaith (inclusion M N hNM a) (by simpa only [trace_apply,map_mul,map_star] using ha)
  apply Subtype.ext
  exact congrArg (fun x : M => (x : H →L[ℂ] H)) he

lemma vector_norm (a : N) :
    ‖algebraVector (trace M N hNM τ) a‖=‖algebraVector τ (inclusion M N hNM a)‖ := by
  have hi : inner ℂ (algebraVector (trace M N hNM τ) a) (algebraVector (trace M N hNM τ) a)=
      inner ℂ (algebraVector τ (inclusion M N hNM a)) (algebraVector τ (inclusion M N hNM a)) := by
    exact (inner_algebraVector (trace M N hNM τ) a a).trans
      (inner_algebraVector τ (inclusion M N hNM a) (inclusion M N hNM a)).symm
  have hr := congrArg (RCLike.re : ℂ → ℝ) hi
  have hs := (norm_sq_eq_re_inner (𝕜:=ℂ) (algebraVector (trace M N hNM τ) a)).trans
    (hr.trans (norm_sq_eq_re_inner (𝕜:=ℂ) (algebraVector τ (inclusion M N hNM a))).symm)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

end Kadison.NormalSubalgebra

end

end
end

end OAI

-- MatrixDiagonal
namespace OAI

noncomputable section

section

noncomputable section

open scoped BigOperators ComplexOrder

namespace Kadison.MatrixDiagonal

open Matrix

variable {A I : Type*} [CStarAlgebra A] [Fintype I] [DecidableEq I]

variable (φ : Matrix I I ℂ →⋆ₐ[ℂ] A) (o : I)

def diagonal : A →ₗ[ℂ] A :=
  ∑ i,(LinearMap.mulLeft ℂ (φ (single i o 1))).comp (LinearMap.mulRight ℂ (φ (single o i 1)))

lemma diagonal_apply (a : A) : diagonal φ o a=∑ i,φ (single i o 1)*a*φ (single o i 1) := by
  simp only [diagonal,LinearMap.sum_apply,LinearMap.comp_apply,
    LinearMap.mulLeft_apply,LinearMap.mulRight_apply,mul_assoc]

lemma single_left (a : A) (k l : I) :
    φ (single k l 1)*diagonal φ o a=φ (single k o 1)*a*φ (single o l 1) := by
  rw [diagonal_apply,Finset.mul_sum,Finset.sum_eq_single l]
  · rw [←mul_assoc,←mul_assoc,←map_mul,single_mul_single_same,one_mul]
  · intro i hi hil
    rw [←mul_assoc,←mul_assoc,←map_mul,single_mul_single_of_ne 1 k l i hil.symm 1,
      map_zero,zero_mul,zero_mul]
  · simp

lemma single_right (a : A) (k l : I) :
    diagonal φ o a*φ (single k l 1)=φ (single k o 1)*a*φ (single o l 1) := by
  rw [diagonal_apply,Finset.sum_mul,Finset.sum_eq_single k]
  · rw [mul_assoc,mul_assoc,←map_mul,single_mul_single_same,one_mul,mul_assoc]
  · intro i hi hik
    rw [mul_assoc,mul_assoc,←map_mul,single_mul_single_of_ne 1 o i k hik 1,
      map_zero,mul_zero,mul_zero]
  · simp

lemma commutes (a : A) (x : Matrix I I ℂ) :
    φ x*diagonal φ o a=diagonal φ o a*φ x := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single x]
  conv_rhs => rw [Matrix.matrix_eq_sum_single x]
  simp only [map_sum,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  have hs : single k l (x k l)=(x k l) • single k l (1:ℂ) := by simp
  rw [hs,map_smul,smul_mul_assoc,mul_smul_comm,single_left,single_right]

lemma cut (a : A) :
    φ (single o o 1)*diagonal φ o a*φ (single o o 1)=
      φ (single o o 1)*a*φ (single o o 1) := by
  rw [single_left,mul_assoc,←map_mul,single_mul_single_same,one_mul]

lemma star_diagonal (a : A) : star (diagonal φ o a)=diagonal φ o (star a) := by
  simp only [diagonal_apply,star_sum,star_mul,←map_star,Matrix.star_eq_conjTranspose,
    conjTranspose_single,star_one,mul_assoc]

lemma mul_diagonal (a b : A) (ha : a*φ (single o o 1)=a) :
    diagonal φ o a*diagonal φ o b=diagonal φ o (a*b) := by
  conv_lhs => lhs; rw [diagonal_apply]
  rw [Finset.sum_mul]
  conv_rhs => rw [diagonal_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_assoc,single_left]
  simp only [mul_assoc]
  rw [←mul_assoc a,ha]

lemma projection {p : A} (hp : IsStarProjection p) (hpr : p*φ (single o o 1)=p) :
    IsStarProjection (diagonal φ o p) := by
  constructor
  · change diagonal φ o p*diagonal φ o p=diagonal φ o p
    rw [mul_diagonal φ o p p hpr,hp.isIdempotentElem.eq]
  · change star (diagonal φ o p)=diagonal φ o p
    rw [star_diagonal,hp.isSelfAdjoint.star_eq]

lemma at_unit : diagonal φ o (φ (single o o 1))=1 := by
  rw [diagonal_apply]
  simp only [←map_mul,single_mul_single_same,one_mul,←map_sum,sum_single_one,map_one]

lemma fixed (a : A) (ha : ∀ x : Matrix I I ℂ,φ x*a=a*φ x) :
    diagonal φ o (φ (single o o 1)*a*φ (single o o 1))=a := by
  rw [diagonal_apply]
  have hpoint (i : I) :
      φ (single i o 1)*(φ (single o o 1)*a*φ (single o o 1))*φ (single o i 1)=
        φ (single i i 1)*a := by
    calc
      _=(φ (single i o 1)*φ (single o o 1))*a*(φ (single o o 1)*φ (single o i 1)) := by simp only [mul_assoc]
      _=φ (single i o 1)*a*φ (single o i 1) := by simp only [←map_mul,single_mul_single_same,one_mul]
      _=a*φ (single i i 1) := by rw [ha,mul_assoc,←map_mul,single_mul_single_same,one_mul]
      _=φ (single i i 1)*a := (ha _).symm
  simp only [hpoint,←Finset.sum_mul,←map_sum,sum_single_one,map_one,one_mul]

lemma matrix_block (a : A) (i j : I) :
    φ (single i o 1)*(φ (single o o 1)*(φ (single o i 1)*a*φ (single j o 1))*
      φ (single o o 1))*φ (single o j 1)=φ (single i i 1)*a*φ (single j j 1) := by
  calc
    _=(φ (single i o 1)*φ (single o o 1)*φ (single o i 1))*a*
        (φ (single j o 1)*φ (single o o 1)*φ (single o j 1)) := by simp only [mul_assoc]
    _=_ := by simp only [←map_mul,single_mul_single_same,one_mul]

lemma central_of_commutes_diagonal (c : A)
    (hc : ∀ x : Matrix I I ℂ,Commute (φ x) c)
    (hd : ∀ a : A,Commute (diagonal φ o a) c) (a : A) : Commute a c := by
  have hcorner (b : A) : Commute (φ (single o o 1)*b*φ (single o o 1)) c := by
    have he := ((hc (single o o 1)).mul_left (hd b)).mul_left (hc (single o o 1))
    rwa [cut] at he
  have hblock (i j : I) : Commute (φ (single i i 1)*a*φ (single j j 1)) c := by
    have he := ((hc (single i o 1)).mul_left
      (hcorner (φ (single o i 1)*a*φ (single j o 1)))).mul_left (hc (single o j 1))
    rwa [matrix_block] at he
  have hs := Commute.sum_left Finset.univ
    (fun i => ∑ j,φ (single i i 1)*a*φ (single j j 1)) c
    (fun i _ => Commute.sum_left Finset.univ _ c (fun j _ => hblock i j))
  simpa only [←Finset.mul_sum,←Finset.sum_mul,←map_sum,sum_single_one,map_one,
    mul_one,one_mul] using hs

end Kadison.MatrixDiagonal

end

end
end

end OAI

-- RelativeMatrix
namespace OAI

noncomputable section

section

noncomputable section

open scoped BigOperators ComplexOrder

namespace Kadison.RelativeMatrix

open Matrix

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I]

variable (M : VonNeumannAlgebra H) (φ : Matrix I I ℂ →⋆ₐ[ℂ] M)

abbrev concrete : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H) := M.toStarSubalgebra.subtype.comp φ

def relativeStar : StarSubalgebra ℂ (H →L[ℂ] H) :=
  M.toStarSubalgebra ⊓ StarSubalgebra.centralizer ℂ (Set.range (concrete M φ))

lemma mem_relativeStar (a : H →L[ℂ] H) : a∈relativeStar M φ ↔
    a∈M ∧ ∀ x : Matrix I I ℂ,concrete M φ x*a=a*concrete M φ x := by
  constructor
  · intro ha
    refine ⟨ha.1,fun x => ?_⟩
    exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp ha.2 _ ⟨x,rfl⟩).1
  · rintro ⟨ha,hc⟩
    refine ⟨ha,(StarSubalgebra.mem_centralizer_iff ℂ).mpr ?_⟩
    rintro b ⟨x,rfl⟩
    exact ⟨hc x,by simpa only [map_star] using hc (star x)⟩

def relative : VonNeumannAlgebra H where
  toStarSubalgebra := relativeStar M φ
  centralizer_centralizer' := by
    apply Set.Subset.antisymm
    · intro a ha
      apply (mem_relativeStar M φ a).mpr
      constructor
      · change a∈(M : Set (H →L[ℂ] H))
        rw [←M.centralizer_centralizer]
        intro c hc
        apply ha c
        intro b hb
        exact hc b ((mem_relativeStar M φ b).mp hb).1
      · intro x
        apply ha (concrete M φ x)
        intro b hb
        exact (((mem_relativeStar M φ b).mp hb).2 x).symm
    · exact Set.subset_centralizer_centralizer

lemma mem_relative (a : H →L[ℂ] H) : a∈relative M φ ↔
    a∈M ∧ ∀ x : Matrix I I ℂ,concrete M φ x*a=a*concrete M φ x :=
  mem_relativeStar M φ a

lemma le_original : relative M φ≤M := fun a ha => ((mem_relative M φ a).mp ha).1

lemma diagonal_mem (o : I) (a : M) :
    (MatrixDiagonal.diagonal φ o a:H →L[ℂ] H)∈relative M φ := by
  apply (mem_relative M φ _).mpr
  exact ⟨(MatrixDiagonal.diagonal φ o a).property,fun x =>
    congrArg Subtype.val (MatrixDiagonal.commutes φ o a x)⟩

lemma isFactor (hM : FactorCorner.IsFactor M) (o : I) :
    FactorCorner.IsFactor (relative M φ) := by
  intro c hc hcentral
  have hcM := (mem_relative M φ c).mp hc
  let cM : M := ⟨c,hcM.1⟩
  apply hM c hcM.1
  intro a ha
  have hcomm : Commute (⟨a,ha⟩:M) cM :=
    MatrixDiagonal.central_of_commutes_diagonal φ o cM
      (fun x => Subtype.ext (hcM.2 x))
      (fun b => Subtype.ext (hcentral _ (diagonal_mem M φ o b))) ⟨a,ha⟩
  exact congrArg Subtype.val hcomm.eq

lemma noMinimal (hdiffuse : DiffuseProjection.HasNoMinimalProjections M) (o : I) :
    DiffuseProjection.HasNoMinimalProjections (relative M φ) := by
  intro p hpN hp hpn
  have hpMem := (mem_relative M φ p).mp hpN
  let a : M := ⟨p,hpMem.1⟩
  have ha : IsStarProjection a :=
    ⟨Subtype.ext hp.isIdempotentElem.eq,Subtype.ext hp.isSelfAdjoint.star_eq⟩
  let e : M := φ (single o o 1)
  have he : IsStarProjection e := by
    apply IsStarProjection.map _ φ
    constructor
    · simp only [IsIdempotentElem,single_mul_single_same,one_mul]
    · change star (single o o (1:ℂ))=single o o 1
      simp only [Matrix.star_eq_conjTranspose,conjTranspose_single,star_one]
  have hcomm : Commute e a := Subtype.ext (hpMem.2 (single o o 1))
  have hep : IsStarProjection (e*a) := he.mul ha hcomm
  have hcut : e*a*e=e*a := by
    rw [hcomm.eq,mul_assoc,he.isIdempotentElem.eq,←hcomm.eq]
  have hd : MatrixDiagonal.diagonal φ o (e*a)=a := by
    rw [←hcut]
    exact MatrixDiagonal.fixed φ o a (fun x => Subtype.ext (hpMem.2 x))
  have hen : (↑(e*a):H →L[ℂ] H)≠0 := by
    intro hz
    have hzero : e*a=0 := Subtype.ext hz
    rw [hzero,map_zero] at hd
    exact hpn (congrArg Subtype.val hd.symm)
  obtain ⟨q,hqM,hq,hqn,hqp,hqle⟩ := hdiffuse (e*a) (e*a).property
    (hep.map M.toStarSubalgebra.subtype) hen
  let b : M := ⟨q,hqM⟩
  have hb : IsStarProjection b :=
    ⟨Subtype.ext hq.isIdempotentElem.eq,Subtype.ext hq.isSelfAdjoint.star_eq⟩
  have hbe : b≤e*a := hqle
  have hepe : e*a≤e := (hep.le_iff_mul_eq_left he).mpr hcut
  have hbr : b*e=b := (hb.le_iff_mul_eq_left he).mp (hbe.trans hepe)
  have hbl : e*b=b := (hb.le_iff_mul_eq_right he).mp (hbe.trans hepe)
  let r : M := MatrixDiagonal.diagonal φ o b
  have hr : IsStarProjection r := MatrixDiagonal.projection φ o hb hbr
  have hcutr : e*r*e=b := by rw [MatrixDiagonal.cut,hbl,hbr]
  have hrne : (r:H →L[ℂ] H)≠0 := by
    intro hz
    have hzero : r=0 := Subtype.ext hz
    rw [hzero,mul_zero,zero_mul] at hcutr
    exact hqn (congrArg Subtype.val hcutr.symm)
  have hrp : (r:H →L[ℂ] H)≠p := by
    intro hz
    have hzero : r=a := Subtype.ext hz
    rw [hzero,hcut] at hcutr
    exact hqp (congrArg Subtype.val hcutr.symm)
  have hrle : r≤a := by
    apply (hr.le_iff_mul_eq_left ha).mpr
    rw [←hd,MatrixDiagonal.mul_diagonal φ o b (e*a) hbr,
      (hb.le_iff_mul_eq_left hep).mp hbe]
  exact ⟨r,diagonal_mem M φ o b,hr.map M.toStarSubalgebra.subtype,hrne,hrp,hrle⟩

end Kadison.RelativeMatrix

end

end
end

end OAI

-- MatrixStageExtension
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder BigOperators InnerProductSpace

namespace Kadison.MatrixStageExtension

open TracialGNS MatrixExpectation

lemma expectation_map {A B I : Type*} [CStarAlgebra A] [CStarAlgebra B]
    [Fintype I] [DecidableEq I] (f : A →⋆ₐ[ℂ] B)
    (φ : Matrix I I ℂ →⋆ₐ[ℂ] A) (a : A) :
    f (expectation φ a)=expectation (f.comp φ) (f a) := by
  rw [expectation_apply,expectation_apply]
  simp only [map_smul,map_sum,map_mul,StarAlgHom.comp_apply]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)

variable (hτ : ∀ a b : M,τ (a*b)=τ (b*a)) (hnormal : NormalGNS.BoundedWOTContinuous M τ)
  (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (hone : τ 1=1)

include hτ hnormal hfaith hone in
theorem exists_extension (hfac : FactorCorner.IsFactor M)
    (hdiffuse : DiffuseProjection.HasNoMinimalProjections M)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (φ : Matrix I I ℂ →⋆ₐ[ℂ] M) (x : M) (hx : IsSelfAdjoint x)
    {ε : ℝ} (hε : 0<ε) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
      (θ : Matrix J J ℂ →⋆ₐ[ℂ] M),
      Function.Injective θ ∧ 2*Fintype.card I≤Fintype.card J ∧ φ.range≤θ.range ∧
      ‖algebraVector τ (expectation θ x-τ x • (1:M))‖<ε := by
  classical
  let N := RelativeMatrix.relative M φ
  have hNM : N≤M := RelativeMatrix.le_original M φ
  let inc := NormalSubalgebra.inclusion M N hNM
  let σ := NormalSubalgebra.trace M N hNM τ
  have hσ : ∀ a b : N,σ (a*b)=σ (b*a) := NormalSubalgebra.tracial M N hNM τ hτ
  have hσone : σ 1=1 := NormalSubalgebra.one M N hNM τ hone
  let y : N := ⟨(expectation φ x : H →L[ℂ] H),
    (RelativeMatrix.mem_relative M φ _).mpr ⟨(expectation φ x).property,
      fun a => congrArg Subtype.val (commutes φ x a)⟩⟩
  have hy : IsSelfAdjoint y := by
    change star y=y
    apply Subtype.ext
    exact congrArg (fun a : M => (a : H →L[ℂ] H)) (selfAdjoint φ hx).star_eq
  let o : I := Classical.choice inferInstance
  obtain ⟨J,hJ,hdec,hne,ψ,hψ,hcard,happrox⟩ :=
    MatrixApproximation.exists_scalar_expectation N σ hσ
      (NormalSubalgebra.normal M N hNM τ hnormal)
      (NormalSubalgebra.faithful M N hNM τ hfaith) hσone
      (RelativeMatrix.isFactor M φ hfac o) (RelativeMatrix.noMinimal M φ hdiffuse o) y hy hε
  let : Fintype J := hJ
  let : DecidableEq J := hdec
  let : Nonempty J := hne
  let χ := inc.comp ψ
  have hc : ∀ a b,Commute (φ a) (χ b) := by
    intro a b
    exact Subtype.ext (((RelativeMatrix.mem_relative M φ _).mp (ψ b).property).2 a)
  let θ := MatrixTensor.representation φ χ hc
  have hleft : φ.range≤θ.range := by
    rintro a ⟨b,rfl⟩
    exact MatrixTensor.left_mem φ χ hc b
  have hright : χ.range≤θ.range := by
    rintro a ⟨b,rfl⟩
    exact MatrixTensor.right_mem φ χ hc b
  have hty : σ y=τ x := trace_preserving φ τ hτ x
  have hi : inc y=expectation φ x := rfl
  have hsmall : ‖algebraVector τ (expectation χ (expectation φ x)-τ x • (1:M))‖<ε := by
    rw [NormalSubalgebra.vector_norm] at happrox
    change ‖algebraVector τ (inc (expectation ψ y-σ y • (1:N)))‖<ε at happrox
    have he : inc (expectation ψ y-σ y • (1:N))=
        expectation χ (expectation φ x)-τ x • (1:M) := by
      rw [map_sub,map_smul,map_one,expectation_map,hi,hty]
    rwa [he] at happrox
  have hcenter : algebraVector τ (expectation θ (expectation φ x)-τ x • (1:M))=
      algebraVector τ (expectation θ x-τ x • (1:M)) := by
    rw [map_sub,map_sub,nested_vector φ θ hleft τ hτ]
  have : Nontrivial M := nontrivial_of_ne (1:M) 0 (by
    intro h
    have he := congrArg τ h
    rw [hone,map_zero] at he
    exact one_ne_zero he)
  refine ⟨I×J,inferInstance,inferInstance,inferInstance,θ,
    θ.toAlgHom.toRingHom.injective,?_,hleft,?_⟩
  · rw [Fintype.card_prod]
    nlinarith [Fintype.card_pos (α:=I)]
  · rw [←hcenter]
    exact (nested_norm_le χ θ hright τ hτ (expectation φ x) (τ x)).trans_lt hsmall

end Kadison.MatrixStageExtension

end

end
end

end OAI

-- MatrixTower
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder BigOperators InnerProductSpace

namespace Kadison.MatrixTower

open TracialGNS MatrixExpectation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure Stage (M : VonNeumannAlgebra H) where
  I : Type
  finite : Fintype I
  dec : DecidableEq I
  nonempty : Nonempty I
  hom : Matrix I I ℂ →⋆ₐ[ℂ] M


instance {M : VonNeumannAlgebra H} (F : Stage M) : Fintype F.I := F.finite
instance {M : VonNeumannAlgebra H} (F : Stage M) : DecidableEq F.I := F.dec
instance {M : VonNeumannAlgebra H} (F : Stage M) : Nonempty F.I := F.nonempty

variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)

variable (hτ : ∀ a b : M,τ (a*b)=τ (b*a)) (hnormal : NormalGNS.BoundedWOTContinuous M τ)
  (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (hone : τ 1=1)
  (hfac : FactorCorner.IsFactor M) (hdiffuse : DiffuseProjection.HasNoMinimalProjections M)

include hτ hnormal hfaith hone hfac hdiffuse in
lemma exists_stage_extension (F : Stage M) (x : M) (hx : IsSelfAdjoint x)
    {ε : ℝ} (hε : 0<ε) :
    ∃ G : Stage M, 2*Fintype.card F.I≤Fintype.card G.I ∧ F.hom.range≤G.hom.range ∧
      ‖algebraVector τ (expectation G.hom x-τ x • (1:M))‖<ε := by
  obtain ⟨I,hI,hd,hn,φ,_,hc,hi,he⟩ :=
    MatrixStageExtension.exists_extension M τ hτ hnormal hfaith hone hfac hdiffuse F.hom x hx hε
  exact ⟨⟨I,hI,hd,hn,φ⟩,hc,hi,he⟩

def scalarStage : Stage M where
  I := Unit
  finite := inferInstance
  dec := inferInstance
  nonempty := inferInstance
  hom := MatrixUnits.representation (fun _ _ => (1:M)) (by intros; simp)
    (by intros; simp) (by simp)

variable (x : ℕ → M) (hx : ∀ j,IsSelfAdjoint (x j))

def next (n : ℕ) (F : Stage M) : Stage M :=
  Classical.choose (exists_stage_extension M τ hτ hnormal hfaith hone hfac hdiffuse F
    (x (Nat.unpair n).1) (hx _) (show 0<((Nat.unpair n).2+1:ℝ)⁻¹ by positivity))

lemma next_spec (n : ℕ) (F : Stage M) :
    2*Fintype.card F.I≤Fintype.card (next M τ hτ hnormal hfaith hone hfac hdiffuse x hx n F).I ∧
    F.hom.range≤(next M τ hτ hnormal hfaith hone hfac hdiffuse x hx n F).hom.range ∧
    ‖algebraVector τ (expectation (next M τ hτ hnormal hfaith hone hfac hdiffuse x hx n F).hom
      (x (Nat.unpair n).1)-τ (x (Nat.unpair n).1) • (1:M))‖<((Nat.unpair n).2+1:ℝ)⁻¹ :=
  Classical.choose_spec (exists_stage_extension M τ hτ hnormal hfaith hone hfac hdiffuse F
    (x (Nat.unpair n).1) (hx _) (show 0<((Nat.unpair n).2+1:ℝ)⁻¹ by positivity))

def tower : ℕ → Stage M
  | 0 => scalarStage M
  | n+1 => next M τ hτ hnormal hfaith hone hfac hdiffuse x hx n
      (tower n)

lemma tower_increasing : Monotone (fun n =>
    (tower M τ hτ hnormal hfaith hone hfac hdiffuse x hx n).hom.range) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (next_spec M τ hτ hnormal hfaith hone hfac hdiffuse x hx n _).2.1

lemma tower_size (n : ℕ) : n+1≤
    Fintype.card (tower M τ hτ hnormal hfaith hone hfac hdiffuse x hx n).I := by
  induction n with
  | zero => exact Fintype.card_pos (α:=Unit)
  | succ n ih =>
    have he := (next_spec M τ hτ hnormal hfaith hone hfac hdiffuse x hx n
      (tower M τ hτ hnormal hfaith hone hfac hdiffuse x hx n)).1
    change 2*Fintype.card (tower M τ hτ hnormal hfaith hone hfac hdiffuse x hx n).I≤
      Fintype.card (tower M τ hτ hnormal hfaith hone hfac hdiffuse x hx (n+1)).I at he
    omega

lemma tower_requirement (j : ℕ) {ε : ℝ} (hε : 0<ε) : ∃ n,
    ‖algebraVector τ (expectation (tower M τ hτ hnormal hfaith hone hfac hdiffuse x hx n).hom
      (x j)-τ (x j) • (1:M))‖<ε := by
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  refine ⟨Nat.pair j k+1,?_⟩
  have he := (next_spec M τ hτ hnormal hfaith hone hfac hdiffuse x hx (Nat.pair j k)
    (tower M τ hτ hnormal hfaith hone hfac hdiffuse x hx (Nat.pair j k))).2.2
  simp only [Nat.unpair_pair] at he
  exact he.trans (by simpa only [one_div] using hk)

end Kadison.MatrixTower

end

end
end

end OAI

-- MatrixTowerClosure
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder BigOperators

namespace Kadison.MatrixTower

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (M : VonNeumannAlgebra H) (F : ℕ → Stage M)

abbrev concreteStage (n : ℕ) : Matrix (F n).I (F n).I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  M.toStarSubalgebra.subtype.comp (F n).hom

def stageAlgebra : StarSubalgebra ℂ (H →L[ℂ] H) := ⨆ n,(concreteStage M F n).range

def generated : VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (stageAlgebra M F : Set (H →L[ℂ] H)))
  centralizer_centralizer' := by
    have h : ((StarSubalgebra.centralizer ℂ
        (StarSubalgebra.centralizer ℂ (stageAlgebra M F : Set (H →L[ℂ] H)))) :
        StarSubalgebra ℂ (H →L[ℂ] H)).carrier =
        Set.centralizer (Set.centralizer (stageAlgebra M F : Set (H →L[ℂ] H))) := by
      exact (StarSubalgebra.coe_centralizer_centralizer ℂ _).trans (by
        rw [StarMemClass.star_coe_eq,Set.union_self])
    change _ = ((StarSubalgebra.centralizer ℂ
      (StarSubalgebra.centralizer ℂ (stageAlgebra M F : Set (H →L[ℂ] H)))) :
      StarSubalgebra ℂ (H →L[ℂ] H)).carrier
    rw [h]
    simp only [Set.centralizer_centralizer_centralizer]

lemma mem_generated (a : H →L[ℂ] H) : a∈generated M F ↔
    a∈Set.centralizer (Set.centralizer (stageAlgebra M F : Set (H →L[ℂ] H))) := by
  change a∈(StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (stageAlgebra M F : Set (H →L[ℂ] H)))) ↔ _
  rw [←SetLike.mem_coe,StarSubalgebra.coe_centralizer_centralizer,
    StarMemClass.star_coe_eq,Set.union_self]

lemma stageAlgebra_le : stageAlgebra M F≤M.toStarSubalgebra := by
  apply iSup_le
  intro n
  rintro a ⟨b,rfl⟩
  exact ((F n).hom b).property

lemma generated_le : generated M F≤M := by
  intro a ha
  change a∈(M : Set (H →L[ℂ] H))
  rw [←M.centralizer_centralizer]
  intro c hc
  apply (mem_generated M F a).mp ha c
  intro b hb
  exact hc b (stageAlgebra_le M F hb)

lemma stage_mem (n : ℕ) (a : Matrix (F n).I (F n).I ℂ) : concreteStage M F n a∈generated M F := by
  apply (mem_generated M F _).mpr
  apply Set.subset_centralizer_centralizer
  exact (le_iSup (fun n => (concreteStage M F n).range) n) ⟨a,rfl⟩

def stageHom (n : ℕ) : Matrix (F n).I (F n).I ℂ →⋆ₐ[ℂ] generated M F :=
  (concreteStage M F n).codRestrict (generated M F).toStarSubalgebra (stage_mem M F n)

variable (hirr : ∀ a : M,(∀ n b,(F n).hom b*a=a*(F n).hom b) → ∃ z : ℂ,a=z • (1:M))

include hirr in
lemma generated_irreducible (a : H →L[ℂ] H) (ha : a∈M)
    (hc : a∈Set.centralizer (generated M F : Set (H →L[ℂ] H))) :
    ∃ z : ℂ,a=z • (1:H →L[ℂ] H) := by
  obtain ⟨z,hz⟩ := hirr ⟨a,ha⟩ (fun n b => Subtype.ext (hc _ (stage_mem M F n b)))
  exact ⟨z,congrArg Subtype.val hz⟩

include hirr in
lemma generated_factor : FactorCorner.IsFactor (generated M F) := by
  intro a ha hc
  exact generated_irreducible M F hirr a (generated_le M F ha) hc

end Kadison.MatrixTower

end

end
end

end OAI

-- MatrixTowerIrreducible
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder BigOperators InnerProductSpace ComplexStarModule

namespace Kadison.MatrixTower

open TracialGNS MatrixExpectation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)

lemma exists_selfAdjoint_dense_sequence [TopologicalSpace.SeparableSpace τ.GNS] :
    ∃ x : ℕ → M, (∀ j,IsSelfAdjoint (x j)) ∧
      ∀ a : M,IsSelfAdjoint a → ∀ ε : ℝ,0<ε → ∃ j,‖algebraVector τ (a-x j)‖<ε := by
  classical
  let S : Set τ.GNS := Set.range (fun a : selfAdjoint M => algebraVector τ (a:M))
  have : Nonempty S := ⟨⟨algebraVector τ 0,⟨⟨0,IsSelfAdjoint.zero M⟩,rfl⟩⟩⟩
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq S
  choose x hx using (fun n => (u n).property)
  refine ⟨fun n => (x n:M),fun n => (x n).property,?_⟩
  intro a ha ε hε
  obtain ⟨j,hj⟩ := hu.exists_dist_lt ⟨algebraVector τ a,⟨⟨a,ha⟩,rfl⟩⟩ hε
  refine ⟨j,?_⟩
  change dist (algebraVector τ a) (u j).val<ε at hj
  rwa [←hx j,dist_eq_norm,←map_sub] at hj

variable (hτ : ∀ a b : M,τ (a*b)=τ (b*a)) (hone : τ 1=1)

include hτ hone in
lemma centered_approximation (F : Stage M) (a b : M) :
    ‖algebraVector τ (expectation F.hom a-τ a • (1:M))‖≤
    2*‖algebraVector τ (a-b)‖+‖algebraVector τ (expectation F.hom b-τ b • (1:M))‖ := by
  have he : expectation F.hom a-τ a • (1:M)=
      (expectation F.hom (a-b)-τ (a-b) • (1:M))+
        (expectation F.hom b-τ b • (1:M)) := by
    rw [map_sub,map_sub,sub_smul]
    abel
  have ht : ‖algebraVector τ (τ (a-b) • (1:M))‖≤‖algebraVector τ (a-b)‖ := by
    rw [map_smul,norm_smul]
    have h1 : ‖algebraVector τ (1:M)‖=1 := vacuum_norm τ hone
    rw [h1,mul_one]
    exact MatrixApproximation.trace_norm_le_vector τ hone _
  rw [he,map_add]
  apply (norm_add_le _ _).trans
  apply add_le_add _ le_rfl
  rw [map_sub]
  exact (norm_sub_le _ _).trans (by linarith [norm_vector_le F.hom τ hτ (a-b)])

variable (x : ℕ → M)
  (hxden : ∀ a : M,IsSelfAdjoint a → ∀ ε : ℝ,0<ε → ∃ j,‖algebraVector τ (a-x j)‖<ε)
  (F : ℕ → Stage M)
  (hreq : ∀ j : ℕ,∀ ε : ℝ,0<ε → ∃ n,
    ‖algebraVector τ (expectation (F n).hom (x j)-τ (x j) • (1:M))‖<ε)
  (hfaith : ∀ a : M,τ (star a*a)=0 → a=0)

include hτ hone hxden hreq hfaith in
lemma scalar_of_selfAdjoint_commutes (a : M) (ha : IsSelfAdjoint a)
    (hc : ∀ n b,(F n).hom b*a=a*(F n).hom b) : a=τ a • (1:M) := by
  have hz : algebraVector τ (a-τ a • (1:M))=0 := by
    apply norm_eq_zero.mp
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨j,hj⟩ := hxden a ha (ε/4) (by positivity)
      obtain ⟨n,hn⟩ := hreq j (ε/2) (half_pos hε)
      have he := centered_approximation M τ hτ hone (F n) a (x j)
      rw [fixes (F n).hom a (hc n)] at he
      linarith
    · exact norm_nonneg _
  apply sub_eq_zero.mp
  apply hfaith
  rw [←inner_algebraVector,hz,inner_zero_left]

include hτ hone hxden hreq hfaith in
theorem scalar_of_commutes (a : M)
    (hc : ∀ n b,(F n).hom b*a=a*(F n).hom b) : a=τ a • (1:M) := by
  have hcs : ∀ n b,(F n).hom b*star a=star a*(F n).hom b := by
    intro n b
    have he := congrArg star (hc n (star b))
    simpa only [star_mul,←map_star,star_star] using he.symm
  have hr : (ℜ a:M)=τ (ℜ a:M) • (1:M) := by
    apply scalar_of_selfAdjoint_commutes M τ hτ hone x hxden F hreq hfaith _ (ℜ a).property
    intro n b
    simp only [realPart_apply_coe,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,hc,hcs]
  have hi : (ℑ a:M)=τ (ℑ a:M) • (1:M) := by
    apply scalar_of_selfAdjoint_commutes M τ hτ hone x hxden F hreq hfaith _ (ℑ a).property
    intro n b
    simp only [imaginaryPart_apply_coe,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,hc,hcs]
  have ht : τ a=τ (ℜ a:M)+Complex.I*τ (ℑ a:M) := by
    conv_lhs => rw [←realPart_add_I_smul_imaginaryPart a]
    rw [map_add,map_smul,smul_eq_mul]
  calc
    a=(ℜ a:M)+Complex.I • (ℑ a:M) := (realPart_add_I_smul_imaginaryPart a).symm
    _=τ (ℜ a:M) • (1:M)+Complex.I • (τ (ℑ a:M) • (1:M)) :=
      congrArg₂ (·+·) hr (congrArg (fun z : M => Complex.I • z) hi)
    _=(τ (ℜ a:M)+Complex.I*τ (ℑ a:M)) • (1:M) := by rw [smul_smul,add_smul]
    _=τ a • (1:M) := by rw [←ht]

end Kadison.MatrixTower

end

end
end

end OAI

-- FiniteFactorUnitary
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace Topology BigOperators

namespace Kadison.PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Link

variable {M : VonNeumannAlgebra H} {e f e' f' : H →L[ℂ] H}

lemma source_cross_zero (v : Link M e f) (w : Link M e' f')
    (h : v.initial*w.initial=0) : v.val*star w.val=0 := by
  have hw : w.initial*star w.val=star w.val := by
    simpa only [star_mul,w.initial_projection.isSelfAdjoint.star_eq] using congrArg star w.mul_initial
  calc
    _=(v.val*v.initial)*(w.initial*star w.val) := by rw [v.mul_initial,hw]
    _=v.val*(v.initial*w.initial)*star w.val := by noncomm_ring
    _=0 := by rw [h,mul_zero,zero_mul]

lemma target_cross_zero (v : Link M e f) (w : Link M e' f')
    (h : v.final*w.final=0) : star v.val*w.val=0 := by
  have hv : star v.val*v.final=star v.val := by
    simpa only [star_mul,v.final_projection.isSelfAdjoint.star_eq] using congrArg star v.final_mul
  calc
    _=(star v.val*v.final)*(w.final*w.val) := by rw [hv,w.final_mul]
    _=star v.val*(v.final*w.final)*w.val := by noncomm_ring
    _=0 := by rw [h,mul_zero,zero_mul]

end Link

theorem finite_factor_unitary_equivalence (M : VonNeumannAlgebra H) (hM : FactorCorner.IsFactor M)
    (τ : M →ₚ[ℂ] ℂ) (hτ : ∀ a b : M, τ (a*b)=τ (b*a))
    (hfaith : ∀ a : M, τ (star a*a)=0 → a=0)
    (e f : M) (he : IsStarProjection e) (hf : IsStarProjection f)
    (heq : τ e=τ f) : ∃ u : unitary M, (u:M)*e*star (u:M)=f := by
  have hep := he.map M.toStarSubalgebra.subtype
  have hfp := hf.map M.toStarSubalgebra.subtype
  have heid : (e:H →L[ℂ] H)*(e:H →L[ℂ] H)=(e:H →L[ℂ] H) := hep.isIdempotentElem.eq
  have hfid : (f:H →L[ℂ] H)*(f:H →L[ℂ] H)=(f:H →L[ℂ] H) := hfp.isIdempotentElem.eq
  obtain ⟨v,hvi,hvf⟩ := finite_factor_equivalence_link M hM τ hτ hfaith
    e.property f.property hep hfp heq
  have hcomp : τ (1-e)=τ (1-f) := by simp only [map_sub,heq]
  obtain ⟨w,hwi,hwf⟩ := finite_factor_equivalence_link M hM τ hτ hfaith
    (1-e).property (1-f).property
    ((he.one_sub).map M.toStarSubalgebra.subtype) ((hf.one_sub).map M.toStarSubalgebra.subtype) hcomp
  have hscross : v.val*star w.val=0 := v.source_cross_zero w (by
    rw [hvi,hwi]
    change (e:H →L[ℂ] H)*(1-(e:H →L[ℂ] H))=0
    rw [mul_sub,mul_one,heid,sub_self])
  have htcross : star v.val*w.val=0 := v.target_cross_zero w (by
    rw [hvf,hwf]
    change (f:H →L[ℂ] H)*(1-(f:H →L[ℂ] H))=0
    rw [mul_sub,mul_one,hfid,sub_self])
  have hscross' : w.val*star v.val=0 := by simpa using congrArg star hscross
  have htcross' : star w.val*v.val=0 := by simpa using congrArg star htcross
  let U : M := ⟨v.val+w.val,M.add_mem v.mem w.mem⟩
  have hU : U∈unitary M := by
    constructor
    · apply Subtype.ext
      change star (v.val+w.val)*(v.val+w.val)=1
      rw [star_add,add_mul,mul_add,mul_add,htcross,htcross',add_zero,zero_add]
      change v.initial+w.initial=1
      rw [hvi,hwi]
      change (e:H →L[ℂ] H)+(1-(e:H →L[ℂ] H))=1
      abel
    · apply Subtype.ext
      change (v.val+w.val)*star (v.val+w.val)=1
      rw [star_add,add_mul,mul_add,mul_add,hscross,hscross',add_zero,zero_add]
      change v.final+w.final=1
      rw [hvf,hwf]
      change (f:H →L[ℂ] H)+(1-(f:H →L[ℂ] H))=1
      abel
  refine ⟨⟨U,hU⟩,?_⟩
  apply Subtype.ext
  change (v.val+w.val)*(e:H →L[ℂ] H)*star (v.val+w.val)=(f:H →L[ℂ] H)
  have hve : v.val*(e:H →L[ℂ] H)=v.val := by simpa only [hvi] using v.mul_initial
  have hwe : w.val*(e:H →L[ℂ] H)=0 := by
    calc
      _=(w.val*w.initial)*(e:H →L[ℂ] H) := by rw [w.mul_initial]
      _=w.val*((1-(e:H →L[ℂ] H))*(e:H →L[ℂ] H)) := by rw [hwi,mul_assoc]; rfl
      _=0 := by rw [sub_mul,one_mul,heid,sub_self,mul_zero]
  rw [add_mul,hve,hwe,add_zero,star_add,mul_add,hscross,add_zero]
  exact hvf

end Kadison.PartialIsometryOrder

end

end
end

end OAI

-- FiniteFactorCornerTransport
namespace OAI

noncomputable section

section

noncomputable section


open scoped ComplexOrder

namespace Kadison.PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem finite_factor_unitary_subequivalence (M : VonNeumannAlgebra H) (hM : FactorCorner.IsFactor M)
    (τ : M →ₚ[ℂ] ℂ) (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0)
    (e f : M) (he : IsStarProjection e) (hf : IsStarProjection f)
    (hle : τ e≤τ f) : ∃ u : unitary M,(u:M)*e*star (u:M)≤f := by
  obtain ⟨v,hvi⟩ := finite_factor_comparison M hM τ hτ hfaith e.property f.property
    (he.map M.toStarSubalgebra.subtype) (hf.map M.toStarSubalgebra.subtype) hle
  let p : M := ⟨v.final,v.final_mem⟩
  have hp : IsStarProjection p := by
    constructor
    · apply Subtype.ext
      exact v.final_projection.isIdempotentElem.eq
    · apply Subtype.ext
      exact v.final_projection.isSelfAdjoint.star_eq
  have htrace : τ e=τ p := by
    have hi : (⟨v.initial,v.initial_mem⟩:M)=e := Subtype.ext hvi
    exact (congrArg τ hi).symm.trans (v.trace_initial_final τ hτ)
  obtain ⟨u,hu⟩ := finite_factor_unitary_equivalence M hM τ hτ hfaith e p he hp htrace
  exact ⟨u,hu.le.trans v.target_le⟩

end Kadison.PartialIsometryOrder

namespace Kadison.CornerTransport

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

lemma conjugate_corner (e f : A) (he : IsStarProjection e) (hf : IsStarProjection f)
    (u : unitary A) (hle : (u:A)*f*star (u:A)≤e) (z : A) (hz : f*z*f=z) :
    e*((u:A)*z*star (u:A))*e=(u:A)*z*star (u:A) := by
  have hu : star (u:A)*(u:A)=1 := u.property.1
  have hp : IsStarProjection ((u:A)*f*star (u:A)) := by
    constructor
    · calc
        _=(u:A)*f*(star (u:A)*(u:A))*f*star (u:A) := by noncomm_ring
        _=(u:A)*f*star (u:A) := by rw [hu,mul_one,mul_assoc (u:A) f f,hf.isIdempotentElem.eq]
    · change star ((u:A)*f*star (u:A))=(u:A)*f*star (u:A)
      simp only [star_mul,star_star,hf.isSelfAdjoint.star_eq,mul_assoc]
  have hleft := (hp.le_iff_mul_eq_right he).mp hle
  have hef : e*(u:A)*f=(u:A)*f := by
    have h := congrArg (fun x : A => x*(u:A)) hleft
    simpa only [mul_assoc,hu,mul_one] using h
  have hfue : f*star (u:A)*e=f*star (u:A) := by
    simpa only [star_mul,he.isSelfAdjoint.star_eq,hf.isSelfAdjoint.star_eq,mul_assoc] using congrArg star hef
  calc
    _=e*((u:A)*(f*z*f)*star (u:A))*e := by rw [hz]
    _=(e*(u:A)*f)*z*(f*star (u:A)*e) := by noncomm_ring
    _=((u:A)*f)*z*(f*star (u:A)) := by rw [hef,hfue]
    _=(u:A)*(f*z*f)*star (u:A) := by noncomm_ring
    _=(u:A)*z*star (u:A) := by rw [hz]

omit [PartialOrder A] [StarOrderedRing A] in
lemma bound_under_unitary (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (T : K →L[ℂ] K)
    (u : unitary A) (hTu : T*ρ (u:A)=ρ (u:A)*T)
    (hTu' : T*ρ (star (u:A))=ρ (star (u:A))*T) (z : A) {c : ℝ}
    (h : ‖T*ρ ((u:A)*z*star (u:A))-ρ ((u:A)*z*star (u:A))*T‖≤c*‖(u:A)*z*star (u:A)‖) :
    ‖T*ρ z-ρ z*T‖≤c*‖z‖ := by
  have he : T*ρ ((u:A)*z*star (u:A))-ρ ((u:A)*z*star (u:A))*T=
      ρ (u:A)*(T*ρ z-ρ z*T)*ρ (star (u:A)) := by
    simp only [map_mul]
    calc
      _=(T*ρ (u:A))*ρ z*ρ (star (u:A))-ρ (u:A)*ρ z*(ρ (star (u:A))*T) := by noncomm_ring
      _=(ρ (u:A)*T)*ρ z*ρ (star (u:A))-ρ (u:A)*ρ z*(T*ρ (star (u:A))) := by rw [hTu,←hTu']
      _=_ := by noncomm_ring
  have hU := Unitary.map_mem ρ u.property
  have hU' := Unitary.map_mem ρ (Unitary.star_mem u.property)
  rw [he,CStarRing.norm_mul_mem_unitary _ hU',CStarRing.norm_mem_unitary_mul _ hU,
    CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem u.property),CStarRing.norm_mem_unitary_mul _ u.property] at h
  exact h

end Kadison.CornerTransport

end

end
end

end OAI

open scoped InnerProductSpace ComplexOrder BigOperators
open ContinuousLinearMap

namespace OMA.TowerBridge

open scoped InnerProductSpace ComplexOrder BigOperators
open OAI.Kadison MatrixTower TracialGNS ContinuousLinearMap

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def vectorTrace (M : VonNeumannAlgebra E) (Ω : E) : M →ₚ[ℂ] ℂ where
  toLinearMap := (VectorFunctional.functional Ω).toLinearMap.comp M.toStarSubalgebra.subtype.toLinearMap
  monotone' := fun _ _ h => (VectorFunctional.functional Ω).monotone h

private lemma trace_normal (M : VonNeumannAlgebra E) (Ω : E) :
    NormalGNS.BoundedWOTContinuous M (vectorTrace M Ω) := by
  intro C
  exact (VectorFunctional.continuous_functional_wot Ω).comp continuous_subtype_val

private lemma trace_cyclic_faithful (M : VonNeumannAlgebra E) (Ω : E)
    (hcyc : Dense {ξ : E | ∃ x ∈ M, ξ = x Ω})
    (htr : ∀ x y : M, vectorTrace M Ω (x * y) = vectorTrace M Ω (y * x))
    (a : M) (ha : vectorTrace M Ω (star a * a) = 0) : a = 0 := by
  let A : E →L[ℂ] E := a
  have hz : VectorFunctional.functional Ω (star A * A) = 0 := ha
  rw [VectorFunctional.functional_star_mul] at hz
  have hzero : A Ω = 0 := inner_self_eq_zero.mp hz
  have hstar (b : M) : ‖(star (b : E →L[ℂ] E)) Ω‖ = ‖(b : E →L[ℂ] E) Ω‖ := by
    have heq : ⟪(star (b : E →L[ℂ] E)) Ω, (star (b : E →L[ℂ] E)) Ω⟫_ℂ =
        ⟪(b : E →L[ℂ] E) Ω, (b : E →L[ℂ] E) Ω⟫_ℂ := by
      have ht := htr b (star b)
      change VectorFunctional.functional Ω ((b : E →L[ℂ] E) * star (b : E →L[ℂ] E)) =
        VectorFunctional.functional Ω (star (b : E →L[ℂ] E) * (b : E →L[ℂ] E)) at ht
      calc
        _ = VectorFunctional.functional Ω
            (star (star (b : E →L[ℂ] E)) * star (b : E →L[ℂ] E)) :=
          (VectorFunctional.functional_star_mul Ω _).symm
        _ = VectorFunctional.functional Ω (star (b : E →L[ℂ] E) * (b : E →L[ℂ] E)) := by
          rw [star_star]
          exact ht
        _ = _ := VectorFunctional.functional_star_mul Ω _
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      simp only [norm_sq_eq_re_inner (𝕜 := ℂ), heq])
  have hst : star A Ω = 0 := norm_eq_zero.mp (by
    change ‖star (a : E →L[ℂ] E) Ω‖ = 0
    rw [hstar a, show (a : E →L[ℂ] E) Ω = 0 from hzero, norm_zero])
  have hb (b : M) : A ((b : E →L[ℂ] E) Ω) = 0 := by
    apply norm_eq_zero.mp
    change ‖((a * b : M) : E →L[ℂ] E) Ω‖ = 0
    rw [← hstar (a * b)]
    change ‖(star (A * (b : E →L[ℂ] E))) Ω‖ = 0
    rw [star_mul, mul_apply_eq_comp, hst, map_zero, norm_zero]
  have hclosed : IsClosed {x : E | A x = 0} := isClosed_eq A.continuous continuous_const
  have hsubset : {ξ : E | ∃ x ∈ M, ξ = x Ω} ⊆ {x : E | A x = 0} := by
    rintro _ ⟨b, hbM, rfl⟩
    exact hb ⟨b, hbM⟩
  apply Subtype.ext
  ext x
  exact (hclosed.closure_subset_iff.mpr hsubset) (hcyc x)

private lemma trace_vector_norm (M : VonNeumannAlgebra E) (Ω : E) (a : M) :
    ‖algebraVector (vectorTrace M Ω) a‖ = ‖(a : E →L[ℂ] E) Ω‖ := by
  have heq := inner_algebraVector (vectorTrace M Ω) a a
  change _ = VectorFunctional.functional Ω (star (a : E →L[ℂ] E) * (a : E →L[ℂ] E)) at heq
  rw [VectorFunctional.functional_star_mul] at heq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    simp only [norm_sq_eq_re_inner (𝕜 := ℂ), heq])

private lemma trace_dense_sequence [TopologicalSpace.SeparableSpace E]
    (M : VonNeumannAlgebra E) (Ω : E) :
    ∃ x : ℕ → M, (∀ j, IsSelfAdjoint (x j)) ∧
      ∀ a : M, IsSelfAdjoint a → ∀ ε : ℝ, 0 < ε →
        ∃ j, ‖algebraVector (vectorTrace M Ω) (a - x j)‖ < ε := by
  classical
  let S : Set E := Set.range (fun a : selfAdjoint M => ((a : M) : E →L[ℂ] E) Ω)
  have : Nonempty S := ⟨⟨0, ⟨⟨0, IsSelfAdjoint.zero M⟩, by simp⟩⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq S
  choose x hx using (fun j => (u j).property)
  refine ⟨fun j => (x j : M), fun j => (x j).property, ?_⟩
  intro a ha ε hε
  obtain ⟨j, hj⟩ := hu.exists_dist_lt ⟨(a : E →L[ℂ] E) Ω, ⟨⟨a, ha⟩, rfl⟩⟩ hε
  refine ⟨j, ?_⟩
  change dist ((a : E →L[ℂ] E) Ω) (u j).val < ε at hj
  rw [← hx j, dist_eq_norm] at hj
  rw [trace_vector_norm]
  exact hj

private def seededTower (M : VonNeumannAlgebra E) (τ : M →ₚ[ℂ] ℂ)
    (hτ : ∀ a b : M, τ (a * b) = τ (b * a))
    (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M, τ (star a * a) = 0 → a = 0) (hone : τ 1 = 1)
    (hfac : FactorCorner.IsFactor M) (hdiffuse : DiffuseProjection.HasNoMinimalProjections M)
    (x : ℕ → M) (hx : ∀ j, IsSelfAdjoint (x j)) (base : Stage M) : ℕ → Stage M
  | 0 => base
  | j + 1 => next M τ hτ hnormal hfaith hone hfac hdiffuse x hx j
      (seededTower M τ hτ hnormal hfaith hone hfac hdiffuse x hx base j)

private lemma seededTower_spec (M : VonNeumannAlgebra E) (τ : M →ₚ[ℂ] ℂ)
    (hτ : ∀ a b : M, τ (a * b) = τ (b * a))
    (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M, τ (star a * a) = 0 → a = 0) (hone : τ 1 = 1)
    (hfac : FactorCorner.IsFactor M) (hdiffuse : DiffuseProjection.HasNoMinimalProjections M)
    (x : ℕ → M) (hx : ∀ j, IsSelfAdjoint (x j)) (base : Stage M) :
    let F := seededTower M τ hτ hnormal hfaith hone hfac hdiffuse x hx base
    Monotone (fun j => (F j).hom.range) ∧
    (∀ j, j + 1 ≤ Fintype.card (F j).I) ∧
    (∀ j ε, 0 < ε → ∃ k,
      ‖algebraVector τ (MatrixExpectation.expectation (F k).hom (x j) - τ (x j) • (1 : M))‖ < ε) := by
  dsimp only
  let F := seededTower M τ hτ hnormal hfaith hone hfac hdiffuse x hx base
  refine ⟨monotone_nat_of_le_succ (fun j =>
    (next_spec M τ hτ hnormal hfaith hone hfac hdiffuse x hx j (F j)).2.1), ?_, ?_⟩
  · intro j
    induction j with
    | zero => exact Fintype.card_pos (α := base.I)
    | succ j ih =>
      have he := (next_spec M τ hτ hnormal hfaith hone hfac hdiffuse x hx j (F j)).1
      change 2 * Fintype.card (F j).I ≤ Fintype.card (F (j + 1)).I at he
      change j + 1 ≤ Fintype.card (F j).I at ih
      change j + 1 + 1 ≤ Fintype.card (F (j + 1)).I
      omega
  · intro j ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨Nat.pair j k + 1, ?_⟩
    have he := (next_spec M τ hτ hnormal hfaith hone hfac hdiffuse x hx (Nat.pair j k)
      (F (Nat.pair j k))).2.2
    simp only [Nat.unpair_pair] at he
    exact he.trans (by simpa only [one_div] using hk)

end

end OMA.TowerBridge

namespace OMA.TowerBridge

open scoped InnerProductSpace ComplexOrder BigOperators
open OAI.Kadison MatrixTower TracialGNS ContinuousLinearMap

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def reindexStar {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) : Matrix I I ℂ ≃⋆ₐ[ℂ] Matrix J J ℂ where
  __ := (Matrix.reindexAlgEquiv ℂ ℂ e).toRingEquiv
  map_smul' c a := by ext i j; rfl
  map_star' a := (Matrix.conjTranspose_reindex e e a).symm

private lemma commutes_stage
    (A U : StarSubalgebra ℂ (E →L[ℂ] E)) (hUA : U ≤ A)
    {m : ℕ} (α : Matrix (Fin m) (Fin m) ℂ ≃⋆ₐ[ℂ] U) (o : Fin m)
    (S : E →L[ℂ] E) (hSU : S ∈ Set.centralizer (U : Set (E →L[ℂ] E)))
    (hSC : S ∈ Set.centralizer ((A ⊓ StarSubalgebra.centralizer ℂ
        (U : Set (E →L[ℂ] E)) : StarSubalgebra ℂ (E →L[ℂ] E)) : Set (E →L[ℂ] E))) :
    S ∈ Set.centralizer (A : Set (E →L[ℂ] E)) := by
  classical
  let φ := U.subtype.comp α.toStarAlgHom
  have hφU (b : Matrix (Fin m) (Fin m) ℂ) : φ b ∈ U := (α b).property
  have hφA (b : Matrix (Fin m) (Fin m) ℂ) : φ b ∈ A := hUA (hφU b)
  have hdiag (a : E →L[ℂ] E) (ha : a ∈ A) : Commute (MatrixDiagonal.diagonal φ o a) S := by
    apply hSC
    refine ⟨?_, ?_⟩
    · rw [MatrixDiagonal.diagonal_apply]
      exact A.sum_mem (fun i _ => A.mul_mem (A.mul_mem (hφA _) ha) (hφA _))
    · change MatrixDiagonal.diagonal φ o a ∈ StarSubalgebra.centralizer ℂ
          (U : Set (E →L[ℂ] E))
      rw [StarSubalgebra.mem_centralizer_iff]
      intro y hy
      have hh (y : E →L[ℂ] E) (hy : y ∈ U) : y * MatrixDiagonal.diagonal φ o a =
          MatrixDiagonal.diagonal φ o a * y := by
        obtain ⟨b, hb⟩ := α.surjective ⟨y, hy⟩
        have he : φ b = y := congrArg Subtype.val hb
        rw [← he]
        exact MatrixDiagonal.commutes φ o a b
      exact ⟨hh y hy, hh _ (U.star_mem' hy)⟩
  intro a ha
  have hu (b) : Commute (φ b) S := hSU _ (hφU b)
  have hcorner (b : E →L[ℂ] E) (hb : b ∈ A) :
      Commute (φ (Matrix.single o o 1) * b * φ (Matrix.single o o 1)) S := by
    have he := ((hu (Matrix.single o o 1)).mul_left (hdiag b hb)).mul_left
      (hu (Matrix.single o o 1))
    rwa [MatrixDiagonal.cut] at he
  have hblock (i j : Fin m) : Commute (φ (Matrix.single i i 1) * a * φ (Matrix.single j j 1)) S := by
    have hb := A.mul_mem (A.mul_mem (hφA (Matrix.single o i 1)) ha)
      (hφA (Matrix.single j o 1))
    have he := ((hu (Matrix.single i o 1)).mul_left (hcorner _ hb)).mul_left
      (hu (Matrix.single o j 1))
    rwa [MatrixDiagonal.matrix_block] at he
  have hs := Commute.sum_left Finset.univ
    (fun i => ∑ j, φ (Matrix.single i i 1) * a * φ (Matrix.single j j 1)) S
    (fun i _ => Commute.sum_left Finset.univ _ S (fun j _ => hblock i j))
  simpa only [← Finset.mul_sum, ← Finset.sum_mul, ← map_sum, Matrix.sum_single_one,
    map_one, mul_one, one_mul] using hs.eq

private lemma normed_trace_order (N : VonNeumannAlgebra E) (Ω : E) (a b : N)
    (ha : IsStarProjection a) (hb : IsStarProjection b)
    (hle : (⟪(a : E →L[ℂ] E) Ω, Ω⟫_ℂ).re ≤ (⟪(b : E →L[ℂ] E) Ω, Ω⟫_ℂ).re) :
    vectorTrace N Ω a ≤ vectorTrace N Ω b := by
  have hnon (u : N) (hu : IsStarProjection u) : 0 ≤ vectorTrace N Ω u :=
    map_nonneg (vectorTrace N Ω) hu.nonneg
  have hre (u : N) : (vectorTrace N Ω u).re = (⟪(u : E →L[ℂ] E) Ω, Ω⟫_ℂ).re := by
    change (⟪Ω, (u : E →L[ℂ] E) Ω⟫_ℂ).re = _
    have h := congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) ((u : E →L[ℂ] E) Ω) Ω)
    simpa only [RCLike.star_def, Complex.conj_re] using h
  rw [Complex.le_def]
  refine ⟨by simpa only [hre] using hle, ?_⟩
  exact ((Complex.le_def.mp (hnon a ha)).2.symm).trans (Complex.le_def.mp (hnon b hb)).2

end

end OMA.TowerBridge

open OMA.TowerBridge OAI.Kadison MatrixTower TracialGNS in
theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
  classical
  intro E _ _ _ _ P U Ω m e hM he
  obtain ⟨hΩ, htr, hcyc, hP, hfac, hdiff, _⟩ := hM
  obtain ⟨hUP, hm, α, o, heq, heU, heproj, hetr⟩ := he
  have hnΩ : Ω ≠ 0 := by
    intro h
    rw [h, norm_zero] at hΩ
    exact zero_ne_one hΩ
  let _ : Nontrivial E := nontrivial_of_ne Ω 0 hnΩ
  let M : VonNeumannAlgebra E := ⟨P, hP⟩
  let τ := vectorTrace M Ω
  have hτ (a b : M) : τ (a * b) = τ (b * a) := by
    change ⟪Ω, ((a : E →L[ℂ] E) * (b : E →L[ℂ] E)) Ω⟫_ℂ =
      ⟪Ω, ((b : E →L[ℂ] E) * (a : E →L[ℂ] E)) Ω⟫_ℂ
    calc
      _ = star ⟪((a : E →L[ℂ] E) * (b : E →L[ℂ] E)) Ω, Ω⟫_ℂ :=
        (inner_conj_symm Ω _).symm
      _ = star ⟪((b : E →L[ℂ] E) * (a : E →L[ℂ] E)) Ω, Ω⟫_ℂ :=
        congrArg star (htr (a : E →L[ℂ] E) a.property (b : E →L[ℂ] E) b.property)
      _ = _ := inner_conj_symm Ω _
  have hτ₁ : τ 1 = 1 := by
    change ⟪Ω, (1 : E →L[ℂ] E) Ω⟫_ℂ = 1
    simp [inner_self_eq_norm_sq_to_K, hΩ]
  let _ : Nontrivial M := nontrivial_of_ne (1 : M) 0 (fun h => by
    have h' := congrArg τ h
    rw [hτ₁, map_zero] at h'
    exact one_ne_zero h')
  have hτf := trace_cyclic_faithful M Ω hcyc hτ
  have hMf : FactorCorner.IsFactor M := hfac
  have hMd : DiffuseProjection.HasNoMinimalProjections M := by
    intro p hp hpp hpn
    by_contra hnone
    apply hdiff
    refine ⟨p, hp, hpp, hpn, ?_⟩
    intro q hq hqp hqpp
    by_contra! hne
    exact hnone ⟨q, hq, hqp, hne.1, hne.2, (hqp.le_iff_mul_eq_left hpp).mpr hqpp⟩
  let _ : Nonempty (Fin m) := ⟨o⟩
  let base : Stage M :=
    ⟨Fin m, inferInstance, inferInstance, inferInstance,
      (StarSubalgebra.inclusion hUP).comp α.toStarAlgHom⟩
  obtain ⟨x, hx, hxdense⟩ := trace_dense_sequence M Ω
  let F' := seededTower M τ hτ (trace_normal M Ω) hτf hτ₁ hMf hMd x hx base
  obtain ⟨hF'mono, hsize, hreq⟩ :=
    seededTower_spec M τ hτ (trace_normal M Ω) hτf hτ₁ hMf hMd x hx base
  have hirr' (a : M) (ha : ∀ j b, (F' j).hom b * a = a * (F' j).hom b) :
      ∃ c : ℂ, a = c • (1 : M) :=
    ⟨τ a, scalar_of_commutes M τ hτ hτ₁ x hxdense F' hreq hτf a ha⟩
  let N := generated M F'
  let R := N.toStarSubalgebra
  let F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E) := fun j => (concreteStage M F' j).range
  let C : ℕ → StarSubalgebra ℂ (E →L[ℂ] E) := fun j =>
    F j ⊓ StarSubalgebra.centralizer ℂ (U : Set (E →L[ℂ] E))
  have hNM : N ≤ M := generated_le M F'
  have hFmono : Monotone F := by
    intro j k hjk a ha
    obtain ⟨b, rfl⟩ := ha
    obtain ⟨c, hc⟩ := hF'mono hjk (show (F' j).hom b ∈ (F' j).hom.range from ⟨b, rfl⟩)
    exact ⟨c, congrArg Subtype.val hc⟩
  have hUF : ∀ j, U ≤ F j := by
    intro j
    apply le_trans ?_ (hFmono (Nat.zero_le j))
    intro a ha
    obtain ⟨b, hb⟩ := α.surjective ⟨a, ha⟩
    exact ⟨b, congrArg Subtype.val hb⟩
  have hFjoin : (stageAlgebra M F' : Set (E →L[ℂ] E)) = ⋃ j, (F j : Set (E →L[ℂ] E)) :=
    StarSubalgebra.coe_iSup_of_directed hFmono.directed_le
  have hgen : Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) =
      (R : Set (E →L[ℂ] E)) := by
    rw [← hFjoin]
    ext a
    exact (mem_generated M F' a).symm
  have hequiv (j : ℕ) : Matrix (F' j).I (F' j).I ℂ ≃⋆ₐ[ℂ] F j :=
    StarAlgEquiv.ofInjective (concreteStage M F' j)
      (concreteStage M F' j).toAlgHom.toRingHom.injective
  have hFP (j : ℕ) : F j ≤ P := by
    rintro _ ⟨b, rfl⟩
    exact ((F' j).hom b).property
  have hNfac : FactorCorner.IsFactor N := generated_factor M F' hirr'
  refine ⟨R, F, C, hNM, hFmono, ?_, hgen, generated_irreducible M F' hirr',
    fun j k h => inf_le_inf_right _ (hFmono h), ?_,
    fun j => inf_le_left.trans (hFP j), ?_, ?_, ?_⟩
  · intro j
    exact ⟨Fintype.card (F' j).I, (Nat.le_succ j).trans (hsize j),
      ⟨(hequiv j).symm.trans (reindexStar (Fintype.equivFin _))⟩⟩
  · intro j
    let _ : FiniteDimensional ℂ (F j) :=
      FiniteDimensional.of_injective (hequiv j).symm.toAlgEquiv.toLinearMap
        (hequiv j).symm.injective
    have hCF : C j ≤ F j := inf_le_left
    exact Submodule.finiteDimensional_of_le (show
      (C j).toSubalgebra.toSubmodule ≤ (F j).toSubalgebra.toSubmodule from
        fun _ hy => hCF hy)
  · intro j a ha b hb
    exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp ha.2 b hb).1
  · intro S hSU hSC
    rw [← hgen, Set.centralizer_centralizer_centralizer]
    intro a ha
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ha
    exact commutes_stage (F j) U (hUF j) α o S hSU (hSC j) a hj
  · intro f hf hfp hfle
    let f₀ : N := ⟨f, hf⟩
    have heN : e ∈ N := by
      have heF : e ∈ F 0 := hUF 0 heU
      obtain ⟨b, rfl⟩ := heF
      exact stage_mem M F' 0 b
    let e₀ : N := ⟨e, heN⟩
    have hp_f : IsStarProjection f₀ :=
      ⟨Subtype.ext hfp.isIdempotentElem.eq, Subtype.ext hfp.isSelfAdjoint.star_eq⟩
    have hp_e : IsStarProjection e₀ :=
      ⟨Subtype.ext heproj.isIdempotentElem.eq, Subtype.ext heproj.isSelfAdjoint.star_eq⟩
    let σ := NormalSubalgebra.trace M N hNM τ
    have hfσ : σ f₀ ≤ σ e₀ := by
      apply normed_trace_order N Ω f₀ e₀ hp_f hp_e
      change (⟪f Ω, Ω⟫_ℂ).re ≤ (⟪e Ω, Ω⟫_ℂ).re
      rwa [hetr]
    obtain ⟨u, hu⟩ := PartialIsometryOrder.finite_factor_unitary_subequivalence N hNfac σ
      (NormalSubalgebra.tracial M N hNM τ hτ) (NormalSubalgebra.faithful M N hNM τ hτf)
      f₀ e₀ hp_f hp_e hfσ
    let u₀ : E →L[ℂ] E := (u : N)
    have hu1 : star u₀ * u₀ = 1 := congrArg Subtype.val u.property.1
    have hu2 : u₀ * star u₀ = 1 := congrArg Subtype.val u.property.2
    have hp : IsStarProjection (u₀ * f * star u₀) := by
      constructor
      · change (u₀ * f * star u₀) * (u₀ * f * star u₀) = u₀ * f * star u₀
        calc
          _ = u₀ * f * (star u₀ * u₀) * f * star u₀ := by simp only [mul_assoc]
          _ = _ := by rw [hu1, mul_one, mul_assoc u₀ f f, hfp.isIdempotentElem.eq]
      · change star (u₀ * f * star u₀) = u₀ * f * star u₀
        simp only [star_mul, star_star, hfp.isSelfAdjoint.star_eq, mul_assoc]
    have hle : u₀ * f * star u₀ ≤ e := hu
    refine ⟨star u₀, R.star_mem' (u : N).property, ?_, ?_, ?_, ?_⟩
    · simpa only [star_star] using hu2
    · simpa only [star_star] using hu1
    · simpa only [star_star] using (hp.le_iff_mul_eq_right heproj).mp hle
    · simpa only [star_star] using (hp.le_iff_mul_eq_left heproj).mp hle
