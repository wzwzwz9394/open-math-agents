import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Trace and representation lemmas are adapted from OpenAI Math, Apache-2.0.
-- Source revision fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb.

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

-- ProjectionFaithfulFunctional
namespace OAI

noncomputable section

section

noncomputable section


open Filter

open scoped ComplexOrder InnerProductSpace Topology BigOperators

namespace Kadison.ProjectionFaithfulFunctional

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)

theorem positive_eq_zero_of_projection_faithful
    (hfaith : ∀ p : M,IsStarProjection (p : H →L[ℂ] H) → τ p=0 → p=0)
    (a : M) (ha : 0≤a) (hτa : τ a=0) : a=0 := by
  let c : ℝ := ‖a‖+1
  have hc : 0<c := by dsimp [c]; positivity
  let b : M := ((c⁻¹:ℝ):ℂ) • a
  have hb : 0≤b := smul_nonneg (show (0:ℂ)≤(c⁻¹:ℝ) from by exact_mod_cast inv_nonneg.mpr hc.le) ha
  have hbn : ‖b‖≤1 := by
    have he : ‖a‖≤c := by dsimp [c]; linarith
    have hh : c⁻¹ * ‖a‖≤1 := by
      simpa only [inv_mul_cancel₀ hc.ne'] using mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hc.le)
    simpa only [b,norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hc.le)] using hh
  have hb1 : b≤1 := (CStarAlgebra.norm_le_one_iff_of_nonneg b hb).mp hbn
  have hτb : τ b=0 := by simp only [b,map_smul,hτa,smul_zero]
  let B (n : ℕ) : M := ⟨Polar.dyadicRemainder (b:H →L[ℂ] H) n,
    Polar.dyadicRemainder_mem M b.property n⟩
  let P (n : ℕ) : M := ⟨Polar.halfCut (B n : H →L[ℂ] H),Polar.halfCut_mem M (B n).property⟩
  have hBpos (n : ℕ) : 0≤B n := (Polar.dyadicRemainder_bounds hb hb1 n).1
  have hPproj (n : ℕ) : IsStarProjection (P n : H →L[ℂ] H) := Polar.isProjection_halfCut _
  have hnext (n : ℕ) : B (n+1)=B n+B n-P n := rfl
  have hPpos (n : ℕ) : 0≤P n := (hPproj n).nonneg
  have hPτ (n : ℕ) : τ (B n)=0 ∧ P n=0 := by
    induction n with
    | zero =>
      have hz : τ (B 0)=0 := hτb
      have hsmall : τ (P 0)≤0 := by
        have h : τ (P 0)≤τ (B 0+B 0) := τ.monotone
          (show P 0≤B 0+B 0 from sub_nonneg.mp (hnext 0 ▸ hBpos 1))
        simpa only [map_add,hz,zero_add] using h
      exact ⟨hz,hfaith (P 0) (hPproj 0) (le_antisymm hsmall (τ.map_nonneg (hPpos 0)))⟩
    | succ n ih =>
      have hz : τ (B (n+1))=0 := by rw [hnext,ih.2,sub_zero,map_add,ih.1,zero_add]
      have hsmall : τ (P (n+1))≤0 := by
        have h : τ (P (n+1))≤τ (B (n+1)+B (n+1)) := τ.monotone
          (show P (n+1)≤B (n+1)+B (n+1) from
          sub_nonneg.mp (hnext (n+1) ▸ hBpos (n+2)))
        simpa only [map_add,hz,zero_add] using h
      exact ⟨hz,hfaith (P (n+1)) (hPproj (n+1))
        (le_antisymm hsmall (τ.map_nonneg (hPpos (n+1))))⟩
  have hstep (n : ℕ) : Polar.dyadicStep (b:H →L[ℂ] H) n=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have he : Polar.halfCut (Polar.dyadicRemainder (b:H →L[ℂ] H) i)=0 :=
      congrArg (fun a : M => (a:H →L[ℂ] H)) (hPτ i).2
    rw [he,smul_zero]
  have hnorm : ‖b‖≤0 := by
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds (x:=‖b‖))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤2⁻¹) (by norm_num))
    apply Eventually.of_forall
    intro n
    have h := Polar.dyadicStep_norm_error hb hb1 n
    change ‖(b:H →L[ℂ] H)‖≤2⁻¹^n
    simpa only [hstep,sub_zero] using h
  have hzero : b=0 := norm_le_zero_iff.mp hnorm
  have hc0 : ((c⁻¹:ℝ):ℂ)≠0 := by exact_mod_cast inv_ne_zero hc.ne'
  exact (smul_eq_zero.mp hzero).resolve_left hc0

end Kadison.ProjectionFaithfulFunctional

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

-- SquareZeroPolar
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace Topology

namespace Kadison.Polar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma partialIsometry_square_zero (T : H →L[ℂ] H) (hT : T*T=0) :
    partialIsometry T*partialIsometry T=0 := by
  let K : Submodule ℂ H := LinearMap.ker T.toLinearMap
  let : CompleteSpace K := T.isClosed_ker.completeSpace_coe
  let e : H →L[ℂ] H := K.starProjection
  have he : IsStarProjection e := isStarProjection_starProjection
  have heT : e*T=T := by
    ext x
    apply Submodule.starProjection_eq_self_iff.mpr
    exact congrArg (fun R : H →L[ℂ] H => R x) hT
  have hTe : T*e=0 := by
    ext x
    exact K.starProjection_apply_mem x
  have hTcomp : T*(1-e)=T := by rw [mul_sub,mul_one,hTe,sub_zero]
  have hsource := rightSupport_le T (1-e) he.one_sub hTcomp
  have hes : e*partialIsometry T=partialIsometry T := mul_partialIsometry_of_mul T e heT
  have hP : (rightSupport T)*(1-e)=rightSupport T :=
    ((isProjection_rightSupport T).le_iff_mul_eq_left he.one_sub).mp hsource
  have hPe : rightSupport T*e=0 := by
    rw [mul_sub,mul_one] at hP
    exact sub_eq_self.mp hP
  have hse : partialIsometry T*e=0 := by
    calc
      _=(partialIsometry T*rightSupport T)*e := by rw [rightSupport,partialIsometry_mul_initial]
      _=0 := by rw [mul_assoc,hPe,mul_zero]
  calc
    _=partialIsometry T*(e*partialIsometry T) := by rw [hes]
    _=0 := by rw [←mul_assoc,hse,zero_mul]

end Kadison.Polar

namespace Kadison.PartialIsometryOrder.Link

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {M : VonNeumannAlgebra H} {e f : H →L[ℂ] H}

lemma initial_mul_final_eq_zero (v : Link M e f) (hv : v.val*v.val=0) :
    v.initial*v.final=0 := by
  change (star v.val*v.val)*(v.val*star v.val)=0
  calc
    _=star v.val*(v.val*v.val)*star v.val := by noncomm_ring
    _=0 := by rw [hv,mul_zero,zero_mul]

lemma initial_mul_self_eq_zero (v : Link M e f) (hv : v.val*v.val=0) :
    v.initial*v.val=0 := by
  change (star v.val*v.val)*v.val=0
  rw [mul_assoc,hv,mul_zero]

lemma self_mul_final_eq_zero (v : Link M e f) (hv : v.val*v.val=0) :
    v.val*v.final=0 := by
  change v.val*(v.val*star v.val)=0
  rw [←mul_assoc,hv,zero_mul]

end Kadison.PartialIsometryOrder.Link

end

end
end

end OAI

-- SquareZeroMaximal
namespace OAI

noncomputable section

section

noncomputable section

open Filter

open scoped ComplexOrder InnerProductSpace Topology

namespace Kadison.PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev SquareZeroLink (M : VonNeumannAlgebra H) (e : H →L[ℂ] H) :=
  {v : Link M e e // v.val*v.val=0}

variable (M : VonNeumannAlgebra H) {e : H →L[ℂ] H} (he : IsStarProjection e)

include he

lemma squareZero_chain_has_upper (c : Set (SquareZeroLink M e)) (hc : IsChain (·≤·) c)
    (hne : c.Nonempty) : BddAbove c := by
  let : Nonempty c := hne.to_subtype
  let : IsDirectedOrder c := hc.directedOn.isDirectedOrder
  let ω : Ultrafilter c := Ultrafilter.of atTop
  have hω : (ω : Filter c)≤atTop := Ultrafilter.of_le atTop
  obtain ⟨W,hnW,hlim⟩ := WeakOperatorLimit.exists_ultralimit ω (fun v : c => v.val.val.val)
    1 zero_le_one (fun v => v.val.val.norm_le_one)
  have hWM : W∈M := WeakOperatorLimit.mem_vonNeumann hlim M
    (Filter.Eventually.of_forall fun v => v.val.val.mem)
  have hWe : W*e=W := by
    have h := WeakOperatorLimit.intertwine hlim e 1 (Filter.Eventually.of_forall
      fun v => by simpa only [one_mul] using v.val.val.mul_source he)
    simpa only [one_mul] using h
  have heW : e*W=W := by
    have h := WeakOperatorLimit.intertwine hlim 1 e (Filter.Eventually.of_forall
      fun v => by simpa only [mul_one] using (v.val.val.target_mul he).symm)
    simpa only [mul_one] using h.symm
  have hWv (v : c) : W*v.val.val.val=0 := by
    have hev : ∀ᶠ w : c in (ω : Filter c), v.val≤w.val :=
      (Filter.eventually_ge_atTop v).filter_mono hω
    apply WeakOperatorLimit.right_eq hlim v.val.val.val 0
    filter_upwards [hev] with w hw
    have hfix := (Link.le_def v.val.val w.val.val).mp hw |>.2
    calc
      _=w.val.val.val*(w.val.val.val*v.val.val.initial) := by rw [hfix]
      _=0 := by rw [←mul_assoc,w.val.property,zero_mul]
  have hWW : W*W=0 := by
    ext x
    apply ext_inner_right ℂ
    intro y
    have hs : ∀ v : c, inner ℂ (v.val.val.val x) (star W y)=0 := by
      intro v
      rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
      simpa only [mul_apply_eq_comp,zero_apply,inner_zero_left] using
        congrArg (fun U : H →L[ℂ] H => inner ℂ (U x) y) (hWv v)
    have hl := hlim x (star W y)
    simp only [hs] at hl
    have h := tendsto_nhds_unique hl tendsto_const_nhds
    simpa only [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
      mul_apply_eq_comp,zero_apply,inner_zero_left] using h
  let u : Link M e e :=
    { val := Polar.partialIsometry W
      mem := Polar.partialIsometry_mem_vonNeumann M hWM
      triple := Polar.partialIsometry_triple W
      source_le := by rw [Polar.partialIsometry_initial]; exact Polar.rightSupport_le W e he hWe
      target_le := Polar.leftSupport_le W e he heW }
  let u' : SquareZeroLink M e := ⟨u,Polar.partialIsometry_square_zero W hWW⟩
  refine ⟨u',?_⟩
  intro v hv
  have hev : ∀ᶠ w : c in (ω : Filter c), v≤w.val :=
    (Filter.eventually_ge_atTop (⟨v,hv⟩ : c)).filter_mono hω
  have hWext : W*v.val.initial=v.val.val := WeakOperatorLimit.right_eq hlim v.val.initial v.val.val
    (hev.mono fun w hw => (Link.le_def v.val w.val.val).mp hw |>.2)
  have hExt := Polar.partialIsometry_extends hnW v.val.triple hWext
  change v.val≤u
  apply (Link.le_def v.val u).mpr
  constructor
  · change v.val.initial ≤ star (Polar.partialIsometry W)*Polar.partialIsometry W
    rw [Polar.partialIsometry_initial]
    exact hExt.2
  · exact hExt.1

theorem exists_maximal_squareZero : ∃ v : SquareZeroLink M e, IsMax v := by
  let v0 : Link M e e :=
    { val := 0
      mem := M.zero_mem
      triple := by simp
      source_le := by simpa using he.nonneg
      target_le := by simpa using he.nonneg }
  let : Nonempty (SquareZeroLink M e) := ⟨⟨v0,by simp [v0]⟩⟩
  exact zorn_le_nonempty (squareZero_chain_has_upper M he)

end Kadison.PartialIsometryOrder

end

end
end

end OAI

-- DiffuseHalving
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace Topology

namespace Kadison.PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem diffuse_halving (M : VonNeumannAlgebra H) (hM : FactorCorner.IsFactor M)
    (hd : DiffuseProjection.HasNoMinimalProjections M)
    {e : H →L[ℂ] H} (heM : e∈M) (he : IsStarProjection e) :
    ∃ v : Link M e e, v.val*v.val=0 ∧ v.initial+v.final=e := by
  classical
  obtain ⟨v,hmax⟩ := exists_maximal_squareZero M he
  refine ⟨v.val,v.property,?_⟩
  have hpq := v.val.initial_mul_final_eq_zero v.property
  have hsum : IsStarProjection (v.val.initial+v.val.final) :=
    v.val.initial_projection.add v.val.final_projection hpq
  have hsume : v.val.initial+v.val.final≤e := by
    apply (hsum.le_iff_mul_eq_right he).mpr
    rw [mul_add,(v.val.initial_projection.le_iff_mul_eq_right he).mp v.val.source_le,
      (v.val.final_projection.le_iff_mul_eq_right he).mp v.val.target_le]
  let r := e-(v.val.initial+v.val.final)
  have hr : IsStarProjection r := hsum.sub_of_mul_eq_left he
    ((hsum.le_iff_mul_eq_left he).mp hsume)
  have hrM : r∈M := M.sub_mem heM (M.add_mem
    (M.mul_mem (M.star_mem' v.val.mem) v.val.mem)
    (M.mul_mem v.val.mem (M.star_mem' v.val.mem)))
  by_contra hn
  have hrn : r≠0 := fun hz => hn (sub_eq_zero.mp hz).symm
  obtain ⟨a,haM,ha,han,har,hle⟩ := hd r hrM hr hrn
  have hrr : IsStarProjection (r-a) := ha.sub_of_mul_eq_left hr
    ((ha.le_iff_mul_eq_left hr).mp hle)
  have hrrn : r-a≠0 := fun hz => har (sub_eq_zero.mp hz).symm
  obtain ⟨w,hwM,hwn,hwt,hwi,hwf⟩ := FactorCorner.exists_linking_partialIsometry M hM
    haM (M.sub_mem hrM haM) ha hrr han hrrn
  let w₀ : Link M a (r-a) := ⟨w,hwM,hwt,hwi,hwf⟩
  have hww : w*w=0 := by
    have har0 : a*(r-a)=0 := by
      rw [mul_sub,(ha.le_iff_mul_eq_left hr).mp hle,ha.isIdempotentElem.eq,sub_self]
    calc
      _=(w*a)*((r-a)*w) := by rw [w₀.mul_source ha,w₀.target_mul hrr]
      _=0 := by rw [mul_assoc,←mul_assoc a,har0,zero_mul,mul_zero]
  have hir : star w*w≤r := hwi.trans hle
  have hfr : w*star w≤r := hwf.trans (sub_le_self r ha.nonneg)
  let wr : Link M r r := ⟨w,hwM,hwt,hir,hfr⟩
  have hie : r≤e-v.val.initial := sub_le_sub_left
    (le_add_of_nonneg_right v.val.final_projection.nonneg) e
  have hfe : r≤e-v.val.final := sub_le_sub_left
    (le_add_of_nonneg_left v.val.initial_projection.nonneg) e
  let w' : Link M (e-v.val.initial) (e-v.val.final) :=
    ⟨w,hwM,hwt,hir.trans hie,hfr.trans hfe⟩
  have hvr : v.val.val*r=0 := by
    change v.val.val*(e-(v.val.initial+v.val.final))=0
    rw [mul_sub,mul_add,v.val.mul_source he,v.val.mul_initial,
      v.val.self_mul_final_eq_zero v.property,add_zero,sub_self]
  have hrv : r*v.val.val=0 := by
    change (e-(v.val.initial+v.val.final))*v.val.val=0
    rw [sub_mul,add_mul,v.val.target_mul he,v.val.initial_mul_self_eq_zero v.property,
      v.val.final_mul,zero_add,sub_self]
  have hvw : v.val.val*w=0 := by
    calc
      _=v.val.val*(r*w) := by rw [wr.target_mul hr]
      _=0 := by rw [←mul_assoc,hvr,zero_mul]
  have hwv : w*v.val.val=0 := by
    calc
      _=(w*r)*v.val.val := by rw [wr.mul_source hr]
      _=0 := by rw [mul_assoc,hrv,mul_zero]
  let u : SquareZeroLink M e := ⟨v.val.extend he he w',by
    change (v.val.val+w)*(v.val.val+w)=0
    rw [add_mul,mul_add,mul_add,v.property,hvw,hwv,hww,zero_add,zero_add]⟩
  have hvu : v≤u := v.val.le_extend he he w'
  have heq : u=v := le_antisymm (hmax hvu) hvu
  have hval := congrArg (fun z : SquareZeroLink M e => z.val.val) heq
  change v.val.val+w=v.val.val at hval
  exact hwn (add_left_cancel (hval.trans (add_zero v.val.val).symm))

end Kadison.PartialIsometryOrder

end

end
end

end OAI

-- OrthogonalLinkFamily
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace Topology

namespace Kadison.PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (M : VonNeumannAlgebra H) (e f : H →L[ℂ] H)

def OrthogonalLinks (S : Set (Link M e f)) : Prop :=
  S.Pairwise (fun v w => star v.val*w.val=0)

lemma exists_maximal_orthogonalLinks :
    ∃ S : Set (Link M e f),Maximal (OrthogonalLinks M e f) S := by
  apply zorn_subset
  intro c hc hchain
  refine ⟨⋃₀ c,?_,fun s hs => Set.subset_sUnion_of_mem hs⟩
  intro v hv w hw hne
  obtain ⟨s,hs,hvs⟩ := hv
  obtain ⟨t,ht,hwt⟩ := hw
  rcases hchain.total hs ht with hst|hts
  · exact hc ht (hst hvs) hwt hne
  · exact hc hs hvs (hts hwt) hne

def familySpace (S : Set (Link M e f)) : Submodule ℂ H :=
  (Submodule.span ℂ {x : H | ∃ v∈S,∃ ξ : H,v.val ξ=x}).topologicalClosure

instance (S : Set (Link M e f)) : CompleteSpace (familySpace M e f S) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

lemma familySpace_generator (S : Set (Link M e f)) {v : Link M e f} (hv : v∈S) (ξ : H) :
    v.val ξ∈familySpace M e f S :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨v,hv,ξ,rfl⟩)

lemma familySpace_invariant (S : Set (Link M e f)) {a : H →L[ℂ] H}
    (ha : a∈Set.centralizer (M : Set (H →L[ℂ] H))) :
    ∀ x∈familySpace M e f S,a x∈familySpace M e f S := by
  intro x hx
  apply closure_minimal (t:={x | a x∈familySpace M e f S}) ?_
    ((Submodule.isClosed_topologicalClosure _).preimage a.continuous) hx
  change Submodule.span ℂ {x : H | ∃ v∈S,∃ ξ : H,v.val ξ=x} ≤
    (familySpace M e f S).comap a.toLinearMap
  apply Submodule.span_le.mpr
  rintro y ⟨v,hv,ξ,rfl⟩
  have he : a (v.val ξ)=v.val (a ξ) :=
    congrArg (fun T : H →L[ℂ] H => T ξ) (ha v.val v.mem).symm
  change a (v.val ξ)∈familySpace M e f S
  rw [he]
  exact familySpace_generator M e f S hv _

lemma familySpace_projection_mem (S : Set (Link M e f)) :
    (familySpace M e f S).starProjection∈M := by
  change (familySpace M e f S).starProjection∈M.carrier
  rw [←M.centralizer_centralizer']
  intro a ha
  have hsa : star a∈Set.centralizer (M : Set (H →L[ℂ] H)) := by
    intro b hb
    simpa only [star_mul,star_star] using congrArg star (ha (star b) (M.star_mem' hb)).symm
  exact (projection_commutes_of_invariant _ a (familySpace_invariant M e f S ha)
    (familySpace_invariant M e f S hsa)).symm

lemma familySpace_projection_mul (S : Set (Link M e f)) {v : Link M e f} (hv : v∈S) :
    (familySpace M e f S).starProjection*v.val=v.val := by
  ext ξ
  exact Submodule.starProjection_eq_self_iff.mpr (familySpace_generator M e f S hv ξ)

lemma familySpace_target_mul (S : Set (Link M e f)) (hf : IsStarProjection f) :
    f*(familySpace M e f S).starProjection=(familySpace M e f S).starProjection := by
  have hfix : ∀ x∈familySpace M e f S,f x=x := by
    intro x hx
    apply closure_minimal (t:={x | f x=x}) ?_
      (isClosed_eq f.continuous continuous_id) hx
    have hspan : Submodule.span ℂ {x : H | ∃ v∈S,∃ ξ : H,v.val ξ=x} ≤
        LinearMap.ker (f-1).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro y ⟨v,hv,ξ,rfl⟩
      change f (v.val ξ)-v.val ξ=0
      rw [show f (v.val ξ)=v.val ξ from congrArg (fun T : H →L[ℂ] H => T ξ) (v.target_mul hf),sub_self]
    intro y hy
    have he := hspan hy
    exact sub_eq_zero.mp he
  ext x
  exact hfix _ ((familySpace M e f S).starProjection_apply_mem x)

theorem maximal_family_spans (hM : FactorCorner.IsFactor M)
    (heM : e∈M) (hfM : f∈M) (he : IsStarProjection e) (hf : IsStarProjection f) (hne : e≠0)
    (S : Set (Link M e f)) (hS : Maximal (OrthogonalLinks M e f) S) :
    (familySpace M e f S).starProjection=f := by
  let q := (familySpace M e f S).starProjection
  have hq : IsStarProjection q := isStarProjection_starProjection
  have hqM : q∈M := familySpace_projection_mem M e f S
  have hfq : f*q=q := familySpace_target_mul M e f S hf
  have hqf : q*f=q := by simpa only [star_mul,hq.isSelfAdjoint.star_eq,hf.isSelfAdjoint.star_eq] using congrArg star hfq
  have hr : IsStarProjection (f-q) := hq.sub_of_mul_eq_left hf hqf
  by_contra hqne
  have hrne : f-q≠0 := by
    intro hz
    exact hqne (sub_eq_zero.mp hz).symm
  obtain ⟨w,hwM,hwne,hwtr,hwsrc,hwtgt⟩ :=
    FactorCorner.exists_linking_partialIsometry M hM heM (M.sub_mem hfM hqM) he hr hne hrne
  let w' : Link M e (f-q) := ⟨w,hwM,hwtr,hwsrc,hwtgt⟩
  have hrw : (f-q)*w=w := w'.target_mul hr
  have hwf : w*star w≤f := hwtgt.trans (sub_le_self _ hq.nonneg)
  let v : Link M e f := ⟨w,hwM,hwtr,hwsrc,hwf⟩
  have hvorth (u : Link M e f) (hu : u∈S) : star u.val*w=0 := by
    have hqu : q*u.val=u.val := familySpace_projection_mul M e f S hu
    have hsuq : star u.val*q=star u.val := by
      simpa only [star_mul,hq.isSelfAdjoint.star_eq] using congrArg star hqu
    have huf : star u.val*f=star u.val := by
      simpa only [star_mul,hf.isSelfAdjoint.star_eq] using congrArg star (u.target_mul hf)
    calc
      _=star u.val*((f-q)*w) := by rw [hrw]
      _=0 := by rw [←mul_assoc,mul_sub,huf,hsuq,sub_self,zero_mul]
  have hins : OrthogonalLinks M e f (insert v S) := by
    intro a ha b hb hne'
    rcases ha with rfl|ha <;> rcases hb with rfl|hb
    · exact (hne' rfl).elim
    · simpa only [star_mul,star_star,star_zero] using congrArg star (hvorth b hb)
    · exact hvorth a ha
    · exact hS.1 ha hb hne'
  have hvS : v∈S := hS.2 hins (Set.subset_insert v S) (Set.mem_insert v S)
  have hqw : q*w=w := familySpace_projection_mul M e f S hvS
  have hqr : q*(f-q)=0 := by rw [mul_sub,hqf,hq.isIdempotentElem.eq,sub_self]
  have : q*w=0 := by calc
    _=q*((f-q)*w) := by rw [hrw]
    _=0 := by rw [←mul_assoc,hqr,zero_mul]
  exact hwne (hqw.symm.trans this)

end Kadison.PartialIsometryOrder

end

end
end

end OAI

-- OrthogonalLinkSums
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace Topology

open Filter

namespace Kadison.PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (M : VonNeumannAlgebra H) (e f : H →L[ℂ] H)

variable (S : Set (Link M e f)) (hS : OrthogonalLinks M e f S)

def finiteProjection (s : Finset S) : H →L[ℂ] H := ∑ v∈s,v.val.final

include hS

lemma family_cross {v w : S} (hne : v≠w) : star v.val.val*w.val.val=0 :=
  hS v.property w.property (fun h => hne (Subtype.ext h))

lemma family_final_cross {v w : S} (hne : v≠w) : v.val.final*w.val.final=0 := by
  change (v.val.val*star v.val.val)*(w.val.val*star w.val.val)=0
  calc
    _=v.val.val*(star v.val.val*w.val.val)*star w.val.val := by noncomm_ring
    _=0 := by rw [family_cross M e f S hS hne,mul_zero,zero_mul]

lemma finiteProjection_projection (s : Finset S) : IsStarProjection (finiteProjection M e f S s) := by
  classical
  constructor
  · change (∑ v∈s,v.val.final)*(∑ v∈s,v.val.final)=∑ v∈s,v.val.final
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.mul_sum,Finset.sum_eq_single_of_mem v hv]
    · exact v.val.final_projection.isIdempotentElem.eq
    · intro w hw hne
      exact family_final_cross M e f S hS hne.symm
  · change star (∑ v∈s,v.val.final)=∑ v∈s,v.val.final
    rw [star_sum]
    exact Finset.sum_congr rfl (fun v hv => v.val.final_projection.isSelfAdjoint.star_eq)

lemma finiteProjection_norm_le (s : Finset S) : ‖finiteProjection M e f S s‖≤1 :=
  (finiteProjection_projection M e f S hS s).norm_le _

omit hS in
lemma finiteProjection_mem (s : Finset S) : finiteProjection M e f S s∈M :=
  M.sum_mem (fun v _ => M.mul_mem v.val.mem (M.star_mem' v.val.mem))

lemma finiteProjection_mul_val (s : Finset S) {v : S} (hv : v∈s) :
    finiteProjection M e f S s*v.val.val=v.val.val := by
  classical
  rw [finiteProjection,Finset.sum_mul,Finset.sum_eq_single_of_mem v hv]
  · exact v.val.final_mul
  · intro w hw hne
    change (w.val.val*star w.val.val)*v.val.val=0
    rw [mul_assoc,family_cross M e f S hS hne,mul_zero]

omit hS in
lemma finiteProjection_target (s : Finset S) (hf : IsStarProjection f) :
    finiteProjection M e f S s*f=finiteProjection M e f S s := by
  rw [finiteProjection,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  exact (v.val.final_projection.le_iff_mul_eq_left hf).mp v.val.target_le

lemma finiteProjection_tendsto_generator (v : S) (x : H) :
    Tendsto (fun s : Finset S => finiteProjection M e f S s (v.val.val x)) atTop
      (𝓝 (v.val.val x)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({v}:Finset S)] with s hs
  exact (congrArg (fun T : H →L[ℂ] H => T x)
    (finiteProjection_mul_val M e f S hS s (hs (by simp)))).symm

lemma finiteProjection_tendsto_space {x : H} (hx : x∈familySpace M e f S) :
    Tendsto (fun s : Finset S => finiteProjection M e f S s x) atTop (𝓝 x) := by
  have hspan : ∀ y∈Submodule.span ℂ {x : H | ∃ v∈S,∃ ξ : H,v.val ξ=x},
      Tendsto (fun s : Finset S => finiteProjection M e f S s y) atTop (𝓝 y) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v,hv,ξ,rfl⟩ := hy
      exact finiteProjection_tendsto_generator M e f S hS ⟨v,hv⟩ ξ
    | zero => simpa only [map_zero] using (tendsto_const_nhds (x:=(0:H)) (f:=atTop (α:=Finset S)))
    | add x y hx hy hxlim hylim =>
      simpa only [map_add] using hxlim.add hylim
    | smul c x hx hxlim =>
      simpa only [map_smul] using hxlim.const_smul c
  have hequi : Equicontinuous (fun s : Finset S => fun x : H => finiteProjection M e f S s x) :=
    (LipschitzWith.uniformEquicontinuous _ 1 (fun s =>
      ContinuousLinearMap.lipschitzWith_of_opNorm_le (finiteProjection_norm_le M e f S hS s))).equicontinuous
  exact (hequi x).tendsto_of_mem_closure
    (continuous_id.continuousAt.mono_left inf_le_left) hspan hx

theorem finiteProjection_tendsto (hf : IsStarProjection f)
    (hspan : (familySpace M e f S).starProjection=f) (x : H) :
    Tendsto (fun s : Finset S => finiteProjection M e f S s x) atTop (𝓝 (f x)) := by
  have hx : f x∈familySpace M e f S := by
    simpa only [hspan] using (familySpace M e f S).starProjection_apply_mem x
  have ht := finiteProjection_tendsto_space M e f S hS hx
  have he (s : Finset S) : finiteProjection M e f S s (f x)=finiteProjection M e f S s x :=
    congrArg (fun T : H →L[ℂ] H => T x) (finiteProjection_target M e f S s hf)
  simpa only [he] using ht

end Kadison.PartialIsometryOrder

end

end
end

end OAI

-- PartialDecomposition
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace Topology BigOperators

open Filter

universe u

namespace Kadison.PartialIsometryOrder

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure PartialDecomposition (M : VonNeumannAlgebra H) (p : H →L[ℂ] H) where
  I : Type u
  v : I → Link M p 1
  nonzero : ∀ i,(v i).val≠0
  cross : ∀ i j,i≠j → star (v i).val*(v j).val=0
  strong : ∀ x : H,Tendsto (fun s : Finset I => (∑ i∈s,(v i).final) x) atTop (𝓝 x)

theorem exists_partialDecomposition (M : VonNeumannAlgebra H)
    (hM : FactorCorner.IsFactor M) {p : H →L[ℂ] H}
    (hpM : p∈M) (hp : IsStarProjection p) (hpn : p≠0) :
    Nonempty (PartialDecomposition M p) := by
  classical
  obtain ⟨S,hS⟩ := exists_maximal_orthogonalLinks M p 1
  let T : Set (Link M p 1) := {v | v∈S ∧ v.val≠0}
  have hTS : T⊆S := fun _ h => h.1
  have hT : OrthogonalLinks M p 1 T := fun _ hv _ hw hne => hS.1 (hTS hv) (hTS hw) hne
  have hspaces : familySpace M p 1 T=familySpace M p 1 S := by
    apply le_antisymm
    · apply Submodule.topologicalClosure_mono
      apply Submodule.span_mono
      rintro x ⟨v,hv,ξ,rfl⟩
      exact ⟨v,hTS hv,ξ,rfl⟩
    · apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.mpr
        rintro x ⟨v,hv,ξ,rfl⟩
        change v.val ξ∈familySpace M p 1 T
        by_cases hz : v.val=0
        · rw [hz]
          exact (familySpace M p 1 T).zero_mem
        · exact familySpace_generator M p 1 T ⟨hv,hz⟩ ξ
      · exact Submodule.isClosed_topologicalClosure _
  have hspan : (familySpace M p 1 T).starProjection=1 := by
    have he : (familySpace M p 1 T).starProjection=(familySpace M p 1 S).starProjection := by
      congr 1
    rw [he]
    exact maximal_family_spans M p 1 hM hpM M.one_mem hp (IsStarProjection.one _) hpn S hS
  refine ⟨⟨T,fun i => i.val,fun i => i.property.2,?_,?_⟩⟩
  · intro i j hij
    exact family_cross M p 1 T hT hij
  · intro x
    simpa only [finiteProjection,one_apply_eq_self] using
      finiteProjection_tendsto M p 1 T hT (IsStarProjection.one _) hspan x

namespace PartialDecomposition

variable {M : VonNeumannAlgebra H} {p : H →L[ℂ] H} (D : PartialDecomposition M p)

def support (s : Finset D.I) : H →L[ℂ] H := ∑ i∈s,(D.v i).final

lemma support_projection (s : Finset D.I) : IsStarProjection (D.support s) := by
  classical
  constructor
  · change D.support s*D.support s=D.support s
    rw [support,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum,Finset.sum_eq_single_of_mem i hi]
    · exact (D.v i).final_projection.isIdempotentElem.eq
    · intro j hj hne
      change ((D.v i).val*star (D.v i).val)*((D.v j).val*star (D.v j).val)=0
      calc
        _=((D.v i).val*(star (D.v i).val*(D.v j).val))*star (D.v j).val := by noncomm_ring
        _=0 := by rw [D.cross i j hne.symm,mul_zero,zero_mul]
  · change star (D.support s)=D.support s
    rw [support,star_sum]
    exact Finset.sum_congr rfl (fun i _ => (D.v i).final_projection.isSelfAdjoint.star_eq)

lemma support_norm_le (s : Finset D.I) : ‖D.support s‖≤1 :=
  (D.support_projection s).norm_le _

lemma support_tendsto (x : H) : Tendsto (fun s : Finset D.I => D.support s x) atTop (𝓝 x) :=
  D.strong x

lemma eq_zero_of_coefficients_zero {a : H →L[ℂ] H}
    (ha : ∀ i j,star (D.v i).val*a*(D.v j).val=0) : a=0 := by
  have hleft (i : D.I) : star (D.v i).val*a=0 := by
    ext x
    have he (s : Finset D.I) : (star (D.v i).val*a) (D.support s x)=0 := by
      have ht : (star (D.v i).val*a)*D.support s=0 := by
        rw [support,Finset.mul_sum]
        apply Finset.sum_eq_zero
        intro j hj
        change (star (D.v i).val*a)*((D.v j).val*star (D.v j).val)=0
        rw [←mul_assoc,ha i j,zero_mul]
      exact congrArg (fun T : H →L[ℂ] H => T x) ht
    exact tendsto_nhds_unique
      (((star (D.v i).val*a).continuous.tendsto x).comp (D.support_tendsto x))
      (by simpa only [Function.comp_def,he,zero_apply] using
        (tendsto_const_nhds : Tendsto (fun _ : Finset D.I => (0:H)) atTop (𝓝 0)))
  ext x
  have he (s : Finset D.I) : D.support s (a x)=0 := by
    have ht : D.support s*a=0 := by
      rw [support,Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro i hi
      change ((D.v i).val*star (D.v i).val)*a=0
      rw [mul_assoc,hleft i,mul_zero]
    exact congrArg (fun T : H →L[ℂ] H => T x) ht
  exact tendsto_nhds_unique (D.support_tendsto (a x))
    (by simpa only [Function.comp_def,he,zero_apply] using
      (tendsto_const_nhds : Tendsto (fun _ : Finset D.I => (0:H)) atTop (𝓝 0)))

lemma eq_of_coefficients_eq {a b : H →L[ℂ] H}
    (h : ∀ i j,star (D.v i).val*a*(D.v j).val=star (D.v i).val*b*(D.v j).val) : a=b := by
  apply sub_eq_zero.mp
  apply D.eq_zero_of_coefficients_zero
  intro i j
  rw [mul_sub,sub_mul,h i j,sub_self]

end PartialDecomposition

end Kadison.PartialIsometryOrder

end

end
end

end OAI

-- OrthogonalCountability
namespace OAI

noncomputable section

section

noncomputable section

open scoped InnerProductSpace

namespace Kadison

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [TopologicalSpace.SeparableSpace H]

theorem countable_orthogonal_family {I : Type*} (v : I → H)
    (hne : ∀ i,v i≠0) (hortho : ∀ i j,i≠j → inner ℂ (v i) (v j)=0) : Countable I := by
  let B : I → Set H := fun i => Metric.ball (v i) (‖v i‖/2)
  have hdis : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hi : dist x (v i)<‖v i‖/2 := hxi
    have hj : dist x (v j)<‖v j‖/2 := hxj
    have hd := dist_triangle (v i) x (v j)
    rw [dist_comm (v i) x] at hd
    have hd' : ‖v i-v j‖ < (‖v i‖+‖v j‖)/2 := by
      rw [←dist_eq_norm]
      linarith
    have hs : ‖v i-v j‖^2=‖v i‖^2+‖v j‖^2 := by
      rw [@norm_sub_sq ℂ,hortho i j hij]
      simp
    have hs' := sq_nonneg (‖v i‖-‖v j‖)
    have hn := norm_pos_iff.mpr (hne i)
    have hn' := norm_pos_iff.mpr (hne j)
    nlinarith [norm_nonneg (v i-v j)]
  exact hdis.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨v i, Metric.mem_ball_self (by exact div_pos (norm_pos_iff.mpr (hne i)) (by norm_num))⟩)

end Kadison

end

end
end

end OAI

-- PartialDecompositionCountable
namespace OAI

noncomputable section

section

noncomputable section

open scoped InnerProductSpace

namespace Kadison.PartialIsometryOrder.PartialDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

variable {M : VonNeumannAlgebra H} {p : H →L[ℂ] H} (D : PartialDecomposition M p)

theorem countable : Countable D.I := by
  have hx (i : D.I) : ∃ x : H,(D.v i).val x≠0 := by
    by_contra hn
    push Not at hn
    exact D.nonzero i (ContinuousLinearMap.ext hn)
  choose x hx using hx
  apply Kadison.countable_orthogonal_family (fun i => (D.v i).val (x i)) hx
  intro i j hij
  rw [←ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (x i) ((star (D.v i).val*(D.v j).val) (x j))=0
  rw [D.cross i j hij]
  simp

end Kadison.PartialIsometryOrder.PartialDecomposition

end

end
end

end OAI

-- FiniteCancellation
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace

namespace Kadison.PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def IsFiniteAlgebra (M : VonNeumannAlgebra H) : Prop :=
  ∀ v∈M,star v*v=1 → v*star v=1

lemma IsFiniteAlgebra.coisometry {M : VonNeumannAlgebra H} (hM : IsFiniteAlgebra M)
    {v : H →L[ℂ] H} (hv : v∈M) (h : v*star v=1) : star v*v=1 := by
  simpa only [star_star] using hM (star v) (M.star_mem' hv) (by simpa only [star_star] using h)

lemma finite_corner_cancel {M : VonNeumannAlgebra H} (hM : IsFiniteAlgebra M)
    {e : H →L[ℂ] H} (heM : e∈M) (he : IsStarProjection e)
    (v : Link M e e) (hve : v.initial=e) : v.final=e := by
  let r := 1-e
  have hr : IsStarProjection r := he.one_sub
  have hvr : v.val*r=0 := by
    change v.val*(1-e)=0
    rw [mul_sub,mul_one,v.mul_source he,sub_self]
  have hrv : r*v.val=0 := by
    change (1-e)*v.val=0
    rw [sub_mul,one_mul,v.target_mul he,sub_self]
  have hsvr : star v.val*r=0 := by
    simpa only [star_mul,hr.isSelfAdjoint.star_eq,star_zero] using congrArg star hrv
  have hrsv : r*star v.val=0 := by
    simpa only [star_mul,hr.isSelfAdjoint.star_eq,star_zero] using congrArg star hvr
  have hi : star (v.val+r)*(v.val+r)=1 := by
    rw [star_add,hr.isSelfAdjoint.star_eq,add_mul,mul_add,mul_add,hsvr,hrv,
      hr.isIdempotentElem.eq,add_zero,zero_add]
    change v.initial+(1-e)=1
    rw [hve]; abel
  have hf := hM (v.val+r) (M.add_mem v.mem (M.sub_mem M.one_mem heM)) hi
  rw [star_add,hr.isSelfAdjoint.star_eq,add_mul,mul_add,mul_add,hvr,hrsv,
    hr.isIdempotentElem.eq,add_zero,zero_add] at hf
  change v.final+(1-e)=1 at hf
  have := congrArg (fun x : H →L[ℂ] H => x-(1-e)) hf
  have hc : (1 : H →L[ℂ] H)-(1-e)=e := by abel
  simpa only [add_sub_cancel_right,hc] using this

namespace Link

variable {M : VonNeumannAlgebra H} {e f : H →L[ℂ] H}

lemma extend_initial (v : Link M e f) (he : IsStarProjection e) (hf : IsStarProjection f)
    (w : Link M (e-v.initial) (f-v.final)) : (v.extend he hf w).initial=v.initial+w.initial := by
  obtain ⟨hvw,_⟩ := v.residual_cross he hf w
  have hwv : star w.val*v.val=0 := by simpa only [star_mul,star_star,star_zero] using congrArg star hvw
  change star (v.val+w.val)*(v.val+w.val)=v.initial+w.initial
  simp only [star_add,add_mul,mul_add,hvw,hwv,add_zero,zero_add,initial]

lemma extend_final (v : Link M e f) (he : IsStarProjection e) (hf : IsStarProjection f)
    (w : Link M (e-v.initial) (f-v.final)) : (v.extend he hf w).final=v.final+w.final := by
  obtain ⟨_,hvw⟩ := v.residual_cross he hf w
  have hwv : w.val*star v.val=0 := by simpa only [star_mul,star_star,star_zero] using congrArg star hvw
  change (v.val+w.val)*star (v.val+w.val)=v.final+w.final
  simp only [star_add,add_mul,mul_add,hvw,hwv,add_zero,zero_add,final]

end Link

theorem finite_unitary_extension (M : VonNeumannAlgebra H)
    (hfac : FactorCorner.IsFactor M) (hfin : IsFiniteAlgebra M)
    {p q : H →L[ℂ] H} (hpM : p∈M) (hqM : q∈M)
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (v : Link M p q) (hvi : v.initial=p) (hvf : v.final=q) :
    ∃ u∈M,star u*u=1 ∧ u*star u=1 ∧ u*p=v.val := by
  let b : Link M 1 1 := ⟨v.val,v.mem,v.triple,v.source_le.trans hp.le_one,v.target_le.trans hq.le_one⟩
  have hbi : b.initial=p := hvi
  have hbf : b.final=q := hvf
  have hiM : 1-b.initial∈M := by rw [hbi]; exact M.sub_mem M.one_mem hpM
  have hfM : 1-b.final∈M := by rw [hbf]; exact M.sub_mem M.one_mem hqM
  obtain ⟨w,hw⟩ := factor_comparison M hfac hiM hfM
    (b.residual_source_projection (IsStarProjection.one _))
    (b.residual_target_projection (IsStarProjection.one _))
  let z := b.extend (IsStarProjection.one _) (IsStarProjection.one _) w
  have hz : z.initial=1 ∧ z.final=1 := by
    rcases hw with hw|hw
    · have he : z.initial=1 := by
        rw [show z.initial=b.initial+w.initial from b.extend_initial _ _ w,hw]; abel
      exact ⟨he,hfin z.val z.mem he⟩
    · have he : z.final=1 := by
        rw [show z.final=b.final+w.final from b.extend_final _ _ w,hw]; abel
      exact ⟨hfin.coisometry z.mem he,he⟩
  refine ⟨z.val,z.mem,hz.1,hz.2,?_⟩
  simpa only [hbi] using (b.le_extend (IsStarProjection.one _) (IsStarProjection.one _) w).2

end Kadison.PartialIsometryOrder

end

end
end

end OAI

-- ProperIsometryReplicas
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace

namespace Kadison.PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure Replicas (M : VonNeumannAlgebra H) (r : H →L[ℂ] H) where
  a : ℕ → H →L[ℂ] H
  mem : ∀ n,a n∈M
  initial : ∀ n,star (a n)*a n=r
  cross : ∀ n m,n≠m → star (a n)*a m=0
  source : ∀ n,a n*r=a n

theorem nonfinite_replicas (M : VonNeumannAlgebra H) (hfin : ¬IsFiniteAlgebra M) :
    ∃ r,r∈M ∧ IsStarProjection r ∧ r≠0 ∧ Nonempty (Replicas M r) := by
  classical
  simp only [IsFiniteAlgebra,not_forall] at hfin
  obtain ⟨v,hvM,hvi,hvn⟩ := hfin
  have hq : IsStarProjection (v*star v) := by
    constructor
    · change (v*star v)*(v*star v)=v*star v
      calc
        _=v*(star v*v)*star v := by noncomm_ring
        _=v*star v := by rw [hvi,mul_one]
    · exact IsSelfAdjoint.mul_star_self v
  let r : H →L[ℂ] H := 1-v*star v
  have hr : IsStarProjection r := hq.one_sub
  have hrn : r≠0 := by
    intro h
    exact hvn (sub_eq_zero.mp h).symm
  have hsvr : star v*r=0 := by
    change star v*(1-v*star v)=0
    rw [mul_sub,mul_one,←mul_assoc,hvi,one_mul,sub_self]
  have hrvs : r*v=0 := by
    simpa only [star_mul,hr.isSelfAdjoint.star_eq,star_star,star_zero] using congrArg star hsvr
  have hwords (n m : ℕ) : star (v^n*r)*(v^m*r)=if n=m then r else 0 := by
    induction n generalizing m with
    | zero =>
      cases m with
      | zero => simpa [hr.isSelfAdjoint.star_eq] using hr.isIdempotentElem.eq
      | succ m =>
        simp only [pow_zero,one_mul,pow_succ',Nat.zero_ne_add_one,ite_false,hr.isSelfAdjoint.star_eq]
        rw [show r*(v*v^m*r)=(r*v)*(v^m*r) by noncomm_ring,hrvs,zero_mul]
    | succ n ih =>
      cases m with
      | zero =>
        simp only [pow_zero,one_mul,pow_succ',Nat.add_one_ne_zero,ite_false,star_mul]
        rw [show star r*(star (v^n)*star v)*r=star r*star (v^n)*(star v*r) by noncomm_ring,hsvr,mul_zero]
      | succ m =>
        rw [pow_succ',pow_succ',star_mul,star_mul]
        rw [show star r*(star (v^n)*star v)*(v*v^m*r)=star (v^n*r)*(star v*v)*(v^m*r) by
          rw [star_mul]; noncomm_ring,hvi,mul_one,ih]
        simp
  refine ⟨r,M.sub_mem M.one_mem (M.mul_mem hvM (M.star_mem' hvM)),hr,hrn,
    ⟨⟨fun n => v^n*r,?_,?_,?_,?_⟩⟩⟩
  · intro n
    exact M.mul_mem (M.pow_mem hvM n) (M.sub_mem M.one_mem (M.mul_mem hvM (M.star_mem' hvM)))
  · intro n
    simpa using hwords n n
  · intro n m hnm
    simpa only [if_neg hnm] using hwords n m
  · intro n
    rw [mul_assoc,hr.isIdempotentElem.eq]

end Kadison.PartialIsometryOrder

end

end
end

end OAI

-- ReplicaPacking
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace Topology BigOperators

open Filter

namespace Kadison.PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace PartialDecomposition

variable {M : VonNeumannAlgebra H} {r : H →L[ℂ] H}

variable (D : PartialDecomposition M r) (R : Replicas M r) (hr : IsStarProjection r)

def finitePacking (f : D.I → ℕ) (s : Finset D.I) : H →L[ℂ] H :=
  ∑ i∈s,R.a (f i)*star (D.v i).val

include hr in
lemma finitePacking_star_mul (f : D.I → ℕ) (hf : Function.Injective f) (s : Finset D.I) :
    star (D.finitePacking R f s)*D.finitePacking R f s=D.support s := by
  classical
  rw [finitePacking,star_sum,Finset.sum_mul,support]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum,Finset.sum_eq_single_of_mem i hi]
  · simp only [star_mul,star_star]
    calc
      _=((D.v i).val*(star (R.a (f i))*R.a (f i)))*star (D.v i).val := by noncomm_ring
      _=(D.v i).final := by rw [R.initial,(D.v i).mul_source hr]; rfl
  · intro j hj hne
    simp only [star_mul,star_star]
    calc
      _=((D.v i).val*(star (R.a (f i))*R.a (f j)))*star (D.v j).val := by noncomm_ring
      _=0 := by rw [R.cross (f i) (f j) (fun h => hne (hf h).symm),mul_zero,zero_mul]

include hr in
lemma finitePacking_norm_le (f : D.I → ℕ) (hf : Function.Injective f) (s : Finset D.I) :
    ‖D.finitePacking R f s‖≤1 := by
  have he := D.support_norm_le s
  rw [←D.finitePacking_star_mul R hr f hf s,CStarRing.norm_star_mul_self] at he
  nlinarith [norm_nonneg (D.finitePacking R f s)]

lemma finitePacking_mul_val (f : D.I → ℕ) (s : Finset D.I) {i : D.I} (hi : i∈s) :
    D.finitePacking R f s*(D.v i).val=R.a (f i)*(D.v i).initial := by
  classical
  rw [finitePacking,Finset.sum_mul,Finset.sum_eq_single_of_mem i hi,mul_assoc]
  · rfl
  · intro j hj hne
    rw [mul_assoc,D.cross j i hne,mul_zero]

include hr in
theorem exists_packing (f : D.I → ℕ) (hf : Function.Injective f) :
    ∃ W : H →L[ℂ] H,W∈M ∧ ∀ i,W*(D.v i).val=R.a (f i)*(D.v i).initial := by
  classical
  let ω : Ultrafilter (Finset D.I) := Ultrafilter.of atTop
  have hω : (ω : Filter (Finset D.I))≤atTop := Ultrafilter.of_le _
  obtain ⟨W,hW,hlim⟩ := WeakOperatorLimit.exists_ultralimit ω (D.finitePacking R f) 1
    (by norm_num) (D.finitePacking_norm_le R hr f hf)
  have hWM : W∈M := WeakOperatorLimit.mem_vonNeumann hlim M
    (Eventually.of_forall fun s => M.sum_mem (fun i _ =>
      M.mul_mem (R.mem (f i)) (M.star_mem' (D.v i).mem)))
  refine ⟨W,hWM,?_⟩
  intro i
  apply WeakOperatorLimit.right_eq hlim (D.v i).val (R.a (f i)*(D.v i).initial)
  filter_upwards [hω (eventually_ge_atTop ({i}:Finset D.I))] with s hs
  exact D.finitePacking_mul_val R f s (i:=i) (hs (Finset.mem_singleton_self i))

include hr in
lemma packing_isometry (f : D.I → ℕ) (hf : Function.Injective f)
    {W : H →L[ℂ] H} (hW : ∀ i,W*(D.v i).val=R.a (f i)*(D.v i).initial) : star W*W=1 := by
  apply D.eq_of_coefficients_eq
  intro i j
  calc
    star (D.v i).val*(star W*W)*(D.v j).val=star (W*(D.v i).val)*(W*(D.v j).val) := by
      rw [star_mul]; noncomm_ring
    _=star (R.a (f i)*(D.v i).initial)*(R.a (f j)*(D.v j).initial) := by rw [hW i,hW j]
    _=star (D.v i).val*(D.v j).val := by
      rw [star_mul,(D.v i).initial_projection.isSelfAdjoint.star_eq]
      rw [show (D.v i).initial*star (R.a (f i))*(R.a (f j)*(D.v j).initial)=
        (D.v i).initial*(star (R.a (f i))*R.a (f j))*(D.v j).initial by noncomm_ring]
      by_cases hij : i=j
      · subst j
        rw [R.initial,((D.v i).initial_projection.le_iff_mul_eq_left hr).mp (D.v i).source_le,
          (D.v i).initial_projection.isIdempotentElem.eq]
        rfl
      · rw [R.cross (f i) (f j) (fun h => hij (hf h)),mul_zero,zero_mul,D.cross i j hij]
    _=star (D.v i).val*1*(D.v j).val := by rw [mul_one]

lemma packings_orthogonal (f g : D.I → ℕ) (hfg : ∀ i j,f i≠g j)
    {W V : H →L[ℂ] H} (hW : ∀ i,W*(D.v i).val=R.a (f i)*(D.v i).initial)
    (hV : ∀ i,V*(D.v i).val=R.a (g i)*(D.v i).initial) : star W*V=0 := by
  apply D.eq_zero_of_coefficients_zero
  intro i j
  calc
    _=star (W*(D.v i).val)*(V*(D.v j).val) := by rw [star_mul]; noncomm_ring
    _=star (R.a (f i)*(D.v i).initial)*(R.a (g j)*(D.v j).initial) := by rw [hW i,hV j]
    _=star (D.v i).initial*(star (R.a (f i))*R.a (g j))*(D.v j).initial := by
      rw [star_mul]; noncomm_ring
    _=0 := by rw [R.cross _ _ (hfg i j),mul_zero,zero_mul]

end PartialDecomposition

end Kadison.PartialIsometryOrder

end

end
end

end OAI

-- FiniteNoReplicas
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace

namespace Kadison.PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

theorem finite_no_replicas (M : VonNeumannAlgebra H)
    (hfac : FactorCorner.IsFactor M) (hfin : IsFiniteAlgebra M)
    {r : H →L[ℂ] H} (hrM : r∈M) (hr : IsStarProjection r) (hrn : r≠0)
    (R : Replicas M r) : False := by
  classical
  obtain ⟨D⟩ := exists_partialDecomposition M hfac hrM hr hrn
  have := D.countable
  obtain ⟨e,he⟩ := Countable.exists_injective_nat (D.I × Bool)
  let f : D.I → ℕ := fun i => e (i,false)
  let g : D.I → ℕ := fun i => e (i,true)
  have hf : Function.Injective f := fun i j h => (Prod.mk.inj (he h)).1
  have hg : Function.Injective g := fun i j h => (Prod.mk.inj (he h)).1
  have hfg : ∀ i j,f i≠g j := by
    intro i j hij
    have := (Prod.mk.inj (he hij)).2
    contradiction
  obtain ⟨s,hs,hsv⟩ := D.exists_packing R hr f hf
  obtain ⟨t,ht,htv⟩ := D.exists_packing R hr g hg
  have hsi : star s*s=1 := D.packing_isometry R hr f hf hsv
  have hti : star t*t=1 := D.packing_isometry R hr g hg htv
  have hst : star s*t=0 := D.packings_orthogonal R f g hfg hsv htv
  have hsf : s*star s=1 := hfin s hs hsi
  have htz : t=0 := by
    calc
      t=(s*star s)*t := by rw [hsf,one_mul]
      _=0 := by rw [mul_assoc,hst,mul_zero]
  have hone : (1 : H →L[ℂ] H)=0 := by simpa only [htz,mul_zero] using hti.symm
  exact hrn (by simpa only [mul_one,mul_zero] using congrArg (fun z : H →L[ℂ] H => r*z) hone)

end Kadison.PartialIsometryOrder

end

end
end

end OAI

-- ProjectionEquivalence
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace

namespace Kadison.PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def SubEquivalent (M : VonNeumannAlgebra H) (e f : H →L[ℂ] H) : Prop :=
  ∃ v : Link M e f, v.initial=e

def Equivalent (M : VonNeumannAlgebra H) (e f : H →L[ℂ] H) : Prop :=
  ∃ v : Link M e f, v.initial=e ∧ v.final=f

namespace Link

variable {M : VonNeumannAlgebra H} {e f g : H →L[ℂ] H}

def adjoint (v : Link M e f) : Link M f e :=
  ⟨star v.val,M.star_mem' v.mem,by
    simpa only [star_mul,star_star,←mul_assoc] using congrArg star v.triple,
    by simpa only [star_star] using v.target_le,
    by simpa only [star_star] using v.source_le⟩

@[simp] lemma adjoint_initial (v : Link M e f) : v.adjoint.initial=v.final := by
  simp only [initial,final,adjoint,star_star]

@[simp] lemma adjoint_final (v : Link M e f) : v.adjoint.final=v.initial := by
  simp only [initial,final,adjoint,star_star]

def compFull (w : Link M f g) (v : Link M e f)
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (hvi : v.initial=e) (hwi : w.initial=f) : Link M e g := by
  have hi : star (w.val*v.val)*(w.val*v.val)=e := by
    rw [star_mul,mul_assoc,←mul_assoc (star w.val),←Link.initial,hwi,v.target_mul hf,←Link.initial,hvi]
  have ht : (w.val*v.val)*star (w.val*v.val)*(w.val*v.val)=w.val*v.val := by
    rw [mul_assoc,hi,mul_assoc,v.mul_source he]
  have hfin : IsStarProjection ((w.val*v.val)*star (w.val*v.val)) := by
    refine ⟨?_,IsSelfAdjoint.mul_star_self _⟩
    change ((w.val*v.val)*star (w.val*v.val))*((w.val*v.val)*star (w.val*v.val))=_
    rw [←mul_assoc,ht]
  have hle : (w.val*v.val)*star (w.val*v.val)≤w.final := by
    apply (hfin.le_iff_mul_eq_right w.final_projection).mpr
    change (w.val*star w.val)*((w.val*v.val)*star (w.val*v.val))=_
    rw [←mul_assoc,←mul_assoc,w.triple]
  exact ⟨w.val*v.val,M.mul_mem w.mem v.mem,ht,hi.le,hle.trans w.target_le⟩

@[simp] lemma compFull_initial (w : Link M f g) (v : Link M e f)
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (hvi : v.initial=e) (hwi : w.initial=f) :
    (w.compFull v he hf hvi hwi).initial=e := by
  change star (w.val*v.val)*(w.val*v.val)=e
  rw [star_mul,mul_assoc,←mul_assoc (star w.val),←Link.initial,hwi,v.target_mul hf,←Link.initial,hvi]

lemma compFull_final (w : Link M f g) (v : Link M e f)
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (hvi : v.initial=e) (hwi : w.initial=f) (hvf : v.final=f) :
    (w.compFull v he hf hvi hwi).final=w.final := by
  change (w.val*v.val)*star (w.val*v.val)=w.val*star w.val
  rw [star_mul,mul_assoc,←mul_assoc v.val,←Link.final,hvf,←mul_assoc,w.mul_source hf]

end Link

lemma subEquivalent_of_le {M : VonNeumannAlgebra H} {e f : H →L[ℂ] H}
    (heM : e∈M) (he : IsStarProjection e) (hef : e≤f) : SubEquivalent M e f := by
  have hi : star e*e=e := by rw [he.isSelfAdjoint.star_eq,he.isIdempotentElem.eq]
  refine ⟨⟨e,heM,?_,by rw [hi],?_⟩,hi⟩
  · rw [he.isSelfAdjoint.star_eq,he.isIdempotentElem.eq,he.isIdempotentElem.eq]
  · rwa [he.isSelfAdjoint.star_eq,he.isIdempotentElem.eq]

lemma equivalent_refl {M : VonNeumannAlgebra H} {e : H →L[ℂ] H}
    (heM : e∈M) (he : IsStarProjection e) : Equivalent M e e := by
  
  have hi : star e*e=e := by rw [he.isSelfAdjoint.star_eq,he.isIdempotentElem.eq]
  exact ⟨⟨e,heM,by rw [he.isSelfAdjoint.star_eq,he.isIdempotentElem.eq,he.isIdempotentElem.eq],
    hi.le,by simp only [he.isSelfAdjoint.star_eq,he.isIdempotentElem.eq,le_refl]⟩,
    hi,by simp only [Link.final,he.isSelfAdjoint.star_eq,he.isIdempotentElem.eq]⟩

lemma Equivalent.symm {M : VonNeumannAlgebra H} {e f : H →L[ℂ] H}
    (h : Equivalent M e f) : Equivalent M f e := by
  obtain ⟨v,hi,hf⟩ := h
  exact ⟨v.adjoint,by simpa using hf,by simpa using hi⟩

lemma Equivalent.subEquivalent {M : VonNeumannAlgebra H} {e f : H →L[ℂ] H}
    (h : Equivalent M e f) : SubEquivalent M e f := by
  obtain ⟨v,hi,_⟩ := h
  exact ⟨v,hi⟩

lemma SubEquivalent.trans {M : VonNeumannAlgebra H} {e f g : H →L[ℂ] H}
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (h : SubEquivalent M e f) (k : SubEquivalent M f g) : SubEquivalent M e g := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,hw⟩ := k
  exact ⟨w.compFull v he hf hv hw,w.compFull_initial v he hf hv hw⟩

lemma Equivalent.trans {M : VonNeumannAlgebra H} {e f g : H →L[ℂ] H}
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (h : Equivalent M e f) (k : Equivalent M f g) : Equivalent M e g := by
  obtain ⟨v,hvi,hvf⟩ := h
  obtain ⟨w,hwi,hwf⟩ := k
  exact ⟨w.compFull v he hf hvi hwi,w.compFull_initial v he hf hvi hwi,
    (w.compFull_final v he hf hvi hwi hvf).trans hwf⟩

lemma factor_subEquivalent_total (M : VonNeumannAlgebra H)
    (hfac : FactorCorner.IsFactor M) {e f : H →L[ℂ] H}
    (heM : e∈M) (hfM : f∈M) (he : IsStarProjection e) (hf : IsStarProjection f) :
    SubEquivalent M e f ∨ SubEquivalent M f e := by
  obtain ⟨v,hv⟩ := factor_comparison M hfac heM hfM he hf
  rcases hv with hv|hv
  · exact Or.inl ⟨v,hv⟩
  · exact Or.inr ⟨v.adjoint,by simpa using hv⟩

lemma finite_subEquivalent_antisymm_of_le {M : VonNeumannAlgebra H}
    (hfin : IsFiniteAlgebra M) {e f : H →L[ℂ] H}
    (hfM : f∈M) (hf : IsStarProjection f) (hef : e≤f)
    (hfe : SubEquivalent M f e) : e=f := by
  obtain ⟨v,hvi⟩ := hfe
  let w : Link M f f := ⟨v.val,v.mem,v.triple,v.source_le,v.target_le.trans hef⟩
  have hwf : w.final=f := finite_corner_cancel hfin hfM hf w hvi
  apply le_antisymm hef
  exact hwf ▸ v.target_le

end Kadison.PartialIsometryOrder

end

end
end

end OAI

-- DyadicCuts
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace

namespace Kadison.PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure ProjectionIn (M : VonNeumannAlgebra H) where
  val : H →L[ℂ] H
  mem : val∈M
  projection : IsStarProjection val

namespace DyadicCuts

variable (M : VonNeumannAlgebra H) (hfac : FactorCorner.IsFactor M)
    (hd : DiffuseProjection.HasNoMinimalProjections M)

def half (e : ProjectionIn M) : Link M e.val e.val :=
  (diffuse_halving M hfac hd e.mem e.projection).choose

lemma half_square (e : ProjectionIn M) : (half M hfac hd e).val*(half M hfac hd e).val=0 :=
  (diffuse_halving M hfac hd e.mem e.projection).choose_spec.1

lemma half_sum (e : ProjectionIn M) :
    (half M hfac hd e).initial+(half M hfac hd e).final=e.val :=
  (diffuse_halving M hfac hd e.mem e.projection).choose_spec.2

def next (e : ProjectionIn M) : ProjectionIn M :=
  ⟨(half M hfac hd e).initial,
    M.mul_mem (M.star_mem' (half M hfac hd e).mem) (half M hfac hd e).mem,
    (half M hfac hd e).initial_projection⟩

def cut : ℕ → ProjectionIn M
  | 0 => ⟨1,M.one_mem,IsStarProjection.one _⟩
  | n+1 => next M hfac hd (cut n)

def link (n : ℕ) := half M hfac hd (cut M hfac hd n)

def side (n : ℕ) : H →L[ℂ] H := (link M hfac hd n).final

lemma cut_succ (n : ℕ) : (cut M hfac hd (n+1)).val=(link M hfac hd n).initial := rfl

lemma side_projection (n : ℕ) : IsStarProjection (side M hfac hd n) :=
  (link M hfac hd n).final_projection

lemma side_mem (n : ℕ) : side M hfac hd n∈M :=
  M.mul_mem (link M hfac hd n).mem (M.star_mem' (link M hfac hd n).mem)

lemma side_le (n : ℕ) : side M hfac hd n≤(cut M hfac hd n).val :=
  (link M hfac hd n).target_le

lemma cut_antitone : Antitone (fun n => (cut M hfac hd n).val) := by
  apply antitone_nat_of_succ_le
  intro n
  exact (link M hfac hd n).source_le

lemma cut_succ_add_side (n : ℕ) :
    (cut M hfac hd (n+1)).val+side M hfac hd n=(cut M hfac hd n).val :=
  half_sum M hfac hd (cut M hfac hd n)

lemma side_mul_cut_succ (n : ℕ) :
    side M hfac hd n*(cut M hfac hd (n+1)).val=0 := by
  have h := (link M hfac hd n).initial_mul_final_eq_zero
    (half_square M hfac hd (cut M hfac hd n))
  change (cut M hfac hd (n+1)).val*side M hfac hd n=0 at h
  simpa only [star_mul,(side_projection M hfac hd n).isSelfAdjoint.star_eq,
    (cut M hfac hd (n+1)).projection.isSelfAdjoint.star_eq,star_zero] using congrArg star h

lemma side_mul_side_of_lt {n m : ℕ} (hnm : n < m) : side M hfac hd n*side M hfac hd m=0 := by
  have hle : side M hfac hd m≤(cut M hfac hd (n+1)).val :=
    (side_le M hfac hd m).trans (cut_antitone M hfac hd (Nat.succ_le_of_lt hnm))
  have he := ((side_projection M hfac hd m).le_iff_mul_eq_right
    (cut M hfac hd (n+1)).projection).mp hle
  calc
    _=side M hfac hd n*((cut M hfac hd (n+1)).val*side M hfac hd m) := by rw [he]
    _=0 := by rw [←mul_assoc,side_mul_cut_succ,zero_mul]

lemma side_cross (n m : ℕ) (hne : n≠m) : side M hfac hd n*side M hfac hd m=0 := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact side_mul_side_of_lt M hfac hd h
  · simpa only [star_mul,(side_projection M hfac hd n).isSelfAdjoint.star_eq,
      (side_projection M hfac hd m).isSelfAdjoint.star_eq,star_zero] using
      congrArg star (side_mul_side_of_lt M hfac hd h)

theorem exists_subEquivalent [TopologicalSpace.SeparableSpace H]
    (hfin : IsFiniteAlgebra M) {e : H →L[ℂ] H}
    (heM : e∈M) (he : IsStarProjection e) (hen : e≠0) :
    ∃ n,SubEquivalent M (cut M hfac hd n).val e := by
  classical
  by_contra hn
  push Not at hn
  have hrev (n : ℕ) : SubEquivalent M e (cut M hfac hd n).val := by
    exact (factor_subEquivalent_total M hfac heM (cut M hfac hd n).mem
      he (cut M hfac hd n).projection).resolve_right (hn n)
  choose v hv using hrev
  let b (n : ℕ) : Link M (cut M hfac hd (n+1)).val (side M hfac hd n) :=
    ⟨(link M hfac hd n).val,(link M hfac hd n).mem,(link M hfac hd n).triple,le_rfl,le_rfl⟩
  let a (n : ℕ) : Link M e (side M hfac hd n) :=
    (b n).compFull (v (n+1)) he (cut M hfac hd (n+1)).projection (hv (n+1)) rfl
  have hai (n : ℕ) : (a n).initial=e :=
    (b n).compFull_initial (v (n+1)) he (cut M hfac hd (n+1)).projection (hv (n+1)) rfl
  have hac (n m : ℕ) (hne : n≠m) : star (a n).val*(a m).val=0 := by
    have hl : star (a n).val*side M hfac hd n=star (a n).val := by
      simpa only [star_mul,(side_projection M hfac hd n).isSelfAdjoint.star_eq] using
        congrArg star ((a n).target_mul (side_projection M hfac hd n))
    calc
      _=(star (a n).val*side M hfac hd n)*(side M hfac hd m*(a m).val) := by
        rw [hl,(a m).target_mul (side_projection M hfac hd m)]
      _=star (a n).val*(side M hfac hd n*side M hfac hd m)*(a m).val := by noncomm_ring
      _=0 := by rw [side_cross M hfac hd n m hne,mul_zero,zero_mul]
  exact finite_no_replicas M hfac hfin heM he hen
    ⟨fun n => (a n).val,fun n => (a n).mem,hai,hac,fun n => (a n).mul_source he⟩

end DyadicCuts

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

-- EqualProjectionPartition
namespace OAI

noncomputable section

section

noncomputable section


open scoped ComplexOrder InnerProductSpace BigOperators

namespace Kadison.PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure EqualPartition (M : VonNeumannAlgebra H) (ι : Type*) [Fintype ι] where
  base : H →L[ℂ] H
  base_mem : base∈M
  base_projection : IsStarProjection base
  v : ι → H →L[ℂ] H
  mem : ∀ i,v i∈M
  initial : ∀ i,star (v i)*v i=base
  source : ∀ i,v i*base=v i
  cross : ∀ i j,i≠j → star (v i)*v j=0
  total : ∑ i,v i*star (v i)=1

namespace EqualPartition

variable {M : VonNeumannAlgebra H} {ι : Type*} [Fintype ι]

variable (D : EqualPartition M ι)

local instance : DecidableEq ι := Classical.decEq ι

lemma triple (i : ι) : D.v i*star (D.v i)*D.v i=D.v i := by
  rw [mul_assoc,D.initial,D.source]

lemma final_projection (i : ι) : IsStarProjection (D.v i*star (D.v i)) :=
  ⟨by change (D.v i*star (D.v i))*(D.v i*star (D.v i))=D.v i*star (D.v i)
      rw [←mul_assoc,D.triple],IsSelfAdjoint.mul_star_self _⟩

lemma final_cross (i j : ι) (hij : i≠j) :
    (D.v i*star (D.v i))*(D.v j*star (D.v j))=0 := by
  rw [mul_assoc,←mul_assoc (star (D.v i)),D.cross i j hij,zero_mul,mul_zero]

def matrixHom : Matrix ι ι ℂ →⋆ₐ[ℂ] M := by
  classical
  let q : M := ⟨D.base,D.base_mem⟩
  let v : ι → M := fun i => ⟨D.v i,D.mem i⟩
  let p : ι → M := fun i => v i*star (v i)
  exact MatrixUnits.ofPartialIsometries q p v
    (fun i => Subtype.ext (D.initial i)) (fun _ => rfl)
    (fun i => Subtype.ext (D.source i)) (fun i => Subtype.ext (D.triple i))
    (fun i => IsSelfAdjoint.star_eq (IsSelfAdjoint.mul_star_self (v i)))
    (fun i j hij => Subtype.ext (D.final_cross i j hij))
    (Subtype.ext (by
      change M.toStarSubalgebra.subtype (∑ i,p i)=M.toStarSubalgebra.subtype 1
      rw [map_sum,map_one]
      exact D.total))

include D in
theorem exists_double (hfac : FactorCorner.IsFactor M)
    (hd : DiffuseProjection.HasNoMinimalProjections M) : Nonempty (EqualPartition M (ι × Bool)) := by
  classical
  obtain ⟨w,hww,hsum⟩ := diffuse_halving M hfac hd D.base_mem D.base_projection
  let a := w.initial
  let t : Bool → H →L[ℂ] H := fun b => if b then w.val else a
  have ha : IsStarProjection a := w.initial_projection
  have hti : ∀ b,star (t b)*t b=a := by
    intro b
    cases b <;> simp only [t,Bool.false_eq_true,↓reduceIte,ha.isSelfAdjoint.star_eq,
      ha.isIdempotentElem.eq]
    rfl
  have hts : ∀ b,t b*a=t b := by
    intro b
    cases b
    · exact ha.isIdempotentElem.eq
    · exact w.mul_initial
  have htb : ∀ b,D.base*t b=t b := by
    intro b
    cases b
    · exact (ha.le_iff_mul_eq_right D.base_projection).mp w.source_le
    · exact w.target_mul D.base_projection
  have htc : ∀ b c,b≠c → star (t b)*t c=0 := by
    intro b c hbc
    cases b <;> cases c
    · exact (hbc rfl).elim
    · simpa only [t,Bool.false_eq_true,↓reduceIte,ha.isSelfAdjoint.star_eq] using
        w.initial_mul_self_eq_zero hww
    · simpa only [t,Bool.false_eq_true,↓reduceIte,star_mul,star_zero,←show a=w.initial from rfl,ha.isSelfAdjoint.star_eq,star_star] using
        congrArg star (w.initial_mul_self_eq_zero hww)
    · exact (hbc rfl).elim
  have hsumt : (∑ b : Bool,t b*star (t b))=D.base := by
    simpa only [Fintype.sum_bool,t,Bool.false_eq_true,↓reduceIte,
      ha.isSelfAdjoint.star_eq,ha.isIdempotentElem.eq,add_comm,a,Link.final] using hsum
  refine ⟨⟨a,M.mul_mem (M.star_mem' w.mem) w.mem,ha,
    fun i => D.v i.1*t i.2,?_,?_,?_,?_,?_⟩⟩
  · intro i
    apply M.mul_mem (D.mem i.1)
    cases i.2
    · exact M.mul_mem (M.star_mem' w.mem) w.mem
    · exact w.mem
  · intro i
    rw [star_mul,show star (t i.2)*star (D.v i.1)*(D.v i.1*t i.2)=
      star (t i.2)*(star (D.v i.1)*D.v i.1)*t i.2 by noncomm_ring,
      D.initial,mul_assoc,htb,hti]
  · intro i
    rw [mul_assoc,hts]
  · intro i j hij
    rw [star_mul,show star (t i.2)*star (D.v i.1)*(D.v j.1*t j.2)=
      star (t i.2)*(star (D.v i.1)*D.v j.1)*t j.2 by noncomm_ring]
    by_cases he : i.1=j.1
    · rw [he,D.initial,mul_assoc,htb,htc i.2 j.2 (fun h => hij (Prod.ext he h))]
    · rw [D.cross i.1 j.1 he,mul_zero,zero_mul]
  · rw [Fintype.sum_prod_type]
    simp only [star_mul]
    calc
      _=∑ i,D.v i*(∑ b : Bool,t b*star (t b))*star (D.v i) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b hb
        noncomm_ring
      _=∑ i,D.v i*star (D.v i) := by simp only [hsumt,D.source]
      _=1 := D.total

def singleton (M : VonNeumannAlgebra H) : EqualPartition M Unit where
  base := 1
  base_mem := M.one_mem
  base_projection := IsStarProjection.one _
  v := fun _ => 1
  mem := fun _ => M.one_mem
  initial := by simp
  source := by simp
  cross := by intros; contradiction
  total := by simp

end EqualPartition

end Kadison.PartialIsometryOrder

end

end
end

end OAI

-- DyadicPartition
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace BigOperators

namespace Kadison.PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace EqualPartition

variable {M : VonNeumannAlgebra H} {ι : Type*} [Fintype ι]

variable (D : EqualPartition M ι)

local instance : DecidableEq ι := Classical.decEq ι

def double (w : Link M D.base D.base) (hww : w.val*w.val=0)
    (hsum : w.initial+w.final=D.base) : EqualPartition M (ι × Bool) := by
  classical
  let a := w.initial
  let t : Bool → H →L[ℂ] H := fun b => if b then w.val else a
  have ha : IsStarProjection a := w.initial_projection
  have hti : ∀ b,star (t b)*t b=a := by
    intro b
    cases b <;> simp only [t,Bool.false_eq_true,↓reduceIte,ha.isSelfAdjoint.star_eq,
      ha.isIdempotentElem.eq]
    rfl
  have hts : ∀ b,t b*a=t b := by
    intro b
    cases b
    · exact ha.isIdempotentElem.eq
    · exact w.mul_initial
  have htb : ∀ b,D.base*t b=t b := by
    intro b
    cases b
    · exact (ha.le_iff_mul_eq_right D.base_projection).mp w.source_le
    · exact w.target_mul D.base_projection
  have htc : ∀ b c,b≠c → star (t b)*t c=0 := by
    intro b c hbc
    cases b <;> cases c
    · exact (hbc rfl).elim
    · simpa only [t,Bool.false_eq_true,↓reduceIte,ha.isSelfAdjoint.star_eq] using
        w.initial_mul_self_eq_zero hww
    · simpa only [t,Bool.false_eq_true,↓reduceIte,star_mul,star_zero,←show a=w.initial from rfl,ha.isSelfAdjoint.star_eq,star_star] using
        congrArg star (w.initial_mul_self_eq_zero hww)
    · exact (hbc rfl).elim
  have hsumt : (∑ b : Bool,t b*star (t b))=D.base := by
    simpa only [Fintype.sum_bool,t,Bool.false_eq_true,↓reduceIte,
      ha.isSelfAdjoint.star_eq,ha.isIdempotentElem.eq,add_comm,a,Link.final] using hsum
  refine ⟨a,M.mul_mem (M.star_mem' w.mem) w.mem,ha,
    fun i => D.v i.1*t i.2,?_,?_,?_,?_,?_⟩
  · intro i
    apply M.mul_mem (D.mem i.1)
    cases i.2
    · exact M.mul_mem (M.star_mem' w.mem) w.mem
    · exact w.mem
  · intro i
    rw [star_mul,show star (t i.2)*star (D.v i.1)*(D.v i.1*t i.2)=
      star (t i.2)*(star (D.v i.1)*D.v i.1)*t i.2 by noncomm_ring,
      D.initial,mul_assoc,htb,hti]
  · intro i
    rw [mul_assoc,hts]
  · intro i j hij
    rw [star_mul,show star (t i.2)*star (D.v i.1)*(D.v j.1*t j.2)=
      star (t i.2)*(star (D.v i.1)*D.v j.1)*t j.2 by noncomm_ring]
    by_cases he : i.1=j.1
    · rw [he,D.initial,mul_assoc,htb,htc i.2 j.2 (fun h => hij (Prod.ext he h))]
    · rw [D.cross i.1 j.1 he,mul_zero,zero_mul]
  · rw [Fintype.sum_prod_type]
    simp only [star_mul]
    calc
      _=∑ i,D.v i*(∑ b : Bool,t b*star (t b))*star (D.v i) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b hb
        noncomm_ring
      _=∑ i,D.v i*star (D.v i) := by simp only [hsumt,D.source]
      _=1 := D.total

lemma double_base (w : Link M D.base D.base) (hww : w.val*w.val=0)
    (hsum : w.initial+w.final=D.base) : (D.double w hww hsum).base=w.initial := rfl

lemma double_val (w : Link M D.base D.base) (hww : w.val*w.val=0)
    (hsum : w.initial+w.final=D.base) (i : ι) (b : Bool) :
    (D.double w hww hsum).v (i,b)=D.v i*(if b then w.val else w.initial) := rfl

lemma base_ne_zero [Nontrivial H] : D.base≠0 := by
  intro hz
  have hv : ∀ i,D.v i=0 := by
    intro i
    simpa only [hz,mul_zero] using (D.source i).symm
  have hone : (1 : H →L[ℂ] H)=0 := by
    rw [←D.total]
    simp only [hv,zero_mul,Finset.sum_const_zero]
  exact one_ne_zero hone

end EqualPartition

namespace DyadicPartition

variable (M : VonNeumannAlgebra H) (hfac : FactorCorner.IsFactor M)
  (hd : DiffuseProjection.HasNoMinimalProjections M)

def Index : ℕ → Type
  | 0 => Unit
  | n+1 => Index n × Bool

instance indexFintype : (n : ℕ) → Fintype (Index n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeProd (Index n) Bool (indexFintype n) inferInstance

instance indexNonempty : (n : ℕ) → Nonempty (Index n)
  | 0 => inferInstanceAs (Nonempty Unit)
  | n+1 => @instNonemptyProd (Index n) Bool (indexNonempty n) inferInstance

def partition : (n : ℕ) → EqualPartition M (Index n)
  | 0 => EqualPartition.singleton M
  | n+1 =>
    let D := partition n
    let e : ProjectionIn M := ⟨D.base,D.base_mem,D.base_projection⟩
    D.double (DyadicCuts.half M hfac hd e) (DyadicCuts.half_square M hfac hd e)
      (DyadicCuts.half_sum M hfac hd e)

lemma cardinality (n : ℕ) : Fintype.card (Index n)=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Index n × Bool)=2^(n+1)
    rw [Fintype.card_prod,Fintype.card_bool,ih,pow_succ]

lemma base_eq_cut (n : ℕ) : (partition M hfac hd n).base=(DyadicCuts.cut M hfac hd n).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (DyadicCuts.half M hfac hd ⟨(partition M hfac hd n).base,_,_⟩).initial=_
    have he : (⟨(partition M hfac hd n).base,(partition M hfac hd n).base_mem,
      (partition M hfac hd n).base_projection⟩ : ProjectionIn M)=DyadicCuts.cut M hfac hd n := by
      cases h : DyadicCuts.cut M hfac hd n
      simp only [h] at ih
      cases ih
      rfl
    rw [he]
    rfl

lemma exists_base_subEquivalent [TopologicalSpace.SeparableSpace H]
    (hfin : IsFiniteAlgebra M) {e : H →L[ℂ] H}
    (heM : e∈M) (he : IsStarProjection e) (hen : e≠0) :
    ∃ n,SubEquivalent M (partition M hfac hd n).base e := by
  obtain ⟨n,hn⟩ := DyadicCuts.exists_subEquivalent M hfac hd hfin heM he hen
  exact ⟨n,by rwa [base_eq_cut]⟩

end DyadicPartition

end Kadison.PartialIsometryOrder

end

end
end

end OAI

-- ProjectionAddition
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace

namespace Kadison.PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Link

variable {M : VonNeumannAlgebra H} {e f e' f' : H →L[ℂ] H}

def orthogonalSum (v : Link M e f) (w : Link M e' f')
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (he' : IsStarProjection e') (hf' : IsStarProjection f')
    (hes : e*e'=0) (hfs : f*f'=0) (hvi : v.initial=e) : Link M (e+e') (f+f') := by
  let b : Link M (e+e') (f+f') :=
    ⟨v.val,v.mem,v.triple,v.source_le.trans (le_add_of_nonneg_right he'.nonneg),
      v.target_le.trans (le_add_of_nonneg_right hf'.nonneg)⟩
  have hbi : b.initial=e := hvi
  let c : Link M ((e+e')-b.initial) ((f+f')-b.final) :=
    ⟨w.val,w.mem,w.triple,by simpa only [hbi,add_sub_cancel_left] using w.source_le,
      w.target_le.trans (by
        apply le_sub_iff_add_le.mpr
        change f' + v.final ≤ f + f'
        have hv : v.final ≤ f := v.target_le
        calc
          f' + v.final = v.final + f' := add_comm _ _
          _ ≤ f+f' := add_le_add hv le_rfl)⟩
  exact b.extend (he.add he' hes) (hf.add hf' hfs) c

lemma orthogonalSum_initial (v : Link M e f) (w : Link M e' f')
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (he' : IsStarProjection e') (hf' : IsStarProjection f')
    (hes : e*e'=0) (hfs : f*f'=0) (hvi : v.initial=e) :
    (v.orthogonalSum w he hf he' hf' hes hfs hvi).initial=v.initial+w.initial := by
  apply Link.extend_initial
  · exact he.add he' hes
  · exact hf.add hf' hfs

lemma orthogonalSum_final (v : Link M e f) (w : Link M e' f')
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (he' : IsStarProjection e') (hf' : IsStarProjection f')
    (hes : e*e'=0) (hfs : f*f'=0) (hvi : v.initial=e) :
    (v.orthogonalSum w he hf he' hf' hes hfs hvi).final=v.final+w.final := by
  apply Link.extend_final
  · exact he.add he' hes
  · exact hf.add hf' hfs

end Link

lemma SubEquivalent.orthogonal_add {M : VonNeumannAlgebra H} {e f e' f' : H →L[ℂ] H}
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (he' : IsStarProjection e') (hf' : IsStarProjection f')
    (hes : e*e'=0) (hfs : f*f'=0)
    (h : SubEquivalent M e f) (k : SubEquivalent M e' f') :
    SubEquivalent M (e+e') (f+f') := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,hw⟩ := k
  exact ⟨v.orthogonalSum w he hf he' hf' hes hfs hv,
    (v.orthogonalSum_initial w he hf he' hf' hes hfs hv).trans (by rw [hv,hw])⟩

lemma Equivalent.orthogonal_add {M : VonNeumannAlgebra H} {e f e' f' : H →L[ℂ] H}
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (he' : IsStarProjection e') (hf' : IsStarProjection f')
    (hes : e*e'=0) (hfs : f*f'=0)
    (h : Equivalent M e f) (k : Equivalent M e' f') :
    Equivalent M (e+e') (f+f') := by
  obtain ⟨v,hvi,hvf⟩ := h
  obtain ⟨w,hwi,hwf⟩ := k
  exact ⟨v.orthogonalSum w he hf he' hf' hes hfs hvi,
    (v.orthogonalSum_initial w he hf he' hf' hes hfs hvi).trans (by rw [hvi,hwi]),
    (v.orthogonalSum_final w he hf he' hf' hes hfs hvi).trans (by rw [hvf,hwf])⟩

theorem subEquivalent_unitary (M : VonNeumannAlgebra H)
    (hfac : FactorCorner.IsFactor M) (hfin : IsFiniteAlgebra M)
    {e f : H →L[ℂ] H} (heM : e∈M) (he : IsStarProjection e)
    (h : SubEquivalent M e f) :
    ∃ u∈M,star u*u=1 ∧ u*star u=1 ∧ u*e*star u≤f := by
  obtain ⟨v,hvi⟩ := h
  obtain ⟨u,hu,hui,huf,huv⟩ := finite_unitary_extension M hfac hfin
    heM (M.mul_mem v.mem (M.star_mem' v.mem)) he v.final_projection
    (⟨v.val,v.mem,v.triple,v.source_le,le_rfl⟩ : Link M e v.final) hvi rfl
  have heq : u*e*star u=v.final := by
    calc
      _=(u*e)*star (u*e) := by rw [star_mul,he.isSelfAdjoint.star_eq,←mul_assoc,
        mul_assoc u e e,he.isIdempotentElem.eq]
      _=v.final := by rw [huv]; rfl
  exact ⟨u,hu,hui,huf,heq ▸ v.target_le⟩

end Kadison.PartialIsometryOrder

end

end
end

end OAI

-- ProjectionSumEquivalence
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace BigOperators

namespace Kadison.PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {ι : Type*}

lemma orthogonal_sum_projection (e : ι → H →L[ℂ] H)
    (he : ∀ i,IsStarProjection (e i)) (hc : ∀ i j,i≠j → e i*e j=0)
    (s : Finset ι) : IsStarProjection (∑ i∈s,e i) := by
  classical
  constructor
  · change (∑ i∈s,e i)*(∑ i∈s,e i)=∑ i∈s,e i
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum,Finset.sum_eq_single_of_mem i hi]
    · exact (he i).isIdempotentElem.eq
    · intro j hj hne
      exact hc i j hne.symm
  · change star (∑ i∈s,e i)=∑ i∈s,e i
    rw [star_sum]
    exact Finset.sum_congr rfl (fun i _ => (he i).isSelfAdjoint.star_eq)

omit [CompleteSpace H] in
lemma orthogonal_mul_sum_eq_zero (e : ι → H →L[ℂ] H)
    (hc : ∀ i j,i≠j → e i*e j=0) (s : Finset ι) {i : ι} (hi : i∉s) :
    e i*(∑ j∈s,e j)=0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro j hj
  exact hc i j (fun h => hi (h ▸ hj))

lemma Equivalent.finset_sum {M : VonNeumannAlgebra H} (e f : ι → H →L[ℂ] H)
    (he : ∀ i,IsStarProjection (e i)) (hf : ∀ i,IsStarProjection (f i))
    (hec : ∀ i j,i≠j → e i*e j=0) (hfc : ∀ i j,i≠j → f i*f j=0)
    (h : ∀ i,Equivalent M (e i) (f i)) (s : Finset ι) :
    Equivalent M (∑ i∈s,e i) (∑ i∈s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using equivalent_refl M.zero_mem (IsStarProjection.zero _)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).orthogonal_add (he i) (hf i)
      (orthogonal_sum_projection e he hec s) (orthogonal_sum_projection f hf hfc s)
      (orthogonal_mul_sum_eq_zero e hec s hi) (orthogonal_mul_sum_eq_zero f hfc s hi) ih

lemma SubEquivalent.finset_sum {M : VonNeumannAlgebra H} (e f : ι → H →L[ℂ] H)
    (he : ∀ i,IsStarProjection (e i)) (hf : ∀ i,IsStarProjection (f i))
    (hec : ∀ i j,i≠j → e i*e j=0) (hfc : ∀ i j,i≠j → f i*f j=0)
    (h : ∀ i,SubEquivalent M (e i) (f i)) (s : Finset ι) :
    SubEquivalent M (∑ i∈s,e i) (∑ i∈s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      subEquivalent_of_le M.zero_mem (IsStarProjection.zero (H →L[ℂ] H)) (le_refl 0)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).orthogonal_add (he i) (hf i)
      (orthogonal_sum_projection e he hec s) (orthogonal_sum_projection f hf hfc s)
      (orthogonal_mul_sum_eq_zero e hec s hi) (orthogonal_mul_sum_eq_zero f hfc s hi) ih

end Kadison.PartialIsometryOrder

end

end
end

end OAI

-- EqualPartitionSums
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace BigOperators

namespace Kadison.PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace EqualPartition

variable {M : VonNeumannAlgebra H} {ι : Type*} [Fintype ι]

variable (D : EqualPartition M ι)

local instance equalPartitionSumsDecidableEq : DecidableEq ι := Classical.decEq ι

def piece (i : ι) : H →L[ℂ] H := D.v i*star (D.v i)

def part (s : Finset ι) : H →L[ℂ] H := ∑ i∈s,D.piece i

lemma piece_mem (i : ι) : D.piece i∈M := M.mul_mem (D.mem i) (M.star_mem' (D.mem i))

lemma piece_projection (i : ι) : IsStarProjection (D.piece i) := D.final_projection i

lemma piece_cross (i j : ι) (hij : i≠j) : D.piece i*D.piece j=0 := D.final_cross i j hij

lemma part_mem (s : Finset ι) : D.part s∈M := M.sum_mem (fun i _ => D.piece_mem i)

lemma part_projection (s : Finset ι) : IsStarProjection (D.part s) :=
  orthogonal_sum_projection D.piece D.piece_projection D.piece_cross s

@[simp] lemma part_empty : D.part ∅=0 := by simp [part]

@[simp] lemma part_univ : D.part Finset.univ=1 := D.total

@[simp] lemma part_singleton (i : ι) : D.part {i}=D.piece i := by simp [part]

lemma part_insert (s : Finset ι) {i : ι} (hi : i∉s) : D.part (insert i s)=D.piece i+D.part s := by
  exact Finset.sum_insert hi

lemma part_mono {s t : Finset ι} (hst : s⊆t) : D.part s≤D.part t := by
  apply Finset.sum_le_sum_of_subset_of_nonneg hst
  intro i _ _
  exact (D.piece_projection i).nonneg

lemma part_le_one (s : Finset ι) : D.part s≤1 := by
  simpa only [D.part_univ] using D.part_mono (Finset.subset_univ s)

lemma part_cross {s t : Finset ι} (hst : Disjoint s t) : D.part s*D.part t=0 := by
  rw [part,Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro i hi
  apply orthogonal_mul_sum_eq_zero D.piece D.piece_cross t
  exact fun ht => (Finset.disjoint_left.mp hst) hi ht

lemma base_equiv_piece (i : ι) : Equivalent M D.base (D.piece i) := by
  exact ⟨⟨D.v i,D.mem i,D.triple i,(D.initial i).le,le_rfl⟩,D.initial i,rfl⟩

lemma piece_equiv (i j : ι) : Equivalent M (D.piece i) (D.piece j) :=
  (D.base_equiv_piece i).symm.trans (D.piece_projection i) D.base_projection (D.base_equiv_piece j)

lemma part_equiv_of_card_eq (s t : Finset ι) (hst : s.card=t.card) :
    Equivalent M (D.part s) (D.part t) := by
  let f : s ≃ t := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hst)
  have h := Equivalent.finset_sum (M:=M) (fun i : s => D.piece i.val)
    (fun i : s => D.piece (f i).val)
    (fun i => D.piece_projection i.val) (fun i => D.piece_projection (f i).val)
    (fun i j hne => D.piece_cross i.val j.val (fun h => hne (Subtype.ext h)))
    (fun i j hne => D.piece_cross (f i).val (f j).val
      (fun h => hne (f.injective (Subtype.ext h))))
    (fun i => D.piece_equiv i.val (f i).val) Finset.univ
  have hf : (∑ i : s,D.piece (f i).val)=D.part t := by
    exact (f.sum_comp (fun j : t => D.piece j.val)).trans (Finset.sum_coe_sort t D.piece)
  simpa only [part,Finset.sum_coe_sort,hf] using h

lemma part_subEquivalent_of_card_le (s t : Finset ι) (hst : s.card≤t.card) :
    SubEquivalent M (D.part s) (D.part t) := by
  obtain ⟨r,hrt,hr⟩ := Finset.exists_subset_card_eq hst
  exact (D.part_equiv_of_card_eq s r hr.symm).subEquivalent.trans
    (D.part_projection s) (D.part_projection r)
    (subEquivalent_of_le (D.part_mem r) (D.part_projection r) (D.part_mono hrt))

lemma piece_ne_zero [Nontrivial H] (i : ι) : D.piece i≠0 := by
  intro hz
  have hv : D.v i=0 := by
    have ht := D.triple i
    change D.piece i*D.v i=D.v i at ht
    simpa only [hz,zero_mul] using ht.symm
  exact D.base_ne_zero (by rw [←D.initial i,hv,star_zero,zero_mul])

lemma part_ne_zero_of_nonempty [Nontrivial H] {s : Finset ι} (hs : s.Nonempty) : D.part s≠0 := by
  obtain ⟨i,hi⟩ := hs
  intro hz
  have hle : D.piece i≤D.part s := by
    simpa only [D.part_singleton] using D.part_mono (Finset.singleton_subset_iff.mpr hi)
  exact D.piece_ne_zero i (le_antisymm (hz ▸ hle) (D.piece_projection i).nonneg)

end EqualPartition

end Kadison.PartialIsometryOrder

end

end
end

end OAI

-- PartitionRankComparison
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace BigOperators

namespace Kadison.PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace EqualPartition

variable {M : VonNeumannAlgebra H} {ι : Type*} [Fintype ι]

variable (D : EqualPartition M ι)

local instance : DecidableEq ι := Classical.decEq ι

lemma piece_mul_part_of_mem (s : Finset ι) {i : ι} (hi : i∈s) :
    D.piece i*D.part s=D.piece i := by
  rw [part,Finset.mul_sum,Finset.sum_eq_single_of_mem i hi]
  · exact (D.piece_projection i).isIdempotentElem.eq
  · intro j hj hne
    exact D.piece_cross i j hne.symm

lemma piece_mul_part_of_not_mem (s : Finset ι) {i : ι} (hi : i∉s) :
    D.piece i*D.part s=0 := orthogonal_mul_sum_eq_zero D.piece D.piece_cross s hi

lemma part_injective [Nontrivial H] : Function.Injective D.part := by
  intro s t hst
  apply Finset.ext
  intro i
  constructor
  · intro hi
    by_contra ht
    have h := D.piece_mul_part_of_mem s hi
    rw [hst,D.piece_mul_part_of_not_mem t ht] at h
    exact D.piece_ne_zero i h.symm
  · intro hi
    by_contra hs
    have h := D.piece_mul_part_of_mem t hi
    rw [←hst,D.piece_mul_part_of_not_mem s hs] at h
    exact D.piece_ne_zero i h.symm

lemma card_le_of_part_subEquivalent [Nontrivial H] (hfin : IsFiniteAlgebra M)
    (s t : Finset ι) (h : SubEquivalent M (D.part s) (D.part t)) : s.card≤t.card := by
  by_contra hle
  have hlt : t.card<s.card := Nat.lt_of_not_ge hle
  obtain ⟨r,hrs,hr⟩ := Finset.exists_subset_card_eq hlt.le
  have htr := (D.part_equiv_of_card_eq t r hr.symm).subEquivalent
  have hsr : SubEquivalent M (D.part s) (D.part r) :=
    h.trans (D.part_projection s) (D.part_projection t) htr
  have heq : D.part r=D.part s := finite_subEquivalent_antisymm_of_le hfin
    (D.part_mem s) (D.part_projection s) (D.part_mono hrs) hsr
  have hrc : r.card=s.card := congrArg Finset.card (D.part_injective heq)
  omega

lemma part_subEquivalent_iff_card_le [Nontrivial H] (hfin : IsFiniteAlgebra M)
    (s t : Finset ι) : SubEquivalent M (D.part s) (D.part t) ↔ s.card≤t.card :=
  ⟨D.card_le_of_part_subEquivalent hfin s t,D.part_subEquivalent_of_card_le s t⟩

lemma part_equivalent_iff_card_eq [Nontrivial H] (hfin : IsFiniteAlgebra M)
    (s t : Finset ι) : Equivalent M (D.part s) (D.part t) ↔ s.card=t.card := by
  constructor
  · intro h
    exact Nat.le_antisymm (D.card_le_of_part_subEquivalent hfin s t h.subEquivalent)
      (D.card_le_of_part_subEquivalent hfin t s h.symm.subEquivalent)
  · exact D.part_equiv_of_card_eq s t

end EqualPartition

end Kadison.PartialIsometryOrder

end

end
end

end OAI

-- PartitionRank
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace BigOperators

namespace Kadison.PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace EqualPartition

variable {M : VonNeumannAlgebra H} {ι : Type*} [Fintype ι]

variable (D : EqualPartition M ι)

local instance partitionRankDecidableEq : DecidableEq ι := Classical.decEq ι

def rank (e : H →L[ℂ] H) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => ∃ s : Finset ι,s.card=k ∧ SubEquivalent M (D.part s) e)
    (Fintype.card ι)

lemma rank_le_card (e : H →L[ℂ] H) : D.rank e≤Fintype.card ι := by
  classical
  exact Nat.findGreatest_le _

lemma exists_rank (e : H →L[ℂ] H) (he : IsStarProjection e) :
    ∃ s : Finset ι,s.card=D.rank e ∧ SubEquivalent M (D.part s) e := by
  classical
  apply Nat.findGreatest_spec (P := fun k => ∃ s : Finset ι, s.card=k ∧ SubEquivalent M (D.part s) e)
    (Nat.zero_le (Fintype.card ι))
  exact ⟨∅,by simp,by simpa only [D.part_empty] using
    subEquivalent_of_le M.zero_mem (IsStarProjection.zero _) he.nonneg⟩

lemma card_le_rank_of_subEquivalent {e : H →L[ℂ] H} (s : Finset ι)
    (h : SubEquivalent M (D.part s) e) : s.card≤D.rank e := by
  classical
  exact Nat.le_findGreatest (Finset.card_le_univ s) ⟨s,rfl,h⟩

lemma part_subEquivalent_of_card_le_rank {e : H →L[ℂ] H} (he : IsStarProjection e)
    (s : Finset ι) (hs : s.card≤D.rank e) : SubEquivalent M (D.part s) e := by
  obtain ⟨t,ht,hte⟩ := D.exists_rank e he
  exact (D.part_subEquivalent_of_card_le s t (ht ▸ hs)).trans
    (D.part_projection s) (D.part_projection t) hte

lemma part_subEquivalent_iff_card_le_rank {e : H →L[ℂ] H} (he : IsStarProjection e)
    (s : Finset ι) : SubEquivalent M (D.part s) e ↔ s.card≤D.rank e :=
  ⟨D.card_le_rank_of_subEquivalent s,D.part_subEquivalent_of_card_le_rank he s⟩

lemma rank_mono_subEquivalent {e f : H →L[ℂ] H}
    (he : IsStarProjection e) (h : SubEquivalent M e f) : D.rank e≤D.rank f := by
  obtain ⟨s,hs,hse⟩ := D.exists_rank e he
  rw [←hs]
  exact D.card_le_rank_of_subEquivalent s (hse.trans (D.part_projection s) he h)

lemma rank_congr_equivalent {e f : H →L[ℂ] H}
    (he : IsStarProjection e) (hf : IsStarProjection f) (h : Equivalent M e f) : D.rank e=D.rank f :=
  Nat.le_antisymm (D.rank_mono_subEquivalent he h.subEquivalent)
    (D.rank_mono_subEquivalent hf h.symm.subEquivalent)

lemma rank_mono {e f : H →L[ℂ] H} (heM : e∈M) (he : IsStarProjection e) (hef : e≤f) :
    D.rank e≤D.rank f := D.rank_mono_subEquivalent he (subEquivalent_of_le heM he hef)

lemma rank_part [Nontrivial H] (hfin : IsFiniteAlgebra M) (s : Finset ι) : D.rank (D.part s)=s.card := by
  obtain ⟨t,ht,hts⟩ := D.exists_rank (D.part s) (D.part_projection s)
  apply Nat.le_antisymm
  · rw [←ht]
    exact D.card_le_of_part_subEquivalent hfin t s hts
  · exact D.card_le_rank_of_subEquivalent s
      (subEquivalent_of_le (D.part_mem s) (D.part_projection s) le_rfl)

lemma rank_one : D.rank 1=Fintype.card ι := by
  apply Nat.le_antisymm (D.rank_le_card 1)
  simpa only [Finset.card_univ] using D.card_le_rank_of_subEquivalent Finset.univ
    (subEquivalent_of_le (D.part_mem Finset.univ) (D.part_projection Finset.univ)
      (D.part_univ.le))

lemma rank_zero [Nontrivial H] (hfin : IsFiniteAlgebra M) : D.rank 0=0 := by
  simpa only [D.part_empty,Finset.card_empty] using D.rank_part hfin ∅

end EqualPartition

end Kadison.PartialIsometryOrder

end

end
end

end OAI

-- DyadicRankStep
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace BigOperators

namespace Kadison.PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace EqualPartition

variable {M : VonNeumannAlgebra H} {ι : Type*} [Fintype ι]

variable (D : EqualPartition M ι)

local instance : DecidableEq ι := Classical.decEq ι

variable (w : Link M D.base D.base) (hww : w.val*w.val=0) (hsum : w.initial+w.final=D.base)

lemma double_piece_sum (i : ι) :
    (∑ b : Bool,(D.double w hww hsum).piece (i,b))=D.piece i := by
  rw [Fintype.sum_bool]
  simp only [piece,double_val,Bool.false_eq_true,↓reduceIte,star_mul,
    w.initial_projection.isSelfAdjoint.star_eq]
  have hi : w.initial*w.initial=w.initial := w.initial_projection.isIdempotentElem.eq
  calc
    _=D.v i*(w.final+w.initial*w.initial)*star (D.v i) := by
      dsimp only [Link.final]
      noncomm_ring
    _=D.v i*D.base*star (D.v i) := by rw [hi,add_comm w.final,hsum]
    _=D.piece i := by rw [D.source]; rfl

lemma double_part (s : Finset ι) :
    (D.double w hww hsum).part ((s ×ˢ Finset.univ))=D.part s := by
  change (∑ j∈(s ×ˢ Finset.univ),(D.double w hww hsum).piece j)=_
  rw [Finset.sum_product]
  simp only [double_piece_sum]
  rfl

lemma double_rank_lower {e : H →L[ℂ] H} (he : IsStarProjection e) :
    2*D.rank e≤(D.double w hww hsum).rank e := by
  obtain ⟨s,hs,hse⟩ := D.exists_rank e he
  have h := (D.double w hww hsum).card_le_rank_of_subEquivalent ((s ×ˢ Finset.univ))
    (by rwa [D.double_part w hww hsum])
  simpa only [Finset.card_product,Finset.card_univ,Fintype.card_bool,hs,Nat.mul_comm] using h

lemma double_rank_upper {e : H →L[ℂ] H} (he : IsStarProjection e) :
    (D.double w hww hsum).rank e≤2*D.rank e+1 := by
  by_cases hk : D.rank e=Fintype.card ι
  · have h := (D.double w hww hsum).rank_le_card e
    rw [Fintype.card_prod,Fintype.card_bool] at h
    omega
  have hklt : D.rank e<Fintype.card ι := lt_of_le_of_ne (D.rank_le_card e) hk
  obtain ⟨s,hsu,hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (by
    simpa only [Finset.card_univ] using Nat.succ_le_of_lt hklt)
  by_contra hnot
  have hnew : (s ×ˢ (Finset.univ : Finset Bool)).card≤(D.double w hww hsum).rank e := by
    rw [Finset.card_product,Finset.card_univ,Fintype.card_bool,hs]
    omega
  have hse : SubEquivalent M (D.part s) e := by
    have h := (D.double w hww hsum).part_subEquivalent_of_card_le_rank he
      ((s ×ˢ Finset.univ)) hnew
    rwa [D.double_part w hww hsum] at h
  have h := D.card_le_rank_of_subEquivalent s hse
  omega

end EqualPartition

end Kadison.PartialIsometryOrder

end

end
end

end OAI

-- DyadicDimension
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace Topology

open Filter

namespace Kadison.PartialIsometryOrder.DyadicPartition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (M : VonNeumannAlgebra H) (hfac : FactorCorner.IsFactor M)
  (hd : DiffuseProjection.HasNoMinimalProjections M)

def lower (e : H →L[ℂ] H) (n : ℕ) : ℝ :=
  ((partition M hfac hd n).rank e : ℝ)/(2:ℝ)^n

def upper (e : H →L[ℂ] H) (n : ℕ) : ℝ :=
  (((partition M hfac hd n).rank e : ℝ)+1)/(2:ℝ)^n

def dimension (e : H →L[ℂ] H) : ℝ := sSup (Set.range (lower M hfac hd e))

lemma lower_nonneg (e : H →L[ℂ] H) (n : ℕ) : 0≤lower M hfac hd e n :=
  div_nonneg (Nat.cast_nonneg _) (by positivity)

lemma lower_le_one (e : H →L[ℂ] H) (n : ℕ) : lower M hfac hd e n≤1 := by
  apply (div_le_one (by positivity : (0:ℝ)<2^n)).mpr
  have h := (partition M hfac hd n).rank_le_card e
  rw [cardinality] at h
  exact_mod_cast h

lemma lower_le_upper (e : H →L[ℂ] H) (n : ℕ) : lower M hfac hd e n≤upper M hfac hd e n := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

lemma rank_succ_lower {e : H →L[ℂ] H} (he : IsStarProjection e) (n : ℕ) :
    2*(partition M hfac hd n).rank e≤(partition M hfac hd (n+1)).rank e := by
  let D := partition M hfac hd n
  let p : ProjectionIn M := ⟨D.base,D.base_mem,D.base_projection⟩
  change 2*D.rank e≤(D.double (DyadicCuts.half M hfac hd p)
    (DyadicCuts.half_square M hfac hd p) (DyadicCuts.half_sum M hfac hd p)).rank e
  exact D.double_rank_lower (DyadicCuts.half M hfac hd p)
    (DyadicCuts.half_square M hfac hd p) (DyadicCuts.half_sum M hfac hd p) he

lemma rank_succ_upper {e : H →L[ℂ] H} (he : IsStarProjection e) (n : ℕ) :
    (partition M hfac hd (n+1)).rank e≤2*(partition M hfac hd n).rank e+1 := by
  let D := partition M hfac hd n
  let p : ProjectionIn M := ⟨D.base,D.base_mem,D.base_projection⟩
  change (D.double (DyadicCuts.half M hfac hd p)
    (DyadicCuts.half_square M hfac hd p) (DyadicCuts.half_sum M hfac hd p)).rank e≤2*D.rank e+1
  exact D.double_rank_upper (DyadicCuts.half M hfac hd p)
    (DyadicCuts.half_square M hfac hd p) (DyadicCuts.half_sum M hfac hd p) he

lemma lower_monotone {e : H →L[ℂ] H} (he : IsStarProjection e) : Monotone (lower M hfac hd e) := by
  apply monotone_nat_of_le_succ
  intro n
  have h : (2:ℝ)*(partition M hfac hd n).rank e≤(partition M hfac hd (n+1)).rank e :=
    by exact_mod_cast rank_succ_lower M hfac hd he n
  dsimp only [lower]
  rw [pow_succ]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [pow_pos (by norm_num : (0:ℝ)<2) n]

lemma upper_antitone {e : H →L[ℂ] H} (he : IsStarProjection e) : Antitone (upper M hfac hd e) := by
  apply antitone_nat_of_succ_le
  intro n
  have h : ((partition M hfac hd (n+1)).rank e:ℝ)≤2*(partition M hfac hd n).rank e+1 :=
    by exact_mod_cast rank_succ_upper M hfac hd he n
  dsimp only [upper]
  rw [pow_succ]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [pow_pos (by norm_num : (0:ℝ)<2) n]

lemma lower_le_dimension (e : H →L[ℂ] H) (n : ℕ) :
    lower M hfac hd e n≤dimension M hfac hd e :=
  le_csSup ⟨1,by rintro _ ⟨k,rfl⟩; exact lower_le_one M hfac hd e k⟩ ⟨n,rfl⟩

lemma dimension_le_upper {e : H →L[ℂ] H} (he : IsStarProjection e) (n : ℕ) :
    dimension M hfac hd e≤upper M hfac hd e n := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨k,rfl⟩
  rcases le_total k n with h|h
  · exact (lower_monotone M hfac hd he h).trans (lower_le_upper M hfac hd e n)
  · exact (lower_le_upper M hfac hd e k).trans (upper_antitone M hfac hd he h)

lemma dimension_nonneg (e : H →L[ℂ] H) : 0≤dimension M hfac hd e :=
  (lower_nonneg M hfac hd e 0).trans (lower_le_dimension M hfac hd e 0)

lemma dimension_le_one (e : H →L[ℂ] H) : dimension M hfac hd e≤1 := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨k,rfl⟩
  exact lower_le_one M hfac hd e k

lemma upper_sub_lower (e : H →L[ℂ] H) (n : ℕ) :
    upper M hfac hd e n-lower M hfac hd e n=(1:ℝ)/2^n := by
  dsimp only [upper,lower]
  rw [←sub_div]
  congr 1
  ring

lemma lower_tendsto_dimension {e : H →L[ℂ] H} (he : IsStarProjection e) :
    Tendsto (lower M hfac hd e) atTop (𝓝 (dimension M hfac hd e)) := by
  exact tendsto_atTop_ciSup (lower_monotone M hfac hd he)
    ⟨1,by rintro _ ⟨k,rfl⟩; exact lower_le_one M hfac hd e k⟩

lemma dimension_mono_subEquivalent {e f : H →L[ℂ] H} (he : IsStarProjection e)
    (h : SubEquivalent M e f) : dimension M hfac hd e≤dimension M hfac hd f := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨k,rfl⟩
  apply le_trans _ (lower_le_dimension M hfac hd f k)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (partition M hfac hd k).rank_mono_subEquivalent he h

lemma dimension_congr_equivalent {e f : H →L[ℂ] H}
    (he : IsStarProjection e) (hf : IsStarProjection f) (h : Equivalent M e f) :
    dimension M hfac hd e=dimension M hfac hd f := by
  apply le_antisymm
  · exact dimension_mono_subEquivalent M hfac hd he h.subEquivalent
  · exact dimension_mono_subEquivalent M hfac hd hf h.symm.subEquivalent

lemma dimension_one : dimension M hfac hd 1=1 := by
  apply le_antisymm (dimension_le_one M hfac hd 1)
  have h := lower_le_dimension M hfac hd 1 0
  simpa only [lower,EqualPartition.rank_one,cardinality,pow_zero,Nat.cast_one,div_one] using h

lemma dimension_zero [Nontrivial H] (hfin : IsFiniteAlgebra M) : dimension M hfac hd 0=0 := by
  apply le_antisymm _ (dimension_nonneg M hfac hd 0)
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨k,rfl⟩
  simp only [lower,EqualPartition.rank_zero _ hfin,Nat.cast_zero,zero_div,le_refl]

lemma dimension_pos [Nontrivial H] [TopologicalSpace.SeparableSpace H]
    (hfin : IsFiniteAlgebra M) {e : H →L[ℂ] H}
    (heM : e∈M) (he : IsStarProjection e) (hen : e≠0) : 0<dimension M hfac hd e := by
  obtain ⟨n,hn⟩ := exists_base_subEquivalent M hfac hd hfin heM he hen
  obtain ⟨i⟩ := (inferInstance : Nonempty (Index n))
  let D := partition M hfac hd n
  have hi : SubEquivalent M (D.piece i) e :=
    (D.base_equiv_piece i).symm.subEquivalent.trans (D.piece_projection i) D.base_projection hn
  have hk : 1≤D.rank e := by
    simpa only [Finset.card_singleton] using D.card_le_rank_of_subEquivalent {i}
      (by simpa only [D.part_singleton] using hi)
  apply lt_of_lt_of_le _ (lower_le_dimension M hfac hd e n)
  apply div_pos _ (by positivity)
  exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)

end Kadison.PartialIsometryOrder.DyadicPartition

end

end
end

end OAI

-- ProjectionComplements
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace

namespace Kadison.PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma conjugate_projection {e u : H →L[ℂ] H} (he : IsStarProjection e)
    (hui : star u*u=1) : IsStarProjection (u*e*star u) := by
  constructor
  · change (u*e*star u)*(u*e*star u)=u*e*star u
    calc
      _=u*e*(star u*u)*e*star u := by noncomm_ring
      _=u*e*star u := by rw [hui,mul_one,mul_assoc u e e,he.isIdempotentElem.eq]
  · change star (u*e*star u)=u*e*star u
    simp only [star_mul,star_star,he.isSelfAdjoint.star_eq,mul_assoc]

lemma equivalent_conjugate {M : VonNeumannAlgebra H} {e u : H →L[ℂ] H}
    (heM : e∈M) (huM : u∈M) (he : IsStarProjection e) (hui : star u*u=1) :
    Equivalent M e (u*e*star u) := by
  have hi : star (u*e)*(u*e)=e := by
    rw [star_mul,he.isSelfAdjoint.star_eq,mul_assoc,←mul_assoc (star u),hui,one_mul,
      he.isIdempotentElem.eq]
  have hf : (u*e)*star (u*e)=u*e*star u := by
    rw [star_mul,he.isSelfAdjoint.star_eq,←mul_assoc,mul_assoc u e e,he.isIdempotentElem.eq]
  have ht : (u*e)*star (u*e)*(u*e)=u*e := by
    rw [mul_assoc,hi,mul_assoc,he.isIdempotentElem.eq]
  exact ⟨⟨u*e,M.mul_mem huM heM,ht,hi.le,hf.le⟩,hi,hf⟩

lemma subEquivalent_complement (M : VonNeumannAlgebra H)
    (hfac : FactorCorner.IsFactor M) (hfin : IsFiniteAlgebra M)
    {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (he : IsStarProjection e) (hf : IsStarProjection f) (hef : SubEquivalent M e f) :
    SubEquivalent M (1-f) (1-e) := by
  obtain ⟨u,hu,hui,huf,hle⟩ := subEquivalent_unitary M hfac hfin heM he hef
  have hconj : star u*(u*e*star u)*u=e := by
    calc
      _=(star u*u)*e*(star u*u) := by noncomm_ring
      _=e := by rw [hui,one_mul,mul_one]
  have he_le : e ≤ star u*f*u := by
    simpa only [hconj] using star_left_conjugate_le_conjugate hle u
  have hcomp : star u*(1-f)*u≤1-e := by
    calc
      _=1-star u*f*u := by rw [mul_sub,sub_mul,mul_one,hui]
      _≤1-e := sub_le_sub_left he_le 1
  have hsu : star (star u)*star u=1 := by simpa only [star_star] using huf
  have hg : IsStarProjection (star u*(1-f)*u) := by
    simpa only [star_star] using (conjugate_projection (u := star u) hf.one_sub hsu)
  have hgM : star u*(1-f)*u∈M :=
    M.mul_mem (M.mul_mem (M.star_mem' hu) (M.sub_mem M.one_mem hfM)) hu
  have heq : Equivalent M (1-f) (star u*(1-f)*u) := by
    simpa only [star_star] using
      (equivalent_conjugate (M.sub_mem M.one_mem hfM) (M.star_mem' hu) hf.one_sub hsu)
  exact heq.subEquivalent.trans hf.one_sub hg (subEquivalent_of_le hgM hg hcomp)

end Kadison.PartialIsometryOrder

end

end
end

end OAI

-- OrthogonalRank
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace BigOperators

namespace Kadison.PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace EqualPartition

variable {M : VonNeumannAlgebra H} {ι : Type*} [Fintype ι]

variable (D : EqualPartition M ι)

local instance orthogonalRankDecidableEq : DecidableEq ι := Classical.decEq ι

lemma part_union {s t : Finset ι} (hst : Disjoint s t) : D.part (s∪t)=D.part s+D.part t :=
  Finset.sum_union hst

lemma part_compl (s : Finset ι) : D.part sᶜ=1-D.part s := by
  have h : D.part s+D.part sᶜ=1 := by
    have hh := Finset.sum_add_sum_compl s D.piece
    change D.part s+D.part sᶜ=D.part Finset.univ at hh
    rwa [D.part_univ] at hh
  exact eq_sub_of_add_eq' h

variable [Nontrivial H]

lemma rank_add_le_card (hfac : FactorCorner.IsFactor M) (hfin : IsFiniteAlgebra M)
    {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (he : IsStarProjection e) (hf : IsStarProjection f) (hef : e*f=0) :
    D.rank e+D.rank f ≤ Fintype.card ι := by
  obtain ⟨s,hs,hse⟩ := D.exists_rank e he
  have hscomp := subEquivalent_complement M hfac hfin (D.part_mem s) heM
    (D.part_projection s) he hse
  have hfle : f ≤ 1-e := by
    apply le_sub_iff_add_le.mpr
    simpa only [add_comm f e] using (he.add hf hef).le_one
  have hfs : SubEquivalent M f (D.part sᶜ) := by
    rw [D.part_compl]
    exact (subEquivalent_of_le hfM hf hfle).trans hf he.one_sub hscomp
  have hr := D.rank_mono_subEquivalent hf hfs
  rw [D.rank_part hfin,Finset.card_compl] at hr
  have hsc := Finset.card_le_univ s
  omega

lemma orthogonal_rank_lower (hfac : FactorCorner.IsFactor M) (hfin : IsFiniteAlgebra M)
    {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (he : IsStarProjection e) (hf : IsStarProjection f) (hef : e*f=0) :
    D.rank e+D.rank f ≤ D.rank (e+f) := by
  have hc := D.rank_add_le_card hfac hfin heM hfM he hf hef
  obtain ⟨s,hs,hse⟩ := D.exists_rank e he
  have hfc : D.rank f ≤ sᶜ.card := by rw [Finset.card_compl,hs]; omega
  obtain ⟨t,hts,ht⟩ := Finset.exists_subset_card_eq hfc
  have hst : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro i hi hit
    exact (Finset.mem_compl.mp (hts hit)) hi
  have htf := D.part_subEquivalent_of_card_le_rank hf t ht.le
  have hsub := hse.orthogonal_add (D.part_projection s) he (D.part_projection t) hf
    (D.part_cross hst) hef htf
  have hh : (s∪t).card ≤ D.rank (e+f) := D.card_le_rank_of_subEquivalent (s∪t)
    (by rwa [D.part_union hst])
  simpa only [Finset.card_union_of_disjoint hst,hs,ht] using hh

omit [Nontrivial H] in
lemma subEquivalent_part_of_rank_lt (hfac : FactorCorner.IsFactor M)
    {e : H →L[ℂ] H} (heM : e∈M) (he : IsStarProjection e) (s : Finset ι)
    (hs : D.rank e<s.card) : SubEquivalent M e (D.part s) := by
  rcases factor_subEquivalent_total M hfac heM (D.part_mem s) he (D.part_projection s) with h|h
  · exact h
  · exact (Nat.not_le_of_lt hs (D.card_le_rank_of_subEquivalent s h)).elim

lemma orthogonal_rank_upper (hfac : FactorCorner.IsFactor M) (hfin : IsFiniteAlgebra M)
    {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (he : IsStarProjection e) (hf : IsStarProjection f) (hef : e*f=0) :
    D.rank (e+f) ≤ D.rank e+D.rank f+2 := by
  by_cases hc : Fintype.card ι ≤ D.rank e+D.rank f+2
  · exact (D.rank_le_card (e+f)).trans hc
  have hsc : D.rank e+1 ≤ (Finset.univ : Finset ι).card := by rw [Finset.card_univ]; omega
  obtain ⟨s,hsu,hs⟩ := Finset.exists_subset_card_eq hsc
  have htc : D.rank f+1 ≤ sᶜ.card := by rw [Finset.card_compl,hs]; omega
  obtain ⟨t,hts,ht⟩ := Finset.exists_subset_card_eq htc
  have hst : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro i hi hit
    exact (Finset.mem_compl.mp (hts hit)) hi
  have hes := D.subEquivalent_part_of_rank_lt hfac heM he s (by omega)
  have hft := D.subEquivalent_part_of_rank_lt hfac hfM hf t (by omega)
  have hsub := hes.orthogonal_add he (D.part_projection s) hf (D.part_projection t)
    hef (D.part_cross hst) hft
  have hh : D.rank (e+f) ≤ D.rank (D.part (s∪t)) := D.rank_mono_subEquivalent (he.add hf hef)
    (by rwa [D.part_union hst])
  rw [D.rank_part hfin,Finset.card_union_of_disjoint hst,hs,ht] at hh
  omega

end EqualPartition

end Kadison.PartialIsometryOrder

end

end
end

end OAI

-- DyadicDimensionAdd
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace Topology

open Filter

namespace Kadison.PartialIsometryOrder.DyadicPartition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable [Nontrivial H]

variable (M : VonNeumannAlgebra H) (hfac : FactorCorner.IsFactor M)
  (hd : DiffuseProjection.HasNoMinimalProjections M) (hfin : IsFiniteAlgebra M)

include hfin in
lemma lower_orthogonal_add_le {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (he : IsStarProjection e) (hf : IsStarProjection f) (hef : e*f=0) (n : ℕ) :
    lower M hfac hd e n+lower M hfac hd f n≤lower M hfac hd (e+f) n := by
  dsimp only [lower]
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (partition M hfac hd n).orthogonal_rank_lower hfac hfin heM hfM he hf hef

include hfin in
lemma lower_orthogonal_add_upper {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (he : IsStarProjection e) (hf : IsStarProjection f) (hef : e*f=0) (n : ℕ) :
    lower M hfac hd (e+f) n≤lower M hfac hd e n+lower M hfac hd f n+2/(2:ℝ)^n := by
  dsimp only [lower]
  rw [←add_div,←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (partition M hfac hd n).orthogonal_rank_upper hfac hfin heM hfM he hf hef

lemma dyadic_error_tendsto : Tendsto (fun n : ℕ => (2:ℝ)/2^n) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ))
    (by norm_num : (1/2:ℝ)<1)).const_mul 2
  simpa only [div_pow,one_pow,mul_one_div,mul_zero] using h

include hfin in
theorem dimension_orthogonal_add {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (he : IsStarProjection e) (hf : IsStarProjection f) (hef : e*f=0) :
    dimension M hfac hd (e+f)=dimension M hfac hd e+dimension M hfac hd f := by
  have heT := lower_tendsto_dimension M hfac hd he
  have hfT := lower_tendsto_dimension M hfac hd hf
  have hefT := lower_tendsto_dimension M hfac hd (he.add hf hef)
  apply le_antisymm
  · have ht := (heT.add hfT).add dyadic_error_tendsto
    rw [add_zero] at ht
    exact le_of_tendsto_of_tendsto hefT ht (Eventually.of_forall
      (lower_orthogonal_add_upper M hfac hd hfin heM hfM he hf hef))
  · exact le_of_tendsto_of_tendsto (heT.add hfT) hefT (Eventually.of_forall
      (lower_orthogonal_add_le M hfac hd hfin heM hfM he hf hef))

include hfin in
lemma dimension_complement {e : H →L[ℂ] H} (heM : e∈M) (he : IsStarProjection e) :
    dimension M hfac hd (1-e)=1-dimension M hfac hd e := by
  have h := dimension_orthogonal_add M hfac hd hfin heM (M.sub_mem M.one_mem heM)
    he he.one_sub he.mul_one_sub_self
  have ha : e+(1-e)=1 := by abel
  rw [ha,dimension_one] at h
  linarith

end Kadison.PartialIsometryOrder.DyadicPartition

end

end
end

end OAI

-- TraceDimension
namespace OAI

noncomputable section

section

noncomputable section

open Filter

open scoped ComplexOrder InnerProductSpace Topology BigOperators

namespace Kadison.TraceDimension

open PartialIsometryOrder PartialIsometryOrder.DyadicPartition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)

variable (hτ : ∀ a b : M,τ (a*b)=τ (b*a))

include hτ

lemma trace_subEquivalent {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (h : SubEquivalent M e f) : (τ ⟨e,heM⟩).re≤(τ ⟨f,hfM⟩).re := by
  obtain ⟨v,hv⟩ := h
  let a : M := ⟨v.val,v.mem⟩
  have ha : star a*a=⟨e,heM⟩ := Subtype.ext hv
  have hb : a*star a≤⟨f,hfM⟩ := v.target_le
  calc
    _=(τ (star a*a)).re := by rw [ha]
    _=(τ (a*star a)).re := congrArg Complex.re (hτ (star a) a)
    _≤_ := (τ.monotone hb).1

lemma trace_equivalent {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (h : Equivalent M e f) : τ ⟨e,heM⟩=τ ⟨f,hfM⟩ := by
  obtain ⟨v,hvi,hvf⟩ := h
  let a : M := ⟨v.val,v.mem⟩
  have ha : star a*a=⟨e,heM⟩ := Subtype.ext hvi
  have hb : a*star a=⟨f,hfM⟩ := Subtype.ext hvf
  rw [←ha,←hb,hτ]

lemma partition_base_trace {ι : Type*} [Fintype ι] [Nonempty ι]
    (D : EqualPartition M ι) (hone : τ 1=1) :
    τ ⟨D.base,D.base_mem⟩=(Fintype.card ι:ℂ)⁻¹ := by
  have hpiece (i : ι) : τ ⟨D.piece i,D.piece_mem i⟩=τ ⟨D.base,D.base_mem⟩ :=
    (trace_equivalent M τ hτ D.base_mem (D.piece_mem i) (D.base_equiv_piece i)).symm
  have hsum : (∑ i, (⟨D.piece i,D.piece_mem i⟩:M))=1 := by
    apply Subtype.ext
    change M.toStarSubalgebra.subtype (∑ i,(⟨D.piece i,D.piece_mem i⟩:M))=1
    rw [map_sum]
    exact D.total
  have he := congrArg τ hsum
  rw [map_sum] at he
  simp_rw [hpiece] at he
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hone] at he
  have hn : (Fintype.card ι:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hn
  rw [mul_inv_cancel₀ hn]
  exact he

lemma partition_part_trace {ι : Type*} [Fintype ι] [Nonempty ι]
    (D : EqualPartition M ι) (hone : τ 1=1) (s : Finset ι) :
    (τ ⟨D.part s,D.part_mem s⟩).re=(s.card:ℝ)/(Fintype.card ι:ℝ) := by
  have hp : (⟨D.part s,D.part_mem s⟩:M)=∑ i∈s,(⟨D.piece i,D.piece_mem i⟩:M) := by
    apply Subtype.ext
    change D.part s=M.toStarSubalgebra.subtype _
    rw [map_sum]
    rfl
  rw [hp,map_sum]
  have he (i : ι) : τ ⟨D.piece i,D.piece_mem i⟩=(Fintype.card ι:ℂ)⁻¹ :=
    (trace_equivalent M τ hτ D.base_mem (D.piece_mem i) (D.base_equiv_piece i)).symm.trans
      (partition_base_trace M τ hτ D hone)
  simp_rw [he]
  simp only [Finset.sum_const,nsmul_eq_mul,←Complex.ofReal_natCast,
    ←Complex.ofReal_inv,←Complex.ofReal_mul,Complex.ofReal_re,div_eq_mul_inv]

variable (hfac : FactorCorner.IsFactor M) (hd : DiffuseProjection.HasNoMinimalProjections M)

lemma dimension_le_trace (hone : τ 1=1) {e : H →L[ℂ] H}
    (heM : e∈M) (he : IsStarProjection e) :
    dimension M hfac hd e≤(τ ⟨e,heM⟩).re := by
  apply le_of_tendsto (lower_tendsto_dimension M hfac hd he)
  apply Eventually.of_forall
  intro n
  let D := partition M hfac hd n
  obtain ⟨s,hs,hse⟩ := D.exists_rank e he
  have ht := trace_subEquivalent M τ hτ (D.part_mem s) heM hse
  rw [partition_part_trace M τ hτ D hone s,hs] at ht
  change ((D.rank e:ℝ)/(2:ℝ)^n)≤_
  simpa only [D,cardinality,Nat.cast_pow,Nat.cast_ofNat] using ht

theorem trace_projection_dimension [Nontrivial H] (hfin : IsFiniteAlgebra M)
    (hone : τ 1=1) {e : H →L[ℂ] H} (heM : e∈M) (he : IsStarProjection e) :
    (τ ⟨e,heM⟩).re=dimension M hfac hd e := by
  apply le_antisymm _ (dimension_le_trace M τ hτ hfac hd hone heM he)
  have hc := dimension_le_trace M τ hτ hfac hd hone (M.sub_mem M.one_mem heM) he.one_sub
  have hsub : (⟨1-e,M.sub_mem M.one_mem heM⟩:M)=1-⟨e,heM⟩ := rfl
  rw [hsub,map_sub,hone,Complex.sub_re,Complex.one_re,
    dimension_complement M hfac hd hfin heM he] at hc
  linarith

end Kadison.TraceDimension

end

end
end

end OAI

-- DyadicDimensionComparison
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace Topology BigOperators

namespace Kadison.PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma Link.equivalentSupports {M : VonNeumannAlgebra H} {e f : H →L[ℂ] H}
    (v : Link M e f) : Equivalent M v.initial v.final :=
  ⟨⟨v.val,v.mem,v.triple,le_rfl,le_rfl⟩,rfl,rfl⟩

end Kadison.PartialIsometryOrder

namespace Kadison.PartialIsometryOrder.DyadicPartition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable [Nontrivial H]

variable (M : VonNeumannAlgebra H) (hfac : FactorCorner.IsFactor M)
  (hd : DiffuseProjection.HasNoMinimalProjections M) (hfin : IsFiniteAlgebra M)

include hfin in
lemma dimension_difference {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (he : IsStarProjection e) (hf : IsStarProjection f) (hfe : f≤e) :
    dimension M hfac hd (e-f)=dimension M hfac hd e-dimension M hfac hd f := by
  have hfe' := (hf.le_iff_mul_eq_left he).mp hfe
  have hp := hf.sub_of_mul_eq_left he hfe'
  have ho : f*(e-f)=0 := by rw [mul_sub,hfe',hf.isIdempotentElem.eq,sub_self]
  have h := dimension_orthogonal_add M hfac hd hfin hfM (M.sub_mem heM hfM) hf hp ho
  have ha : f+(e-f)=e := by abel
  rw [ha] at h
  linarith

omit [Nontrivial H] in
lemma dimension_mono {e f : H →L[ℂ] H} (heM : e∈M) (he : IsStarProjection e)
    (hef : e≤f) : dimension M hfac hd e≤dimension M hfac hd f :=
  dimension_mono_subEquivalent M hfac hd he (subEquivalent_of_le heM he hef)

include hfin in
lemma dimension_finset_sum {ι : Type*} (e : ι → H →L[ℂ] H)
    (heM : ∀ i,e i∈M) (he : ∀ i,IsStarProjection (e i))
    (hc : ∀ i j,i≠j → e i*e j=0) (s : Finset ι) :
    dimension M hfac hd (∑ i∈s,e i)=∑ i∈s,dimension M hfac hd (e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using dimension_zero M hfac hd hfin
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      dimension_orthogonal_add M hfac hd hfin (heM i) (M.sum_mem fun j _ => heM j)
        (he i) (orthogonal_sum_projection e he hc s) (orthogonal_mul_sum_eq_zero e hc s hi),ih]

include hfin in
lemma dimension_base (n : ℕ) :
    dimension M hfac hd (partition M hfac hd n).base=(1:ℝ)/2^n := by
  let D := partition M hfac hd n
  have hp : ∀ i,dimension M hfac hd (D.piece i)=dimension M hfac hd D.base := by
    intro i
    exact dimension_congr_equivalent M hfac hd (D.piece_projection i) D.base_projection
      (D.base_equiv_piece i).symm
  have hs := dimension_finset_sum M hfac hd hfin D.piece D.piece_mem D.piece_projection
    D.piece_cross Finset.univ
  change dimension M hfac hd (D.part Finset.univ)=_ at hs
  rw [D.part_univ,dimension_one] at hs
  simp only [hp,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  change 1=(Fintype.card (Index n):ℝ)*dimension M hfac hd D.base at hs
  rw [cardinality,Nat.cast_pow,Nat.cast_ofNat] at hs
  apply (eq_div_iff (by positivity : (2:ℝ)^n≠0)).mpr
  simpa only [mul_comm] using hs.symm

section Separable

variable [TopologicalSpace.SeparableSpace H]

include hfin

lemma dimension_eq_zero_iff {e : H →L[ℂ] H} (heM : e∈M) (he : IsStarProjection e) :
    dimension M hfac hd e=0 ↔ e=0 := by
  constructor
  · intro h
    by_contra hn
    have hp := dimension_pos M hfac hd hfin heM he hn
    linarith
  · rintro rfl
    exact dimension_zero M hfac hd hfin

lemma subEquivalent_of_dimension_le {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (h : dimension M hfac hd e≤dimension M hfac hd f) : SubEquivalent M e f := by
  rcases factor_subEquivalent_total M hfac heM hfM he hf with hcmp|hcmp
  · exact hcmp
  obtain ⟨v,hvi⟩ := hcmp
  have hqM : v.final∈M := M.mul_mem v.mem (M.star_mem' v.mem)
  have heq : dimension M hfac hd v.final=dimension M hfac hd f := by
    exact dimension_congr_equivalent M hfac hd v.final_projection hf
      (by simpa only [hvi] using v.equivalentSupports.symm)
  have hdiff := dimension_difference M hfac hd hfin heM hqM he v.final_projection v.target_le
  have hz : dimension M hfac hd (e-v.final)=0 := by
    have hn := dimension_nonneg M hfac hd (e-v.final)
    rw [heq] at hdiff
    linarith
  have heq' : v.final=e := sub_eq_zero.mp
    ((dimension_eq_zero_iff M hfac hd hfin (M.sub_mem heM hqM)
      (v.residual_target_projection he)).mp hz) |>.symm
  refine ⟨v.adjoint,?_⟩
  simpa only [Link.adjoint_initial] using heq'

lemma equivalent_of_dimension_eq {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (h : dimension M hfac hd e=dimension M hfac hd f) : Equivalent M e f := by
  obtain ⟨v,hvi⟩ := subEquivalent_of_dimension_le M hfac hd hfin heM hfM he hf h.le
  have hqM : v.final∈M := M.mul_mem v.mem (M.star_mem' v.mem)
  have hq : dimension M hfac hd v.final=dimension M hfac hd e :=
    dimension_congr_equivalent M hfac hd v.final_projection he (by simpa only [hvi] using v.equivalentSupports.symm)
  have hz : dimension M hfac hd (f-v.final)=0 := by
    rw [dimension_difference M hfac hd hfin hfM hqM hf v.final_projection v.target_le,hq,h,sub_self]
  have hp := (dimension_eq_zero_iff M hfac hd hfin (M.sub_mem hfM hqM)
    (v.residual_target_projection hf)).mp hz
  exact ⟨v,hvi,(sub_eq_zero.mp hp).symm⟩

end Separable

end Kadison.PartialIsometryOrder.DyadicPartition

end

end
end

end OAI

-- CoherentComparison
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace Topology

open Filter

namespace Kadison.PartialIsometryOrder.DyadicPartition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable [Nontrivial H] [TopologicalSpace.SeparableSpace H]

variable (M : VonNeumannAlgebra H) (hfac : FactorCorner.IsFactor M)
  (hd : DiffuseProjection.HasNoMinimalProjections M) (hfin : IsFiniteAlgebra M)

include hfin in
lemma extend_comparison {p r q : H →L[ℂ] H} (hp : IsStarProjection p)
    (hrM : r∈M) (hr : IsStarProjection r) (hqM : q∈M) (hq : IsStarProjection q)
    (hqp : q≤p) (v : Link M p r) (hvi : v.initial≤q)
    (hdr : dimension M hfac hd q≤dimension M hfac hd r) :
    ∃ w : Link M p r,v≤w ∧ w.initial=q := by
  let b : Link M q r := ⟨v.val,v.mem,v.triple,hvi,v.target_le⟩
  have hiM : b.initial∈M := M.mul_mem (M.star_mem' b.mem) b.mem
  have hfM : b.final∈M := M.mul_mem b.mem (M.star_mem' b.mem)
  have heq := dimension_congr_equivalent M hfac hd b.initial_projection b.final_projection
    b.equivalentSupports
  have hds := dimension_difference M hfac hd hfin hqM hiM hq b.initial_projection b.source_le
  have hdt := dimension_difference M hfac hd hfin hrM hfM hr b.final_projection b.target_le
  obtain ⟨u,hui⟩ := subEquivalent_of_dimension_le M hfac hd hfin
    (M.sub_mem hqM hiM) (M.sub_mem hrM hfM) (b.residual_source_projection hq)
    (b.residual_target_projection hr) (by rw [hds,hdt,heq]; linarith)
  let z := b.extend hq hr u
  have hzp : z.initial≤p := by
    apply (z.initial_projection.le_iff_mul_eq_right hp).mpr
    calc
      p*z.initial = p*(q*z.initial) := by
        rw [(z.initial_projection.le_iff_mul_eq_right hq).mp z.source_le]
      _ = z.initial := by
        rw [←mul_assoc,(hq.le_iff_mul_eq_right hp).mp hqp,
          (z.initial_projection.le_iff_mul_eq_right hq).mp z.source_le]
  let w : Link M p r := ⟨z.val,z.mem,z.triple,hzp,z.target_le⟩
  refine ⟨w,?_,?_⟩
  · exact b.le_extend hq hr u
  · change z.initial=q
    rw [Link.extend_initial,hui]
    abel

include hfin in
theorem exists_coherent_comparisons {p r : H →L[ℂ] H} (hp : IsStarProjection p)
    (hrM : r∈M) (hr : IsStarProjection r) (P : ℕ → H →L[ℂ] H)
    (hPM : ∀ n,P n∈M) (hP : ∀ n,IsStarProjection (P n)) (hmono : Monotone P)
    (hPp : ∀ n,P n≤p) (hdim : ∀ n,dimension M hfac hd (P n)≤dimension M hfac hd r) :
    ∃ v : ℕ → Link M p r,Monotone v ∧ ∀ n,(v n).initial=P n := by
  classical
  obtain ⟨b,hb⟩ := subEquivalent_of_dimension_le M hfac hd hfin (hPM 0) hrM (hP 0) hr (hdim 0)
  let V (n : ℕ) := {v : Link M p r // v.initial=P n}
  let v0 : V 0 := ⟨⟨b.val,b.mem,b.triple,b.source_le.trans (hPp 0),b.target_le⟩,hb⟩
  have hstep (n : ℕ) (v : V n) : ∃ w : V (n+1),v.val≤w.val := by
    obtain ⟨w,hvw,hw⟩ := extend_comparison M hfac hd hfin hp hrM hr (hPM (n+1))
      (hP (n+1)) (hPp (n+1)) v.val (by rw [v.property]; exact hmono (Nat.le_succ n)) (hdim (n+1))
    exact ⟨⟨w,hw⟩,hvw⟩
  let step (n : ℕ) (v : V n) : V (n+1) := (hstep n v).choose
  let v : (n : ℕ) → V n := fun n => Nat.rec v0 step n
  refine ⟨fun n => (v n).val,?_,fun n => (v n).property⟩
  apply monotone_nat_of_le_succ
  intro n
  exact (hstep n (v n)).choose_spec

include hfin in
theorem subEquivalent_of_strong_increasing {p r : H →L[ℂ] H} (hp : IsStarProjection p)
    (hrM : r∈M) (hr : IsStarProjection r) (P : ℕ → H →L[ℂ] H)
    (hPM : ∀ n,P n∈M) (hP : ∀ n,IsStarProjection (P n)) (hmono : Monotone P)
    (hPp : ∀ n,P n≤p) (hdim : ∀ n,dimension M hfac hd (P n)≤dimension M hfac hd r)
    (hlim : ∀ x,Tendsto (fun n => P n x) atTop (𝓝 (p x))) : SubEquivalent M p r := by
  obtain ⟨v,hvmono,hvi⟩ := exists_coherent_comparisons M hfac hd hfin hp hrM hr P hPM hP hmono hPp hdim
  have hc : IsChain (·≤·) (Set.range v) := by
    rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩ hne
    rcases le_total n m with h|h
    · exact Or.inl (hvmono h)
    · exact Or.inr (hvmono h)
  obtain ⟨u,hu⟩ := chain_has_upper M hp hr (Set.range v) hc (Set.range_nonempty v)
  have hPu (n : ℕ) : P n≤u.initial := by
    rw [←hvi n]
    exact ((Link.le_def _ _).mp (hu (Set.mem_range_self n))).1
  have hEq : u.initial*p=p := by
    ext x
    have hconv := u.initial.continuous.tendsto (p x) |>.comp (hlim x)
    have heq (n : ℕ) : u.initial (P n x)=P n x := by
      exact congrArg (fun T : H →L[ℂ] H => T x)
        (((hP n).le_iff_mul_eq_right u.initial_projection).mp (hPu n))
    have hconv' : Tendsto (fun n => u.initial (P n x)) atTop (𝓝 (p x)) := by
      simpa only [heq] using hlim x
    exact tendsto_nhds_unique hconv hconv'
  refine ⟨u,le_antisymm u.source_le ((hp.le_iff_mul_eq_right u.initial_projection).mpr hEq)⟩

end Kadison.PartialIsometryOrder.DyadicPartition

end

end
end

end OAI

-- DyadicDimensionNormal
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace Topology

open Filter

namespace Kadison.PartialIsometryOrder.DyadicPartition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable [Nontrivial H] [TopologicalSpace.SeparableSpace H]

variable (M : VonNeumannAlgebra H) (hfac : FactorCorner.IsFactor M)
  (hd : DiffuseProjection.HasNoMinimalProjections M) (hfin : IsFiniteAlgebra M)

include hfin in
theorem dimension_tendsto_of_strong_increasing {p : H →L[ℂ] H}
    (hpM : p∈M) (hp : IsStarProjection p) (P : ℕ → H →L[ℂ] H)
    (hPM : ∀ n,P n∈M) (hP : ∀ n,IsStarProjection (P n)) (hmono : Monotone P)
    (hPp : ∀ n,P n≤p) (hlim : ∀ x,Tendsto (fun n => P n x) atTop (𝓝 (p x))) :
    Tendsto (fun n => dimension M hfac hd (P n)) atTop (𝓝 (dimension M hfac hd p)) := by
  let d (n : ℕ) := dimension M hfac hd (P n)
  let L := sSup (Set.range d)
  have hdmono : Monotone d := fun n m h => dimension_mono M hfac hd (hPM n) (hP n) (hmono h)
  have hb : BddAbove (Set.range d) := ⟨1,by
    rintro _ ⟨n,rfl⟩
    exact dimension_le_one M hfac hd (P n)⟩
  have hnL (n : ℕ) : d n≤L := le_csSup hb (Set.mem_range_self n)
  have hLpos : 0≤L := (dimension_nonneg M hfac hd (P 0)).trans (hnL 0)
  have hLp : L≤dimension M hfac hd p := by
    apply csSup_le (Set.range_nonempty d)
    rintro _ ⟨n,rfl⟩
    exact dimension_mono M hfac hd (hPM n) (hP n) (hPp n)
  have hLeq : L=dimension M hfac hd p := by
    by_contra hne
    have hlt : L<dimension M hfac hd p := lt_of_le_of_ne hLp hne
    have ht : Tendsto (fun n : ℕ => (1:ℝ)/2^n) atTop (𝓝 0) := by
      simpa only [div_pow,one_pow] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ))
          (by norm_num : (1/2:ℝ)<1))
    obtain ⟨n,hn⟩ := (ht.eventually_lt_const (sub_pos.mpr hlt)).exists
    let D := partition M hfac hd n
    have hDb : dimension M hfac hd D.base=(1:ℝ)/2^n := dimension_base M hfac hd hfin n
    have hDpos : 0<dimension M hfac hd D.base := by rw [hDb]; positivity
    have hDp : dimension M hfac hd D.base≤dimension M hfac hd p := by rw [hDb]; linarith
    obtain ⟨v,hvi⟩ := subEquivalent_of_dimension_le M hfac hd hfin D.base_mem hpM
      D.base_projection hp hDp
    have hqM : v.final∈M := M.mul_mem v.mem (M.star_mem' v.mem)
    have hq : dimension M hfac hd v.final=dimension M hfac hd D.base :=
      dimension_congr_equivalent M hfac hd v.final_projection D.base_projection
        (by simpa only [hvi] using v.equivalentSupports.symm)
    have hr := v.residual_target_projection hp
    have hdr := dimension_difference M hfac hd hfin hpM hqM hp v.final_projection v.target_le
    have hPr : ∀ k,dimension M hfac hd (P k)≤dimension M hfac hd (p-v.final) := by
      intro k
      have hk := hnL k
      change dimension M hfac hd (P k)≤L at hk
      rw [hdr,hq,hDb]
      linarith
    have hcmp := subEquivalent_of_strong_increasing M hfac hd hfin hp
      (M.sub_mem hpM hqM) hr P hPM hP hmono hPp hPr hlim
    have heq : p-v.final=p := finite_subEquivalent_antisymm_of_le hfin hpM hp
      (sub_le_self _ v.final_projection.nonneg) hcmp
    rw [heq,hq] at hdr
    linarith
  rw [←hLeq]
  exact tendsto_atTop_ciSup hdmono hb

end Kadison.PartialIsometryOrder.DyadicPartition

end

end
end

end OAI

-- NormalizedTrace
namespace OAI

noncomputable section

section

noncomputable section

open Filter

open scoped ComplexOrder InnerProductSpace Topology

namespace Kadison.TraceDimension

open PartialIsometryOrder PartialIsometryOrder.DyadicPartition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable [Nontrivial H] [TopologicalSpace.SeparableSpace H]

variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)

variable (hτ : ∀ a b : M,τ (a*b)=τ (b*a))

variable (hfac : FactorCorner.IsFactor M) (hd : DiffuseProjection.HasNoMinimalProjections M)

variable (hfin : IsFiniteAlgebra M) (hone : τ 1=1)

include hτ hfac hd hfin hone

theorem positive_faithful (a : M) (ha : 0≤a) (hzero : τ a=0) : a=0 := by
  apply ProjectionFaithfulFunctional.positive_eq_zero_of_projection_faithful M τ _ a ha hzero
  intro p hp hτp
  have he := trace_projection_dimension M τ hτ hfac hd hfin hone p.property hp
  rw [hτp,Complex.zero_re] at he
  apply Subtype.ext
  exact (dimension_eq_zero_iff M hfac hd hfin p.property hp).mp he.symm

theorem faithful (a : M) (hzero : τ (star a*a)=0) : a=0 := by
  have he := positive_faithful M τ hτ hfac hd hfin hone (star a*a) (star_mul_self_nonneg a) hzero
  apply norm_eq_zero.mp
  have hn := congrArg norm he
  rw [CStarRing.norm_star_mul_self,norm_zero] at hn
  nlinarith [norm_nonneg a]

omit [TopologicalSpace.SeparableSpace H] in
lemma projection_value {p : H →L[ℂ] H} (hpM : p∈M) (hp : IsStarProjection p) :
    τ ⟨p,hpM⟩=(dimension M hfac hd p:ℝ) := by
  apply Complex.ext
  · exact trace_projection_dimension M τ hτ hfac hd hfin hone hpM hp
  · exact (τ.map_nonneg hp.nonneg).2.symm

theorem projection_tendsto
    (p : M) (hp : IsStarProjection (p:H →L[ℂ] H)) (P : ℕ → M)
    (hP : ∀ n,IsStarProjection (P n:H →L[ℂ] H))
    (hmono : Monotone (fun n => (P n:H →L[ℂ] H)))
    (hPp : ∀ n,(P n:H →L[ℂ] H)≤(p:H →L[ℂ] H))
    (hlim : ∀ x,Tendsto (fun n => (P n:H →L[ℂ] H) x) atTop (𝓝 ((p:H →L[ℂ] H) x))) :
    Tendsto (fun n => τ (P n)) atTop (𝓝 (τ p)) := by
  have he : ∀ n,τ (P n)=(dimension M hfac hd (P n):ℝ) := fun n =>
    projection_value M τ hτ hfac hd hfin hone (P n).property (hP n)
  simp_rw [he]
  rw [projection_value M τ hτ hfac hd hfin hone p.property hp]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp
    (dimension_tendsto_of_strong_increasing M hfac hd hfin p.property hp
      (fun n => (P n:H →L[ℂ] H)) (fun n => (P n).property) hP hmono hPp hlim)

end Kadison.TraceDimension

end

end
end

end OAI

-- DeMarrCenter
namespace OAI

noncomputable section

section

noncomputable section

open Set

open scoped BigOperators

namespace Kadison.DeMarrCenter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_center {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    (D : ℝ) (hD : 0<D) (hdiam : ∀ x∈K,∀ y∈K,dist x y≤D) :
    ∃ c∈convexHull ℝ K,∃ r : ℝ,0≤r ∧ r<D ∧ ∀ x∈K,dist c x≤r := by
  classical
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball (x:E) (D/2))
    (fun _ => Metric.isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x,hx⟩,by simpa only [Metric.mem_ball,dist_self] using half_pos hD⟩)
  have htn : t.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨i,hi⟩
  have hcard : 0<(t.card : ℝ) := by exact_mod_cast htn.card_pos
  let c : E := (t.card : ℝ)⁻¹ • ∑ i∈t,(i:E)
  let r : ℝ := (t.card : ℝ)⁻¹*(D/2+((t.erase htn.choose).card : ℝ)*D)
  have herase (i : K) (hi : i∈t) : ((t.erase i).card : ℝ)=(t.card : ℝ)-1 := by
    have hc := Finset.card_erase_add_one hi
    have hc' : ((t.erase i).card : ℝ)+1=(t.card : ℝ) := by exact_mod_cast hc
    linarith
  have hcent : c∈convexHull ℝ K := by
    have hh := t.centerMass_mem_convexHull (R:=ℝ) (s:=K) (w:=fun _ => (1:ℝ))
      (fun _ _ => zero_le_one) (by simpa only [Finset.sum_const,nsmul_eq_mul,smul_eq_mul,mul_one] using hcard)
      (fun i _ => i.property)
    simpa only [Finset.centerMass,Finset.sum_const,nsmul_eq_mul,smul_eq_mul,mul_one,one_smul] using hh
  have hr : 0≤r := mul_nonneg (inv_nonneg.mpr hcard.le)
    (add_nonneg (half_pos hD).le (mul_nonneg (Nat.cast_nonneg _) hD.le))
  have hrD : r<D := by
    dsimp [r]
    rw [herase _ htn.choose_spec]
    apply (inv_mul_lt_iff₀ hcard).mpr
    nlinarith
  refine ⟨c,hcent,r,hr,hrD,?_⟩
  intro x hx
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (ht hx)
  have hid : dist (i:E) x≤D/2 := by
    rw [dist_comm]
    exact hxi.le
  have hs : ∑ j∈t,dist (j:E) x≤D/2+((t.erase i).card : ℝ)*D := by
    rw [←Finset.sum_erase_add _ _ hi]
    have hb : ∑ j∈t.erase i,dist (j:E) x≤((t.erase i).card : ℝ)*D := by
      simpa only [Finset.sum_const,nsmul_eq_mul] using
        (Finset.sum_le_sum (s:=t.erase i) (fun j _ => hdiam j j.property x hx))
    linarith
  have hcx : c-x=(t.card : ℝ)⁻¹ • ∑ j∈t,((j:E)-x) := by
    rw [Finset.sum_sub_distrib,smul_sub,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℝ]
    dsimp [c]
    rw [smul_smul,inv_mul_cancel₀ hcard.ne',one_smul]
  rw [dist_eq_norm,hcx,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hcard)]
  calc
    _ ≤ (t.card : ℝ)⁻¹*∑ j∈t,‖(j:E)-x‖ := mul_le_mul_of_nonneg_left
      (norm_sum_le _ _) (inv_nonneg.mpr hcard.le)
    _ ≤ (t.card : ℝ)⁻¹*(D/2+((t.erase i).card : ℝ)*D) := by
      simp only [←dist_eq_norm]
      exact mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hcard.le)
    _ = r := by dsimp [r]; rw [herase i hi,herase _ htn.choose_spec]

end Kadison.DeMarrCenter

end

end
end

end OAI

-- BaireSmallPiece
namespace OAI

noncomputable section

section

noncomputable section

open Set TopologicalSpace

namespace Kadison.BaireSmallPiece

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [MetricSpace E]

theorem exists_open_piece (j : X → E) {C : Set X} (hC : IsCompact C)
    (hne : C.Nonempty) (hsep : IsSeparable (j '' C))
    (hball : ∀ y : E,∀ r : ℝ,IsClosed {x : X | dist (j x) y≤r})
    (ε : ℝ) (hε : 0<ε) :
    ∃ U : Set X,IsOpen U ∧ (C∩U).Nonempty ∧
      ∀ x∈C∩U,∀ y∈C∩U,dist (j x) (j y)<ε := by
  classical
  obtain ⟨D,hDc,hD⟩ := hsep
  have : Countable D := hDc.to_subtype
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have : Nonempty C := hne.to_subtype
  let A : D → Set C := fun d => {x | dist (j x) d≤ε/4}
  have hAc (d : D) : IsClosed (A d) := (hball d (ε/4)).preimage continuous_subtype_val
  have hAu : ⋃ d,A d=univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    have hx : j x∈closure D := hD ⟨x,x.property,rfl⟩
    obtain ⟨d,hd,hxd⟩ := Metric.mem_closure_iff.mp hx (ε/4) (by positivity)
    exact mem_iUnion.mpr ⟨⟨d,hd⟩,hxd.le⟩
  obtain ⟨d,hd⟩ := nonempty_interior_of_iUnion_of_closed hAc hAu
  obtain ⟨U,hU,hUi⟩ := isOpen_induced_iff.mp (show IsOpen (interior (A d)) from isOpen_interior)
  refine ⟨U,hU,?_,?_⟩
  · obtain ⟨x,hx⟩ := hd
    refine ⟨x,x.property,?_⟩
    have hx' : x∈Subtype.val ⁻¹' U := by rw [hUi]; exact hx
    exact hx'
  · intro x hx y hy
    have hxd : dist (j x) d≤ε/4 := by
      change (⟨x,hx.1⟩ : C)∈A d
      apply interior_subset (s:=A d)
      rw [←hUi]
      exact (show (⟨x,hx.1⟩ : C)∈Subtype.val ⁻¹' U from hx.2)
    have hyd : dist (j y) d≤ε/4 := by
      change (⟨y,hy.1⟩ : C)∈A d
      apply interior_subset (s:=A d)
      rw [←hUi]
      exact (show (⟨y,hy.1⟩ : C)∈Subtype.val ⁻¹' U from hy.2)
    calc
      dist (j x) (j y) ≤ dist (j x) d+dist (d : E) (j y) := dist_triangle _ _ _
      _ ≤ ε/4+ε/4 := add_le_add hxd (by simpa only [dist_comm] using hyd)
      _ < ε := by linarith

end Kadison.BaireSmallPiece

end

end
end

end OAI

-- CompactInvariant
namespace OAI

noncomputable section

section

noncomputable section

open Set

namespace Kadison.CompactInvariant

variable {G E : Type*} [Monoid G] [TopologicalSpace E] [T2Space E] [MulAction G E]

def Invariant (S : Set E) : Prop := ∀ g : G,∀ x∈S,g • x∈S

omit [TopologicalSpace E] [T2Space E] in
lemma invariant_sInter {F : Set (Set E)} (hF : ∀ S∈F,Invariant (G:=G) S) :
    Invariant (G:=G) (⋂₀ F) := by
  intro g x hx
  exact fun S hS => hF S hS g x (hx S hS)

theorem exists_minimal {C : Set E} (hC : IsCompact C) (hne : C.Nonempty)
    (hinv : Invariant (G:=G) C) (P : Set E → Prop) (hP : P C)
    (hPi : ∀ F : Set (Set E),F.Nonempty → (∀ S∈F,P S) → P (⋂₀ F)) :
    ∃ K : Set E,Minimal (fun S => S⊆C ∧ S.Nonempty ∧ IsClosed S ∧
      Invariant (G:=G) S ∧ P S) K := by
  apply zorn_superset
  intro F hFC hF
  obtain rfl | hFn := F.eq_empty_or_nonempty
  · exact ⟨C,⟨subset_rfl,hne,hC.isClosed,hinv,hP⟩,by simp⟩
  have hsub : ⋂₀ F⊆C := by
    obtain ⟨S,hS⟩ := hFn
    exact (sInter_subset_of_mem hS).trans (hFC hS).1
  have hneI : (⋂₀ F).Nonempty := by
    have : Nonempty F := hFn.to_subtype
    rw [sInter_eq_iInter]
    apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    · intro S T
      obtain hST | hTS := hF.total S.property T.property
      · exact ⟨S,subset_rfl,hST⟩
      · exact ⟨T,hTS,subset_rfl⟩
    · exact fun S => (hFC S.property).2.1
    · exact fun S => hC.of_isClosed_subset (hFC S.property).2.2.1 (hFC S.property).1
    · exact fun S => (hFC S.property).2.2.1
  refine ⟨⋂₀ F,⟨hsub,hneI,isClosed_sInter (fun S hS => (hFC hS).2.2.1),
    invariant_sInter (fun S hS => (hFC hS).2.2.2.1),hPi F hFn (fun S hS => (hFC hS).2.2.2.2)⟩,?_⟩
  exact fun S hS => sInter_subset_of_mem hS

lemma exists_minimal_compact {C : Set E} (hC : IsCompact C) (hne : C.Nonempty)
    (hinv : Invariant (G:=G) C) :
    ∃ K : Set E,Minimal (fun S => S⊆C ∧ S.Nonempty ∧ IsClosed S ∧
      Invariant (G:=G) S) K := by
  obtain ⟨K,hK⟩ := exists_minimal hC hne hinv (fun _ => True) trivial (by simp)
  refine ⟨K,⟨⟨hK.prop.1,hK.prop.2.1,hK.prop.2.2.1,hK.prop.2.2.2.1⟩,?_⟩⟩
  intro S hS hSK
  exact hK.le_of_le ⟨hS.1,hS.2.1,hS.2.2.1,hS.2.2.2,trivial⟩ hSK

variable [AddCommGroup E] [Module ℝ E]

lemma exists_minimal_convex {C : Set E} (hC : IsCompact C) (hne : C.Nonempty)
    (hinv : Invariant (G:=G) C) (hconv : Convex ℝ C) :
    ∃ K : Set E,Minimal (fun S => S⊆C ∧ S.Nonempty ∧ IsClosed S ∧
      Invariant (G:=G) S ∧ Convex ℝ S) K :=
  exists_minimal hC hne hinv (Convex ℝ) hconv (fun _ _ h => convex_sInter h)

end Kadison.CompactInvariant

end

end
end

end OAI

-- MinimalOrbit
namespace OAI

noncomputable section

section

noncomputable section

open Set

namespace Kadison.CompactInvariant

variable {G X : Type*} [Group G] [TopologicalSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X]

omit [T2Space X] in
lemma invariant_closure {S : Set X} (hS : Invariant (G:=G) S) :
    Invariant (G:=G) (closure S) := by
  intro g x hx
  apply closure_mono (show (fun y : X => g • y) '' S⊆S from by
    rintro _ ⟨y,hy,rfl⟩; exact hS g y hy)
  exact mem_closure_image (continuous_const_smul g).continuousAt hx

omit [TopologicalSpace X] [T2Space X] [ContinuousConstSMul G X] in
lemma invariant_orbit (x : X) : Invariant (G:=G) (MulAction.orbit G x) := by
  intro g y hy
  obtain ⟨h,rfl⟩ := hy
  exact ⟨g*h,mul_smul g h x⟩

omit [T2Space X] in
lemma minimal_orbit_closure {C K : Set X}
    (hK : Minimal (fun S => S⊆C ∧ S.Nonempty ∧ IsClosed S ∧ Invariant (G:=G) S) K)
    {x : X} (hx : x∈K) : closure (MulAction.orbit G x)=K := by
  have ho : MulAction.orbit G x⊆K := by
    rintro y ⟨g,rfl⟩
    exact hK.prop.2.2.2 g x hx
  have hs : closure (MulAction.orbit G x)⊆K := closure_minimal ho hK.prop.2.2.1
  apply hs.antisymm
  apply hK.le_of_le _ hs
  exact ⟨hs.trans hK.prop.1,⟨x,subset_closure ⟨1,one_smul G x⟩⟩,isClosed_closure,
    invariant_closure (invariant_orbit x)⟩

omit [T2Space X] in
lemma minimal_finite_open_cover {C K : Set X} (hcomp : IsCompact K)
    (hK : Minimal (fun S => S⊆C ∧ S.Nonempty ∧ IsClosed S ∧ Invariant (G:=G) S) K)
    {U : Set X} (hU : IsOpen U) (hne : (K∩U).Nonempty) :
    ∃ t : Finset G,K⊆⋃ g∈t,(fun x : X => g • x) ⁻¹' U := by
  apply hcomp.elim_finite_subcover (fun g : G => (fun x : X => g • x) ⁻¹' U)
    (fun g => hU.preimage (continuous_const_smul g))
  intro x hx
  obtain ⟨y,hyK,hyU⟩ := hne
  have hycl : y∈closure (MulAction.orbit G x) := by
    rw [minimal_orbit_closure hK hx]
    exact hyK
  obtain ⟨z,hzU,hzorbit⟩ := mem_closure_iff.mp hycl U hU hyU
  obtain ⟨g,rfl⟩ := hzorbit
  exact mem_iUnion.mpr ⟨g,hzU⟩

end Kadison.CompactInvariant

end

end
end

end OAI

-- MinimalNormCompact
namespace OAI

noncomputable section

section

noncomputable section

open Set TopologicalSpace

namespace Kadison.CompactInvariant

variable {G X E : Type*} [Group G] [TopologicalSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X] [MetricSpace E] [CompleteSpace E]

theorem minimal_norm_compact (j : X ≃ E) (hj : Continuous j.symm)
    (hball : ∀ y : E,∀ r : ℝ,IsClosed {x : X | dist (j x) y≤r})
    (hiso : ∀ g : G,∀ x y : X,dist (j (g • x)) (j (g • y))=dist (j x) (j y))
    {C K : Set X} (hcomp : IsCompact K)
    (hK : Minimal (fun S => S⊆C ∧ S.Nonempty ∧ IsClosed S ∧ Invariant (G:=G) S) K)
    (hsep : IsSeparable (j '' K)) : IsCompact (j '' K) := by
  classical
  have hclosed : IsClosed (j '' K) := by
    have he : j '' K=j.symm ⁻¹' K := by
      ext y
      simp only [mem_image,mem_preimage]
      constructor
      · rintro ⟨x,hx,rfl⟩; simpa only [j.symm_apply_apply] using hx
      · intro hy; exact ⟨j.symm y,hy,j.apply_symm_apply y⟩
    rw [he]
    exact hK.prop.2.2.1.preimage hj
  apply isCompact_iff_totallyBounded_isComplete.mpr
  refine ⟨?_,hclosed.isComplete⟩
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨U,hU,hUn,hd⟩ := BaireSmallPiece.exists_open_piece j hcomp hK.prop.2.1 hsep hball ε hε
  obtain ⟨u,huK,huU⟩ := hUn
  obtain ⟨t,ht⟩ := minimal_finite_open_cover hcomp hK hU ⟨u,huK,huU⟩
  let T : Set E := (fun g : G => j (g⁻¹ • u)) '' (t : Set G)
  refine ⟨T,t.finite_toSet.image _,?_⟩
  rintro y ⟨x,hx,rfl⟩
  obtain ⟨g,hg,hgx⟩ := mem_iUnion₂.mp (ht hx)
  refine mem_iUnion₂.mpr ⟨j (g⁻¹ • u),⟨g,hg,rfl⟩,?_⟩
  change dist (j x) (j (g⁻¹ • u))<ε
  rw [←hiso g x (g⁻¹ • u)]
  simp only [smul_inv_smul]
  exact hd (g • x) ⟨hK.prop.2.2.2 g x hx,hgx⟩ u ⟨huK,huU⟩

end Kadison.CompactInvariant

end

end
end

end OAI

-- NormSeparableFixedPoint
namespace OAI

noncomputable section

section

noncomputable section

open Set TopologicalSpace

namespace Kadison.CompactInvariant

variable {G X E : Type*} [Group G] [TopologicalSpace X] [T2Space X]
  [AddCommGroup X] [Module ℝ X] [MulAction G X] [ContinuousConstSMul G X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem exists_fixed_point (j : X ≃ₗ[ℝ] E) (hj : Continuous j.symm)
    (hball : ∀ y : E,∀ r : ℝ,IsClosed {x : X | dist (j x) y≤r})
    (hiso : ∀ g : G,∀ x y : X,dist (j (g • x)) (j (g • y))=dist (j x) (j y))
    {C : Set X} (hcomp : IsCompact C) (hne : C.Nonempty) (hconv : Convex ℝ C)
    (hinv : Invariant (G:=G) C) (hsep : IsSeparable (j '' C)) :
    ∃ x∈C,∀ g : G,g • x=x := by
  classical
  obtain ⟨C₀,hC₀⟩ := exists_minimal_convex hcomp hne hinv hconv
  have hCcomp : IsCompact C₀ := hcomp.of_isClosed_subset hC₀.prop.2.2.1 hC₀.prop.1
  obtain ⟨K,hK⟩ := exists_minimal_compact hCcomp hC₀.prop.2.1 hC₀.prop.2.2.2.1
  have hKcomp : IsCompact K := hCcomp.of_isClosed_subset hK.prop.2.2.1 hK.prop.1
  have hnormcomp : IsCompact (j '' K) := minimal_norm_compact j.toEquiv hj hball hiso
    hKcomp hK (hsep.mono (image_mono (hK.prop.1.trans hC₀.prop.1)))
  have hsubsingleton : (j '' K).Subsingleton := by
    by_contra hnot
    have hnontriv : (j '' K).Nontrivial := Set.not_subsingleton_iff.mp hnot
    let D := Metric.diam (j '' K)
    have hD : 0<D := Metric.diam_pos hnontriv hnormcomp.isBounded
    have hdiam : ∀ x∈j '' K,∀ y∈j '' K,dist x y≤D :=
      fun _ hx _ hy => Metric.dist_le_diam_of_mem hnormcomp.isBounded hx hy
    obtain ⟨c,hc,r,hr,hrD,hcr⟩ := DeMarrCenter.exists_center hnormcomp
      (hK.prop.2.1.image j) D hD hdiam
    have hcin : j.symm c∈C₀ := by
      change c∈convexHull ℝ (j.toLinearMap '' K) at hc
      rw [←j.toLinearMap.image_convexHull] at hc
      obtain ⟨z,hz,rfl⟩ := hc
      change j.symm (j z)∈C₀
      rw [j.symm_apply_apply]
      exact convexHull_min hK.prop.1 hC₀.prop.2.2.2.2 hz
    let L : Set X := C₀∩⋂ x∈K,j ⁻¹' Metric.closedBall (j x) r
    have hLc : IsClosed L := hC₀.prop.2.2.1.inter (isClosed_iInter fun x =>
      isClosed_iInter fun _ => hball (j x) r)
    have hLconv : Convex ℝ L := hC₀.prop.2.2.2.2.inter (convex_iInter fun x =>
      convex_iInter fun _ => (convex_closedBall (j x) r).linear_preimage j.toLinearMap)
    have hLne : L.Nonempty := by
      refine ⟨j.symm c,hcin,?_⟩
      apply mem_iInter₂.mpr
      intro x hx
      change dist (j (j.symm c)) (j x)≤r
      rw [j.apply_symm_apply]
      exact hcr _ ⟨x,hx,rfl⟩
    have hLinv : Invariant (G:=G) L := by
      intro g z hz
      refine ⟨hC₀.prop.2.2.2.1 g z hz.1,mem_iInter₂.mpr ?_⟩
      intro x hx
      have hgi : g⁻¹ • x∈K := hK.prop.2.2.2 g⁻¹ x hx
      have hb : dist (j z) (j (g⁻¹ • x))≤r := mem_iInter₂.mp hz.2 _ hgi
      change dist (j (g • z)) (j x)≤r
      rw [←hiso g z (g⁻¹ • x),smul_inv_smul] at hb
      exact hb
    have hCL : C₀⊆L := hC₀.le_of_le
      ⟨(inter_subset_left.trans hC₀.prop.1),hLne,hLc,hLinv,hLconv⟩ inter_subset_left
    have hDle : D≤r := by
      apply Metric.diam_le_of_forall_dist_le hr
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact mem_iInter₂.mp (hCL (hK.prop.1 hx)).2 y hy
    linarith
  obtain ⟨x,hx⟩ := hK.prop.2.1
  refine ⟨x,hC₀.prop.1 (hK.prop.1 hx),?_⟩
  intro g
  apply j.injective
  exact hsubsingleton ⟨g • x,hK.prop.2.2.2 g x hx,rfl⟩ ⟨x,hx,rfl⟩

end Kadison.CompactInvariant

end

end
end

end OAI

-- WeakDualHull
namespace OAI

noncomputable section

section

noncomputable section

open scoped Topology ComplexOrder

namespace Kadison.WeakDualHull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

local instance : AddCommGroup (WeakDual ℂ E) := inferInstanceAs (AddCommGroup (E →L[ℂ] ℂ))

local instance : Module ℝ (WeakDual ℂ E) := inferInstanceAs (Module ℝ (E →L[ℂ] ℂ))

def hull (S : Set (WeakDual ℂ E)) : Set (WeakDual ℂ E) := closure (convexHull ℝ S)

lemma subset_hull (S : Set (WeakDual ℂ E)) : S⊆hull S :=
  (subset_convexHull ℝ S).trans subset_closure

lemma convex_hull (S : Set (WeakDual ℂ E)) : Convex ℝ (hull S) :=
  (convex_convexHull ℝ S).closure

lemma eval_norm_le {S : Set (WeakDual ℂ E)} (a : E) (R : ℝ)
    (h : ∀ f∈S,‖f a‖≤R) {f : WeakDual ℂ E} (hf : f∈hull S) : ‖f a‖≤R := by
  have hc : IsClosed {f : WeakDual ℂ E | ‖f a‖≤R} :=
    isClosed_le (WeakDual.eval_continuous a).norm continuous_const
  have hv : Convex ℝ {f : WeakDual ℂ E | ‖f a‖≤R} := by
    intro g hg k hk s t hs ht hst
    change ‖s • g a+t • k a‖≤R
    calc
      _ ≤ ‖s • g a‖+‖t • k a‖ := norm_add_le _ _
      _ = s*‖g a‖+t*‖k a‖ := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
          abs_of_nonneg hs,abs_of_nonneg ht]
      _ ≤ s*R+t*R := add_le_add (mul_le_mul_of_nonneg_left hg hs)
        (mul_le_mul_of_nonneg_left hk ht)
      _ = R := by rw [←add_mul,hst,one_mul]
  exact closure_minimal (convexHull_min h hv) hc hf

lemma norm_le {S : Set (WeakDual ℂ E)} (R : ℝ) (hR : 0≤R)
    (h : ∀ f∈S,‖f.toStrongDual‖≤R) {f : WeakDual ℂ E} (hf : f∈hull S) :
    ‖f.toStrongDual‖≤R := by
  apply ContinuousLinearMap.opNorm_le_bound _ hR
  intro a
  exact eval_norm_le a (R*‖a‖) (fun g hg =>
    (g.toStrongDual.le_opNorm a).trans (mul_le_mul_of_nonneg_right (h g hg) (norm_nonneg a))) hf

lemma compact_hull {S : Set (WeakDual ℂ E)} (R : ℝ) (hR : 0≤R)
    (h : ∀ f∈S,‖f.toStrongDual‖≤R) : IsCompact (hull S) := by
  apply (WeakDual.isCompact_closedBall (0 : StrongDual ℂ E) R).of_isClosed_subset isClosed_closure
  intro f hf
  simpa only [Set.mem_preimage,Metric.mem_closedBall,dist_zero_right] using norm_le R hR h hf

lemma eval_eq {S : Set (WeakDual ℂ E)} (a : E) (c : ℂ)
    (h : ∀ f∈S,f a=c) {f : WeakDual ℂ E} (hf : f∈hull S) : f a=c := by
  have hc : IsClosed {f : WeakDual ℂ E | f a=c} :=
    isClosed_eq (WeakDual.eval_continuous a) continuous_const
  have hv : Convex ℝ {f : WeakDual ℂ E | f a=c} := by
    intro g hg k hk s t _ _ hst
    change (s • g a+t • k a)=c
    rw [hg,hk,←add_smul,hst,one_smul]
  exact closure_minimal (convexHull_min h hv) hc hf

lemma eval_nonneg {S : Set (WeakDual ℂ E)} (a : E)
    (h : ∀ f∈S,0≤f a) {f : WeakDual ℂ E} (hf : f∈hull S) : 0≤f a := by
  have hc : IsClosed {f : WeakDual ℂ E | 0≤f a} :=
    isClosed_le continuous_const (WeakDual.eval_continuous a)
  have hv : Convex ℝ {f : WeakDual ℂ E | 0≤f a} := by
    intro g hg k hk s t hs ht _
    change 0 ≤ s • g a+t • k a
    exact add_nonneg (smul_nonneg hs (show 0≤g a from hg))
      (smul_nonneg ht (show 0≤k a from hk))
  exact closure_minimal (convexHull_min h hv) hc hf

end Kadison.WeakDualHull

end

end
end

end OAI

-- ProjectionJoin
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace

namespace Kadison.ProjectionJoin

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def remainder (p q : H →L[ℂ] H) : H →L[ℂ] H := Polar.leftSupport ((1-p)*q)

def join (p q : H →L[ℂ] H) : H →L[ℂ] H := p+remainder p q

lemma remainder_projection (p q : H →L[ℂ] H) : IsStarProjection (remainder p q) :=
  Polar.isProjection_leftSupport _

lemma remainder_le {p : H →L[ℂ] H} (hp : IsStarProjection p) (q : H →L[ℂ] H) :
    remainder p q≤1-p := by
  apply Polar.leftSupport_le _ _ hp.one_sub
  rw [←mul_assoc,hp.one_sub.isIdempotentElem.eq]

lemma remainder_mul {p : H →L[ℂ] H} (hp : IsStarProjection p) (q : H →L[ℂ] H) :
    remainder p q*p=0 := by
  have h := ((remainder_projection p q).le_iff_mul_eq_left hp.one_sub).mp (remainder_le hp q)
  rw [mul_sub,mul_one] at h
  exact sub_eq_self.mp h

lemma mul_remainder {p : H →L[ℂ] H} (hp : IsStarProjection p) (q : H →L[ℂ] H) :
    p*remainder p q=0 := by
  simpa only [star_mul,hp.isSelfAdjoint.star_eq,(remainder_projection p q).isSelfAdjoint.star_eq,
    star_zero] using congrArg star (remainder_mul hp q)

lemma join_projection {p : H →L[ℂ] H} (hp : IsStarProjection p) (q : H →L[ℂ] H) :
    IsStarProjection (join p q) := by
  refine ⟨?_,hp.isSelfAdjoint.add (remainder_projection p q).isSelfAdjoint⟩
  change (p+remainder p q)*(p+remainder p q)=p+remainder p q
  rw [add_mul,mul_add,mul_add,hp.isIdempotentElem.eq,(remainder_projection p q).isIdempotentElem.eq,
    mul_remainder hp q,remainder_mul hp q,add_zero,zero_add]

lemma left_le {p : H →L[ℂ] H} (hp : IsStarProjection p) (q : H →L[ℂ] H) : p≤join p q := by
  apply (hp.le_iff_mul_eq_left (join_projection hp q)).mpr
  change p*(p+remainder p q)=p
  rw [mul_add,hp.isIdempotentElem.eq,mul_remainder hp q,add_zero]

lemma right_le {p q : H →L[ℂ] H} (hp : IsStarProjection p) (hq : IsStarProjection q) : q≤join p q := by
  apply (hq.le_iff_mul_eq_right (join_projection hp q)).mpr
  have hs : remainder p q*((1-p)*q)=(1-p)*q := Polar.leftSupport_mul _
  have hsp : remainder p q*(1-p)=remainder p q := by
    rw [mul_sub,mul_one,remainder_mul hp q,sub_zero]
  rw [←mul_assoc,hsp] at hs
  change (p+remainder p q)*q=q
  rw [add_mul,hs,sub_mul,one_mul]
  abel

lemma join_le {p q r : H →L[ℂ] H} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hr : IsStarProjection r) (hpr : p≤r) (hqr : q≤r) : join p q≤r := by
  have hrp := (hp.le_iff_mul_eq_right hr).mp hpr
  have hrq := (hq.le_iff_mul_eq_right hr).mp hqr
  have hs : remainder p q≤r := by
    apply Polar.leftSupport_le _ _ hr
    rw [←mul_assoc,mul_sub,mul_one,hrp,sub_mul,hrq,sub_mul,one_mul]
  apply ((join_projection hp q).le_iff_mul_eq_right hr).mpr
  change r*(p+remainder p q)=p+remainder p q
  rw [mul_add,hrp,((remainder_projection p q).le_iff_mul_eq_right hr).mp hs]

lemma remainder_mem (M : VonNeumannAlgebra H) {p q : H →L[ℂ] H} (hp : p∈M) (hq : q∈M) :
    remainder p q∈M := Polar.leftSupport_mem M (M.mul_mem (M.sub_mem M.one_mem hp) hq)

lemma join_mem (M : VonNeumannAlgebra H) {p q : H →L[ℂ] H} (hp : p∈M) (hq : q∈M) :
    join p q∈M := M.add_mem hp (remainder_mem M hp hq)

open PartialIsometryOrder PartialIsometryOrder.DyadicPartition

variable [Nontrivial H] (M : VonNeumannAlgebra H) (hfac : FactorCorner.IsFactor M)
  (hd : DiffuseProjection.HasNoMinimalProjections M) (hfin : IsFiniteAlgebra M)

include hfin in
theorem dimension_join_le {p q : H →L[ℂ] H} (hpM : p∈M) (hqM : q∈M)
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    dimension M hfac hd (join p q)≤dimension M hfac hd p+dimension M hfac hd q := by
  let T := (1-p)*q
  have hTM : T∈M := M.mul_mem (M.sub_mem M.one_mem hpM) hqM
  have heq : Equivalent M (Polar.rightSupport T) (Polar.leftSupport T) := by
    let v := Polar.partialIsometry T
    refine ⟨⟨v,Polar.partialIsometry_mem_vonNeumann M hTM,Polar.partialIsometry_triple T,?_,le_rfl⟩,?_,rfl⟩
    · rw [Polar.rightSupport,Polar.partialIsometry_initial]
    · exact Polar.partialIsometry_initial T
  have hdim := dimension_congr_equivalent M hfac hd (Polar.isProjection_rightSupport T)
    (Polar.isProjection_leftSupport T) heq
  have hle : Polar.rightSupport T≤q := by
    apply Polar.rightSupport_le T q hq
    dsimp [T]
    rw [mul_assoc,hq.isIdempotentElem.eq]
  have hdle := dimension_mono M hfac hd (Polar.rightSupport_mem M hTM)
    (Polar.isProjection_rightSupport T) hle
  rw [join,dimension_orthogonal_add M hfac hd hfin hpM (remainder_mem M hpM hqM)
    hp (remainder_projection p q) (mul_remainder hp q)]
  apply add_le_add le_rfl
  change dimension M hfac hd (Polar.leftSupport T)≤_
  rw [←hdim]
  exact hdle

end Kadison.ProjectionJoin

end

end
end

end OAI

-- ProjectionStrong
namespace OAI

noncomputable section

section

noncomputable section

open Filter ContinuousLinearMapWOT

open scoped ComplexOrder InnerProductSpace Topology

namespace Kadison.ProjectionChains

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma projection_norm_sq {P : H →L[ℂ] H} (hP : IsStarProjection P) (x : H) :
    ‖P x‖^2=(inner ℂ (P x) x).re := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP.isSelfAdjoint
  have he : inner ℂ (P (P x)) x=inner ℂ (P x) (P x) := hs (P x) x
  rw [←he]
  have hp := congrArg (fun T : H →L[ℂ] H => T x) hP.isIdempotentElem.eq
  change P (P x)=P x at hp
  rw [hp]
  rfl

lemma projection_norm_mono {P Q : H →L[ℂ] H} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hPQ : P≤Q) (x : H) : ‖P x‖≤‖Q x‖ := by
  have h := (hP.le_iff_mul_eq_left hQ).mp hPQ
  have hx : P (Q x)=P x := congrArg (fun T : H →L[ℂ] H => T x) h
  rw [←hx]
  exact (P.le_opNorm (Q x)).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hP.norm_le P) (norm_nonneg (Q x)))

theorem exists_strong_sup (M : VonNeumannAlgebra H)
    (P : ℕ → H →L[ℂ] H) (hp : ∀ n,IsStarProjection (P n))
    (hmem : ∀ n,P n∈M) (hmono : Monotone P) :
    ∃ W : H →L[ℂ] H,W∈M ∧ IsStarProjection W ∧ (∀ n,P n≤W) ∧
      (∀ x,Tendsto (fun n => P n x) atTop (𝓝 (W x))) ∧
      ∀ Q : H →L[ℂ] H,IsStarProjection Q → (∀ n,P n≤Q) → W≤Q := by
  let ω : Ultrafilter ℕ := Ultrafilter.of atTop
  have hω : (ω : Filter ℕ)≤atTop := Ultrafilter.of_le atTop
  obtain ⟨W,hW,hPW,hlim,hle⟩ := monotone_ultralimit ω hω P hp hmono
  have hs (x y : H) : Tendsto (fun n => inner ℂ (P n x) y) (ω : Filter ℕ)
      (𝓝 (inner ℂ (W x) y)) := by
    have hh := tendsto_iff_forall_inner_apply_tendsto.mp hlim x y
    simpa only [RCLike.star_def,inner_conj_symm,ofCLM_apply] using hh.star
  refine ⟨W,WeakOperatorLimit.mem_vonNeumann hs M (Filter.Eventually.of_forall hmem),hW,hPW,?_,hle⟩
  intro x
  have hdiff (n : ℕ) : IsStarProjection (W-P n) :=
    (hp n).sub_of_mul_eq_left hW ((hp n).le_iff_mul_eq_left hW |>.mp (hPW n))
  have hnorm : Tendsto (fun n => ‖(W-P n) x‖^2) (ω : Filter ℕ) (𝓝 0) := by
    simp_rw [projection_norm_sq (hdiff _)]
    simp only [_root_.sub_apply,inner_sub_left,Complex.sub_re]
    simpa only [sub_self,Function.comp_apply] using (tendsto_const_nhds (x := (inner ℂ (W x) x).re)).sub (Complex.continuous_re.tendsto _ |>.comp (hs x x))
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := (hnorm.eventually_lt_const (sq_pos_of_pos hε)).exists
  refine ⟨N,?_⟩
  intro n hn
  have hle' : W-P n≤W-P N := sub_le_sub_left (hmono hn) W
  have hnm := projection_norm_mono (hdiff n) (hdiff N) hle' x
  have hlt : ‖(W-P N) x‖<ε := by nlinarith [norm_nonneg ((W-P N) x)]
  rw [dist_eq_norm,←norm_neg,neg_sub]
  exact hnm.trans_lt hlt

end Kadison.ProjectionChains

end

end
end

end OAI

-- CountableProjectionJoin
namespace OAI

noncomputable section

section

noncomputable section

open Filter

open scoped ComplexOrder InnerProductSpace Topology BigOperators

namespace Kadison.ProjectionJoin

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def finiteJoin (P : ℕ → H →L[ℂ] H) : ℕ → H →L[ℂ] H
  | 0 => 0
  | n+1 => join (finiteJoin P n) (P n)

lemma finiteJoin_projection (P : ℕ → H →L[ℂ] H) (n : ℕ) : IsStarProjection (finiteJoin P n) := by
  induction n with
  | zero => exact IsStarProjection.zero _
  | succ n ih => exact join_projection ih _

lemma finiteJoin_mem (M : VonNeumannAlgebra H) (P : ℕ → H →L[ℂ] H) (hP : ∀ n,P n∈M) (n : ℕ) :
    finiteJoin P n∈M := by
  induction n with
  | zero => exact M.zero_mem
  | succ n ih => exact join_mem M ih (hP n)

lemma finiteJoin_mono (P : ℕ → H →L[ℂ] H) : Monotone (finiteJoin P) :=
  monotone_nat_of_le_succ fun n => left_le (finiteJoin_projection P n) _

lemma le_finiteJoin_succ (P : ℕ → H →L[ℂ] H) (hP : ∀ n,IsStarProjection (P n)) (n : ℕ) :
    P n≤finiteJoin P (n+1) := right_le (finiteJoin_projection P n) (hP n)

lemma finiteJoin_le (P : ℕ → H →L[ℂ] H) (hP : ∀ n,IsStarProjection (P n))
    {Q : H →L[ℂ] H} (hQ : IsStarProjection Q) (hle : ∀ n,P n≤Q) (n : ℕ) : finiteJoin P n≤Q := by
  induction n with
  | zero => exact hQ.nonneg
  | succ n ih => exact join_le (finiteJoin_projection P n) (hP n) hQ ih (hle n)

theorem exists_countable_sup (M : VonNeumannAlgebra H) (P : ℕ → H →L[ℂ] H)
    (hP : ∀ n,IsStarProjection (P n)) (hPM : ∀ n,P n∈M) :
    ∃ W : H →L[ℂ] H,W∈M ∧ IsStarProjection W ∧ (∀ n,P n≤W) ∧
      (∀ x,Tendsto (fun n => finiteJoin P n x) atTop (𝓝 (W x))) ∧
      ∀ Q : H →L[ℂ] H,IsStarProjection Q → (∀ n,P n≤Q) → W≤Q := by
  obtain ⟨W,hWM,hW,hPW,hlim,hle⟩ := ProjectionChains.exists_strong_sup M (finiteJoin P)
    (finiteJoin_projection P) (finiteJoin_mem M P hPM) (finiteJoin_mono P)
  exact ⟨W,hWM,hW,fun n => (le_finiteJoin_succ P hP n).trans (hPW (n+1)),hlim,
    fun Q hQ hPQ => hle Q hQ (finiteJoin_le P hP hQ hPQ)⟩

def sup (M : VonNeumannAlgebra H) (P : ℕ → H →L[ℂ] H)
    (hP : ∀ n,IsStarProjection (P n)) (hPM : ∀ n,P n∈M) : H →L[ℂ] H :=
  (exists_countable_sup M P hP hPM).choose

lemma sup_mem (M : VonNeumannAlgebra H) (P : ℕ → H →L[ℂ] H)
    (hP : ∀ n,IsStarProjection (P n)) (hPM : ∀ n,P n∈M) : sup M P hP hPM∈M :=
  (exists_countable_sup M P hP hPM).choose_spec.1

lemma sup_projection (M : VonNeumannAlgebra H) (P : ℕ → H →L[ℂ] H)
    (hP : ∀ n,IsStarProjection (P n)) (hPM : ∀ n,P n∈M) : IsStarProjection (sup M P hP hPM) :=
  (exists_countable_sup M P hP hPM).choose_spec.2.1

lemma le_sup (M : VonNeumannAlgebra H) (P : ℕ → H →L[ℂ] H)
    (hP : ∀ n,IsStarProjection (P n)) (hPM : ∀ n,P n∈M) (n : ℕ) : P n≤ sup M P hP hPM :=
  (exists_countable_sup M P hP hPM).choose_spec.2.2.1 n

lemma sup_strong (M : VonNeumannAlgebra H) (P : ℕ → H →L[ℂ] H)
    (hP : ∀ n,IsStarProjection (P n)) (hPM : ∀ n,P n∈M) (x : H) :
    Tendsto (fun n => finiteJoin P n x) atTop (𝓝 (sup M P hP hPM x)) :=
  (exists_countable_sup M P hP hPM).choose_spec.2.2.2.1 x

lemma sup_le (M : VonNeumannAlgebra H) (P : ℕ → H →L[ℂ] H)
    (hP : ∀ n,IsStarProjection (P n)) (hPM : ∀ n,P n∈M)
    {Q : H →L[ℂ] H} (hQ : IsStarProjection Q) (hle : ∀ n,P n≤Q) : sup M P hP hPM≤Q :=
  (exists_countable_sup M P hP hPM).choose_spec.2.2.2.2 Q hQ hle

open PartialIsometryOrder PartialIsometryOrder.DyadicPartition

variable [Nontrivial H] [TopologicalSpace.SeparableSpace H]

variable (M : VonNeumannAlgebra H) (hfac : FactorCorner.IsFactor M)
  (hd : DiffuseProjection.HasNoMinimalProjections M) (hfin : IsFiniteAlgebra M)

include hfin

omit [TopologicalSpace.SeparableSpace H] in
lemma dimension_finiteJoin_le (P : ℕ → H →L[ℂ] H) (hP : ∀ n,IsStarProjection (P n))
    (hPM : ∀ n,P n∈M) (n : ℕ) :
    dimension M hfac hd (finiteJoin P n)≤∑ k∈Finset.range n,dimension M hfac hd (P k) := by
  induction n with
  | zero => simpa only [finiteJoin,Finset.range_zero,Finset.sum_empty] using dimension_zero M hfac hd hfin |>.le
  | succ n ih =>
    rw [finiteJoin,Finset.sum_range_succ]
    exact (dimension_join_le M hfac hd hfin (finiteJoin_mem M P hPM n) (hPM n)
      (finiteJoin_projection P n) (hP n)).trans (by linarith)

theorem dimension_sup_le (P : ℕ → H →L[ℂ] H) (hP : ∀ n,IsStarProjection (P n))
    (hPM : ∀ n,P n∈M) (b : ℕ → ℝ) (hb : Summable b)
    (hPb : ∀ n,dimension M hfac hd (P n)≤b n) :
    dimension M hfac hd (sup M P hP hPM)≤∑' n,b n := by
  have hlim := dimension_tendsto_of_strong_increasing M hfac hd hfin (sup_mem M P hP hPM)
    (sup_projection M P hP hPM) (finiteJoin P) (finiteJoin_mem M P hPM) (finiteJoin_projection P)
    (finiteJoin_mono P) (finiteJoin_le P hP (sup_projection M P hP hPM) (le_sup M P hP hPM))
    (sup_strong M P hP hPM)
  apply le_of_tendsto_of_tendsto hlim hb.hasSum.tendsto_sum_nat
  exact Filter.Eventually.of_forall fun n => (dimension_finiteJoin_le M hfac hd hfin P hP hPM n).trans
    (Finset.sum_le_sum fun k _ => hPb k)

end Kadison.ProjectionJoin

end

end
end

end OAI

-- ProjectionDimensionTopology
namespace OAI

noncomputable section

section

noncomputable section

open Filter

open scoped ComplexOrder InnerProductSpace Topology

namespace Kadison.ProjectionDimensionTopology

open PartialIsometryOrder PartialIsometryOrder.DyadicPartition ProjectionJoin

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable [Nontrivial H] [TopologicalSpace.SeparableSpace H]

variable (M : VonNeumannAlgebra H) (hfac : FactorCorner.IsFactor M)
  (hd : DiffuseProjection.HasNoMinimalProjections M) (hfin : IsFiniteAlgebra M)

include hfin

theorem strong_zero_of_geometric_dimension (P : ℕ → H →L[ℂ] H)
    (hPM : ∀ n,P n∈M) (hP : ∀ n,IsStarProjection (P n))
    (hbound : ∀ n,dimension M hfac hd (P n)≤(1/2:ℝ)^n) (x : H) :
    Tendsto (fun n => P n x) atTop (𝓝 0) := by
  let T (n : ℕ) := sup M (fun k => P (n+k)) (fun k => hP (n+k)) (fun k => hPM (n+k))
  have hTM (n : ℕ) : T n∈M := sup_mem M _ _ _
  have hTP (n : ℕ) : IsStarProjection (T n) := sup_projection M _ _ _
  have hPT (n : ℕ) : P n≤T n := by
    simpa only [Nat.add_zero] using le_sup M (fun k => P (n+k))
      (fun k => hP (n+k)) (fun k => hPM (n+k)) 0
  have hmono : Antitone T := by
    apply antitone_nat_of_succ_le
    intro n
    apply sup_le M _ _ _ (hTP n)
    intro k
    have hh := le_sup M (fun k => P (n+k)) (fun k => hP (n+k)) (fun k => hPM (n+k)) (k+1)
    simpa only [Nat.add_assoc,Nat.add_comm 1 k] using hh
  have hdim (n : ℕ) : dimension M hfac hd (T n)≤2*(1/2:ℝ)^n := by
    have hs : Summable (fun k : ℕ => (1/2:ℝ)^(n+k)) := by
      simpa only [pow_add] using (summable_geometric_of_lt_one
        (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).mul_left ((1/2:ℝ)^n)
    have hh := dimension_sup_le M hfac hd hfin (fun k => P (n+k))
      (fun k => hP (n+k)) (fun k => hPM (n+k)) (fun k => (1/2:ℝ)^(n+k)) hs
      (fun k => hbound (n+k))
    have he : (∑' k : ℕ,(1/2:ℝ)^(n+k))=2*(1/2:ℝ)^n := by
      simp only [pow_add,tsum_mul_left]
      rw [tsum_geometric_of_abs_lt_one (by norm_num : |(1/2:ℝ)|<1)]
      ring
    exact he ▸ hh
  let Q (n : ℕ) := 1-T n
  have hQM (n : ℕ) : Q n∈M := M.sub_mem M.one_mem (hTM n)
  have hQP (n : ℕ) : IsStarProjection (Q n) := (hTP n).one_sub
  have hQmono : Monotone Q := fun n m h => sub_le_sub_left (hmono h) 1
  obtain ⟨W,hWM,hWP,hQW,hlim,_⟩ := ProjectionChains.exists_strong_sup M Q hQP hQM hQmono
  have hc : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hdW : 1≤dimension M hfac hd W := by
    have ht : Tendsto (fun n : ℕ => 1-2*(1/2:ℝ)^n) atTop (𝓝 1) := by
      simpa only [mul_zero,sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.mul hc)
    apply le_of_tendsto ht
    apply Filter.Eventually.of_forall
    intro n
    have hh := dimension_mono M hfac hd (hQM n) (hQP n) (hQW n)
    change dimension M hfac hd (1-T n)≤_ at hh
    rw [dimension_complement M hfac hd hfin (hTM n) (hTP n)] at hh
    linarith [hdim n]
  have hW : W=1 := by
    have hdz : dimension M hfac hd (1-W)=0 := by
      rw [dimension_complement M hfac hd hfin hWM hWP]
      linarith [dimension_le_one M hfac hd W]
    have he := (dimension_eq_zero_iff M hfac hd hfin (M.sub_mem M.one_mem hWM)
      hWP.one_sub).mp hdz
    exact (sub_eq_zero.mp he).symm
  have hTlim : Tendsto (fun n => T n x) atTop (𝓝 0) := by
    have hh := (tendsto_const_nhds (x := x)).sub (hlim x)
    rw [hW] at hh
    simpa only [Q,sub_apply,one_apply_eq_self,sub_sub_cancel,sub_self] using hh
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun n => norm_nonneg _) (fun n =>
    ProjectionChains.projection_norm_mono (hP n) (hTP n) (hPT n) x) (by
      simpa only [norm_zero] using hTlim.norm)

theorem vector_uniform_absolute_continuity (x : H) (ε : ℝ) (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ p : H →L[ℂ] H,p∈M → IsStarProjection p →
      dimension M hfac hd p<δ → ‖p x‖<ε := by
  classical
  by_contra hn
  push Not at hn
  have hex (n : ℕ) : ∃ p : H →L[ℂ] H,p∈M ∧ IsStarProjection p ∧
      dimension M hfac hd p<(1/2:ℝ)^n ∧ ε≤‖p x‖ := hn ((1/2:ℝ)^n) (by positivity)
  choose P hPM hP hdP hnorm using hex
  have ht := strong_zero_of_geometric_dimension M hfac hd hfin P hPM hP (fun n => (hdP n).le) x
  have he := (show Tendsto (fun n => ‖P n x‖) atTop (𝓝 0) by
    simpa only [norm_zero] using ht.norm).eventually_lt_const hε
  obtain ⟨n,hn⟩ := he.exists
  exact (not_lt_of_ge (hnorm n)) hn

end Kadison.ProjectionDimensionTopology

end

end
end

end OAI

-- ProjectionDimensionUnitary
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace

namespace Kadison.PartialIsometryOrder.DyadicPartition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (M : VonNeumannAlgebra H) (hfac : FactorCorner.IsFactor M)
  (hd : DiffuseProjection.HasNoMinimalProjections M)

lemma projection_unitary_equivalent {p : H →L[ℂ] H} (hpM : p∈M) (hp : IsStarProjection p)
    (u : unitary (H →L[ℂ] H)) (hu : (u : H →L[ℂ] H)∈M) :
    Equivalent M p ((u : H →L[ℂ] H)*p*star (u : H →L[ℂ] H)) := by
  have hi : star ((u : H →L[ℂ] H)*p)*((u : H →L[ℂ] H)*p)=p := by
    simp only [star_mul,hp.isSelfAdjoint.star_eq,mul_assoc,
      ←mul_assoc (star (u : H →L[ℂ] H)),u.property.1,one_mul,hp.isIdempotentElem.eq]
  have hf : ((u : H →L[ℂ] H)*p)*star ((u : H →L[ℂ] H)*p)=
      (u : H →L[ℂ] H)*p*star (u : H →L[ℂ] H) := by
    rw [star_mul,hp.isSelfAdjoint.star_eq,←mul_assoc, mul_assoc (u : H →L[ℂ] H) p p,
      hp.isIdempotentElem.eq]
  refine ⟨⟨(u : H →L[ℂ] H)*p,M.mul_mem hu hpM,?_,hi.le,hf.le⟩,hi,hf⟩
  rw [mul_assoc,hi,mul_assoc,hp.isIdempotentElem.eq]

lemma unitary_projection {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (u : unitary (H →L[ℂ] H)) :
    IsStarProjection ((u : H →L[ℂ] H)*p*star (u : H →L[ℂ] H)) := by
  exact hp.map (Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) u)

lemma dimension_unitary {p : H →L[ℂ] H} (hpM : p∈M) (hp : IsStarProjection p)
    (u : unitary (H →L[ℂ] H)) (hu : (u : H →L[ℂ] H)∈M) :
    dimension M hfac hd ((u : H →L[ℂ] H)*p*star (u : H →L[ℂ] H))=
      dimension M hfac hd p :=
  (dimension_congr_equivalent M hfac hd hp (unitary_projection hp u)
    (projection_unitary_equivalent M hpM hp u hu)).symm

variable [Nontrivial H] [TopologicalSpace.SeparableSpace H]

variable (hfin : IsFiniteAlgebra M)

include hfin in
theorem orbit_vector_uniform_absolute_continuity (x : H) (ε : ℝ) (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ p : H →L[ℂ] H,p∈M → IsStarProjection p →
      dimension M hfac hd p<δ → ∀ u : unitary (H →L[ℂ] H),
      (u : H →L[ℂ] H)∈M → ‖p ((u : H →L[ℂ] H) x)‖<ε := by
  obtain ⟨δ,hδ,h⟩ := ProjectionDimensionTopology.vector_uniform_absolute_continuity
    M hfac hd hfin x ε hε
  refine ⟨δ,hδ,?_⟩
  intro p hpM hp hdp u hu
  have hqM : ((star u : unitary (H →L[ℂ] H)) : H →L[ℂ] H)*p*
      star ((star u : unitary (H →L[ℂ] H)) : H →L[ℂ] H)∈M :=
    M.mul_mem (M.mul_mem (M.star_mem' hu) hpM) (by simpa using hu)
  have hq := h _ hqM (unitary_projection hp (star u)) (by
    rw [dimension_unitary M hfac hd hpM hp (star u) (M.star_mem' hu)]
    exact hdp)
  simpa only [Unitary.coe_star,star_star,mul_apply_eq_comp,
    ←Unitary.coe_star,Unitary.norm_map] using hq

end Kadison.PartialIsometryOrder.DyadicPartition

end

end
end

end OAI

-- OrbitStateHull
namespace OAI

noncomputable section

section

noncomputable section

open Filter

open scoped ComplexOrder InnerProductSpace Topology

namespace Kadison.OrbitStateHull

open PartialIsometryOrder PartialIsometryOrder.DyadicPartition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (M : VonNeumannAlgebra H)

def vector (x : H) : StrongDual ℂ M :=
  LinearMap.mkContinuous
    { toFun := fun a => inner ℂ x ((a : H →L[ℂ] H) x)
      map_add' := by
        intro a b
        change inner ℂ x ((a : H →L[ℂ] H) x+(b : H →L[ℂ] H) x)=_
        exact inner_add_right _ _ _
      map_smul' := by
        intro c a
        change inner ℂ x (c • (a : H →L[ℂ] H) x)=c*inner ℂ x ((a : H →L[ℂ] H) x)
        exact inner_smul_right _ _ _ }
    (‖x‖*‖x‖) (by
      intro a
      calc
        _ ≤ ‖x‖*‖(a : H →L[ℂ] H) x‖ := norm_inner_le_norm _ _
        _ ≤ ‖x‖*(‖a‖*‖x‖) := mul_le_mul_of_nonneg_left ((a : H →L[ℂ] H).le_opNorm x) (norm_nonneg x)
        _ = ‖x‖*‖x‖*‖a‖ := by ring)

@[simp] lemma vector_apply (x : H) (a : M) :
    vector M x a=inner ℂ x ((a : H →L[ℂ] H) x) := rfl

lemma vector_norm (x : H) : ‖vector M x‖≤‖x‖*‖x‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_self_nonneg _) _

lemma vector_nonneg (x : H) {a : M} (ha : 0≤a) : 0≤vector M x a :=
  ((ContinuousLinearMap.nonneg_iff_isPositive _).mp ha).inner_nonneg_right x

def orbit (x : H) : Set (WeakDual ℂ M) :=
  {f | ∃ u : unitary (H →L[ℂ] H), (u : H →L[ℂ] H)∈M ∧
    f=(vector M ((u : H →L[ℂ] H) x)).toWeakDual}

def hull (x : H) : Set (WeakDual ℂ M) := WeakDualHull.hull (orbit M x)

lemma vector_mem_hull (x : H) : (vector M x).toWeakDual∈hull M x := by
  apply WeakDualHull.subset_hull
  exact ⟨1,M.one_mem,rfl⟩

lemma hull_nonempty (x : H) : (hull M x).Nonempty := ⟨_,vector_mem_hull M x⟩

lemma hull_compact (x : H) : IsCompact (hull M x) := by
  apply WeakDualHull.compact_hull (‖x‖*‖x‖) (mul_self_nonneg _)
  rintro f ⟨u,_,rfl⟩
  simpa only [StrongDual.toStrongDual_toWeakDual,Unitary.norm_map] using vector_norm M ((u : H →L[ℂ] H) x)

lemma hull_norm (x : H) {f : WeakDual ℂ M} (hf : f∈hull M x) :
    ‖f.toStrongDual‖≤‖x‖*‖x‖ := by
  apply WeakDualHull.norm_le (‖x‖*‖x‖) (mul_self_nonneg _) _ hf
  rintro g ⟨u,_,rfl⟩
  simpa only [StrongDual.toStrongDual_toWeakDual,Unitary.norm_map] using vector_norm M ((u : H →L[ℂ] H) x)

lemma hull_one (x : H) {f : WeakDual ℂ M} (hf : f∈hull M x) :
    f 1=(‖x‖^2 : ℝ) := by
  apply WeakDualHull.eval_eq (1 : M) ((‖x‖^2 : ℝ) : ℂ) _ hf
  rintro g ⟨u,_,rfl⟩
  change inner ℂ ((u : H →L[ℂ] H) x) ((u : H →L[ℂ] H) x)=_
  rw [inner_self_eq_norm_sq_to_K,Unitary.norm_map,Complex.ofReal_pow]
  rfl

lemma hull_nonneg (x : H) {f : WeakDual ℂ M} (hf : f∈hull M x)
    {a : M} (ha : 0≤a) : 0≤f a := by
  apply WeakDualHull.eval_nonneg a _ hf
  rintro g ⟨u,_,rfl⟩
  exact vector_nonneg M _ ha

def positive (x : H) (f : WeakDual ℂ M) (hf : f∈hull M x) : M →ₚ[ℂ] ℂ where
  toLinearMap := f.toStrongDual.toLinearMap
  monotone' := by
    intro a b hab
    apply sub_nonneg.mp
    change 0≤f.toStrongDual b-f.toStrongDual a
    rw [←map_sub]
    exact hull_nonneg M x hf (sub_nonneg.mpr hab)

variable [Nontrivial H] [TopologicalSpace.SeparableSpace H]

variable (hfac : FactorCorner.IsFactor M) (hd : DiffuseProjection.HasNoMinimalProjections M)

variable (hfin : IsFiniteAlgebra M)

include hfac hd hfin

theorem hull_projection_absolute_continuity (x : H) (ε : ℝ) (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ p : M,IsStarProjection (p : H →L[ℂ] H) →
      dimension M hfac hd p<δ → ∀ f∈hull M x,‖f p‖≤ε := by
  obtain ⟨δ,hδ,hp⟩ := orbit_vector_uniform_absolute_continuity M hfac hd hfin x
    (ε/(‖x‖+1)) (div_pos hε (by positivity))
  refine ⟨δ,hδ,?_⟩
  intro p hproj hdim f hf
  apply WeakDualHull.eval_norm_le p ε _ hf
  rintro g ⟨u,hu,rfl⟩
  have hv := hp p p.property hproj hdim u hu
  calc
    _ ≤ ‖(u : H →L[ℂ] H) x‖*‖(p : H →L[ℂ] H) ((u : H →L[ℂ] H) x)‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖*(ε/(‖x‖+1)) := by
      rw [Unitary.norm_map]
      exact mul_le_mul_of_nonneg_left hv.le (norm_nonneg x)
    _ ≤ (‖x‖+1)*(ε/(‖x‖+1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

theorem hull_projection_tendsto (x : H) {f : WeakDual ℂ M} (hf : f∈hull M x)
    (p : M) (hp : IsStarProjection (p : H →L[ℂ] H)) (P : ℕ → M)
    (hP : ∀ n,IsStarProjection ((P n : M) : H →L[ℂ] H))
    (hmono : Monotone (fun n => ((P n : M) : H →L[ℂ] H)))
    (hPp : ∀ n,(P n : H →L[ℂ] H)≤(p : H →L[ℂ] H))
    (hlim : ∀ y,Tendsto (fun n => (P n : H →L[ℂ] H) y) atTop (𝓝 ((p : H →L[ℂ] H) y))) :
    Tendsto (fun n => f (P n)) atTop (𝓝 (f p)) := by
  have hdlim := dimension_tendsto_of_strong_increasing M hfac hd hfin p.property hp
    (fun n => (P n : H →L[ℂ] H)) (fun n => (P n).property) hP hmono hPp hlim
  have hdiff : Tendsto (fun n => dimension M hfac hd ((p-P n : M) : H →L[ℂ] H)) atTop (𝓝 0) := by
    have he (n : ℕ) : dimension M hfac hd ((p-P n : M) : H →L[ℂ] H)=
        dimension M hfac hd p-dimension M hfac hd (P n) :=
      dimension_difference M hfac hd hfin p.property (P n).property hp (hP n) (hPp n)
    simp_rw [he]
    simpa only [sub_self] using (tendsto_const_nhds (x := dimension M hfac hd p)).sub hdlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ,hδ,hδp⟩ := hull_projection_absolute_continuity M hfac hd hfin x (ε/2) (by positivity)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hdiff.eventually_lt_const hδ)
  refine ⟨N,?_⟩
  intro n hn
  have hb := hδp (p-P n) ((hP n).le_iff_sub hp |>.mp (hPp n)) (hN n hn) f hf
  rw [map_sub,norm_sub_rev] at hb
  simpa only [dist_zero_right,Real.norm_eq_abs,abs_norm] using lt_of_le_of_lt hb (by linarith : ε/2<ε)

end Kadison.OrbitStateHull

end

end
end

end OAI

-- UnitaryDualAction
namespace OAI

noncomputable section

section

noncomputable section

namespace Kadison.UnitaryDualAction

variable {A : Type*} [CStarAlgebra A]

lemma weak_ext {f g : WeakDual ℂ A} (h : ∀ a,f a=g a) : f=g :=
  WeakDual.toStrongDual.injective (ContinuousLinearMap.ext h)

def act (u : unitary A) (f : WeakDual ℂ A) : WeakDual ℂ A :=
  StrongDual.toWeakDual (f.toStrongDual.comp (ContinuousLinearMap.mulLeftRight ℂ A (star (u:A)) (u:A)))

@[simp] lemma act_apply (u : unitary A) (f : WeakDual ℂ A) (a : A) :
    act u f a=f (star (u:A)*a*(u:A)) := rfl

instance action : MulAction (unitary A) (WeakDual ℂ A) where
  smul := act
  one_smul f := by apply weak_ext; intro a; change f (star (1:A)*a*1)=f a; simp
  mul_smul u v f := by
    apply weak_ext
    intro a
    change f (star ((u:A)*(v:A))*a*((u:A)*(v:A)))=
      f (star (v:A)*(star (u:A)*a*(u:A))*(v:A))
    simp only [star_mul,mul_assoc]

@[simp] lemma smul_apply (u : unitary A) (f : WeakDual ℂ A) (a : A) :
    (u • f) a=f (star (u:A)*a*(u:A)) := rfl

instance continuous_action : ContinuousConstSMul (unitary A) (WeakDual ℂ A) where
  continuous_const_smul u := WeakDual.continuous_of_continuous_eval
    (fun a => WeakDual.eval_continuous (star (u:A)*a*(u:A)))

lemma conjugate_norm (u : unitary A) (a : A) :
    ‖star (u:A)*a*(u:A)‖=‖a‖ := by
  rw [CStarRing.norm_mul_coe_unitary]
  exact CStarRing.norm_coe_unitary_mul (star u) a

lemma act_norm_le (u : unitary A) (f : WeakDual ℂ A) :
    ‖(u • f).toStrongDual‖≤‖f.toStrongDual‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro a
  change ‖f.toStrongDual (star (u:A)*a*(u:A))‖≤‖f.toStrongDual‖*‖a‖
  simpa only [conjugate_norm] using f.toStrongDual.le_opNorm (star (u:A)*a*(u:A))

lemma act_norm (u : unitary A) (f : WeakDual ℂ A) :
    ‖(u • f).toStrongDual‖=‖f.toStrongDual‖ := by
  apply (act_norm_le u f).antisymm
  have h := act_norm_le u⁻¹ (u • f)
  simpa only [inv_smul_smul] using h

lemma act_sub (u : unitary A) (f g : WeakDual ℂ A) : u • (f-g)=u • f-u • g := by
  apply weak_ext
  intro a
  rfl

lemma act_dist (u : unitary A) (f g : WeakDual ℂ A) :
    dist (u • f).toStrongDual (u • g).toStrongDual=dist f.toStrongDual g.toStrongDual := by
  rw [dist_eq_norm,dist_eq_norm]
  have he : (u • f).toStrongDual-(u • g).toStrongDual=(u • (f-g)).toStrongDual := by
    rw [act_sub,map_sub]
  rw [he,act_norm,map_sub]

lemma act_linear (u : unitary A) :
    ∃ L : WeakDual ℂ A →ₗ[ℝ] WeakDual ℂ A,∀ f,L f=u • f := by
  exact ⟨{ toFun := fun f => u • f
           map_add' := fun f g => by apply weak_ext; intro a; rfl
           map_smul' := fun c f => by apply weak_ext; intro a; rfl },fun _ => rfl⟩

theorem trace_of_fixed (f : WeakDual ℂ A) (hf : ∀ u : unitary A,u • f=f) :
    ∀ a b : A,f (a*b)=f (b*a) := by
  intro a b
  let L : A →ₗ[ℂ] ℂ := f.toStrongDual.toLinearMap.comp (LinearMap.mulRight ℂ b)
  let R : A →ₗ[ℂ] ℂ := f.toStrongDual.toLinearMap.comp (LinearMap.mulLeft ℂ b)
  have hEq : L=R := by
    apply LinearMap.ext_on (CStarAlgebra.span_unitary A)
    intro v hv
    let u : unitary A := ⟨v,hv⟩
    have h := congrArg (fun g : WeakDual ℂ A => g (v*b)) (hf u)
    change f (star v*(v*b)*v)=f (v*b) at h
    have he : star v*(v*b)*v=b*v := by
      rw [←mul_assoc (star v) v b,hv.1,one_mul]
    rw [he] at h
    exact h.symm
  exact congrArg (fun T : A →ₗ[ℂ] ℂ => T a) hEq

end Kadison.UnitaryDualAction

end

end
end

end OAI

-- OrbitFixedTrace
namespace OAI

noncomputable section

section

noncomputable section

open scoped InnerProductSpace ComplexOrder Topology

namespace Kadison.OrbitStateHull

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (M : VonNeumannAlgebra H)

lemma act_vector (u : unitary M) (x : H) :
    u • (vector M x).toWeakDual=(vector M (((u:M):H →L[ℂ] H) x)).toWeakDual := by
  apply UnitaryDualAction.weak_ext
  intro a
  change inner ℂ x ((star ((u:M):H →L[ℂ] H)) (((a:M):H →L[ℂ] H) (((u:M):H →L[ℂ] H) x))) =
    inner ℂ (((u:M):H →L[ℂ] H) x) (((a:M):H →L[ℂ] H) (((u:M):H →L[ℂ] H) x))
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]

lemma orbit_invariant (x : H) : CompactInvariant.Invariant (G:=unitary M) (orbit M x) := by
  intro u f hf
  obtain ⟨v,hv,rfl⟩ := hf
  let w : unitary (H →L[ℂ] H) := ⟨((u:M):H →L[ℂ] H),by
    constructor
    · exact congrArg (fun a : M => (a:H →L[ℂ] H)) u.property.1
    · exact congrArg (fun a : M => (a:H →L[ℂ] H)) u.property.2⟩
  refine ⟨w*v,M.mul_mem (u:M).property hv,?_⟩
  exact act_vector M u ((v:H →L[ℂ] H) x)

lemma hull_invariant (x : H) : CompactInvariant.Invariant (G:=unitary M) (hull M x) := by
  intro u f hf
  obtain ⟨L,hL⟩ := UnitaryDualAction.act_linear u
  have hLcont : Continuous L := by
    have he : (L : WeakDual ℂ M → WeakDual ℂ M)=(fun f => u • f) := funext hL
    rw [he]
    exact continuous_const_smul u
  have hmap : L '' convexHull ℝ (orbit M x) ⊆ convexHull ℝ (orbit M x) := by
    rw [L.image_convexHull]
    apply convexHull_mono
    rintro _ ⟨g,hg,rfl⟩
    rw [hL]
    exact orbit_invariant M x u g hg
  have hpre : closure (convexHull ℝ (orbit M x)) ⊆ L ⁻¹' closure (convexHull ℝ (orbit M x)) :=
    closure_minimal (fun g hg => subset_closure (hmap ⟨g,hg,rfl⟩))
      (isClosed_closure.preimage hLcont)
  have he := hpre hf
  change L f∈hull M x at he
  rwa [hL] at he

theorem exists_tracial_hull_of_norm_separable (x : H)
    (hsep : TopologicalSpace.IsSeparable (WeakDual.toStrongDual '' hull M x)) :
    ∃ f : WeakDual ℂ M, f∈hull M x ∧ ∀ a b : M,f (a*b)=f (b*a) := by
  let j : WeakDual ℂ M ≃ₗ[ℝ] StrongDual ℂ M :=
    { toFun := WeakDual.toStrongDual
      invFun := StrongDual.toWeakDual
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hj : Continuous j.symm := by
    apply WeakDual.continuous_of_continuous_eval
    intro a
    change Continuous (fun f : StrongDual ℂ M => f a)
    exact (ContinuousLinearMap.apply ℂ ℂ a).continuous
  have hb : ∀ y : StrongDual ℂ M,∀ r : ℝ,IsClosed {f : WeakDual ℂ M | dist (j f) y≤r} := by
    intro y r
    change IsClosed (WeakDual.toStrongDual ⁻¹' Metric.closedBall y r)
    exact WeakDual.isClosed_closedBall y r
  obtain ⟨f,hf,hfix⟩ := CompactInvariant.exists_fixed_point j hj hb
    (fun u f g => UnitaryDualAction.act_dist u f g) (hull_compact M x)
    (hull_nonempty M x) (WeakDualHull.convex_hull (orbit M x)) (hull_invariant M x) hsep
  exact ⟨f,hf,UnitaryDualAction.trace_of_fixed f hfix⟩

end Kadison.OrbitStateHull

end

end
end

end OAI

-- HilbertTensors
namespace OAI

noncomputable section
open scoped ComplexOrder InnerProductSpace
open Complex ContinuousLinearMap UniformSpace Completion
open scoped InnerProductSpace
open scoped TensorProduct

namespace Kadison

structure PreHilbert where
  carrier : Type
  [normed : NormedAddCommGroup carrier]
  [ipSpace : InnerProductSpace ℂ carrier]

instance (E : PreHilbert) : NormedAddCommGroup E.carrier := E.normed
instance (E : PreHilbert) : InnerProductSpace ℂ E.carrier := E.ipSpace

instance : CoeSort PreHilbert Type := ⟨PreHilbert.carrier⟩

namespace PreHilbert

abbrev scalar : PreHilbert := ⟨ℂ⟩

abbrev tensor (E F : PreHilbert) : PreHilbert := ⟨E ⊗[ℂ] F⟩

abbrev power (E : PreHilbert) : ℕ → PreHilbert
  | 0 => scalar
  | n + 1 => tensor E (power E n)

def pure (E : PreHilbert) : ∀ n, (Fin n → E) → power E n
  | 0, _ => (1 : ℂ)
  | n + 1, v => v 0 ⊗ₜ[ℂ] pure E n (Fin.tail v)

@[simp] theorem pure_zero (E : PreHilbert) (v : Fin 0 → E) :
    pure E 0 v = (1 : ℂ) := rfl

@[simp] theorem pure_succ (E : PreHilbert) (n : ℕ) (v : Fin (n+1) → E) :
    pure E (n+1) v = v 0 ⊗ₜ[ℂ] pure E n (Fin.tail v) := rfl

@[simp] theorem norm_pure (E : PreHilbert) (n : ℕ) (v : Fin n → E) :
    ‖pure E n v‖ = ∏ i, ‖v i‖ := by
  induction n with
  | zero => simp [pure, power, scalar]
  | succ n ih =>
    rw [pure_succ, TensorProduct.norm_tmul, ih, Fin.prod_univ_succ]
    rfl

@[simp] theorem inner_pure (E : PreHilbert) (n : ℕ) (v w : Fin n → E) :
    inner ℂ (pure E n v) (pure E n w) = ∏ i, inner ℂ (v i) (w i) := by
  induction n with
  | zero => simp [pure, power, scalar]
  | succ n ih =>
    rw [pure_succ, pure_succ, TensorProduct.inner_tmul, ih, Fin.prod_univ_succ]
    rfl

theorem span_pure (E : PreHilbert) (n : ℕ) :
    Submodule.span ℂ (Set.range (pure E n)) = ⊤ := by
  induction n with
  | zero =>
    apply Submodule.eq_top_iff'.mpr
    intro z
    have h : (1 : ℂ) ∈ Submodule.span ℂ (Set.range (pure E 0)) :=
      Submodule.subset_span ⟨Fin.elim0, rfl⟩
    simpa using (Submodule.span ℂ (Set.range (pure E 0))).smul_mem z h
  | succ n ih =>
    apply Submodule.eq_top_iff'.mpr
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | tmul x y =>
      have hy : y ∈ Submodule.span ℂ (Set.range (pure E n)) := by rw [ih]; trivial
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v, rfl⟩ := hy
        apply Submodule.subset_span
        exact ⟨Fin.cons x v, by simp [pure]⟩
      | zero => simp only [TensorProduct.tmul_zero, Submodule.zero_mem]
      | add y z _ _ hy hz =>
        simpa only [TensorProduct.tmul_add] using
          (Submodule.span ℂ (Set.range (pure E (n+1)))).add_mem hy hz
      | smul c y _ hy =>
        simpa only [TensorProduct.tmul_smul] using
          (Submodule.span ℂ (Set.range (pure E (n+1)))).smul_mem c hy

end PreHilbert

end Kadison
end

end OAI

-- HilbertTensors2
namespace OAI

noncomputable section
open scoped ComplexOrder InnerProductSpace
open Complex ContinuousLinearMap UniformSpace Completion
open scoped InnerProductSpace
open scoped TensorProduct

namespace Kadison.PreHilbert

theorem pure_orthonormal (E : PreHilbert) {ι : Type*} (v : ι → E)
    (hv : Orthonormal ℂ v) (n : ℕ) :
    Orthonormal ℂ (fun b : Fin n → ι => pure E n (fun i => v (b i))) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro b c
  rw [inner_pure]
  simp_rw [orthonormal_iff_ite.mp hv]
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, forall_const, Finset.prod_const_one]
  congr 1
  exact propext funext_iff.symm

abbrev hilbertPower (E : PreHilbert) (n : ℕ) := UniformSpace.Completion (power E n)

def hilbertPure (E : PreHilbert) (n : ℕ) (v : Fin n → E) : hilbertPower E n :=
  (pure E n v : UniformSpace.Completion (power E n))

@[simp] theorem norm_hilbertPure (E : PreHilbert) (n : ℕ) (v : Fin n → E) :
    ‖hilbertPure E n v‖ = ∏ i, ‖v i‖ := by
  rw [hilbertPure, UniformSpace.Completion.norm_coe, norm_pure]

@[simp] theorem inner_hilbertPure (E : PreHilbert) (n : ℕ) (v w : Fin n → E) :
    inner ℂ (hilbertPure E n v) (hilbertPure E n w) = ∏ i, inner ℂ (v i) (w i) := by
  rw [hilbertPure, hilbertPure, UniformSpace.Completion.inner_coe, inner_pure]

theorem hilbertPure_orthonormal (E : PreHilbert) {ι : Type*} (v : ι → E)
    (hv : Orthonormal ℂ v) (n : ℕ) :
    Orthonormal ℂ (fun b : Fin n → ι => hilbertPure E n (fun i => v (b i))) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro b c
  rw [hilbertPure, hilbertPure, UniformSpace.Completion.inner_coe]
  exact orthonormal_iff_ite.mp (pure_orthonormal E v hv n) b c

end Kadison.PreHilbert
end

end OAI

-- MultilinearTensors
namespace OAI

noncomputable section
open scoped ComplexOrder InnerProductSpace
open Complex ContinuousLinearMap UniformSpace Completion
open scoped InnerProductSpace
open scoped TensorProduct

namespace Kadison.PreHilbert

open Function

lemma pure_update_add (E : PreHilbert) (n : ℕ) (v : Fin n → E) (i : Fin n) (x y : E) :
    pure E n (update v i (x + y)) =
      pure E n (update v i x) + pure E n (update v i y) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [pure_succ, Fin.tail_update_zero, TensorProduct.add_tmul]
    | succ i =>
      simp only [pure_succ, Fin.tail_update_succ, update_of_ne (Fin.succ_ne_zero i).symm]
      rw [ih, TensorProduct.tmul_add]

lemma pure_update_smul (E : PreHilbert) (n : ℕ) (v : Fin n → E) (i : Fin n) (c : ℂ) (x : E) :
    pure E n (update v i (c • x)) = c • pure E n (update v i x) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [pure_succ, Fin.tail_update_zero, TensorProduct.smul_tmul']
    | succ i =>
      simp only [pure_succ, Fin.tail_update_succ, update_of_ne (Fin.succ_ne_zero i).symm]
      rw [ih, TensorProduct.tmul_smul]

def pureMultilinear (E : PreHilbert) (n : ℕ) :
    MultilinearMap ℂ (fun _ : Fin n => E) (power E n) where
  toFun := pure E n
  map_update_add' := by
    intro inst v i x y
    have hi : inst = instDecidableEqFin n := Subsingleton.elim _ _
    subst inst
    exact pure_update_add E n v i x y
  map_update_smul' := by
    intro inst v i c x
    have hi : inst = instDecidableEqFin n := Subsingleton.elim _ _
    subst inst
    exact pure_update_smul E n v i c x

def hilbertPureMultilinear (E : PreHilbert) (n : ℕ) :
    MultilinearMap ℂ (fun _ : Fin n => E) (hilbertPower E n) :=
  (UniformSpace.Completion.toComplL : power E n →L[ℂ] hilbertPower E n).toLinearMap.compMultilinearMap
    (pureMultilinear E n)

end Kadison.PreHilbert
end

end OAI

-- CoefficientForm
namespace OAI

noncomputable section
open scoped ComplexOrder InnerProductSpace
open Complex ContinuousLinearMap UniformSpace Completion
open scoped InnerProductSpace
open scoped TensorProduct

namespace Kadison.PreHilbert

open UniformSpace Function

abbrev wordSpace (E F : PreHilbert) (n : ℕ) := Completion (E ⊗[ℂ] power F n)

def word (E F : PreHilbert) (n : ℕ) (d : E) (x : Fin n → F) : wordSpace E F n :=
  (d ⊗ₜ[ℂ] pure F n x : E ⊗[ℂ] power F n)

@[simp] lemma norm_word (E F : PreHilbert) (n : ℕ) (d : E) (x : Fin n → F) :
    ‖word E F n d x‖ = ‖d‖ * ∏ i, ‖x i‖ := by
  simp only [word, Completion.norm_coe, TensorProduct.norm_tmul, norm_pure]

@[simp] lemma inner_word (E F : PreHilbert) (n : ℕ) (d e : E) (x y : Fin n → F) :
    inner ℂ (word E F n d x) (word E F n e y) =
      inner ℂ d e * ∏ i, inner ℂ (x i) (y i) := by
  simp only [word, Completion.inner_coe, TensorProduct.inner_tmul, inner_pure]

lemma word_add_left (E F : PreHilbert) (n : ℕ) (d e : E) (x : Fin n → F) :
    word E F n (d + e) x = word E F n d x + word E F n e x := by
  simp only [word, TensorProduct.add_tmul, Completion.coe_add]

lemma word_smul_left (E F : PreHilbert) (n : ℕ) (c : ℂ) (d : E) (x : Fin n → F) :
    word E F n (c • d) x = c • word E F n d x := by
  simp only [word, ← TensorProduct.smul_tmul', Completion.coe_smul]

lemma word_update_add (E F : PreHilbert) (n : ℕ) (d : E) (v : Fin n → F)
    (i : Fin n) (x y : F) :
    word E F n d (update v i (x + y)) =
      word E F n d (update v i x) + word E F n d (update v i y) := by
  simp only [word, pure_update_add, TensorProduct.tmul_add, Completion.coe_add]

lemma word_update_smul (E F : PreHilbert) (n : ℕ) (d : E) (v : Fin n → F)
    (i : Fin n) (c : ℂ) (x : F) :
    word E F n d (update v i (c • x)) = c • word E F n d (update v i x) := by
  simp only [word, pure_update_smul, TensorProduct.tmul_smul, Completion.coe_smul]

end Kadison.PreHilbert
end

end OAI

-- CoefficientForm2
namespace OAI

noncomputable section
open scoped ComplexOrder InnerProductSpace
open Complex ContinuousLinearMap UniformSpace Completion
open scoped InnerProductSpace
open scoped TensorProduct

namespace Kadison

open PreHilbert Function

variable (E F : PreHilbert) (k l : ℕ)

variable {M : Type*} [AddCommGroup M] [Module ℂ M] [StarAddMonoid M] [StarModule ℂ M]

def coefficient (Y : wordSpace E F k →L[ℂ] wordSpace E F l) (Ω : E)
    (v₀ : M →ₗ[ℂ] E) (v₁ : M →ₗ[ℂ] F) (A : Option (Fin k ⊕ Fin l) → M) : ℂ :=
  inner ℂ (word E F l (v₀ (star (A none))) (fun j => v₁ (star (A (some (.inr j))))))
    (Y (word E F k Ω (fun i => v₁ (A (some (.inl i))))))

variable [DecidableEq (Option (Fin k ⊕ Fin l))]

omit [StarModule ℂ M] in
lemma coefficient_update_none_add
    (Y : wordSpace E F k →L[ℂ] wordSpace E F l) (Ω : E)
    (v₀ : M →ₗ[ℂ] E) (v₁ : M →ₗ[ℂ] F) (A : Option (Fin k ⊕ Fin l) → M) (x y : M) :
    coefficient E F k l Y Ω v₀ v₁ (update A none (x+y)) =
      coefficient E F k l Y Ω v₀ v₁ (update A none x) +
      coefficient E F k l Y Ω v₀ v₁ (update A none y) := by
  simp only [coefficient, update_self, update_of_ne (Option.some_ne_none _),
    star_add, map_add, word_add_left, inner_add_left]

lemma coefficient_update_none_smul
    (Y : wordSpace E F k →L[ℂ] wordSpace E F l) (Ω : E)
    (v₀ : M →ₗ[ℂ] E) (v₁ : M →ₗ[ℂ] F) (A : Option (Fin k ⊕ Fin l) → M) (c : ℂ) (x : M) :
    coefficient E F k l Y Ω v₀ v₁ (update A none (c • x)) =
      c • coefficient E F k l Y Ω v₀ v₁ (update A none x) := by
  simp only [coefficient, update_self, update_of_ne (Option.some_ne_none _),
    star_smul, map_smul, word_smul_left, inner_smul_left]
  simp

omit [StarModule ℂ M] in
lemma coefficient_update_inl
    (Y : wordSpace E F k →L[ℂ] wordSpace E F l) (Ω : E)
    (v₀ : M →ₗ[ℂ] E) (v₁ : M →ₗ[ℂ] F) (A : Option (Fin k ⊕ Fin l) → M)
    (i : Fin k) (x : M) :
    coefficient E F k l Y Ω v₀ v₁ (update A (some (.inl i)) x) =
      inner ℂ (word E F l (v₀ (star (A none))) (fun j => v₁ (star (A (some (.inr j))))))
        (Y (word E F k Ω (update (fun a => v₁ (A (some (.inl a)))) i (v₁ x)))) := by
  have he : (fun a => v₁ (update A (some (.inl i)) x (some (.inl a)))) =
      update (fun a => v₁ (A (some (.inl a)))) i (v₁ x) := by
    funext a
    by_cases ha : a = i <;> simp [ha]
  have hn : (none : Option (Fin k ⊕ Fin l)) ≠ some (.inl i) := by simp
  have hr : ∀ j : Fin l, (some (.inr j) : Option (Fin k ⊕ Fin l)) ≠ some (.inl i) := by simp
  simp only [coefficient, update_of_ne hn, update_of_ne (hr _), he]

omit [StarModule ℂ M] in
lemma coefficient_update_inr
    (Y : wordSpace E F k →L[ℂ] wordSpace E F l) (Ω : E)
    (v₀ : M →ₗ[ℂ] E) (v₁ : M →ₗ[ℂ] F) (A : Option (Fin k ⊕ Fin l) → M)
    (j : Fin l) (x : M) :
    coefficient E F k l Y Ω v₀ v₁ (update A (some (.inr j)) x) =
      inner ℂ (word E F l (v₀ (star (A none)))
        (update (fun b => v₁ (star (A (some (.inr b))))) j (v₁ (star x))))
        (Y (word E F k Ω (fun a => v₁ (A (some (.inl a)))))) := by
  have he : (fun b => v₁ (star (update A (some (.inr j)) x (some (.inr b))))) =
      update (fun b => v₁ (star (A (some (.inr b))))) j (v₁ (star x)) := by
    funext b
    by_cases hb : b = j <;> simp [hb]
  have hn : (none : Option (Fin k ⊕ Fin l)) ≠ some (.inr j) := by simp
  have hr : ∀ i : Fin k, (some (.inl i) : Option (Fin k ⊕ Fin l)) ≠ some (.inr j) := by simp
  simp only [coefficient, update_of_ne hn, update_of_ne (hr _), he]

def coefficientMultilinear
    (Y : wordSpace E F k →L[ℂ] wordSpace E F l) (Ω : E)
    (v₀ : M →ₗ[ℂ] E) (v₁ : M →ₗ[ℂ] F) :
    MultilinearMap ℂ (fun _ : Option (Fin k ⊕ Fin l) => M) ℂ where
  toFun := coefficient E F k l Y Ω v₀ v₁
  map_update_add' := by
    intro inst A i x y
    cases i with
    | none => exact coefficient_update_none_add E F k l Y Ω v₀ v₁ A x y
    | some i =>
      cases i with
      | inl i =>
        simp only [coefficient_update_inl, map_add, word_update_add, inner_add_right]
      | inr j =>
        simp only [coefficient_update_inr, star_add, map_add, word_update_add, inner_add_left]
  map_update_smul' := by
    intro inst A i c x
    cases i with
    | none => exact coefficient_update_none_smul E F k l Y Ω v₀ v₁ A c x
    | some i =>
      cases i with
      | inl i =>
        simp only [coefficient_update_inl, map_smul, word_update_smul, inner_smul_right,
          smul_eq_mul]
      | inr j =>
        simp only [coefficient_update_inr, star_smul, map_smul, word_update_smul,
          inner_smul_left, starRingEnd_apply, star_star, smul_eq_mul]

end Kadison
end

end OAI

-- FiniteStrongTest
namespace OAI

noncomputable section

section

noncomputable section

open Filter

open scoped Topology

namespace Kadison.FiniteStrongTest

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def evaluation (M : VonNeumannAlgebra H) (x : H) : M →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun a => (a : H →L[ℂ] H) x
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    ‖x‖ (fun a => by
      change ‖(a : H →L[ℂ] H) x‖≤‖x‖*‖(a:H →L[ℂ] H)‖
      rw [mul_comm]
      exact (a : H →L[ℂ] H).le_opNorm x)

def testMap (M : VonNeumannAlgebra H) (v : ℕ → H) (N : ℕ) : M →L[ℂ] PiLp 2 (fun _ : Fin N => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin N => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j : Fin N => evaluation M (v j)))

@[simp] lemma testMap_apply (M : VonNeumannAlgebra H) (v : ℕ → H) (N : ℕ) (a : M)
    (j : Fin N) : testMap M v N a j=(a : H →L[ℂ] H) (v j) := rfl

lemma strong_null_of_dense_tests (M : VonNeumannAlgebra H) (v : ℕ → H) (hv : DenseRange v)
    (T : ℕ → M) (hT : ∀ n,‖T n‖≤1)
    (ht : ∀ n,∀ j : Fin n,‖(T n : H →L[ℂ] H) (v j)‖≤1/((n:ℝ)+1)) :
    ∀ x,Tendsto (fun n => (T n : H →L[ℂ] H) x) atTop (𝓝 0) := by
  intro x
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨j,hj⟩ := hv.exists_dist_lt x (by positivity : (0:ℝ)<ε/3)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (by positivity : (0:ℝ)<ε/3))
  refine ⟨max N (j+1),?_⟩
  intro n hn
  have hnN : N≤n := le_trans (le_max_left _ _) hn
  have hjn : j<n := by omega
  have he : (T n : H →L[ℂ] H) x=(T n : H →L[ℂ] H) (x-v j)+(T n : H →L[ℂ] H) (v j) := by simp
  have hb : ‖(T n : H →L[ℂ] H) (x-v j)‖≤‖x-v j‖ := by
    calc
      _ ≤ ‖T n‖*‖x-v j‖ := (T n : H →L[ℂ] H).le_opNorm _
      _ ≤ 1*‖x-v j‖ := mul_le_mul_of_nonneg_right (hT n) (norm_nonneg _)
      _ = _ := one_mul _
  have hd : ‖x-v j‖<ε/3 := by simpa only [dist_eq_norm] using hj
  have hb2 := ht n ⟨j,hjn⟩
  have hh : ‖(T n : H →L[ℂ] H) x‖<ε := by
    rw [he]
    have hh := norm_add_le ((T n : H →L[ℂ] H) (x-v j)) ((T n : H →L[ℂ] H) (v j))
    have hsmall := hN n hnN
    change ‖(T n : H →L[ℂ] H) (v j)‖≤1/((n:ℝ)+1) at hb2
    linarith
  simpa only [dist_zero_right,Real.norm_eq_abs,abs_norm] using hh

theorem exists_test (M : VonNeumannAlgebra H) (v : ℕ → H) (hv : DenseRange v)
    (f : StrongDual ℂ M)
    (hf : ∀ T : ℕ → M,(∀ n,‖T n‖≤1) →
      (∀ x,Tendsto (fun n => (T n : H →L[ℂ] H) x) atTop (𝓝 0)) →
      Tendsto (fun n => f (T n)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0<ε) :
    ∃ N : ℕ,∀ a : M,‖a‖≤1 → (∀ j : Fin N,‖(a : H →L[ℂ] H) (v j)‖≤1/((N:ℝ)+1)) →
      ‖f a‖≤ε := by
  by_contra h
  push Not at h
  choose T hT ht hlarge using h
  have hlim := (hf T hT (strong_null_of_dense_tests M v hv T hT ht)).norm
  have hsmall : ∀ᶠ n in atTop,‖f (T n)‖<ε := by
    apply hlim.eventually_lt_const
    simpa only [norm_zero] using hε
  obtain ⟨n,hn⟩ := hsmall.exists
  exact (hlarge n).not_ge hn.le

end Kadison.FiniteStrongTest

end

end
end

end OAI

-- FiniteTestHahnBanach
namespace OAI

noncomputable section

section

noncomputable section

namespace Kadison.FiniteTestHahnBanach

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

lemma scaled_test_bound (f : StrongDual ℂ E) (A : E →L[ℂ] F)
    {ε δ : ℝ} (hε : 0<ε) (hδ : 0<δ)
    (h : ∀ x : E,‖x‖≤1 → ‖A x‖≤δ → ‖f x‖≤ε) (x : E) :
    ‖f x‖≤ε*max ‖x‖ (‖A x‖/δ) := by
  by_cases hx : x=0
  · subst x
    simp only [map_zero,norm_zero]
    exact mul_nonneg hε.le (le_max_left _ _)
  let r : ℝ := max ‖x‖ (‖A x‖/δ)
  have hr : 0<r := lt_of_lt_of_le (norm_pos_iff.mpr hx) (le_max_left _ _)
  have hxr : ‖x‖≤r := le_max_left _ _
  have har : ‖A x‖≤δ*r := by
    have hh : ‖A x‖/δ≤r := le_max_right _ _
    exact (div_le_iff₀ hδ).mp hh |>.trans_eq (mul_comm _ _)
  have hc : ‖((r⁻¹:ℝ):ℂ)‖=r⁻¹ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  have hx1 : ‖((r⁻¹:ℝ):ℂ) • x‖≤1 := by
    rw [norm_smul,hc]
    calc
      _ ≤ r⁻¹*r := mul_le_mul_of_nonneg_left hxr (le_of_lt (inv_pos.mpr hr))
      _ = 1 := inv_mul_cancel₀ hr.ne'
  have ha1 : ‖A (((r⁻¹:ℝ):ℂ) • x)‖≤δ := by
    rw [map_smul,norm_smul,hc]
    calc
      _ ≤ r⁻¹*(δ*r) := mul_le_mul_of_nonneg_left har (le_of_lt (inv_pos.mpr hr))
      _ = δ := by field_simp
  have hh := h (((r⁻¹:ℝ):ℂ) • x) hx1 ha1
  rw [map_smul,norm_smul,hc] at hh
  have ht := mul_le_mul_of_nonneg_left hh hr.le
  simpa only [←mul_assoc,mul_inv_cancel₀ hr.ne',one_mul,mul_comm] using ht

theorem exists_approx_comp (f : StrongDual ℂ E) (A : E →L[ℂ] F)
    {ε δ : ℝ} (hε : 0<ε) (hδ : 0<δ)
    (h : ∀ x : E,‖x‖≤1 → ‖A x‖≤δ → ‖f x‖≤ε) :
    ∃ ψ : StrongDual ℂ F,‖f-ψ.comp A‖≤ε := by
  let g : E →L[ℂ] E×F := ((ε:ℂ) • ContinuousLinearMap.id ℂ E).prod (((ε/δ:ℝ):ℂ) • A)
  have hg (x : E) : g x=((ε:ℂ) • x,((ε/δ:ℝ):ℂ) • A x) := rfl
  have hgnorm (x : E) : ‖g x‖=ε*max ‖x‖ (‖A x‖/δ) := by
    rw [hg,Prod.norm_def]
    simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hε,abs_of_pos (div_pos hε hδ)]
    rw [mul_max_of_nonneg _ _ hε.le]
    congr 1
    ring
  have hgi : Function.Injective g := by
    intro x y hxy
    have hh : (ε:ℂ) • x=(ε:ℂ) • y := congrArg Prod.fst hxy
    exact (smul_right_injective E (by exact_mod_cast hε.ne')) hh
  let e := LinearEquiv.ofInjective g.toLinearMap hgi
  have heb (y : g.toLinearMap.range) : ‖f (e.symm y)‖≤‖y‖ := by
    have hh := scaled_test_bound f A hε hδ h (e.symm y)
    rw [←hgnorm] at hh
    have he : g (e.symm y)=(y:E×F) := LinearEquiv.ofInjective_symm_apply g.toLinearMap y
    rw [he] at hh
    exact hh
  let l : StrongDual ℂ g.toLinearMap.range :=
    (f.toLinearMap.comp e.symm.toLinearMap).mkContinuous 1 (by
      intro y
      change ‖f (e.symm y)‖≤1*‖y‖
      simpa only [one_mul] using heb y)
  have hln : ‖l‖≤1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  obtain ⟨G,hGe,hGn⟩ := exists_extension_norm_eq g.toLinearMap.range l
  have hG : ‖G‖≤1 := hGn.trans_le hln
  have hGg (x : E) : G (g x)=f x := by
    have hh := hGe (e x)
    change G (g x)=f (e.symm (e x)) at hh
    simpa only [LinearEquiv.symm_apply_apply] using hh
  let ψ : StrongDual ℂ F := G.comp (((ε/δ:ℝ):ℂ) • ContinuousLinearMap.inr ℂ E F)
  refine ⟨ψ,?_⟩
  apply (f-ψ.comp A).opNorm_le_bound hε.le
  intro x
  have he : (f-ψ.comp A) x=G ((ε:ℂ) • x,0) := by
    change f x-G (((ε/δ:ℝ):ℂ) • ((0:E),A x))=_
    rw [Prod.smul_mk,smul_zero]
    rw [←hGg x,hg,←map_sub]
    congr 1
    simp
  rw [he]
  calc
    _ ≤ ‖G‖*‖((ε:ℂ) • x,(0:F))‖ := G.le_opNorm _
    _ ≤ 1*‖((ε:ℂ) • x,(0:F))‖ := mul_le_mul_of_nonneg_right hG (norm_nonneg _)
    _ = ε*‖x‖ := by
      simp [Prod.norm_def,norm_smul,abs_of_pos hε,mul_nonneg hε.le (norm_nonneg x)]

end Kadison.FiniteTestHahnBanach

end

end
end

end OAI

-- NormalPredual
namespace OAI

noncomputable section

section

noncomputable section

open Filter ContinuousLinearMapWOT

open scoped Topology InnerProductSpace

namespace Kadison.NormalPredual

open FiniteStrongTest

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def coefficient (M : VonNeumannAlgebra H) (v : ℕ → H) (N : ℕ)
    (y : PiLp 2 (fun _ : Fin N => H)) : StrongDual ℂ M :=
  (innerSL ℂ y).comp (testMap M v N)

def finiteTests (M : VonNeumannAlgebra H) (v : ℕ → H) : Set (StrongDual ℂ M) :=
  ⋃ N : ℕ,Set.range (coefficient M v N)

lemma finiteTests_separable [TopologicalSpace.SeparableSpace H]
    (M : VonNeumannAlgebra H) (v : ℕ → H) : TopologicalSpace.IsSeparable (finiteTests M v) := by
  apply TopologicalSpace.IsSeparable.iUnion
  intro N
  apply TopologicalSpace.isSeparable_range
  exact (innerSL ℂ).continuous.clm_comp_const (testMap M v N)

theorem mem_closure_of_strong_null (M : VonNeumannAlgebra H) (v : ℕ → H)
    (hv : DenseRange v) (f : StrongDual ℂ M)
    (hf : ∀ T : ℕ → M,(∀ n,‖T n‖≤1) →
      (∀ x,Tendsto (fun n => (T n : H →L[ℂ] H) x) atTop (𝓝 0)) →
      Tendsto (fun n => f (T n)) atTop (𝓝 0)) :
    f∈closure (finiteTests M v) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_test M v hv f hf (ε/2) (by positivity)
  obtain ⟨ψ,hψ⟩ := FiniteTestHahnBanach.exists_approx_comp f (testMap M v N)
    (by positivity : (0:ℝ)<ε/2) (by positivity : (0:ℝ)<1/((N:ℝ)+1)) (by
      intro a ha htest
      apply hN a ha
      intro j
      exact (PiLp.norm_apply_le (testMap M v N a) j).trans htest)
  let y := (InnerProductSpace.toDual ℂ (PiLp 2 (fun _ : Fin N => H))).symm ψ
  have he : coefficient M v N y=ψ.comp (testMap M v N) := by
    apply ContinuousLinearMap.ext
    intro a
    change inner ℂ ((InnerProductSpace.toDual ℂ (PiLp 2 (fun _ : Fin N => H))).symm ψ)
      (testMap M v N a)=ψ (testMap M v N a)
    exact InnerProductSpace.toDual_symm_apply
  refine ⟨coefficient M v N y,Set.mem_iUnion.mpr ⟨N,Set.mem_range_self y⟩,?_⟩
  rw [he,dist_eq_norm]
  exact hψ.trans_lt (by linarith)

def BoundedWOTContinuous (M : VonNeumannAlgebra H) (f : StrongDual ℂ M) : Prop :=
  ∀ C : ℝ,Continuous (fun a : {T : H →WOT[ℂ] H // T.toCLM∈M ∧ ‖T.toCLM‖≤C} =>
    f ⟨a.val.toCLM,a.property.1⟩)

lemma coefficient_normal (M : VonNeumannAlgebra H) (v : ℕ → H) (N : ℕ)
    (y : PiLp 2 (fun _ : Fin N => H)) : BoundedWOTContinuous M (coefficient M v N y) := by
  intro C
  change Continuous (fun a : {T : H →WOT[ℂ] H // T.toCLM∈M ∧ ‖T.toCLM‖≤C} =>
    inner ℂ y (testMap M v N ⟨a.val.toCLM,a.property.1⟩))
  simp_rw [PiLp.inner_apply,testMap_apply]
  apply continuous_finsetSum
  intro j _
  exact ContinuousLinearMapWOT.continuous_inner_apply continuous_subtype_val (v j) (y j)

theorem normal_of_mem_closure (M : VonNeumannAlgebra H) (v : ℕ → H)
    {f : StrongDual ℂ M} (hf : f∈closure (finiteTests M v)) : BoundedWOTContinuous M f := by
  obtain ⟨g,hg,hlim⟩ := mem_closure_iff_seq_limit.mp hf
  intro C
  let D := {T : H →WOT[ℂ] H // T.toCLM∈M ∧ ‖T.toCLM‖≤C}
  let a (T : D) : M := ⟨T.val.toCLM,T.property.1⟩
  have hn : Tendsto (fun n => ‖g n-f‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (hlim.sub (tendsto_const_nhds (x:=f))).norm
  have hu : TendstoUniformly (fun n (T:D) => g n (a T)) (fun T => f (a T)) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have hev := hn.eventually_lt_const (by positivity : (0:ℝ)<ε/(|C|+1))
    filter_upwards [hev] with n hn
    intro T
    have ha : ‖a T‖≤|C|+1 := (show ‖a T‖≤C from T.property.2).trans
      (by linarith [le_abs_self C])
    have hb : ‖(g n-f) (a T)‖≤‖g n-f‖*(|C|+1) :=
      ((g n-f).le_opNorm (a T)).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
    have hh : ‖g n-f‖*(|C|+1)<ε := (lt_div_iff₀ (by positivity : (0:ℝ)< |C|+1)).mp hn
    rw [dist_eq_norm,norm_sub_rev]
    exact hb.trans_lt hh
  apply hu.continuous
  apply Filter.Eventually.frequently
  apply Filter.Eventually.of_forall
  intro n
  obtain ⟨N,y,hy⟩ := Set.mem_iUnion.mp (hg n)
  rw [←hy]
  exact coefficient_normal M v N y C

end Kadison.NormalPredual

end

end
end

end OAI

-- PositiveCauchySchwarz
namespace OAI

noncomputable section

section

noncomputable section

open scoped ComplexOrder InnerProductSpace Topology

namespace Kadison.PositiveWOT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma sqrt_inner (A : H →L[ℂ] H) (ha : 0≤A) (x y : H) :
    inner ℂ (CFC.sqrt A x) (CFC.sqrt A y)=inner ℂ (A x) y := by
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A))
  have he := hs (CFC.sqrt A x) y
  have hh : CFC.sqrt A*CFC.sqrt A=A := by simpa only [pow_two] using CFC.sq_sqrt A ha
  change inner ℂ ((CFC.sqrt A*CFC.sqrt A) x) y=
    inner ℂ (CFC.sqrt A x) (CFC.sqrt A y) at he
  exact he.symm.trans (congrArg (fun T : H →L[ℂ] H => inner ℂ (T x) y) hh)

lemma sqrt_norm_sq (A : H →L[ℂ] H) (ha : 0≤A) (x : H) :
    ‖CFC.sqrt A x‖^2=(inner ℂ (A x) x).re := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),sqrt_inner A ha x x]
  rfl

lemma positive_cauchySchwarz (A : H →L[ℂ] H) (ha : 0≤A) (x y : H) :
    ‖inner ℂ (A x) y‖^2≤(inner ℂ (A x) x).re*(inner ℂ (A y) y).re := by
  have hh := norm_inner_le_norm (𝕜:=ℂ) (CFC.sqrt A x) (CFC.sqrt A y)
  have hs := sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr hh
  rw [mul_pow,sqrt_norm_sq A ha x,sqrt_norm_sq A ha y,sqrt_inner A ha x y] at hs
  exact hs

lemma inverse_cauchySchwarz (A : (H →L[ℂ] H)ˣ) (ha : 0≤(A:H →L[ℂ] H)) (x y : H) :
    ‖inner ℂ x y‖^2≤(inner ℂ ((↑A⁻¹:H →L[ℂ] H) x) x).re*(inner ℂ ((A:H →L[ℂ] H) y) y).re := by
  have hh := positive_cauchySchwarz (A:H →L[ℂ] H) ha ((↑A⁻¹:H →L[ℂ] H) x) y
  have he : (A:H →L[ℂ] H) ((↑A⁻¹:H →L[ℂ] H) x)=x := by
    change ((A:H →L[ℂ] H)*(↑A⁻¹:H →L[ℂ] H)) x=x
    rw [Units.mul_inv,one_apply_eq_self]
  rw [he] at hh
  have hre : (inner ℂ x ((↑A⁻¹:H →L[ℂ] H) x)).re=
      (inner ℂ ((↑A⁻¹:H →L[ℂ] H) x) x).re := inner_re_symm (𝕜:=ℂ) _ _
  rw [hre] at hh
  exact hh

end Kadison.PositiveWOT

end

end
end

end OAI

-- PositiveWOT
namespace OAI

noncomputable section

section

noncomputable section

open Filter

open scoped ComplexOrder InnerProductSpace Topology

namespace Kadison.PositiveWOT

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma inner_mono {A B : H →L[ℂ] H} (h : A≤B) (x : H) :
    (inner ℂ (A x) x).re≤(inner ℂ (B x) x).re := by
  have hp := (ContinuousLinearMap.nonneg_iff_isPositive _).mp (sub_nonneg.mpr h)
  have hh : 0≤(inner ℂ ((B-A) x) x).re := hp.re_inner_nonneg_left x
  simpa only [sub_apply,inner_sub_left,Complex.sub_re,sub_nonneg] using hh

omit [CompleteSpace H] in
lemma nonneg_limit {l : Filter I} [l.NeBot] {T : I → H →L[ℂ] H} {W : H →L[ℂ] H}
    (ht : ∀ x y,Tendsto (fun i => inner ℂ (T i x) y) l (𝓝 (inner ℂ (W x) y)))
    (hp : ∀ᶠ i in l,0≤T i) : 0≤W := by
  apply (ContinuousLinearMap.nonneg_iff_isPositive _).mpr
  apply (ContinuousLinearMap.isPositive_iff_complex _).mpr
  intro x
  have hh : 0 ≤ inner ℂ (W x) x := ge_of_tendsto (ht x x) (hp.mono fun i hi =>
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hi).inner_nonneg_left x)
  exact ⟨Complex.ext (by simp) (by simpa using hh.2),hh.1⟩

lemma le_limit {l : Filter I} [l.NeBot] {T : I → H →L[ℂ] H} {W A : H →L[ℂ] H}
    (ht : ∀ x y,Tendsto (fun i => inner ℂ (T i x) y) l (𝓝 (inner ℂ (W x) y)))
    (hp : ∀ᶠ i in l,A≤T i) : A≤W := by
  apply sub_nonneg.mp
  refine nonneg_limit (T:=fun i => T i-A) ?_ (hp.mono fun _ hi => sub_nonneg.mpr hi)
  intro x y
  simpa only [sub_apply,inner_sub_left] using
    ((ht x y).sub (tendsto_const_nhds (x:=inner ℂ (A x) y)))

lemma limit_le {l : Filter I} [l.NeBot] {T : I → H →L[ℂ] H} {W A : H →L[ℂ] H}
    (ht : ∀ x y,Tendsto (fun i => inner ℂ (T i x) y) l (𝓝 (inner ℂ (W x) y)))
    (hp : ∀ᶠ i in l,T i≤A) : W≤A := by
  apply sub_nonneg.mp
  refine nonneg_limit (T:=fun i => A-T i) ?_ (hp.mono fun _ hi => sub_nonneg.mpr hi)
  intro x y
  simpa only [sub_apply,inner_sub_left] using
    ((tendsto_const_nhds (x:=inner ℂ (A x) y)).sub (ht x y))

lemma contraction_square_le {A : H →L[ℂ] H} (ha : 0≤A) (h1 : A≤1) : A*A≤A := by
  have hc : Commute A (1-A) := (Commute.one_right A).sub_right (Commute.refl A)
  have hh := hc.mul_nonneg ha (sub_nonneg.mpr h1)
  have he : A*(1-A)=A-A*A := by noncomm_ring
  rw [he] at hh
  exact sub_nonneg.mp hh

lemma contraction_norm_sq_le {A : H →L[ℂ] H} (ha : 0≤A) (h1 : A≤1) (x : H) :
    ‖A x‖^2≤(inner ℂ (A x) x).re := by
  have hh := inner_mono (contraction_square_le ha h1) x
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (IsSelfAdjoint.of_nonneg ha)
  have he : inner ℂ ((A*A) x) x=inner ℂ (A x) (A x) := hs (A x) x
  rw [he] at hh
  rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
  exact hh

theorem exists_strong_inf (M : VonNeumannAlgebra H) (P : ℕ → H →L[ℂ] H)
    (hPM : ∀ n,P n∈M) (hpos : ∀ n,0≤P n) (hone : ∀ n,P n≤1) (hmono : Antitone P) :
    ∃ B : H →L[ℂ] H,B∈M ∧ 0≤B ∧ B≤1 ∧ (∀ n,B≤P n) ∧
      (∀ x,Tendsto (fun n => P n x) atTop (𝓝 (B x))) := by
  let ω : Ultrafilter ℕ := Ultrafilter.of atTop
  have hω : (ω : Filter ℕ)≤atTop := Ultrafilter.of_le atTop
  obtain ⟨B,hBn,hlim⟩ := WeakOperatorLimit.exists_ultralimit ω P 1 zero_le_one
    (fun n => (CStarAlgebra.norm_le_one_iff_of_nonneg _ (hpos n)).mpr (hone n))
  have hBpos : 0≤B := nonneg_limit hlim (Eventually.of_forall hpos)
  have hB1 : B≤1 := limit_le hlim (Eventually.of_forall hone)
  have hBP (n : ℕ) : B≤P n := limit_le hlim
    (((eventually_ge_atTop n).filter_mono hω).mono fun m hnm => hmono hnm)
  refine ⟨B,WeakOperatorLimit.mem_vonNeumann hlim M (Eventually.of_forall hPM),hBpos,hB1,hBP,?_⟩
  intro x
  have hscalar : Tendsto (fun n => (inner ℂ ((P n-B) x) x).re) (ω : Filter ℕ) (𝓝 0) := by
    simpa only [sub_apply,inner_sub_left,Complex.sub_re,Function.comp_apply,sub_self]
      using (Complex.continuous_re.tendsto _ |>.comp (hlim x x)).sub (tendsto_const_nhds (x:=(inner ℂ (B x) x).re))
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := (hscalar.eventually_lt_const (sq_pos_of_pos hε)).exists
  refine ⟨N,?_⟩
  intro n hn
  have hDpos : 0≤P n-B := sub_nonneg.mpr (hBP n)
  have hD1 : P n-B≤1 := (sub_le_self _ hBpos).trans (hone n)
  have hsq := contraction_norm_sq_le hDpos hD1 x
  have hle := inner_mono (sub_le_sub_right (hmono hn) B) x
  have hlt : ‖(P n-B) x‖<ε := by nlinarith [norm_nonneg ((P n-B) x)]
  simpa only [dist_eq_norm,sub_apply] using hlt

end Kadison.PositiveWOT

end

end
end

end OAI

-- InverseLimit
namespace OAI

noncomputable section

section

noncomputable section

open Filter

open scoped ComplexOrder InnerProductSpace Topology

namespace Kadison.PositiveWOT

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma units_inverse_mem (M : VonNeumannAlgebra H) (A : (H →L[ℂ] H)ˣ)
    (hA : (A:H →L[ℂ] H)∈M) : (↑A⁻¹:H →L[ℂ] H)∈M := by
  change (↑A⁻¹:H →L[ℂ] H)∈M.carrier
  rw [←M.centralizer_centralizer']
  intro T hT
  exact (show Commute (A:H →L[ℂ] H) T from hT _ hA).units_inv_left.eq.symm

theorem exists_injective_inverse_limit (M : VonNeumannAlgebra H)
    (S : ℕ → H →L[ℂ] H) (hSM : ∀ n,S n∈M) (hone : ∀ n,1≤S n)
    (hmono : Monotone S) (v : J → H) (hdense : DenseRange v)
    (hbounded : ∀ j,∃ C : ℝ,∀ n,(inner ℂ (S n (v j)) (v j)).re≤C) :
    ∃ B : H →L[ℂ] H,B∈M ∧ 0≤B ∧ B≤1 ∧ Function.Injective B ∧
      (∀ n,B≤Ring.inverse (S n)) ∧
      (∀ x,Tendsto (fun n => Ring.inverse (S n) x) atTop (𝓝 (B x))) := by
  let U (n : ℕ) : (H →L[ℂ] H)ˣ := (CStarAlgebra.isUnit_of_le 1 (hone n)).unit
  have hu (n : ℕ) : (U n:H →L[ℂ] H)=S n := IsUnit.unit_spec _
  have hp (n : ℕ) : 0≤(U n:H →L[ℂ] H) := by rw [hu]; exact zero_le_one.trans (hone n)
  let P (n : ℕ) : H →L[ℂ] H := (↑(U n)⁻¹:H →L[ℂ] H)
  have hPeq (n : ℕ) : P n=Ring.inverse (S n) := by rw [←hu,Ring.inverse_unit]
  have hPM (n : ℕ) : P n∈M := units_inverse_mem M (U n) (by rw [hu]; exact hSM n)
  have hPpos (n : ℕ) : 0≤P n := CFC.inv_nonneg_of_nonneg (U n) (hp n)
  have hPone (n : ℕ) : P n≤1 := CStarAlgebra.inv_le_one (by change (1:H →L[ℂ] H)≤(U n:H →L[ℂ] H); rw [hu]; exact hone n)
  have hPmono : Antitone P := by
    intro n m hnm
    exact CStarAlgebra.inv_le_inv (hp n) (by rw [hu,hu]; exact hmono hnm)
  obtain ⟨B,hBM,hBpos,hB1,hBP,hlim⟩ := exists_strong_inf M P hPM hPpos hPone hPmono
  have hker : ∀ x,B x=0 → x=0 := by
    intro x hx
    have hin (j : J) : inner ℂ x (v j)=0 := by
      obtain ⟨C,hC⟩ := hbounded j
      have hh (n : ℕ) : ‖inner ℂ x (v j)‖^2≤(inner ℂ (P n x) x).re*C := by
        have hcs := inverse_cauchySchwarz (U n) (hp n) x (v j)
        rw [hu] at hcs
        exact hcs.trans (mul_le_mul_of_nonneg_left (hC n)
          (((ContinuousLinearMap.nonneg_iff_isPositive _).mp (hPpos n)).re_inner_nonneg_left x))
      have ht : Tendsto (fun n => (inner ℂ (P n x) x).re*C) atTop (𝓝 0) := by
        have hh := (Complex.continuous_re.tendsto _ |>.comp
          ((hlim x).inner (tendsto_const_nhds (x:=x)))).mul_const C
        simpa only [hx,inner_zero_left,Complex.zero_re,zero_mul,Function.comp_apply] using hh
      have hz : ‖inner ℂ x (v j)‖^2≤0 := ge_of_tendsto ht (Eventually.of_forall hh)
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (inner ℂ x (v j))])
    apply (inner_self_eq_zero (𝕜:=ℂ)).mp
    exact hdense.induction_on (p:=fun y => inner ℂ x y=0) x
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hin
  refine ⟨B,hBM,hBpos,hB1,?_,?_,?_⟩
  · intro x y hxy
    apply sub_eq_zero.mp
    apply hker
    simp only [map_sub,hxy,sub_self]
  · intro n; rw [←hPeq]; exact hBP n
  · intro x; simpa only [hPeq] using hlim x

end Kadison.PositiveWOT

end

end
end

end OAI

-- WeightedSubsequence
namespace OAI

noncomputable section

section

noncomputable section

open Filter Finset

open scoped Topology

namespace Kadison.PositiveWOT

theorem exists_weighted_subsequence (q : ℕ → ℕ → ℝ)
    (hq : ∀ n j,0≤q n j) (ht : ∀ j,Tendsto (fun n => q n j) atTop (𝓝 0)) :
    ∃ u : ℕ → ℕ,StrictMono u ∧ ∀ j,∃ C : ℝ,∀ N,
      ∑ k∈range N,((k:ℝ)+1)*q (u k) j≤C := by
  have hev (k : ℕ) : ∀ᶠ n in atTop,∀ j∈range (k+1),
      q n j≤(1/2:ℝ)^k/((k:ℝ)+1) := by
    apply (eventually_all_finset (range (k+1))).mpr
    intro j _
    exact ((ht j).eventually_lt_const (by positivity : (0:ℝ)<(1/2:ℝ)^k/((k:ℝ)+1))).mono
      fun _ h => h.le
  obtain ⟨u,hu,huq⟩ := Tendsto.subseq_mem (V:=fun k => {n | ∀ j∈range (k+1),
    q n j≤(1/2:ℝ)^k/((k:ℝ)+1)}) hev (tendsto_id (α:=ℕ) : Tendsto id atTop atTop)
  refine ⟨u,hu,?_⟩
  intro j
  let z (k : ℕ) : ℝ := ((k:ℝ)+1)*q (u k) j
  have hz (k : ℕ) : 0≤z k := mul_nonneg (by positivity) (hq _ _)
  have hsmall (k : ℕ) (hjk : j≤k) : z k≤(1/2:ℝ)^k := by
    have h := huq k j (mem_range.mpr (by omega))
    dsimp [z]
    simpa only [mul_comm,id_eq] using (le_div_iff₀ (by positivity : (0:ℝ)<(k:ℝ)+1)).mp h
  refine ⟨(∑ k∈range j,z k)+2,?_⟩
  intro N
  change (∑ k∈range N,z k)≤_
  rcases le_total N j with hNj|hjN
  · have hh : (∑ k∈range N,z k)≤∑ k∈range j,z k :=
      sum_le_sum_of_subset_of_nonneg (range_mono hNj) (fun k _ _ => hz k)
    linarith
  · rw [←sum_range_add_sum_Ico z hjN]
    refine add_le_add le_rfl ?_
    calc
      (∑ k∈Ico j N,z k)≤∑ k∈Ico j N,(1/2:ℝ)^k :=
        sum_le_sum (fun k hk => hsmall k (mem_Ico.mp hk).1)
      _ ≤ ∑ k∈range N,(1/2:ℝ)^k := sum_le_sum_of_subset_of_nonneg
        (by intro k hk; exact mem_range.mpr (mem_Ico.mp hk).2) (by intros; positivity)
      _ ≤ 2 := sum_geometric_two_le N

end Kadison.PositiveWOT

end

end
end

end OAI

-- SmoothingSubsequence
namespace OAI

noncomputable section

section

noncomputable section

open Filter Finset

open scoped ComplexOrder InnerProductSpace Topology

namespace Kadison.PositiveWOT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma sandwich_nonneg {A B : H →L[ℂ] H} (hA : 0≤A) (hB : IsSelfAdjoint B) : 0≤B*A*B := by
  simpa using hB.conjugate_le_conjugate hA

lemma inverse_sandwich_le (S : H →L[ℂ] H) (hS : 1≤S) {A : H →L[ℂ] H} (hA : A≤S) :
    Ring.inverse S*A*Ring.inverse S≤Ring.inverse S := by
  let U := (CStarAlgebra.isUnit_of_le 1 hS).unit
  have hu : (U:H →L[ℂ] H)=S := IsUnit.unit_spec _
  have hi : Ring.inverse S=(↑U⁻¹:H →L[ℂ] H) := by rw [←hu,Ring.inverse_unit]
  have hpos : 0≤(↑U⁻¹:H →L[ℂ] H) := CFC.inv_nonneg_of_nonneg U (by rw [hu]; exact zero_le_one.trans hS)
  rw [hi]
  have hh := (IsSelfAdjoint.of_nonneg hpos).conjugate_le_conjugate hA
  rw [←hu,Units.inv_mul,one_mul] at hh
  exact hh

lemma sandwich_inner {A B : H →L[ℂ] H} (hb : IsSelfAdjoint B) (x y : H) :
    inner ℂ ((B*A*B) x) y=inner ℂ (A (B x)) (B y) := by
  have hh := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hb (A (B x)) y
  exact hh

lemma sandwich_strong_limit {P : ℕ → H →L[ℂ] H} {B A : H →L[ℂ] H}
    (hP : ∀ n,IsSelfAdjoint (P n)) (hB : IsSelfAdjoint B)
    (ht : ∀ x,Tendsto (fun n => P n x) atTop (𝓝 (B x))) (x y : H) :
    Tendsto (fun n => inner ℂ ((P n*A*P n) x) y) atTop (𝓝 (inner ℂ ((B*A*B) x) y)) := by
  simp only [sandwich_inner (hP _),sandwich_inner hB]
  exact (A.continuous.tendsto _ |>.comp (ht x)).inner (ht y)

theorem exists_smoothing_subsequence [TopologicalSpace.SeparableSpace H]
    (M : VonNeumannAlgebra H) (A : ℕ → H →L[ℂ] H) (hAM : ∀ n,A n∈M)
    (hA : ∀ n,0≤A n) (ht : ∀ x,Tendsto (fun n => A n x) atTop (𝓝 0)) :
    ∃ u : ℕ → ℕ,StrictMono u ∧ ∃ B : H →L[ℂ] H,
      B∈M ∧ 0≤B ∧ B≤1 ∧ Function.Injective B ∧
      ∀ k,‖B*A (u k)*B‖≤1/((k:ℝ)+1) := by
  obtain ⟨v,hv⟩ := TopologicalSpace.exists_dense_seq H
  let q (n j : ℕ) := (inner ℂ (A n (v j)) (v j)).re
  have hq (n j : ℕ) : 0≤q n j :=
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (hA n)).re_inner_nonneg_left _
  have hqt (j : ℕ) : Tendsto (fun n => q n j) atTop (𝓝 0) := by
    have hh : Tendsto (fun n => (inner ℂ (A n (v j)) (v j)).re) atTop (𝓝 ((inner ℂ (0:H) (v j)).re)) :=
      Complex.continuous_re.tendsto _ |>.comp ((ht (v j)).inner (tendsto_const_nhds (x:=v j)))
    simpa only [q,Function.comp_apply,inner_zero_left,Complex.zero_re] using hh
  obtain ⟨u,hu,hbounded⟩ := exists_weighted_subsequence q hq hqt
  let S (N : ℕ) : H →L[ℂ] H := 1+∑ k∈range N,((k:ℝ)+1) • A (u k)
  have hp (k : ℕ) : 0≤((k:ℝ)+1) • A (u k) := smul_nonneg (by positivity) (hA _)
  have hS1 (N : ℕ) : 1≤S N := le_add_of_nonneg_right (sum_nonneg fun k _ => hp k)
  have hSM (N : ℕ) : S N∈M := M.add_mem M.one_mem
    (M.sum_mem fun k _ => by
      rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
      change (Complex.ofReal ((k:ℝ)+1)) • A (u k)∈M
      exact M.toStarSubalgebra.smul_mem (hAM (u k)) (Complex.ofReal ((k:ℝ)+1)))
  have hSmono : Monotone S := by
    intro n m hnm
    exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (range_mono hnm) (fun k _ _ => hp k))
  have hform (N j : ℕ) : (inner ℂ (S N (v j)) (v j)).re=
      (inner ℂ (v j) (v j)).re+∑ k∈range N,((k:ℝ)+1)*q (u k) j := by
    have hsm (r : ℝ) (T : H →L[ℂ] H) :
        inner ℂ ((r • T) (v j)) (v j)=r • inner ℂ (T (v j)) (v j) := by
      rw [smul_apply,RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_real_left]
    simp only [S,add_apply,one_apply_eq_self,
      _root_.sum_apply,inner_add_left,sum_inner,hsm,
      Complex.add_re,Complex.re_sum,Complex.smul_re,smul_eq_mul,q]
  have hSb (j : ℕ) : ∃ C : ℝ,∀ N,(inner ℂ (S N (v j)) (v j)).re≤C := by
    obtain ⟨C,hC⟩ := hbounded j
    exact ⟨(inner ℂ (v j) (v j)).re+C,fun N => by rw [hform]; exact add_le_add le_rfl (hC N)⟩
  obtain ⟨B,hBM,hBp,hB1,hBi,hBSl,hBS⟩ := exists_injective_inverse_limit M S hSM hS1 hSmono v hv hSb
  refine ⟨u,hu,B,hBM,hBp,hB1,hBi,?_⟩
  intro k
  have hBB : IsSelfAdjoint B := IsSelfAdjoint.of_nonneg hBp
  have hSipos (n : ℕ) : 0≤Ring.inverse (S n) := by
    let U := (CStarAlgebra.isUnit_of_le 1 (hS1 n)).unit
    have hu : (U:H →L[ℂ] H)=S n := IsUnit.unit_spec _
    rw [←hu,Ring.inverse_unit]
    exact CFC.inv_nonneg_of_nonneg U (by rw [hu]; exact zero_le_one.trans (hS1 n))
  have hSi1 (n : ℕ) : Ring.inverse (S n)≤1 := by
    let U := (CStarAlgebra.isUnit_of_le 1 (hS1 n)).unit
    have hu : (U:H →L[ℂ] H)=S n := IsUnit.unit_spec _
    rw [←hu,Ring.inverse_unit]
    exact CStarAlgebra.inv_le_one (by change 1≤(U:H →L[ℂ] H); rw [hu]; exact hS1 n)
  have hsand : B*(((k:ℝ)+1) • A (u k))*B≤1 := by
    apply limit_le (sandwich_strong_limit (fun n => IsSelfAdjoint.of_nonneg (hSipos n)) hBB hBS)
    filter_upwards [eventually_ge_atTop (k+1)] with n hn
    have hle : ((k:ℝ)+1) • A (u k)≤S n := by
      have hh : ((k:ℝ)+1) • A (u k)≤∑ j∈range n,((j:ℝ)+1) • A (u j) :=
        single_le_sum (fun j _ => hp j) (mem_range.mpr (by omega))
      exact hh.trans (le_add_of_nonneg_left zero_le_one)
    exact (inverse_sandwich_le (S n) (hS1 n) hle).trans (hSi1 n)
  rw [mul_smul_comm,smul_mul_assoc] at hsand
  have hnorm := (CStarAlgebra.norm_le_one_iff_of_nonneg _
    (smul_nonneg (by positivity : (0:ℝ)≤(k:ℝ)+1) (sandwich_nonneg (hA _) hBB))).mpr hsand
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ)≤(k:ℝ)+1)] at hnorm
  exact (le_div_iff₀ (by positivity : (0:ℝ)<(k:ℝ)+1)).mpr (by simpa only [mul_comm] using hnorm)

end Kadison.PositiveWOT

end

end
end

end OAI

-- SpectralThreshold
namespace OAI

noncomputable section

section

noncomputable section

open Filter

open scoped ComplexOrder InnerProductSpace Topology

namespace Kadison.PositiveWOT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma positive_apply_eq_zero {A : H →L[ℂ] H} (ha : 0≤A) {x : H}
    (hx : (inner ℂ (A x) x).re=0) : A x=0 := by
  have hh := positive_cauchySchwarz A ha x (A x)
  rw [hx,zero_mul] at hh
  have hn : inner ℂ (A x) (A x)=0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (inner ℂ (A x) (A x))])
  exact (inner_self_eq_zero (𝕜:=ℂ)).mp hn

lemma rightSupport_mono {A B : H →L[ℂ] H} (hA : 0≤A) (hB : 0≤B) (hab : A≤B) :
    Polar.rightSupport A≤Polar.rightSupport B := by
  have hp := Polar.isProjection_rightSupport B
  have hfix : B*Polar.rightSupport B=B := by
    simpa only [CFC.abs_of_nonneg B hB] using Polar.abs_mul_initial B
  have he : B*(1-Polar.rightSupport B)=0 := by rw [mul_sub,mul_one,hfix,sub_self]
  have ha : A*(1-Polar.rightSupport B)=0 := by
    ext x
    change A ((1-Polar.rightSupport B) x)=0
    apply positive_apply_eq_zero hA
    have hh := inner_mono hab ((1-Polar.rightSupport B) x)
    have hz : B ((1-Polar.rightSupport B) x)=0 := congrArg (fun T : H →L[ℂ] H => T x) he
    rw [hz,inner_zero_left,Complex.zero_re] at hh
    exact le_antisymm hh (((ContinuousLinearMap.nonneg_iff_isPositive _).mp hA).re_inner_nonneg_left _)
  apply Polar.rightSupport_le A (Polar.rightSupport B) hp
  rw [mul_sub,mul_one,sub_eq_zero] at ha
  exact ha.symm

lemma cfc_shift_posPart (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (r : ℝ) :
    (B-r • (1:H →L[ℂ] H))⁺=cfc (fun t : ℝ => (t-r)⁺) B := by
  rw [CFC.posPart_def,cfcₙ_eq_cfc]
  have he : cfc (fun t : ℝ => t-r) B=B-r • (1:H →L[ℂ] H) := by
    change cfc (fun t : ℝ => id t - (fun _ : ℝ => r) t) B = _
    rw [cfc_sub (id : ℝ → ℝ) (fun _ => r),cfc_id ℝ B hB,cfc_const r B hB]
    exact congrArg (B-·) (Algebra.algebraMap_eq_smul_one r)
  rw [←he]
  exact (cfc_comp (fun t : ℝ => t⁺) (fun t : ℝ => t-r) B).symm

def threshold (B : H →L[ℂ] H) (r : ℝ) : H →L[ℂ] H :=
  Polar.rightSupport (B-r • (1:H →L[ℂ] H))⁺

lemma threshold_projection (B : H →L[ℂ] H) (r : ℝ) : IsStarProjection (threshold B r) :=
  Polar.isProjection_rightSupport _

lemma threshold_mem (M : VonNeumannAlgebra H) {B : H →L[ℂ] H} (hB : B∈M) (r : ℝ) :
    threshold B r∈M := by
  apply Polar.rightSupport_mem M
  apply Polar.posPart_mem M
  apply M.toStarSubalgebra.sub_mem hB
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
  change (Complex.ofReal r) • (1:H →L[ℂ] H)∈M
  exact M.toStarSubalgebra.smul_mem M.one_mem _

lemma threshold_antitone {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) : Antitone (threshold B) := by
  intro r s hrs
  have hle : (B-s • (1:H →L[ℂ] H))⁺≤(B-r • (1:H →L[ℂ] H))⁺ := by
    rw [cfc_shift_posPart B hB,cfc_shift_posPart B hB]
    exact cfc_mono (R:=ℝ) (a:=B) (fun t _ => sup_le_sup (sub_le_sub_left hrs t) le_rfl)
      (Continuous.continuousOn ((continuous_id.sub continuous_const).max continuous_const))
      (Continuous.continuousOn ((continuous_id.sub continuous_const).max continuous_const))
  exact rightSupport_mono (CFC.posPart_nonneg (B-s • (1:H →L[ℂ] H)))
    (CFC.posPart_nonneg (B-r • (1:H →L[ℂ] H))) hle

lemma threshold_commute {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) (r : ℝ) :
    Commute (threshold B r) B := by
  let a : H →L[ℂ] H := B-r • (1:H →L[ℂ] H)
  have hr : Commute (r • (1:H →L[ℂ] H)) B := (Commute.one_left B).smul_left r
  have hc : Commute a B := (Commute.refl B).sub_left hr
  have hp : Commute a⁺ B := hc.cfcₙ_real (·⁺)
  have hs : Commute a⁺ (star B) := by rwa [hB.star_eq]
  have hh : Commute (Polar.partialIsometry a⁺) B := Polar.partialIsometry_commutes a⁺ B hp hs
  rw [Polar.partialIsometry_of_nonneg (CFC.posPart_nonneg a)] at hh
  exact hh

lemma threshold_mul_shift {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) (r : ℝ) :
    threshold B r*(B-r • (1:H →L[ℂ] H))=(B-r • (1:H →L[ℂ] H))⁺ := by
  let a := B-r • (1:H →L[ℂ] H)
  have ha : IsSelfAdjoint a := hB.sub ((IsSelfAdjoint.all r).smul (IsSelfAdjoint.one _))
  have hp : Polar.rightSupport a⁺*a⁺=a⁺ := by
    simpa only [CFC.abs_of_nonneg _ (CFC.posPart_nonneg a)] using Polar.initial_mul_abs a⁺
  have hn : Polar.rightSupport a⁺*a⁻=0 :=
    Polar.rightSupport_mul_eq_zero_of_nonneg (CFC.posPart_nonneg a) (CFC.posPart_mul_negPart a)
  change Polar.rightSupport a⁺*a=a⁺
  nth_rw 2 [←CFC.posPart_sub_negPart a ha]
  rw [mul_sub,hp,hn,sub_zero]

end Kadison.PositiveWOT

end

end
end

end OAI

-- SpectralThresholdBounds
namespace OAI

noncomputable section

section

noncomputable section

open Filter

open scoped ComplexOrder InnerProductSpace Topology

namespace Kadison.PositiveWOT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma threshold_lower {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) (r : ℝ) :
    r • threshold B r≤B*threshold B r := by
  have hh := CFC.posPart_nonneg (B-r • (1:H →L[ℂ] H))
  rw [←threshold_mul_shift hB r,mul_sub,mul_smul_comm,mul_one,
    (threshold_commute hB r).eq] at hh
  exact sub_nonneg.mp hh

lemma threshold_remainder {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) (r : ℝ) :
    B*(1-threshold B r)≤r • (1-threshold B r) := by
  let a := B-r • (1:H →L[ℂ] H)
  have ha : IsSelfAdjoint a := hB.sub ((IsSelfAdjoint.all r).smul (IsSelfAdjoint.one _))
  have he : (1-threshold B r)*a= -a⁻ := by
    rw [sub_mul,one_mul,threshold_mul_shift hB r]
    change a-a⁺= -a⁻
    nth_rw 1 [←CFC.posPart_sub_negPart a ha]
    abel
  have hh : (1-threshold B r)*a≤0 := he ▸ neg_nonpos.mpr (CFC.negPart_nonneg a)
  dsimp only [a] at hh
  rw [mul_sub,mul_smul_comm,mul_one] at hh
  have hc : Commute (1-threshold B r) B := (Commute.one_left B).sub_left (threshold_commute hB r)
  rw [hc.eq] at hh
  exact sub_nonpos.mp hh

lemma threshold_remainder_nonneg {B : H →L[ℂ] H} (hB : 0≤B) (r : ℝ) :
    0≤B*(1-threshold B r) := by
  exact Commute.mul_nonneg hB (threshold_projection B r).one_sub.nonneg
    (((Commute.one_left B).sub_left (threshold_commute (IsSelfAdjoint.of_nonneg hB) r)).symm)

lemma threshold_lower_whole {B : H →L[ℂ] H} (hB : 0≤B) (r : ℝ) :
    r • threshold B r≤B := by
  have hh := threshold_lower (IsSelfAdjoint.of_nonneg hB) r
  have hl : B*threshold B r≤B := by
    have hh := threshold_remainder_nonneg hB r
    rw [mul_sub,mul_one] at hh
    exact sub_nonneg.mp hh
  exact hh.trans hl

lemma threshold_remainder_norm {B : H →L[ℂ] H} (hB : 0≤B) {r : ℝ} (hr : 0≤r) :
    ‖B*(1-threshold B r)‖≤r := by
  have hh := CStarAlgebra.norm_le_norm_of_nonneg_of_le
    (threshold_remainder_nonneg hB r) (threshold_remainder (IsSelfAdjoint.of_nonneg hB) r)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr] at hh
  exact hh.trans (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left ((threshold_projection B r).one_sub.norm_le _) hr)

lemma threshold_completion_unit {B : H →L[ℂ] H} (hB : 0≤B) {r : ℝ} (hr : 0<r) :
    IsUnit (B+r • (1-threshold B r)) := by
  let E := threshold B r
  have hdecomp : r • (1:H →L[ℂ] H)=r • E+r • (1-E) := by
    rw [smul_sub]
    abel
  have hlow : r • E≤B := threshold_lower_whole hB r
  have hl : r • (1:H →L[ℂ] H)≤B+r • (1-E) := by
    rw [hdecomp]
    exact add_le_add hlow le_rfl
  have hs : IsStrictlyPositive (1:H →L[ℂ] H) := by cfc_tac
  exact CStarAlgebra.isUnit_of_le _ hl (IsStrictlyPositive.smul hr hs)

end Kadison.PositiveWOT

end

end
end

end OAI

-- SpectralCompression
namespace OAI

noncomputable section

section

noncomputable section

open Filter

open scoped ComplexOrder InnerProductSpace Topology

namespace Kadison.PositiveWOT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma threshold_factor {B : H →L[ℂ] H} (hB : 0≤B) {r : ℝ} (hr : 0<r) :
    ∃ C : H →L[ℂ] H,C*B=threshold B r ∧ B*star C=threshold B r := by
  let E := threshold B r
  let D := B+r • (1-E)
  let U : (H →L[ℂ] H)ˣ := (threshold_completion_unit hB hr).unit
  have hu : (U:H →L[ℂ] H)=D := IsUnit.unit_spec _
  let C := (↑U⁻¹:H →L[ℂ] H)*E
  have hp : E*E=E := (threshold_projection B r).isIdempotentElem.eq
  have he : D*E=B*E := by
    dsimp only [D]
    rw [add_mul,smul_mul_assoc,sub_mul,one_mul,hp,sub_self,smul_zero,add_zero]
  have hc : C*B=E := by
    dsimp only [C]
    rw [mul_assoc,(threshold_commute (IsSelfAdjoint.of_nonneg hB) r).eq,←he,←hu,←mul_assoc,Units.inv_mul,one_mul]
  refine ⟨C,hc,?_⟩
  have hh := congrArg star hc
  simpa only [star_mul,(IsSelfAdjoint.of_nonneg hB).star_eq,
    (show star E=E from (threshold_projection B r).isSelfAdjoint.star_eq)] using hh

lemma threshold_compression_tendsto {B : H →L[ℂ] H} (hB : 0≤B) {r : ℝ} (hr : 0<r)
    (A : ℕ → H →L[ℂ] H)
    (ht : Tendsto (fun n => B*A n*B) atTop (𝓝 0)) :
    Tendsto (fun n => threshold B r*A n*threshold B r) atTop (𝓝 0) := by
  obtain ⟨C,hCB,hBC⟩ := threshold_factor hB hr
  have he (n : ℕ) : threshold B r*A n*threshold B r=C*(B*A n*B)*star C := by
    nth_rw 1 [←hCB]
    nth_rw 1 [←hBC]
    simp only [mul_assoc]
  simp_rw [he]
  simpa only [mul_zero,zero_mul] using (tendsto_const_nhds (x:=C)).mul ht |>.mul (tendsto_const_nhds (x:=star C))

lemma positive_compression_bound {A E : H →L[ℂ] H} (hA : 0≤A) (hA1 : A≤1)
    (hE : IsStarProjection E) : A≤(2:ℝ) • (E*A*E)+(2:ℝ) • (1-E) := by
  let Q := 1-E
  have hQ : IsStarProjection Q := hE.one_sub
  have hsa : IsSelfAdjoint (E-Q) := hE.isSelfAdjoint.sub hQ.isSelfAdjoint
  have hp : 0≤(E-Q)*A*(E-Q) := sandwich_nonneg hA hsa
  have hs : A≤(2:ℝ) • (E*A*E)+(2:ℝ) • (Q*A*Q) := by
    apply sub_nonneg.mp
    convert hp using 1
    dsimp only [Q]
    simp only [two_smul ℝ]
    noncomm_ring
  have hle : Q*A*Q≤Q := by
    have hh := hQ.isSelfAdjoint.conjugate_le_conjugate hA1
    simpa only [mul_one,hQ.isIdempotentElem.eq] using hh
  have htwo : (2:ℝ) • (Q*A*Q)≤(2:ℝ) • Q := by
    simpa only [two_smul ℝ] using add_le_add hle hle
  exact hs.trans (add_le_add le_rfl htwo)

end Kadison.PositiveWOT

end

end
end

end OAI

-- SpectralExhaustion
namespace OAI

noncomputable section

section

noncomputable section

open Filter

open scoped ComplexOrder InnerProductSpace Topology

namespace Kadison.PositiveWOT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem threshold_exhaustion (M : VonNeumannAlgebra H) {B : H →L[ℂ] H}
    (hBM : B∈M) (hB : 0≤B) (hi : Function.Injective B) :
    Monotone (fun n : ℕ => threshold B (1/((n:ℝ)+1))) ∧
      ∀ x,Tendsto (fun n : ℕ => threshold B (1/((n:ℝ)+1)) x) atTop (𝓝 x) := by
  let P (n : ℕ) := threshold B (1/((n:ℝ)+1))
  have hP (n : ℕ) : IsStarProjection (P n) := threshold_projection B _
  have hPM (n : ℕ) : P n∈M := threshold_mem M hBM _
  have hmono : Monotone P := by
    intro n m hnm
    apply threshold_antitone (IsSelfAdjoint.of_nonneg hB)
    apply one_div_le_one_div_of_le (by positivity : (0:ℝ)<(n:ℝ)+1)
    exact_mod_cast Nat.add_le_add_right hnm 1
  obtain ⟨W,hWM,hW,hPW,ht,hleast⟩ := ProjectionChains.exists_strong_sup M P hP hPM hmono
  have hnorm (n : ℕ) : ‖B*(1-W)‖≤1/((n:ℝ)+1) := by
    have he : P n*W=P n := ((hP n).le_iff_mul_eq_left hW).mp (hPW n)
    have hid : B*(1-W)=(B*(1-P n))*(1-W) := by noncomm_ring [he]
    rw [hid]
    calc
      _≤‖B*(1-P n)‖*‖1-W‖ := norm_mul_le _ _
      _≤(1/((n:ℝ)+1))*1 := mul_le_mul
        (threshold_remainder_norm hB (by positivity)) (hW.one_sub.norm_le _)
        (norm_nonneg _) (by positivity)
      _=1/((n:ℝ)+1) := mul_one _
  have hz : B*(1-W)=0 := norm_eq_zero.mp (le_antisymm
    (ge_of_tendsto (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)) (Eventually.of_forall hnorm))
    (norm_nonneg _))
  have he : W=1 := by
    ext x
    have hh : B ((1-W) x)=B 0 := by
      rw [map_zero]
      exact congrArg (fun T : H →L[ℂ] H => T x) hz
    have hx := hi hh
    change x-W x=0 at hx
    exact (sub_eq_zero.mp hx).symm
  refine ⟨hmono,?_⟩
  intro x
  simpa only [he,one_apply_eq_self] using ht x

end Kadison.PositiveWOT

end

end
end

end OAI

-- ProjectionNormalPositive
namespace OAI

noncomputable section

section

noncomputable section

open Filter

open scoped ComplexOrder InnerProductSpace Topology

namespace Kadison.PositiveWOT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def ProjectionContinuousAtOne (M : VonNeumannAlgebra H) (f : M →ₚ[ℂ] ℂ) : Prop :=
  ∀ P : ℕ → M,(∀ n,IsStarProjection (P n : H →L[ℂ] H)) →
    Monotone (fun n => (P n : H →L[ℂ] H)) →
    (∀ x,Tendsto (fun n => (P n : H →L[ℂ] H) x) atTop (𝓝 x)) →
    Tendsto (fun n => f (P n)) atTop (𝓝 (f 1))

lemma functional_compression_bound (M : VonNeumannAlgebra H) (f : M →ₚ[ℂ] ℂ)
    (A E : M) (hA : 0≤A) (h1 : A≤1) (hE : IsStarProjection (E : H →L[ℂ] H)) :
    ‖f A‖≤2*‖f (E*A*E)‖+2*‖f (1-E)‖ := by
  have hl : A≤(E*A*E+E*A*E)+((1-E)+(1-E)) := by
    have hh := positive_compression_bound (show 0≤(A:H →L[ℂ] H) from hA)
      (show (A:H →L[ℂ] H)≤1 from h1) hE
    change (A:H →L[ℂ] H)≤(E:H →L[ℂ] H)*(A:H →L[ℂ] H)*(E:H →L[ℂ] H)+
      (E:H →L[ℂ] H)*(A:H →L[ℂ] H)*(E:H →L[ℂ] H)+
      ((1:H →L[ℂ] H)-(E:H →L[ℂ] H)+((1:H →L[ℂ] H)-(E:H →L[ℂ] H)))
    simpa only [two_smul ℝ] using hh
  have hn := CStarAlgebra.norm_le_norm_of_nonneg_of_le (f.map_nonneg hA) (f.monotone hl)
  change ‖f A‖≤‖f ((E*A*E+E*A*E)+((1-E)+(1-E)))‖ at hn
  simp only [map_add] at hn
  have ht := norm_add_le (f (E*A*E)+f (E*A*E)) (f (1-E)+f (1-E))
  have ht1 := norm_add_le (f (E*A*E)) (f (E*A*E))
  have ht2 := norm_add_le (f (1-E)) (f (1-E))
  linarith

theorem positive_subsequence_null [TopologicalSpace.SeparableSpace H]
    (M : VonNeumannAlgebra H) (f : M →ₚ[ℂ] ℂ) (hf : ProjectionContinuousAtOne M f)
    (A : ℕ → M) (hA : ∀ n,0≤A n) (h1 : ∀ n,A n≤1)
    (ht : ∀ x,Tendsto (fun n => (A n : H →L[ℂ] H) x) atTop (𝓝 0)) :
    ∃ u : ℕ → ℕ,StrictMono u ∧ Tendsto (fun n => f (A (u n))) atTop (𝓝 0) := by
  obtain ⟨u,hu,B,hBM,hB,hB1,hi,hdecay⟩ := exists_smoothing_subsequence M
    (fun n => (A n : H →L[ℂ] H)) (fun n => (A n).property) hA ht
  let P (n : ℕ) : M := ⟨threshold B (1/((n:ℝ)+1)),threshold_mem M hBM _⟩
  have hp (n : ℕ) : IsStarProjection (P n : H →L[ℂ] H) := threshold_projection B _
  obtain ⟨hmono,hstrong⟩ := threshold_exhaustion M hBM hB hi
  have hfp : Tendsto (fun n => f (P n)) atTop (𝓝 (f 1)) := hf P hp hmono hstrong
  have hfq : Tendsto (fun n => ‖f (1-P n)‖) atTop (𝓝 0) := by
    simp only [map_sub]
    simpa only [sub_self,norm_zero] using ((tendsto_const_nhds (x:=f 1)).sub hfp).norm
  have hbab : Tendsto (fun k => B*(A (u k) : H →L[ℂ] H)*B) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) hdecay tendsto_one_div_add_atTop_nhds_zero_nat)
  have hcompress (n : ℕ) : Tendsto (fun k => ‖f (P n*A (u k)*P n)‖) atTop (𝓝 0) := by
    have hh := threshold_compression_tendsto hB (by positivity : (0:ℝ)<1/((n:ℝ)+1))
      (fun k => (A (u k) : H →L[ℂ] H)) hbab
    have hs : Tendsto (fun k => P n*A (u k)*P n) atTop (𝓝 (0:M)) := tendsto_subtype_rng.mpr hh
    have hfc : Continuous f := map_continuous f
    simpa only [Function.comp_def,map_zero,norm_zero] using (hfc.tendsto 0 |>.comp hs).norm
  refine ⟨u,hu,tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := (hfq.eventually_lt_const (show (0:ℝ)<ε/8 by positivity)).exists
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((hcompress n).eventually_lt_const (show (0:ℝ)<ε/8 by positivity))
  refine ⟨K,?_⟩
  intro k hk
  have hb := functional_compression_bound M f (A (u k)) (P n) (hA _) (h1 _) (hp n)
  have hsmall := hK k hk
  simpa only [dist_zero_right,Real.norm_eq_abs,abs_norm] using (show ‖f (A (u k))‖<ε by linarith)

theorem positive_strong_null [TopologicalSpace.SeparableSpace H]
    (M : VonNeumannAlgebra H) (f : M →ₚ[ℂ] ℂ) (hf : ProjectionContinuousAtOne M f)
    (A : ℕ → M) (hA : ∀ n,0≤A n) (h1 : ∀ n,A n≤1)
    (ht : ∀ x,Tendsto (fun n => (A n : H →L[ℂ] H) x) atTop (𝓝 0)) :
    Tendsto (fun n => f (A n)) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro v hv
  obtain ⟨u,hu,hlim⟩ := positive_subsequence_null M f hf (fun n => A (v n))
    (fun n => hA (v n)) (fun n => h1 (v n)) (fun x => (ht x).comp hv)
  exact ⟨u,hlim⟩

end Kadison.PositiveWOT

end

end
end

end OAI

-- ProjectionNormalStrong
namespace OAI

noncomputable section

section

noncomputable section

open Filter

open scoped ComplexOrder InnerProductSpace Topology

namespace Kadison.PositiveWOT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma functional_cauchySchwarz (M : VonNeumannAlgebra H) (f : M →ₚ[ℂ] ℂ) (a : M) :
    ‖f a‖^2≤(f 1).re*(f (star a*a)).re := by
  have hi := norm_inner_le_norm (𝕜:=ℂ) (f.toPreGNS 1) (f.toPreGNS a)
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hi
  have he (b : M) : ‖f.toPreGNS b‖^2=(f (star b*b)).re := by
    rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
    rfl
  rw [mul_pow,he 1,he a] at hs
  simpa only [f.preGNS_inner_def,f.ofPreGNS_toPreGNS,star_one,one_mul] using hs

theorem contraction_strong_null [TopologicalSpace.SeparableSpace H]
    (M : VonNeumannAlgebra H) (f : M →ₚ[ℂ] ℂ) (hf : ProjectionContinuousAtOne M f)
    (T : ℕ → M) (hT : ∀ n,‖T n‖≤1)
    (ht : ∀ x,Tendsto (fun n => (T n : H →L[ℂ] H) x) atTop (𝓝 0)) :
    Tendsto (fun n => f (T n)) atTop (𝓝 0) := by
  have hpos (n : ℕ) : (0:M)≤ star (T n)*T n := star_mul_self_nonneg _
  have hnorm (n : ℕ) : ‖star (T n)*T n‖≤1 := by
    rw [CStarRing.norm_star_mul_self]
    nlinarith [norm_nonneg (T n),hT n]
  have hone (n : ℕ) : star (T n)*T n≤1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ (hpos n)).mp (hnorm n)
  have hs (x : H) : Tendsto (fun n => ((star (T n)*T n : M) : H →L[ℂ] H) x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ ((ht x).norm.trans (by simp))
    intro n
    change ‖(star (T n) : H →L[ℂ] H) ((T n : H →L[ℂ] H) x)‖≤_
    calc
      _ ≤ ‖(star (T n) : H →L[ℂ] H)‖*‖(T n : H →L[ℂ] H) x‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1*‖(T n : H →L[ℂ] H) x‖ := mul_le_mul_of_nonneg_right
        (by simpa using hT n) (norm_nonneg _)
      _ = _ := one_mul _
  have hlim := positive_strong_null M f hf (fun n => star (T n)*T n) hpos hone hs
  have hre : Tendsto (fun n => (f 1).re*(f (star (T n)*T n)).re) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.zero_re,mul_zero] using
      (Complex.continuous_re.tendsto 0 |>.comp hlim).const_mul (f 1).re
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hre.eventually_lt_const (sq_pos_of_pos hε))
  refine ⟨N,?_⟩
  intro n hn
  have hc := functional_cauchySchwarz M f (T n)
  have hh := hN n hn
  have hl : ‖f (T n)‖<ε := by nlinarith [norm_nonneg (f (T n))]
  simpa only [dist_zero_right,Real.norm_eq_abs,abs_norm] using hl

end Kadison.PositiveWOT

end

end
end

end OAI

-- ProjectionNormalBridge
namespace OAI

noncomputable section

section

noncomputable section

open Filter

open scoped ComplexOrder Topology

namespace Kadison.PositiveWOT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def strongFunctional (M : VonNeumannAlgebra H) (f : M →ₚ[ℂ] ℂ) : StrongDual ℂ M where
  toLinearMap := f.toLinearMap
  cont := map_continuous f

theorem mem_predual [TopologicalSpace.SeparableSpace H]
    (M : VonNeumannAlgebra H) (f : M →ₚ[ℂ] ℂ) (hf : ProjectionContinuousAtOne M f) :
    strongFunctional M f∈closure (NormalPredual.finiteTests M (TopologicalSpace.denseSeq H)) := by
  apply NormalPredual.mem_closure_of_strong_null M (TopologicalSpace.denseSeq H)
    (TopologicalSpace.denseRange_denseSeq H)
  intro T hT ht
  exact contraction_strong_null M f hf T hT ht

theorem boundedWOTContinuous [TopologicalSpace.SeparableSpace H]
    (M : VonNeumannAlgebra H) (f : M →ₚ[ℂ] ℂ) (hf : ProjectionContinuousAtOne M f) :
    NormalPredual.BoundedWOTContinuous M (strongFunctional M f) :=
  NormalPredual.normal_of_mem_closure M (TopologicalSpace.denseSeq H) (mem_predual M f hf)

end Kadison.PositiveWOT

end

end
end

end OAI

-- FiniteFactorTrace
namespace OAI

noncomputable section

section

noncomputable section

open Filter

open scoped ComplexOrder InnerProductSpace Topology

namespace Kadison.OrbitStateHull

open PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable [Nontrivial H] [TopologicalSpace.SeparableSpace H]

variable (M : VonNeumannAlgebra H) (hfac : FactorCorner.IsFactor M)
  (hd : DiffuseProjection.HasNoMinimalProjections M) (hfin : IsFiniteAlgebra M)

include hfac hd hfin

lemma hull_projectionContinuousAtOne (x : H) {f : WeakDual ℂ M} (hf : f∈hull M x) :
    PositiveWOT.ProjectionContinuousAtOne M (positive M x f hf) := by
  intro P hP hmono hlim
  exact hull_projection_tendsto M hfac hd hfin x hf 1 (IsStarProjection.one _) P hP hmono
    (fun n => (hP n).le_one) hlim

theorem hull_norm_separable (x : H) :
    TopologicalSpace.IsSeparable (WeakDual.toStrongDual '' hull M x) := by
  apply (NormalPredual.finiteTests_separable M (TopologicalSpace.denseSeq H)).closure.mono
  rintro _ ⟨f,hf,rfl⟩
  exact PositiveWOT.mem_predual M (positive M x f hf)
    (hull_projectionContinuousAtOne M hfac hd hfin x hf)

theorem hull_normal (x : H) {f : WeakDual ℂ M} (hf : f∈hull M x) :
    NormalGNS.BoundedWOTContinuous M (positive M x f hf) :=
  PositiveWOT.boundedWOTContinuous M (positive M x f hf)
    (hull_projectionContinuousAtOne M hfac hd hfin x hf)

theorem exists_faithful_normal_trace :
    ∃ τ : M →ₚ[ℂ] ℂ,(∀ a b : M,τ (a*b)=τ (b*a)) ∧
      NormalGNS.BoundedWOTContinuous M τ ∧ (∀ a : M,τ (star a*a)=0 → a=0) ∧ τ 1=1 := by
  obtain ⟨x,hx⟩ := exists_norm_eq H (show (0:ℝ)≤1 from zero_le_one)
  obtain ⟨f,hf,htr⟩ := exists_tracial_hull_of_norm_separable M x (hull_norm_separable M hfac hd hfin x)
  let τ := positive M x f hf
  have ht : ∀ a b : M,τ (a*b)=τ (b*a) := htr
  have hone : τ 1=1 := by
    change f 1=1
    rw [hull_one M x hf,hx]
    norm_num
  exact ⟨τ,ht,hull_normal M hfac hd hfin x hf,
    TraceDimension.faithful M τ ht hfac hd hfin hone,hone⟩

end Kadison.OrbitStateHull

end

end
end

end OAI

-- NormalGNSContinuity
namespace OAI

noncomputable section

section

noncomputable section

open scoped InnerProductSpace Topology ComplexOrder NNReal

open Filter

namespace Kadison.NormalGNS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma wot_tendsto_of_dense {ι B : Type*} {l : Filter ι} (v : B → E) (hv : DenseRange v)
    (T : ι → E →L[ℂ] E) (S : E →L[ℂ] E) (C : ℝ≥0) (hT : ∀ i,‖T i‖≤C)
    (hlim : ∀ a b,Tendsto (fun i => inner ℂ (v a) (T i (v b))) l
      (𝓝 (inner ℂ (v a) (S (v b))))) (x y : E) :
    Tendsto (fun i => inner ℂ x (T i y)) l (𝓝 (inner ℂ x (S y))) := by
  have hfirst (b : B) (x : E) : Tendsto (fun i => inner ℂ x (T i (v b))) l
      (𝓝 (inner ℂ x (S (v b)))) := by
    have hequi : Equicontinuous (fun i x => inner ℂ x (T i (v b))) := by
      apply (LipschitzWith.uniformEquicontinuous _ (C*‖v b‖₊) ?_).equicontinuous
      intro i
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm,←inner_sub_left]
      apply (norm_inner_le_norm _ _).trans
      have hn : ‖T i (v b)‖≤C*‖v b‖ :=
        (T i).le_opNorm (v b) |>.trans (mul_le_mul_of_nonneg_right (hT i) (norm_nonneg _))
      simpa only [NNReal.coe_mul,coe_nnnorm,dist_eq_norm,mul_comm] using
        mul_le_mul_of_nonneg_left hn (norm_nonneg (x-y))
    exact (hequi x).tendsto_of_mem_closure
      ((continuous_id.inner continuous_const).continuousAt.mono_left inf_le_left)
      (by rintro _ ⟨a,rfl⟩; exact hlim a b) (hv x)
  have hequi : Equicontinuous (fun i y => inner ℂ x (T i y)) := by
    apply (LipschitzWith.uniformEquicontinuous _ (‖x‖₊*C) ?_).equicontinuous
    intro i
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [dist_eq_norm,←inner_sub_right,←map_sub]
    apply (norm_inner_le_norm _ _).trans
    have hn : ‖T i (y-z)‖≤C*‖y-z‖ :=
      (T i).le_opNorm (y-z) |>.trans (mul_le_mul_of_nonneg_right (hT i) (norm_nonneg _))
    simpa only [NNReal.coe_mul,coe_nnnorm,dist_eq_norm,mul_assoc] using
      mul_le_mul_of_nonneg_left hn (norm_nonneg x)
  exact (hequi y).tendsto_of_mem_closure
    ((continuous_const.inner S.continuous).continuousAt.mono_left inf_le_left)
    (by rintro _ ⟨b,rfl⟩; exact hfirst b x) (hv y)

open TracialGNS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)

lemma tendsto_gns (hnormal : BoundedWOTContinuous M τ)
    {ι : Type*} {l : Filter ι} (a : ι → M) (b : M) (C : ℝ≥0)
    (ha : ∀ i,‖a i‖≤C) (hb : ‖b‖≤C)
    (hlim : ∀ x y,Tendsto (fun i => inner ℂ ((a i:H →L[ℂ] H) x) y) l
      (𝓝 (inner ℂ ((b:H →L[ℂ] H) x) y))) (x y : τ.GNS) :
    Tendsto (fun i => inner ℂ x (τ.gnsStarAlgHom (a i) y)) l
      (𝓝 (inner ℂ x (τ.gnsStarAlgHom b y))) := by
  apply wot_tendsto_of_dense (algebraVector τ) (algebraVector_dense τ)
    (fun i => τ.gnsStarAlgHom (a i)) (τ.gnsStarAlgHom b) C
    (fun i => (NonUnitalStarAlgHom.norm_apply_le τ.gnsStarAlgHom (a i)).trans (ha i))
  intro c d
  have he : ∀ z : M, inner ℂ (algebraVector τ c) (τ.gnsStarAlgHom z (algebraVector τ d))=
      τ (star c*z*d) := by
    intro z
    have hz : τ.gnsStarAlgHom z (algebraVector τ d)=algebraVector τ (z*d) := left_coe τ z d
    rw [hz,inner_algebraVector,mul_assoc]
  simp_rw [he]
  apply tendsto_trace M τ hnormal (fun i => star c*a i*d) (star c*b*d) (‖c‖*C*‖d‖)
  · intro i
    have hn : ‖star c*a i‖≤‖c‖*C := (norm_mul_le _ _).trans
      (by simpa only [norm_star] using mul_le_mul_of_nonneg_left (ha i) (norm_nonneg (star c)))
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg d))
  · have hn : ‖star c*b‖≤‖c‖*C := (norm_mul_le _ _).trans
      (by simpa only [norm_star] using mul_le_mul_of_nonneg_left hb (norm_nonneg (star c)))
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg d))
  · intro ξ η
    change Tendsto (fun i => inner ℂ ((star (c:H →L[ℂ] H)) ((a i:H →L[ℂ] H) ((d:H →L[ℂ] H) ξ))) η)
      l (𝓝 (inner ℂ ((star (c:H →L[ℂ] H)) ((b:H →L[ℂ] H) ((d:H →L[ℂ] H) ξ))) η))
    simpa only [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left] using
      hlim ((d:H →L[ℂ] H) ξ) ((c:H →L[ℂ] H) η)

end Kadison.NormalGNS

end

end
end

end OAI

-- WOTCompact
namespace OAI

noncomputable section

section

noncomputable section

open scoped Topology InnerProductSpace Pointwise

open Filter ContinuousLinearMapWOT

namespace Kadison.WOTDistance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def normBall (C : ℝ) : Set (H →WOT[ℂ] H) := {T | ‖T.toCLM‖≤C}

lemma isCompact_normBall {C : ℝ} (hC : 0≤C) : IsCompact (normBall (H:=H) C) := by
  classical
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro ω hω
  let T : (H →WOT[ℂ] H) → H →L[ℂ] H := fun U => if ‖U.toCLM‖≤C then U.toCLM else 0
  have hT : ∀ U, ‖T U‖≤C := by
    intro U
    dsimp [T]
    split_ifs with h
    · exact h
    · simpa using hC
  obtain ⟨V,hV,hlim⟩ := WeakOperatorLimit.exists_ultralimit ω T C hC hT
  refine ⟨ofCLM V,hV,?_⟩
  apply (tendsto_iff_forall_inner_apply_tendsto (f:=id)).mpr
  intro x y
  have hh : Tendsto (fun U => inner ℂ y (T U x)) (ω : Filter (H →WOT[ℂ] H))
      (𝓝 (inner ℂ y (V x))) := by
    simpa only [RCLike.star_def,inner_conj_symm] using (hlim x y).star
  apply hh.congr'
  filter_upwards [Filter.le_principal_iff.mp hω] with U hU
  change inner ℂ y (T U x)=inner ℂ y (U x)
  change ‖U.toCLM‖≤C at hU
  dsimp [T]
  rw [if_pos hU]
  rfl

lemma isClosed_normBall {C : ℝ} (hC : 0≤C) : IsClosed (normBall (H:=H) C) :=
  (isCompact_normBall hC).isClosed

omit [CompleteSpace H] in
lemma convex_normBall (C : ℝ) : Convex ℝ (normBall (H:=H) C) := by
  intro x hx y hy a b ha hb hab
  change ‖a • x.toCLM+b • y.toCLM‖≤C
  calc
    _ ≤ ‖a • x.toCLM‖+‖b • y.toCLM‖ := norm_add_le _ _
    _ = a*‖x.toCLM‖+b*‖y.toCLM‖ := by simp [norm_smul,abs_of_nonneg ha,abs_of_nonneg hb]
    _ ≤ a*C+b*C := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = C := by rw [←add_mul,hab,one_mul]

def commutant (S : Set (H →L[ℂ] H)) : Submodule ℂ (H →WOT[ℂ] H) where
  carrier := {T | ∀ a∈S, ofCLM a*T=T*ofCLM a}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy a ha; simp [mul_add,add_mul,hx a ha,hy a ha]
  smul_mem' := by
    intro z x hx a ha
    apply toCLM_injective
    change a*(z • x.toCLM)=(z • x.toCLM)*a
    have hh : a*x.toCLM=x.toCLM*a := congrArg toCLM (hx a ha)
    rw [mul_smul_comm,smul_mul_assoc,hh]

omit [CompleteSpace H] in
lemma isClosed_commutant (S : Set (H →L[ℂ] H)) :
    IsClosed (commutant S : Set (H →WOT[ℂ] H)) := by
  change IsClosed {T | ∀ a∈S, ofCLM a*T=T*ofCLM a}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro a
  apply isClosed_iInter
  intro _
  exact isClosed_eq (continuous_const_mul _) (continuous_mul_const _)

lemma isClosed_commutant_add_ball (S : Set (H →L[ℂ] H)) {C : ℝ} (hC : 0≤C) :
    IsClosed ((commutant S : Set (H →WOT[ℂ] H))+normBall C) := by
  exact (isClosed_commutant S).add_right_of_isCompact (isCompact_normBall hC)

end Kadison.WOTDistance

end

end
end

end OAI

-- WOTBallSeparable
namespace OAI

noncomputable section

section

noncomputable section

open scoped InnerProductSpace Topology

open ContinuousLinearMapWOT

namespace Kadison.WOTDistance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma isClosed_vonNeumann (M : VonNeumannAlgebra H) :
    IsClosed {T : H →WOT[ℂ] H | T.toCLM∈M} := by
  have he : {T : H →WOT[ℂ] H | T.toCLM∈M}=
      (commutant (Set.centralizer (M : Set (H →L[ℂ] H))) : Set (H →WOT[ℂ] H)) := by
    ext T
    change T.toCLM∈M.carrier ↔ ∀ a∈Set.centralizer (M : Set (H →L[ℂ] H)),ofCLM a*T=T*ofCLM a
    rw [←M.centralizer_centralizer']
    constructor
    · intro h a ha
      exact congrArg ofCLM (h a ha)
    · intro h a ha
      exact congrArg toCLM (h a ha)
  rw [he]
  exact isClosed_commutant _

abbrev AlgebraBall (M : VonNeumannAlgebra H) (C : ℝ) :=
  {T : H →WOT[ℂ] H // T.toCLM∈M ∧ ‖T.toCLM‖≤C}

lemma compact_algebraBall (M : VonNeumannAlgebra H) {C : ℝ} (hC : 0≤C) :
    CompactSpace (AlgebraBall M C) := by
  apply isCompact_iff_compactSpace.mp
  exact (isCompact_normBall hC).inter_left (isClosed_vonNeumann M)

theorem secondCountable_algebraBall [TopologicalSpace.SeparableSpace H]
    (M : VonNeumannAlgebra H) {C : ℝ} (hC : 0≤C) :
    SecondCountableTopology (AlgebraBall M C) := by
  classical
  let : CompactSpace (AlgebraBall M C) := compact_algebraBall M hC
  obtain ⟨v,hv⟩ := TopologicalSpace.exists_dense_seq H
  let f : AlgebraBall M C → (ℕ×ℕ → ℂ) := fun T ij => inner ℂ (v ij.1) (T.val (v ij.2))
  have hf : Continuous f := by
    apply continuous_pi
    intro ij
    exact ContinuousLinearMapWOT.continuous_inner_apply continuous_subtype_val _ _
  have hi : Function.Injective f := by
    intro T S he
    apply Subtype.ext
    apply ContinuousLinearMapWOT.toCLM_injective
    apply ContinuousLinearMap.ext
    intro x
    have hcoeff (n m : ℕ) : inner ℂ (v n) (T.val.toCLM (v m))=
        inner ℂ (v n) (S.val.toCLM (v m)) := congrFun he (n,m)
    have hx (m : ℕ) : T.val.toCLM (v m)=S.val.toCLM (v m) :=
      hv.eq_of_inner_right ℂ (fun n => hcoeff n m)
    exact hv.induction_on x (isClosed_eq T.val.toCLM.continuous S.val.toCLM.continuous) hx
  exact (hf.isClosedEmbedding hi).isEmbedding.secondCountableTopology

end Kadison.WOTDistance

end

end
end

end OAI

-- NormalGNSSeparable
namespace OAI

noncomputable section

section

noncomputable section


open Filter

open scoped InnerProductSpace Topology NNReal ComplexOrder

namespace Kadison.NormalGNS

open TracialGNS WOTDistance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)

lemma continuous_ball_coefficient (hnormal : BoundedWOTContinuous M τ) (x : τ.GNS) :
    Continuous (fun a : AlgebraBall M 1 => inner ℂ x (algebraVector τ ⟨a.val.toCLM,a.property.1⟩)) := by
  rw [continuous_iff_continuousAt]
  intro b
  have ht := tendsto_gns M τ hnormal
    (fun a : AlgebraBall M 1 => (⟨a.val.toCLM,a.property.1⟩ : M))
    (⟨b.val.toCLM,b.property.1⟩ : M) 1 (fun a => a.property.2) b.property.2
    (l := 𝓝 b) (fun ξ η => ?_) x (vacuum τ)
  · simp only [left_vacuum] at ht
    convert ht using 1
    rfl
  · have hc := ContinuousLinearMapWOT.continuous_inner_apply
      (continuous_subtype_val : Continuous (fun a : AlgebraBall M 1 => a.val)) ξ η
    have hh := (hc.tendsto b).star
    simp only [RCLike.star_def,inner_conj_symm] at hh
    exact hh

theorem separable_gns [TopologicalSpace.SeparableSpace H]
    (hnormal : BoundedWOTContinuous M τ) : TopologicalSpace.SeparableSpace τ.GNS := by
  classical
  let : SecondCountableTopology (AlgebraBall M 1) := secondCountable_algebraBall M zero_le_one
  let : Nonempty (AlgebraBall M 1) := ⟨⟨0,M.zero_mem,by simp⟩⟩
  obtain ⟨a,ha⟩ := TopologicalSpace.exists_dense_seq (AlgebraBall M 1)
  let v : ℕ → τ.GNS := fun n => algebraVector τ ⟨(a n).val.toCLM,(a n).property.1⟩
  let K : Submodule ℂ τ.GNS := Submodule.span ℂ (Set.range v)
  have hK : K.topologicalClosure=⊤ := by
    apply Submodule.topologicalClosure_eq_top_iff.mpr
    apply le_antisymm ?_ bot_le
    intro x hx
    have hv (n : ℕ) : inner ℂ x (v n)=0 := (K.mem_orthogonal' x).mp hx _
      (Submodule.subset_span (Set.mem_range_self n))
    have hball (b : AlgebraBall M 1) : inner ℂ x (algebraVector τ ⟨b.val.toCLM,b.property.1⟩)=0 := by
      exact ha.induction_on b (isClosed_eq (continuous_ball_coefficient M τ hnormal x) continuous_const) hv
    have hall (b : M) : inner ℂ x (algebraVector τ b)=0 := by
      by_cases hb : b=0
      · simp only [hb,map_zero,inner_zero_right]
      have hb' : (‖b‖ : ℂ)≠0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb)
      let c : M := (‖b‖ : ℂ)⁻¹ • b
      have hn : ‖c‖≤1 := by
        dsimp only [c]
        rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg b)]
        exact le_of_eq (inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb))
      have hc := hball ⟨ContinuousLinearMapWOT.ofCLM c,c.property,hn⟩
      have hbc : b=(‖b‖ : ℂ) • c := by
        dsimp only [c]
        rw [smul_smul,mul_inv_cancel₀ hb',one_smul]
      rw [hbc,map_smul,inner_smul_right,hc,mul_zero]
    have hx0 : x=0 := (algebraVector_dense τ).eq_of_inner_left ℂ
      (fun b => by simpa only [inner_zero_left] using hall b)
    simpa only [Submodule.mem_bot] using hx0
  have hs : TopologicalSpace.IsSeparable (K.topologicalClosure : Set τ.GNS) :=
    ((Set.countable_range v).isSeparable.span (R := ℂ)).closure
  rw [hK] at hs
  exact TopologicalSpace.isSeparable_univ_iff.mp hs

end Kadison.NormalGNS

end

end
end

end OAI

namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1

open scoped InnerProductSpace ComplexOrder
open OAI OAI.Kadison

noncomputable section

lemma gns_model {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] (M : VonNeumannAlgebra K) (τ : M →ₚ[ℂ] ℂ)
    (hτ : ∀ a b : M, τ (a * b) = τ (b * a))
    (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M, τ (star a * a) = 0 → a = 0) (hone : τ 1 = 1) :
    ∃ (L : Type) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L)
      (_ : CompleteSpace L) (_ : TopologicalSpace.SeparableSpace L)
      (N : StarSubalgebra ℂ (L →L[ℂ] L)) (Ω : L) (f : M →⋆ₐ[ℂ] (L →L[ℂ] L)),
      Function.Injective f ∧ f.range = N ∧ ‖Ω‖ = 1 ∧
      (∀ x ∈ N, ∀ y ∈ N, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) ∧
      Dense {ξ : L | ∃ x ∈ N, ξ = x Ω} ∧
      Set.centralizer (Set.centralizer (N : Set (L →L[ℂ] L))) = N := by
  let Ω := TracialGNS.vacuum τ
  let f := τ.gnsStarAlgHom
  have hvac (a : M) : f a Ω = TracialGNS.algebraVector τ a := TracialGNS.left_vacuum τ a
  have hΩ : Ω = TracialGNS.algebraVector τ 1 := by rw [← hvac, map_one]; rfl
  have hfi : Function.Injective f := by
    intro a b hab
    have hz : f (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hv : TracialGNS.algebraVector τ (a - b) = 0 := by
      rw [← hvac, hz, ContinuousLinearMap.zero_apply]
    have hi := TracialGNS.inner_algebraVector τ (a - b) (a - b)
    rw [hv, inner_zero_left] at hi
    exact sub_eq_zero.mp (hfaith _ hi.symm)
  refine ⟨τ.GNS, inferInstance, inferInstance, inferInstance,
    NormalGNS.separable_gns M τ hnormal, f.range, Ω, f, hfi, rfl, ?_, ?_, ?_, ?_⟩
  · exact TracialGNS.vacuum_norm τ hone
  · rintro x ⟨a, rfl⟩ y ⟨b, rfl⟩
    have key (c : M) : ⟪f c Ω, Ω⟫_ℂ = τ (star c) := by
      rw [hvac, hΩ, TracialGNS.inner_algebraVector, mul_one]
    change ⟪(f a * f b) Ω, Ω⟫_ℂ = ⟪(f b * f a) Ω, Ω⟫_ℂ
    rw [← map_mul, ← map_mul, key, key, star_mul, star_mul]
    exact hτ _ _
  · refine (TracialGNS.algebraVector_dense τ).mono ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨f a, ⟨a, rfl⟩, (hvac a).symm⟩
  · exact NormalGNS.range_bicommutant M τ hτ hnormal

def toVN {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (V : VonNeumannAlgebra K) (a : V.toStarSubalgebra) : V := ⟨a.1, a.2⟩

lemma toVN_scalar {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (V : VonNeumannAlgebra K) (c : ℂ) :
    toVN V (algebraMap ℂ V.toStarSubalgebra c) = c • (1 : V) := by
  apply Subtype.ext
  change algebraMap ℂ (K →L[ℂ] K) c = c • (1 : K →L[ℂ] K)
  exact Algebra.algebraMap_eq_smul_one c

def restrictHom {K L : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (V : VonNeumannAlgebra K) (f : V →⋆ₐ[ℂ] (L →L[ℂ] L)) :
    V.toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L) where
  toFun a := f (toVN V a)
  map_one' := by
    have h : toVN V 1 = 1 := Subtype.ext rfl
    rw [h, map_one]
  map_mul' a b := by
    have h : toVN V (a * b) = toVN V a * toVN V b := Subtype.ext rfl
    rw [h, map_mul]
  map_zero' := by
    have h : toVN V 0 = 0 := Subtype.ext rfl
    rw [h, map_zero]
  map_add' a b := by
    have h : toVN V (a + b) = toVN V a + toVN V b := Subtype.ext rfl
    rw [h, map_add]
  commutes' c := by
    rw [toVN_scalar, map_smul, map_one, Algebra.algebraMap_eq_smul_one]
  map_star' a := by
    have h : toVN V (star a) = star (toVN V a) := Subtype.ext rfl
    rw [h, map_star]

lemma restrictHom_injective {K L : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (V : VonNeumannAlgebra K) (f : V →⋆ₐ[ℂ] (L →L[ℂ] L)) (hf : Function.Injective f) :
    Function.Injective (restrictHom V f) := by
  intro a b hab
  have h : (⟨a.1, a.2⟩ : V) = ⟨b.1, b.2⟩ := hf hab
  exact Subtype.ext (congrArg (fun x : V => (x : K →L[ℂ] K)) h)

lemma restrictHom_range {K L : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (V : VonNeumannAlgebra K) (f : V →⋆ₐ[ℂ] (L →L[ℂ] L)) :
    (restrictHom V f).range = f.range := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a.1, a.2⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a.1, a.2⟩, rfl⟩

lemma exists_vonNeumann {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (M : StarSubalgebra ℂ (K →L[ℂ] K))
    (hc : Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M) :
    ∃ V : VonNeumannAlgebra K, V.toStarSubalgebra = M :=
  ⟨⟨M, hc⟩, rfl⟩

lemma no_minimal {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (V : VonNeumannAlgebra K)
    (hd : ¬ ∃ p ∈ V.toStarSubalgebra, IsStarProjection p ∧ p ≠ 0 ∧
      ∀ q ∈ V.toStarSubalgebra, IsStarProjection q → q * p = q → q = 0 ∨ q = p) :
    DiffuseProjection.HasNoMinimalProjections V := by
  intro p hp hps hp0
  by_contra hcon
  refine hd ⟨p, hp, hps, hp0, fun q hq hqs hqp => ?_⟩
  by_contra hne
  rw [not_or] at hne
  exact hcon ⟨q, hq, hqs, hne.1, hne.2, (hqs.le_iff_mul_eq_left hps).mpr hqp⟩

lemma model_sub {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] (V : VonNeumannAlgebra K) (τ : V →ₚ[ℂ] ℂ)
    (hτ : ∀ a b : V, τ (a * b) = τ (b * a))
    (hnormal : NormalGNS.BoundedWOTContinuous V τ)
    (hfaith : ∀ a : V, τ (star a * a) = 0 → a = 0) (hone : τ 1 = 1) :
    ∃ (L : Type) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L)
      (_ : CompleteSpace L) (_ : TopologicalSpace.SeparableSpace L)
      (N : StarSubalgebra ℂ (L →L[ℂ] L)) (Ω : L) (_ρ : V.toStarSubalgebra ≃⋆ₐ[ℂ] N),
      ‖Ω‖ = 1 ∧
      (∀ x ∈ N, ∀ y ∈ N, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) ∧
      Dense {ξ : L | ∃ x ∈ N, ξ = x Ω} ∧
      Set.centralizer (Set.centralizer (N : Set (L →L[ℂ] L))) = N := by
  obtain ⟨L, i1, i2, i3, i4, N, Ω, f, hfi, hr, hΩ, htr, hdense, hN⟩ :=
    gns_model V τ hτ hnormal hfaith hone
  have hr' : (restrictHom V f).range = N := (restrictHom_range V f).trans hr
  subst hr'
  exact ⟨L, i1, i2, i3, i4, _, Ω,
    StarAlgEquiv.ofInjective (restrictHom V f) (restrictHom_injective V f hfi),
    hΩ, htr, hdense, hN⟩

end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro K _ _ _ _ _ M hM
  obtain ⟨hc, hfac, hd, hfin⟩ := hM
  obtain ⟨V, rfl⟩ :=
    OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1.exists_vonNeumann M hc
  obtain ⟨τ, ht, hn, hf, h1⟩ :=
    OAI.Kadison.OrbitStateHull.exists_faithful_normal_trace V hfac
      (OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1.no_minimal V hd) hfin
  exact OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1.model_sub V τ ht hn hf h1
