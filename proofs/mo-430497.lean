import OMAStatements.S_mo_430497
import Mathlib.LinearAlgebra.CliffordAlgebra.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.QuadraticForm.Dual
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.Data.Matrix.Composition
import Mathlib.Algebra.Azumaya.Matrix
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Ring.Aut
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Frobenius
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.CharP.Defs
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Polynomial.Morse
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.ReduceModChar
import Mathlib.NumberTheory.NumberField.FinitePlaces
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Norm.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Even
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic.Group
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
-- Credit: @chaselario

-- BaseMatrixIso
section
namespace MO430497.BaseMatrixIso
open Matrix TensorProduct CliffordAlgebra
open scoped TensorProduct
variable {F D i:Type*} [Field F] [CharZero F] [Field D] [Algebra F D] [CharZero D] [Fintype i] [DecidableEq i]
theorem natural (M:Matrix i i F) (v:i→F): (M.map (algebraMap F D)).toQuadraticForm' (algebraMap F D ∘ v)=algebraMap F D (M.toQuadraticForm' v):=by
  change Matrix.toLinearMap₂' D _ _ _=algebraMap F D (Matrix.toLinearMap₂' F M v v)
  simp only [Matrix.toLinearMap₂'_apply,Matrix.map_apply,Function.comp_apply,smul_eq_mul,map_sum,map_mul]
noncomputable def iso (M:Matrix i i F) [Invertible (2:F)]:
    (M.toQuadraticForm'.baseChange D).IsometryEquiv (M.map (algebraMap F D)).toQuadraticForm':=by
  let C:=piScalarRight F D D i
  have eq:(M.map (algebraMap F D)).toQuadraticForm'.comp C.toLinearMap=M.toQuadraticForm'.baseChange D:=by
    apply baseChange_ext
    intro v
    change (M.map (algebraMap F D)).toQuadraticForm' (C (1 ⊗ₜ[F] v))=_
    rw [QuadraticForm.baseChange_tmul]
    have ee:C (1 ⊗ₜ[F] v)=algebraMap F D ∘ v:=by
      funext j;change (piScalarRight F D D i _ j)=_;rw [piScalarRight_apply,piScalarRightHom_tmul];simp [Algebra.smul_def]
    rw [ee,natural];simp [Algebra.smul_def]
  exact ⟨C,fun x=>DFunLike.congr_fun eq x⟩
noncomputable def fromTensor (M:Matrix i i F) [Invertible (2:F)]:
    (D⊗[F]CliffordAlgebra M.toQuadraticForm')≃ₐ[D]CliffordAlgebra (M.map (algebraMap F D)).toQuadraticForm':=
  (equivBaseChange D M.toQuadraticForm').symm.trans (equivOfIsometry (iso (D:=D) M))
theorem onPoint (M:Matrix i i F) [Invertible (2:F)] (t:D) (v:i→F):
    fromTensor M (t⊗ₜ[F]ι M.toQuadraticForm' v)=ι _ (fun j=>v j • t):=by
  change equivOfIsometry (iso (D:=D) M) (ofBaseChange D _ (t⊗ₜ[F]ι _ v))=_
  rw [ofBaseChange_tmul_ι,equivOfIsometry_apply,map_apply_ι]
  rfl
end MO430497.BaseMatrixIso
end

-- TensorQuadraticFrame
section
namespace MO430497
open TensorProduct CliffordAlgebra
open scoped TensorProduct
variable {F D V W V' W':Type*} [Field F] [Field D] [Algebra F D]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module D W]
  [AddCommGroup V'] [Module F V'] [AddCommGroup W'] [Module D W']
structure TensorQuadraticFrame (Q:QuadraticForm F V) (R:QuadraticForm D W) where
  e:(D⊗[F]V)≃ₗ[D]W
  f:V→W
  eq:∀ x,e (1⊗ₜ[F]x)=f x
  form:∀ x,R (f x)=algebraMap F D (Q x)
namespace TensorQuadraticFrame
variable {Q:QuadraticForm F V} {R:QuadraticForm D W} {Q':QuadraticForm F V'} {R':QuadraticForm D W'}
def prod (X:TensorQuadraticFrame Q R) (Y:TensorQuadraticFrame Q' R'):TensorQuadraticFrame (Q.prod Q') (R.prod R') where
  e:=(TensorProduct.prodRight F D D V V').trans (X.e.prodCongr Y.e)
  f x:=(X.f x.1,Y.f x.2)
  eq x:=by simp [X.eq,Y.eq]
  form x:=by change R (X.f x.1)+R' (Y.f x.2)=_;rw [X.form,Y.form];exact (map_add _ _ _).symm
def neg (X:TensorQuadraticFrame Q R):TensorQuadraticFrame (-Q) (-R) where
  __:=X
  form x:=by change -(R (X.f x))=_;rw [X.form];exact (map_neg _ _).symm
variable [Invertible (2:F)]
noncomputable def iso (X:TensorQuadraticFrame Q R):(Q.baseChange D).IsometryEquiv R:=by
  have eq:R.comp X.e.toLinearMap=Q.baseChange D:=by
    apply baseChange_ext;intro x
    change R (X.e (1⊗ₜ[F]x))=_
    rw [X.eq,X.form,QuadraticForm.baseChange_tmul];simp [Algebra.smul_def]
  exact ⟨X.e,fun x=>DFunLike.congr_fun eq x⟩
noncomputable def coeff (X:TensorQuadraticFrame Q R):(D⊗[F]CliffordAlgebra Q)≃ₐ[D]CliffordAlgebra R:=
  (equivBaseChange D Q).symm.trans (equivOfIsometry X.iso)
theorem coeff_one (X:TensorQuadraticFrame Q R) (x:V):X.coeff ((1:D)⊗ₜ[F]ι Q x)=ι R (X.f x):=by
  change equivOfIsometry X.iso (ofBaseChange D _ ((1:D)⊗ₜ[F]ι Q x))=_
  rw [ofBaseChange_tmul_ι,equivOfIsometry_apply,map_apply_ι]
  change ι R (X.e (1⊗ₜ[F]x))=_
  rw [X.eq]
end TensorQuadraticFrame
end MO430497
end

-- GradedCliffordTwist
section
namespace MO430497.GradedCliffordTwist
open CliffordAlgebra
variable {F:Type*} [Field F] [CharZero F]
variable {A:Type*} [Ring A] [Algebra F A]
def twist (c:F) (s:A) : A := ((1+c)/2) • (1:A) + ((1-c)/2) • s
theorem pair (c:F) (s x y:A) (hs:s*s=1) (hx:x*s=-(s*x)):
    (twist c s*x)*(twist c s*y)=c • (x*y):=by
  have hx' : (s*x)*s=-x:=by rw [mul_assoc,hx,mul_neg,←mul_assoc,hs,one_mul]
  simp only [twist,add_mul,mul_add,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,
    mul_one,one_mul,←mul_assoc,hs,hx,hx',smul_neg,neg_mul]
  module
theorem inverse (b c:F) (s:A) (hs:s*s=1):
    twist b s*twist c s=twist (b*c) s:=by
  simp only [twist,add_mul,mul_add,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,
    mul_one,one_mul,hs]
  module
@[simp] theorem one (s:A): twist (1:F) s=1:=by simp [twist]
variable {V:Type*} [AddCommGroup V] [Module F V]
end MO430497.GradedCliffordTwist
end

-- CliffordDiscFour
section
namespace MO430497.CliffordDiscFour
open CliffordAlgebra
variable {F:Type*} [Field F] [CharZero F]
abbrev V (F:Type*) := Fin 4 → F
abbrev Form (w:V F) := QuadraticMap.weightedSumSquares F w
abbrev E (i:Fin 4) : V F := Pi.single i 1
def v (w:V F) (i:Fin 4):CliffordAlgebra (Form w) := ι _ (E i)
private theorem unit_diag (w:V F) (i:Fin 4): Form w (E i)=w i:=by
  simp [E,QuadraticMap.weightedSumSquares_apply,Pi.single_apply]
theorem anti (w:V F) {i j:Fin 4} (h:i≠j):v w i*v w j=-(v w j*v w i):=by
  apply ι_mul_ι_comm_of_isOrtho
  change Form w (E i+E j)=Form w (E i)+Form w (E j)
  simp only [QuadraticMap.weightedSumSquares_apply,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hi:k=i <;> by_cases hj:k=j <;> simp_all [E,Pi.single_apply]
theorem square (w:V F) (i:Fin 4): v w i*v w i=algebraMap F _ (w i):=by change ι _ (E i)*ι _ (E i)=_; rw [ι_sq_scalar,unit_diag]
def prod4 (w:V F):CliffordAlgebra (Form w) := (v w 0*v w 1)*(v w 2*v w 3)
def vol (w:V F) (t:F): CliffordAlgebra (Form w) := t⁻¹ • prod4 w
private def sign (i j:Fin 4): F:=if i=j then 1 else -1
private theorem signComm (w:V F) (i j:Fin 4):v w i*v w j=(sign i j:F) • (v w j*v w i):=by
  by_cases h:i=j
  · subst j;simp [sign]
  · simpa [sign,h] using anti w h
private theorem comp {A:Type*} [Ring A] [Algebra F A] (a b:F) {x y z:A}
    (h:x*y=a • (y*x)) (k:x*z=b • (z*x)):x*(y*z)=(a*b) • ((y*z)*x):=by
  rw [←mul_assoc,h,Algebra.smul_mul_assoc,mul_assoc,k,Algebra.mul_smul_comm,←mul_smul,mul_assoc]
theorem v_anti_prod (w:V F) (i:Fin 4):v w i*prod4 w=-(prod4 w*v w i):=by
  have H:=comp _ _ (comp _ _ (signComm w i 0) (signComm w i 1)) (comp _ _ (signComm w i 2) (signComm w i 3))
  fin_cases i <;> simpa [sign,prod4] using H
theorem anti_vol (w:V F) (t:F) (x:V F):ι (Form w) x*vol w t=-(vol w t*ι (Form w) x):=by
  have hx:x=∑i:Fin 4,x i • E i:=by ext j;simp [E,Pi.single_apply,Finset.sum_apply]
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  simp only [map_sum,map_smul,Finset.sum_mul,Finset.mul_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (x i • v w i)*(t⁻¹ • prod4 w)=-((t⁻¹ • prod4 w)*(x i • v w i))
  rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,v_anti_prod,smul_neg,smul_neg,
    Algebra.mul_smul_comm,Algebra.smul_mul_assoc]
theorem pair_sq {A:Type*} [Ring A] (x y:A) (h:y*x=-(x*y)):(x*y)*(x*y)=-((x*x)*(y*y)):=by
  rw [mul_assoc x y,←mul_assoc y x,h,neg_mul,mul_neg];simp [mul_assoc]
private theorem commutePairs (w:V F): (v w 2*v w 3)*(v w 0*v w 1)=(v w 0*v w 1)*(v w 2*v w 3):=by
  have h (i:Fin 4) (h0:i≠0) (h1:i≠1):v w i*(v w 0*v w 1)=(v w 0*v w 1)*v w i:=by
    simpa [sign,h0,h1] using comp _ _ (signComm w i 0) (signComm w i 1)
  rw [mul_assoc,h 3 (by decide) (by decide),←mul_assoc,h 2 (by decide) (by decide),mul_assoc]
theorem raw_sq (w:V F):prod4 w*prod4 w=algebraMap F _ ((w 0*w 1)*(w 2*w 3)):=by
  let a:=v w 0*v w 1
  let b:=v w 2*v w 3
  change (a*b)*(a*b)=_
  rw [mul_assoc a b,←mul_assoc b a,show b*a=a*b from commutePairs w,mul_assoc a b,←mul_assoc a a]
  dsimp [a,b];rw [pair_sq _ _ (anti _ (by decide)),pair_sq _ _ (anti _ (by decide))]
  simp only [square,neg_mul,mul_neg,neg_neg,map_mul]
theorem vol_sq (w:V F) (t:F) (hn:t≠0) (ht:t^2=(w 0*w 1)*(w 2*w 3)):vol w t*vol w t=1:=by
  have P:=raw_sq w
  rw [vol,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,P,←ht,Algebra.smul_def,Algebra.smul_def,←map_mul,←map_mul]
  field_simp <;> simp
@[simp] theorem even_vol (w:V F) (t:F):CliffordAlgebra.involute (vol w t)=vol w t:=by simp [vol,prod4,v]
end MO430497.CliffordDiscFour
end

-- FanoCartanSpin
section
namespace MO430497.FanoCartanSpin
open CliffordDiscFour
variable {F:Type*} [Field F] [CharZero F]
def w (l:F):V F:= ![2*l,2*l,2*l,4*l]
private abbrev C (l:F):=CliffordAlgebra (Form (w l))
private abbrev a (l:F):C l:=v (w l) 0
private abbrev b (l:F):C l:=v (w l) 1
private abbrev c (l:F):C l:=v (w l) 2
private abbrev t (l:F):C l:=v (w l) 3
private abbrev d (l:F):C l:=(2:F)⁻¹ • (t l+b l-a l)
def first (l:F):C l:=(2*l)⁻¹ • (a l*b l)
def second (l:F):C l:=(2*l)⁻¹ • (c l*d l)
private abbrev nd (l:F):C l:=(a l+b l)*c l
private theorem sq (l:F) (i:Fin 4):v (w l) i*v (w l) i=w l i • 1:=by rw [square,Algebra.smul_def,mul_one]
private theorem norm (l:F):nd l*nd l=(-8*l^2) • (1:C l):=by
  have hc : c l*(a l+b l)=-((a l+b l)*c l):=by
    rw [mul_add,add_mul,anti _ (by decide : (2:Fin 4)≠0),anti _ (by decide : (2:Fin 4)≠1),neg_add]
  have hab:(a l+b l)*(a l+b l)=(4*l) • (1:C l):=by
    rw [add_mul,mul_add,mul_add,anti _ (by decide : (1:Fin 4)≠0),sq,sq]
    simp only [show w l 0=2*l from rfl,show w l 1=2*l from rfl];module
  change ((a l+b l)*c l)*((a l+b l)*c l)=_
  rw [pair_sq _ _ hc,hab,sq,Algebra.smul_mul_assoc,one_mul,smul_smul]
  change -((4*l*(2*l)) • (1:C l))=(-8*l^2) • (1:C l);module
private theorem volcomm (l:F):Commute (prod4 (w l)) (nd l):=by
  have h:c l*prod4 (w l)=-(prod4 (w l)*c l):=v_anti_prod _ _
  have h':(a l+b l)*prod4 (w l)=-(prod4 (w l)*(a l+b l)):=by
    rw [add_mul,mul_add,v_anti_prod,v_anti_prod,neg_add]
  show prod4 (w l)*((a l+b l)*c l) = ((a l+b l)*c l)*prod4 (w l)
  rw [mul_assoc (a l+b l),h,mul_neg,←mul_assoc (a l+b l),h',neg_mul,neg_neg,mul_assoc]
private theorem rawprod (l:F):(a l*b l)*(c l*d l)=((2:F)⁻¹ • prod4 (w l))-l • nd l:=by
  have h1:(a l*b l)*(c l*b l)=-((2*l) • (a l*c l)):=by
    rw [anti _ (by decide : (2:Fin 4)≠1),mul_neg,←mul_assoc _ (b l),mul_assoc (a l) (b l) (b l),sq,
      Algebra.mul_smul_comm,mul_one,Algebra.smul_mul_assoc];rfl
  have h2:(a l*b l)*(c l*a l)=(2*l) • (b l*c l):=by
    rw [anti _ (by decide : (2:Fin 4)≠0),mul_neg,←mul_assoc _ (a l),mul_assoc (a l) (b l) (a l),
      anti _ (by decide : (1:Fin 4)≠0),mul_neg,←mul_assoc (a l),sq,Algebra.smul_mul_assoc,one_mul,
      neg_mul,neg_neg,Algebra.smul_mul_assoc];rfl
  simp only [d,Algebra.mul_smul_comm,mul_sub,mul_add,h1,h2,prod4,nd,add_mul]
  module
private theorem prod_form (l:F):(first l)*(second l)=((2*l)⁻¹*(2*l)⁻¹) • (((2:F)⁻¹ • prod4 (w l))-l • nd l):=by
  unfold first second;rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,rawprod]
private theorem fourth_aux {A:Type*} [Ring A] [Algebra F A] (x y:A) (u:F)
    (hxy:Commute x y) (hx:x*x=u • (1:A)) (hy:y*y=(-u) • (1:A)):
    (x-y)^4=(-4*u^2) • (1:A):=by
  have h:(x-y)^2=(-2:F) • (x*y):=by
    rw [pow_two,sub_mul,mul_sub,mul_sub,hx,hy,←hxy.eq];module
  rw [show 4=2*2 by decide,pow_mul,h,pow_two,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,
    mul_assoc x y,←mul_assoc y x,←hxy.eq,mul_assoc x y,←mul_assoc x x,hx,hy,Algebra.smul_mul_assoc,
    one_mul,smul_smul,smul_smul];module
theorem actual_r8 (l:F) (hl:l≠0):((first l)*(second l))^4= -1:=by
  let u:= (2:F)⁻¹ • prod4 (w l)
  let v:=l • nd l
  have h:Commute u v := by
    show u*v=v*u
    simp only [u,v,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,(volcomm l).eq];rw [mul_comm (2:F)⁻¹]
  have hu:u*u=(8*l^4) • (1:C l):=by
    simp only [u,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,raw_sq]
    change ((2:F)⁻¹*(2:F)⁻¹) • algebraMap F (C l) ((2*l*(2*l))*(2*l*(4*l)))=(8*l^4) • (1:C l)
    rw [←Algebra.algebraMap_eq_smul_one,Algebra.smul_def,←map_mul]
    congr 1;ring
  have hv:v*v=(-(8*l^4)) • (1:C l):=by
    simp only [v,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,norm];module
  rw [prod_form,smul_pow,show ((2:F)⁻¹ • prod4 (w l)-l • nd l)^4=(-4*(8*l^4)^2) • (1:C l) from fourth_aux u v _ h hu hv,smul_smul]
  have hc:((2*l)⁻¹*(2*l)⁻¹)^4*(-4*(8*l^4)^2)=-1:=by field_simp;ring
  rw [hc];simp
theorem actual_rs2 (l:F) (hl:l≠0):(first l)^2= -1:=by
  rw [first,smul_pow,pow_two (a l*b l),pair_sq _ _ (anti _ (by decide : (1:Fin 4)≠0)),sq,sq,
    Algebra.smul_mul_assoc,one_mul,smul_neg,smul_smul,smul_smul]
  change -(((2*l)⁻¹^2*(2*l)*(2*l)) • (1:C l))= -1
  have h: (2*l)⁻¹^2*(2*l)*(2*l)=1:=by field_simp
  rw [h,one_smul]
end MO430497.FanoCartanSpin
end

-- FanoSpinAug
section
namespace MO430497.FanoSpinAug
open CliffordAlgebra CliffordDiscFour
variable {F:Type*} [Field F] [CharZero F]
private abbrev w (l:F):Fin 4→F:= FanoCartanSpin.w l
def sumMap : (Fin 7→F) →ₗ[F] F := ∑ i:Fin 7,LinearMap.proj i
private theorem sum_eq (x:Fin 7→F):sumMap x=∑ i,x i:=by simp [sumMap,LinearMap.sum_apply]
def Aug (F:Type*) [Field F] := LinearMap.ker (sumMap (F:=F))
def bigQ (l:F) := (QuadraticMap.weightedSumSquares F (fun _:Fin 7=>l)).comp (Aug F).subtype
private def embed : (Fin 4→F) →ₗ[F] (Fin 7→F) where
  toFun x:= ![x 2,x 0+x 3,-x 0+x 3,x 1-x 3,-x 1-x 3,0,-x 2]
  map_add' x y:=by ext i; fin_cases i <;> simp <;> ring
  map_smul' t x:=by ext i;fin_cases i <;> simp <;> ring
private theorem e_sum (x:Fin 4→F):embed x∈Aug F:=by
  change sumMap (embed x)=0;rw [sum_eq];simp [embed,Fin.sum_univ_succ];ring
private def iso (l:F): Form (w l) →qᵢ bigQ l where
  toLinearMap:=embed.codRestrict _ e_sum
  map_app' x:=by change (∑i:Fin 7,l*(embed x i*embed x i))= _;simp [w,FanoCartanSpin.w,embed,Fin.sum_univ_succ];ring
private theorem iso_apply (l:F) (x:Fin 4→F):(iso l x:Fin 7→F)=embed x:=rfl
def ex (i j:Fin 7) : Aug F := ⟨Pi.single i 1-Pi.single j 1,by
  change sumMap _=0; rw [sum_eq];simp [Pi.single_apply,Finset.sum_sub_distrib]⟩
def p (l:F):CliffordAlgebra (bigQ l):=(2*l)⁻¹ • (ι _ (ex 1 2)*ι _ (ex 3 4))
def q (l:F):CliffordAlgebra (bigQ l):=(2*l)⁻¹ • (ι _ (ex 0 6)*ι _ (ex 2 4))
private theorem f1 (l:F):CliffordAlgebra.map (iso l) (FanoCartanSpin.first l)=p l:=by
  unfold FanoCartanSpin.first p
  simp only [map_smul,map_mul,v,map_apply_ι]
  congr 2 <;> congr 1 <;> apply Subtype.ext <;> ext i <;> fin_cases i <;> norm_num [iso_apply,embed,E,ex,Pi.single_apply,Fin.ext_iff,Submodule.coe_smul,Submodule.coe_add,Submodule.coe_sub]
private theorem f2 (l:F):CliffordAlgebra.map (iso l) (FanoCartanSpin.second l)=q l:=by
  unfold FanoCartanSpin.second q
  simp only [map_smul,map_mul,v,map_apply_ι,map_add,map_sub]
  congr 2
  · congr 1;apply Subtype.ext;ext i;fin_cases i <;> norm_num [iso_apply,embed,E,ex,Pi.single_apply,Fin.ext_iff,Submodule.coe_smul,Submodule.coe_add,Submodule.coe_sub]
  · rw [←map_add,←map_sub,←map_smul]
    congr 1;apply Subtype.ext;ext i;fin_cases i <;> norm_num [iso_apply,embed,E,ex,Pi.single_apply,Fin.ext_iff,Submodule.coe_smul,Submodule.coe_add,Submodule.coe_sub]
theorem rel (l:F) (hl:l≠0):p l ^ 2= -1 ∧ (p l*q l)^4= -1:=by
  constructor
  · exact (by simpa only [map_pow,map_neg,map_one,f1] using congrArg (CliffordAlgebra.map (iso l)) (FanoCartanSpin.actual_rs2 l hl))
  · exact (by simpa only [map_pow,map_mul,map_neg,map_one,f1,f2] using congrArg (CliffordAlgebra.map (iso l)) (FanoCartanSpin.actual_r8 l hl))
end MO430497.FanoSpinAug
end

-- FanoNormPublic
section
namespace MO430497.FanoNormPublic
abbrev I:=Fin 7
variable {R:Type*} [CommRing R]
def add7 (x:I→R):R:=x 0+x 1+x 2+x 3+x 4+x 5+x 6
def dot7 (x y:I→R):R:=x 0*y 0+x 1*y 1+x 2*y 2+x 3*y 3+x 4*y 4+x 5*y 5+x 6*y 6
def N (x:I→R):I→R
  | 0 => x 1+x 3+x 5
  | 1 => x 0+x 3+x 4
  | 2 => x 2+x 3+x 6
  | 3 => x 0+x 1+x 2
  | 4 => x 1+x 4+x 6
  | 5 => x 0+x 5+x 6
  | 6 => x 2+x 4+x 5
theorem N2 (x:I→R) (i:I): N (N x) i=2*x i+add7 x:=by
  fin_cases i <;> simp [N,add7] <;> ring
theorem trace (x:I→R):add7 (N x)=3*add7 x:=by simp [N,add7];ring
theorem form (x y:I→R): dot7 (N x) (N y)=2*dot7 x y+add7 x*add7 y:=by simp [N,dot7,add7];ring
section
variable {E:Type*} [Field E] [CharZero E] (σ:E≃+*E) (scal:E)
def ϕ (x:I→E) (i:I):E:=N (fun j=>σ (x j)) i/scal
theorem Nsemi (x:I→E) (i:I):N (fun j=>σ (ϕ σ scal x j)) i=σ (N (N (fun j=>σ (x j))) i)/σ scal:=by
  fin_cases i <;> simp [N,ϕ,map_add,map_div₀] <;> ring
theorem invariance (x:I→E) (hx:add7 x=0) :add7 (ϕ σ scal x)=0:=by
  change add7 (fun i=> N (fun j=>σ (x j)) i/scal)=0
  calc
    _ =add7 (N (fun j=>σ (x j)))/scal :=by simp [add7];ring
    _ =0:=by rw [trace];have h:add7 (fun j=>σ (x j))=0:=by simpa [add7] using congrArg σ hx
             rw [h,mul_zero,zero_div]
theorem invol (sc:∀ t,σ (σ t)=t) (hn:scal*σ scal=2) (x:I→E) (hx:add7 x=0) (i:I): ϕ σ scal (ϕ σ scal x) i=x i:=by
  have h:add7 (fun j=>σ (x j))=0:=by simpa [add7] using congrArg σ hx
  have hscale:scal≠0:=by rintro rfl;simpa using hn
  change N (fun j=>σ (ϕ σ scal x j)) i/scal=x i
  rw [Nsemi,N2,h,add_zero,map_mul,map_ofNat,sc,div_div,mul_comm (σ scal),hn];ring
theorem form_covariant (hn:scal*σ scal=2) (x y:I→E) (hx:add7 x=0):
    scal*dot7 (ϕ σ scal x) (ϕ σ scal y)=σ (scal*dot7 x y):=by
  have h:add7 (fun j=>σ (x j))=0:=by simpa [add7] using congrArg σ hx
  have hl:scal≠0:=by rintro rfl;simpa using hn
  have he:dot7 (ϕ σ scal x) (ϕ σ scal y)=dot7 (N (fun j=>σ (x j))) (N (fun j=>σ (y j)))/scal^2:=by simp [dot7,ϕ];ring
  rw [he,form,h,zero_mul,add_zero]
  have hh:dot7 (fun j=>σ (x j)) (fun j=>σ (y j))=σ (dot7 x y):=by simp [dot7]
  rw [hh,map_mul,←hn];field_simp [hl] <;> ring
end
end MO430497.FanoNormPublic
end

-- SemiClifford
section
namespace MO430497.SemiClifford
open CliffordAlgebra
variable {F:Type*} [Field F] {V:Type*} [AddCommGroup V] [Module F V]
variable {A:Type*} [Ring A] [Algebra F A]
private abbrev alg (σ:F→+*F) : Algebra F A:=
  ((algebraMap F A).comp σ).toAlgebra' (fun r a=>Algebra.commutes (σ r) a)
noncomputable def lift (Q:QuadraticForm F V) (σ:F→+*F) (f:V→A)
    (ha : ∀ x y,f (x+y)= f x+f y) (hs:∀ t x,f (t • x)=σ t • f x)
    (hq: ∀ x,f x*f x=algebraMap F A (σ (Q x))):CliffordAlgebra Q →+* A:=by
  have hs' : ∀ t x, f (t • x) = algebraMap F A (σ t) * f x := fun t x => (hs t x).trans (Algebra.smul_def ..)
  letI : Algebra F A:=alg σ
  let g:V→ₗ[F] A:={toFun:=f,map_add':=ha,map_smul':=hs'}
  exact (CliffordAlgebra.lift Q ⟨g,hq⟩).toRingHom
@[simp] theorem onGenerator (Q:QuadraticForm F V) (σ:F→+*F) (f:V→A) (ha hs hq) (x:V):
    lift Q σ f ha hs hq (ι _ x)=f x:=by
  letI : Algebra F A := alg σ
  unfold lift
  exact CliffordAlgebra.lift_ι_apply _ _ _
@[simp] theorem onScalar (Q:QuadraticForm F V) (σ:F→+*F) (f:V→A) (ha hs hq) (t:F):
    lift Q σ f ha hs hq (algebraMap F _ t)=algebraMap F A (σ t):=by
  letI : Algebra F A := alg σ
  unfold lift
  exact AlgHom.commutes _ _
theorem unique (Q:QuadraticForm F V) {g h:CliffordAlgebra Q→+*A}
    (h₀:∀ t:F,g (algebraMap F _ t)=h (algebraMap F _ t))
    (hi:∀ x:V,g (ι Q x)=h (ι Q x)):g=h:=by
  ext1 m
  induction m using CliffordAlgebra.induction with
  | algebraMap t =>exact h₀ t
  | ι x =>exact hi x
  | add x y hx hy =>simp [hx,hy]
  | mul x y hx hy =>simp [hx,hy]
end MO430497.SemiClifford
end

-- FanoPolarSpin
section
namespace MO430497.FanoPolarSpin
open CliffordAlgebra FanoSpinAug FanoNormPublic
variable {F:Type*} [Field F] [CharZero F]
theorem sumzero (x:Aug F):add7 (x:Fin 7→F)=0:=by
  have h:=x.property
  change sumMap (x:Fin 7→F)=0 at h
  simpa [add7,sumMap,LinearMap.sum_apply,Fin.sum_univ_succ,add_assoc] using h
def pol (σ:F≃+*F) (l:F) (x:Aug F):Aug F:=⟨ϕ σ l x,by
  change sumMap _=0
  simpa [add7,sumMap,LinearMap.sum_apply,Fin.sum_univ_succ,add_assoc] using invariance σ l _ (sumzero x)⟩
theorem pol_add (σ:F≃+*F) (l:F) (x y:Aug F):pol σ l (x+y)=pol σ l x+pol σ l y:=by
  apply Subtype.ext;ext i;fin_cases i <;> simp [pol,ϕ,N,add_div] <;> ring
theorem pol_smul (σ:F≃+*F) (l t:F) (x:Aug F):pol σ l (t•x)=σ t • pol σ l x:=by
  apply Subtype.ext;ext i;fin_cases i <;> simp [pol,ϕ,N] <;> ring
theorem big_eq (l:F) (x:Aug F) : bigQ l x=l*dot7 x x:=by
  change (∑ i:Fin 7,l*((x:Fin 7→F) i * (x:Fin 7→F) i))=_
  simp [Fin.sum_univ_succ,dot7];ring
theorem pol_cov (σ:F≃+*F) (l:F) (hl:l*σ l=2) (x:Aug F):bigQ l (pol σ l x)=σ (bigQ l x):=by
  rw [big_eq,big_eq];exact form_covariant σ l hl _ _ (sumzero x)
noncomputable def alpha (σ:F≃+*F) (l:F) (hl:l*σ l=2):CliffordAlgebra (bigQ l)→+*CliffordAlgebra (bigQ l):=
  SemiClifford.lift _ σ.toRingHom (fun x=>ι _ (pol σ l x))
    (fun x y=>by rw [pol_add,map_add]) (fun t x=>by rw [pol_smul,map_smul];rfl)
    (fun x=>by rw [ι_sq_scalar,pol_cov σ l hl];rfl)
private theorem alpha_smul (σ:F≃+*F) (l:F) (hl:l*σ l=2) (t:F) (x:CliffordAlgebra (bigQ l)):
    alpha σ l hl (t•x)=σ t • alpha σ l hl x:=by
  rw [Algebra.smul_def,Algebra.smul_def,map_mul];congr 1;exact SemiClifford.onScalar .. 
private abbrev exa :Aug F:=ex 1 2
private abbrev exb :Aug F:=ex 3 4
private abbrev exc :Aug F:=ex 0 6
private abbrev exd :Aug F:=ex 2 4
private theorem map_a (σ:F≃+*F) (l:F):pol σ l exa=l⁻¹•(exc-exd):=by
  apply Subtype.ext;ext i;fin_cases i <;> norm_num [pol,ϕ,N,exa,exb,exc,exd,ex,Pi.single_apply,Fin.ext_iff,div_eq_mul_inv]
private theorem map_b (σ:F≃+*F) (l:F):pol σ l exb=l⁻¹•(exc+exd):=by
  apply Subtype.ext;ext i;fin_cases i <;> norm_num [pol,ϕ,N,exa,exb,exc,exd,ex,Pi.single_apply,Fin.ext_iff,div_eq_mul_inv]
private theorem map_c (σ:F≃+*F) (l:F):pol σ l exc=l⁻¹•(exa+exb):=by
  apply Subtype.ext;ext i;fin_cases i <;> norm_num [pol,ϕ,N,exa,exb,exc,exd,ex,Pi.single_apply,Fin.ext_iff,div_eq_mul_inv]
private theorem map_d (σ:F≃+*F) (l:F):pol σ l exd=l⁻¹•(exb-exa):=by
  apply Subtype.ext;ext i;fin_cases i <;> norm_num [pol,ϕ,N,exa,exb,exc,exd,ex,Pi.single_apply,Fin.ext_iff,div_eq_mul_inv]
private theorem twist_pair (l:F) {u v:Aug F} (hq:bigQ l u=bigQ l v) (ho:(bigQ l).IsOrtho v u) :
    (ι (bigQ l) u-ι _ v)*(ι _ u+ι _ v)=(2:F) • (ι _ u*ι _ v) ∧
    (ι (bigQ l) u+ι _ v)*(ι _ v-ι _ u)=(2:F) • (ι _ u*ι _ v):=by
  have hf:=ι_mul_ι_comm_of_isOrtho ho
  constructor <;> simp only [sub_mul,add_mul,mul_sub,mul_add,ι_sq_scalar,hq,hf,two_smul] <;> abel
private theorem norm_coeff (σ:F≃+*F) (l:F) (hl:l*σ l=2):
    (σ ((2*l)⁻¹)*(l⁻¹*l⁻¹))*2=(2*l)⁻¹:=by
  have h1:l≠0:=by rintro rfl;norm_num at hl
  have h2:σ l=2/l:=(eq_div_iff h1).2 (by simpa [mul_comm] using hl)
  rw [map_inv₀,map_mul,map_ofNat,h2];field_simp <;> ring
theorem bitgen (σ:F≃+*F) (l:F) (hl:l*σ l=2) (x:Aug F):
    alpha σ l hl (ι _ x)=ι _ (pol σ l x):=SemiClifford.onGenerator .. 
theorem transports (σ:F≃+*F) (l:F) (hl:l*σ l=2):
    alpha σ l hl (p l)=q l ∧ alpha σ l hl (q l)=p l:=by
  have hcd : bigQ l (exc:Aug F)=bigQ l exd ∧ (bigQ l).IsOrtho exd exc:=by
    constructor <;> simp [QuadraticMap.IsOrtho,big_eq,dot7,exc,exd,ex,Pi.single_apply,Fin.ext_iff] <;> ring
  have hab : bigQ l (exa:Aug F)=bigQ l exb ∧ (bigQ l).IsOrtho exb exa:=by
    constructor <;> simp [QuadraticMap.IsOrtho,big_eq,dot7,exa,exb,ex,Pi.single_apply,Fin.ext_iff] <;> ring
  constructor
  · change alpha σ l hl ((2*l)⁻¹ • (ι _ exa * ι _ exb))=(2*l)⁻¹ • (ι _ exc*ι _ exd)
    rw [alpha_smul,map_mul,bitgen,bitgen,map_a,map_b,map_smul,map_smul,map_sub,map_add,
      Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,smul_smul,(twist_pair _ hcd.1 hcd.2).1,smul_smul]
    congr 1
    convert norm_coeff σ l hl using 1 <;> ring
  · change alpha σ l hl ((2*l)⁻¹ • (ι _ exc * ι _ exd))=(2*l)⁻¹ • (ι _ exa*ι _ exb)
    rw [alpha_smul,map_mul,bitgen,bitgen,map_c,map_d,map_smul,map_smul,map_add,map_sub,
      Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,smul_smul,(twist_pair _ hab.1 hab.2).2,smul_smul]
    congr 1
    convert norm_coeff σ l hl using 1 <;> ring
end MO430497.FanoPolarSpin
end

-- SepticBinaryBranch
section
namespace MO430497.SepticBinaryBranch
variable {F:Type*} [Field F] [CharZero F]
def aa (m z:F):F:=-1296*(m^2-2)^2*(23808*m^3*z^2-5952*m^2*z^2+121520*m^2*z-47616*m*z^2-301154*m+11904*z^2-243040*z-323449)/6727
def bb (m z:F):F:=-5184*(m^2-2)^2*(17856*m^3*z^2+41664*m^2*z^2+121520*m^2*z-35712*m*z^2-624603*m-83328*z^2-243040*z-925757)/6727
def cc (m z:F):F:=-20736*(m^2-2)^2*(59520*m^3*z^2+77376*m^2*z^2-121520*m^2*z-119040*m*z^2-1550360*m-154752*z^2+243040*z-2174963)/6727
def cycl (m z:F):F:=z^4*(m^2-2)*(110592*m^2-221184)-z^2*(5839232*m^2-11678464)+823543
def red (m z:F):F:=1254113280*(m^2-2)^5*(1856*m^2*z^2-3712*z^2-31213)/961
def cert (m z:F):F:=-8957952*(m^2-2)^5/1519
theorem signed_minor (m z:F):bb m z^2-aa m z*cc m z=red m z+cert m z*cycl m z:=by unfold bb aa cc red cert cycl;ring
theorem binary_disc (m z w:F) (hw:w^2=7) (ha:1728*(m^2-2)*z^2=45619-17150*w) (hz:z≠0):
    bb m z^2-aa m z*cc m z=30*(2-w)*(((m^2-2)^2*(3073280-960400*w))/(31*z))^2:=by
  have hq:cycl m z=0:=by
    unfold cycl
    linear_combination (64*((m^2-2)*z^2)-17150*w/27-45619/27)*ha + (294122500/27)*hw
  rw [signed_minor,hq,mul_zero,add_zero]
  have hh:1254113280*((m^2-2)*z^2)*(1856*((m^2-2)*z^2)-31213)-30*(2-w)*(3073280-960400*w)^2=0:=by
    linear_combination (1347010560*((m^2-2)*z^2)-13368768000*w+12907776000)*ha+(27671044800000*w-3162405120000)*hw
  have E: 1254113280*(m^2-2)^5*(1856*m^2*z^2-3712*z^2-31213)*z^2=
      30*(2-w)*((m^2-2)^2*(3073280-960400*w))^2:=by linear_combination (m^2-2)^4*hh
  unfold red
  rw [div_pow,mul_div_assoc',eq_comm,div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero (by norm_num) hz)) (by norm_num)]
  linear_combination -961*E
end MO430497.SepticBinaryBranch
end

-- SepticPencil
section
namespace MO430497.SepticPencil
open Matrix
variable {F:Type*} [Field F] [CharZero F]
private abbrev I:=Fin 8
def d (m:F):F:=m^2-2
def L (m:F): Matrix I I F:= !![105*(m^2-2)/496,105*(m^2-2)/124,-385*(m^2-2)/496,-315*(m^2-2)/124,-9*(4*m-1)*(m^2-2)/868,-9*(3*m+7)*(m^2-2)/217,9*(65*m-24)*(m^2-2)/3472,9*(8*m+29)*(m^2-2)/434;
    105*(m^2-2)/124,-105*(m^2-2)/31,-1785*(m^2-2)/496,280*(m^2-2)/31,-9*(3*m+7)*(m^2-2)/217,-36*(10*m+13)*(m^2-2)/217,9*(41*m+106)*(m^2-2)/868,18*(37*m+45)*(m^2-2)/217;
    -385*(m^2-2)/496,-1785*(m^2-2)/496,23205*(m^2-2)/7936,2205*(m^2-2)/248,9*(65*m-24)*(m^2-2)/3472,9*(41*m+106)*(m^2-2)/868,-3*(3068*m-1387)*(m^2-2)/13888,-3*(195*m+641)*(m^2-2)/868;
    -315*(m^2-2)/124,280*(m^2-2)/31,2205*(m^2-2)/248,-1155*(m^2-2)/124,9*(8*m+29)*(m^2-2)/434,18*(37*m+45)*(m^2-2)/217,-3*(195*m+641)*(m^2-2)/868,-3*(296*m+391)*(m^2-2)/217;
    -9*(4*m-1)*(m^2-2)/868,-9*(3*m+7)*(m^2-2)/217,9*(65*m-24)*(m^2-2)/3472,9*(8*m+29)*(m^2-2)/434,0,0,0,0;
    -9*(3*m+7)*(m^2-2)/217,-36*(10*m+13)*(m^2-2)/217,9*(41*m+106)*(m^2-2)/868,18*(37*m+45)*(m^2-2)/217,0,0,0,0;
    9*(65*m-24)*(m^2-2)/3472,9*(41*m+106)*(m^2-2)/868,-3*(3068*m-1387)*(m^2-2)/13888,-3*(195*m+641)*(m^2-2)/868,0,0,0,0;
    9*(8*m+29)*(m^2-2)/434,18*(37*m+45)*(m^2-2)/217,-3*(195*m+641)*(m^2-2)/868,-3*(296*m+391)*(m^2-2)/217,0,0,0,0]
def L0 (m:F): Matrix I I F:= !![49*(274*m-381)/7936,-49*(107*m-167)/1984,-343*(535*m-742)/31744,343*(16*m-27)/3968,0,0,0,0;
    -49*(107*m-167)/1984,49*(60*m-47)/496,343*(207*m-328)/7936,-343*(11*m-5)/992,0,0,0,0;
    -343*(535*m-742)/31744,343*(207*m-328)/7936,343*(7338*m-10147)/126976,-343*(115*m-196)/7936,0,0,0,0;
    343*(16*m-27)/3968,-343*(11*m-5)/992,-343*(115*m-196)/7936,343*(26*m-9)/1984,0,0,0,0;
    0,0,0,0,9*(4*m-1)*(m^2-2)/868,9*(3*m+7)*(m^2-2)/217,-9*(65*m-24)*(m^2-2)/3472,-9*(8*m+29)*(m^2-2)/434;
    0,0,0,0,9*(3*m+7)*(m^2-2)/217,36*(10*m+13)*(m^2-2)/217,-9*(41*m+106)*(m^2-2)/868,-18*(37*m+45)*(m^2-2)/217;
    0,0,0,0,-9*(65*m-24)*(m^2-2)/3472,-9*(41*m+106)*(m^2-2)/868,3*(3068*m-1387)*(m^2-2)/13888,3*(195*m+641)*(m^2-2)/868;
    0,0,0,0,-9*(8*m+29)*(m^2-2)/434,-18*(37*m+45)*(m^2-2)/217,3*(195*m+641)*(m^2-2)/868,3*(296*m+391)*(m^2-2)/217]
end MO430497.SepticPencil
end

-- SepticNewton
section
namespace MO430497.SepticNewton
open Polynomial
variable {E:Type*} [Field E] [CharZero E]
noncomputable def product (L:List E):E[X]:=(L.map (fun a=> 1-C a*X)).prod
noncomputable def jet (L:List E) (k:ℕ):E:=(product L).coeff k
def moment (L:List E) (k:ℕ):E:=(L.map (fun a=>a^k)).sum
@[simp] theorem unit_jet (L:List E):jet L 0 = 1:=by
  induction L with
  | nil=>simp [jet,product]
  | cons a L ih=>simpa [jet,product,mul_coeff_zero,coeff_mul_X_zero] using ih
private theorem next_jet (L:List E) (a:E) (k:ℕ):jet (a::L) (k+1)=jet L (k+1)-a*jet L k:=by
  simp [jet,product,sub_mul,mul_assoc,coeff_C_mul,coeff_X_mul,mul_left_comm]
private theorem next_moment (L:List E) (a:E) (k:ℕ):moment (a::L) k=a^k+moment L k:=by simp [moment]
theorem all_six (L:List E): moment L 1+1*jet L 1=0 ∧
    moment L 2+jet L 1*moment L 1+2*jet L 2=0 ∧
    moment L 3+jet L 1*moment L 2+jet L 2*moment L 1+3*jet L 3=0 ∧
    moment L 4+jet L 1*moment L 3+jet L 2*moment L 2+jet L 3*moment L 1+4*jet L 4=0 ∧
    moment L 5+jet L 1*moment L 4+jet L 2*moment L 3+jet L 3*moment L 2+jet L 4*moment L 1+5*jet L 5=0 ∧
    moment L 6+jet L 1*moment L 5+jet L 2*moment L 4+jet L 3*moment L 3+jet L 4*moment L 2+jet L 5*moment L 1+6*jet L 6=0:=by
  induction L with
  | nil=>norm_num [jet,product,moment,coeff_one]
  | cons a L ih=>
    obtain ⟨h1,h2,h3,h4,h5,h6⟩:=ih
    have step (k:ℕ): jet (a::L) (k+1)=jet L (k+1)-a*jet L k:=next_jet L a k
    simp only [next_moment,step 0,step 1,step 2,step 3,step 4,step 5,unit_jet]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · linear_combination h1
    · linear_combination h2-a*h1
    · linear_combination h3-a*h2
    · linear_combination h4-a*h3
    · linear_combination h5-a*h4
    · linear_combination h6-a*h5
theorem plus (L:List E) (v:E) (h1:jet L 1=21/4) (h2:jet L 2=77/8) (h3:jet L 3=525/64-v/8) (h4:jet L 4=7/2-3*v/16) (h5:jet L 5=189/256-3*v/32) (h6:jet L 6=35/512-v/64) :
    moment L 1=-21/4 ∧
    moment L 2=133/16 ∧
    moment L 3=3*v/8-567/32 ∧
    moment L 4=10773/256-15*v/8 ∧
    moment L 5=865*v/128-53193/512 ∧
    moment L 6=3*v^2/64-345*v/16+532721/2048:=by
  obtain ⟨b1,b2,b3,b4,b5,b6⟩:=all_six L
  rw [h1] at b1
  have m1:moment L 1=-21/4:=by linear_combination b1
  rw [h1,h2,m1] at b2
  have m2:moment L 2=133/16:=by linear_combination b2
  rw [h1,h2,h3,m1,m2] at b3
  have m3:moment L 3=3*v/8-567/32:=by linear_combination b3
  rw [h1,h2,h3,h4,m1,m2,m3] at b4
  have m4:moment L 4=10773/256-15*v/8:=by linear_combination b4
  rw [h1,h2,h3,h4,h5,m1,m2,m3,m4] at b5
  have m5:moment L 5=865*v/128-53193/512:=by linear_combination b5
  rw [h1,h2,h3,h4,h5,h6,m1,m2,m3,m4,m5] at b6
  have m6:moment L 6=3*v^2/64-345*v/16+532721/2048:=by linear_combination b6
  exact ⟨m1,m2,m3,m4,m5,m6⟩
theorem minus (L:List E) (v:E) (h1:jet L 1=0) (h2:jet L 2=-7/2) (h3:jet L 3=7/8-v) (h4:jet L 4=3*v/2+21/8) (h5:jet L 5=-3*v/4-21/32) (h6:jet L 6=v/8-21/64) :
    moment L 1=0 ∧
    moment L 2=7 ∧
    moment L 3=3*v-21/8 ∧
    moment L 4=14-6*v ∧
    moment L 5=85*v/4-385/32 ∧
    moment L 6=3*v^2-75*v/2+2233/64:=by
  obtain ⟨b1,b2,b3,b4,b5,b6⟩:=all_six L
  rw [h1] at b1
  have m1:moment L 1=0:=by linear_combination b1
  rw [h1,h2,m1] at b2
  have m2:moment L 2=7:=by linear_combination b2
  rw [h1,h2,h3,m1,m2] at b3
  have m3:moment L 3=3*v-21/8:=by linear_combination b3
  rw [h1,h2,h3,h4,m1,m2,m3] at b4
  have m4:moment L 4=14-6*v:=by linear_combination b4
  rw [h1,h2,h3,h4,h5,m1,m2,m3,m4] at b5
  have m5:moment L 5=85*v/4-385/32:=by linear_combination b5
  rw [h1,h2,h3,h4,h5,h6,m1,m2,m3,m4,m5] at b6
  have m6:moment L 6=3*v^2-75*v/2+2233/64:=by linear_combination b6
  exact ⟨m1,m2,m3,m4,m5,m6⟩
end MO430497.SepticNewton
end

-- SepticFanoChart
section
namespace MO430497.SepticFanoChart
variable {R:Type*} [CommRing R]
def P (x:R):R:=x*(x^3+7*x^2+7*x-7)*(x^3+21*x^2+35*x+7)
def Q (x:R):R:=8*(x^2-1)^3
def F (v x:R):R:=P x-v*Q x
def Cb (v:R):R:=110592*v^4-5839232*v^2+823543
def Dx (v x:R):R:=-48*v*x*(x^2-1)^2+x*(3*x^2+14*x+7)*(x^3+21*x^2+35*x+7)+x*(3*x^2+42*x+35)*(x^3+7*x^2+7*x-7)+(x^3+7*x^2+7*x-7)*(x^3+21*x^2+35*x+7)
private def au (v x:R):R:=4644864*v^4*x^4-5529600*v^4*x^3-10838016*v^4*x^2+13492224*v^4*x-677376*v^3*x^5-67204608*v^3*x^4-85349376*v^3*x^3+38243328*v^3*x^2+184084992*v^3*x+127019520*v^3+7547456*v^2*x^5-492332736*v^2*x^4+1095409280*v^2*x^3+3498076288*v^2*x^2+1242097472*v^2*x+86732352*v^2+98501368*v*x^5+2648346904*v*x^4+13141515408*v*x^3+20734031696*v*x^2+4130161784*v*x-6012200040*v-42000693*x^5-1000167763*x^4-5488830060*x^3-8508711820*x^2-1614833367*x+2257801959
private def bu (v x:R):R:=-774144*v^4*x^5+921600*v^4*x^4+2580480*v^4*x^3-3170304*v^4*x^2-1806336*v^4*x+2248704*v^4+96768*v^3*x^6+11219968*v^3*x^5+17278464*v^3*x^4-5992448*v^3*x^3-41857536*v^3*x^2-32261120*v^3*x+14160384*v^3-1078208*v^2*x^6+82102272*v^2*x^5-216436416*v^2*x^4-845306112*v^2*x^3-336795200*v^2*x^2+269357312*v^2*x-5359424*v^2-14071624*v*x^6-441479024*v*x^5-2633836632*v*x^4-5229142016*v*x^3-1601763352*v*x^2+2934461040*v*x+368620728*v+6000099*x^6+166881505*x^5+1103638858*x^4+2167060966*x^3+595186291*x^2-1156338407*x-137682944
theorem jacobi (v x:R):au v x*F v x+bu v x*Dx v x=8192*Cb v:=by unfold au F P Q bu Dx Cb;ring
def c0 (x:R):R:=x^3+7*x^2+7*x-7
def c1 (x:R):R:=3*x^3-11*x^2-7*x+7
def c2 (x:R):R:=3*x^3-7*x^2-11*x+7
def c3 (x:R):R:=x^3+3*x^2+3*x+1
def Inc (x y:R):R:=c3 x*y^3+c2 x*y^2+c1 x*y+c0 x
def Other (x y:R):R:=x^4*y^3-3*x^4*y^2+3*x^4*y-x^4+x^3*y^4+50*x^3*y^3+52*x^3*y^2-18*x^3*y-21*x^3-3*x^2*y^4+52*x^2*y^3+78*x^2*y^2-28*x^2*y-35*x^2+3*x*y^4-18*x*y^3-28*x*y^2-14*x*y-7*x-y^4-21*y^3-35*y^2-7*y
theorem symmetric (x y:R):Inc x y=Inc y x:=by unfold Inc c0 c1 c2 c3;ring
theorem incidence (x y:R):P x*Q y+P y*Q x=8*Inc x y*Other x y:=by unfold P Q Inc c0 c1 c2 c3 Other;ring
private def res (a0 a1 a2 a3 b0 b1 b2 b3:R):R:=-a0^3*b3^3+a0^2*a1*b2*b3^2+2*a0^2*a2*b1*b3^2-a0^2*a2*b2^2*b3+3*a0^2*a3*b0*b3^2-3*a0^2*a3*b1*b2*b3+a0^2*a3*b2^3-a0*a1^2*b1*b3^2-3*a0*a1*a2*b0*b3^2+a0*a1*a2*b1*b2*b3+a0*a1*a3*b0*b2*b3+2*a0*a1*a3*b1^2*b3-a0*a1*a3*b1*b2^2+2*a0*a2^2*b0*b2*b3-a0*a2^2*b1^2*b3-a0*a2*a3*b0*b1*b3-2*a0*a2*a3*b0*b2^2+a0*a2*a3*b1^2*b2-3*a0*a3^2*b0^2*b3+3*a0*a3^2*b0*b1*b2-a0*a3^2*b1^3+a1^3*b0*b3^2-a1^2*a2*b0*b2*b3-2*a1^2*a3*b0*b1*b3+a1^2*a3*b0*b2^2+a1*a2^2*b0*b1*b3+3*a1*a2*a3*b0^2*b3-a1*a2*a3*b0*b1*b2-2*a1*a3^2*b0^2*b2+a1*a3^2*b0*b1^2-a2^3*b0^2*b3+a2^2*a3*b0^2*b2-a2*a3^2*b0^2*b1+a3^3*b0^3
private theorem point_pairs (x z:R):res (c0 x) (c1 x) (c2 x) (c3 x) (c0 z) (c1 z) (c2 z) (c3 z) =64*(x-z)^2*(P x*Q z-P z*Q x):=by unfold res c0 c1 c2 c3 P Q;ring
private theorem factor (l s t u:R) (b0 b1 b2 b3:R):
    let f:=fun y:R=>b3*y^3+b2*y^2+b1*y+b0
    res (-l*s*t*u) (l*(s*t+s*u+t*u)) (-l*(s+t+u)) l b0 b1 b2 b3 =l^3*f s*f t*f u:=by dsimp [res];ring
theorem common {K:Type*} [Field K] (v x z s t u:K) (hx:F v x=0) (hz:F v z=0)
    (hl:c3 x≠0) (hs:c0 x= -(c3 x)*s*t*u) (ht:c1 x=c3 x*(s*t+s*u+t*u)) (hu:c2 x= -(c3 x)*(s+t+u)) :
    Inc z s=0 ∨ Inc z t=0 ∨ Inc z u=0:=by
  have h:=point_pairs x z
  rw [hs,ht,hu] at h
  rw [factor] at h
  have ep:P x*Q z-P z*Q x=0:=by unfold F at hx hz;linear_combination Q z*hx-Q x*hz
  rw [ep,mul_zero] at h
  change (c3 x)^3*Inc z s*Inc z t*Inc z u=0 at h
  simpa only [mul_eq_zero,pow_eq_zero_iff (by decide : (3:ℕ)≠0),hl,false_or,or_assoc] using h
end MO430497.SepticFanoChart
end

-- SepticReciprocalTrace
section
namespace MO430497.SepticReciprocalTrace
open Polynomial SepticNewton SepticFanoChart
variable {E:Type*} [Field E] [CharZero E]
noncomputable abbrev rootsPoly (L:List E):E[X]:=(L.map (fun a=>X-C a)).prod
noncomputable def reciprocals (L:List E) (r:E):List E:=L.map (fun a=>(a-r)⁻¹)
private theorem norm (L:List E) (r:E) (hr:∀ a∈L, a≠r):
    C ((L.map (fun a=>r-a)).prod) * product (reciprocals L r) =
    (L.map (fun a=>X + C r - C a)).prod := by
  induction L with
  | nil=>simp [reciprocals, product]
  | cons a L ih=>
    have ha : a-r≠0:=sub_ne_zero.mpr (hr a (by simp))
    have hg := ih (fun b hb=>hr b (by simp [hb]))
    have hh:C (r-a)*(1-C (a-r)⁻¹*X)=X+C r-C a:=by
      have h : (r-a)*(a-r)⁻¹ = -1:=by field_simp;ring
      rw [mul_sub,←mul_assoc,←map_mul,h,map_neg,map_one,map_sub];ring
    simpa only [reciprocals,List.map_cons,List.prod_cons,map_mul,product] using
      (show (C (r-a)*C ((L.map (fun b=>r-b)).prod)) *
        ((1-C (a-r)⁻¹*X)*product (reciprocals L r)) =
        (X+C r-C a)*(L.map (fun b=>X+C r-C b)).prod by rw [←hh,←hg];ring)
private theorem evalpoly (L:List E) (r:E): (rootsPoly L).eval r=(L.map (fun a=>r-a)).prod:=by
  induction L with
  | nil=>simp [rootsPoly]
  | cons a L ih=>simpa [rootsPoly] using congrArg ((r-a)*·) ih
private theorem shiftpoly (L:List E) (r:E): (rootsPoly L).comp (X+C r)= (L.map (fun a=>X+C r-C a)).prod:=by
  induction L with
  | nil=>simp [rootsPoly]
  | cons a L ih=>simp only [rootsPoly,List.map_cons,List.prod_cons,Polynomial.mul_comp,Polynomial.sub_comp,Polynomial.X_comp,Polynomial.C_comp]; rw [ih]
theorem translate (L:List E) (r v:E) (h: rootsPoly L = F (C v) X)
    (hr:F v r≠0) : C (F v r) * product (reciprocals L r) = F (C v) (X+C r):=by
  have hv: (L.map (fun a=>r-a)).prod=F v r:=by
    rw [←evalpoly,h]; simp [F,P,Q,Polynomial.eval_pow]
  have hs: (L.map (fun a=>X+C r-C a)).prod=F (C v) (X+C r):=by
    rw [←shiftpoly,h];simp [F,P,Q,Polynomial.add_comp,Polynomial.mul_comp,Polynomial.sub_comp,Polynomial.pow_comp]
  rw [←hv,←hs]
  apply norm
  intro a ha hr'
  subst a
  have hz : (0:E)∈L.map (fun a=>r-a):=List.mem_map.mpr ⟨r,ha,sub_self r⟩
  exact hr (hv.symm.trans (List.prod_eq_zero hz))
end MO430497.SepticReciprocalTrace
end

-- SepticTraceData
section
namespace MO430497.SepticReciprocalTrace
open Polynomial SepticNewton SepticFanoChart
variable {E:Type*} [Field E] [CharZero E]
private theorem plus_shift (v:E): F (C v) (X+C (1:E))=C (512:E) * X^0 + C (2688:E) * X^1 + C (4928:E) * X^2 + C (4200-64*v:E) * X^3 + C (1792-96*v:E) * X^4 + C (378-48*v:E) * X^5 + C (35-8*v:E) * X^6 + C (1:E) * X^7:=by
  simp only [F,P,Q,map_zero,map_neg,map_one,map_sub,map_add,map_mul,map_ofNat];ring
theorem plus_moments (L:List E) (v:E) (h:rootsPoly L=F (C v) X):
    moment (reciprocals L (1)) 1=-21/4 ∧
    moment (reciprocals L (1)) 2=133/16 ∧
    moment (reciprocals L (1)) 3=3*v/8-567/32 ∧
    moment (reciprocals L (1)) 4=10773/256-15*v/8 ∧
    moment (reciprocals L (1)) 5=865*v/128-53193/512 ∧
    moment (reciprocals L (1)) 6=3*v^2/64-345*v/16+532721/2048:=by
  have hf : F v (1) = 512:=by norm_num [F,P,Q]
  have hh:=translate L (1) v h (hf.trans_ne (by norm_num))
  rw [hf,plus_shift] at hh
  apply SepticNewton.plus _ v
  · have he:=congrArg (fun P:E[X]=>P.coeff 1) hh
    simp only [coeff_add,coeff_C_mul,coeff_X_pow] at he; norm_num at he
    unfold jet; first | exact he | linear_combination he/(512:E)
  · have he:=congrArg (fun P:E[X]=>P.coeff 2) hh
    simp only [coeff_add,coeff_C_mul,coeff_X_pow] at he; norm_num at he
    unfold jet; first | exact he | linear_combination he/(512:E)
  · have he:=congrArg (fun P:E[X]=>P.coeff 3) hh
    simp only [coeff_add,coeff_C_mul,coeff_X_pow] at he; norm_num at he
    unfold jet; first | exact he | linear_combination he/(512:E)
  · have he:=congrArg (fun P:E[X]=>P.coeff 4) hh
    simp only [coeff_add,coeff_C_mul,coeff_X_pow] at he; norm_num at he
    unfold jet; first | exact he | linear_combination he/(512:E)
  · have he:=congrArg (fun P:E[X]=>P.coeff 5) hh
    simp only [coeff_add,coeff_C_mul,coeff_X_pow] at he; norm_num at he
    unfold jet; first | exact he | linear_combination he/(512:E)
  · have he:=congrArg (fun P:E[X]=>P.coeff 6) hh
    simp only [coeff_add,coeff_C_mul,coeff_X_pow] at he; norm_num at he
    unfold jet; first | exact he | linear_combination he/(512:E)
private theorem minus_shift (v:E): F (C v) (X+C (-1:E))=C (-64:E) * X^0 + C (0:E) * X^1 + C (224:E) * X^2 + C (64*v-56:E) * X^3 + C (-96*v-168:E) * X^4 + C (48*v+42:E) * X^5 + C (21-8*v:E) * X^6 + C (1:E) * X^7:=by
  simp only [F,P,Q,map_zero,map_neg,map_one,map_sub,map_add,map_mul,map_ofNat];ring
theorem minus_moments (L:List E) (v:E) (h:rootsPoly L=F (C v) X):
    moment (reciprocals L (-1)) 1=0 ∧
    moment (reciprocals L (-1)) 2=7 ∧
    moment (reciprocals L (-1)) 3=3*v-21/8 ∧
    moment (reciprocals L (-1)) 4=14-6*v ∧
    moment (reciprocals L (-1)) 5=85*v/4-385/32 ∧
    moment (reciprocals L (-1)) 6=3*v^2-75*v/2+2233/64:=by
  have hf : F v (-1) = -64:=by norm_num [F,P,Q]
  have hh:=translate L (-1) v h (hf.trans_ne (by norm_num))
  rw [hf,minus_shift] at hh
  apply SepticNewton.minus _ v
  · have he:=congrArg (fun P:E[X]=>P.coeff 1) hh
    simp only [coeff_add,coeff_C_mul,coeff_X_pow] at he; norm_num at he
    unfold jet; first | exact he | linear_combination he/(-64:E)
  · have he:=congrArg (fun P:E[X]=>P.coeff 2) hh
    simp only [coeff_add,coeff_C_mul,coeff_X_pow] at he; norm_num at he
    unfold jet; first | exact he | linear_combination he/(-64:E)
  · have he:=congrArg (fun P:E[X]=>P.coeff 3) hh
    simp only [coeff_add,coeff_C_mul,coeff_X_pow] at he; norm_num at he
    unfold jet; first | exact he | linear_combination he/(-64:E)
  · have he:=congrArg (fun P:E[X]=>P.coeff 4) hh
    simp only [coeff_add,coeff_C_mul,coeff_X_pow] at he; norm_num at he
    unfold jet; first | exact he | linear_combination he/(-64:E)
  · have he:=congrArg (fun P:E[X]=>P.coeff 5) hh
    simp only [coeff_add,coeff_C_mul,coeff_X_pow] at he; norm_num at he
    unfold jet; first | exact he | linear_combination he/(-64:E)
  · have he:=congrArg (fun P:E[X]=>P.coeff 6) hh
    simp only [coeff_add,coeff_C_mul,coeff_X_pow] at he; norm_num at he
    unfold jet; first | exact he | linear_combination he/(-64:E)
end MO430497.SepticReciprocalTrace
end

-- SepticGramData
section
namespace MO430497.SepticGramData
open Polynomial SepticNewton SepticReciprocalTrace SepticFanoChart
variable {E:Type*} [Field E] [CharZero E]
def tr (L:List E) (f:E→E):E:=(L.map f).sum
def φ (r:E) (k:ℕ) (x:E):E:=((x-r)⁻¹)^k
def gram (L:List E) (f g:E→E):E:=tr L (fun x=>f x*g x)-tr L f*tr L g/7
private theorem transMom (L:List E) (r:E) (k:ℕ):moment (reciprocals L r) k = tr L (φ r k):=by simp only [moment,reciprocals,tr,List.map_map];rfl
private theorem avoids (L:List E) (v:E) (h:rootsPoly L=F (C v) X) (r:E) (hr:F v r≠0) : ∀ x∈L,x≠r:=by
  intro x hx he;subst r;apply hr
  have hz : (0:E[X])∈List.map (fun y : E=>C x-C y) L:=List.mem_map.mpr ⟨x,hx,sub_self _⟩
  have he := congrArg (fun z:E[X]=>z.eval (x:E)) h
  change (List.map (fun y=>X-C y) L).prod.eval x = _ at he
  have aa:(List.map (fun y=>X-C y) L).prod.eval x = 0:=by
    rw [Polynomial.eval_list_prod];apply List.prod_eq_zero; exact List.mem_map.mpr ⟨X-C x,List.mem_map.mpr ⟨x,hx,rfl⟩,by simp⟩
  simpa [F,P,Q] using he.symm.trans aa
private theorem traceAdd (L : List E) (f g : E → E) :
    tr L f + tr L g = tr L (fun x => f x + g x) := by
  induction L with
  | nil => simp [tr]
  | cons x L ih =>
    change (f x + tr L f) + (g x + tr L g) = (f x + g x) + tr L (fun y => f y + g y)
    rw [← ih]; ring
private theorem traceScale (c : E) (L : List E) (f : E → E) :
    c * tr L f = tr L (fun x => c * f x) := by
  induction L with
  | nil => simp [tr]
  | cons x L ih =>
    change c * (f x + tr L f) = c * f x + tr L (fun y => c * f y)
    rw [← ih, mul_add]
private theorem traceCongr (L : List E) {f g : E → E} (h : ∀ x ∈ L, f x = g x) : tr L f = tr L g :=
  congrArg List.sum (List.map_congr_left h)
private theorem tr00 (L:List E) (h1:∀ x∈L,x≠1) (h2:∀ x∈L,x≠-1):
    tr L (fun x=>φ (1) 1 x*φ (1) 1 x)=(1:E)*tr L (φ (1) 2):=by
  simp only [traceScale, traceAdd]
  apply traceCongr; intro x hx
  have hp := sub_ne_zero.mpr (h1 x hx)
  have hm := sub_ne_zero.mpr (h2 x hx)
  unfold φ; field_simp [hp, hm, show x + 1 ≠ 0 by simpa using hm] <;> ring
private theorem tr01 (L:List E) (h1:∀ x∈L,x≠1) (h2:∀ x∈L,x≠-1):
    tr L (fun x=>φ (1) 1 x*φ (-1) 1 x)=(1/2:E)*tr L (φ (1) 1) + (-1/2:E)*tr L (φ (-1) 1):=by
  simp only [traceScale, traceAdd]
  apply traceCongr; intro x hx
  have hp := sub_ne_zero.mpr (h1 x hx)
  have hm := sub_ne_zero.mpr (h2 x hx)
  unfold φ; field_simp [hp, hm, show x + 1 ≠ 0 by simpa using hm] <;> ring
private theorem tr02 (L:List E) (h1:∀ x∈L,x≠1) (h2:∀ x∈L,x≠-1):
    tr L (fun x=>φ (1) 1 x*φ (1) 2 x)=(1:E)*tr L (φ (1) 3):=by
  simp only [traceScale, traceAdd]
  apply traceCongr; intro x hx
  have hp := sub_ne_zero.mpr (h1 x hx)
  have hm := sub_ne_zero.mpr (h2 x hx)
  unfold φ; field_simp [hp, hm, show x + 1 ≠ 0 by simpa using hm] <;> ring
private theorem tr03 (L:List E) (h1:∀ x∈L,x≠1) (h2:∀ x∈L,x≠-1):
    tr L (fun x=>φ (1) 1 x*φ (-1) 2 x)=(-1/2:E)*tr L (φ (-1) 2) + (-1/4:E)*tr L (φ (-1) 1) + (1/4:E)*tr L (φ (1) 1):=by
  simp only [traceScale, traceAdd]
  apply traceCongr; intro x hx
  have hp := sub_ne_zero.mpr (h1 x hx)
  have hm := sub_ne_zero.mpr (h2 x hx)
  unfold φ; field_simp [hp, hm, show x + 1 ≠ 0 by simpa using hm] <;> ring
private theorem tr04 (L:List E) (h1:∀ x∈L,x≠1) (h2:∀ x∈L,x≠-1):
    tr L (fun x=>φ (1) 1 x*φ (1) 3 x)=(1:E)*tr L (φ (1) 4):=by
  simp only [traceScale, traceAdd]
  apply traceCongr; intro x hx
  have hp := sub_ne_zero.mpr (h1 x hx)
  have hm := sub_ne_zero.mpr (h2 x hx)
  unfold φ; field_simp [hp, hm, show x + 1 ≠ 0 by simpa using hm] <;> ring
private theorem tr05 (L:List E) (h1:∀ x∈L,x≠1) (h2:∀ x∈L,x≠-1):
    tr L (fun x=>φ (1) 1 x*φ (-1) 3 x)=(-1/2:E)*tr L (φ (-1) 3) + (-1/4:E)*tr L (φ (-1) 2) + (-1/8:E)*tr L (φ (-1) 1) + (1/8:E)*tr L (φ (1) 1):=by
  simp only [traceScale, traceAdd]
  apply traceCongr; intro x hx
  have hp := sub_ne_zero.mpr (h1 x hx)
  have hm := sub_ne_zero.mpr (h2 x hx)
  unfold φ; field_simp [hp, hm, show x + 1 ≠ 0 by simpa using hm] <;> ring
private theorem tr11 (L:List E) (h1:∀ x∈L,x≠1) (h2:∀ x∈L,x≠-1):
    tr L (fun x=>φ (-1) 1 x*φ (-1) 1 x)=(1:E)*tr L (φ (-1) 2):=by
  simp only [traceScale, traceAdd]
  apply traceCongr; intro x hx
  have hp := sub_ne_zero.mpr (h1 x hx)
  have hm := sub_ne_zero.mpr (h2 x hx)
  unfold φ; field_simp [hp, hm, show x + 1 ≠ 0 by simpa using hm] <;> ring
private theorem tr12 (L:List E) (h1:∀ x∈L,x≠1) (h2:∀ x∈L,x≠-1):
    tr L (fun x=>φ (-1) 1 x*φ (1) 2 x)=(1/2:E)*tr L (φ (1) 2) + (-1/4:E)*tr L (φ (1) 1) + (1/4:E)*tr L (φ (-1) 1):=by
  simp only [traceScale, traceAdd]
  apply traceCongr; intro x hx
  have hp := sub_ne_zero.mpr (h1 x hx)
  have hm := sub_ne_zero.mpr (h2 x hx)
  unfold φ; field_simp [hp, hm, show x + 1 ≠ 0 by simpa using hm] <;> ring
private theorem tr13 (L:List E) (h1:∀ x∈L,x≠1) (h2:∀ x∈L,x≠-1):
    tr L (fun x=>φ (-1) 1 x*φ (-1) 2 x)=(1:E)*tr L (φ (-1) 3):=by
  simp only [traceScale, traceAdd]
  apply traceCongr; intro x hx
  have hp := sub_ne_zero.mpr (h1 x hx)
  have hm := sub_ne_zero.mpr (h2 x hx)
  unfold φ; field_simp [hp, hm, show x + 1 ≠ 0 by simpa using hm] <;> ring
private theorem tr14 (L:List E) (h1:∀ x∈L,x≠1) (h2:∀ x∈L,x≠-1):
    tr L (fun x=>φ (-1) 1 x*φ (1) 3 x)=(1/2:E)*tr L (φ (1) 3) + (-1/4:E)*tr L (φ (1) 2) + (-1/8:E)*tr L (φ (-1) 1) + (1/8:E)*tr L (φ (1) 1):=by
  simp only [traceScale, traceAdd]
  apply traceCongr; intro x hx
  have hp := sub_ne_zero.mpr (h1 x hx)
  have hm := sub_ne_zero.mpr (h2 x hx)
  unfold φ; field_simp [hp, hm, show x + 1 ≠ 0 by simpa using hm] <;> ring
private theorem tr15 (L:List E) (h1:∀ x∈L,x≠1) (h2:∀ x∈L,x≠-1):
    tr L (fun x=>φ (-1) 1 x*φ (-1) 3 x)=(1:E)*tr L (φ (-1) 4):=by
  simp only [traceScale, traceAdd]
  apply traceCongr; intro x hx
  have hp := sub_ne_zero.mpr (h1 x hx)
  have hm := sub_ne_zero.mpr (h2 x hx)
  unfold φ; field_simp [hp, hm, show x + 1 ≠ 0 by simpa using hm] <;> ring
private theorem tr22 (L:List E) (h1:∀ x∈L,x≠1) (h2:∀ x∈L,x≠-1):
    tr L (fun x=>φ (1) 2 x*φ (1) 2 x)=(1:E)*tr L (φ (1) 4):=by
  simp only [traceScale, traceAdd]
  apply traceCongr; intro x hx
  have hp := sub_ne_zero.mpr (h1 x hx)
  have hm := sub_ne_zero.mpr (h2 x hx)
  unfold φ; field_simp [hp, hm, show x + 1 ≠ 0 by simpa using hm] <;> ring
private theorem tr23 (L:List E) (h1:∀ x∈L,x≠1) (h2:∀ x∈L,x≠-1):
    tr L (fun x=>φ (1) 2 x*φ (-1) 2 x)=(-1/4:E)*tr L (φ (1) 1) + (1/4:E)*tr L (φ (-1) 1) + (1/4:E)*tr L (φ (-1) 2) + (1/4:E)*tr L (φ (1) 2):=by
  simp only [traceScale, traceAdd]
  apply traceCongr; intro x hx
  have hp := sub_ne_zero.mpr (h1 x hx)
  have hm := sub_ne_zero.mpr (h2 x hx)
  unfold φ; field_simp [hp, hm, show x + 1 ≠ 0 by simpa using hm] <;> ring
private theorem tr24 (L:List E) (h1:∀ x∈L,x≠1) (h2:∀ x∈L,x≠-1):
    tr L (fun x=>φ (1) 2 x*φ (1) 3 x)=(1:E)*tr L (φ (1) 5):=by
  simp only [traceScale, traceAdd]
  apply traceCongr; intro x hx
  have hp := sub_ne_zero.mpr (h1 x hx)
  have hm := sub_ne_zero.mpr (h2 x hx)
  unfold φ; field_simp [hp, hm, show x + 1 ≠ 0 by simpa using hm] <;> ring
private theorem tr25 (L:List E) (h1:∀ x∈L,x≠1) (h2:∀ x∈L,x≠-1):
    tr L (fun x=>φ (1) 2 x*φ (-1) 3 x)=(-3/16:E)*tr L (φ (1) 1) + (1/4:E)*tr L (φ (-1) 3) + (1/4:E)*tr L (φ (-1) 2) + (1/8:E)*tr L (φ (1) 2) + (3/16:E)*tr L (φ (-1) 1):=by
  simp only [traceScale, traceAdd]
  apply traceCongr; intro x hx
  have hp := sub_ne_zero.mpr (h1 x hx)
  have hm := sub_ne_zero.mpr (h2 x hx)
  unfold φ; field_simp [hp, hm, show x + 1 ≠ 0 by simpa using hm] <;> ring
private theorem tr33 (L:List E) (h1:∀ x∈L,x≠1) (h2:∀ x∈L,x≠-1):
    tr L (fun x=>φ (-1) 2 x*φ (-1) 2 x)=(1:E)*tr L (φ (-1) 4):=by
  simp only [traceScale, traceAdd]
  apply traceCongr; intro x hx
  have hp := sub_ne_zero.mpr (h1 x hx)
  have hm := sub_ne_zero.mpr (h2 x hx)
  unfold φ; field_simp [hp, hm, show x + 1 ≠ 0 by simpa using hm] <;> ring
private theorem tr34 (L:List E) (h1:∀ x∈L,x≠1) (h2:∀ x∈L,x≠-1):
    tr L (fun x=>φ (-1) 2 x*φ (1) 3 x)=(-3/16:E)*tr L (φ (-1) 1) + (-1/4:E)*tr L (φ (1) 2) + (-1/8:E)*tr L (φ (-1) 2) + (1/4:E)*tr L (φ (1) 3) + (3/16:E)*tr L (φ (1) 1):=by
  simp only [traceScale, traceAdd]
  apply traceCongr; intro x hx
  have hp := sub_ne_zero.mpr (h1 x hx)
  have hm := sub_ne_zero.mpr (h2 x hx)
  unfold φ; field_simp [hp, hm, show x + 1 ≠ 0 by simpa using hm] <;> ring
private theorem tr35 (L:List E) (h1:∀ x∈L,x≠1) (h2:∀ x∈L,x≠-1):
    tr L (fun x=>φ (-1) 2 x*φ (-1) 3 x)=(1:E)*tr L (φ (-1) 5):=by
  simp only [traceScale, traceAdd]
  apply traceCongr; intro x hx
  have hp := sub_ne_zero.mpr (h1 x hx)
  have hm := sub_ne_zero.mpr (h2 x hx)
  unfold φ; field_simp [hp, hm, show x + 1 ≠ 0 by simpa using hm] <;> ring
private theorem tr44 (L:List E) (h1:∀ x∈L,x≠1) (h2:∀ x∈L,x≠-1):
    tr L (fun x=>φ (1) 3 x*φ (1) 3 x)=(1:E)*tr L (φ (1) 6):=by
  simp only [traceScale, traceAdd]
  apply traceCongr; intro x hx
  have hp := sub_ne_zero.mpr (h1 x hx)
  have hm := sub_ne_zero.mpr (h2 x hx)
  unfold φ; field_simp [hp, hm, show x + 1 ≠ 0 by simpa using hm] <;> ring
private theorem tr45 (L:List E) (h1:∀ x∈L,x≠1) (h2:∀ x∈L,x≠-1):
    tr L (fun x=>φ (1) 3 x*φ (-1) 3 x)=(-3/16:E)*tr L (φ (-1) 1) + (-3/16:E)*tr L (φ (-1) 2) + (-3/16:E)*tr L (φ (1) 2) + (-1/8:E)*tr L (φ (-1) 3) + (1/8:E)*tr L (φ (1) 3) + (3/16:E)*tr L (φ (1) 1):=by
  simp only [traceScale, traceAdd]
  apply traceCongr; intro x hx
  have hp := sub_ne_zero.mpr (h1 x hx)
  have hm := sub_ne_zero.mpr (h2 x hx)
  unfold φ; field_simp [hp, hm, show x + 1 ≠ 0 by simpa using hm] <;> ring
private theorem tr55 (L:List E) (h1:∀ x∈L,x≠1) (h2:∀ x∈L,x≠-1):
    tr L (fun x=>φ (-1) 3 x*φ (-1) 3 x)=(1:E)*tr L (φ (-1) 6):=by
  simp only [traceScale, traceAdd]
  apply traceCongr; intro x hx
  have hp := sub_ne_zero.mpr (h1 x hx)
  have hm := sub_ne_zero.mpr (h2 x hx)
  unfold φ; field_simp [hp, hm, show x + 1 ≠ 0 by simpa using hm] <;> ring
def basisFun : Fin 6 → E → E := ![φ (1) 1,φ (-1) 1,φ (1) 2,φ (-1) 2,φ (1) 3,φ (-1) 3]
def G (v:E):Matrix (Fin 6) (Fin 6) E := !![35/8,-21/8,3*v/8-735/64,7/16,7371/256-51*v/32,3*v/4-49/16;
    -21/8,7,175/32,3*v-21/8,3*v/16-371/32,14-6*v;
    3*v/8-735/64,175/32,4123/128-15*v/8,-203/64,101*v/16-10605/128,399/64-45*v/16;
    7/16,3*v-21/8,-203/64,7-6*v,1197/128-9*v/32,73*v/4-301/32;
    7371/256-51*v/32,3*v/16-371/32,101*v/16-10605/128,1197/128-9*v/32,3*v^2/112-2517*v/128+440867/2048,-9*v^2/56+237*v/32-3171/256;
    3*v/4-49/16,14-6*v,399/64-45*v/16,73*v/4-301/32,-9*v^2/56+237*v/32-3171/256,12*v^2/7-141*v/4+1085/32]
theorem traceGram (L:List E) (v:E) (h:rootsPoly L=F (C v) X) (i j:Fin 6):gram L (basisFun i) (basisFun j)=G v i j:=by
  obtain ⟨p1,p2,p3,p4,p5,p6⟩:=plus_moments L v h
  obtain ⟨m1,m2,m3,m4,m5,m6⟩:=minus_moments L v h
  simp only [transMom] at p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6
  have h1:=avoids L v h 1 (by norm_num [F,P,Q]);have h2:=avoids L v h (-1) (by norm_num [F,P,Q])
  have comm (f g:E→E):gram L f g=gram L g f:=by simp [gram,mul_comm]
  fin_cases i <;> fin_cases j
  · change gram L (φ (1) 1) (φ (1) 1) = _; rw [gram,tr00 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · change gram L (φ (1) 1) (φ (-1) 1) = _; rw [gram,tr01 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · change gram L (φ (1) 1) (φ (1) 2) = _; rw [gram,tr02 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · change gram L (φ (1) 1) (φ (-1) 2) = _; rw [gram,tr03 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · change gram L (φ (1) 1) (φ (1) 3) = _; rw [gram,tr04 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · change gram L (φ (1) 1) (φ (-1) 3) = _; rw [gram,tr05 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · rw [comm]; change gram L (φ (1) 1) (φ (-1) 1) = _; rw [gram,tr01 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · change gram L (φ (-1) 1) (φ (-1) 1) = _; rw [gram,tr11 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · change gram L (φ (-1) 1) (φ (1) 2) = _; rw [gram,tr12 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · change gram L (φ (-1) 1) (φ (-1) 2) = _; rw [gram,tr13 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · change gram L (φ (-1) 1) (φ (1) 3) = _; rw [gram,tr14 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · change gram L (φ (-1) 1) (φ (-1) 3) = _; rw [gram,tr15 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · rw [comm]; change gram L (φ (1) 1) (φ (1) 2) = _; rw [gram,tr02 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · rw [comm]; change gram L (φ (-1) 1) (φ (1) 2) = _; rw [gram,tr12 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · change gram L (φ (1) 2) (φ (1) 2) = _; rw [gram,tr22 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · change gram L (φ (1) 2) (φ (-1) 2) = _; rw [gram,tr23 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · change gram L (φ (1) 2) (φ (1) 3) = _; rw [gram,tr24 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · change gram L (φ (1) 2) (φ (-1) 3) = _; rw [gram,tr25 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · rw [comm]; change gram L (φ (1) 1) (φ (-1) 2) = _; rw [gram,tr03 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · rw [comm]; change gram L (φ (-1) 1) (φ (-1) 2) = _; rw [gram,tr13 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · rw [comm]; change gram L (φ (1) 2) (φ (-1) 2) = _; rw [gram,tr23 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · change gram L (φ (-1) 2) (φ (-1) 2) = _; rw [gram,tr33 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · change gram L (φ (-1) 2) (φ (1) 3) = _; rw [gram,tr34 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · change gram L (φ (-1) 2) (φ (-1) 3) = _; rw [gram,tr35 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · rw [comm]; change gram L (φ (1) 1) (φ (1) 3) = _; rw [gram,tr04 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · rw [comm]; change gram L (φ (-1) 1) (φ (1) 3) = _; rw [gram,tr14 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · rw [comm]; change gram L (φ (1) 2) (φ (1) 3) = _; rw [gram,tr24 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · rw [comm]; change gram L (φ (-1) 2) (φ (1) 3) = _; rw [gram,tr34 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · change gram L (φ (1) 3) (φ (1) 3) = _; rw [gram,tr44 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · change gram L (φ (1) 3) (φ (-1) 3) = _; rw [gram,tr45 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · rw [comm]; change gram L (φ (1) 1) (φ (-1) 3) = _; rw [gram,tr05 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · rw [comm]; change gram L (φ (-1) 1) (φ (-1) 3) = _; rw [gram,tr15 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · rw [comm]; change gram L (φ (1) 2) (φ (-1) 3) = _; rw [gram,tr25 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · rw [comm]; change gram L (φ (-1) 2) (φ (-1) 3) = _; rw [gram,tr35 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · rw [comm]; change gram L (φ (1) 3) (φ (-1) 3) = _; rw [gram,tr45 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
  · change gram L (φ (-1) 3) (φ (-1) 3) = _; rw [gram,tr55 L h1 h2]; simp [G,p1,p2,p3,p4,p5,p6,m1,m2,m3,m4,m5,m6] <;> ring
end MO430497.SepticGramData
end

-- IncidenceCubicTrace
section
namespace MO430497.IncidenceCubicTrace
open SepticFanoChart
variable {E:Type*} [Field E] [CharZero E]
def P₀ (x r:E):E:= -(Inc x r)
def P₁ (x r:E):E:=3*c3 x*r^2+2*c2 x*r+c1 x
def P₂ (x r:E):E:= -(3*c3 x*r+c2 x)
def U₁ (x r:E):E:=P₁ x r/P₀ x r
def U₂ (x r:E):E:=(P₁ x r^2-2*P₀ x r*P₂ x r)/P₀ x r^2
def U₃ (x r:E):E:=(P₁ x r^3-3*P₀ x r*P₁ x r*P₂ x r+3*(P₀ x r)^2*c3 x)/P₀ x r^3
theorem trace (x r a b c:E) (hn:Inc x r≠0)
    (h0:c0 x= -c3 x*a*b*c) (h1:c1 x=c3 x*(a*b+b*c+c*a)) (h2:c2 x= -c3 x*(a+b+c)):
    (a-r)⁻¹+(b-r)⁻¹+(c-r)⁻¹=U₁ x r ∧ (a-r)⁻¹^2+(b-r)⁻¹^2+(c-r)⁻¹^2=U₂ x r ∧
    (a-r)⁻¹^3+(b-r)⁻¹^3+(c-r)⁻¹^3=U₃ x r:=by
  have z0:P₀ x r=c3 x*(a-r)*(b-r)*(c-r):=by unfold P₀ Inc;rw [h0,h1,h2];ring
  have z1:P₁ x r=c3 x*((a-r)*(b-r)+(b-r)*(c-r)+(c-r)*(a-r)):=by unfold P₁;rw [h1,h2];ring
  have z2:P₂ x r=c3 x*((a-r)+(b-r)+(c-r)):=by unfold P₂;rw [h2];ring
  have hz:P₀ x r≠0:=neg_ne_zero.mpr hn
  rw [z0] at hz
  have h:=mul_ne_zero_iff.mp hz
  have j:=mul_ne_zero_iff.mp h.1
  have k:=mul_ne_zero_iff.mp j.1
  simp only [U₁,U₂,U₃,z0,z1,z2]
  refine ⟨?_,?_,?_⟩ <;> field_simp [k.1,k.2,j.2,h.2] <;> ring
end MO430497.IncidenceCubicTrace
end

-- SepticPoleAction
section
namespace MO430497.SepticPoleAction
open SepticFanoChart IncidenceCubicTrace
variable {E:Type*} [Field E] [CharZero E]
private theorem nz (x:E) (a:x-1≠0) (b:x+1≠0): P₀ x 1= -8*(x-1)^2*(x+1) ∧ P₀ x (-1)= -8*(x-1)*(x+1):=by constructor <;> unfold P₀ Inc c0 c1 c2 c3 <;> ring
def pole (r:E) (k:ℕ) (x:E):E:=((x-r)⁻¹)^k
def poles (x:E):Fin 6→E:=![pole (1) 1 x,pole (-1) 1 x,pole (1) 2 x,pole (-1) 2 x,pole (1) 3 x,pole (-1) 3 x]
def matrixC : Matrix (Fin 6) (Fin 6) E:=!![1,-2,-5,12,9,30;
  -1/2,-1,3/2,2,-15/4,-9;
  0,0,-1,4,-15/4,54;
  0,0,1/4,1,-9/8,3/2;
  0,0,0,0,-2,16;
  0,0,0,0,-1/8,2]
def constants (v:E):Fin 6→E:=![-3/2,-3/2,3/4,25/4,-3/8,-3*v-3]
private theorem col0 (v x:E) (hp:x-1≠0) (hm:x+1≠0) (hf:F v x=0): U₁ x (1)=constants v 0+∑ j:Fin 6, (matrixC j 0:E)*poles x j:=by
  have h:U₁ x (1)=constants v 0+∑ j:Fin 6, (matrixC j 0:E)*poles x j+(0):=by
    simp only [U₁,(nz x hp hm).1]
    simp [P₁,P₂,c0,c1,c2,c3,F,P,Q,constants,matrixC,poles,pole,Fin.sum_univ_succ,sub_neg_eq_add]
    field_simp [hp,hm] <;> ring
  simpa [hf] using h
private theorem col1 (v x:E) (hp:x-1≠0) (hm:x+1≠0) (hf:F v x=0): U₁ x (-1)=constants v 1+∑ j:Fin 6, (matrixC j 1:E)*poles x j:=by
  have h:U₁ x (-1)=constants v 1+∑ j:Fin 6, (matrixC j 1:E)*poles x j+(0):=by
    simp only [U₁,(nz x hp hm).2]
    simp [P₁,P₂,c0,c1,c2,c3,F,P,Q,constants,matrixC,poles,pole,Fin.sum_univ_succ,sub_neg_eq_add]
    field_simp [hp,hm] <;> ring
  simpa [hf] using h
private theorem col2 (v x:E) (hp:x-1≠0) (hm:x+1≠0) (hf:F v x=0): U₂ x (1)=constants v 2+∑ j:Fin 6, (matrixC j 2:E)*poles x j:=by
  have h:U₂ x (1)=constants v 2+∑ j:Fin 6, (matrixC j 2:E)*poles x j+(0):=by
    simp only [U₂,(nz x hp hm).1]
    simp [P₁,P₂,c0,c1,c2,c3,F,P,Q,constants,matrixC,poles,pole,Fin.sum_univ_succ,sub_neg_eq_add]
    field_simp [hp,hm] <;> ring
  simpa [hf] using h
private theorem col3 (v x:E) (hp:x-1≠0) (hm:x+1≠0) (hf:F v x=0): U₂ x (-1)=constants v 3+∑ j:Fin 6, (matrixC j 3:E)*poles x j:=by
  have h:U₂ x (-1)=constants v 3+∑ j:Fin 6, (matrixC j 3:E)*poles x j+(0):=by
    simp only [U₂,(nz x hp hm).2]
    simp [P₁,P₂,c0,c1,c2,c3,F,P,Q,constants,matrixC,poles,pole,Fin.sum_univ_succ,sub_neg_eq_add]
    field_simp [hp,hm] <;> ring
  simpa [hf] using h
private theorem col4 (v x:E) (hp:x-1≠0) (hm:x+1≠0) (hf:F v x=0): U₃ x (1)=constants v 4+∑ j:Fin 6, (matrixC j 4:E)*poles x j:=by
  have h:U₃ x (1)=constants v 4+∑ j:Fin 6, (matrixC j 4:E)*poles x j+(0):=by
    simp only [U₃,(nz x hp hm).1]
    simp [P₁,P₂,c0,c1,c2,c3,F,P,Q,constants,matrixC,poles,pole,Fin.sum_univ_succ,sub_neg_eq_add]
    field_simp [hp,hm] <;> ring
  simpa [hf] using h
private theorem col5 (v x:E) (hp:x-1≠0) (hm:x+1≠0) (hf:F v x=0): U₃ x (-1)=constants v 5+∑ j:Fin 6, (matrixC j 5:E)*poles x j:=by
  have h:U₃ x (-1)=constants v 5+∑ j:Fin 6, (matrixC j 5:E)*poles x j+(-3*F v x/(8*(x-1)^3*(x+1)^3)):=by
    simp only [U₃,(nz x hp hm).2]
    simp [P₁,P₂,c0,c1,c2,c3,F,P,Q,constants,matrixC,poles,pole,Fin.sum_univ_succ,sub_neg_eq_add]
    field_simp [hp,hm] <;> ring
  simpa [hf] using h
theorem incidence_matrix (v x a b c:E) (hp:x-1≠0) (hm:x+1≠0) (hf:F v x=0)
    (h0:c0 x= -c3 x*a*b*c) (h1:c1 x=c3 x*(a*b+b*c+c*a)) (h2:c2 x= -c3 x*(a+b+c)) (i:Fin 6):
    poles a i+poles b i+poles c i=constants v i+∑ j:Fin 6, (matrixC j i:E)*poles x j:=by
  have n1:Inc x 1≠0:=by intro h;have z:=(nz x hp hm).1;rw [P₀,h,neg_zero] at z;exact (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hp)) hm) z.symm
  have n2:Inc x (-1)≠0:=by intro h; have z:=(nz x hp hm).2;rw [P₀,h,neg_zero] at z;exact (mul_ne_zero (mul_ne_zero (by norm_num) hp) hm) z.symm
  obtain ⟨p1,p2,p3⟩:=trace x 1 a b c n1 h0 h1 h2
  obtain ⟨m1,m2,m3⟩:=trace x (-1) a b c n2 h0 h1 h2
  fin_cases i
  · simpa [poles,pole] using (p1).trans (col0 v x hp hm hf)
  · simpa [poles,pole] using (m1).trans (col1 v x hp hm hf)
  · simpa [poles,pole] using (p2).trans (col2 v x hp hm hf)
  · simpa [poles,pole] using (m2).trans (col3 v x hp hm hf)
  · simpa [poles,pole] using (p3).trans (col4 v x hp hm hf)
  · simpa [poles,pole] using (m3).trans (col5 v x hp hm hf)
end MO430497.SepticPoleAction
end

-- SepticSchur
section
namespace MO430497.SepticSchur
open Matrix SepticPencil
variable {F:Type*} [Field F] [CharZero F]
def B (m h:F):Matrix (Fin 6) (Fin 6) F:=!![7*(10*m+13)/16,-7*(3*m+7)/8,(24*h*m^2-48*h-735*m-910)/64,7*(m+4)/16,-(408*h*m^2-816*h-7371*m-8855)/256,(12*h*m^2-24*h-49*m-161)/16;
    -7*(3*m+7)/8,7*(4*m-1)/4,35*(5*m+16)/32,(24*h*m^2-48*h-21*m+14)/8,(24*h*m^2-48*h-1484*m-5887)/128,-(48*h*m^2-96*h-112*m+63)/8;
    (24*h*m^2-48*h-735*m-910)/64,35*(5*m+16)/32,-(480*h*m^2-960*h-8246*m-8351)/256,-7*(29*m+11)/64,(3232*h*m^2-6464*h-42420*m-38997)/512,-3*(120*h*m^2-240*h-266*m-1183)/128;
    7*(m+4)/16,(24*h*m^2-48*h-21*m+14)/8,-7*(29*m+11)/64,-(96*h*m^2-192*h-112*m+91)/16,-(36*h*m^2-72*h-1197*m-35)/128,(584*h*m^2-1168*h-301*m+217)/32;
    -(408*h*m^2-816*h-7371*m-8855)/256,(24*h*m^2-48*h-1484*m-5887)/128,(3232*h*m^2-6464*h-42420*m-38997)/512,-(36*h*m^2-72*h-1197*m-35)/128,(384*h^2*m^3-480*h^2*m^2-768*h^2*m+960*h^2-281904*h*m^2+563808*h+3086069*m+2491601)/14336,-(288*h^2*m^3-192*h^2*m^2-576*h^2*m+384*h^2-13272*h*m^2+26544*h+22197*m+129605)/1792;
    (12*h*m^2-24*h-49*m-161)/16,-(48*h*m^2-96*h-112*m+63)/8,-3*(120*h*m^2-240*h-266*m-1183)/128,(584*h*m^2-1168*h-301*m+217)/32,-(288*h^2*m^3-192*h^2*m^2-576*h^2*m+384*h^2-13272*h*m^2+26544*h+22197*m+129605)/1792,(768*h^2*m^3+384*h^2*m^2-1536*h^2*m-768*h^2-15792*h*m^2+31584*h+15190*m-11515)/448]
def J (m:F):Matrix (Fin 2) (Fin 2) F:=!![7*(10*m+13)/16,-7*(3*m+7)/8;
    -7*(3*m+7)/8,7*(4*m-1)/4]
def T2 (m:F):Matrix (Fin 4) (Fin 4) F:=!![-9*(4*m-1)*(m^2-2)/868,-9*(3*m+7)*(m^2-2)/217,9*(65*m-24)*(m^2-2)/3472,9*(8*m+29)*(m^2-2)/434;
    -9*(3*m+7)*(m^2-2)/217,-36*(10*m+13)*(m^2-2)/217,9*(41*m+106)*(m^2-2)/868,18*(37*m+45)*(m^2-2)/217;
    9*(65*m-24)*(m^2-2)/3472,9*(41*m+106)*(m^2-2)/868,-3*(3068*m-1387)*(m^2-2)/13888,-3*(195*m+641)*(m^2-2)/868;
    9*(8*m+29)*(m^2-2)/434,18*(37*m+45)*(m^2-2)/217,-3*(195*m+641)*(m^2-2)/868,-3*(296*m+391)*(m^2-2)/217]
set_option maxHeartbeats 3200000 in
private theorem row0 (m e h:F) (hq:e^2=m^2-2) (j:Fin 6):
    (m+e)*SepticGramData.G (h*e) 0 j+(m-e)*SepticGramData.G (-(h*e)) 0 j+(∑ u:Fin 6, (SepticPoleAction.matrixC u j:F)*(SepticGramData.G (h*e) 0 u+SepticGramData.G (-(h*e)) 0 u))=2*B m h 0 j:=by
  fin_cases j
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> ring
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> ring
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> linear_combination (3*h/4)*hq
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> ring
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> linear_combination (-51*h/16)*hq
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> linear_combination (3*h/2)*hq
set_option maxHeartbeats 3200000 in
private theorem row1 (m e h:F) (hq:e^2=m^2-2) (j:Fin 6):
    (m+e)*SepticGramData.G (h*e) 1 j+(m-e)*SepticGramData.G (-(h*e)) 1 j+(∑ u:Fin 6, (SepticPoleAction.matrixC u j:F)*(SepticGramData.G (h*e) 1 u+SepticGramData.G (-(h*e)) 1 u))=2*B m h 1 j:=by
  fin_cases j
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> ring
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> ring
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> ring
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> linear_combination (6*h)*hq
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> linear_combination (3*h/8)*hq
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> linear_combination (-12*h)*hq
set_option maxHeartbeats 3200000 in
private theorem row2 (m e h:F) (hq:e^2=m^2-2) (j:Fin 6):
    (m+e)*SepticGramData.G (h*e) 2 j+(m-e)*SepticGramData.G (-(h*e)) 2 j+(∑ u:Fin 6, (SepticPoleAction.matrixC u j:F)*(SepticGramData.G (h*e) 2 u+SepticGramData.G (-(h*e)) 2 u))=2*B m h 2 j:=by
  fin_cases j
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> linear_combination (3*h/4)*hq
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> ring
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> linear_combination (-15*h/4)*hq
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> ring
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> linear_combination (101*h/8)*hq
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> linear_combination (-45*h/8)*hq
set_option maxHeartbeats 3200000 in
private theorem row3 (m e h:F) (hq:e^2=m^2-2) (j:Fin 6):
    (m+e)*SepticGramData.G (h*e) 3 j+(m-e)*SepticGramData.G (-(h*e)) 3 j+(∑ u:Fin 6, (SepticPoleAction.matrixC u j:F)*(SepticGramData.G (h*e) 3 u+SepticGramData.G (-(h*e)) 3 u))=2*B m h 3 j:=by
  fin_cases j
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> ring
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> linear_combination (6*h)*hq
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> ring
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> linear_combination (-12*h)*hq
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> linear_combination (-9*h/16)*hq
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> linear_combination (73*h/2)*hq
set_option maxHeartbeats 3200000 in
private theorem row4 (m e h:F) (hq:e^2=m^2-2) (j:Fin 6):
    (m+e)*SepticGramData.G (h*e) 4 j+(m-e)*SepticGramData.G (-(h*e)) 4 j+(∑ u:Fin 6, (SepticPoleAction.matrixC u j:F)*(SepticGramData.G (h*e) 4 u+SepticGramData.G (-(h*e)) 4 u))=2*B m h 4 j:=by
  fin_cases j
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> linear_combination (-51*h/16)*hq
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> linear_combination (3*h/8)*hq
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> linear_combination (101*h/8)*hq
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> linear_combination (-9*h/16)*hq
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> linear_combination (3*h*(8*h*m-10*h-5873)/448)*hq
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> linear_combination (-3*h*(12*h*m-8*h-553)/112)*hq
set_option maxHeartbeats 3200000 in
private theorem row5 (m e h:F) (hq:e^2=m^2-2) (j:Fin 6):
    (m+e)*SepticGramData.G (h*e) 5 j+(m-e)*SepticGramData.G (-(h*e)) 5 j+(∑ u:Fin 6, (SepticPoleAction.matrixC u j:F)*(SepticGramData.G (h*e) 5 u+SepticGramData.G (-(h*e)) 5 u))=2*B m h 5 j:=by
  fin_cases j
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> linear_combination (3*h/2)*hq
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> linear_combination (-12*h)*hq
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> linear_combination (-45*h/8)*hq
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> linear_combination (73*h/2)*hq
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> linear_combination (-3*h*(12*h*m-8*h-553)/112)*hq
  · simp [B,SepticGramData.G,SepticPoleAction.matrixC,Fin.sum_univ_succ] <;> linear_combination (3*h*(16*h*m+8*h-329)/14)*hq
theorem actual (m e h:F) (hq:e^2=m^2-2) (i j:Fin 6):
    (m+e)*SepticGramData.G (h*e) i j+(m-e)*SepticGramData.G (-(h*e)) i j+(∑ u:Fin 6, (SepticPoleAction.matrixC u j:F)*(SepticGramData.G (h*e) i u+SepticGramData.G (-(h*e)) i u))=2*B m h i j:=by
  fin_cases i
  · exact row0 m e h hq j
  · exact row1 m e h hq j
  · exact row2 m e h hq j
  · exact row3 m e h hq j
  · exact row4 m e h hq j
  · exact row5 m e h hq j
end MO430497.SepticSchur
end

-- GramBasisIsometry
section
namespace MO430497.GramBasisIsometry
open FanoNormPublic FanoSpinAug FanoPolarSpin Matrix SepticSchur
variable {F:Type*} [Field F] [CharZero F]
private theorem dotSum (x y:Fin 7→F):dot7 x y=∑ i,x i*y i:=by simp [dot7,Fin.sum_univ_succ];ring
theorem gram_apply (l:F) (B:Module.Basis (Fin 6) F (Aug F)) (c:Fin 6→F):
    bigQ l (B.equivFun.symm c)=∑ i, ∑ j,c i*(c j*(l*dot7 (B i) (B j))):=by
  rw [big_eq,dotSum]
  have hc:(B.equivFun.symm c).val=fun k=>∑ i,c i*(B i).val k:=by
    funext k
    rw [Module.Basis.equivFun_symm_apply]
    simp only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [hc]
  simp only [dotSum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro k _
  ring
noncomputable def iso (l m h:F) (Y:Module.Basis (Fin 6) F (Aug F)) (gram:∀ i j,l*dot7 (Y i) (Y j)=2*B m h i j):
    ((2:F) • (B m h).toQuadraticForm').IsometryEquiv (bigQ l) where
  toLinearEquiv:=Y.equivFun.symm
  map_app' x:=by
    change bigQ l (Y.equivFun.symm x)=_
    rw [gram_apply,QuadraticMap.smul_apply,smul_eq_mul]
    change _=2*(Matrix.toLinearMap₂' F (B m h)) x x
    simp only [Matrix.toLinearMap₂'_apply,smul_eq_mul,Finset.mul_sum,gram]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    ring
end MO430497.GramBasisIsometry
end

-- FastSchurBase
section
namespace MO430497.SchurTransport
open Matrix SepticSchur SepticPencil
variable {F:Type*} [Field F] [CharZero F]
abbrev Mat (F:Type*) := Matrix (Fin 10) (Fin 10) F
set_option maxHeartbeats 2000000 in
def S (m h:F):Mat F:=!![1,0,3*(32*h*m-8*h-805)/868,(72*h*m+168*h-35)/217,-3*(65*h*m-24*h-1043)/434,-4*(24*h*m+87*h-35)/217,0,0,0,0;
    0,1,(72*h*m+168*h-455)/1736,3*(80*h*m+104*h-63)/434,-(984*h*m+2544*h-7273)/6944,-(444*h*m+540*h-973)/434,0,0,0,0;
    0,0,1,0,0,0,0,0,0,0;
    0,0,0,1,0,0,0,0,0,0;
    0,0,0,0,1,0,0,0,0,0;
    0,0,0,0,0,1,0,0,0,0;
    0,0,h,0,0,0,1,0,0,0;
    0,0,0,h,0,0,0,1,0,0;
    0,0,0,0,h,0,0,0,1,0;
    0,0,0,0,0,h,0,0,0,1]
set_option maxHeartbeats 2000000 in
def Sinv (m h:F):Mat F:=!![1,0,-3*(32*h*m-8*h-805)/868,-(72*h*m+168*h-35)/217,3*(65*h*m-24*h-1043)/434,4*(24*h*m+87*h-35)/217,0,0,0,0;
    0,1,-(72*h*m+168*h-455)/1736,-3*(80*h*m+104*h-63)/434,(984*h*m+2544*h-7273)/6944,(444*h*m+540*h-973)/434,0,0,0,0;
    0,0,1,0,0,0,0,0,0,0;
    0,0,0,1,0,0,0,0,0,0;
    0,0,0,0,1,0,0,0,0,0;
    0,0,0,0,0,1,0,0,0,0;
    0,0,-h,0,0,0,1,0,0,0;
    0,0,0,-h,0,0,0,1,0,0;
    0,0,0,0,-h,0,0,0,1,0;
    0,0,0,0,0,-h,0,0,0,1]
set_option maxHeartbeats 2000000 in
def mid (m h:F):Mat F:=!![7*(10*m+13)/16,-7*(3*m+7)/8,(24*h*m^2-48*h-735*m-910)/64,7*(m+4)/16,-(408*h*m^2-816*h-7371*m-8855)/256,(12*h*m^2-24*h-49*m-161)/16,0,0,0,0;
    -7*(3*m+7)/8,7*(4*m-1)/4,35*(5*m+16)/32,(24*h*m^2-48*h-21*m+14)/8,(24*h*m^2-48*h-1484*m-5887)/128,-(48*h*m^2-96*h-112*m+63)/8,0,0,0,0;
    0,0,-(2304*h^2*m^3-576*h^2*m^2-4608*h^2*m+1152*h^2-11760*h*m^2+23520*h-93982*m+130683)/55552,-(1728*h^2*m^3+4032*h^2*m^2-3456*h^2*m-8064*h^2-11760*h*m^2+23520*h+36701*m-57281)/13888,(37440*h^2*m^3-13824*h^2*m^2-74880*h^2*m+27648*h^2-172480*h*m^2+344960*h-1284535*m+1781542)/222208,(4608*h^2*m^3+16704*h^2*m^2-9216*h^2*m-33408*h^2-70560*h*m^2+141120*h+38416*m-64827)/27776,-9*h*(4*m-1)*(m^2-2)/868,-9*h*(3*m+7)*(m^2-2)/217,9*h*(65*m-24)*(m^2-2)/3472,9*h*(8*m+29)*(m^2-2)/434;
    0,0,-(1728*h^2*m^3+4032*h^2*m^2-3456*h^2*m-8064*h^2-11760*h*m^2+23520*h+36701*m-57281)/13888,-(5760*h^2*m^3+7488*h^2*m^2-11520*h^2*m-14976*h^2+11760*h*m^2-23520*h-20580*m+16121)/3472,(23616*h^2*m^3+61056*h^2*m^2-47232*h^2*m-122112*h^2-199920*h*m^2+399840*h+497007*m-787528)/55552,(21312*h^2*m^3+25920*h^2*m^2-42624*h^2*m-51840*h^2+62720*h*m^2-125440*h-26411*m+12005)/6944,-9*h*(3*m+7)*(m^2-2)/217,-36*h*(10*m+13)*(m^2-2)/217,9*h*(41*m+106)*(m^2-2)/868,18*h*(37*m+45)*(m^2-2)/217;
    0,0,(37440*h^2*m^3-13824*h^2*m^2-74880*h^2*m+27648*h^2-172480*h*m^2+344960*h-1284535*m+1781542)/222208,(23616*h^2*m^3+61056*h^2*m^2-47232*h^2*m-122112*h^2-199920*h*m^2+399840*h+497007*m-787528)/55552,-(589056*h^2*m^3-266304*h^2*m^2-1178112*h^2*m+532608*h^2-2598960*h*m^2+5197920*h-17618538*m+24362947)/888832,-(37440*h^2*m^3+123072*h^2*m^2-74880*h^2*m-246144*h^2-493920*h*m^2+987840*h+276115*m-470596)/55552,9*h*(65*m-24)*(m^2-2)/3472,9*h*(41*m+106)*(m^2-2)/868,-3*h*(3068*m-1387)*(m^2-2)/13888,-3*h*(195*m+641)*(m^2-2)/868;
    0,0,(4608*h^2*m^3+16704*h^2*m^2-9216*h^2*m-33408*h^2-70560*h*m^2+141120*h+38416*m-64827)/27776,(21312*h^2*m^3+25920*h^2*m^2-42624*h^2*m-51840*h^2+62720*h*m^2-125440*h-26411*m+12005)/6944,-(37440*h^2*m^3+123072*h^2*m^2-74880*h^2*m-246144*h^2-493920*h*m^2+987840*h+276115*m-470596)/55552,-(56832*h^2*m^3+75072*h^2*m^2-113664*h^2*m-150144*h^2+129360*h*m^2-258720*h-62426*m+21609)/13888,9*h*(8*m+29)*(m^2-2)/434,18*h*(37*m+45)*(m^2-2)/217,-3*h*(195*m+641)*(m^2-2)/868,-3*h*(296*m+391)*(m^2-2)/217;
    0,0,0,0,0,0,9*(4*m-1)*(m^2-2)/868,9*(3*m+7)*(m^2-2)/217,-9*(65*m-24)*(m^2-2)/3472,-9*(8*m+29)*(m^2-2)/434;
    0,0,0,0,0,0,9*(3*m+7)*(m^2-2)/217,36*(10*m+13)*(m^2-2)/217,-9*(41*m+106)*(m^2-2)/868,-18*(37*m+45)*(m^2-2)/217;
    0,0,0,0,0,0,-9*(65*m-24)*(m^2-2)/3472,-9*(41*m+106)*(m^2-2)/868,3*(3068*m-1387)*(m^2-2)/13888,3*(195*m+641)*(m^2-2)/868;
    0,0,0,0,0,0,-9*(8*m+29)*(m^2-2)/434,-18*(37*m+45)*(m^2-2)/217,3*(195*m+641)*(m^2-2)/868,3*(296*m+391)*(m^2-2)/217]
set_option maxHeartbeats 2000000 in
def left (m h:F):Mat F:=fun i j=>
  if hi:i.val<6 then
    if hj:j.val<6 then B m h ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 0
  else if hj:j.val<6 then 0 else (-T2 m) ⟨i.val-6,by omega⟩ ⟨j.val-6,by omega⟩
set_option maxHeartbeats 2000000 in
def right (m h:F):Mat F:=fun i j=>
  if hi:i.val<2 then
    if hj:j.val<2 then J m ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 0
  else if hj:j.val<2 then 0 else (L0 m+h • L m) ⟨i.val-2,by omega⟩ ⟨j.val-2,by omega⟩
set_option maxHeartbeats 2000000 in
theorem dotSum (A B:Matrix (Fin 10) (Fin 10) F) (i j:Fin 10):(A*B) i j=
A i 0*B 0 j+(A i 1*B 1 j+(A i 2*B 2 j+(A i 3*B 3 j+(A i 4*B 4 j+(A i 5*B 5 j+(A i 6*B 6 j+(A i 7*B 7 j+(A i 8*B 8 j+(A i 9*B 9 j))))))))):=by simp [Matrix.mul_apply,Fin.sum_univ_succ]
end MO430497.SchurTransport
end

-- SepticFrameNaturality
section
namespace MO430497.SepticFrameNaturality
open SepticSchur SchurTransport
variable {F E:Type*} [Field F] [Field E] [CharZero F] [CharZero E] (φ:F→+*E)
set_option maxHeartbeats 3200000 in
theorem mB (m h:F) (i j:Fin 6):φ (B m h i j)=B (φ m) (φ h) i j:=by
  fin_cases i <;> fin_cases j <;> simp [B,map_ofNat,map_div₀] <;> rfl
set_option maxHeartbeats 3200000 in
theorem mT (m:F) (i j:Fin 4):φ (T2 m i j)=T2 (φ m) i j:=by
  fin_cases i <;> fin_cases j <;> simp [T2,map_ofNat,map_div₀] <;> rfl
end MO430497.SepticFrameNaturality
end

-- CliffordDimension
section
namespace MO430497.CliffordDimension
open CliffordAlgebra Module
variable {F V:Type*} [Field F] [CharZero F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
noncomputable def basis (Q:QuadraticForm F V):
    Basis (Finset (Fin (finrank F V))) F (CliffordAlgebra Q):=by
  letI : Invertible (2:F):=invertibleOfNonzero two_ne_zero
  exact (Module.finBasis F V).ExteriorAlgebra.map (CliffordAlgebra.equivExterior Q).symm
theorem finite (Q:QuadraticForm F V):FiniteDimensional F (CliffordAlgebra Q):=
  Module.Finite.of_basis (basis Q)
theorem dim (Q:QuadraticForm F V):finrank F (CliffordAlgebra Q)=2^finrank F V:=by
  rw [finrank_eq_card_basis (basis Q)];simp
end MO430497.CliffordDimension
end

-- CliffordHyperbolicDouble
section
namespace MO430497.CliffordHyperbolicDouble
open CliffordAlgebra Matrix Module
variable {F V:Type*} [Field F] [CharZero F] [AddCommGroup V] [Module F V]
def H (F:Type*) [Field F]:QuadraticForm F (F×F):=QuadraticMap.linMulLin (LinearMap.fst F F F) (LinearMap.snd F F F)
variable (Q:QuadraticForm F V)
private abbrev A:=CliffordAlgebra Q
private abbrev M:=Matrix (Fin 2) (Fin 2) (A Q)
private def vmap:(V×(F×F))→ₗ[F] M Q where
  toFun x:= !![ι Q x.1,algebraMap F _ x.2.1;algebraMap F _ x.2.2,-ι Q x.1]
  map_add' x y:=by ext i j; fin_cases i <;> fin_cases j <;> simp <;> abel
  map_smul' r x:=by ext i j;fin_cases i <;> fin_cases j <;> simp [Algebra.smul_def]
private theorem vsq (x:V×(F×F)):vmap Q x*vmap Q x=algebraMap F _ ((Q.prod (H F)) x):=by
  have h1:ι Q x.1*algebraMap F (A Q) x.2.1=algebraMap F _ x.2.1*ι Q x.1:=(Algebra.commutes ..).symm
  have h2:ι Q x.1*algebraMap F (A Q) x.2.2=algebraMap F _ x.2.2*ι Q x.1:=(Algebra.commutes ..).symm
  ext i j;fin_cases i <;> fin_cases j <;> simp [vmap,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.algebraMap_matrix_apply,QuadraticMap.prod_apply,H,ι_sq_scalar,h1,h2,←map_mul,add_comm,mul_comm x.2.1]
noncomputable def hom:CliffordAlgebra (Q.prod (H F))→ₐ[F] M Q:=CliffordAlgebra.lift _ ⟨vmap Q,vsq Q⟩
private theorem gen (x:V×(F×F)):hom Q (ι _ x)=vmap Q x:=by simp [hom]
private abbrev e11 (a:A Q):M Q:= !![a,0;0,0]
private abbrev e12 (a:A Q):M Q:= !![0,a;0,0]
private abbrev e21 (a:A Q):M Q:= !![0,0;a,0]
private abbrev e22 (a:A Q):M Q:= !![0,0;0,a]
private theorem s12:e12 Q 1∈(hom Q).range:=by refine ⟨ι _ (0,1,0),?_⟩;change hom Q (ι _ _) = _;rw [gen];(ext i j;fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,e11,e12,e21,e22,vmap,Matrix.algebraMap_matrix_apply])
private theorem s21:e21 Q 1∈(hom Q).range:=by refine ⟨ι _ (0,0,1),?_⟩;change hom Q (ι _ _) = _;rw [gen];(ext i j;fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,e11,e12,e21,e22,vmap,Matrix.algebraMap_matrix_apply])
private theorem s11(a:A Q):e11 Q a∈(hom Q).range:=by
  have h:e11 Q 1∈(hom Q).range:=by
    convert (hom Q).range.mul_mem (s12 Q) (s21 Q) using 1;(ext i j;fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,e11,e12,e21,e22,vmap,Matrix.algebraMap_matrix_apply])
  induction a using CliffordAlgebra.induction with
  | algebraMap t=>
    convert (hom Q).range.mul_mem ((hom Q).range.algebraMap_mem t) h using 1;(ext i j;fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,e11,e12,e21,e22,vmap,Matrix.algebraMap_matrix_apply])
  | ι x=>
    have hx:vmap Q (x,0,0)∈(hom Q).range:=⟨_,gen _ _⟩
    convert (hom Q).range.mul_mem hx h using 1;(ext i j;fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,e11,e12,e21,e22,vmap,Matrix.algebraMap_matrix_apply])
  | add x y hx hy=>convert (hom Q).range.add_mem hx hy using 1;(ext i j;fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,e11,e12,e21,e22,vmap,Matrix.algebraMap_matrix_apply])
  | mul x y hx hy=>convert (hom Q).range.mul_mem hx hy using 1;(ext i j;fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,e11,e12,e21,e22,vmap,Matrix.algebraMap_matrix_apply])
theorem onto:Function.Surjective (hom Q):=by
  intro a
  change a∈(hom Q).range
  have h12(x:A Q):e12 Q x∈(hom Q).range:=by convert (hom Q).range.mul_mem (s11 Q x) (s12 Q) using 1;(ext i j;fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,e11,e12,e21,e22,vmap,Matrix.algebraMap_matrix_apply])
  have h21(x:A Q):e21 Q x∈(hom Q).range:=by convert (hom Q).range.mul_mem (s21 Q) (s11 Q x) using 1;(ext i j;fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,e11,e12,e21,e22,vmap,Matrix.algebraMap_matrix_apply])
  have h22(x:A Q):e22 Q x∈(hom Q).range:=by convert (hom Q).range.mul_mem (s21 Q) (h12 x) using 1;(ext i j;fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,e11,e12,e21,e22,vmap,Matrix.algebraMap_matrix_apply])
  convert (hom Q).range.add_mem ((hom Q).range.add_mem (s11 Q (a 0 0)) (h12 (a 0 1))) ((hom Q).range.add_mem (h21 (a 1 0)) (h22 (a 1 1))) using 1
  (ext i j;fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,e11,e12,e21,e22,vmap,Matrix.algebraMap_matrix_apply])
variable [FiniteDimensional F V]
noncomputable def equiv:CliffordAlgebra (Q.prod (H F)) ≃ₐ[F] M Q:=by
  letI := CliffordDimension.finite Q
  letI := CliffordDimension.finite (Q.prod (H F))
  apply AlgEquiv.ofBijective (hom Q)
  have hd:finrank F (CliffordAlgebra (Q.prod (H F))) = finrank F (M Q):=by
    rw [CliffordDimension.dim,Module.finrank_matrix,CliffordDimension.dim,Module.finrank_prod,Module.finrank_prod]
    simp [pow_add];ring
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f:=(hom Q).toLinearMap)).mpr (onto Q),onto Q⟩
end MO430497.CliffordHyperbolicDouble
end

-- CliffordHyperbolicSplit
section
namespace MO430497.CliffordHyperbolicSplit
open CliffordAlgebra QuadraticForm Matrix Module
variable (F:Type*) [Field F] [CharZero F]
private noncomputable def d1:(dualProd F F).IsometryEquiv (CliffordHyperbolicDouble.H F) where
  toLinearEquiv:=(LinearMap.ringLmapEquivSelf F F F).prodCongr (LinearEquiv.refl F F)
  map_app' x:=by
    change (x.1 1)*x.2=x.1 x.2
    calc _=x.2*(x.1 1):=mul_comm _ _
         _=x.1 (x.2*1):=(x.1.map_smul x.2 (1:F)).symm
         _=_:=by rw [mul_one]
private noncomputable def splitN (n:ℕ):(Fin (n+1)→F) ≃ₗ[F] ((Fin n→F)×F):=
  ((LinearEquiv.piCongrLeft F (fun _=>F) (finSuccEquiv n)).trans (LinearEquiv.piOptionEquivProd F)).trans (LinearEquiv.prodComm F _ _)
private theorem zero : Nonempty (CliffordAlgebra (dualProd F (Fin 0→F)) ≃ₐ[F] F):=by
  let Q:=dualProd F (Fin 0→F)
  letI : Invertible (2:F):=invertibleOfNonzero two_ne_zero
  letI := CliffordDimension.finite Q
  let f:=Algebra.ofId F (CliffordAlgebra Q)
  have h:finrank F F=finrank F (CliffordAlgebra Q):=by rw [CliffordDimension.dim];simp [Module.finrank_prod,Subspace.dual_finrank_eq]
  have hi:Function.Injective f:=(algebraMap F (CliffordAlgebra Q)).injective
  exact ⟨(AlgEquiv.ofBijective f ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h (f:=f.toLinearMap)).mp hi⟩).symm⟩
theorem split_n (n:ℕ):∃ d:ℕ,0<d ∧ Nonempty (CliffordAlgebra (dualProd F (Fin n→F)) ≃ₐ[F] Matrix (Fin d) (Fin d) F):=by
  induction n with
  | zero=>
    obtain ⟨e⟩:=zero F
    let f:=Algebra.ofId F (Matrix (Fin 1) (Fin 1) F)
    have hi:Function.Injective f:=(algebraMap F _).injective
    have h:finrank F F=finrank F (Matrix (Fin 1) (Fin 1) F):=by rw [Module.finrank_matrix];simp
    exact ⟨1,by decide,⟨e.trans (AlgEquiv.ofBijective f ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h (f:=f.toLinearMap)).mp hi⟩)⟩⟩
  | succ n ih=>
    obtain ⟨d,hd,⟨e⟩⟩:=ih
    let a:=QuadraticForm.dualProdIsometry (splitN F n)
    let b:=QuadraticForm.dualProdProdIsometry (R:=F) (M:=Fin n→F) (N:=F)
    let c:=(QuadraticMap.IsometryEquiv.refl (dualProd F (Fin n→F))).prod (d1 F)
    let f:=(CliffordAlgebra.equivOfIsometry ((a.trans b).trans c)).trans (CliffordHyperbolicDouble.equiv _)
    let g:=(e.mapMatrix (m:=Fin 2)).trans (Matrix.compAlgEquiv (Fin 2) (Fin d) F F)
    exact ⟨2*d,by omega,⟨(f.trans g).trans (Matrix.reindexAlgEquiv F F finProdFinEquiv)⟩⟩
theorem split {V:Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]:
    ∃ d:ℕ,0<d ∧ Nonempty (CliffordAlgebra (dualProd F V) ≃ₐ[F] Matrix (Fin d) (Fin d) F):=by
  obtain ⟨d,hd,⟨e⟩⟩:=split_n F (finrank F V)
  exact ⟨d,hd,⟨(CliffordAlgebra.equivOfIsometry (dualProdIsometry (Module.finBasis F V).equivFun)).trans e⟩⟩
theorem azumaya {V:Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]:
    IsAzumaya F (CliffordAlgebra (dualProd F V)):=by
  obtain ⟨d,hd,⟨e⟩⟩:=split (V:=V) F
  letI:Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  letI:=IsAzumaya.matrix F (Fin d)
  exact IsAzumaya.of_AlgEquiv F _ _ e.symm
end MO430497.CliffordHyperbolicSplit
end

-- StabilizedCliffordAzumaya
section
namespace MO430497.StabilizedCliffordAzumaya
open CliffordAlgebra Module QuadraticForm
variable {F V:Type*} [Field F] [CharZero F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable [Invertible (2:F)] (Q:QuadraticForm F V) (hinj:Function.Injective Q.associated)
include hinj
private theorem inj : Function.Injective (QuadraticForm.toDualProd Q):=by
  change Function.Injective ((QuadraticForm.toDualProd Q).toLinearMap)
  rw [←LinearMap.ker_eq_bot]
  apply (LinearMap.ker_eq_bot').mpr
  intro x hx
  have h1:=congrArg Prod.fst hx
  have h2:=congrArg Prod.snd hx
  change Q.associated x.1 + Q.associated x.2=0 at h1
  change x.1-x.2=0 at h2
  have hr := sub_eq_zero.mp h2
  rw [hr,←map_add,←(map_zero Q.associated)] at h1
  have h:=hinj h1
  have hx2:x.2=0:=by
    rw [←two_smul F] at h
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  exact Prod.ext (hr.trans hx2) hx2
noncomputable def hyper:(Q.prod (-Q)).IsometryEquiv (dualProd F V) where
  toLinearEquiv:=LinearEquiv.ofBijective (toDualProd Q).toLinearMap ⟨inj Q hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank F (V×V)=finrank F (Dual F V×V) by simp [Module.finrank_prod,Subspace.dual_finrank_eq])
    (f:=(toDualProd Q).toLinearMap)).mp (inj Q hinj)⟩
  map_app' x:=(toDualProd Q).map_app x
theorem azumaya:IsAzumaya F (CliffordAlgebra (Q.prod (-Q))):=by
  letI:=CliffordHyperbolicSplit.azumaya (V:=V) F
  exact IsAzumaya.of_AlgEquiv F _ _ (CliffordAlgebra.equivOfIsometry (hyper Q hinj)).symm
end MO430497.StabilizedCliffordAzumaya
end

-- FanoAugNondegenerate
section
namespace MO430497.FanoAugNondegenerate
open FanoNormPublic FanoSpinAug FanoPolarSpin
variable {F:Type*} [Field F] [CharZero F] [Invertible (2:F)] (l:F)
private theorem associated (x y:Aug F):(bigQ l).associated x y=l*dot7 x y:=by
  rw [QuadraticMap.associated_apply,big_eq,big_eq,big_eq]
  simp [dot7,invOf_eq_inv,smul_eq_mul];ring
private theorem dot_ex (x:Aug F) (i j:Fin 7):dot7 (x:Fin 7→F) ((ex i j:Aug F):Fin 7→F)=x.val i-x.val j:=by
  fin_cases i <;> fin_cases j <;> simp [dot7,ex,Pi.single_apply,Fin.ext_iff] <;> ring
theorem inj (hl:l≠0):Function.Injective (bigQ l).associated:=by
  rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  have h (i:Fin 7):x.val i=x.val 0:=by
    have a:=DFunLike.congr_fun hx (ex i 0)
    rw [associated,dot_ex] at a
    exact sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_left hl)
  have a:=sumzero x
  simp only [add7,h] at a
  have hz:x.val 0=0:=by linear_combination a/7
  apply Subtype.ext;ext i;exact (h i).trans hz
end MO430497.FanoAugNondegenerate
end

-- StableAuxNonsingular
section
namespace MO430497.StableAuxNonsingular
open Matrix SepticSchur FanoSpinAug
variable {F:Type*} [Field F] [CharZero F]
def cof (m:F):Matrix (Fin 4) (Fin 4) F:=!![32*(388*m+229)/9,(390*m-407)/9,16*(65*m+36)/3,2*(47*m-29)/3;
 (390*m-407)/9,(104*m-179)/36,8*(4*m-5)/3,(13*m-18)/6;
 16*(65*m+36)/3,8*(4*m-5)/3,128*(2*m+1)/3,8*(3*m-2)/3;
 2*(47*m-29)/3,(13*m-18)/6,8*(3*m-2)/3,(4*m-5)/3]
set_option maxHeartbeats 3000000 in
theorem raw (m:F):T2 m*cof m=(m^2-2)^2 • (1:Matrix (Fin 4) (Fin 4) F):=by
  ext i j;fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_succ,T2,cof,one_apply,Fin.ext_iff] <;> ring
def mat (m:F):Matrix (Fin 4) (Fin 4) F:=(-2:F) • T2 m
theorem det_ne (m:F) (hm:m^2≠2):(mat m).det≠0:=by
  have eq:=congrArg Matrix.det (raw m)
  rw [det_mul,det_smul,det_one,mul_one] at eq
  have hh:(T2 m).det≠0:=by
    intro hz;rw [hz,zero_mul] at eq
    exact (pow_ne_zero _ (pow_ne_zero _ (sub_ne_zero.mpr hm))) eq.symm
  rw [mat,det_smul];exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hh
theorem symm (m:F):(mat m).IsSymm:=by ext i j;fin_cases i <;> fin_cases j <;> rfl
variable [Invertible (2:F)]
theorem aux (m:F) (hm:m^2≠2):Function.Injective (mat m).toQuadraticForm'.associated:=by
  have eq:(mat m).toQuadraticForm'.associated=(mat m).toBilin':=by
    apply QuadraticMap.associated_left_inverse;exact (Matrix.isSymm_toBilin'_iff_isSymm.mpr (symm m)).eq
  rw [eq,←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  apply ((LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ (det_ne m hm))).1
  intro y;exact DFunLike.congr_fun hx y
theorem prodInj {V W:Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {Q:QuadraticForm F V} {R:QuadraticForm F W} (hQ:Function.Injective Q.associated) (hR:Function.Injective R.associated):
    Function.Injective (Q.prod R).associated:=by
  rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  apply Prod.ext
  · apply hQ;ext y
    have hh:=DFunLike.congr_fun hx (y,0)
    simpa [QuadraticMap.associated_prod,LinearMap.compl₁₂_apply] using hh
  · apply hR;ext y
    have hh:=DFunLike.congr_fun hx (0,y)
    simpa [QuadraticMap.associated_prod,LinearMap.compl₁₂_apply] using hh
theorem azumaya (l m:F) (hl:l≠0) (hm:m^2≠2):
    let Q:=(bigQ l).prod (mat m).toQuadraticForm'
    IsAzumaya F (CliffordAlgebra (Q.prod (-Q))):=by
  apply StabilizedCliffordAzumaya.azumaya
  exact prodInj (FanoAugNondegenerate.inj l hl) (aux m hm)
end MO430497.StableAuxNonsingular
end

-- CliffordGradedPair
section
namespace MO430497.CliffordGradedPair
open CliffordAlgebra
variable {F V W V' W' : Type*} [Field F] [CharZero F]
  [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
  [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module F W']
  {Q : QuadraticForm F V} {Q' : QuadraticForm F V'} {R : QuadraticForm F W} {R' : QuadraticForm F W'}
private theorem homogeneous {x : CliffordAlgebra Q} (n : ZMod 2)
    (h : involute x = if n = 0 then x else -x) : x ∈ evenOdd Q n := by
  have htop : x ∈ evenOdd Q 0 ⊔ evenOdd Q 1 := by
    rw [(evenOdd_isCompl Q).sup_eq_top]; trivial
  obtain ⟨e,he,o,ho,rfl⟩ := Submodule.mem_sup.mp htop
  rw [map_add,involute_eq_of_mem_even he,involute_eq_of_mem_odd ho] at h
  fin_cases n
  · simp only [if_pos rfl] at h
    have hh : o + o = 0 := by
      have hh := add_left_cancel h
      exact (neg_eq_iff_add_eq_zero.mp hh)
    rw [← two_smul F] at hh
    rw [(smul_eq_zero.mp hh).resolve_left two_ne_zero,add_zero]
    exact he
  · simp only [one_ne_zero, if_false,neg_add] at h
    have hh : e + e = 0 := eq_neg_iff_add_eq_zero.mp (add_right_cancel h)
    rw [← two_smul F] at hh
    rw [(smul_eq_zero.mp hh).resolve_left two_ne_zero,zero_add]
    exact ho
private theorem image {f : CliffordAlgebra Q →ₐ[F] CliffordAlgebra Q'}
    (hf : involute.comp f = f.comp involute) (n : ZMod 2) (x : evenOdd Q n) :
    f x ∈ evenOdd Q' n := by
  apply homogeneous
  have h := DFunLike.congr_fun hf (x : CliffordAlgebra Q)
  change involute (f x) = f (involute x) at h
  rw [h]
  rcases (show n = 0 ∨ n = 1 from (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) n) with h0 | h1
  · subst n; rw [if_pos rfl,involute_eq_of_mem_even x.property]
  · subst n; rw [if_neg one_ne_zero,involute_eq_of_mem_odd x.property,map_neg]
noncomputable def combine
    (f : CliffordAlgebra Q →ₐ[F] CliffordAlgebra Q')
    (g : CliffordAlgebra R →ₐ[F] CliffordAlgebra R')
    (hf : involute.comp f = f.comp involute) (hg : involute.comp g = g.comp involute) :
    CliffordAlgebra (Q.prod R) →ₐ[F] CliffordAlgebra (Q'.prod R') :=
  (GradedTensorProduct.lift (evenOdd Q) (evenOdd R)
    ((CliffordAlgebra.map (.inl Q' R')).comp f) ((CliffordAlgebra.map (.inr Q' R')).comp g)
    (fun i j x y => map_mul_map_of_isOrtho_of_mem_evenOdd _ _ QuadraticMap.IsOrtho.inl_inr _ _
      (image hf i x) (image hg j y))).comp (ofProd Q R)
@[simp] theorem combine_left
    (f : CliffordAlgebra Q →ₐ[F] CliffordAlgebra Q')
    (g : CliffordAlgebra R →ₐ[F] CliffordAlgebra R') (hf hg) (x : CliffordAlgebra Q) :
    combine f g hf hg (CliffordAlgebra.map (.inl Q R) x) =
      CliffordAlgebra.map (.inl Q' R') (f x) := by
  suffices (combine f g hf hg).comp (CliffordAlgebra.map (.inl Q R)) =
      (CliffordAlgebra.map (.inl Q' R')).comp f from DFunLike.congr_fun this x
  ext v
  simp [combine]
  change _ * ((map (.inr Q' R')).comp g) 1 + ((map (.inl Q' R')).comp f) 1 * _ = _
  simp
@[simp] theorem combine_right
    (f : CliffordAlgebra Q →ₐ[F] CliffordAlgebra Q')
    (g : CliffordAlgebra R →ₐ[F] CliffordAlgebra R') (hf hg) (x : CliffordAlgebra R) :
    combine f g hf hg (CliffordAlgebra.map (.inr Q R) x) =
      CliffordAlgebra.map (.inr Q' R') (g x) := by
  suffices (combine f g hf hg).comp (CliffordAlgebra.map (.inr Q R)) =
      (CliffordAlgebra.map (.inr Q' R')).comp g from DFunLike.congr_fun this x
  ext v
  simp [combine]
  change _ * ((map (.inr Q' R')).comp g) 1 + ((map (.inl Q' R')).comp f) 1 * _ = _
  simp
end MO430497.CliffordGradedPair
end

-- CliffordPairEquiv
section
namespace MO430497.CliffordGradedPair
open CliffordAlgebra
variable {F V W V' W' : Type*} [Field F] [CharZero F]
  [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
  [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module F W']
  {Q : QuadraticForm F V} {Q' : QuadraticForm F V'} {R : QuadraticForm F W} {R' : QuadraticForm F W'}
private theorem back {f : CliffordAlgebra Q ≃ₐ[F] CliffordAlgebra Q'}
    (h : involute.comp f.toAlgHom = f.toAlgHom.comp involute) :
    involute.comp f.symm.toAlgHom = f.symm.toAlgHom.comp involute := by
  apply DFunLike.ext
  intro x
  apply f.injective
  have hh := DFunLike.congr_fun h (f.symm x)
  simpa using hh.symm
private theorem cancel (f : CliffordAlgebra Q ≃ₐ[F] CliffordAlgebra Q')
    (g : CliffordAlgebra R ≃ₐ[F] CliffordAlgebra R') (h j h' j') :
    (combine f.toAlgHom g.toAlgHom h j).comp (combine f.symm.toAlgHom g.symm.toAlgHom h' j') =
      AlgHom.id F (CliffordAlgebra (Q'.prod R')) := by
  apply CliffordAlgebra.hom_ext; apply LinearMap.ext
  rintro ⟨v,w⟩
  have he : ι (Q'.prod R') (v,w) = map (.inl Q' R') (ι _ v) + map (.inr Q' R') (ι _ w) := by
    rw [map_apply_ι,map_apply_ι,← map_add];congr 1;ext <;> simp
  change combine f.toAlgHom g.toAlgHom h j (combine f.symm.toAlgHom g.symm.toAlgHom h' j' (ι _ (v,w))) = ι _ (v,w)
  rw [he]; simp only [map_add,combine_left,combine_right,AlgEquiv.coe_algHom,AlgEquiv.apply_symm_apply]
noncomputable def equiv (f : CliffordAlgebra Q ≃ₐ[F] CliffordAlgebra Q')
    (g : CliffordAlgebra R ≃ₐ[F] CliffordAlgebra R') (h : involute.comp f.toAlgHom = f.toAlgHom.comp involute)
    (j : involute.comp g.toAlgHom = g.toAlgHom.comp involute) :
    CliffordAlgebra (Q.prod R) ≃ₐ[F] CliffordAlgebra (Q'.prod R') :=
  AlgEquiv.ofAlgHom (combine f.toAlgHom g.toAlgHom h j)
    (combine f.symm.toAlgHom g.symm.toAlgHom (back h) (back j))
    (cancel f g _ _ _ _) (cancel f.symm g.symm _ _ _ _)
end MO430497.CliffordGradedPair
end

-- ConjugateGradedPair
section
namespace MO430497.ConjugateGradedPair
open CliffordAlgebra
variable {F V W V' W':Type*} [Field F] [CharZero F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup V'] [Module F V'] [AddCommGroup W'] [Module F W']
    {Q:QuadraticForm F V} {R:QuadraticForm F W} {Q':QuadraticForm F V'} {R':QuadraticForm F W'}
noncomputable def conj (s s':F≃+*F) (hs:∀ x,s' (s x)=x)
    (a:CliffordAlgebra Q≃+*CliffordAlgebra R)
    (b:CliffordAlgebra Q'≃+*CliffordAlgebra R')
    (ha:∀ x,a.symm (algebraMap F _ x)=algebraMap F _ (s x))
    (hb:∀ x,b (algebraMap F _ x)=algebraMap F _ (s' x))
    (f:CliffordAlgebra Q≃ₐ[F]CliffordAlgebra Q'):
    CliffordAlgebra R≃ₐ[F]CliffordAlgebra R' where
  __:=(a.symm.trans f.toRingEquiv).trans b
  commutes' x:=by change b (f (a.symm (algebraMap F _ x)))=algebraMap F _ x;rw [ha,AlgEquiv.commutes,hb,hs]
theorem descend (u:CliffordAlgebra (Q.prod R)≃+*CliffordAlgebra (Q.prod R))
    (v:CliffordAlgebra (Q'.prod R')≃+*CliffordAlgebra (Q'.prod R'))
    (σ:F≃+*F)
    (hu:∀ x,u (algebraMap F _ x)=algebraMap F _ (σ x))
    (hv:∀ x,v (algebraMap F _ x)=algebraMap F _ (σ x))
    (a:CliffordAlgebra Q≃+*CliffordAlgebra R)
    (b:CliffordAlgebra Q'≃+*CliffordAlgebra R')
    (ul:∀ x,u (map (.inl Q R) x)=map (.inr Q R) (a x))
    (ur:∀ x,u (map (.inr Q R) x)=map (.inl Q R) (a.symm x))
    (vl:∀ x,v (map (.inl Q' R') x)=map (.inr Q' R') (b x))
    (vr:∀ x,v (map (.inr Q' R') x)=map (.inl Q' R') (b.symm x))
    (f:CliffordAlgebra Q≃ₐ[F]CliffordAlgebra Q')
    (g:CliffordAlgebra R≃ₐ[F]CliffordAlgebra R')
    (eq:∀ y,g y=b (f (a.symm y)))
    (hf:involute.comp f.toAlgHom=f.toAlgHom.comp involute)
    (hg:involute.comp g.toAlgHom=g.toAlgHom.comp involute)
    (x:CliffordAlgebra (Q.prod R)):
    let t:=CliffordGradedPair.equiv f g hf hg
    t (u x)=v (t x):=by
  let t:=CliffordGradedPair.equiv f g hf hg
  change t (u x)=v (t x)
  have tl (y):t (map (.inl Q R) y)=map (.inl Q' R') (f y):=CliffordGradedPair.combine_left _ _ hf hg y
  have tr (y):t (map (.inr Q R) y)=map (.inr Q' R') (g y):=CliffordGradedPair.combine_right _ _ hf hg y
  induction x using CliffordAlgebra.induction with
  | algebraMap x=>rw [hu,AlgEquiv.commutes,AlgEquiv.commutes,hv]
  | ι x=>
    obtain ⟨v0,w0⟩:=x
    have split:ι (Q.prod R) (v0,w0)=map (.inl Q R) (ι _ v0)+map (.inr Q R) (ι _ w0):=by
      rw [map_apply_ι,map_apply_ι,←map_add];congr 1;ext <;> simp
    rw [split,map_add,map_add,map_add,map_add,ul,ur,tl,tr,tl,tr,vl,vr]
    simp [eq]
  | mul x y hx hy=>simp [map_mul,hx,hy]
  | add x y hx hy=>simp [map_add,hx,hy]
end MO430497.ConjugateGradedPair
end

-- CliffordGradingTools
section
namespace MO430497.CliffordGradingTools
open CliffordAlgebra
variable {F V W V' W':Type*} [Field F] [CharZero F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup V'] [Module F V'] [AddCommGroup W'] [Module F W']
    {Q:QuadraticForm F V} {R:QuadraticForm F W} {Q':QuadraticForm F V'} {R':QuadraticForm F W'}
abbrev Gr (e:CliffordAlgebra Q≃ₐ[F]CliffordAlgebra R):Prop:=
  involute.comp e.toAlgHom=e.toAlgHom.comp involute
theorem eqmap (I:Q →qᵢ R) (x:CliffordAlgebra Q):involute (map I x)=map I (involute x):=by
  have H:involute.comp (map I)=(map I).comp involute:=by ext v;simp
  exact DFunLike.congr_fun H x
theorem iso (I:Q.IsometryEquiv R):Gr (equivOfIsometry I):=by ext v;simp [equivOfIsometry_apply]
theorem comp (I:CliffordAlgebra Q≃ₐ[F]CliffordAlgebra R) (J:CliffordAlgebra R≃ₐ[F]CliffordAlgebra Q') (hI:Gr I) (hJ:Gr J):Gr (I.trans J):=by
  apply DFunLike.ext;intro x;exact (DFunLike.congr_fun hJ (I x)).trans (congrArg J (DFunLike.congr_fun hI x))
theorem pair (f:CliffordAlgebra Q≃ₐ[F]CliffordAlgebra Q') (g:CliffordAlgebra R≃ₐ[F]CliffordAlgebra R') (hf:Gr f) (hg:Gr g):Gr (CliffordGradedPair.equiv f g hf hg):=by
  let e:=CliffordGradedPair.equiv f g hf hg
  have el (x):e (map (.inl Q R) x)=map (.inl Q' R') (f x):=CliffordGradedPair.combine_left _ _ hf hg _
  have er (x):e (map (.inr Q R) x)=map (.inr Q' R') (g x):=CliffordGradedPair.combine_right _ _ hf hg _
  apply CliffordAlgebra.hom_ext
  apply LinearMap.ext
  rintro ⟨v,w⟩
  change involute (e (ι _ (v,w)))=e (involute (ι _ (v,w)))
  have split:ι (Q.prod R) (v,w)=map (.inl Q R) (ι _ v)+map (.inr Q R) (ι _ w):=by
    rw [map_apply_ι,map_apply_ι,←map_add];congr 1;ext <;> simp
  rw [split,map_add,map_add,map_add,map_add,el,er,eqmap,eqmap,eqmap,eqmap,el,er]
  rw [show involute (f (ι _ v))=f (involute (ι _ v)) from DFunLike.congr_fun hf _,show involute (g (ι _ w))=g (involute (ι _ w)) from DFunLike.congr_fun hg _]
end MO430497.CliffordGradingTools
end

-- ArithmeticStableFrames
section
namespace MO430497.ArithmeticStableFrames
open Matrix TensorProduct SepticSchur FanoNormPublic FanoSpinAug CliffordAlgebra StableAuxNonsingular
open scoped TensorProduct
variable {F D:Type*} [Field F] [CharZero F] [Field D] [CharZero D] [Algebra F D]
abbrev Q (m h:F):=( (2:F) • (B m h).toQuadraticForm').prod (mat m).toQuadraticForm'
abbrev R (m ℓ:D):=(bigQ ℓ).prod (mat m).toQuadraticForm'
private theorem scaledAux (m:F) (x:Fin 4→F):(mat m).toQuadraticForm' x=2*(-T2 m).toQuadraticForm' x:=by
  change Matrix.toLinearMap₂' F (mat m) x x=2*Matrix.toLinearMap₂' F (-T2 m) x x
  simp only [Matrix.toLinearMap₂'_apply,mat,Matrix.smul_apply,smul_eq_mul,Matrix.neg_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _;ring
noncomputable def split (m h:F):((2:F) • (((B m h).toQuadraticForm').prod (-T2 m).toQuadraticForm')).IsometryEquiv (Q m h) where
  toLinearEquiv:=LinearEquiv.refl _ _
  map_app' x:=by change 2*(B m h).toQuadraticForm' x.1+(mat m).toQuadraticForm' x.2=2*((B m h).toQuadraticForm' x.1+(-T2 m).toQuadraticForm' x.2);rw [scaledAux];ring
private theorem point {n:ℕ} (v:Fin n→F):piScalarRight F D D (Fin n) (1⊗ₜ[F]v)=algebraMap F D ∘ v:=by
  funext j;rw [piScalarRight_apply,piScalarRightHom_tmul];simp [Algebra.smul_def]
theorem natAux (m:F):(mat m).map (algebraMap F D)=mat (algebraMap F D m):=by
  ext i j;change algebraMap F D ((-2:F)*T2 m i j)=(-2:D)*T2 (algebraMap F D m) i j
  rw [map_mul,map_neg,map_ofNat,SepticFrameNaturality.mT]
noncomputable def auxFrame (m:F):TensorQuadraticFrame (mat m).toQuadraticForm' (mat (algebraMap F D m)).toQuadraticForm' where
  e:=piScalarRight F D D (Fin 4)
  f x:=algebraMap F D ∘ x
  eq:=point
  form x:=by rw [←natAux];exact BaseMatrixIso.natural _ _
noncomputable def augFrame (m h:F) (l:D) (Y:Module.Basis (Fin 6) D (Aug D))
    (gram:∀ i j,l*dot7 (Y i) (Y j)=2*B (algebraMap F D m) (algebraMap F D h) i j):
    TensorQuadraticFrame ((2:F) • (B m h).toQuadraticForm') (bigQ l) where
  e:=(piScalarRight F D D (Fin 6)).trans Y.equivFun.symm
  f x:=Y.equivFun.symm (algebraMap F D ∘ x)
  eq x:=congrArg Y.equivFun.symm (point (D:=D) x)
  form x:=by
    let J:=GramBasisIsometry.iso l (algebraMap F D m) (algebraMap F D h) Y gram
    have hh:=J.map_app (algebraMap F D ∘ x)
    change bigQ l (Y.equivFun.symm (algebraMap F D ∘ x))=2*(B (algebraMap F D m) (algebraMap F D h)).toQuadraticForm' (algebraMap F D ∘ x) at hh
    change bigQ l _=algebraMap F D (2*(B m h).toQuadraticForm' x)
    rw [hh,map_mul,map_ofNat]
    congr 1
    have eq:(B m h).map (algebraMap F D)=B (algebraMap F D m) (algebraMap F D h):=by ext i j; exact SepticFrameNaturality.mB _ _ _ _ _
    rw [←eq,BaseMatrixIso.natural]
noncomputable def frame (m h:F) (l:D) (Y:Module.Basis (Fin 6) D (Aug D))
    (gram:∀ i j,l*dot7 (Y i) (Y j)=2*B (algebraMap F D m) (algebraMap F D h) i j):
    TensorQuadraticFrame (Q m h) (R (algebraMap F D m) l):=(augFrame m h l Y gram).prod (auxFrame m)
end MO430497.ArithmeticStableFrames
end

-- SemiCliffordGroup
section
namespace MO430497.SemiCliffordGroup
open CliffordAlgebra
variable {F G V:Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
variable (Q:QuadraticForm F V) (π:G→*(F≃+*F)) (B:G→V→V)
    (ha:∀ g x y,B g (x+y)=B g x+B g y)
    (hs:∀ g t x,B g (t•x)=π g t • B g x)
    (hq:∀ g x,Q (B g x)=π g (Q x))
    (h1:∀ x,B 1 x=x) (hm:∀ g h x,B (g*h) x=B g (B h x))
private noncomputable def hom (g:G): CliffordAlgebra Q→+*CliffordAlgebra Q:=
  SemiClifford.lift Q (π g).toRingHom (fun x=>ι _ (B g x))
    (fun x y=>by rw [ha,map_add]) (fun t x=>by rw [hs,map_smul];rfl)
    (fun x=>by rw [ι_sq_scalar,hq];rfl)
private theorem scal (g:G) (t:F):hom Q π B ha hs hq g (algebraMap F _ t)=algebraMap F _ (π g t):=SemiClifford.onScalar ..
private theorem gen (g:G) (x:V):hom Q π B ha hs hq g (ι _ x)=ι _ (B g x):=SemiClifford.onGenerator ..
include h1 in
private theorem one_eq : hom Q π B ha hs hq 1=RingHom.id _:=by
  apply SemiClifford.unique
  · intro t;rw [scal,map_one];rfl
  · intro x;rw [gen,h1];rfl
include hm in
private theorem mul_eq (g h:G):hom Q π B ha hs hq (g*h)=(hom Q π B ha hs hq g).comp (hom Q π B ha hs hq h):=by
  apply SemiClifford.unique
  · intro t;rw [RingHom.comp_apply,scal,scal,scal,map_mul,RingAut.mul_apply]
  · intro x;rw [RingHom.comp_apply,gen,gen,gen,hm]
noncomputable def action : G→*(CliffordAlgebra Q≃+*CliffordAlgebra Q) where
  toFun g:={__:=hom Q π B ha hs hq g,invFun:=hom Q π B ha hs hq g⁻¹,
            left_inv:=fun x=>by
              change ((hom Q π B ha hs hq g⁻¹).comp (hom Q π B ha hs hq g)) x=x
              rw [←mul_eq Q π B ha hs hq hm,inv_mul_cancel,one_eq Q π B ha hs hq h1];rfl
            right_inv:=fun x=>by
              change ((hom Q π B ha hs hq g).comp (hom Q π B ha hs hq g⁻¹)) x=x
              rw [←mul_eq Q π B ha hs hq hm,mul_inv_cancel,one_eq Q π B ha hs hq h1];rfl}
  map_one':=by ext1 x;change hom Q π B ha hs hq 1 x=x;rw [one_eq _ _ _ _ _ _ h1];rfl
  map_mul' g h:=by ext1 x;change hom Q π B ha hs hq (g*h) x=hom Q π B ha hs hq g ((hom Q π B ha hs hq h) x);rw [mul_eq _ _ _ _ _ _ hm];rfl
theorem scalar (g:G)(t:F):action Q π B ha hs hq h1 hm g (algebraMap F _ t)=algebraMap F _ (π g t):=scal Q π B ha hs hq g t
theorem generator (g:G)(x:V):action Q π B ha hs hq h1 hm g (ι _ x)=ι _ (B g x):=gen Q π B ha hs hq g x
end MO430497.SemiCliffordGroup
end

-- FormSemiAction
section
namespace MO430497
variable {F V W G:Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [Group G]
structure FormSemiAction (π:G→*(F≃+*F)) (Q:QuadraticForm F V) where
  a:G→V→V
  add :∀ g x y,a g (x+y)=a g x+a g y
  smul :∀ g t x,a g (t•x)=π g t • a g x
  form :∀ g x,Q (a g x)=π g (Q x)
  one :∀ x,a 1 x=x
  mul :∀ g h x,a (g*h) x=a g (a h x)
namespace FormSemiAction
variable {Q:QuadraticForm F V} {R:QuadraticForm F W} {π:G→*(F≃+*F)}
def prod (C:FormSemiAction π Q) (D:FormSemiAction π R):FormSemiAction π (Q.prod R) where
  a g x:=(C.a g x.1,D.a g x.2)
  add g x y:=Prod.ext (C.add ..) (D.add ..)
  smul g t x:=Prod.ext (C.smul ..) (D.smul ..)
  form g x:=by change Q (C.a g x.1)+R (D.a g x.2)=_;rw [C.form,D.form];exact (map_add _ _ _).symm
  one x:=Prod.ext (C.one ..) (D.one ..)
  mul g h x:=Prod.ext (C.mul ..) (D.mul ..)
def neg (C:FormSemiAction π Q):FormSemiAction π (-Q) where
  __:=C
  form g x:=by change -(Q (C.a g x))=_;rw [C.form];exact (map_neg _ _).symm
def double (C:FormSemiAction π Q):FormSemiAction π (Q.prod (-Q)):=C.prod C.neg
noncomputable def alg (C:FormSemiAction π Q):G→*(CliffordAlgebra Q≃+*CliffordAlgebra Q):=
  SemiCliffordGroup.action Q π C.a C.add C.smul C.form C.one C.mul
theorem scalar (C:FormSemiAction π Q) (g:G) (t:F):C.alg g (algebraMap F _ t)=algebraMap F _ (π g t):=SemiCliffordGroup.scalar .. 
theorem gen (C:FormSemiAction π Q) (g:G) (x:V):C.alg g (CliffordAlgebra.ι _ x)=CliffordAlgebra.ι Q (C.a g x):=SemiCliffordGroup.generator ..
end FormSemiAction
end MO430497
end

-- SteinerSeven
section
namespace MO430497.SteinerSeven
def std (i j:Fin 7):Fin 7 := if i=j then i else
  ⟨(((i.val+1) ^^^ (j.val+1))-1)%7,Nat.mod_lt _ (by decide)⟩
theorem mark (j:Fin 7→Fin 7→Fin 7) (c:∀ x y,j x y=j y x) (d:∀ x,j x x=x)
    (sq:∀ x y,j x (j x y)=y) :
    ∃ π : Equiv.Perm (Fin 7),∀ x y,j (π x) (π y)=π (std x y):=by
  have inj (x:Fin 7):Function.Injective (j x):=fun u v he=>calc
    u=j x (j x u):=(sq x u).symm
    _=j x (j x v):=congrArg (j x) he
    _=v:=sq x v
  let a:Fin 7:=0
  let b:Fin 7:=1
  let p:=j a b
  have ab:a≠b:=by decide
  have ap:a≠p:=by intro h; exact ab (inj a ((d a).trans h))
  have bp:b≠p:=by intro h;exact ab ((inj b ((d b).trans (h.trans (c a b)))).symm)
  let t:Fin 7:=if p=2 then 3 else 2
  have ta:t≠a:=by dsimp [t,a];split <;> decide
  have tb:t≠b:=by dsimp [t,b];split <;> decide
  have tp:t≠p:=by dsimp [t];split <;> omega
  let e:=j a t
  let f:=j b t
  let g:=j p t
  have line1:j a b=p:=rfl
  have line2:j a t=e:=rfl
  have line3:j b t=f:=rfl
  have line4:j p t=g:=rfl
  have sides (x y z:Fin 7) (h:j x y=z) : j y x=z ∧ j x z=y ∧ j z x=y ∧ j y z=x ∧ j z y=x := by
    have h':j y x=z:=(c y x).trans h
    have h1:j x z=y := h ▸ sq x y
    have h2:j y z=x := h' ▸ sq y x
    exact ⟨h',h1,(c z x).trans h1,h2,(c z y).trans h2⟩
  have distinct (x y z:Fin 7) (h:j x y=z) (hxy:x≠y):x≠z ∧ y≠z:=by
    constructor
    · intro hh; exact hxy (inj x ((d x).trans (hh.trans h.symm)))
    · intro hh; exact hxy (inj y ((c y x).trans (h.trans (hh.symm.trans (d y).symm))))
  obtain ⟨ae,te⟩:=distinct a t e line2 ta.symm
  obtain ⟨bf,tf⟩:=distinct b t f line3 tb.symm
  obtain ⟨pg,tg⟩:=distinct p t g line4 tp.symm
  rcases sides a b p line1 with ⟨ba,ap',pa,bp',pb⟩
  rcases sides a t e line2 with ⟨ta',ae',ea,te',et⟩
  rcases sides b t f line3 with ⟨tb',bf',fb,tf',ft⟩
  rcases sides p t g line4 with ⟨tp',pg',gp,tg',gt⟩
  have be:b≠e:=fun eq=> tp (ae'.symm.trans ((congrArg (j a) eq).symm.trans line1))
  have pe:p≠e:=fun eq=> tb (ae'.symm.trans ((congrArg (j a) eq).symm.trans ap'))
  have af:a≠f:=fun eq=> tp (bf'.symm.trans ((congrArg (j b) eq).symm.trans ba))
  have pf:p≠f:=fun eq=> ta (bf'.symm.trans ((congrArg (j b) eq).symm.trans bp'))
  have ag:a≠g:=fun eq=> tb (pg'.symm.trans ((congrArg (j p) eq).symm.trans pa))
  have bg:b≠g:=fun eq=> ta (pg'.symm.trans ((congrArg (j p) eq).symm.trans pb))
  have ef:e≠f:=fun eq=>ab (inj t (ta'.trans (eq.trans tb'.symm)))
  have eg:e≠g:=fun eq=>ap (inj t (ta'.trans (eq.trans tp'.symm)))
  have fg:f≠g:=fun eq=>bp (inj t (tb'.trans (eq.trans tp'.symm)))
  let v:Fin 7→Fin 7:=![a,b,p,t,e,f,g]
  have hi:Function.Injective v:=by
    intro x y h
    fin_cases x <;> fin_cases y
    · rfl
    · exact False.elim (ab h)
    · exact False.elim (ap h)
    · exact False.elim (ta.symm h)
    · exact False.elim (ae h)
    · exact False.elim (af h)
    · exact False.elim (ag h)
    · exact False.elim (ab h.symm)
    · rfl
    · exact False.elim (bp h)
    · exact False.elim (tb.symm h)
    · exact False.elim (be h)
    · exact False.elim (bf h)
    · exact False.elim (bg h)
    · exact False.elim (ap h.symm)
    · exact False.elim (bp h.symm)
    · rfl
    · exact False.elim (tp.symm h)
    · exact False.elim (pe h)
    · exact False.elim (pf h)
    · exact False.elim (pg h)
    · exact False.elim (ta.symm h.symm)
    · exact False.elim (tb.symm h.symm)
    · exact False.elim (tp.symm h.symm)
    · rfl
    · exact False.elim (te h)
    · exact False.elim (tf h)
    · exact False.elim (tg h)
    · exact False.elim (ae h.symm)
    · exact False.elim (be h.symm)
    · exact False.elim (pe h.symm)
    · exact False.elim (te h.symm)
    · rfl
    · exact False.elim (ef h)
    · exact False.elim (eg h)
    · exact False.elim (af h.symm)
    · exact False.elim (bf h.symm)
    · exact False.elim (pf h.symm)
    · exact False.elim (tf h.symm)
    · exact False.elim (ef h.symm)
    · rfl
    · exact False.elim (fg h)
    · exact False.elim (ag h.symm)
    · exact False.elim (bg h.symm)
    · exact False.elim (pg h.symm)
    · exact False.elim (tg h.symm)
    · exact False.elim (eg h.symm)
    · exact False.elim (fg h.symm)
    · rfl
  let π:=Equiv.ofBijective v ⟨hi,Finite.surjective_of_injective hi⟩
  have exhaust (x:Fin 7):x=a ∨ x=b ∨ x=p ∨ x=t ∨ x=e ∨ x=f ∨ x=g:=by
    obtain ⟨z,rfl⟩:=π.surjective x; change v z=a ∨ v z=b ∨ v z=p ∨ v z=t ∨ v z=e ∨ v z=f ∨ v z=g
    fin_cases z <;> simp [v]
  have af':j a f=g:=by
    rcases exhaust (j a f) with h|h|h|h|h|h|h
    · exact False.elim (af ((inj a (h.trans (d a).symm)).symm))
    · exact False.elim (pf ((inj a (h.trans ap'.symm)).symm))
    · exact False.elim (bf ((inj a (h.trans line1.symm)).symm))
    · exact False.elim (ef ((inj a (h.trans ae'.symm)).symm))
    · exact False.elim (tf ((inj a (h.trans line2.symm)).symm))
    · exact False.elim ((distinct _ _ _ rfl af).2 h.symm)
    · exact h
  have be':j b e=g:=by
    rcases exhaust (j b e) with h|h|h|h|h|h|h
    · exact False.elim (pe ((inj b (h.trans bp'.symm)).symm))
    · exact False.elim (be ((inj b (h.trans (d b).symm)).symm))
    · exact False.elim (ae ((inj b (h.trans ba.symm)).symm))
    · exact False.elim (ef (inj b (h.trans bf'.symm)))
    · exact False.elim ((distinct _ _ _ rfl be).2 h.symm)
    · exact False.elim (te ((inj b (h.trans line3.symm)).symm))
    · exact h
  rcases sides a f g af' with ⟨fa,ag',ga,fg',gf⟩
  rcases sides b e g be' with ⟨eb,bg',gb,eg',ge⟩
  have pe':j p e=f:=by
    rcases exhaust (j p e) with h|h|h|h|h|h|h
    · exact False.elim (be ((inj p (h.trans pb.symm)).symm))
    · exact False.elim (ae ((inj p (h.trans pa.symm)).symm))
    · exact False.elim (pe ((inj p (h.trans (d p).symm)).symm))
    · exact False.elim (eg (inj p (h.trans pg'.symm)))
    · exact False.elim ((distinct _ _ _ rfl pe).2 h.symm)
    · exact h
    · exact False.elim (te ((inj p (h.trans line4.symm)).symm))
  rcases sides p e f pe' with ⟨ep,pf',fp,ef',fe⟩
  refine ⟨π,?_⟩
  intro i k
  change j (v i) (v k)=v (std i k)
  fin_cases i <;> fin_cases k
  · exact d a
  · exact line1
  · exact ap'
  · exact line2
  · exact ae'
  · exact af'
  · exact ag'
  · exact ba
  · exact d b
  · exact bp'
  · exact line3
  · exact be'
  · exact bf'
  · exact bg'
  · exact pa
  · exact pb
  · exact d p
  · exact line4
  · exact pe'
  · exact pf'
  · exact pg'
  · exact ta'
  · exact tb'
  · exact tp'
  · exact d t
  · exact te'
  · exact tf'
  · exact tg'
  · exact ea
  · exact eb
  · exact ep
  · exact et
  · exact d e
  · exact ef'
  · exact eg'
  · exact fa
  · exact fb
  · exact fp
  · exact ft
  · exact fe
  · exact d f
  · exact fg'
  · exact ga
  · exact gb
  · exact gp
  · exact gt
  · exact ge
  · exact gf
  · exact d g
end MO430497.SteinerSeven
end

-- SteinerSlots
section
namespace MO430497.SteinerSlots
abbrev I := Fin 7
abbrev J := Fin 3
abbrev Distinct (n:ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}
def third (a b:J):J:= -(a+b)
private theorem laws : ∀ a b:J, third a a=a ∧ third a b=third b a ∧ third a (third a b)=b ∧
    (a≠b → third a b≠a ∧ third a b≠b):=by decide +kernel
def On (f:I→J→I) (l x:I):Prop:=∃ i,f l i=x
def triple (f:I→J→I) (x y z:I):Prop:=(x=y ∧ y=z) ∨ ∃ l a b, a≠b ∧ f l a=x ∧ f l b=y ∧ f l (third a b)=z
theorem marking (f:I→J→I) (hi:∀ l,Function.Injective (f l)) (hc:∀ x y:I,x≠y →
    ∃ l, On f l x ∧ On f l y) :
    ∃ π : Equiv.Perm I,∀ x y, triple f (π x) (π y) (π (SteinerSeven.std x y)):=by
  classical
  let h:I×Distinct 3→Distinct 7 := fun ⟨l,⟨⟨a,b⟩,d⟩⟩ => ⟨(f l a,f l b),fun e=>d (hi l e)⟩
  have onto:Function.Surjective h:=by
    rintro ⟨⟨x,y⟩,hd⟩
    obtain ⟨l,⟨a,rfl⟩,⟨b,rfl⟩⟩:=hc x y hd
    exact ⟨(l,⟨(a,b),fun e=>hd (congrArg (f l) e)⟩),rfl⟩
  have num:Fintype.card (I×Distinct 3)=Fintype.card (Distinct 7):=by decide +kernel
  have inj:Function.Injective h:= (Finite.injective_iff_surjective_of_equiv
    (Fintype.equivOfCardEq num)).mpr onto
  have un (l l':I) (a b a' b':J) (hab:a≠b) (ha':a'≠b') (h1:f l a=f l' a') (h2:f l b=f l' b'):
      l=l' ∧ a=a' ∧ b=b':=by
    have eq:h (l,⟨(a,b),hab⟩)=h (l',⟨(a',b'),ha'⟩):=Subtype.ext (Prod.ext h1 h2)
    have ht: ((l,⟨(a,b),hab⟩):I×Distinct 3)=(l',⟨(a',b'),ha'⟩) := @inj (l,⟨(a,b),hab⟩) (l',⟨(a',b'),ha'⟩) eq
    exact ⟨congrArg Prod.fst ht,congrArg (fun t:I×Distinct 3=>t.2.val.1) ht,congrArg (fun t:I×Distinct 3=>t.2.val.2) ht⟩
  have ex (x y:I):∃! z,triple f x y z:=by
    by_cases eq:x=y
    · subst y
      refine ⟨x,Or.inl ⟨rfl,rfl⟩,?_⟩
      rintro z (hh|⟨l,a,b,hab,ha,hb,_⟩)
      · exact hh.2.symm
      · exact False.elim (hab (hi l (ha.trans hb.symm)))
    · obtain ⟨l,⟨a,ha⟩,⟨b,hb⟩⟩:=hc x y eq
      have hn:a≠b:=fun he=>eq (ha.symm.trans ((congrArg (f l) he).trans hb))
      refine ⟨f l (third a b),Or.inr ⟨l,a,b,hn,ha,hb,rfl⟩,?_⟩
      rintro z (hh|⟨l',a',b',hab,ha',hb',hz⟩)
      · exact False.elim (eq hh.1)
      · obtain ⟨rfl,rfl,rfl⟩:=un l' l a' b' a b hab hn (ha'.trans ha.symm) (hb'.trans hb.symm)
        exact hz.symm
  let j (x y:I):I:=(ex x y).choose
  have point (x y:I):triple f x y (j x y):=(ex x y).choose_spec.1
  have uniq (x y z:I) (hz:triple f x y z):z=j x y:=(ex x y).choose_spec.2 _ hz
  have comm (x y:I):j x y=j y x:=by
    apply uniq
    rcases point x y with ⟨h1,h2⟩|⟨l,a,b,hab,ha,hb,hz⟩
    · exact Or.inl ⟨h1.symm,h1.trans h2⟩
    · exact Or.inr ⟨l,b,a,hab.symm,hb,ha,(congrArg (f l) (laws b a).2.1).trans hz⟩
  have sq (x y:I):j x (j x y)=y:=by
    symm;apply uniq
    rcases point x y with ⟨h1,h2⟩|⟨l,a,b,hab,ha,hb,hz⟩
    · exact Or.inl ⟨h1.trans h2,h2.symm⟩
    · exact Or.inr ⟨l,a,third a b,((laws a b).2.2.2 hab).1.symm,ha,hz,(congrArg (f l) (laws a b).2.2.1).trans hb⟩
  obtain ⟨π,hπ⟩:=SteinerSeven.mark j comm (fun x=>(uniq x x x (Or.inl ⟨rfl,rfl⟩)).symm) sq
  exact ⟨π,fun x y=>hπ x y ▸ point (π x) (π y)⟩
end MO430497.SteinerSlots
end

-- SteinerPolarMark
section
namespace MO430497.SteinerPolarMark
open SteinerSlots
def row : I→J→I:=![![1,3,5],![0,3,4],![2,3,6],![0,1,2],![1,4,6],![0,5,6],![2,4,5]]
private theorem row0 : ∀ l, row l 0≠row l 1 ∧ SteinerSeven.std (row l 0) (row l 1)=row l 2:=by decide +kernel
private theorem cover3:∀ a b:J, a≠b → ∀ x:J,x=a ∨ x=b ∨ x=third a b:=by decide +kernel
private theorem rowext : ∀ i j : I,(∀ x,x ∈ (Finset.univ.image (row i)) ↔ x ∈ (Finset.univ.image (row j))) → i=j :=by decide +kernel
theorem plane (f:I→J→I) (hi:∀ l,Function.Injective (f l)) (hc:∀ x y:I,x≠y →
    ∃ l, On f l x ∧ On f l y) :
    ∃ π τ:Equiv.Perm I,∀ l x,On f (τ l) (π x) ↔ On row l x:=by
  classical
  obtain ⟨π,hπ⟩:=marking f hi hc
  have he(l:I):∃ t, ∀ x,On f t (π x) ↔ On row l x:=by
    obtain ⟨nab,hrow⟩:=row0 l
    have H:=hπ (row l 0) (row l 1)
    rw [hrow] at H
    rcases H with ⟨hh,_⟩|⟨t,a,b,hab,ha,hb,h3⟩
    · exact False.elim (nab (π.injective hh))
    refine ⟨t,fun x=>⟨?_,?_⟩⟩
    · rintro ⟨i,hh⟩
      rcases cover3 a b hab i with h|h|h
      · exact ⟨0,π.injective (ha.symm.trans (h ▸ hh))⟩
      · exact ⟨1,π.injective (hb.symm.trans (h ▸ hh))⟩
      · exact ⟨2,π.injective (h3.symm.trans (h ▸ hh))⟩
    · rintro ⟨i,rfl⟩
      fin_cases i
      · exact ⟨a,ha⟩
      · exact ⟨b,hb⟩
      · exact ⟨third a b,h3⟩
  choose T hT using he
  have hit:Function.Injective T:=by
    intro i j hij
    apply rowext i j
    intro x
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    change On row i x ↔ On row j x
    rw [←hT,←hT,hij]
  exact ⟨π,Equiv.ofBijective T ⟨hit,Finite.surjective_of_injective hit⟩,hT⟩
end MO430497.SteinerPolarMark
end

-- MobiusModel
section
namespace MO430497.MobiusModel
open Matrix Projectivization
open scoped MatrixGroups LinearAlgebra.Projectivization
private abbrev F := ZMod 7
private abbrev I := Fin 8
private abbrev V := Fin 2 → F
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private def x0 : I → F := ![0,1,2,6,4,3,1,5]
private def y0 : I → F := ![1,1,1,1,1,1,0,1]
def vec (i:I) : V := ![x0 i,y0 i]
private theorem nz : ∀ i,vec i ≠ 0 := by decide +kernel
private theorem unique : ∀ (i j:I) (a:F), a ≠ 0 → a*x0 j = x0 i → a*y0 j = y0 i → i=j := by decide +kernel
def pt (i:I) : ℙ F V := mk F (vec i) (nz i)
private theorem inj : Function.Injective pt := by
  intro i j h
  obtain ⟨a,ha⟩ := (mk_eq_mk_iff F _ _ (nz _) (nz _)).mp h
  apply unique i j a a.ne_zero
  · exact congrFun ha 0
  · exact congrFun ha 1
private theorem surj : Function.Surjective pt := by
  apply ((Nat.bijective_iff_injective_and_card pt).mpr ⟨inj,?_⟩).surjective
  rw [Projectivization.card_of_finrank_two _ _ (by simp [V])]
  simp [F,I,Nat.card_eq_fintype_card,ZMod.card]
noncomputable def line : I ≃ ℙ F V := Equiv.ofBijective pt ⟨inj,surj⟩
noncomputable def linear : GL (Fin 2) F →* Equiv.Perm I :=
  line.symm.permCongrHom.toMonoidHom.comp (MulAction.toPermHom _ _)
private def a0 (g:Fin 3) : F := ![6,6,6] g
private def a1 (g:Fin 3) : F := ![0,3,0] g
private def a2 (g:Fin 3) : F := ![4,5,3] g
private def a3 (g:Fin 3) : F := ![6,3,3] g
def perm : Fin 3 → I → I := ![![0,2,6,4,5,1,7,3],![1,2,3,7,5,0,4,6],![0,1,3,6,5,7,2,4]]
def mat (g:Fin 3) : Matrix (Fin 2) (Fin 2) F := !![a0 g,a1 g;a2 g,a3 g]
private theorem detn : ∀ g,(mat g).det ≠ 0 := by decide +kernel
def unit (g:Fin 3) : GL (Fin 2) F := GeneralLinearGroup.mkOfDetNeZero (mat g) (detn g)
private theorem acts : ∀ g i, ∃ c:F, c ≠ 0 ∧ c*x0 (perm g i)=a0 g*x0 i+a1 g*y0 i ∧
    c*y0 (perm g i)=a2 g*x0 i+a3 g*y0 i := by decide +kernel
theorem realizes (g:Fin 3) (i:I) : linear (unit g) i = perm g i := by
  apply line.injective
  change line (line.symm (unit g • line i))=line (perm g i)
  rw [line.apply_symm_apply]
  change unit g • mk F (vec i) (nz i)=mk F (vec (perm g i)) (nz _)
  rw [smul_mk,mk_eq_mk_iff]
  obtain ⟨c,hc,h0,h1⟩ := acts g i
  refine ⟨Units.mk0 c hc,?_⟩
  change c • vec (perm g i) = (mat g).mulVec (vec i)
  ext k
  fin_cases k <;> simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two,vec,mat] using (by first | exact h0 | exact h1)
end MO430497.MobiusModel
end

-- ProjectiveAction
section
namespace MO430497.ProjectiveAction
open Matrix Projectivization
open scoped MatrixGroups LinearAlgebra.Projectivization
private abbrev F := ZMod 7
private abbrev V := Fin 2 → F
private abbrev I := Fin 8
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
noncomputable def perm : PGL(Fin 2,F) →* Equiv.Perm I :=
  MobiusModel.line.symm.permCongrHom.toMonoidHom.comp (MulAction.toPermHom _ _)
theorem mk (m : GL (Fin 2) F) : perm (ProjGenLinGroup.mk m) = MobiusModel.linear m := by
  apply Equiv.ext
  intro i
  apply MobiusModel.line.injective
  change MobiusModel.line (MobiusModel.line.symm ((ProjGenLinGroup.mk m) • MobiusModel.line i)) =
    MobiusModel.line (MobiusModel.line.symm (m • MobiusModel.line i))
  rw [MobiusModel.line.apply_symm_apply,MobiusModel.line.apply_symm_apply]
  rfl
theorem inj : Function.Injective perm := by
  rw [injective_iff_map_eq_one]
  intro g
  obtain ⟨m,rfl⟩ := ProjGenLinGroup.mk_surjective g
  intro h
  rw [mk] at h
  have hm (l : ℙ F V) : m • l = l := by
    obtain ⟨i,rfl⟩ := MobiusModel.line.surjective l
    have hh := congrArg (fun π:Equiv.Perm I => MobiusModel.line (π i)) h
    change MobiusModel.line (MobiusModel.line.symm (m • MobiusModel.line i)) = MobiusModel.line i at hh
    simpa only [MobiusModel.line.apply_symm_apply] using hh
  rw [ProjGenLinGroup.mk_eq_one,GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  let f : V →ₗ[F] V := Matrix.toLin' m.val
  obtain ⟨a,ha⟩ := f.exists_eq_smul_id_of_forall_notLinearIndependent fun v:V => by
    by_cases hz:v=0
    · simp [hz,linearIndependent_fin2]
    · have hh := hm (Projectivization.mk F v hz)
      rw [smul_mk,mk_eq_mk_iff'] at hh
      simpa [LinearIndependent.pair_iff' hz,f] using! hh
  refine ⟨a,?_⟩
  calc
    _ = LinearMap.toMatrix' (algebraMap F (Module.End F V) a) := (LinearMap.toMatrix'_algebraMap a).symm
    _ = LinearMap.toMatrix' f := congrArg LinearMap.toMatrix' ha.symm
    _ = m.val := LinearMap.toMatrix'_toLin' _
theorem card : Nat.card PGL(Fin 2,F) = 336 := by
  classical
  have hgl : Nat.card (GL (Fin 2) F) = 2016 := by
    rw [Matrix.card_GL_field]
    simp [Fin.prod_univ_two,F,Nat.card_eq_fintype_card,ZMod.card]
  have hin : Function.Injective (GeneralLinearGroup.scalar (Fin 2) : Fˣ →* GL (Fin 2) F) := by
    intro a b h
    apply Units.ext
    have hh := congrArg (fun m:GL (Fin 2) F => m.val 0 0) h
    simpa [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply] using hh
  have hcenter : Nat.card (Subgroup.center (GL (Fin 2) F))=6 := by
    rw [GeneralLinearGroup.center_eq_range_scalar,← Nat.card_congr (MonoidHom.ofInjective hin).toEquiv]
    simp [F,Nat.card_eq_fintype_card,ZMod.card_units] <;> decide
  have hh := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (GL (Fin 2) F))
  change Nat.card (GL (Fin 2) F)=Nat.card PGL(Fin 2,F)*Nat.card (Subgroup.center (GL (Fin 2) F)) at hh
  rw [hgl,hcenter] at hh
  omega
end MO430497.ProjectiveAction
end

-- Saturation7
section
namespace MO430497.ProjectiveSaturation
open Function
variable {G : Type*} [Group G] [Finite G]
theorem prime_mem (S : Subgroup G) (p : ℕ) (hp : p.Prime) (hi : S.index < p)
    (g : G) (hg : g ^ p = 1) : g ∈ S := by
  classical
  let Y := G ⧸ S
  let x : Y := QuotientGroup.mk (1 : G)
  let f : Y → Y := (g • ·)
  letI : Fintype Y := Fintype.ofFinite Y
  have hx : IsPeriodicPt f p x := by
    change (g • ·)^[p] x = x
    rw [smul_iterate_apply,hg,one_smul]
  have hle : minimalPeriod f x ≤ S.index :=
    (minimalPeriod_le_card (f := f) (x := x)).trans_eq (Nat.card_eq_fintype_card (α := Y)).symm
  have h1 := ((Nat.dvd_prime hp).mp (isPeriodicPt_iff_minimalPeriod_dvd.mp hx)).resolve_right (ne_of_lt (hle.trans_lt hi))
  have hh : f^[minimalPeriod f x] x = x := iterate_minimalPeriod
  rw [h1,iterate_one] at hh
  change ((g * 1 : G) : G ⧸ S) = ((1 : G):G ⧸ S) at hh
  exact by simpa using QuotientGroup.eq.mp hh.symm
theorem index_le_six (S : Subgroup G) (hc : Nat.card G = 336)
    (a b : S) (ha : 7 ∣ orderOf a) (hb : 8 ∣ orderOf b) : S.index ≤ 6 := by
  have hd := Nat.lcm_dvd (ha.trans (orderOf_dvd_natCard a)) (hb.trans (orderOf_dvd_natCard b))
  change 56 ∣ Nat.card S at hd
  have hcard : 56 ≤ Nat.card S := Nat.le_of_dvd Nat.card_pos hd
  have hid := S.index_mul_card.trans hc
  by_contra! hh
  nlinarith [Nat.mul_le_mul (show 7 ≤ S.index by omega) hcard]
end MO430497.ProjectiveSaturation
namespace MO430497.Saturation7
open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups
private abbrev F := ZMod 7
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Finite PGL(Fin 2,F) := Finite.of_surjective (ProjGenLinGroup.mk (n:=Fin 2) (R:=F)) ProjGenLinGroup.mk_surjective
theorem contains {G : Type*} [Group G] (f : G →* PGL(Fin 2,F)) (hin : Function.Injective f)
    (g h:G) (hg : 7 ∣ orderOf g) (hh : 8 ∣ orderOf h) :
    ∀ m : SL(2,F),toPGL m ∈ f.range := by
  have hρ : Function.Injective f.rangeRestrict := MonoidHom.rangeRestrict_injective_iff.2 hin
  have hi : f.range.index ≤ 6 := ProjectiveSaturation.index_le_six f.range ProjectiveAction.card
    (f.rangeRestrict g) (f.rangeRestrict h) (by simpa only [orderOf_injective _ hρ _] using hg)
    (by simpa only [orderOf_injective _ hρ _] using hh)
  apply SL2.transvection_induction
  · intro i j ht c
    apply ProjectiveSaturation.prime_mem f.range 7 (by decide) (by omega)
    rw [← map_pow]
    have powtv (n:ℕ) : (transvection ht c)^n=transvection ht (n • c) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ,ih,succ_nsmul,transvection_add]
    rw [powtv]
    simp [nsmul_eq_mul,show (7:F)=0 from rfl]
  · intro x y hx hy
    simpa only [map_mul] using f.range.mul_mem hx hy
end MO430497.Saturation7
end

-- FullPGL
section
namespace MO430497.FullPGL
open Matrix Polynomial
open scoped MatrixGroups
private abbrev F := ZMod 7
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private def recu (t:F) : ℕ → F×F
  | 0 => (0,1)
  | n+1 => let (a,b) := recu t n; (a*t+b,-a)
private theorem four (t:F) : (recu t 84).1=0 ∧ ((recu t 84).2=1 ∨ (recu t 84).2= -1) := by
  revert t; decide +kernel
private theorem char (A:Matrix (Fin 2) (Fin 2) F) (h:A.det=1) :
    A*A = A.trace • A - 1 := by
  have he := A.aeval_self_charpoly
  rw [A.charpoly_fin_two,h] at he
  simp only [map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C,map_one,Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc,one_mul,one_smul,pow_two] at he
  abel_nf at he ⊢
  linear_combination (norm := abel) he
private theorem power (A:Matrix (Fin 2) (Fin 2) F) (h:A.det=1) (n:ℕ) :
    A^n=(recu A.trace n).1 • A + (recu A.trace n).2 • 1 := by
  induction n with
  | zero => simp [recu]
  | succ n ih =>
    rw [pow_succ,ih,add_mul,smul_mul_assoc,smul_mul_assoc,char A h,one_mul]
    simp only [recu,smul_sub,smul_smul,add_smul,neg_smul]
    abel
theorem exponent (A:SL(2,F)) : (Matrix.SpecialLinearGroup.toPGL A)^84=1 := by
  have h0 := power A.1 A.2 84
  obtain ⟨h,hp|hn⟩ := four A.1.trace
  · have hg : (Matrix.SpecialLinearGroup.toGL A)^84=1 := by
      apply Units.ext
      simpa [h,hp] using h0
    rw [show Matrix.SpecialLinearGroup.toPGL A=ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL A) from rfl,← map_pow,hg,map_one]
  · have hg : (Matrix.SpecialLinearGroup.toGL A)^84=GeneralLinearGroup.scalar (Fin 2) (-1:Fˣ) := by
      apply Units.ext
      have hs : (GeneralLinearGroup.scalar (Fin 2) (-1:Fˣ)).val= -1 := by
        change (Matrix.scalar (Fin 2)) (-1:F) = -1
        rw [map_neg,map_one]
      rw [hs]
      simpa [h,hn] using h0
    rw [show Matrix.SpecialLinearGroup.toPGL A=ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL A) from rfl,← map_pow,hg,ProjGenLinGroup.mk_scalar]
private theorem cosets : ∀ a b : Fˣ, (¬∃ c:Fˣ,c^2*a=1) →
     (∃ c:Fˣ,c^2*b=1) ∨ ∃ c:Fˣ,c^2*(b/a)=1 := by decide +kernel
theorem toSL {m:GL (Fin 2) F} (h:∃ c:Fˣ,c^2*m.det=1) : ∃ a:SL(2,F),a.toPGL=ProjGenLinGroup.mk m := by
  obtain ⟨c,hc⟩ := h
  let u := GeneralLinearGroup.scalar (Fin 2) c*m
  have hu : u.det=1 := by simpa only [u,map_mul,GeneralLinearGroup.det_scalar,Fintype.card_fin] using hc
  let a : SL(2,F) := ⟨u.val,congrArg Units.val hu⟩
  use a
  rw [show a.toPGL=ProjGenLinGroup.mk u from congrArg ProjGenLinGroup.mk (Units.ext rfl),show u=GeneralLinearGroup.scalar (Fin 2) c*m from rfl,map_mul,ProjGenLinGroup.mk_scalar,one_mul]
theorem full {G : Type*} [Group G] (f : G →* PGL(Fin 2,F)) (hin : Function.Injective f)
    (g h:G) (hg : 7 ∣ orderOf g) (hh : 8 ∣ orderOf h) : Function.Surjective f := by
  let S := f.range
  have hsl := Saturation7.contains f hin g h hg hh
  obtain ⟨a,ha⟩ := ProjGenLinGroup.mk_surjective (f h)
  have hn : ¬∃ c:Fˣ,c^2*a.det=1 := by
    intro e
    obtain ⟨s,hs⟩ := toSL e
    have h84 := exponent s
    rw [hs,ha] at h84
    have hbad := hh.trans (show orderOf h ∣ 84 from by rw [← orderOf_injective f hin]; exact orderOf_dvd_of_pow_eq_one h84)
    norm_num at hbad
  intro t
  obtain ⟨b,rfl⟩ := ProjGenLinGroup.mk_surjective t
  rcases cosets a.det b.det hn with hu|hu
  · obtain ⟨v,hv⟩ := toSL hu
    exact hv ▸ hsl v
  · obtain ⟨v,hv⟩ := toSL (m:=b*a⁻¹) (by simpa [div_eq_mul_inv] using hu)
    have hmem : v.toPGL * (f h) ∈ S := S.mul_mem (hsl v) ⟨h,rfl⟩
    rw [hv,← ha,← map_mul,inv_mul_cancel_right] at hmem
    exact hmem
end MO430497.FullPGL
end

-- SignedSeven
section
namespace MO430497.SignedSeven
open Matrix
open scoped MatrixGroups commutatorElement
private abbrev F := ZMod 7
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
def group : Subgroup (GL (Fin 2) F) where
  carrier := {a | a.det=1 ∨ a.det= -1}
  one_mem' := Or.inl (map_one _)
  mul_mem' {a b} ha hb := by rcases ha with ha|ha <;> rcases hb with hb|hb <;> simp [map_mul,ha,hb]
  inv_mem' {a} ha := by rcases ha with ha|ha <;> simp [map_inv,ha]
def proj : group →* PGL(Fin 2,F) := ProjGenLinGroup.mk.comp group.subtype
def central : group := ⟨GeneralLinearGroup.scalar (Fin 2) (-1:Fˣ),Or.inl (by simp [GeneralLinearGroup.det_scalar])⟩
theorem central_ne_one : central ≠ 1 := by
  intro h
  have e := congrArg (fun a:group => a.val.val 0 0) h
  change (-1:F)=1 at e
  exact (by decide : (-1:F)≠1) e
theorem center : central ∈ Subgroup.center group := by
  rw [Subgroup.mem_center_iff]
  intro a
  apply Subtype.ext
  exact (Subgroup.mem_center_iff.mp (show central.val ∈ Subgroup.center (GL (Fin 2) F) by rw [GeneralLinearGroup.center_eq_range_scalar]; exact ⟨-1,rfl⟩)) a.val
theorem proj_central : proj central=1 := ProjGenLinGroup.mk_scalar _
private theorem normalize : ∀ a:Fˣ,∃ c:Fˣ,c^2*a=1 ∨ c^2*a= -1 := by decide +kernel
theorem surj : Function.Surjective proj := by
  intro x
  obtain ⟨a,rfl⟩ := ProjGenLinGroup.mk_surjective x
  obtain ⟨c,hc⟩ := normalize a.det
  let m := GeneralLinearGroup.scalar (Fin 2) c*a
  have hm : m∈group := by
    change m.det=1 ∨ m.det= -1
    simpa only [m,map_mul,GeneralLinearGroup.det_scalar,Fintype.card_fin] using hc
  refine ⟨⟨m,hm⟩,?_⟩
  change ProjGenLinGroup.mk (GeneralLinearGroup.scalar (Fin 2) c*a)=_
  rw [map_mul,ProjGenLinGroup.mk_scalar,one_mul]
private theorem mu : ∀ c:Fˣ,c^2=1 ∨ c^2= -1 → c=1 ∨ c= -1 := by decide +kernel
theorem kernel (g:group) (hg:proj g=1) : g=1 ∨ g=central := by
  change ProjGenLinGroup.mk g.val=1 at hg
  rw [ProjGenLinGroup.mk_eq_one,GeneralLinearGroup.center_eq_range_scalar] at hg
  obtain ⟨c,hc⟩ := hg
  have hd : g.val.det=1 ∨ g.val.det= -1 := g.property
  rw [← hc,GeneralLinearGroup.det_scalar,Fintype.card_fin] at hd
  rcases mu c hd with e|e
  · left; apply Subtype.ext; simpa [e] using hc.symm
  · right; apply Subtype.ext; simpa only [e,central] using hc.symm
def fromSL : SL(2,F) →* group :=
  (SpecialLinearGroup.toGL (n:=Fin 2) (R:=F)).codRestrict group (fun g => Or.inl (by apply Units.ext; exact g.prop))
theorem central_comm : central∈commutator group := by
  have hc := Matrix.SL2.commutator_eq_top (by decide : (2:F) ≠ 0) (by decide : (2:F)^2 ≠ 1)
  let t : SL(2,F) := ⟨(GeneralLinearGroup.scalar (Fin 2) (-1:Fˣ)).val,by decide +kernel⟩
  have ht : fromSL t=central := Subtype.ext (Units.ext rfl)
  have hmem : central∈(commutator SL(2,F)).map fromSL := ⟨t,hc ▸ Subgroup.mem_top _,ht⟩
  rw [map_commutator_eq] at hmem
  exact (Subgroup.commutator_mono (show fromSL.range≤⊤ from le_top) (show fromSL.range≤⊤ from le_top)) hmem
theorem card : Nat.card group=2*Nat.card PGL(Fin 2,F) := by
  classical
  let a : proj.ker := ⟨1,map_one _⟩
  let z : proj.ker := ⟨central,proj_central⟩
  let f : Bool → proj.ker := fun b => if b then z else a
  have inj : Function.Injective f := by
    intro x y h
    cases x <;> cases y <;> try rfl
    all_goals apply False.elim; apply central_ne_one
    · exact (congrArg Subtype.val h).symm
    · exact congrArg Subtype.val h
  have sr : Function.Surjective f := by
    intro g
    rcases kernel g.val g.prop with h|h
    · exact ⟨false,Subtype.ext h.symm⟩
    · exact ⟨true,Subtype.ext h.symm⟩
  have he : Nat.card proj.ker=2 := by rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,sr⟩)]; simp
  rw [← proj.ker.card_mul_index,Subgroup.index_ker,he,MonoidHom.range_eq_top.mpr surj,Nat.card_congr (Subgroup.topEquiv).toEquiv]
end MO430497.SignedSeven
end

-- CartanSeven
section
namespace MO430497.CartanSeven
open Matrix
open scoped MatrixGroups
private abbrev F := ZMod 7
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private def mat (a b c d:F) (h:(!![a,b;c,d]:Matrix (Fin 2) (Fin 2) F).det≠0) :
    GL (Fin 2) F := GeneralLinearGroup.mkOfDetNeZero _ h
def r : SignedSeven.group := ⟨mat 2 (-3) 3 2 (by decide +kernel),Or.inr (by decide +kernel)⟩
def s : SignedSeven.group := ⟨mat 1 0 0 (-1) (by decide +kernel),Or.inr (by decide +kernel)⟩
theorem r8 : r^8=SignedSeven.central := by apply Subtype.ext; apply Units.ext; decide +kernel
theorem s2 : s*s=1 := by apply Subtype.ext; apply Units.ext; decide +kernel
theorem twist : s*r = r^7*s := by apply Subtype.ext; apply Units.ext; decide +kernel
def word (a:Fin 16 × Bool) : SignedSeven.group := r^(a.1:ℕ)*(if a.2 then s else 1)
def idx (a b:Fin 16 × Bool) : Fin 16 × Bool := (a.1+(if a.2 then 7 else 1)*b.1, xor a.2 b.2)
private def reduced (a : Fin 16 × Bool) : Matrix (Fin 2) (Fin 2) F := (word a).val.val
set_option maxHeartbeats 1400000 in
private theorem table : ∀ a b:Fin 16 × Bool, reduced (idx a b) = reduced a*reduced b := by decide +kernel
private theorem mt : ∀ a:Fin 16 × Bool,∃ b,idx a b=(0,false) := by decide +kernel
private theorem sep : ∀ a b:Fin 16 × Bool,reduced a=reduced b → a=b := by decide +kernel
theorem product (a b) : word (idx a b)=word a*word b := Subtype.ext (Units.ext (table a b))
theorem unique : Function.Injective word := fun _ _ h=>sep _ _ (congrArg (fun e:SignedSeven.group=>e.val.val) h)
def normalizer : Subgroup SignedSeven.group where
  carrier := Set.range word
  one_mem' := ⟨(0,false),by simp [word]⟩
  mul_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨idx a b,product _ _⟩
  inv_mem' := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨b,h⟩ := mt a
    have ab : word a*word b=1 := by rw [← product,h]; simp [word]
    exact ⟨b,eq_inv_of_mul_eq_one_right ab⟩
theorem central_mem : SignedSeven.central ∈ normalizer := ⟨(8,false),by simpa [word] using r8⟩
theorem card : Nat.card normalizer=32 := by
  change Nat.card (Set.range word)=32
  rw [← Nat.card_congr (Equiv.ofInjective word unique)]
  simp
theorem index : normalizer.index = 21 := by
  have h:=normalizer.card_mul_index
  rw [card,SignedSeven.card,ProjectiveAction.card] at h
  omega
end MO430497.CartanSeven
end

-- KleinData
section
namespace MO430497.KleinData
open SteinerSlots SteinerPolarMark
def atom : Fin 21→Fin 8→Fin 8 := ![![1,0,4,7,2,6,5,3],![1,0,5,4,3,2,7,6],![1,0,7,5,6,3,4,2],![2,4,0,6,1,7,3,5],![2,6,0,7,5,4,1,3],![2,7,0,4,3,6,5,1],![3,2,1,0,6,7,4,5],![3,4,7,0,1,6,5,2],![3,5,6,0,7,1,2,4],![4,2,1,5,0,3,7,6],![4,3,6,1,0,7,2,5],![4,7,5,6,0,2,3,1],![5,3,4,1,2,0,7,6],![5,4,6,7,1,0,2,3],![5,6,3,2,7,0,1,4],![6,3,5,1,7,2,0,4],![6,5,7,4,3,1,0,2],![6,7,3,2,5,4,0,1],![7,2,1,6,5,4,3,0],![7,5,3,2,6,1,4,0],![7,6,4,5,2,3,1,0]]
def block : Fin 14→Fin 3→Fin 21 := ![![2,5,18],![1,7,10],![0,14,16],![4,11,12],![3,8,17],![9,15,19],![6,13,20],![4,7,19],![2,8,12],![6,11,16],![10,14,18],![1,17,20],![5,13,15],![0,3,9]]
def gen0 : Fin 8→Fin 8 := ![0,2,6,4,5,1,7,3]
def gen0A : Fin 21→Fin 21 := ![5,4,3,15,16,17,10,11,9,13,12,14,0,1,2,20,18,19,8,6,7]
def gen0B : Fin 14→Fin 14 := ![4,3,0,2,5,6,1,9,13,10,8,7,11,12]
theorem gen0_atom : ∀ i j,gen0 (atom i j)=atom (gen0A i) (gen0 j):=by decide +kernel
def gen1 : Fin 8→Fin 8 := ![1,2,3,7,5,0,4,6]
def gen1A : Fin 21→Fin 21 := ![9,6,18,15,12,10,17,11,5,19,16,8,2,1,0,7,3,13,14,4,20]
def gen1B : Fin 14→Fin 14 := ![10,9,13,8,12,7,11,3,0,4,2,6,1,5]
theorem gen1_atom : ∀ i j,gen1 (atom i j)=atom (gen1A i) (gen1 j):=by decide +kernel
def normR : Fin 8→Fin 8 := ![2,4,1,7,6,3,5,0]
def normRA : Fin 21→Fin 21 := ![20,12,0,6,18,9,7,2,16,13,8,10,14,19,17,15,1,11,3,5,4]
def normRB : Fin 14→Fin 14 := ![13,8,11,10,9,12,7,0,2,1,4,3,5,6]
theorem normR_atom : ∀ i j,normR (atom i j)=atom (normRA i) (normR j):=by decide +kernel
def normS : Fin 8→Fin 8 := ![0,3,7,1,5,4,6,2]
def normSA : Fin 21→Fin 21 := ![6,8,7,20,18,19,0,2,1,13,12,14,10,9,11,15,16,17,4,5,3]
def normSB : Fin 14→Fin 14 := ![7,8,9,10,11,12,13,0,1,2,3,4,5,6]
theorem normS_atom : ∀ i j,normS (atom i j)=atom (normSA i) (normS j):=by decide +kernel
theorem atom_sep : ∀ i j:Fin 21,(∀ k,atom i k=atom j k) → i=j:=by decide +kernel
theorem block_sep : ∀ i j:Fin 14,(∀ k, ∃ l,block i k=block j l) → i=j:=by decide +kernel
theorem distinct : ∀ i, Function.Injective (block i):=by decide +kernel
theorem gen0_a_inj : Function.Injective gen0A:=by decide +kernel
theorem gen0_b_inj : Function.Injective gen0B:=by decide +kernel
theorem gen0_b_both : ∀ i v, (∃ j,block i j=v) ↔ (∃ j,block (gen0B i) j=gen0A v):=by decide +kernel
theorem gen1_a_inj : Function.Injective gen1A:=by decide +kernel
theorem gen1_b_inj : Function.Injective gen1B:=by decide +kernel
theorem gen1_b_both : ∀ i v, (∃ j,block i j=v) ↔ (∃ j,block (gen1B i) j=gen1A v):=by decide +kernel
theorem normR_a_inj : Function.Injective normRA:=by decide +kernel
theorem normR_b_inj : Function.Injective normRB:=by decide +kernel
theorem normR_b_both : ∀ i v, (∃ j,block i j=v) ↔ (∃ j,block (normRB i) j=normRA v):=by decide +kernel
theorem normS_a_inj : Function.Injective normSA:=by decide +kernel
theorem normS_b_inj : Function.Injective normSB:=by decide +kernel
theorem normS_b_both : ∀ i v, (∃ j,block i j=v) ↔ (∃ j,block (normSB i) j=normSA v):=by decide +kernel
end MO430497.KleinData
end

-- ResidualOrders
section
namespace MO430497.FrobeniusTests
namespace P31
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
variable {E : Type*} [Field E] [CharP E 31]
end P31
namespace P37
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩
variable {E : Type*} [Field E] [CharP E 37]
end P37
end MO430497.FrobeniusTests
namespace MO430497.ArithmeticFrobenius
open Function
variable {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Group G] [Finite G] [MulSemiringAction G S] [SMulCommClass G R S]
    [Algebra.IsInvariant R S G]
theorem period_dvd (Q : Ideal S) [Q.IsPrime] [Finite (S ⧸ Q)]
    (p f d : ℕ) (hQ : Nat.card (R ⧸ Q.under R) = p^f)
    (x : S) (hx : d ∣ minimalPeriod (fun t : S ⧸ Q => t^p) (Ideal.Quotient.mk Q x))
    (hcop : d.Coprime f) :
    ∃ σ : G, d ∣ orderOf σ := by
  obtain ⟨σ,hs⟩ := IsArithFrobAt.exists_of_isInvariant R G Q
  let F := fun t:S ⧸ Q => t^p
  have equivariant (y : S) :
      Ideal.Quotient.mk Q (σ • y) = F^[f] (Ideal.Quotient.mk Q y) := by
    rw [show F^[f] (Ideal.Quotient.mk Q y) = (Ideal.Quotient.mk Q y)^(p^f) from by
      simp [F,pow_iterate]]
    have hy := hs.mk_apply y
    change Ideal.Quotient.mk Q (σ • y) = (Ideal.Quotient.mk Q y)^Nat.card (R ⧸ Q.under R) at hy
    rw [hQ] at hy
    exact hy
  have iter (k : ℕ) :
      Ideal.Quotient.mk Q ((σ^k) • x) = (F^[f])^[k] (Ideal.Quotient.mk Q x) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',mul_smul,equivariant,ih,iterate_succ_apply']
  have hh := iter (orderOf σ)
  rw [pow_orderOf_eq_one,one_smul,← iterate_mul] at hh
  exact ⟨σ,hcop.dvd_of_dvd_mul_left (hx.trans (isPeriodicPt_iff_minimalPeriod_dvd.mp hh.symm))⟩
end MO430497.ArithmeticFrobenius
namespace MO430497.ArithmeticOrbit
open Function
theorem period8 {X : Type*} (g : X → X) (x : X) (h8 : g^[8] x = x) (h4 : g^[4] x ≠ x) :
    minimalPeriod g x = 8 := by
  have ha := isPeriodicPt_iff_minimalPeriod_dvd.mp (show IsPeriodicPt g 8 x from h8)
  have hb : ¬ minimalPeriod g x ∣ 4 := fun h => h4 (isPeriodicPt_iff_minimalPeriod_dvd.mpr h).eq
  have hz := Nat.le_of_dvd (by decide : 0 < 8) ha
  generalize hj : minimalPeriod g x = j at *
  interval_cases j <;> simp_all
theorem period7 {X : Type*} (g : X → X) (x : X) (h7 : g^[7] x = x) (h1 : g^[1] x ≠ x) :
    minimalPeriod g x = 7 := by
  have ha := isPeriodicPt_iff_minimalPeriod_dvd.mp (show IsPeriodicPt g 7 x from h7)
  exact ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp ha).resolve_left
    (fun h => h1 (isPeriodicPt_iff_minimalPeriod_dvd.mpr (h ▸ dvd_refl _)).eq)
end MO430497.ArithmeticOrbit
namespace MO430497.IntegralOctic
end MO430497.IntegralOctic
namespace MO430497.ResidualOrders
open Function Polynomial FrobeniusTests IntegralOctic
section
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
variable {E : Type*} [Field E] [CharP E 31]
end
section
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩
variable {E : Type*} [Field E] [CharP E 37]
end
end MO430497.ResidualOrders
end

-- SepticFrobenius
section
namespace MO430497.SepticFrobenius
namespace P31
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
variable {E : Type*} [Field E] [CharP E 31]
def poly (x : E) := (x^8 + x^7 - 13*x^6 + 3*x^5 + x^4 + 3*x^2 + 2*x + 3)
private theorem map_poly (h : E →+* E) (x : E) : h (poly x) = poly (h x) := by simp [poly,map_ofNat]
def r1 (x : E) := (-7*x^7 + 8*x^6 - x^5 - 13*x^4 - 13*x^3 + 15*x^2 - 12*x - 14)
private theorem step1 (x : E) (hf : poly x = 0) : (frobenius E 31)^[1] x = r1 x := by
  rw [Function.iterate_one]
  change x^31 = r1 x
  unfold poly at hf; unfold r1
  linear_combination (x^23 - x^22 + 14*x^21 + x^20 - 3*x^19 + 6*x^18 - 3*x^17 - 3*x^16 - x^15 - x^14 - 4*x^13 + 13*x^12 + 7*x^11 - 14*x^10 - 5*x^9 - 11*x^8 - 2*x^7 + 15*x^6 - 7*x^5 - 9*x^4 - 10*x^3 + 15*x^2 - 6*x + 15)*hf + (-x^28 + 6*x^27 - x^26 - 2*x^25 + 3*x^24 - 3*x^23 - 2*x^22 - x^21 - x^20 - 2*x^19 + 6*x^18 + 3*x^17 - 6*x^16 - 5*x^14 - x^13 + 7*x^12 - 3*x^11 - x^10 - 2*x^9 + 7*x^8 - 4*x^7 + 6*x^6 + x^5 + x^3 - 3*x^2 - 1)*(CharP.cast_eq_zero E 31)
private theorem roots (x : E) (hf : poly x=0) (k : Nat) : poly ((frobenius E 31)^[k] x) = 0 := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply', ← map_poly, ih, map_zero]
def r2 (x : E) := (7*x^7 - 10*x^6 - 8*x^5 - 14*x^4 - 14*x^3 + 8*x^2 + 10*x + 2)
private theorem compose2 (x : E) (hf : poly x = 0) : r1 (r1 x) = r2 x := by
  unfold poly at hf
  unfold r1 r2
  linear_combination (10*x^41 + 3*x^40 - 5*x^39 - x^38 - 9*x^37 + 4*x^36 - 10*x^35 + 2*x^34 + 9*x^33 - 2*x^32 - 15*x^31 - 10*x^30 - 4*x^29 + 7*x^28 + 14*x^27 - 13*x^26 + 12*x^25 + 8*x^24 - 14*x^23 + 4*x^22 - 3*x^21 - 9*x^20 - 9*x^19 + 15*x^18 + 14*x^17 + 5*x^16 - 4*x^15 + 12*x^14 + 11*x^13 + 8*x^12 - 4*x^11 - 3*x^10 - 11*x^9 - 6*x^8 + 13*x^7 - 10*x^6 - 12*x^5 + 11*x^4 - 9*x^3 + 8*x^2 - 14*x - 10)*hf + (185961*x^49 - 1487691*x^48 + 5286619*x^47 - 8573196*x^46 + 666856*x^45 + 16447857*x^44 + 8968981*x^43 - 118008064*x^42 + 166826577*x^41 + 101146535*x^40 - 413942956*x^39 - 125000624*x^38 + 1395071472*x^37 - 993941223*x^36 - 2036854778*x^35 + 2978088261*x^34 + 2863824501*x^33 - 7835295088*x^32 - 63613375*x^31 + 13038635671*x^30 - 5666616465*x^29 - 17948195912*x^28 + 18166532413*x^27 + 17152474450*x^26 - 31177305310*x^25 - 8103211610*x^24 + 43564785822*x^23 - 7148719494*x^22 - 44444040111*x^21 + 26997092036*x^20 + 37430915693*x^19 - 37506470365*x^18 - 18477959476*x^17 + 42343180938*x^16 + 3857995997*x^15 - 31340907931*x^14 + 10100071469*x^13 + 21420740119*x^12 - 10249801546*x^11 - 7634130405*x^10 + 9820350276*x^9 + 3065329324*x^8 - 3896590750*x^7 + 584790169*x^6 + 2070669889*x^5 + 21203506*x^4 - 257049031*x^3 + 197677850*x^2 + 152833660*x + 25748646)*(CharP.cast_eq_zero E 31)
private theorem step2 (x : E) (hf : poly x = 0) : (frobenius E 31)^[2] x = r2 x := by
  rw [show 2 = 1 + 1 by decide, Function.iterate_add_apply]
  rw [step1 _ (roots x hf 1), step1 x hf, compose2 x hf]
def r4 (x : E) := (8*x^7 - x^6 - 4*x^5 - 15*x^4 - 10*x^3 + 12*x^2 + 11*x - 1)
private theorem compose4 (x : E) (hf : poly x = 0) : r2 (r2 x) = r4 x := by
  unfold poly at hf
  unfold r2 r4
  linear_combination (10*x^41 + 14*x^40 + 4*x^39 - 11*x^38 + 3*x^37 - 3*x^36 + 8*x^35 + x^34 + 2*x^33 - 15*x^32 + x^31 - 9*x^29 + 2*x^28 - 5*x^27 - 3*x^26 - 10*x^25 + 15*x^24 + 3*x^23 - 6*x^22 + 6*x^21 - 6*x^20 - 12*x^19 + 2*x^18 - 9*x^17 + x^15 - 3*x^14 - 10*x^13 + 15*x^12 - x^11 + 4*x^10 + 6*x^9 + 11*x^8 + 11*x^7 - 13*x^6 + 2*x^5 - 10*x^4 - 10*x^3 - x^2 - 11)*hf + (185961*x^49 - 1859614*x^48 + 6482084*x^47 - 8827465*x^46 + 6379070*x^45 - 10965295*x^44 - 20325847*x^43 + 72027500*x^42 + 31900095*x^41 + 43986484*x^40 - 134934062*x^39 - 533072801*x^38 - 302100042*x^37 + 409874495*x^36 + 1668235175*x^35 + 2555402781*x^34 + 748309652*x^33 - 3294492484*x^32 - 7253861714*x^31 - 7634465395*x^30 - 1335248866*x^29 + 8445725063*x^28 + 14439492430*x^27 + 11512308720*x^26 + 48148850*x^25 - 12044247356*x^24 - 15454526497*x^23 - 8431116499*x^22 + 2908823137*x^21 + 10082904023*x^20 + 8797304949*x^19 + 2195161175*x^18 - 3337374298*x^17 - 4420667326*x^16 - 2155005634*x^15 + 402941569*x^14 + 1286416066*x^13 + 757140580*x^12 + 54688541*x^11 - 188804439*x^10 - 120984922*x^9 - 25757958*x^8 + 7698463*x^7 + 7418656*x^6 + 2632527*x^5 + 544749*x^4 + 66914*x^3 + 4040*x^2 + x - 8)*(CharP.cast_eq_zero E 31)
private theorem step4 (x : E) (hf : poly x = 0) : (frobenius E 31)^[4] x = r4 x := by
  rw [show 4 = 2 + 2 by decide, Function.iterate_add_apply]
  rw [step2 _ (roots x hf 2), step2 x hf, compose4 x hf]
private theorem compose8 (x : E) (hf : poly x = 0) : r4 (r4 x) = x := by
  unfold poly at hf
  unfold r4
  linear_combination (-15*x^41 + x^40 + 9*x^39 + x^38 - 4*x^37 + 6*x^36 - 12*x^35 + 9*x^34 - 7*x^33 + 12*x^32 + x^30 - 8*x^29 + 6*x^28 + 15*x^27 - 4*x^26 + 12*x^25 - x^24 - 4*x^23 - x^22 + 6*x^21 - 4*x^20 - 6*x^19 + 9*x^18 + 3*x^17 - 12*x^16 + 3*x^15 + 7*x^14 + 4*x^13 - 4*x^12 - 9*x^11 + 9*x^10 + 10*x^9 - 10*x^8 - 9*x^7 - 5*x^6 + 15*x^5 + 3*x^4 + 5*x^3 + 7*x^2 + 15*x + 7)*hf + (541201*x^49 - 473550*x^48 - 1716627*x^47 - 5719600*x^46 + 2993916*x^45 + 27177009*x^44 + 39027693*x^43 - 22701647*x^42 - 178412676*x^41 - 219896686*x^40 + 141579287*x^39 + 782795886*x^38 + 861874202*x^37 - 528061453*x^36 - 2565456319*x^35 - 2459809015*x^34 + 1484565278*x^33 + 6259548968*x^32 + 5345488350*x^31 - 3322854097*x^30 - 11682847867*x^29 - 8619720641*x^28 + 5829144586*x^27 + 16752610302*x^26 + 10200557924*x^25 - 8226073359*x^24 - 18083809173*x^23 - 8430625899*x^22 + 8941460077*x^21 + 14345354507*x^20 + 4201284016*x^19 - 7143252259*x^18 - 7708223256*x^17 - 697622138*x^16 + 3821654420*x^15 + 2419651464*x^14 - 489819278*x^13 - 1098014277*x^12 - 240988704*x^11 + 195982042*x^10 + 90368076*x^9 - 10469911*x^8 - 8274812*x^7 + 965807*x^6 + 300242*x^5 - 92966*x^4 + 11662*x^3 - 725*x^2 + 19*x - 1)*(CharP.cast_eq_zero E 31)
private theorem step8 (x : E) (hf : poly x = 0) : (frobenius E 31)^[8] x = x := by
  rw [show 8 = 4 + 4 by decide, Function.iterate_add_apply]
  rw [step4 _ (roots x hf 4), step4 x hf, compose8 x hf]
theorem orbit (x : E) (hx : poly x = 0) : (frobenius E 31)^[8] x = x ∧ (frobenius E 31)^[4] x ≠ x := by
  refine ⟨step8 x hx, ?_⟩
  rw [step4 x hx]
  intro h
  apply one_ne_zero (α := E)
  unfold poly at hx; unfold r4 at h
  linear_combination (-12*x^6 + 10*x^5 - 13*x^4 + 4*x^3 + 12*x^2 + 6*x + 13)*hx + (-14*x^7 + 14*x^6 - 5*x^5 + 2*x^4 - 15*x^3 + 9*x^2 - 10*x + 7)*h + (4*x^14 - 4*x^13 - 5*x^12 - x^10 + 7*x^9 + 5*x^8 - 10*x^7 + 6*x^6 + 2*x^5 + x^4 + x^3 - 2*x^2 - 4*x - 1)*(CharP.cast_eq_zero E 31)
end P31
namespace P31
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
open Polynomial SepticFanoChart Function
variable {E : Type*} [Field E] [CharP E 31]
private noncomputable def PP (x:E[X]): E[X]:=(x^8 + x^7 - 13*x^6 + 3*x^5 + x^4 + 3*x^2 + 2*x + 3)
private noncomputable def QQ (x:E[X]): E[X]:=(x^6 - 7*x^5 - 2*x^4 - 8*x^3 + 4*x^2 - 9*x - 2)
theorem period (hs : ((P (X:E[X]))^2 - 3 * (Q X)^2).Splits) :
    ∃ x : E, minimalPeriod (fun y:E=>y^31) x=8 := by
  have he : ((P (X:E[X]))^2-3*(Q X)^2) = QQ X * PP X := by
    unfold PP QQ P Q
    linear_combination (2*X^13 + 32*X^12 + 364*X^11 + 1907*X^10 + 5030*X^9 + 6302*X^8 + 1236*X^7 - 4733*X^6 - 3096*X^5 + 682*X^4 + 621*X^3 + 115*X^2 + X - 6) * (CharP.cast_eq_zero E[X] 31)
  rw [he] at hs
  have hz:(QQ (X:E[X])).natDegree=6 := by unfold QQ;compute_degree <;> norm_num
  have hn: QQ (X:E[X]) ≠ 0 := by intro h0; rw [h0,natDegree_zero] at hz;omega
  have hk: (PP (X:E[X])).natDegree=8 := by unfold PP; compute_degree <;> norm_num
  obtain ⟨x,hx⟩:=((splits_mul'.mp hs).2.resolve_right hn).exists_eval_eq_zero (degree_ne_of_natDegree_ne (by rw [hk];decide))
  have h:=orbit x (by simpa [PP,poly] using hx)
  exact ⟨x,ArithmeticOrbit.period8 _ _ h.1 h.2⟩
end P31
namespace P37
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩
variable {E : Type*} [Field E] [CharP E 37]
def poly (x : E) := (x^7 - 17*x^6 + 4*x^5 + 9*x^4 - x^3 + 2*x^2 - 12*x + 8)
private theorem map_poly (h : E →+* E) (x : E) : h (poly x) = poly (h x) := by simp [poly,map_ofNat]
def r1 (x : E) := (7*x^6 + 14*x^5 - 12*x^4 + 15*x^3 - 11*x^2 + 11*x + 10)
private theorem step1 (x : E) (hf : poly x = 0) : (frobenius E 37)^[1] x = r1 x := by
  rw [Function.iterate_one]
  change x^37 = r1 x
  unfold poly at hf; unfold r1
  linear_combination (x^30 + 17*x^29 - 11*x^28 - 5*x^27 - 8*x^26 - 2*x^25 + 10*x^24 - 18*x^23 - 2*x^22 - 10*x^21 - 5*x^20 + 12*x^19 + 3*x^18 + 5*x^17 - 11*x^16 + 17*x^15 - 9*x^14 - 13*x^13 - 12*x^12 + 4*x^11 + 18*x^10 - 8*x^9 + 7*x^8 + 7*x^7 - 15*x^6 + 13*x^5 + 18*x^4 - 6*x^3 + 13*x^2 + 6*x + 8)*hf + (8*x^35 - 7*x^34 - 5*x^33 + 13*x^30 - 16*x^29 - x^27 - x^26 + 13*x^25 - 7*x^24 + 3*x^23 - 9*x^22 + 8*x^21 + 2*x^20 - 11*x^19 + 19*x^16 - 13*x^15 - 2*x^14 + 4*x^13 - 7*x^12 + 11*x^11 + 4*x^10 - 5*x^9 + 4*x^8 - 4*x^7 + 6*x^6 + x^5 - 8*x^4 + 5*x^3 - x^2 + x - 2)*(CharP.cast_eq_zero E 37)
private theorem roots (x : E) (hf : poly x=0) (k : Nat) : poly ((frobenius E 37)^[k] x) = 0 := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply', ← map_poly, ih, map_zero]
def r2 (x : E) := (18*x^6 - 11*x^5 + 7*x^4 - 6*x^3 - 13*x^2 - 9*x + 10)
private theorem compose2 (x : E) (hf : poly x = 0) : r1 (r1 x) = r2 x := by
  unfold poly at hf
  unfold r1 r2
  linear_combination (-3*x^29 - 13*x^28 - 4*x^27 - 14*x^26 + 11*x^25 + 10*x^24 + 14*x^23 + 10*x^22 + 11*x^21 - 9*x^20 - 5*x^19 + 4*x^17 + 13*x^16 + 5*x^14 + 16*x^13 - 9*x^12 - 3*x^11 + 11*x^10 - x^9 + 10*x^8 + 8*x^7 - 13*x^6 + 7*x^5 + 6*x^4 - 17*x^3 + 5*x + 2)*hf + (22258*x^36 + 267094*x^35 + 1106531*x^34 + 1558055*x^33 - 182609*x^32 + 913036*x^31 + 4918487*x^30 - 766115*x^29 + 12969899*x^28 + 13593402*x^27 - 30043497*x^26 + 63282768*x^25 - 33637719*x^24 - 9605127*x^23 + 194914372*x^22 - 350876977*x^21 + 515756393*x^20 - 523523904*x^19 + 460362375*x^18 - 199390551*x^17 + 18355917*x^16 + 158367008*x^15 - 176433895*x^14 + 154956300*x^13 - 25834078*x^12 - 5366213*x^11 + 49066135*x^10 - 27276366*x^9 + 17107403*x^8 + 14496722*x^7 - 781055*x^6 + 6186204*x^5 + 705494*x^4 - 247142*x^3 + 2425751*x^2 + 1443762*x + 224162)*(CharP.cast_eq_zero E 37)
private theorem step2 (x : E) (hf : poly x = 0) : (frobenius E 37)^[2] x = r2 x := by
  rw [show 2 = 1 + 1 by decide, Function.iterate_add_apply]
  rw [step1 _ (roots x hf 1), step1 x hf, compose2 x hf]
def r4 (x : E) := (17*x^6 - 10*x^5 - 14*x^4 + 6*x^3 + 7*x^2 + 10*x - 6)
private theorem compose4 (x : E) (hf : poly x = 0) : r2 (r2 x) = r4 x := by
  unfold poly at hf
  unfold r2 r4
  linear_combination (13*x^29 + 13*x^28 - 5*x^27 - 10*x^26 - 13*x^25 + 12*x^24 + 9*x^23 + 8*x^22 - 16*x^21 + 7*x^20 + 10*x^19 + 3*x^17 + 3*x^16 + 9*x^14 - 12*x^13 + 5*x^12 - 3*x^11 + 3*x^10 - 15*x^9 + 12*x^8 - 8*x^7 - 17*x^6 + 5*x^5 - 15*x^4 + 7*x^3 - 8*x^2 - 14*x - 3)*hf + (16546487*x^36 - 60670448*x^35 + 131299446*x^34 - 226589284*x^33 + 245754011*x^32 - 206817173*x^31 + 190830216*x^30 - 182732890*x^29 + 399227917*x^28 - 566591870*x^27 + 468117370*x^26 - 401770743*x^25 + 122717849*x^24 - 163268243*x^23 + 543056088*x^22 - 456628608*x^21 + 424077761*x^20 - 172412174*x^19 - 126454924*x^18 - 227195318*x^17 + 304667160*x^16 - 197452177*x^15 + 159083010*x^14 + 96819360*x^13 - 28856686*x^12 - 149573766*x^11 + 73070007*x^10 - 27550101*x^9 - 7651407*x^8 + 31840633*x^7 + 23379978*x^6 - 32388792*x^5 - 3764878*x^4 + 7857329*x^3 + 2068307*x^2 - 2499549*x + 458450)*(CharP.cast_eq_zero E 37)
private theorem step4 (x : E) (hf : poly x = 0) : (frobenius E 37)^[4] x = r4 x := by
  rw [show 4 = 2 + 2 by decide, Function.iterate_add_apply]
  rw [step2 _ (roots x hf 2), step2 x hf, compose4 x hf]
def r6 (x : E) := (5*x^6 + 7*x^5 - 6*x^4 + 8*x^3 - x^2 + 13*x - 14)
private theorem compose6 (x : E) (hf : poly x = 0) : r4 (r2 x) = r6 x := by
  unfold poly at hf
  unfold r4 r2 r6
  linear_combination (2*x^29 + 2*x^28 - 15*x^27 + 7*x^26 - 2*x^25 - x^24 + 2*x^23 - 6*x^22 - 13*x^21 - 13*x^20 + 9*x^19 + 13*x^18 + 4*x^17 - 5*x^16 - 17*x^15 + 16*x^14 + 9*x^13 - 6*x^11 + 14*x^10 - 10*x^9 - x^8 - 12*x^7 - 7*x^6 - 2*x^5 + 8*x^4 - 13*x^2 + 16*x + 3)*hf + (15627238*x^36 - 57299872*x^35 + 124005029*x^34 - 214000992*x^33 + 232101021*x^32 - 195327324*x^31 + 180248384*x^30 - 172641751*x^29 + 377161371*x^28 - 535287357*x^27 + 442250455*x^26 - 379542163*x^25 + 115943399*x^24 - 154166491*x^23 + 512960637*x^22 - 431290408*x^21 + 400544223*x^20 - 162900269*x^19 - 119592065*x^18 - 214515323*x^17 + 287576580*x^16 - 186280349*x^15 + 150324314*x^14 + 91544843*x^13 - 27285784*x^12 - 141192009*x^11 + 68764515*x^10 - 26031084*x^9 - 7207013*x^8 + 30099519*x^7 + 22087254*x^6 - 30511256*x^5 - 3591626*x^4 + 7387463*x^3 + 1956424*x^2 - 2346315*x + 428832)*(CharP.cast_eq_zero E 37)
private theorem step6 (x : E) (hf : poly x = 0) : (frobenius E 37)^[6] x = r6 x := by
  rw [show 6 = 4 + 2 by decide, Function.iterate_add_apply]
  rw [step4 _ (roots x hf 2), step2 x hf, compose6 x hf]
private theorem compose7 (x : E) (hf : poly x = 0) : r6 (r1 x) = x := by
  unfold poly at hf
  unfold r6 r1
  linear_combination (-18*x^29 - 4*x^28 + 13*x^27 - 10*x^26 - 8*x^25 - 14*x^24 - 17*x^23 - 3*x^22 + 4*x^21 - 11*x^20 + x^19 - 7*x^18 + 4*x^17 - 2*x^16 + 4*x^15 + x^14 - 7*x^12 - 8*x^11 - 14*x^9 - 11*x^8 + 15*x^7 - 5*x^6 - 10*x^5 + 2*x^4 + 13*x^3 - 7*x^2 - 10*x + 5)*hf + (15899*x^36 + 190774*x^35 + 790383*x^34 + 1112907*x^33 - 130438*x^32 + 652159*x^31 + 3511830*x^30 - 560854*x^29 + 9221392*x^28 + 9679401*x^27 - 21434476*x^26 + 45116516*x^25 - 24092733*x^24 - 6837854*x^23 + 138620572*x^22 - 250188826*x^21 + 368261788*x^20 - 375208041*x^19 + 331379946*x^18 - 147211985*x^17 + 18042621*x^16 + 108489437*x^15 - 123383712*x^14 + 109735143*x^13 - 19701216*x^12 - 2638785*x^11 + 33793291*x^10 - 19083022*x^9 + 12188698*x^8 + 9884293*x^7 - 502773*x^6 + 4304246*x^5 + 456296*x^4 - 151154*x^3 + 1681106*x^2 + 989526*x + 152648)*(CharP.cast_eq_zero E 37)
private theorem step7 (x : E) (hf : poly x = 0) : (frobenius E 37)^[7] x = x := by
  rw [show 7 = 6 + 1 by decide, Function.iterate_add_apply]
  rw [step6 _ (roots x hf 1), step1 x hf, compose7 x hf]
theorem orbit (x : E) (hx : poly x = 0) : (frobenius E 37)^[7] x = x ∧ (frobenius E 37)^[1] x ≠ x := by
  refine ⟨step7 x hx, ?_⟩
  rw [step1 x hx]
  intro h
  apply one_ne_zero (α := E)
  unfold poly at hx; unfold r1 at h
  linear_combination (17*x^5 + 11*x^4 + 5*x^3 + 13*x^2 + 11*x - 3)*hx + (-13*x^6 - 3*x^5 - 11*x^3 - 3*x^2 + 11*x - 16)*h + (2*x^12 + 13*x^11 + 3*x^9 + 5*x^8 + 6*x^6 + 6*x^5 - 8*x^4 + 16*x^3 - 6*x^2 - 2*x + 5)*(CharP.cast_eq_zero E 37)
end P37
namespace P37
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩
open Polynomial SepticFanoChart Function
variable {E : Type*} [Field E] [CharP E 37]
private noncomputable def PP (x:E[X]): E[X]:=(x^7 - 17*x^6 + 4*x^5 + 9*x^4 - x^3 + 2*x^2 - 12*x + 8)
private noncomputable def QQ (x:E[X]): E[X]:=(x^7 - x^6 + 4*x^5 - 2*x^4 - x^3 + 13*x^2 - 12*x - 8)
theorem period (hs : ((P (X:E[X]))^2 - 1 * (Q X)^2).Splits) :
    ∃ x : E, minimalPeriod (fun y:E=>y^37) x=7 := by
  have he : ((P (X:E[X]))^2-1*(Q X)^2) = QQ X * PP X := by
    unfold PP QQ P Q
    linear_combination (2*X^13 + 29*X^12 + 309*X^11 + 1576*X^10 + 4215*X^9 + 5337*X^8 + 1031*X^7 - 4039*X^6 - 2593*X^5 + 624*X^4 + 524*X^3 + 69*X^2) * (CharP.cast_eq_zero E[X] 37)
  rw [he] at hs
  have hz:(QQ (X:E[X])).natDegree=7 := by unfold QQ;compute_degree <;> norm_num
  have hn: QQ (X:E[X]) ≠ 0 := by intro h0; rw [h0,natDegree_zero] at hz;omega
  have hk: (PP (X:E[X])).natDegree=7 := by unfold PP; compute_degree <;> norm_num
  obtain ⟨x,hx⟩:=((splits_mul'.mp hs).2.resolve_right hn).exists_eval_eq_zero (degree_ne_of_natDegree_ne (by rw [hk];decide))
  have h:=orbit x (by simpa [PP,poly] using hx)
  exact ⟨x,ArithmeticOrbit.period7 _ _ h.1 h.2⟩
end P37
end MO430497.SepticFrobenius
end

-- KleinAction
section
namespace MO430497.KleinAction
open KleinData Matrix
open scoped MatrixGroups
abbrev M:=PGL(Fin 2,ZMod 7)
abbrev P:=Equiv.Perm (Fin 8)
abbrev A:=Equiv.Perm (Fin 21)
abbrev V:=Equiv.Perm (Fin 14)
def encl (b:Fin 14)(x:Fin 21):Prop:=∃ i,block b i=x
def Match (p:P)(a:A)(v:V):Prop:=
  (∀ i j,p (atom i j)=atom (a i) (p j)) ∧ (∀ i t,encl i t ↔ encl (v i) (a t))
theorem mon : Match 1 1 1:=⟨fun _ _=>rfl,fun _ _=>Iff.rfl⟩
theorem mul {p p':P}{a a':A}{v v':V}(h:Match p a v)(h':Match p' a' v'):Match (p*p') (a*a') (v*v'):=by
  constructor
  · intro i j;change p (p' _)=_;rw [h'.1,h.1];rfl
  · intro i t;exact (h'.2 i t).trans (h.2 _ _)
theorem inv {p:P}{a:A}{v:V}(h:Match p a v):Match p⁻¹ a⁻¹ v⁻¹:=by
  constructor
  · intro i j;apply p.injective
    simp [h.1]
  · intro i t; obtain ⟨i,rfl⟩:=v.surjective i;obtain ⟨t,rfl⟩:=a.surjective t;simpa using (h.2 i t).symm
theorem unique {p:P}{a a':A}{v v':V}(h:Match p a v)(h':Match p a' v'):a=a' ∧ v=v':=by
  have e:a=a':=by
    apply Equiv.ext;intro i;apply atom_sep;intro t;obtain ⟨j,rfl⟩:=p.surjective t
    exact (h.1 i j).symm.trans (h'.1 i j)
  refine ⟨e,?_⟩;subst a'
  apply Equiv.ext;intro i;apply block_sep;intro t
  obtain ⟨x,hx⟩:=a.surjective (block (v i) t)
  exact (h'.2 i x).mp ((h.2 i x).mpr ⟨t,hx.symm⟩) |> fun ⟨k,hk⟩=>⟨k,hx.symm.trans hk.symm⟩
def lift : Subgroup M where
  carrier:={g | ∃ a v,Match (ProjectiveAction.perm g) a v}
  one_mem':=⟨1,1,by simpa using mon⟩
  mul_mem':=by rintro a b ⟨s,t,h1⟩ ⟨s',t',h2⟩;exact ⟨s*s',t*t',by simpa only [map_mul] using mul h1 h2⟩
  inv_mem':=by rintro a ⟨s,t,h1⟩;exact ⟨s⁻¹,t⁻¹,by simpa only [map_inv] using inv h1⟩
noncomputable def ofInj {n:ℕ} (f:Fin n→Fin n) (h:Function.Injective f):Equiv.Perm (Fin n):=Equiv.ofBijective f ⟨h,Finite.surjective_of_injective h⟩
abbrev gen (i:Fin 3):M:=ProjGenLinGroup.mk (MobiusModel.unit i)
private theorem realiz (i:Fin 3)(j:Fin 8):ProjectiveAction.perm (gen i) j=MobiusModel.perm i j:=by rw [gen,ProjectiveAction.mk,MobiusModel.realizes]
theorem mm0 : Match (ProjectiveAction.perm (gen 0)) (ofInj _ gen0_a_inj) (ofInj _ gen0_b_inj):=by
  constructor
  · intro i j;rw [realiz,realiz];exact gen0_atom i j
  · intro i t;exact gen0_b_both i t
theorem mm1 : Match (ProjectiveAction.perm (gen 1)) (ofInj _ gen1_a_inj) (ofInj _ gen1_b_inj):=by
  constructor
  · intro i j;rw [realiz,realiz];exact gen1_atom i j
  · intro i t;exact gen1_b_both i t
private theorem divorder (p:Equiv.Perm (Fin 8)) (g:Fin 8→Fin 8) (d:ℕ)(pt:Fin 8)
    (eq:∀ i,p i=g i) (h:Function.minimalPeriod g pt=d) : d ∣ orderOf p:=by
  apply h ▸ Function.isPeriodicPt_iff_minimalPeriod_dvd.mp
  change g^[orderOf p] pt=pt
  rw [show g=(fun i=>p i) from (funext eq).symm,←Equiv.Perm.coe_pow,pow_orderOf_eq_one];rfl
theorem o0 : 7 ∣ orderOf (gen 0):=by
  rw [←orderOf_injective ProjectiveAction.perm ProjectiveAction.inj]
  apply divorder _ gen0 7 1 (realiz 0)
  exact ArithmeticOrbit.period7 _ _ (by decide) (by decide)
theorem o1 : 8 ∣ orderOf (gen 1):=by
  rw [←orderOf_injective ProjectiveAction.perm ProjectiveAction.inj]
  apply divorder _ gen1 8 0 (realiz 1)
  exact ArithmeticOrbit.period8 _ _ (by decide) (by decide)
theorem lift_top: lift=⊤:=by
  let g:lift:=⟨gen 0,_,_,mm0⟩
  let h:lift:=⟨gen 1,_,_,mm1⟩
  have hg:7∣orderOf g:=by rw [←orderOf_injective lift.subtype Subtype.val_injective];exact o0
  have hh:8∣orderOf h:=by rw [←orderOf_injective lift.subtype Subtype.val_injective];exact o1
  exact top_unique fun t _=>by obtain ⟨z,hz⟩:=FullPGL.full lift.subtype Subtype.val_injective g h hg hh t;exact hz ▸ z.property
theorem both (g:M):∃ a v, Match (ProjectiveAction.perm g) a v:=show g∈lift from lift_top ▸ Subgroup.mem_top _
noncomputable def action : M→*V where
  toFun g:=(both g).choose_spec.choose
  map_one':= (unique ((both 1).choose_spec.choose_spec) (by simpa using mon)).2
  map_mul' a b:= (unique ((both (a*b)).choose_spec.choose_spec) (by rw [map_mul];exact mul (both a).choose_spec.choose_spec (both b).choose_spec.choose_spec)).2
theorem action_matches (g:M):∃ a,Match (ProjectiveAction.perm g) a (action g):=⟨_,(both g).choose_spec.choose_spec⟩
end MO430497.KleinAction
end

-- KleinFaithful
section
namespace MO430497.KleinFaithful
open KleinAction KleinData
private theorem sepInc : ∀ i j:Fin 21,(∀ b:Fin 14,(∃ k,block b k=i) ↔ ∃ k,block b k=j) → i=j:=by decide +kernel
private theorem fix0 (x:Fin 8) (hh:∀ i j:Fin 21,atom i (atom j 0)=0 → atom i (atom j x)=x):x=0:=by revert x;decide +kernel
private theorem reach : ∀ x:Fin 8,x=0 ∨ ∃ i,atom i 0=x:=by decide +kernel
theorem match_id {p:P}{a:A}(h:Match p a 1):p=1:=by
  have ea (i):a i=i:=by
    apply sepInc
    intro b;exact (h.2 b i).symm
  have comm (i j): p (atom i j)=atom i (p j):=by simpa only [ea] using h.1 i j
  have z:p 0=0:=by
    apply fix0;intro i j eq
    rw [←comm,←comm,eq]
  apply Equiv.ext;intro j
  rcases reach j with rfl|⟨i,rfl⟩
  · exact z
  · rw [comm,z];rfl
theorem faithful:Function.Injective action:=by
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  obtain ⟨a,ha⟩:=action_matches g
  rw [hg] at ha
  apply ProjectiveAction.inj
  rw [map_one];exact match_id ha
end MO430497.KleinFaithful
end

-- KleinGraph
section
namespace MO430497.KleinGraph
open KleinAction KleinData
abbrev I:=Fin 14
def mask : I→ℕ:=![5376,3200,9728,896,10496,12416,6656,42,25,76,7,82,97,52]
abbrev E (a b:I):Prop:=(mask a).testBit b.val=true
theorem edge : ∀ i j:I, E i j ↔ i≠j ∧ ∃ t, (∃ k,block i k=t) ∧ ∃ l,block j l=t:=by decide +kernel
def Γ : Subgroup V where
  carrier:={v | ∀ i j,E i j ↔ E (v i) (v j)}
  one_mem':=fun _ _=>Iff.rfl
  mul_mem':=fun {_ _} h h' i j=>(h' i j).trans (h _ _)
  inv_mem':=by intro v h i j;obtain ⟨i,rfl⟩:=v.surjective i;obtain ⟨j,rfl⟩:=v.surjective j;simpa using (h i j).symm
theorem match_mem {p:P}{a:A}{v:V}(hm:Match p a v):v∈Γ:=by
  intro i j;rw [edge,edge]
  constructor
  · rintro ⟨ne,t,ht,ht'⟩
    exact ⟨fun e=>ne (v.injective e),a t,(hm.2 i t).mp ht,(hm.2 j t).mp ht'⟩
  · rintro ⟨ne,t,ht,ht'⟩
    obtain ⟨u,rfl⟩:=a.surjective t
    exact ⟨fun e=>ne (congrArg v e),u,(hm.2 i u).mpr ht,(hm.2 j u).mpr ht'⟩
theorem fixed (v:V) (hv:v∈Γ) (f0:v 0=0) (f1:v 1=1) (f3:v 3=3): v=1:=by
  have E' (i j:I) (fj:v j=j) (he:E i j):E (v i) j:=fj ▸ (hv i j).mp he
  have N' (i j:I) (fj:v j=j) (hn:i≠j):v i≠j:=fun e=>hn (v.injective (e.trans fj.symm))
  have f7:v 7=7:=(show ∀ t:I,E t 1 → E t 3 → t=7 by decide +kernel) _ (E' 7 1 f1 (by decide)) (E' 7 3 f3 (by decide))
  have f8:v 8=8:=(show ∀ t:I,E t 0 → E t 3 → t=8 by decide +kernel) _ (E' 8 0 f0 (by decide)) (E' 8 3 f3 (by decide))
  have f9:v 9=9:=(show ∀ t:I,E t 3 → t≠7 → t≠8 → t=9 by decide +kernel) _ (E' 9 3 f3 (by decide)) (N' 9 7 f7 (by decide)) (N' 9 8 f8 (by decide))
  have f10:v 10=10:=(show ∀ t:I,E t 0 → E t 1 → t=10 by decide +kernel) _ (E' 10 0 f0 (by decide)) (E' 10 1 f1 (by decide))
  have f11:v 11=11:=(show ∀ t:I,E t 1 → t≠7 → t≠10 → t=11 by decide +kernel) _ (E' 11 1 f1 (by decide)) (N' 11 7 f7 (by decide)) (N' 11 10 f10 (by decide))
  have f12:v 12=12:=(show ∀ t:I,E t 0 → t≠8 → t≠10 → t=12 by decide +kernel) _ (E' 12 0 f0 (by decide)) (N' 12 8 f8 (by decide)) (N' 12 10 f10 (by decide))
  have f2:v 2=2:=(show ∀ t:I,E t 10 → t≠0 → t≠1 → t=2 by decide +kernel) _ (E' 2 10 f10 (by decide)) (N' 2 0 f0 (by decide)) (N' 2 1 f1 (by decide))
  have f4:v 4=4:=(show ∀ t:I,E t 8 → t≠0 → t≠3 → t=4 by decide +kernel) _ (E' 4 8 f8 (by decide)) (N' 4 0 f0 (by decide)) (N' 4 3 f3 (by decide))
  have f5:v 5=5:=(show ∀ t:I,E t 7 → t≠1 → t≠3 → t=5 by decide +kernel) _ (E' 5 7 f7 (by decide)) (N' 5 1 f1 (by decide)) (N' 5 3 f3 (by decide))
  have f6:v 6=6:=(show ∀ t:I,E t 9 → t≠2 → t≠3 → t=6 by decide +kernel) _ (E' 6 9 f9 (by decide)) (N' 6 2 f2 (by decide)) (N' 6 3 f3 (by decide))
  have f13:v 13=13:=(show ∀ t:I,t≠0 → t≠1 → t≠2 → t≠3 → t≠4 → t≠5 → t≠6 → t≠7 → t≠8 → t≠9 → t≠10 → t≠11 → t≠12 → t=13 by intro t;fin_cases t <;> simp) _ (N' 13 0 f0 (by decide)) (N' 13 1 f1 (by decide)) (N' 13 2 f2 (by decide)) (N' 13 3 f3 (by decide)) (N' 13 4 f4 (by decide)) (N' 13 5 f5 (by decide)) (N' 13 6 f6 (by decide)) (N' 13 7 f7 (by decide)) (N' 13 8 f8 (by decide)) (N' 13 9 f9 (by decide)) (N' 13 10 f10 (by decide)) (N' 13 11 f11 (by decide)) (N' 13 12 f12 (by decide))
  apply Equiv.ext;intro i;fin_cases i <;> assumption
abbrev Frame (u:I×I×I):Prop:=
  let (a,b,c):=u
  a≠b ∧ b≠c ∧ c≠a ∧ (mask a &&& mask b)≠0 ∧ (mask a &&& mask c)≠0 ∧
    (mask a &&& mask b &&& mask c)=0
private theorem pair : ∀ i j:I, (mask i &&& mask j)≠0 ↔ ∃ k,E i k ∧ E j k:=by decide +kernel
private theorem tri : ∀ i j l:I,(mask i &&& mask j &&& mask l)=0 ↔ ¬∃ k,E i k ∧ E j k ∧ E l k:=by decide +kernel
theorem frame (v:V) (hv:v∈Γ):Frame (v 0,v 1,v 3):=by
  refine ⟨v.injective.ne (by decide),v.injective.ne (by decide),v.injective.ne (by decide),?_,?_,?_⟩
  · apply (pair _ _).mpr
    obtain ⟨k,h1,h2⟩:=(pair 0 1).mp (by decide)
    exact ⟨v k,(hv _ _).mp h1,(hv _ _).mp h2⟩
  · apply (pair _ _).mpr
    obtain ⟨k,h1,h2⟩:=(pair 0 3).mp (by decide)
    exact ⟨v k,(hv _ _).mp h1,(hv _ _).mp h2⟩
  · apply (tri _ _ _).mpr
    rintro ⟨t,h1,h2,h3⟩
    obtain ⟨k,rfl⟩:=v.surjective t
    exact (tri 0 1 3).mp (by decide) ⟨k,(hv _ _).mpr h1,(hv _ _).mpr h2,(hv _ _).mpr h3⟩
private def frames : Finset (I×I×I):= Finset.univ.filter Frame
private theorem count : frames.card=336:=by decide +kernel
theorem card:Nat.card Γ≤336:=by
  classical
  let f (g:Γ):frames:=⟨(g.1 0,g.1 1,g.1 3), Finset.mem_filter.mpr ⟨Finset.mem_univ _,frame _ g.property⟩⟩
  have fi:Function.Injective f:=by
    intro a b eq
    have V0:a.1 0=b.1 0:=congrArg (fun z:frames=>z.val.1) eq
    have V1:a.1 1=b.1 1:=congrArg (fun z:frames=>z.val.2.1) eq
    have V3:a.1 3=b.1 3:=congrArg (fun z:frames=>z.val.2.2) eq
    have VV:=fixed (b.1⁻¹*a.1) (Γ.mul_mem (Γ.inv_mem b.property) a.property) (by simp [V0]) (by simp [V1]) (by simp [V3])
    apply Subtype.ext;exact inv_mul_eq_one.mp VV |>.symm
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,count] using Nat.card_le_card_of_injective f fi
noncomputable def iso : M ≃* Γ:=by
  let φ:M→*Γ:=action.codRestrict Γ fun g=>by obtain ⟨a,ha⟩:=action_matches g;exact match_mem ha
  have hi:Function.Injective φ:=fun _ _ e=>KleinFaithful.faithful (congrArg Subtype.val e)
  apply MulEquiv.ofBijective φ ⟨hi,?_⟩
  exact ((Nat.bijective_iff_injective_and_card φ).mpr ⟨hi,le_antisymm (Nat.card_le_card_of_injective φ hi) (by rw [ProjectiveAction.card];exact card)⟩).2
end MO430497.KleinGraph
end

-- SepticMarkedGram
section
namespace MO430497.SepticMarkedGram
open SepticFanoChart SepticPoleAction FanoNormPublic SteinerPolarMark
variable {E:Type*} [Field E] [CharZero E]
private theorem vieta (x a b c:E) (hab:a≠b) (hac:a≠c) (hbc:b≠c)
   (ha:Inc x a=0) (hb:Inc x b=0) (hc:Inc x c=0):
   c0 x= -c3 x*a*b*c ∧ c1 x=c3 x*(a*b+b*c+c*a) ∧ c2 x= -c3 x*(a+b+c):=by
  unfold Inc at ha hb hc
  have red (s t:E) (ne:s≠t) (h:c3 x*s^3+c2 x*s^2+c1 x*s+c0 x=0)
      (j:c3 x*t^3+c2 x*t^2+c1 x*t+c0 x=0):
      c3 x*(s^2+s*t+t^2)+c2 x*(s+t)+c1 x=0:=by
    have e:(s-t)*(c3 x*(s^2+s*t+t^2)+c2 x*(s+t)+c1 x)=0:=by linear_combination h-j
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne)
  have r:=red a b hab ha hb
  have s:=red a c hac ha hc
  have e:(b-c)*(c3 x*(a+b+c)+c2 x)=0:=by linear_combination r-s
  have t:=(mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hbc)
  refine ⟨?_,?_,?_⟩
  · linear_combination ha-a*r+a*b*t
  · linear_combination r-(a+b)*t
  · linear_combination t
private theorem rn : ∀ i:Fin 7, row i 0≠row i 1 ∧ row i 0≠row i 2 ∧ row i 1≠row i 2:=by decide +kernel
private theorem rnE : ∀ i:Fin 7,∀ j:Fin 3,
    KleinGraph.E (Fin.castAdd 7 i) (Fin.natAdd 7 (row i j)) ∧
    KleinGraph.E (Fin.natAdd 7 i) (Fin.castAdd 7 (row i j)):=by decide +kernel
private theorem nsum (x:Fin 7→E) (i:Fin 7):
   N x i=x (row i 0)+x (row i 1)+x (row i 2):=by fin_cases i <;> rfl
abbrev point (i:Fin 7):Fin 14:=Fin.castAdd 7 i
abbrev line (i:Fin 7):Fin 14:=Fin.natAdd 7 i
theorem law (v:E) (r s:Fin 7→E) (hi:Function.Injective s)
    (hr:∀ i,F v (r i)=0) (hf:∀ i j, Inc (r i) (s (row i j))=0) (i:Fin 7) (t:Fin 6):
    N (fun j=>poles (s j) t) i=constants v t+∑ j:Fin 6,(matrixC j t:E)*poles (r i) j:=by
  obtain ⟨ha,hb,hc⟩:=rn i
  obtain ⟨h0,h1,h2⟩:=vieta _ _ _ _ (hi.ne ha) (hi.ne hb) (hi.ne hc) (hf i 0) (hf i 1) (hf i 2)
  have hp:r i-1≠0:=by
    intro h;have e:=hr i;rw [sub_eq_zero.mp h] at e;norm_num [F,P,Q] at e
  have hm:r i+1≠0:=by
    intro h;have e:=hr i;rw [show r i= -1 from by linear_combination h] at e;norm_num [F,P,Q] at e
  rw [nsum]
  exact incidence_matrix _ _ _ _ _ hp hm (hr i) h0 h1 h2 t
theorem on_marked (v:E) (f:Fin 14→E) (hi:Function.Injective f)
  (hf:∀ i j,KleinGraph.E i j ↔ Inc (f i) (f j)=0)
  (hs:∀ i:Fin 7,F v (f (point i))=0 ∧ F (-v) (f (line i))=0) (i:Fin 7) (t:Fin 6):
  N (fun j=>poles (f (line j)) t) i=constants v t+∑ j:Fin 6,(matrixC j t:E)*poles (f (point i)) j ∧
  N (fun j=>poles (f (point j)) t) i=constants (-v) t+∑ j:Fin 6,(matrixC j t:E)*poles (f (line i)) j:=by
  refine ⟨law v _ _ (hi.comp (by intro a b e;apply Fin.ext;have:=congrArg Fin.val e;change 7 + a.val = 7 + b.val at this;omega)) (fun i=>(hs i).1) (fun i j=>(hf _ _).1 (rnE i j).1) i t,?_⟩
  exact law (-v) _ _ (hi.comp (by intro a b e;apply Fin.ext;exact congrArg (fun i:Fin 14=>i.val) e)) (fun i=>(hs i).2) (fun i j=>(hf _ _).1 (rnE i j).2) i t
end MO430497.SepticMarkedGram
end

-- KleinParity
section
namespace MO430497.KleinParity
open KleinAction KleinGraph KleinData
noncomputable abbrev sign : M→*ℤˣ:=Equiv.Perm.sign.comp ProjectiveAction.perm
def col (i:Fin 14):ℤˣ:=if i.val<7 then 1 else -1
theorem gen_mem {S:Subgroup M} (h0:gen 0∈S)(h1:gen 1∈S):S=⊤:=by
  let g:S:=⟨gen 0,h0⟩
  let h:S:=⟨gen 1,h1⟩
  have hg:7∣orderOf g:=by rw [←orderOf_injective S.subtype Subtype.val_injective];exact o0
  have hh:8∣orderOf h:=by rw [←orderOf_injective S.subtype Subtype.val_injective];exact o1
  exact top_unique fun t _=>by obtain ⟨z,hz⟩:=FullPGL.full S.subtype Subtype.val_injective g h hg hh t;exact hz ▸ z.property
def R : Subgroup M where
  carrier:={g | ∀ i,col (action g i)=sign g*col i}
  one_mem':=by intro i;simp
  mul_mem':=by intro x y hx hy i;rw [map_mul,Equiv.Perm.mul_apply,hx,hy,map_mul,mul_assoc]
  inv_mem':=by intro x hx i;obtain ⟨j,rfl⟩:=(action x).surjective i;rw [map_inv,show (action x)⁻¹ ((action x) j)=j from (action x).symm_apply_apply _,map_inv,hx j,inv_mul_cancel_left]
private theorem σ0 : sign (gen 0)=1:=by
  let p:Equiv.Perm (Fin 8):=Equiv.swap 1 5 * Equiv.swap 1 4 * Equiv.swap 1 3 * Equiv.swap 1 7 * Equiv.swap 1 6 * Equiv.swap 1 2
  have h:ProjectiveAction.perm (gen 0)=p:=by
    apply Equiv.ext;intro i;rw [ProjectiveAction.mk,MobiusModel.realizes];exact (show ∀ j,MobiusModel.perm 0 j=p j by decide +kernel) i
  change Equiv.Perm.sign (ProjectiveAction.perm (gen 0))=1
  rw [h];simp [p]
private theorem σ1 : sign (gen 1)= -1:=by
  let p:Equiv.Perm (Fin 8):=Equiv.swap 0 5 * Equiv.swap 0 4 * Equiv.swap 0 6 * Equiv.swap 0 7 * Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 1
  have h:ProjectiveAction.perm (gen 1)=p:=by
    apply Equiv.ext;intro i;rw [ProjectiveAction.mk,MobiusModel.realizes];exact (show ∀ j,MobiusModel.perm 1 j=p j by decide +kernel) i
  change Equiv.Perm.sign (ProjectiveAction.perm (gen 1))= -1
  rw [h];simp [p]
theorem law (g:M) (i:Fin 14):col (action g i)=sign g*col i:=by
  have h0:gen 0∈R:=by
    intro j
    have eq:action (gen 0)=ofInj _ gen0_b_inj:=(unique (action_matches (gen 0)).choose_spec mm0).2
    rw [eq,σ0,one_mul];exact (show ∀ j,col (gen0B j)=col j by decide +kernel) j
  have h1:gen 1∈R:=by
    intro j
    have eq:action (gen 1)=ofInj _ gen1_b_inj:=(unique (action_matches (gen 1)).choose_spec mm1).2
    rw [eq,σ1];exact (show ∀ j,col (gen1B j)= -1*col j by decide +kernel) j
  exact (show g∈R from gen_mem h0 h1 ▸ Subgroup.mem_top _) i
end MO430497.KleinParity
end

-- KleinNormalizer
section
namespace MO430497.KleinNormalizer
open Matrix Projectivization KleinAction KleinData CartanSeven SignedSeven
open scoped LinearAlgebra.Projectivization
private abbrev F:=ZMod 7
private instance:Fact (Nat.Prime 7):=⟨by decide⟩
private theorem perm (m:SignedSeven.group) (q:Fin 8→Fin 8)
   (h:∀ i,∃ c:F,c ≠ 0 ∧ c • MobiusModel.vec (q i)=m.val.val.mulVec (MobiusModel.vec i)):
    ∀ i, ProjectiveAction.perm (proj m) i=q i:=by
  intro i
  rw [show ProjectiveAction.perm (proj m)=MobiusModel.linear m.val from ProjectiveAction.mk _]
  apply MobiusModel.line.injective
  change MobiusModel.line (MobiusModel.line.symm (m.val • MobiusModel.line i))=MobiusModel.line (q i)
  rw [MobiusModel.line.apply_symm_apply]
  change m.val • Projectivization.mk F (MobiusModel.vec i) _=Projectivization.mk F (MobiusModel.vec (q i)) _
  rw [smul_mk,mk_eq_mk_iff]
  obtain ⟨c,hc,he⟩:=h i
  exact ⟨Units.mk0 c hc,he⟩
theorem ruleR (i:Fin 14):action (proj r) i=normRB i:=by
  have hp:=perm r normR (by decide +kernel)
  have hm:Match (ProjectiveAction.perm (proj r)) (ofInj _ normR_a_inj) (ofInj _ normR_b_inj):=by
    constructor
    · intro j k;rw [hp,hp];exact normR_atom j k
    · intro j k;exact normR_b_both j k
  rw [(unique (action_matches _).choose_spec hm).2];rfl
theorem ruleS (i:Fin 14):action (proj s) i=normSB i:=by
  have hp:=perm s normS (by decide +kernel)
  have hm:Match (ProjectiveAction.perm (proj s)) (ofInj _ normS_a_inj) (ofInj _ normS_b_inj):=by
    constructor
    · intro j k;rw [hp,hp];exact normS_atom j k
    · intro j k;exact normS_b_both j k
  rw [(unique (action_matches _).choose_spec hm).2];rfl
theorem ruleRS (i:Fin 14):action (proj (r*s)) i=normRB (normSB i):=by simp [map_mul,Equiv.Perm.mul_apply,ruleR,ruleS]
end MO430497.KleinNormalizer
end

-- SepticPoleFrame
section
namespace MO430497.SepticPoleFrame
open SepticFanoChart SepticPoleAction FanoNormPublic SepticMarkedGram
variable {E:Type*} [Field E] [CharZero E]
abbrev V (E:Type*):=Fin 7→E
def ctr (x:V E):V E:=fun i=>x i-add7 x/7
theorem centered (x:V E):add7 (ctr x)=0:=by simp [ctr,add7];ring
def col (r:Fin 7→E) (k:Fin 6):V E:=ctr (fun i=>poles (r i) k)
def join (l:E) (r s:Fin 7→E) (k:Fin 6):V E:=fun i=>col r k i+N (col s k) i/l
private theorem sum_fin (x:V E): add7 x=∑ i,x i:=by simp [Fin.sum_univ_succ,add7];ring
private theorem cn (x:V E):ctr (N x)=N (ctr x):=by ext i; rw [ctr,trace];fin_cases i <;> simp [N,ctr,add7] <;> ring
private theorem expand (a:Fin 6→E) (f:Fin 6→V E) (c:E) (i:Fin 7):
    ctr (fun x=>c+∑j,a j*f j x) i=∑j,a j*ctr (f j) i:=by
  have tr : add7 (fun x=>c+∑j,a j*f j x)=7*c+∑j,a j*add7 (f j):=by
    simp only [sum_fin,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul, Nat.cast_ofNat]
    congr 1
    rw [Finset.sum_comm];simp only [Finset.mul_sum]
  simp only [ctr,tr,mul_sub,Finset.sum_sub_distrib,←mul_div_assoc,←Finset.sum_div]
  ring
theorem frame (v:E) (f:Fin 14→E) (hi:Function.Injective f)
  (hf:∀ i j,KleinGraph.E i j ↔ Inc (f i) (f j)=0)
  (hs:∀ i:Fin 7,F v (f (point i))=0 ∧ F (-v) (f (line i))=0) (i:Fin 7) (t:Fin 6):
  N (col (f ∘ line) t) i=∑ j:Fin 6,(matrixC j t:E)*col (f ∘ point) j i ∧
  N (col (f ∘ point) t) i=∑ j:Fin 6,(matrixC j t:E)*col (f ∘ line) j i:=by
  constructor
  · unfold col; rw [←cn];change (ctr (N (fun j=>poles (f (line j)) t))) i=_
    rw [show N (fun j=>poles (f (line j)) t) = _ from funext fun h=>(on_marked v f hi hf hs h t).1]
    exact expand _ (fun j x=>poles (f (point x)) j) _ _
  · unfold col; rw [←cn];change (ctr (N (fun j=>poles (f (point j)) t))) i=_
    rw [show N (fun j=>poles (f (point j)) t) = _ from funext fun h=>(on_marked v f hi hf hs h t).2]
    exact expand _ (fun j x=>poles (f (line x)) j) _ _
private theorem poles_map (g:E≃+*E) (x:E) (k:Fin 6):g (poles x k)=poles (g x) k:=by
  fin_cases k <;> simp [poles,pole]
private theorem col_swap (g:E≃+*E) (r s:Fin 7→E) (h:∀ i,g (r i)=s i) (i:Fin 7) (k:Fin 6):g (col r k i)=col s k i:=by
  simp [col,ctr,add7,poles_map,h,show g (7:E)=7 from map_ofNat g 7]
theorem odd_frame (g:E≃+*E) (l:E) (hn:l*g l=2) (r s:Fin 7→E)
   (hr:∀ i,g (r i)=s i) (hs:∀ i,g (s i)=r i) (k:Fin 6) (i:Fin 7):
   N (fun j=>g (join l r s k j)) i/l=join l r s k i:=by
  have hL:l≠0:=by intro h;rw [h,zero_mul] at hn;norm_num at hn
  have hLg:g l≠0:=by intro h;rw [h,mul_zero] at hn;norm_num at hn
  have gs (j:Fin 7):g (N (col s k) j)=N (col r k) j:=by
    fin_cases j <;> simp [N,col_swap g s r hs]
  have ji (j:Fin 7):g (join l r s k j)=col s k j+N (col r k) j/g l:=by
    simp [join,col_swap g r s hr,gs]
  have nj (x y:V E) (D:E): N (fun j=>x j+y j/D) i=N x i+N y i/D:=by fin_cases i <;> simp [N] <;> ring
  rw [funext ji,nj,N2,show add7 (col r k)=0 from centered _,add_zero]
  unfold join
  field_simp [hL,hLg]
  linear_combination -(col r k i)*hn
end MO430497.SepticPoleFrame
end

-- SepticGenerators
section
namespace MO430497.SepticGenerators
open SepticPoleFrame SepticMarkedGram KleinNormalizer KleinAction CartanSeven SignedSeven FanoNormPublic
variable {K E:Type*} [Field K] [Field E] [CharZero E] [Algebra K E]
def A : Fin 7→Fin 7:=![0,2,1,4,3,5,6]
def B : Fin 7→Fin 7:=![6,1,4,3,2,5,0]
private theorem laws: (∀ j, KleinData.normSB (point j)=line j ∧ KleinData.normSB (line j)=point j)
   ∧ ∀ j,KleinData.normRB (KleinData.normSB (point j))=point (A j) ∧
         KleinData.normRB (KleinData.normSB (line j))=line (B j):=by decide +kernel
private theorem poles (g:E≃+*E) (x:E) (k:Fin 6):g (SepticPoleAction.poles x k)=SepticPoleAction.poles (g x) k:=by fin_cases k <;> simp [SepticPoleAction.poles,SepticPoleAction.pole]
private theorem a_sum (x:Fin 7→E):add7 (fun j=>x (A j))=add7 x:=by simp [A,add7];ring
private theorem b_sum (x:Fin 7→E):add7 (fun j=>x (B j))=add7 x:=by simp [B,add7];ring
private theorem commute (x:Fin 7→E) (i:Fin 7):N (fun j=>x (B j)) i=N x (A i):=by fin_cases i <;> simp [A,B,N] <;> ring
private theorem col_perm (g:E≃+*E) (x:Fin 7→E) (D:Fin 7→Fin 7) (sm:∀ y:Fin 7→E,add7 (fun j=>y (D j))=add7 y)
    (ha:∀ j,g (x j)=x (D j)) (k:Fin 6) (i:Fin 7):
    g (col x k i)=col x k (D i):=by
  have ad (y:Fin 7→E):g (add7 y)=add7 (fun j=>g (y j)):=by simp [add7]
  unfold col ctr
  rw [map_sub,map_div₀,ad,poles,ha,show g (7:E)=7 from map_ofNat g 7]
  simp only [poles,ha];rw [sm (fun j=>SepticPoleAction.poles (x j) k)]
theorem equivariant (θ:(E≃ₐ[K] E)≃* M) (l:E) (f:Fin 14→E)
    (hact:∀ g i,g (f i)=f (action (θ g) i))
    (odd:l*(θ.symm (proj s)) l=2) (even:θ.symm (proj (r*s)) l=l)
    (k:Fin 6) (i:Fin 7):
    let Y:=join l (f ∘ point) (f ∘ line) k
    N (fun j=>(θ.symm (proj s)) (Y j)) i/l=Y i ∧ (θ.symm (proj (r*s))) (Y i)=Y (A i):=by
  let σ: E≃+*E := (θ.symm (proj s)).toRingEquiv
  let τ: E≃+*E := (θ.symm (proj (r*s))).toRingEquiv
  have jS (j:Fin 14): σ (f j)=f (KleinData.normSB j):=by change (θ.symm _) _=_;rw [hact,θ.apply_symm_apply,ruleS]
  have jRS (j:Fin 14): τ (f j)=f (KleinData.normRB (KleinData.normSB j)):=by change (θ.symm _) _=_;rw [hact,θ.apply_symm_apply,ruleRS]
  have hr (j:Fin 7):τ ((f ∘ point) j)=(f ∘ point) (A j):=by simpa [Function.comp_apply,(laws.2 j).1] using jRS (point j)
  have hs (j:Fin 7):τ ((f ∘ line) j)=(f ∘ line) (B j):=by exact (jRS (line j)).trans (congrArg f (laws.2 j).2)
  constructor
  · apply odd_frame σ l odd
    · intro j;simpa [Function.comp_apply,(laws.1 j).1] using jS (point j)
    · intro j;exact (jS (line j)).trans (congrArg f (laws.1 j).2)
  · change τ (join l (f ∘ point) (f ∘ line) k i)=join l (f ∘ point) (f ∘ line) k (A i)
    have rn (y:Fin 7→E):τ (N y i)=N (fun j=>τ (y j)) i:=by fin_cases i <;> simp [N]
    unfold join;rw [map_add,map_div₀,col_perm τ _ A a_sum hr,rn,show τ l=l from even]
    simp only [col_perm τ _ B b_sum hs]
    rw [commute]
end MO430497.SepticGenerators
end

-- SepticPinAction
section
namespace MO430497.SepticPinAction
open CliffordAlgebra FanoPolarSpin FanoSpinAug FanoNormPublic SepticGenerators
variable {F:Type*} [Field F] [CharZero F]
def flip (x:Aug F) (a b:Fin 7):Aug F:=x-((x:Fin 7→F) a-(x:Fin 7→F) b) • ex a b
private theorem weak (l:F) (x:Aug F) (a b:Fin 7)
    (h:QuadraticMap.polar (bigQ l) (ex a b) x = ((x:Fin 7→F) a-(x:Fin 7→F) b)*bigQ l (ex a b)) :
    ι (bigQ l) (ex a b)*ι _ x = -(ι _ (flip x a b)*ι _ (ex a b)):=by
  rw [ι_mul_ι_comm,h,flip,map_sub,map_smul]
  conv_rhs => rw [sub_mul,Algebra.smul_mul_assoc,ι_sq_scalar,Algebra.smul_def,←map_mul (algebraMap F (CliffordAlgebra (bigQ l)))]
  abel
private theorem two (l:F) (x:Aug F) (a b c d:Fin 7)
    (f1:∀ y:Aug F,ι (bigQ l) (ex a b)*ι _ y= -(ι _ (flip y a b)*ι _ (ex a b)))
    (f2:∀ y:Aug F,ι (bigQ l) (ex c d)*ι _ y= -(ι _ (flip y c d)*ι _ (ex c d))):
    ((2*l)⁻¹ • (ι _ (ex a b)*ι _ (ex c d)))*ι (bigQ l) x=
      ι _ (flip (flip x c d) a b)*((2*l)⁻¹ • (ι _ (ex a b)*ι _ (ex c d))):=by
  rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,mul_assoc,f2,mul_neg,←mul_assoc,f1,neg_mul,neg_neg,mul_assoc]
def pa (x:Aug F):Aug F:=flip (flip x 3 4) 1 2
def qb (x:Aug F):Aug F:=flip (flip x 2 4) 0 6
theorem coords (x:Aug F) (i:Fin 7): ((pa x: Aug F):Fin 7→F) i=x.val (A i) ∧ ((qb x:Aug F):Fin 7→F) i=x.val (B i):=by
  fin_cases i <;> constructor <;> norm_num [pa,qb,flip,ex,Pi.single_apply,A,B,Fin.ext_iff] <;> ring!
theorem action (l:F) (x:Aug F):p l*ι _ x=ι _ (pa x)*p l ∧ q l*ι _ x=ι _ (qb x)*q l:=by
  constructor
  · apply two <;> intro y <;> apply weak <;> simp [QuadraticMap.polar,big_eq,dot7,ex,Pi.single_apply,Fin.ext_iff] <;> ring
  · apply two <;> intro y <;> apply weak <;> simp [QuadraticMap.polar,big_eq,dot7,ex,Pi.single_apply,Fin.ext_iff] <;> ring
end MO430497.SepticPinAction
end

-- SpinProductTransport
section
namespace MO430497.SpinProductTransport
open CliffordAlgebra
variable {F V W G:Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
variable (Q:QuadraticForm F V) (R:QuadraticForm F W)
abbrev incl:=CliffordAlgebra.map (QuadraticMap.Isometry.inl Q R)
theorem gen_left (x:V):incl Q R (ι _ x)=ι _ (x,0):=map_apply_ι ..
theorem gen_right (x:W):CliffordAlgebra.map (.inr Q R) (ι _ x)=ι _ (0,x):=map_apply_ι ..
theorem even (c:F) (v w:V):incl Q R (c • (ι Q v*ι Q w))∈evenOdd (Q.prod R) 0:=by
  rw [map_smul,map_mul,gen_left,gen_left];exact Submodule.smul_mem _ _ (ι_mul_ι_mem_evenOdd_zero _ _ _)
theorem acts (p:CliffordAlgebra Q) (ep:p∈evenOdd Q 0) (f:V→V)
    (hp:∀ v,p*ι Q v=ι Q (f v)*p) (x:V×W):
    incl Q R p*ι _ x=ι _ (f x.1,x.2)*incl Q R p:=by
  have split (v:V) (w:W):ι (Q.prod R) (v,w)=ι _ (v,0)+ι _ (0,w):=by rw [←map_add];congr 1;ext <;> simp
  rcases x with ⟨v,w⟩
  have he:=congrArg (incl Q R) (hp v)
  simp only [map_mul,gen_left] at he
  have hc:=commute_map_mul_map_of_isOrtho_of_mem_evenOdd_zero_left (.inl Q R) (.inr Q R) QuadraticMap.IsOrtho.inl_inr p (ι _ w) ep (ι_mem_evenOdd_one _ _)
  change _=ι _ (f v,w)*incl Q R p
  rw [split v w,split (f v) w,mul_add,add_mul,he];congr 1;simpa only [gen_right] using hc.eq
variable [Group G] {π:G→*(F≃+*F)}
theorem equivariant (C:FormSemiAction π Q) (D:FormSemiAction π R) (g:G) (x:CliffordAlgebra Q):
    (C.prod D).alg g (incl Q R x)=incl Q R (C.alg g x):=by
  have eq:((C.prod D).alg g).toRingHom.comp (incl Q R).toRingHom=(incl Q R).toRingHom.comp (C.alg g).toRingHom:=by
    apply SemiClifford.unique
    · intro t;change (C.prod D).alg g (incl Q R (algebraMap F _ t))=incl Q R (C.alg g (algebraMap F _ t))
      rw [AlgHom.commutes,FormSemiAction.scalar,FormSemiAction.scalar,AlgHom.commutes]
    · intro v;change (C.prod D).alg g (incl Q R (ι Q v))=incl Q R (C.alg g (ι Q v))
      rw [gen_left,FormSemiAction.gen,FormSemiAction.gen,gen_left]
      have hz:D.a g (0:W)=0:=by have hh:=D.smul g (0:F) (0:W);simpa using hh
      change ι _ (C.a g v,D.a g 0)=_;rw [hz]
  exact DFunLike.congr_fun eq x
end MO430497.SpinProductTransport
end

-- FanoVectorAction
section
namespace MO430497.FanoVectorAction
open FanoNormPublic FanoSpinAug FanoPolarSpin CliffordAlgebra
variable {F G:Type*} [Field F] [CharZero F] [Group G]
private theorem add0 (x:Fin 7→F) (h:add7 x=0):x ∈ Aug F:=by
  change sumMap x=0;simpa [add7,sumMap,LinearMap.sum_apply,Fin.sum_univ_succ,add_assoc] using h
def coeff (σ:F≃+*F) (x:Aug F):Aug F:=⟨fun i=>σ (x.val i),add0 _ (by simpa [add7] using congrArg σ (sumzero x))⟩
def act (σ:F≃+*F) (l:F)(e:Bool)(x:Aug F):Aug F:=if e then pol σ l x else coeff σ x
private theorem addA (σ:F≃+*F) (l:F)(e:Bool)(x y:Aug F):act σ l e (x+y)=act σ l e x+act σ l e y:=by
  cases e
  · apply Subtype.ext;ext i;exact map_add σ _ _
  · exact pol_add ..
private theorem smulA (σ:F≃+*F)(l:F)(e:Bool)(t:F)(x:Aug F):act σ l e (t•x)=σ t • act σ l e x:=by
  cases e
  · apply Subtype.ext;ext i;exact map_mul σ _ _
  · exact pol_smul ..
private def Match (l:F)(σ:F≃+*F)(e:Bool):Prop:=if e then l*σ l=2 else σ l=l
private theorem formA (σ:F≃+*F)(l:F)(e:Bool)(h:Match l σ e)(x:Aug F):bigQ l (act σ l e x)=σ (bigQ l x):=by
  cases e
  · change σ l=l at h
    rw [big_eq,big_eq,map_mul,h];simp [act,coeff,dot7]
  · exact pol_cov _ _ h _
private theorem actOne (l:F)(x:Aug F):act 1 l false x=x:=rfl
private theorem Nmap (σ:F≃+*F) (x:Fin 7→F) (i:Fin 7):
    N (fun j=>σ (x j)) i=σ (N x i):=by fin_cases i <;> simp [N]
private theorem Ndiv (u:F) (x:Fin 7→F) (i:Fin 7):
    N (fun j=>x j/u) i=N x i/u:=by fin_cases i <;> simp [N,add_div]
private theorem actMul (σ τ:F≃+*F) (l:F)(a b:Bool)(h:Match l σ a)(x:Aug F):
    act (σ*τ) l (xor a b) x=act σ l a (act τ l b x):=by
  apply Subtype.ext;ext i
  cases a <;> cases b
  · rfl
  · change σ l=l at h
    change N (fun j=>σ (τ (x.val j))) i/l=σ (N (fun j=>τ (x.val j)) i/l)
    rw [Nmap,map_div₀,h]
  · rfl
  · change l*σ l=2 at h
    change σ (τ (x.val i))=N (fun j=>σ (N (fun k=>τ (x.val k)) j/l)) i/l
    simp only [map_div₀];rw [Ndiv,Nmap,N2]
    have hx:add7 (fun j=>τ (x.val j))=0:=by simpa [add7] using congrArg τ (sumzero x)
    rw [hx,add_zero,map_mul,map_ofNat,div_div,mul_comm (σ l),h];ring
variable (π:G→*(F≃+*F)) (l:F)(e:G→Bool) (he:∀ g h,e (g*h)=xor (e g) (e h)) (he1:e 1=false)
       (hc:∀ g,if e g then l*π g l=2 else π g l=l)
def action :FormSemiAction π (bigQ l) where
  a g:=act (π g) l (e g)
  add g:=addA _ _ _
  smul g:=smulA _ _ _
  form g:=formA _ _ _ (hc g)
  one x:=by rw [map_one,he1];exact actOne ..
  mul g h x:=by rw [map_mul,he];exact actMul _ _ _ _ _ (hc g) x
end MO430497.FanoVectorAction
end

-- CartanSpinMarked
section
namespace MO430497.CartanSpinMarked
open CartanSeven SignedSeven
variable {A:Type*} [Ring A] (α:SignedSeven.group →* (A≃+*A)) (P:A)
private def path :ℕ→A
  | 0 =>1
  | n+1 => path n * α (r^n) P
private theorem addPath (i j:ℕ):path α P (i+j)=path α P i*α (r^i) (path α P j):=by
  induction j with
  | zero =>simp [path]
  | succ j ih=>rw [Nat.add_succ,path,ih,path,pow_add,map_mul,RingAut.mul_apply,map_mul,mul_assoc]
private theorem evpow (g:SignedSeven.group) (n:ℕ) (x:A) (h:α g x=x):α (g^n) x=x:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [pow_succ,map_mul,RingAut.mul_apply,h,ih]
private theorem alphaEven (Q:A) (hP:α r P=Q) (hQ:α r Q=P) (j:ℕ):α (r^(2*j)) P=P:=by
  rw [pow_mul];apply evpow;rw [pow_two,map_mul,RingAut.mul_apply,hP,hQ]
private theorem pairs (Q:A) (hP:α r P=Q) (hQ:α r Q=P) (j:ℕ):
    path α P (2*j)=(P*Q)^j:=by
  induction j with
  | zero=>simp [path]
  | succ j ih=>
    rw [Nat.mul_succ,show 2*j+2=(2*j+1)+1 by omega,path,path,ih,
      pow_succ',map_mul,RingAut.mul_apply,alphaEven α P Q hP hQ,hP,pow_succ,mul_assoc]
private theorem revpow (j:ℕ):s*r^j=r^(7*j)*s:=by
  induction j with
  | zero=>simp
  | succ j ih=>rw [pow_succ,←mul_assoc,ih,mul_assoc,twist,←mul_assoc,←pow_add,Nat.mul_succ]
private theorem reflect (h7:α s P=path α P 7) (j:ℕ):α s (path α P j)=path α P (7*j):=by
  induction j with
  | zero=>simp [path]
  | succ j ih=>rw [path,map_mul,ih,←RingAut.mul_apply,←map_mul,revpow,map_mul,RingAut.mul_apply,h7,Nat.mul_succ,addPath]
private theorem trunc (h16:path α P 16=1) (n:ℕ):path α P (n%16)=path α P n:=by
  suffices he : ∀ q,path α P (16*q)=1 by
    calc _ =path α P (n%16+16*(n/16)):=by rw [addPath,he,map_one,mul_one]
         _ =_:=by rw [Nat.mod_add_div]
  intro q;induction q with
  | zero=>simp [path]
  | succ q ih=>rw [Nat.mul_succ,addPath,ih,h16,map_one,mul_one]
private theorem wordlaw (h16:path α P 16=1) (h7:α s P=path α P 7) (a b:Fin 16 × Bool):
    path α P ((idx a b).1.val)=path α P a.1.val*α (word a) (path α P b.1.val):=by
  obtain ⟨i,a⟩:=a;obtain ⟨j,b⟩:=b
  cases a
  · have h : ((idx (i,false) (j,b)).1.val)=(i.val+j.val)%16:=by simp [idx,Fin.val_add]
    rw [h,trunc _ _ h16,addPath];simp [word]
  · have h : ((idx (i,true) (j,b)).1.val)=(i.val+7*j.val)%16:=by simp [idx,Fin.val_add,Fin.val_mul,Nat.add_mod_mod]
    rw [h,trunc _ _ h16,addPath];simp only [word,if_true,map_mul,RingAut.mul_apply,reflect _ _ h7]
def subword (a:Fin 16×Bool):normalizer:=⟨word a,⟨a,rfl⟩⟩
theorem sub_s:(subword (0,true)).val=s:=by simp [subword,word]
theorem sub_rs:(subword (1,true)).val=r*s:=by simp [subword,word]
theorem generate (T:normalizer→Prop) (one:T 1) (mul:∀ i j,T i→T j→T (i*j))
    (Ts:T (subword (0,true))) (Trs:T (subword (1,true))):∀ a,T a:=by
  have rr:(subword (1,true))*(subword (0,true))=subword (1,false):=by apply Subtype.ext; simp [subword,word,mul_assoc,s2]
  have tr:=mul _ _ Trs Ts;rw [rr] at tr
  have pw (n:ℕ):T ((subword (1,false))^n):=by induction n with | zero=>simpa using one | succ n ih=>simpa [pow_succ] using mul _ _ ih tr
  intro g;obtain ⟨⟨i,b⟩,hg⟩:=g.property
  have eq:g=(subword (1,false))^i.val*(if b then subword (0,true) else 1):=by
    apply Subtype.ext;rw [←hg];cases b <;> simp [subword,word]
  rw [eq];cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> first | exact mul _ _ (pw _) one | exact mul _ _ (pw _) Ts
theorem crosses (Q:A) (hP:α r P=Q) (hQ:α r Q=P) (hs:α s P=Q)
    (hq:Q^2= -1) (hpq:(P*Q)^4= -1):
    ∃ μ:normalizer→Aˣ,(∀ a b,(μ (a*b):A)=(μ a:A)*α a (μ b:A)) ∧ μ ⟨central,central_mem⟩= -1 ∧ (μ (subword (0,true)):A)=1 ∧ (μ (subword (1,true)):A)=P:=by
  have h8 : path α P 8= -1:=(pairs α P Q hP hQ 4).trans hpq
  have h16:path α P 16=1:=by rw [show 16=8+8 by decide,addPath,h8];simp
  have hu:IsUnit Q:=by
    refine ⟨⟨Q,-Q,?_,?_⟩,rfl⟩ <;> simp [←pow_two,hq]
  have h7:α s P=path α P 7:=by
    rw [hs];apply hu.mul_right_cancel
    calc
      Q*Q= -1:=by simpa [pow_two] using hq
      _=path α P 7*Q:=by
        have h':α (r^7) P=Q:=by
          change α (r^(1+2*3)) P=Q
          rw [pow_add,pow_one,map_mul,RingAut.mul_apply,alphaEven α P Q hP hQ,hP]
        change path α P 7 * α (r^7) P = -1 at h8
        rw [h'] at h8;exact h8.symm
  have hp:IsUnit P:=by rw [←hQ];exact hu.map (α r).toMonoidHom
  have units(n:ℕ):IsUnit (path α P n):=by
    induction n with
    | zero=>exact isUnit_one
    | succ n ih=>exact ih.mul (hp.map (α (r^n)).toMonoidHom)
  let eqv : (Fin 16 × Bool) ≃ normalizer:=Equiv.ofInjective word unique
  let μ : normalizer→Aˣ:=fun a=>(units (eqv.symm a).1.val).unit
  have uw(i:Fin 16 × Bool):(μ (eqv i):A)=path α P i.1.val:=by simp [μ]
  refine ⟨μ,?_,?_,?_,?_⟩
  · intro a b;obtain ⟨i,rfl⟩:=eqv.surjective a;obtain ⟨j,rfl⟩:=eqv.surjective b
    have h:eqv i*eqv j=eqv (idx i j):=Subtype.ext (product i j).symm
    rw [h,uw,uw,uw];exact wordlaw α P h16 h7 i j
  · apply Units.ext
    have h:eqv (8,false)=⟨central,central_mem⟩:=by apply Subtype.ext;change word (8,false)=_;simpa [word] using r8
    rw [←h,uw];exact h8
  · change (μ (eqv (0,true)):A)=1;rw [uw];rfl
  · change (μ (eqv (1,true)):A)=P;rw [uw];change 1 * α (r^0) P=P;simp
end MO430497.CartanSpinMarked
end

-- StableSpinGenerators
section
namespace MO430497.StableSpinGenerators
open FanoSpinAug CartanSeven SignedSeven CliffordAlgebra SpinProductTransport
variable {F W:Type*} [Field F] [CharZero F] [AddCommGroup W] [Module F W]
variable (π:group→*(F≃+*F)) (l:F) (e:group→Bool) (he:∀ g h,e (g*h)=xor (e g) (e h)) (he1:e 1=false)
       (hc:∀ g,if e g then l*π g l=2 else π g l=l)
abbrev fano:=FanoVectorAction.action π l e he he1 hc
variable {R:QuadraticForm F W} (D:FormSemiAction π R)
abbrev height:=(bigQ l).prod R
abbrev plane:=(height l (R:=R)).prod (-height l (R:=R))
abbrev groupAction:=((fano π l e he he1 hc).prod D).double
abbrev I:=incl (bigQ l) R
abbrev emb:CliffordAlgebra (bigQ l)→ₐ[F]CliffordAlgebra (plane l (R:=R)):=(incl (height l (R:=R)) (-height l (R:=R))).comp (I l (R:=R))
theorem equiv (g:group) (x:CliffordAlgebra (bigQ l)):
    (groupAction π l e he he1 hc D).alg g (emb l (R:=R) x)=emb l (R:=R) ((fano π l e he he1 hc).alg g x):=by
  change (((fano π l e he he1 hc).prod D).prod _).alg g (incl _ _ (incl _ _ x))=incl _ _ (incl _ _ _)
  rw [SpinProductTransport.equivariant,SpinProductTransport.equivariant]
theorem inter (g:group) (hg:e g=true):
    ((fano π l e he he1 hc).alg g).toRingHom=FanoPolarSpin.alpha (π g) l (by simpa [hg] using hc g):=by
  apply SemiClifford.unique
  · intro t;change (fano π l e he he1 hc).alg g (algebraMap F _ t)=_;rw [FormSemiAction.scalar];unfold FanoPolarSpin.alpha;rw [SemiClifford.onScalar];rfl
  · intro x;change (fano π l e he he1 hc).alg g (ι _ x)=_
    rw [FormSemiAction.gen,FanoPolarSpin.bitgen]
    change ι _ (FanoVectorAction.act _ l (e g) x)=_;rw [hg];rfl
theorem spin (hl:l≠0) (hr:e r=true) (hs:e s=true):
    ∃ μ:normalizer→(CliffordAlgebra (plane l (R:=R)))ˣ,
    (∀ a b,(μ (a*b):_)=(μ a:CliffordAlgebra (plane l (R:=R)))*(groupAction π l e he he1 hc D).alg a (μ b:_)) ∧ μ ⟨central,central_mem⟩= -1 ∧
    (μ (CartanSpinMarked.subword (0,true)):_ )=(1:CliffordAlgebra (plane l (R:=R))) ∧
    (μ (CartanSpinMarked.subword (1,true)):_ )=emb l (R:=R) (p l):=by
  let Φ:=emb l (R:=R)
  let α:=(groupAction π l e he he1 hc D).alg
  have e1 (g:group) (hg:e g=true):
      α g (Φ (p l))=Φ (q l) ∧ α g (Φ (q l))=Φ (p l):=by
    have hh:=FanoPolarSpin.transports (π g) l (by simpa [hg] using hc g)
    have eq:=inter π l e he he1 hc g hg
    change (groupAction π l e he he1 hc D).alg g (emb l (R:=R) (p l))=_ ∧ (groupAction π l e he he1 hc D).alg g (emb l (R:=R) (q l))=_
    rw [equiv,equiv]
    exact ⟨congrArg Φ ((DFunLike.congr_fun eq _).trans hh.1),congrArg Φ ((DFunLike.congr_fun eq _).trans hh.2)⟩
  have hp:(Φ (p l))^2= -1:=by rw [←map_pow,(FanoSpinAug.rel l hl).1,map_neg,map_one]
  have hq:(Φ (q l))^2= -1:=by rw [←(e1 r hr).1,←map_pow,hp,map_neg,map_one]
  have hpq:(Φ (p l)*Φ (q l))^4= -1:=by rw [←map_mul,←map_pow,(FanoSpinAug.rel l hl).2,map_neg,map_one]
  exact CartanSpinMarked.crosses α _ _ (e1 r hr).1 (e1 r hr).2 (e1 s hs).1 hq hpq
theorem conjug (x:(Aug F×W)×(Aug F×W)):
    emb l (R:=R) (p l)*ι _ x=ι _ ((SepticPinAction.pa x.1.1,x.1.2),x.2)*emb l (R:=R) (p l):=by
  have ev:p l∈evenOdd (bigQ l) 0:=Submodule.smul_mem _ _ (ι_mul_ι_mem_evenOdd_zero _ _ _)
  have ev2:I l (R:=R) (p l)∈evenOdd (height l (R:=R)) 0:=even _ _ _ _ _
  exact acts _ _ _ ev2 _ (acts _ _ _ ev _ (fun y=>(SepticPinAction.action l y).1)) x
end MO430497.StableSpinGenerators
end

-- OddBaseSpin
section
namespace MO430497.OddBaseSpin
variable {F L:Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
theorem odd_norm_of_cross {G:Type*} [Group G] (f:G→*(F≃+*F)) (g:G→*(L≃+*L))
    (he:∀ r x,g r (algebraMap F L x)=algebraMap F L (f r x))
    (hodd:Odd (Module.finrank F L))
    (w:G→Lˣ) (hw:∀ a b,(w (a*b):L)=(w a:L)*g a (w b:L)) (z:G) (hz:w z= -1):
    ∃ u:G→Fˣ,(∀ a b,(u (a*b):F)=(u a:F)*f a (u b:F)) ∧ u z= -1:=by
  let u:=fun a=>Units.map (Algebra.norm F (S:=L)) (w a)
  refine ⟨u,?_,?_⟩
  · intro a b
    change Algebra.norm F (w (a*b):L)=Algebra.norm F (w a:L)*f a (Algebra.norm F (w b:L))
    rw [hw,map_mul]
    congr 1
    have H:=Algebra.norm_eq_of_equiv_equiv (f a) (g a) (show _ = _ from RingHom.ext (fun x=>(he a x).symm)) (w b:L)
    exact (f a).symm_apply_eq.mp H.symm
  · apply Units.ext
    change Algebra.norm F (w z:L)= -1
    rw [hz]
    rw [show ((-1:Lˣ):L)=algebraMap F L (-1:F) by simp,Algebra.norm_algebraMap]
    exact hodd.neg_one_pow
end MO430497.OddBaseSpin
end

-- ReferenceOddLift
section
namespace MO430497.ReferenceOddLift
open Polynomial
variable {E:Type*} [Field E] [CharZero E]
private def b (t:E):=t^2-2
private def c (t:E):=1-t-t^2
private theorem rootEq (t:E) (ht:t^3+t^2-2*t-1=0) (g:E≃+*E):g t=t ∨ g t=b t ∨ g t=c t:=by
  have h:(g t)^3+(g t)^2-2*(g t)-1=0:=by simpa only [map_sub,map_pow,map_add,map_mul,map_ofNat,map_one,map_zero] using congrArg g ht
  have eq:(g t-t)*(g t-b t)*(g t-c t)=0:=by unfold b c;linear_combination h+(t^2-t*(g t)-1)*ht
  simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using eq
private theorem gb (t:E) (g:E≃+*E):g (b t)=b (g t):=by simp [b,map_ofNat]
private theorem gc (t:E) (g:E≃+*E):g (c t)=c (g t):=by simp [c]
private theorem cycles (t:E) (ht:t^3+t^2-2*t-1=0):b (b t)=c t ∧ b (c t)=t ∧ c (b t)=t ∧ c (c t)=b t:=by
  unfold b c;constructor
  · linear_combination (t-1)*ht
  refine ⟨?_,?_,?_⟩
  · linear_combination (t+1)*ht
  · linear_combination (1-t)*ht
  · linear_combination -(t+1)*ht
theorem fixed (t:E) (ht:t^3+t^2-2*t-1=0) (g:E≃+*E) (hg:g^32=1):g t=t:=by
  obtain ⟨hh,hh',hh'',hh'''⟩:=cycles t ht
  have tr:(g^3) t=t:=by
    change g (g (g t))=t
    rcases rootEq t ht g with he|he|he
    · rw [he,he,he]
    · rw [he,gb,he,hh,gc,he,hh'']
    · rw [he,gc,he,hh''',gb,he,hh']
  have mul (n:ℕ):((g^3)^n) t=t:=by induction n with | zero=>rfl | succ n ih=> rw [pow_succ,RingAut.mul_apply,tr,ih]
  have gg:g=(g^3)^11:=by rw [←pow_mul,show 3*11=32+1 by decide,pow_succ,hg,one_mul]
  exact (congrArg (fun (b:E≃+*E)=>b t) gg).trans (mul 11)
noncomputable def P (E:Type*) [Field E]:E[X]:=X^3+X^2-C 2*X-1
private theorem evalP {S:Type*} [CommRing S] (φ:E→+*S) (x:S):(P E).eval₂ φ x=x^3+x^2-2*x-1:=by
  unfold P;rw [eval₂_sub,eval₂_sub,eval₂_add,eval₂_mul,eval₂_X_pow,eval₂_X_pow,eval₂_C,eval₂_X,eval₂_one,map_ofNat]
private theorem degP: (P E).natDegree=3:=by unfold P;compute_degree!
private lemma maps (g:E≃+*E): (P E).map g.toRingHom=P E:=by simp [P,map_ofNat]
private noncomputable def a (g:E≃+*E) : AdjoinRoot (P E)≃+*AdjoinRoot (P E):=AdjoinRoot.mapRingEquiv g _ _ (by change Associated ((P E).map g.toRingHom) _; rw [maps])
private theorem a0 (g:E≃+*E) (x:E):a g (AdjoinRoot.of _ x)=AdjoinRoot.of _ (g x):=by simp [a]
private theorem a1 (g:E≃+*E):a g (AdjoinRoot.root _)=AdjoinRoot.root _:=by simp [a]
noncomputable def extend:(E≃+*E)→*(AdjoinRoot (P E)≃+*AdjoinRoot (P E)) where
  toFun:=a
  map_one':=by
    apply RingEquiv.toRingHom_injective;apply AdjoinRoot.ringHom_ext
    · ext x;exact a0 1 x
    · exact a1 1
  map_mul' g h:=by
    apply RingEquiv.toRingHom_injective;apply AdjoinRoot.ringHom_ext
    · ext x;change a (g*h) (AdjoinRoot.of _ x)=a g (a h (AdjoinRoot.of _ x));rw [a0,a0,a0];rfl
    · change a (g*h) (AdjoinRoot.root _)=a g (a h (AdjoinRoot.root _));rw [a1,a1,a1]
universe u
theorem odd_reference (E:Type u) [Field E] [CharZero E]:
    ∃ (L:Type u) (_:Field L) (_:Algebra E L) (_:FiniteDimensional E L),Odd (Module.finrank E L) ∧
      ∃ g:(E≃+*E)→*(L≃+*L), (∀ σ x,g σ (algebraMap E L x)=algebraMap E L (σ x)) ∧
        ∃ t:L,t^3+t^2-2*t-1=0 ∧ ∀ σ:E≃+*E,σ^32=1 → g σ t=t:=by
  classical
  by_cases h:∃ t:E,t^3+t^2-2*t-1=0
  · obtain ⟨t,ht⟩:=h
    exact ⟨E,inferInstance,inferInstance,inferInstance,by rw [Module.finrank_self];decide,MonoidHom.id _,fun _ _=>rfl,t,ht,fun g hg=>fixed t ht g hg⟩
  · have hf:Irreducible (P E):=Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [degP];decide) (fun x hx=>h ⟨x,by simpa [P,Polynomial.IsRoot] using hx⟩)
    letI:Fact (Irreducible (P E)):=⟨hf⟩
    let B:=AdjoinRoot.powerBasis hf.ne_zero
    letI:FiniteDimensional E (AdjoinRoot (P E)):=B.finite
    refine ⟨AdjoinRoot (P E),inferInstance,inferInstance,inferInstance,?_,extend,?_,AdjoinRoot.root (P E),?_,fun σ _=>a1 σ⟩
    · have he:=B.finrank;change Module.finrank E (AdjoinRoot (P E))=(P E).natDegree at he
      rw [he,degP];decide
    · intro σ x;exact a0 σ x
    · have hh:=AdjoinRoot.eval₂_root (P E)
      rw [evalP] at hh;exact hh
end MO430497.ReferenceOddLift
end

-- ReferenceCartanExtension
section
namespace MO430497.ReferenceCartanExtension
open CartanSeven SignedSeven
universe u v
variable {K:Type u} {E:Type v} [Field K] [Field E] [CharZero E] [Algebra K E]
def restrictRing : (E≃ₐ[K] E)→*(E≃+*E) where
  toFun:=AlgEquiv.toRingEquiv
  map_one':=rfl
  map_mul' _ _:=rfl
theorem extend (ψ:group→*(E≃ₐ[K] E)):
    ∃ (D:Type v) (_:Field D) (_:Algebra E D) (_:FiniteDimensional E D)
       (_:Algebra K D) (_:IsScalarTower K E D),
       Odd (Module.finrank E D) ∧ ∃ liftG:group→*(D≃ₐ[K]D),
       (∀ g x,liftG g (algebraMap E D x)=algebraMap E D (ψ g x)) ∧
       (∀ g,ψ g=1 → liftG g=1) ∧ ∃ T:D,T^3+T^2-2*T-1=0 ∧ ∀ a:normalizer,liftG a T=T:=by
  obtain ⟨D,dF,ed,fd,hh,η,hη,T,hT,hfix⟩:=ReferenceOddLift.odd_reference E
  let l:K→+*D:=(algebraMap E D).comp (algebraMap K E)
  letI : Algebra K D:=l.toAlgebra
  letI : IsScalarTower K E D:=IsScalarTower.of_algebraMap_eq' rfl
  let π:=restrictRing.comp ψ
  have fixK (g:group) (x:K):η (π g) (algebraMap K D x)=algebraMap K D x:=by
    change η (π g) (algebraMap E D (algebraMap K E x))=algebraMap E D (algebraMap K E x)
    rw [hη];exact congrArg _ ((ψ g).commutes x)
  let liftG:group→*(D≃ₐ[K]D):={
    toFun:=fun g=>{ (η (π g)) with commutes':=fixK g }
    map_one':=by ext x;change (η (π 1)) x=x;rw [map_one,map_one];rfl
    map_mul':=by intro g h;ext x;change (η (π (g*h))) x=(η (π g)) ((η (π h)) x);rw [map_mul,map_mul];rfl }
  refine ⟨D,dF,ed,fd,inferInstance,inferInstance,hh,liftG,fun g x=>hη _ _,?_,T,hT,?_⟩
  · intro g hg;ext x
    change η (restrictRing (ψ g)) x=x
    rw [hg,map_one,map_one];rfl
  · intro a
    apply hfix
    have h : a^32=1:=by rw [←CartanSeven.card];exact pow_card_eq_one'
    change π a.val ^32=1
    rw [←map_pow,←show (a^32).val=a.val^32 from rfl,h];exact map_one _
end MO430497.ReferenceCartanExtension
end

-- FrameGeneratorAction
section
namespace MO430497.FrameGeneratorAction
open FanoSpinAug FanoNormPublic FanoPolarSpin CartanSeven SignedSeven SepticSchur StableAuxNonsingular
variable {K D:Type*} [Field K] [Field D] [CharZero K] [CharZero D] [Algebra K D]
variable (π:group→*(D≃ₐ[K]D))
abbrev rg:=ReferenceCartanExtension.restrictRing.comp π
variable (l:D) (e:group→Bool) (he:∀ g h,e (g*h)=xor (e g) (e h)) (he1:e 1=false)
       (hc:∀ g,if e g then l*rg π g l=2 else rg π g l=l)
abbrev C:=StableSpinGenerators.fano (rg π) l e he he1 hc
private theorem fixedMat (m:K) (g:group) (i j:Fin 4):π g (mat (algebraMap K D m) i j)=mat (algebraMap K D m) i j:=by
  have hh:=congrArg (fun M:Matrix (Fin 4) (Fin 4) D=>M i j) (ArithmeticStableFrames.natAux (D:=D) m)
  change algebraMap K D (mat m i j)=mat (algebraMap K D m) i j at hh
  rw [←hh,AlgEquiv.commutes]
def auxAction (m:K):FormSemiAction (rg π) (mat (algebraMap K D m)).toQuadraticForm' where
  a g x:=fun i=>π g (x i)
  add g x y:=funext fun i=>map_add _ _ _
  smul g t x:=funext fun i=>map_mul _ _ _
  form g x:=by
    change Matrix.toLinearMap₂' D (mat (algebraMap K D m)) (fun i=>π g (x i)) (fun i=>π g (x i))=π g (Matrix.toLinearMap₂' D (mat (algebraMap K D m)) x x)
    simp [Matrix.toLinearMap₂'_apply,smul_eq_mul,fixedMat]
  one x:=by funext i;rw [map_one];rfl
  mul g h x:=by funext i;rw [map_mul];rfl
private def ah {V:Type*} [AddCommGroup V] [Module D V] {Q:QuadraticForm D V} (X:FormSemiAction (rg π) Q) (g:group):V→+V where
  toFun:=X.a g
  map_zero':=by have hh:=X.smul g (0:D) (0:V);simpa using hh
  map_add':=X.add g
theorem coords (g:group) (Y:Module.Basis (Fin 6) D (Aug D)) (k:Fin 6→K) (i:Fin 7):
    ((C π l e he he1 hc).a g (Y.equivFun.symm (algebraMap K D ∘ k))).val i=
      ∑ j,algebraMap K D (k j)*((C π l e he he1 hc).a g (Y j)).val i:=by
  let a:=C π l e he he1 hc
  rw [Module.Basis.equivFun_symm_apply]
  change (ah π a g _).val i=_
  rw [map_sum]
  simp only [ah,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Function.comp_apply,Submodule.coe_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl;intro j _
  change (a.a g (_ • _)).val i=_
  rw [a.smul];change (π g (algebraMap K D (k j)))*_=_
  rw [AlgEquiv.commutes]
theorem lin (Y:Module.Basis (Fin 6) D (Aug D)) (v:Fin 6→K) (i:Fin 7):
    (Y.equivFun.symm (algebraMap K D ∘ v)).val i=∑j,algebraMap K D (v j)*(Y j).val i:=by
  rw [Module.Basis.equivFun_symm_apply]
  simp only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply]
theorem fixed (g:group) (Y:Module.Basis (Fin 6) D (Aug D))
    (hy:∀ j,(C π l e he he1 hc).a g (Y j)=Y j) (k:Fin 6→K):
    (C π l e he he1 hc).a g (Y.equivFun.symm (algebraMap K D ∘ k))=Y.equivFun.symm (algebraMap K D ∘ k):=by
  apply Subtype.ext;funext i;rw [coords,lin];simp only [hy]
theorem perm (g:group) (Y:Module.Basis (Fin 6) D (Aug D))
    (hy:∀ j i,((C π l e he he1 hc).a g (Y j)).val i=(Y j).val (SepticGenerators.A i)) (k:Fin 6→K):
    SepticPinAction.pa ((C π l e he he1 hc).a g (Y.equivFun.symm (algebraMap K D ∘ k)))=Y.equivFun.symm (algebraMap K D ∘ k):=by
  apply Subtype.ext;funext i
  rw [(SepticPinAction.coords _ _).1,coords,lin];simp only [hy]
  have H:SepticGenerators.A (SepticGenerators.A i)=i:=by fin_cases i <;> rfl
  rw [H]
end MO430497.FrameGeneratorAction
end

-- MatrixInnerDescent
section
namespace MO430497.MatrixInnerDescent
open Matrix
variable {F I:Type*} [Field F] [Fintype I] [DecidableEq I]
private abbrev Mat (I F:Type*) := Matrix I I F
private abbrev e (i j:I):Mat I F:=Matrix.single i j 1
private theorem column_expand (M:Mat I F) (b o:I):
    M*e b o=∑ j:I,M j b • e j o:=by
  ext i k
  rw [Matrix.sum_apply]
  by_cases h:k=o
  · subst k;simp [e,Matrix.smul_apply,Matrix.single_apply]
  · simp [e,Matrix.mul_single_apply_of_ne _ _ _ _ _ h,Matrix.smul_apply,Matrix.single_apply,Ne.symm h]
theorem inner (o:I) (φ:Mat I F ≃ₐ[F] Mat I F):
    ∃ P:(Mat I F)ˣ,∀ M, φ M * P.val=P.val*M:=by
  have nz:φ (e o o)≠0:=by
    intro h
    have hz:e (F:=F) o o=0:=φ.injective (by simpa using h)
    have := congrArg (fun m:Mat I F=>m o o) hz
    simpa [e] using this
  obtain ⟨i,j,hij⟩:∃i j,φ (e o o) i j≠0:=by
    by_contra! h
    exact nz (by ext i j;exact h i j)
  let S:Mat I F:=fun a b=>φ (e b o) a j
  let Q:Mat I F:=fun a b=>φ (e o a) i b/(φ (e o o) i j)
  have QS:Q*S=1:=by
    ext a b
    change ∑ k:I,(φ (e o a) i k/φ (e o o) i j)*φ (e b o) k j=_
    simp_rw [div_mul_eq_mul_div,←Finset.sum_div]
    change (φ (e o a)*φ (e b o)) i j/φ (e o o) i j=_
    rw [←map_mul]
    by_cases h:a=b
    · subst b;simp [e,hij]
    · simp [e,Matrix.single_mul_single_of_ne 1 o a b h 1,Matrix.one_apply,h]
  let U:(Mat I F)ˣ:=⟨S,Q,mul_eq_one_comm.mp QS,QS⟩
  refine ⟨U,?_⟩
  intro M
  change φ M*S=S*M
  ext a b
  change (φ M * φ (e b o)) a j=∑ k:I,φ (e k o) a j*M k b
  rw [←map_mul,column_expand,map_sum]
  simp only [Matrix.sum_apply,map_smul,Matrix.smul_apply,smul_eq_mul,mul_comm]
end MO430497.MatrixInnerDescent
end

-- AzumayaInnerDescent
section
namespace MO430497.AzumayaInnerDescent
open scoped TensorProduct
open MulOpposite
variable {F V:Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Nontrivial V]
theorem end_inner (φ:Module.End F V ≃ₐ[F] Module.End F V):
    ∃ S:(Module.End F V)ˣ,∀ m,φ m * S.val=S.val*m:=by
  classical
  let I:=Module.Free.ChooseBasisIndex F V
  let e:=LinearMap.toMatrixAlgEquiv (Module.Free.chooseBasis F V)
  let φ':=(e.symm.trans φ).trans e
  have :Nonempty I:=by unfold I;infer_instance
  obtain ⟨U,hu⟩:=MatrixInnerDescent.inner (F:=F) (Classical.choice this) φ'
  let S:=Units.map e.symm.toMonoidHom U
  refine ⟨S,fun m=>e.injective ?_⟩
  simpa [S,φ',e.map_mul] using hu (e m)
variable {A:Type*} [Ring A] [Algebra F A] [IsAzumaya F A] [Nontrivial A]
theorem inner (φ:A ≃ₐ[F] A): ∃ a:Aˣ,∀ x,φ x*a.val=a.val*x:=by
  let e:=AlgEquiv.ofBijective (AlgHom.mulLeftRight F A) IsAzumaya.bij
  let g:=Algebra.TensorProduct.congr φ (AlgEquiv.refl : Aᵐᵒᵖ ≃ₐ[F] Aᵐᵒᵖ)
  let f:Module.End F A ≃ₐ[F] Module.End F A:=(e.symm.trans g).trans e
  obtain ⟨S,hs⟩:=end_inner f
  have hact (a b x:A):φ a*(S.val x)*b=S.val (a*x*b):=by
    have h:=congrArg (fun u:Module.End F A=>u x) (hs (e (a ⊗ₜ[F] op b)))
    change f (e (a ⊗ₜ[F] op b)) (S.val x)=S.val (e (a ⊗ₜ[F] op b) x) at h
    simpa [f,g,e,AlgHom.mulLeftRight_apply] using h
  have hleft (x:A): φ x * S.val 1=S.val x:=by simpa using hact x 1 1
  have hright (x:A): S.val 1*x=S.val x:=by simpa using hact 1 x 1
  let a:=S.val 1
  let b:=(S⁻¹.val:Module.End F A) 1
  have ab:a*b=1:=by
    rw [show a*b=S.val b from hright b]
    exact congrArg (fun u:Module.End F A=>u 1) S.val_inv
  have ba:b*a=1:=by
    have h: S.val (b*a)=S.val 1:=by rw [←hright,←mul_assoc,ab,one_mul]
    have h':=(congrArg (fun x=>(S⁻¹.val:Module.End F A) x) h)
    change (S⁻¹.val*S.val:Module.End F A) (b*a)=(S⁻¹.val*S.val:Module.End F A) 1 at h'
    simpa only [←Units.val_mul,inv_mul_cancel,Units.val_one,Module.End.one_apply] using h'
  exact ⟨⟨a,b,ab,ba⟩,fun x=>(hleft x).trans (hright x).symm⟩
end MO430497.AzumayaInnerDescent
end

-- SignedCliffordDescent
section
namespace MO430497.SignedCliffordDescent
variable {G E A:Type*} [Group G] [Field E] [Ring A] [Algebra E A] [Nontrivial A] [IsAzumaya E A]
theorem extract (π:G→*(E ≃+* E)) (α:G→*(A ≃+* A))
    (ha:∀ g t,α g (algebraMap E A t)=algebraMap E A (π g t))
    (μ:G→Aˣ) (hm:∀ g h,(μ (g*h):A)=(μ g:A)*α g (μ h:A))
    (φ:A≃ₐ[E]A) (hf:∀ g x,φ (α g x)*(μ g:A)=(μ g:A)*α g (φ x))
    (z:G) (hz:α z=1) (hmz:μ z= -1):
    ∃ w:G→Eˣ,(∀ g h,(w (g*h):E)=(w g:E)*π g (w h:E)) ∧ w z= -1:=by
  classical
  obtain ⟨S,hS⟩:=AzumayaInnerDescent.inner φ
  let T:G→Aˣ:=fun g=>Units.map (α g).toMonoidHom S
  let Z:G→Aˣ:=fun g=>S⁻¹*μ g*T g
  have Hcomm (g:G) (x:A): (Z g:A)*α g x=α g x*(Z g:A):=by
    have h1:α g (φ x)*(T g:A)=(T g:A)*α g x:=by simpa [T] using congrArg (α g) (hS x)
    have h2:(S⁻¹:Aˣ).val*φ (α g x)= α g x*(S⁻¹:Aˣ).val:=by
      calc
        _ = S⁻¹.val*(φ (α g x)*S.val)*S⁻¹.val:=by simp [mul_assoc]
        _ = _:=by rw [hS];simp [←mul_assoc]
    change (S⁻¹.val*(μ g:A)*(T g:A))*α g x=α g x*(S⁻¹.val*(μ g:A)*(T g:A))
    rw [mul_assoc _ (T g:A),←h1,←mul_assoc _ (α g (φ x)),mul_assoc S⁻¹.val,
      ←hf,←mul_assoc S⁻¹.val,h2]
    simp [mul_assoc]
  have hcenter (g:G):(Z g:A)∈Subalgebra.center E A:=by
    rw [Subalgebra.mem_center_iff]
    intro x
    obtain ⟨t,rfl⟩:∃ t, α g t=x:=(α g).surjective x
    exact (Hcomm g t).symm
  choose a he using fun g=>(Algebra.IsCentral.mem_center_iff E).mp (hcenter g)
  have hn (g:G):a g≠0:=by
    intro h
    have h0: (Z g:A)=0:=by rw [he,h,map_zero]
    exact (Z g).ne_zero h0
  let w:G→Eˣ:=fun g=>Units.mk0 (a g) (hn g)
  refine ⟨w,?_,?_⟩
  · intro g h
    apply (algebraMap E A).injective
    change algebraMap E A (a (g*h))=algebraMap E A (a g*π g (a h))
    rw [map_mul,←he,←he,←ha,←he]
    change S⁻¹.val*(μ (g*h):A)*α (g*h) S.val=
      (S⁻¹.val*(μ g:A)*α g S.val)*α g (S⁻¹.val*(μ h:A)*α h S.val)
    rw [hm,α.map_mul]
    simp only [RingAut.mul_apply,map_mul]
    have hc:α g S.val*α g S⁻¹.val=1:=by rw [←map_mul,Units.mul_inv,map_one]
    simp only [mul_assoc]
    simp only [←mul_assoc (α g S.val) (α g S⁻¹.val),hc,one_mul]
  · apply Units.ext
    change a z=(-1:E)
    apply (algebraMap E A).injective
    rw [←he]
    change S⁻¹.val*(μ z:A)*α z S.val=_
    simp [hz,hmz]
end MO430497.SignedCliffordDescent
end

-- QuadraticScalarDescent
section
namespace MO430497.QuadraticScalarDescent
open QuadraticAlgebra TensorProduct
open scoped TensorProduct
variable {F:Type*} [Field F] [CharZero F] (w:F)
abbrev D:=QuadraticAlgebra F w 0
section lin
variable (A:Type*) [AddCommGroup A] [Module F A]
noncomputable def reP:D w⊗[F]A→ₗ[F]A:=(TensorProduct.lid F A).toLinearMap.comp ((reₗ w 0).rTensor A)
noncomputable def imP:D w⊗[F]A→ₗ[F]A:=(TensorProduct.lid F A).toLinearMap.comp ((imₗ w 0).rTensor A)
noncomputable def conjD:D w→ₗ[F]D w where
  toFun x:=⟨x.re,-x.im⟩
  map_add' x y:=by ext <;> simp [add_comm]
  map_smul' x y:=by ext <;> simp
noncomputable def action:D w⊗[F]A→ₗ[F]D w⊗[F]A:=(conjD w).rTensor A
theorem decompose (x:D w⊗[F]A):
    (1:D w)⊗ₜ[F] reP w A x+(omega:D w)⊗ₜ[F] imP w A x=x:=by
  induction x using TensorProduct.induction_on with
  | zero=>simp
  | tmul u v=>
    simp only [reP,imP,LinearMap.comp_apply,LinearMap.rTensor_tmul,LinearEquiv.coe_coe,
       TensorProduct.lid_tmul,reₗ_apply,imₗ_apply]
    simp only [TensorProduct.tmul_smul,TensorProduct.smul_tmul'];rw [←TensorProduct.add_tmul]
    congr 1;ext <;> simp [omega]
  | add x y hx hy=>simp only [map_add,TensorProduct.tmul_add];rw [add_add_add_comm,hx,hy]
theorem fixed (x:D w⊗[F]A) (hx:action w A x=x):(1:D w)⊗ₜ[F]reP w A x=x:=by
  have neg:imP w A (action w A x)= -imP w A x:=by
    clear hx
    induction x using TensorProduct.induction_on with
    | zero=>simp
    | tmul u v=>simp [imP,action,conjD]
    | add x y hx hy=>simp [map_add,hx,hy,add_comm]
  rw [hx] at neg
  have hh:(2:F) • imP w A x=0:=by rw [two_smul];exact eq_neg_iff_add_eq_zero.mp neg
  have zz:imP w A x=0:=(smul_eq_zero.mp hh).resolve_left two_ne_zero
  simpa only [zz,TensorProduct.tmul_zero,add_zero] using decompose w A x
end lin
section alg
variable {A B:Type*} [Ring A] [Algebra F A] [Ring B] [Algebra F B]
private abbrev liftR (A:Type*) [Ring A] [Algebra F A]:A→ₐ[F](D w⊗[F]A):=Algebra.TensorProduct.includeRight
private theorem retract (x:A):reP w A (liftR w A x)=x:=by change reP w A ((1:D w)⊗ₜ[F]x)=x;simp [reP]
private theorem invariant (x:A):action w A (liftR w A x)=liftR w A x:=by
  change (conjD w).rTensor A ((1:D w)⊗ₜ[F]x)=(1:D w)⊗ₜ[F]x
  rw [LinearMap.rTensor_tmul];congr 1;ext <;> simp [conjD]
private theorem inj:Function.Injective (liftR w A):=fun x y h=>(retract w x).symm.trans ((congrArg (reP w A) h).trans (retract w y))
noncomputable def descend (φ:(D w⊗[F]A)≃ₐ[D w](D w⊗[F]B))
    (eq:∀ x, φ (action w A x)=action w B (φ x)):A≃ₐ[F]B:=by
  let f:A→B:=fun x=>reP w B (φ (liftR w A x))
  let g:B→A:=fun x=>reP w A (φ.symm (liftR w B x))
  have fh (x):liftR w B (f x)=φ (liftR w A x):=fixed w B _ (by rw [←eq,invariant])
  have gh (x):liftR w A (g x)=φ.symm (liftR w B x):=fixed w A _ (by apply φ.injective;rw [eq,φ.apply_symm_apply,invariant])
  exact {toFun:=f,invFun:=g,
         left_inv:=fun x=>(inj w) (by rw [gh,fh,φ.symm_apply_apply]),
         right_inv:=fun x=>(inj w) (by rw [fh,gh,φ.apply_symm_apply]),
         map_add':=fun x y=>(inj w) (by simp only [map_add,fh]),
         map_mul':=fun x y=>(inj w) (by simp only [map_mul,fh]),
         commutes':=fun x=>(inj w) (by
           rw [fh,AlgHom.commutes,AlgHom.commutes,IsScalarTower.algebraMap_apply F (D w) (D w⊗[F]A),AlgEquiv.commutes]
           exact (IsScalarTower.algebraMap_apply F (D w) (D w⊗[F]B) x).symm)}
theorem descend_include (φ:(D w⊗[F]A)≃ₐ[D w](D w⊗[F]B))
    (eq:∀ x,φ (action w A x)=action w B (φ x)) (x:A):
    (Algebra.TensorProduct.includeRight (A:=D w) (R:=F)) (descend w φ eq x)=φ (liftR w A x):=by
  change (1:D w)⊗ₜ[F] reP w B (φ (liftR w A x))=φ (liftR w A x)
  apply fixed;rw [←eq,invariant]
theorem inject_include {x y:A} (hh:(liftR w A) x=(liftR w A) y):x=y:=inj w hh
end alg
end MO430497.QuadraticScalarDescent
end

-- ScaleCliffordTensor
section
namespace MO430497.ScaleCliffordTensor
open CliffordAlgebra TensorProduct
open scoped TensorProduct
variable {F D V:Type*} [Field F] [CommRing D] [Algebra F D] [AddCommGroup V] [Module F V]
abbrev TP (D:Type*) [CommRing D] [Algebra F D] (Q:QuadraticForm F V):=D⊗[F]CliffordAlgebra Q
private noncomputable def vec (Q:QuadraticForm F V) (w:D):V→ₗ[F]TP D Q:=
  (TensorProduct.mk F D (CliffordAlgebra Q) w).comp (ι Q)
noncomputable def onAlg (P Q:QuadraticForm F V) (w:D)
    (hw:∀ x,w*w*algebraMap F D (Q x)=algebraMap F D (P x)):CliffordAlgebra P→ₐ[F]TP D Q:=
  CliffordAlgebra.lift P ⟨vec Q w,by
    intro x
    change (w⊗ₜ[F]ι Q x)*(w⊗ₜ[F]ι Q x)=_
    rw [Algebra.TensorProduct.tmul_mul_tmul,ι_sq_scalar,Algebra.TensorProduct.algebraMap_apply']
    rw [Algebra.algebraMap_eq_smul_one,TensorProduct.tmul_smul,TensorProduct.smul_tmul',Algebra.smul_def,mul_comm,hw]
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,TensorProduct.smul_tmul]⟩
noncomputable def mapT (P Q:QuadraticForm F V) (w:D)
    (hw:∀ x,w*w*algebraMap F D (Q x)=algebraMap F D (P x)):TP D P→ₐ[D]TP D Q:=
  Algebra.TensorProduct.lift (Algebra.ofId D _) (onAlg P Q w hw) (fun t x=>Algebra.commutes t _)
theorem point (P Q:QuadraticForm F V) (w:D) (hw:∀ x,w*w*algebraMap F D (Q x)=algebraMap F D (P x)) (t:D) (x:V):
    mapT P Q w hw (t⊗ₜ[F]ι P x)=(t*w)⊗ₜ[F]ι Q x:=by
  change algebraMap D _ t*(onAlg P Q w hw (ι P x))=_
  rw [onAlg,CliffordAlgebra.lift_ι_apply]
  change algebraMap D _ t*(w⊗ₜ[F]ι Q x)=_
  rw [Algebra.TensorProduct.algebraMap_apply,Algebra.TensorProduct.tmul_mul_tmul,one_mul];rfl
theorem uniq (P Q:QuadraticForm F V) {f g:TP D P→ₐ[D]TP D Q}
    (e:∀ x:V, f ((1:D)⊗ₜ[F]ι P x)=g ((1:D)⊗ₜ[F]ι P x)):f=g:=by
  apply Algebra.TensorProduct.ext
  · ext
  · apply CliffordAlgebra.hom_ext
    exact LinearMap.ext e
noncomputable def pair (P Q:QuadraticForm F V) (u v:D) (huv:u*v=1)
    (hu:∀ x,u*u*algebraMap F D (Q x)=algebraMap F D (P x)) (hv:∀ x,v*v*algebraMap F D (P x)=algebraMap F D (Q x)):
    TP D P≃ₐ[D]TP D Q:=AlgEquiv.ofAlgHom (mapT P Q u hu) (mapT Q P v hv)
  (uniq Q Q fun x=>by change mapT P Q u hu (mapT Q P v hv (1⊗ₜ[F]ι Q x))=_;rw [point,point,one_mul,mul_comm,huv];rfl)
  (uniq P P fun x=>by change mapT Q P v hv (mapT P Q u hu (1⊗ₜ[F]ι P x))=_;rw [point,point,one_mul,huv];rfl)
end MO430497.ScaleCliffordTensor
end

-- TensorCliffordTransport
section
namespace MO430497.TensorCliffordTransport
open TensorProduct CliffordAlgebra ScaleCliffordTensor
open scoped TensorProduct
variable {F D V W A:Type*} [Field F] [Field D] [Algebra F D] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [Ring A] [Algebra D A]
private abbrev incl (Q:QuadraticForm F V):CliffordAlgebra Q→ₐ[F]TP D Q:=Algebra.TensorProduct.includeRight
private theorem fixed (Q:QuadraticForm F V) (U:TP D Q≃ₐ[D]A) (u:A≃+*A) (g:D≃ₐ[F]D)
    (hs:∀ t:D,u (algebraMap D A t)=algebraMap D A (g t)) (hg:∀ v:V,u (U ((1:D)⊗ₜ[F]ι Q v))=U ((1:D)⊗ₜ[F]ι Q v))
    (b:CliffordAlgebra Q):u (U (incl Q b))=U (incl Q b):=by
  induction b using CliffordAlgebra.induction with
  | algebraMap t=>rw [AlgHom.commutes,IsScalarTower.algebraMap_apply F D (TP D Q),AlgEquiv.commutes,hs,g.commutes]
  | ι x=>exact hg x
  | add x y hx hy=>simp only [map_add,hx,hy]
  | mul x y hx hy=>simp only [map_mul,hx,hy]
private theorem pure (Q:QuadraticForm F V) (U:TP D Q≃ₐ[D]A) (u:A≃+*A) (g:D≃ₐ[F]D)
    (hs:∀ t:D,u (algebraMap D A t)=algebraMap D A (g t)) (hg:∀ v:V,u (U ((1:D)⊗ₜ[F]ι Q v))=U ((1:D)⊗ₜ[F]ι Q v))
    (t:D) (b:CliffordAlgebra Q):u (U (t⊗ₜ[F]b))=U (g t⊗ₜ[F]b):=by
  have ff (r:D):r⊗ₜ[F]b=algebraMap D (TP D Q) r*incl Q b:=by
    change r⊗ₜ[F]b=(r⊗ₜ[F]1)*((1:D)⊗ₜ[F]b);rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  rw [ff,ff,map_mul,map_mul,map_mul,U.commutes,hs,U.commutes,fixed Q U u g hs hg]
noncomputable def compare (Q:QuadraticForm F V) (R:QuadraticForm F W) (f:CliffordAlgebra Q≃ₐ[F]CliffordAlgebra R)
    (X:TP D Q≃ₐ[D]A) (Y:TP D R≃ₐ[D]A):A≃ₐ[D]A:=(X.symm.trans (Algebra.TensorProduct.congr AlgEquiv.refl f)).trans Y
theorem intertwines (Q:QuadraticForm F V) (R:QuadraticForm F W) (f:CliffordAlgebra Q≃ₐ[F]CliffordAlgebra R)
    (X:TP D Q≃ₐ[D]A) (Y:TP D R≃ₐ[D]A) (u v:A≃+*A) (g:D≃ₐ[F]D)
    (us:∀ t:D,u (algebraMap D A t)=algebraMap D A (g t)) (vs:∀ t:D,v (algebraMap D A t)=algebraMap D A (g t))
    (ug:∀ x:V,u (X ((1:D)⊗ₜ[F]ι Q x))=X ((1:D)⊗ₜ[F]ι Q x)) (vg:∀ y:W,v (Y ((1:D)⊗ₜ[F]ι R y))=Y ((1:D)⊗ₜ[F]ι R y)) (p:A):
    compare Q R f X Y (u p)=v (compare Q R f X Y p):=by
  obtain ⟨x,rfl⟩:=X.surjective p
  have ee t (b:CliffordAlgebra Q):compare Q R f X Y (X (t⊗ₜ[F]b))=Y (t⊗ₜ[F]f b):=by
    change Y (Algebra.TensorProduct.congr AlgEquiv.refl f (X.symm (X (t⊗ₜ[F]b))))=_
    rw [X.symm_apply_apply];rfl
  induction x using TensorProduct.induction_on with
  | zero=>simp
  | add x y hx hy=>simp only [map_add,hx,hy]
  | tmul t b=>rw [pure Q X u g us ug,ee,ee,pure R Y v g vs vg]
end MO430497.TensorCliffordTransport
end

-- SignedFrameWeight
section
namespace MO430497.SignedFrameWeight
open CliffordAlgebra CartanSpinMarked CartanSeven SignedSeven
open scoped TensorProduct
variable {K D V W X:Type*} [Field K] [Field D] [Algebra K D] [AddCommGroup X] [Module D X]
 [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Invertible (2:K)]
variable {A:Type*} [Ring A]
def inner (u:Aˣ):A≃+*A where
  toFun x:=u.val*x*u⁻¹.val
  invFun x:=u⁻¹.val*x*u.val
  left_inv x:=by simp [←mul_assoc, mul_assoc]
  right_inv x:=by simp [←mul_assoc,mul_assoc]
  map_add' x y:=by simp [mul_add,add_mul]
  map_mul' x y:=by simp [mul_assoc]
theorem extract {Q:QuadraticForm K V} {R:QuadraticForm K W} {B:QuadraticForm D X}
    (U:TensorQuadraticFrame Q B) (Vv:TensorQuadraticFrame R B) (j:CliffordAlgebra Q≃ₐ[K]CliffordAlgebra R)
    (π:normalizer→*(D≃ₐ[K]D)) (α:normalizer→*(CliffordAlgebra B≃+*CliffordAlgebra B))
    (sc:∀ g t,α g (algebraMap D _ t)=algebraMap D _ (π g t))
    (μ:normalizer→(CliffordAlgebra B)ˣ) (hm:∀ g h,(μ (g*h):_)=(μ g:CliffordAlgebra B)*α g (μ h:_))
    (hz:α ⟨central,central_mem⟩=1) (mz:μ ⟨central,central_mem⟩= -1)
    (T:normalizer→Prop)
    (t0:T (subword (0,true))) (t1:T (subword (1,true)))
    (fixU:∀ a,T a→∀ x:V,α a (ι B (U.f x))=ι B (U.f x))
    (fixV:∀ a,T a→∀ x:W,(μ a:CliffordAlgebra B)*α a (ι B (Vv.f x))=ι B (Vv.f x)*(μ a:_))
    [Nontrivial (CliffordAlgebra B)] [IsAzumaya D (CliffordAlgebra B)]:
    ∃ w:normalizer→Dˣ,(∀ a b,(w (a*b):D)=(w a:D)*π a (w b:D)) ∧ w ⟨central,central_mem⟩= -1:=by
  let π':normalizer→*(D≃+*D):={toFun:=fun g=>(π g).toRingEquiv,map_one':=by rw [map_one];rfl,map_mul':=fun a b=>by rw [map_mul];rfl}
  let Φ:=TensorCliffordTransport.compare Q R j U.coeff Vv.coeff
  apply SignedCliffordDescent.extract π' α sc μ hm Φ _ _ hz mz
  intro g
  let ok (g:normalizer):Prop:=∀ x,Φ (α g x)*(μ g:CliffordAlgebra B)=(μ g:_)*α g (Φ x)
  have one:ok 1:=by
    have h:=hm 1 1
    simp only [one_mul,map_one,RingAut.one_apply] at h
    have e:(μ 1:CliffordAlgebra B)=1:=by
      have ee:=congrArg (fun a:CliffordAlgebra B=>(μ 1)⁻¹.val*a) h
      simpa [←mul_assoc] using ee.symm
    intro x;simp [e]
  have mul (a b:normalizer) (ha:ok a) (hb:ok b):ok (a*b):=by
    intro x
    rw [map_mul,RingAut.mul_apply,hm,←mul_assoc,ha,mul_assoc,←map_mul,hb,map_mul,←mul_assoc,RingAut.mul_apply]
  have step (a:normalizer) (h:T a):ok a:=by
    let v:CliffordAlgebra B≃+*CliffordAlgebra B:=(α a).trans (inner (μ a))
    have vs t:v (algebraMap D _ t)=algebraMap D _ (π a t):=by
      change (μ a:CliffordAlgebra B)*α a (algebraMap D _ t)*(μ a)⁻¹.val=_
      rw [sc,←Algebra.commutes _ _,mul_assoc,Units.mul_inv, mul_one]
    have vv x:v (Vv.coeff ((1:D)⊗ₜ[K]ι R x))=Vv.coeff ((1:D)⊗ₜ[K]ι R x):=by
      rw [TensorQuadraticFrame.coeff_one]
      change (μ a:CliffordAlgebra B)*α a (ι B (Vv.f x))*(μ a)⁻¹.val=_
      rw [fixV a h,mul_assoc,Units.mul_inv, mul_one]
    have uu x:α a (U.coeff ((1:D)⊗ₜ[K]ι Q x))=U.coeff ((1:D)⊗ₜ[K]ι Q x):=by rw [TensorQuadraticFrame.coeff_one,fixU a h]
    intro x
    have hh:=TensorCliffordTransport.intertwines Q R j U.coeff Vv.coeff (α a) v (π a) (sc a) vs uu vv x
    change Φ (α a x)=(μ a:CliffordAlgebra B)*α a (Φ x)*(μ a)⁻¹.val at hh
    rw [hh,mul_assoc _ (μ a)⁻¹.val,Units.inv_mul, mul_one]
  exact CartanSpinMarked.generate ok one mul (step _ t0) (step _ t1) g
end MO430497.SignedFrameWeight
end

-- StableTwoFrames
section
namespace MO430497.StableTwoFrames
open CliffordAlgebra FanoSpinAug FanoNormPublic CliffordGradingTools CartanSeven CartanSpinMarked SignedSeven
open ArithmeticStableFrames FrameGeneratorAction StableSpinGenerators
variable {K D:Type*} [Field K] [Field D] [CharZero K] [CharZero D] [Algebra K D] [Invertible (2:K)] [Invertible (2:D)]
variable (π:group→*(D≃ₐ[K]D)) (m h:K) (l:D) (e:group→Bool) (he:∀ g h,e (g*h)=xor (e g) (e h)) (he1:e 1=false)
    (hc:∀ g,if e g then l*rg π g l=2 else rg π g l=l)
private abbrev CC:=C π l e he he1 hc
private abbrev DD:=auxAction π m
private abbrev ST:=groupAction (rg π) l e he he1 hc (DD π m)
private abbrev zc:normalizer:=⟨central,central_mem⟩
theorem extract (hl:l≠0) (hm:(algebraMap K D m)^2≠2) (hr:e r=true) (hs:e s=true)
    (pc:π central=1) (ec:e central=false)
    (Y Z:Module.Basis (Fin 6) D (Aug D))
    (grY:∀ i j,l*dot7 (Y i) (Y j)=2*SepticSchur.B (algebraMap K D m) (algebraMap K D h) i j)
    (grZ:∀ i j,l*dot7 (Z i) (Z j)=2*SepticSchur.B (algebraMap K D m) (algebraMap K D (0:K)) i j)
    (Ys:∀ i,(CC π l e he he1 hc).a s (Y i)=Y i)
    (Yr:∀ j i,((CC π l e he he1 hc).a (r*s) (Y j)).val i=(Y j).val (SepticGenerators.A i))
    (Zs:∀ i,(CC π l e he he1 hc).a s (Z i)=Z i)
    (Zr:∀ i,(CC π l e he he1 hc).a (r*s) (Z i)=Z i)
    (J:CliffordAlgebra (Q m 0)≃ₐ[K]CliffordAlgebra (Q m h)) (gJ:Gr J):
    ∃ w:normalizer→Dˣ,(∀ a b,(w (a*b):D)=(w a:D)*π a (w b:D)) ∧ w zc= -1:=by
  classical
  let F0:=frame m 0 l Z grZ
  let Fh:=frame m h l Y grY
  let U:=F0.prod F0.neg
  let V:=Fh.prod F0.neg
  let B:=R (algebraMap K D m) l
  let L:FormSemiAction (rg π) (B.prod (-B)):=ST π m l e he he1 hc
  let aa:=L.alg.comp normalizer.subtype
  let pp:=π.comp normalizer.subtype
  letI:IsAzumaya D (CliffordAlgebra (B.prod (-B))):=StableAuxNonsingular.azumaya l _ hl hm
  obtain ⟨μ,mu,mz,m0,m1⟩:=spin (rg π) l e he he1 hc (DD π m) hl hr hs
  let j:=CliffordGradedPair.equiv J (AlgEquiv.refl : CliffordAlgebra (-(Q m 0)) ≃ₐ[K] _) gJ (by rfl)
  have gz:aa zc=1:=by
    apply RingEquiv.toRingHom_injective
    apply SemiClifford.unique
    · intro t;change L.alg central (algebraMap D _ t)=algebraMap D _ t
      rw [FormSemiAction.scalar];change algebraMap D _ (π central t)=_;rw [pc];rfl
    · intro x;change L.alg central (ι _ x)=ι _ x
      rw [FormSemiAction.gen];congr 1
      have cc (v:Aug D):(CC π l e he he1 hc).a central v=v:=by
        change FanoVectorAction.act _ _ (e central) v=v;rw [ec]
        apply Subtype.ext;funext i;change π central _=_;rw [pc];rfl
      have dd (v:Fin 4→D):(DD π m).a central v=v:=by funext i;change π central _=_;rw [pc];rfl
      rcases x with ⟨⟨x,a⟩,⟨y,b⟩⟩
      exact Prod.ext (Prod.ext (cc x) (dd a)) (Prod.ext (cc y) (dd b))
  let T (a:normalizer):Prop:=a=subword (0,true) ∨ a=subword (1,true)
  have aux (g:group) (x:Fin 4→K):(DD π m).a g (algebraMap K D ∘ x)=algebraMap K D ∘ x:=funext fun i=>(π g).commutes _
  have fixB (g:group) (hZ:∀ i,(CC π l e he he1 hc).a g (Z i)=Z i) (x:(Fin 6→K)×(Fin 4→K)):
      ((CC π l e he he1 hc).prod (DD π m)).a g (F0.f x)=F0.f x:=
    Prod.ext (FrameGeneratorAction.fixed π l e he he1 hc g Z hZ x.1) (aux g x.2)
  apply SignedFrameWeight.extract U V j pp aa (fun g t=>L.scalar g t) μ mu gz mz T (Or.inl rfl) (Or.inr rfl)
  · intro a ha x;change L.alg a.val (ι _ (U.f x))=_
    rw [FormSemiAction.gen];congr 1
    rcases ha with h0|h1
    · subst a;rw [sub_s];exact Prod.ext (fixB s Zs x.1) (fixB s Zs x.2)
    · subst a;rw [sub_rs];exact Prod.ext (fixB _ Zr x.1) (fixB _ Zr x.2)
  · intro a ha x;change (μ a:_)*L.alg a.val (ι _ (V.f x))=_
    rw [FormSemiAction.gen]
    rcases ha with h0|h1
    · subst a;rw [sub_s,m0,one_mul,mul_one];congr 1
      exact Prod.ext (Prod.ext (FrameGeneratorAction.fixed π l e he he1 hc s Y Ys x.1.1) (aux s x.1.2)) (fixB s Zs x.2)
    · subst a;rw [sub_rs,m1,conjug]
      congr 2
      exact Prod.ext (Prod.ext (FrameGeneratorAction.perm π l e he he1 hc _ Y Yr x.1.1) (aux _ x.1.2)) (fixB _ Zr x.2)
end MO430497.StableTwoFrames
end

-- AugScalarExtension
section
namespace MO430497.AugScalarExtension
open FanoSpinAug FanoNormPublic FanoPolarSpin
variable {F E:Type*} [Field F] [Field E] [CharZero F] [CharZero E] (φ:F→+*E)
private theorem augSum {T:Type*} [Field T] (x:Aug T):∑ i,x.val i=0:=by
  have he:=x.property;change sumMap x.val=0 at he;simpa [sumMap,LinearMap.sum_apply] using he
noncomputable def coeff (x:Aug F):Aug E:=⟨φ ∘ x.val,by
  change sumMap (φ ∘ x.val)=0
  simp only [sumMap,LinearMap.sum_apply,LinearMap.proj_apply,Function.comp_apply,←map_sum,augSum,map_zero]⟩
private theorem exCoeff (i j:Fin 7):coeff φ (ex i j)=ex i j:=by
  apply Subtype.ext;funext t;by_cases h:t=i <;> by_cases k:t=j <;> simp [coeff,ex,Pi.single_apply,eq_comm,h,k]
private theorem allIn (B:Module.Basis (Fin 6) F (Aug F)) (x:Aug F):
    coeff φ x∈Submodule.span E (Set.range (fun i=>coeff φ (B i))):=by
  have eq:(∑ i:Fin 6,φ (B.repr x i) • coeff φ (B i))=coeff φ x:=by
    apply Subtype.ext;funext j
    have he:=congrArg (fun v:Aug F=>φ (v.val j)) (B.sum_repr x)
    simpa only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,coeff,Function.comp_apply] using he
  rw [←eq];exact Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
private theorem synth (x:Aug E):∑ i:Fin 7,x.val i • (ex i 0:Aug E)=x:=by
  apply Subtype.ext;funext j
  change (∑ i:Fin 7,x.val i • (ex i 0:Aug E)).val j=x.val j
  simp only [Submodule.coe_sum,Submodule.coe_smul,ex,Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,augSum,zero_mul,sub_zero]
  simp [Pi.single_apply,Finset.sum_ite_eq',mul_ite]
theorem basis (B:Module.Basis (Fin 6) F (Aug F)):
    ∃ Y:Module.Basis (Fin 6) E (Aug E),∀ i j,(Y i).val j=φ ((B i).val j):=by
  let b:=fun i=>coeff φ (B i)
  have span:⊤≤Submodule.span E (Set.range b):=by
    intro x _;rw [←synth x];apply Submodule.sum_mem
    intro i _;apply Submodule.smul_mem;rw [←exCoeff φ];exact allIn φ B _
  have nn:(sumMap (F:=E))≠0:=by
    intro he;have ee:=LinearMap.congr_fun he (fun _:Fin 7=>(1:E))
    norm_num [sumMap,LinearMap.sum_apply,Fin.sum_univ_succ] at ee
  have dim:=Module.Dual.finrank_ker_add_one_of_ne_zero nn
  have n:Fintype.card (Fin 6)=Module.finrank E (Aug E):=by
    rw [Module.finrank_pi] at dim
    simp only [Fintype.card_fin,Module.finrank_self,mul_one] at dim ⊢;unfold Aug;omega
  let Y:=basisOfTopLeSpanOfCardEqFinrank b span n
  refine ⟨Y,fun i j=>?_⟩
  have eq:Y i=b i:=congrFun (coe_basisOfTopLeSpanOfCardEqFinrank b span n) i
  rw [eq];rfl
end MO430497.AugScalarExtension
end

-- SepticFrameGram
section
namespace MO430497.SepticFrameGram
open Polynomial SepticFanoChart SepticNewton SepticReciprocalTrace SepticGramData SepticPoleAction FanoNormPublic SepticPoleFrame
variable {E:Type*} [Field E] [CharZero E]
theorem product (v:E) (r:Fin 7→E) (hi:Function.Injective r) (hr:∀ i,F v (r i)=0):
   rootsPoly (List.ofFn r)=F (C v) X:=by
  classical
  let f:E[X]:=F (C v) X
  let S:=Finset.univ.image r
  have hc:S.card=7:=by simp [S,Finset.card_image_of_injective _ hi]
  have hm:f.Monic:=by apply monic_of_natDegree_le_of_coeff_eq_one 7 <;> unfold f F P Q <;> compute_degree <;> norm_num
  have hd:f.natDegree=7:=by unfold f F P Q;compute_degree <;> norm_num
  have eq:f.roots=S.val:=roots_eq_of_natDegree_le_card_of_ne_zero (by
    intro x hx;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
    simpa [f,F,P,Q] using hr i) (hc ▸ hd.le) hm.ne_zero
  have h:=prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (by rw [eq];exact hc.trans hd.symm)
  rw [eq] at h
  change S.prod (fun y=>X-C y)=f at h
  simp only [S,Finset.prod_image hi.injOn] at h
  simpa only [rootsPoly,List.map_ofFn,List.prod_ofFn,Function.comp_apply] using h
private theorem trsum (r:Fin 7→E) (f:E→E):tr (List.ofFn r) f=add7 (f ∘ r):=by
  simp [tr,List.map_ofFn,List.sum_ofFn,add7,Fin.sum_univ_succ];ring
private theorem bfun (j:Fin 6) (x:E):basisFun j x=poles x j:=by fin_cases j <;> rfl
theorem gram (v:E) (r:Fin 7→E) (hi:Function.Injective r) (hr:∀ i,F v (r i)=0) (i j:Fin 6):
   dot7 (col r i) (col r j)=G v i j:=by
  have h:=traceGram (List.ofFn r) v (product v r hi hr) i j
  simp only [SepticGramData.gram,trsum,Function.comp_def,bfun] at h
  rw [←h];simp only [dot7,col,ctr,add7];ring
private theorem selfAdj (x y:Fin 7→E):dot7 x (N y)=dot7 (N x) y:=by simp [dot7,N];ring
private theorem dotSum (x:Fin 7→E) (y:Fin 6→Fin 7→E) (a:Fin 6→E):
   dot7 x (fun i=>∑ j,a j*y j i)=∑j,a j*dot7 x (y j):=by simp [dot7,Fin.sum_univ_succ];ring
private theorem symm (x y:Fin 7→E):dot7 x y=dot7 y x:=by simp [dot7];ring
theorem joined (v l:E) (hl:l≠0) (r s:Fin 7→E)
   (ri:Function.Injective r) (si:Function.Injective s) (hr:∀ i,F v (r i)=0) (hs:∀ i,F (-v) (s i)=0)
   (nr:∀ t i,N (col s t) i=∑j:Fin 6,(matrixC j t:E)*col r j i)
   (ns:∀ t i,N (col r t) i=∑j:Fin 6,(matrixC j t:E)*col s j i) (t u:Fin 6):
   l*dot7 (join l r s t) (join l r s u)=
       l*G v t u+2/l*G (-v) t u+∑j:Fin 6,(matrixC j u:E)*(G v t j+G (-v) t j):=by
  have dec (a b c d:Fin 7→E):l*dot7 (fun i=>a i+b i/l) (fun i=>c i+d i/l)
       =l*dot7 a c+dot7 b d/l+(dot7 a d+dot7 b c):=by simp only [dot7];field_simp [hl];ring
  unfold join;rw [dec,form,show add7 (col s t)=0 from centered _,zero_mul,add_zero]
  rw [selfAdj (col s t) (col r u) |>.symm]
  rw [funext (nr u),funext (ns u),dotSum,dotSum]
  simp only [gram v r ri hr,gram (-v) s si hs]
  simp only [mul_add,Finset.sum_add_distrib];ring
end MO430497.SepticFrameGram
end

-- SepticGramInv
section
namespace MO430497.SepticGramData
open Matrix SepticFanoChart
variable {E:Type*} [Field E] [CharZero E]
def inverseNumerator (v:E):Matrix (Fin 6) (Fin 6) E:=!![32*(46080*v^3+4513856*v^2+31897040*v+18504507),-640*(36*v+49)*(304*v+2695),256*(1152*v^3+595680*v^2+4698414*v+3013255),32*(167616*v^2+2003120*v+1433397),256*(154176*v^2+1258320*v+833147),128*(27648*v^2+307720*v+290521);
  -640*(36*v+49)*(304*v+2695),8*(9216*v^3+57920*v^2-146608*v+1812755),-32*(248256*v^2+2285360*v+3546277),16*(2304*v^3-42240*v^2-167972*v-420175),-128*(16704*v^2+145040*v+247303),-16*(20928*v^2+58800*v+386561);
  256*(1152*v^3+595680*v^2+4698414*v+3013255),-32*(248256*v^2+2285360*v+3546277),6144*(24832*v^2+224420*v+165669),1280*(3744*v^2+60564*v+45619),5120*(7488*v^2+71344*v+55223),384*(9024*v^2+117600*v+127253);
  32*(167616*v^2+2003120*v+1433397),16*(2304*v^3-42240*v^2-167972*v-420175),1280*(3744*v^2+60564*v+45619),32*(9984*v^2+76440*v+127253),512*(2304*v^2+41160*v+31213),32*(7488*v^2+39200*v+98441);
  256*(154176*v^2+1258320*v+833147),-128*(16704*v^2+145040*v+247303),5120*(7488*v^2+71344*v+55223),512*(2304*v^2+41160*v+31213),32768*(288*v^2+2940*v+2401),512*(1728*v^2+23520*v+26411);
  128*(27648*v^2+307720*v+290521),-16*(20928*v^2+58800*v+386561),384*(9024*v^2+117600*v+127253),32*(7488*v^2+39200*v+98441),512*(1728*v^2+23520*v+26411),384*(384*v^2+1960*v+7203)]
set_option maxHeartbeats 1600000 in
private theorem invRow0 (v:E) (j:Fin 6):(inverseNumerator v*G v) 0 j=(Cb v)^1*((1:Matrix (Fin 6) (Fin 6) E) 0 j):=by
  fin_cases j <;> (simp [Matrix.mul_apply,Fin.sum_univ_succ,inverseNumerator,G,Cb,Matrix.one_apply] <;> ring)
set_option maxHeartbeats 1600000 in
private theorem invRow1 (v:E) (j:Fin 6):(inverseNumerator v*G v) 1 j=(Cb v)^1*((1:Matrix (Fin 6) (Fin 6) E) 1 j):=by
  fin_cases j <;> (simp [Matrix.mul_apply,Fin.sum_univ_succ,inverseNumerator,G,Cb,Matrix.one_apply] <;> ring)
set_option maxHeartbeats 1600000 in
private theorem invRow2 (v:E) (j:Fin 6):(inverseNumerator v*G v) 2 j=(Cb v)^1*((1:Matrix (Fin 6) (Fin 6) E) 2 j):=by
  fin_cases j <;> (simp [Matrix.mul_apply,Fin.sum_univ_succ,inverseNumerator,G,Cb,Matrix.one_apply] <;> ring)
set_option maxHeartbeats 1600000 in
private theorem invRow3 (v:E) (j:Fin 6):(inverseNumerator v*G v) 3 j=(Cb v)^1*((1:Matrix (Fin 6) (Fin 6) E) 3 j):=by
  fin_cases j <;> (simp [Matrix.mul_apply,Fin.sum_univ_succ,inverseNumerator,G,Cb,Matrix.one_apply] <;> ring)
set_option maxHeartbeats 1600000 in
private theorem invRow4 (v:E) (j:Fin 6):(inverseNumerator v*G v) 4 j=(Cb v)^1*((1:Matrix (Fin 6) (Fin 6) E) 4 j):=by
  fin_cases j <;> (simp [Matrix.mul_apply,Fin.sum_univ_succ,inverseNumerator,G,Cb,Matrix.one_apply] <;> ring)
set_option maxHeartbeats 1600000 in
private theorem invRow5 (v:E) (j:Fin 6):(inverseNumerator v*G v) 5 j=(Cb v)^1*((1:Matrix (Fin 6) (Fin 6) E) 5 j):=by
  fin_cases j <;> (simp [Matrix.mul_apply,Fin.sum_univ_succ,inverseNumerator,G,Cb,Matrix.one_apply] <;> ring)
theorem inverse_mul (v:E):inverseNumerator v*G v=(Cb v)^1 • (1:Matrix (Fin 6) (Fin 6) E):=by
  ext i j
  fin_cases i
  · exact invRow0 v j
  · exact invRow1 v j
  · exact invRow2 v j
  · exact invRow3 v j
  · exact invRow4 v j
  · exact invRow5 v j
end MO430497.SepticGramData
end

-- SepticPoleBasis
section
namespace MO430497.SepticPoleBasis
open Matrix SepticPoleFrame SepticPoleAction SepticFanoChart SepticGramData FanoNormPublic FanoSpinAug
variable {F:Type*} [Field F] [CharZero F]
def R (r:Fin 7→F):Matrix (Fin 7) (Fin 6) F:=fun i j=>col r j i
def D (l:F) (r s:Fin 7→F):Matrix (Fin 7) (Fin 6) F:=fun i j=>join l r s j i
theorem RC (l:F) (r s:Fin 7→F) (hn:∀ t i,N (col s t) i=∑j:Fin 6,(matrixC j t:F)*col r j i):
     D l r s=R r*((1:Matrix (Fin 6) (Fin 6) F)+l⁻¹ • matrixC):=by
  rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul]
  ext i j
  simp only [D,join,hn,Matrix.add_apply,Matrix.smul_apply,Matrix.mul_apply,R,smul_eq_mul,div_eq_mul_inv]
  rw [mul_comm l⁻¹];congr 2;apply Finset.sum_congr rfl;intro k _;apply mul_comm
private theorem c2 : (matrixC:Matrix (Fin 6) (Fin 6) F)*matrixC=(2:F) • 1:=by
  ext i j;fin_cases i <;> fin_cases j <;> norm_num [matrixC,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,Fin.ext_iff]
private theorem times (l:F):(1-l⁻¹ • matrixC)*(1+l⁻¹ • matrixC) = (1-2*l⁻¹^2) • (1:Matrix (Fin 6) (Fin 6) F):=by
  rw [sub_mul,one_mul,mul_add,mul_one,Matrix.smul_mul,Matrix.mul_smul,c2,smul_smul,smul_smul]
  module
theorem gram (v:F) (r:Fin 7→F) (ri:Function.Injective r) (hr:∀ i,SepticFanoChart.F v (r i)=0):
    (R r)ᵀ*R r=G v:=by
  ext t u;rw [←SepticFrameGram.gram v r ri hr]
  simp [Matrix.mul_apply,Fin.sum_univ_succ,R,dot7];ring
private theorem cancel {M:Matrix (Fin 6) (Fin 6) F} (c:F) (hc:c≠0) {n:ℕ} (S:Matrix (Fin n) (Fin 6) F)
    (T:Matrix (Fin 6) (Fin n) F) (h:T*S=c • (1:Matrix (Fin 6) (Fin 6) F)) (x:Fin 6→F)
       (hx:S *ᵥ x=0):x=0:=by
  have ht:=congrArg (fun y:Fin n→F=>T *ᵥ y) hx
  change T *ᵥ (S *ᵥ x)=T *ᵥ 0 at ht
  rw [mulVec_mulVec,h,Matrix.smul_mulVec,one_mulVec,mulVec_zero] at ht
  exact (smul_eq_zero.mp ht).resolve_left hc
theorem inject (v l:F) (l0:l≠0) (l2:l^2≠2) (r s:Fin 7→F) (ri:Function.Injective r)
   (hr:∀ i,SepticFanoChart.F v (r i)=0) (cb:Cb v≠0)
   (hn:∀ t i,N (col s t) i=∑j:Fin 6,(matrixC j t:F)*col r j i)
   (x:Fin 6→F) (hx:D l r s *ᵥ x=0):x=0:=by
  rw [RC l r s hn,←mulVec_mulVec] at hx
  have h:(1+l⁻¹ • matrixC) *ᵥ x=0:=by
    apply cancel (M:=1) (Cb v) cb (R r) (inverseNumerator v*(R r)ᵀ) _ _ hx
    rw [Matrix.mul_assoc,gram v r ri hr,inverse_mul,pow_one]
  have hl:1-2*l⁻¹^2≠0:=by
    intro he;apply l2;field_simp [l0] at he;linear_combination he
  exact cancel (M:=1) _ hl _ (1-l⁻¹ • matrixC) (times l) _ h
theorem sum_join (l:F) (r s:Fin 7→F) (t:Fin 6):add7 (join l r s t)=0:=by
  have h (x y:Fin 7→F):add7 (fun i=>x i+y i/l)=add7 x+add7 y/l:=by simp [add7];ring
  unfold join; rw [h,FanoNormPublic.trace,show add7 (col r t)=0 from centered _,show add7 (col s t)=0 from centered _];simp
def vector (l:F) (r s:Fin 7→F) (t:Fin 6):Aug F:=⟨join l r s t,by
  change sumMap _=0
  simpa [sumMap,LinearMap.sum_apply,add7,Fin.sum_univ_succ,add_assoc] using sum_join l r s t⟩
theorem basis (v l:F) (l0:l≠0) (l2:l^2≠2) (r s:Fin 7→F) (ri:Function.Injective r)
   (hr:∀ i,SepticFanoChart.F v (r i)=0) (cb:Cb v≠0)
   (hn:∀ t i,N (col s t) i=∑j:Fin 6,(matrixC j t:F)*col r j i):
   ∃ B:Module.Basis (Fin 6) F (Aug F),∀ t,B t=vector l r s t:=by
  have h:LinearIndependent F (vector l r s):=by
    rw [Fintype.linearIndependent_iff];intro a ha j
    have he:D l r s *ᵥ a=0:=by
      ext i; have eq:=congrArg (fun z:Aug F=>z.val i) ha
      simpa [Matrix.mulVec,dotProduct,D,vector,Submodule.coe_sum,Finset.sum_apply,mul_comm] using eq
    exact congrFun (inject v l l0 l2 r s ri hr cb hn a he) j
  have nn:(sumMap (F:=F))≠0:=by
    intro he;have ee:=LinearMap.congr_fun he (fun _:Fin 7=>(1:F))
    norm_num [sumMap,LinearMap.sum_apply,Fin.sum_univ_succ] at ee
  have dim:=Module.Dual.finrank_ker_add_one_of_ne_zero nn
  have n:Fintype.card (Fin 6)=Module.finrank F (Aug F):=by
    rw [Module.finrank_pi] at dim
    simp only [Fintype.card_fin,Module.finrank_self,mul_one] at dim ⊢;unfold Aug;omega
  exact ⟨basisOfLinearIndependentOfCardEqFinrank h n,fun i=>congrFun (coe_basisOfLinearIndependentOfCardEqFinrank h n) i⟩
end MO430497.SepticPoleBasis
end

-- OddSepticReference
section
namespace MO430497.OddSepticReference
open SepticFanoChart SepticMarkedGram SepticPoleFrame SepticPoleAction FanoNormPublic SteinerPolarMark
variable {E:Type*} [Field E] [CharZero E]
def r (t:E):Fin 7→E:=![-4*t^2 + 4*t + 1,-4*t^2 - 8*t - 3,-2*t - 3,8*t^2 + 4*t - 19,1 - 2*t^2,2*t^2 + 2*t - 5,0]
private theorem neq01 (t:E) (ht:t^3+t^2-2*t-1=0):r t 0≠r t 1:=by
  change (-4*t^2 + 4*t + 1:E)≠-4*t^2 - 8*t - 3;intro eq
  have hh:(9*t^2/28 + 3*t/14 - 5/7:E)*((-4*t^2 + 4*t + 1)-(-4*t^2 - 8*t - 3))=1:=by linear_combination (27/7:E)*ht
  rw [eq,sub_self,mul_zero] at hh;exact zero_ne_one hh
private theorem neq02 (t:E) (ht:t^3+t^2-2*t-1=0):r t 0≠r t 2:=by
  change (-4*t^2 + 4*t + 1:E)≠-2*t - 3;intro eq
  have hh:(-11*t^2/14 - 5*t/14 + 13/7:E)*((-4*t^2 + 4*t + 1)-(-2*t - 3))=1:=by linear_combination (22*t/7 - 45/7:E)*ht
  rw [eq,sub_self,mul_zero] at hh;exact zero_ne_one hh
private theorem neq03 (t:E) (ht:t^3+t^2-2*t-1=0):r t 0≠r t 3:=by
  change (-4*t^2 + 4*t + 1:E)≠8*t^2 + 4*t - 19;intro eq
  have hh:(3*t^2/28 + 9*t/28 + 5/28:E)*((-4*t^2 + 4*t + 1)-(8*t^2 + 4*t - 19))=1:=by linear_combination (-9*t/7 - 18/7:E)*ht
  rw [eq,sub_self,mul_zero] at hh;exact zero_ne_one hh
private theorem neq04 (t:E) (ht:t^3+t^2-2*t-1=0):r t 0≠r t 4:=by
  change (-4*t^2 + 4*t + 1:E)≠1 - 2*t^2;intro eq
  have hh:(2*t^2/7 + 5*t/14 - 5/14:E)*((-4*t^2 + 4*t + 1)-(1 - 2*t^2))=1:=by linear_combination (1 - 4*t/7:E)*ht
  rw [eq,sub_self,mul_zero] at hh;exact zero_ne_one hh
private theorem neq05 (t:E) (ht:t^3+t^2-2*t-1=0):r t 0≠r t 5:=by
  change (-4*t^2 + 4*t + 1:E)≠2*t^2 + 2*t - 5;intro eq
  have hh:(-5*t^2/14 - 4*t/7 + 1/14:E)*((-4*t^2 + 4*t + 1)-(2*t^2 + 2*t - 5))=1:=by linear_combination (15*t/7 + 4/7:E)*ht
  rw [eq,sub_self,mul_zero] at hh;exact zero_ne_one hh
private theorem neq06 (t:E) (ht:t^3+t^2-2*t-1=0):r t 0≠r t 6:=by
  change (-4*t^2 + 4*t + 1:E)≠0;intro eq
  have hh:(-4*t^2/7 - 12*t/7 - 9/7:E)*((-4*t^2 + 4*t + 1)-(0))=1:=by linear_combination (16*t/7 + 16/7:E)*ht
  rw [eq,sub_self,mul_zero] at hh;exact zero_ne_one hh
private theorem neq12 (t:E) (ht:t^3+t^2-2*t-1=0):r t 1≠r t 2:=by
  change (-4*t^2 - 8*t - 3:E)≠-2*t - 3;intro eq
  have hh:(-5*t^2/14 - t/14 + 4/7:E)*((-4*t^2 - 8*t - 3)-(-2*t - 3))=1:=by linear_combination (10*t/7 + 1:E)*ht
  rw [eq,sub_self,mul_zero] at hh;exact zero_ne_one hh
private theorem neq13 (t:E) (ht:t^3+t^2-2*t-1=0):r t 1≠r t 3:=by
  change (-4*t^2 - 8*t - 3:E)≠8*t^2 + 4*t - 19;intro eq
  have hh:(-3*t^2/14 + 3*t/28 + 1/7:E)*((-4*t^2 - 8*t - 3)-(8*t^2 + 4*t - 19))=1:=by linear_combination (18*t/7 - 9/7:E)*ht
  rw [eq,sub_self,mul_zero] at hh;exact zero_ne_one hh
private theorem neq14 (t:E) (ht:t^3+t^2-2*t-1=0):r t 1≠r t 4:=by
  change (-4*t^2 - 8*t - 3:E)≠1 - 2*t^2;intro eq
  have hh:(4*t^2/7 + 3*t/14 - 17/14:E)*((-4*t^2 - 8*t - 3)-(1 - 2*t^2))=1:=by linear_combination (-8*t/7 - 27/7:E)*ht
  rw [eq,sub_self,mul_zero] at hh;exact zero_ne_one hh
private theorem neq15 (t:E) (ht:t^3+t^2-2*t-1=0):r t 1≠r t 5:=by
  change (-4*t^2 - 8*t - 3:E)≠2*t^2 + 2*t - 5;intro eq
  have hh:(5*t^2/14 - 3*t/7 - 1/14:E)*((-4*t^2 - 8*t - 3)-(2*t^2 + 2*t - 5))=1:=by linear_combination (8/7 - 15*t/7:E)*ht
  rw [eq,sub_self,mul_zero] at hh;exact zero_ne_one hh
private theorem neq16 (t:E) (ht:t^3+t^2-2*t-1=0):r t 1≠r t 6:=by
  change (-4*t^2 - 8*t - 3:E)≠0;intro eq
  have hh:(12*t^2/7 + 8*t/7 - 29/7:E)*((-4*t^2 - 8*t - 3)-(0))=1:=by linear_combination (-48*t/7 - 80/7:E)*ht
  rw [eq,sub_self,mul_zero] at hh;exact zero_ne_one hh
private theorem neq23 (t:E) (ht:t^3+t^2-2*t-1=0):r t 2≠r t 3:=by
  change (-2*t - 3:E)≠8*t^2 + 4*t - 19;intro eq
  have hh:(3*t^2/14 - 5*t/14 - 1/7:E)*((-2*t - 3)-(8*t^2 + 4*t - 19))=1:=by linear_combination (23/7 - 12*t/7:E)*ht
  rw [eq,sub_self,mul_zero] at hh;exact zero_ne_one hh
private theorem neq24 (t:E) (ht:t^3+t^2-2*t-1=0):r t 2≠r t 4:=by
  change (-2*t - 3:E)≠1 - 2*t^2;intro eq
  have hh:(t^2/7 - t/14 - 3/7:E)*((-2*t - 3)-(1 - 2*t^2))=1:=by linear_combination (2*t/7 - 5/7:E)*ht
  rw [eq,sub_self,mul_zero] at hh;exact zero_ne_one hh
private theorem neq25 (t:E) (ht:t^3+t^2-2*t-1=0):r t 2≠r t 5:=by
  change (-2*t - 3:E)≠2*t^2 + 2*t - 5;intro eq
  have hh:(-t^2/14 - 3*t/14 + 3/14:E)*((-2*t - 3)-(2*t^2 + 2*t - 5))=1:=by linear_combination (t/7 + 4/7:E)*ht
  rw [eq,sub_self,mul_zero] at hh;exact zero_ne_one hh
private theorem neq26 (t:E) (ht:t^3+t^2-2*t-1=0):r t 2≠r t 6:=by
  change (-2*t - 3:E)≠0;intro eq
  have hh:(4*t^2/7 - 2*t/7 - 5/7:E)*((-2*t - 3)-(0))=1:=by linear_combination (-8/7:E)*ht
  rw [eq,sub_self,mul_zero] at hh;exact zero_ne_one hh
private theorem neq34 (t:E) (ht:t^3+t^2-2*t-1=0):r t 3≠r t 4:=by
  change (8*t^2 + 4*t - 19:E)≠1 - 2*t^2;intro eq
  have hh:(3*t^2/7 + 11*t/14 + 3/14:E)*((8*t^2 + 4*t - 19)-(1 - 2*t^2))=1:=by linear_combination (30*t/7 + 37/7:E)*ht
  rw [eq,sub_self,mul_zero] at hh;exact zero_ne_one hh
private theorem neq35 (t:E) (ht:t^3+t^2-2*t-1=0):r t 3≠r t 5:=by
  change (8*t^2 + 4*t - 19:E)≠2*t^2 + 2*t - 5;intro eq
  have hh:(t^2/14 - 2*t/7 - 3/14:E)*((8*t^2 + 4*t - 19)-(2*t^2 + 2*t - 5))=1:=by linear_combination (3*t/7 - 2:E)*ht
  rw [eq,sub_self,mul_zero] at hh;exact zero_ne_one hh
private theorem neq36 (t:E) (ht:t^3+t^2-2*t-1=0):r t 3≠r t 6:=by
  change (8*t^2 + 4*t - 19:E)≠0;intro eq
  have hh:(-8*t^2/7 + 4*t/7 + 3/7:E)*((8*t^2 + 4*t - 19)-(0))=1:=by linear_combination (64/7 - 64*t/7:E)*ht
  rw [eq,sub_self,mul_zero] at hh;exact zero_ne_one hh
private theorem neq45 (t:E) (ht:t^3+t^2-2*t-1=0):r t 4≠r t 5:=by
  change (1 - 2*t^2:E)≠2*t^2 + 2*t - 5;intro eq
  have hh:(-3*t^2/14 - t/7 + 1/7:E)*((1 - 2*t^2)-(2*t^2 + 2*t - 5))=1:=by linear_combination (6*t/7 + 1/7:E)*ht
  rw [eq,sub_self,mul_zero] at hh;exact zero_ne_one hh
private theorem neq46 (t:E) (ht:t^3+t^2-2*t-1=0):r t 4≠r t 6:=by
  change (1 - 2*t^2:E)≠0;intro eq
  have hh:(-6*t^2/7 - 4*t/7 + 11/7:E)*((1 - 2*t^2)-(0))=1:=by linear_combination (12*t/7 - 4/7:E)*ht
  rw [eq,sub_self,mul_zero] at hh;exact zero_ne_one hh
private theorem neq56 (t:E) (ht:t^3+t^2-2*t-1=0):r t 5≠r t 6:=by
  change (2*t^2 + 2*t - 5:E)≠0;intro eq
  have hh:(2*t^2/7 + 6*t/7 + 1/7:E)*((2*t^2 + 2*t - 5)-(0))=1:=by linear_combination (4*t/7 + 12/7:E)*ht
  rw [eq,sub_self,mul_zero] at hh;exact zero_ne_one hh
theorem inj (t:E) (ht:t^3+t^2-2*t-1=0):Function.Injective (r t):=by
  intro i j he;fin_cases i <;> fin_cases j
  · rfl
  · exact False.elim ((neq01 t ht) he)
  · exact False.elim ((neq02 t ht) he)
  · exact False.elim ((neq03 t ht) he)
  · exact False.elim ((neq04 t ht) he)
  · exact False.elim ((neq05 t ht) he)
  · exact False.elim ((neq06 t ht) he)
  · exact False.elim ((neq01 t ht) he.symm)
  · rfl
  · exact False.elim ((neq12 t ht) he)
  · exact False.elim ((neq13 t ht) he)
  · exact False.elim ((neq14 t ht) he)
  · exact False.elim ((neq15 t ht) he)
  · exact False.elim ((neq16 t ht) he)
  · exact False.elim ((neq02 t ht) he.symm)
  · exact False.elim ((neq12 t ht) he.symm)
  · rfl
  · exact False.elim ((neq23 t ht) he)
  · exact False.elim ((neq24 t ht) he)
  · exact False.elim ((neq25 t ht) he)
  · exact False.elim ((neq26 t ht) he)
  · exact False.elim ((neq03 t ht) he.symm)
  · exact False.elim ((neq13 t ht) he.symm)
  · exact False.elim ((neq23 t ht) he.symm)
  · rfl
  · exact False.elim ((neq34 t ht) he)
  · exact False.elim ((neq35 t ht) he)
  · exact False.elim ((neq36 t ht) he)
  · exact False.elim ((neq04 t ht) he.symm)
  · exact False.elim ((neq14 t ht) he.symm)
  · exact False.elim ((neq24 t ht) he.symm)
  · exact False.elim ((neq34 t ht) he.symm)
  · rfl
  · exact False.elim ((neq45 t ht) he)
  · exact False.elim ((neq46 t ht) he)
  · exact False.elim ((neq05 t ht) he.symm)
  · exact False.elim ((neq15 t ht) he.symm)
  · exact False.elim ((neq25 t ht) he.symm)
  · exact False.elim ((neq35 t ht) he.symm)
  · exact False.elim ((neq45 t ht) he.symm)
  · rfl
  · exact False.elim ((neq56 t ht) he)
  · exact False.elim ((neq06 t ht) he.symm)
  · exact False.elim ((neq16 t ht) he.symm)
  · exact False.elim ((neq26 t ht) he.symm)
  · exact False.elim ((neq36 t ht) he.symm)
  · exact False.elim ((neq46 t ht) he.symm)
  · exact False.elim ((neq56 t ht) he.symm)
  · rfl
private theorem root0 (t:E) (ht:t^3+t^2-2*t-1=0):F 0 (r t 0)=0:=by
  change F 0 (-4*t^2 + 4*t + 1)=0;unfold F P Q;linear_combination (-16384*t^11 + 131072*t^10 - 364544*t^9 + 323584*t^8 + 268288*t^7 - 573440*t^6 + 57344*t^5 + 256000*t^4 - 23040*t^3 - 49152*t^2 - 9728*t - 512:E)*ht
private theorem root1 (t:E) (ht:t^3+t^2-2*t-1=0):F 0 (r t 1)=0:=by
  change F 0 (-4*t^2 - 8*t - 3)=0;unfold F P Q;linear_combination (-16384*t^11 - 212992*t^10 - 1167360*t^9 - 3518464*t^8 - 6354944*t^7 - 6981632*t^6 - 4444160*t^5 - 1341440*t^4 + 26112*t^3 + 122368*t^2 + 25600*t + 1536:E)*ht
private theorem root2 (t:E) (ht:t^3+t^2-2*t-1=0):F 0 (r t 2)=0:=by
  change F 0 (-2*t - 3)=0;unfold F P Q;linear_combination (-128*t^4 + 576*t^3 + 3200*t^2 + 4096*t + 1536:E)*ht
private theorem root3 (t:E) (ht:t^3+t^2-2*t-1=0):F 0 (r t 3)=0:=by
  change F 0 (8*t^2 + 4*t - 19)=0;unfold F P Q;linear_combination (2097152*t^11 + 5242880*t^10 - 17563648*t^9 - 43253760*t^8 + 64749568*t^7 + 138772480*t^6 - 137281536*t^5 - 206471168*t^4 + 168710144*t^3 + 122990592*t^2 - 92730368*t - 5437952:E)*ht
private theorem root4 (t:E) (ht:t^3+t^2-2*t-1=0):F 0 (r t 4)=0:=by
  change F 0 (1 - 2*t^2)=0;unfold F P Q;linear_combination (-128*t^11 + 128*t^10 + 1856*t^9 - 1728*t^8 - 6528*t^7 + 4928*t^6 + 8960*t^5 - 5632*t^4 - 5120*t^3 + 2816*t^2 + 1024*t - 512:E)*ht
private theorem root5 (t:E) (ht:t^3+t^2-2*t-1=0):F 0 (r t 5)=0:=by
  change F 0 (2*t^2 + 2*t - 5)=0;unfold F P Q;linear_combination (128*t^11 + 768*t^10 + 1728*t^9 + 1728*t^8 - 3776*t^7 - 17472*t^6 - 5824*t^5 + 38912*t^4 + 14848*t^3 - 37824*t^2 - 2432*t + 9280:E)*ht
private theorem root6 (t:E) (ht:t^3+t^2-2*t-1=0):F 0 (r t 6)=0:=by
  change F 0 (0)=0;unfold F P Q;linear_combination (0:E)*ht
private theorem inc00 (t:E) (ht:t^3+t^2-2*t-1=0):Inc (r t 0) (r t (row 0 0))=0:=by
  change Inc (-4*t^2 + 4*t + 1:E) (-4*t^2 - 8*t - 3)=0;unfold Inc c0 c1 c2 c3;linear_combination (4096*t^9 + 8192*t^8 - 12288*t^7 - 30720*t^6 - 5120*t^5 + 21504*t^4 + 26112*t^3 + 13568*t^2 + 3072*t + 256:E)*ht
private theorem inc01 (t:E) (ht:t^3+t^2-2*t-1=0):Inc (r t 0) (r t (row 0 1))=0:=by
  change Inc (-4*t^2 + 4*t + 1:E) (8*t^2 + 4*t - 19)=0;unfold Inc c0 c1 c2 c3;linear_combination (-32768*t^9 + 81920*t^8 + 147456*t^7 - 528384*t^6 + 16384*t^5 + 949248*t^4 - 560128*t^3 - 327936*t^2 + 199680*t + 57600:E)*ht
private theorem inc02 (t:E) (ht:t^3+t^2-2*t-1=0):Inc (r t 0) (r t (row 0 2))=0:=by
  change Inc (-4*t^2 + 4*t + 1:E) (2*t^2 + 2*t - 5)=0;unfold Inc c0 c1 c2 c3;linear_combination (-512*t^9 + 512*t^8 + 3840*t^7 - 5632*t^6 - 7552*t^5 + 16256*t^4 - 384*t^3 - 11136*t^2 + 3456*t + 1152:E)*ht
private theorem inc10 (t:E) (ht:t^3+t^2-2*t-1=0):Inc (r t 1) (r t (row 1 0))=0:=by
  change Inc (-4*t^2 - 8*t - 3:E) (-4*t^2 + 4*t + 1)=0;unfold Inc c0 c1 c2 c3;linear_combination (4096*t^9 + 8192*t^8 - 12288*t^7 - 30720*t^6 - 5120*t^5 + 21504*t^4 + 26112*t^3 + 13568*t^2 + 3072*t + 256:E)*ht
private theorem inc11 (t:E) (ht:t^3+t^2-2*t-1=0):Inc (r t 1) (r t (row 1 1))=0:=by
  change Inc (-4*t^2 - 8*t - 3:E) (8*t^2 + 4*t - 19)=0;unfold Inc c0 c1 c2 c3;linear_combination (-32768*t^9 - 212992*t^8 - 393216*t^7 + 208896*t^6 + 1380352*t^5 + 961536*t^4 - 874496*t^3 - 1182464*t^2 - 296448*t - 20224:E)*ht
private theorem inc12 (t:E) (ht:t^3+t^2-2*t-1=0):Inc (r t 1) (r t (row 1 2))=0:=by
  change Inc (-4*t^2 - 8*t - 3:E) (1 - 2*t^2)=0;unfold Inc c0 c1 c2 c3;linear_combination (512*t^9 + 2560*t^8 + 3840*t^7 - 256*t^6 - 6272*t^5 - 6016*t^4 - 512*t^3 + 2560*t^2 + 1536*t + 256:E)*ht
private theorem inc20 (t:E) (ht:t^3+t^2-2*t-1=0):Inc (r t 2) (r t (row 2 0))=0:=by
  change Inc (-2*t - 3:E) (-2*t - 3)=0;unfold Inc c0 c1 c2 c3;linear_combination (64*t^3 + 320*t^2 + 512*t + 256:E)*ht
private theorem inc21 (t:E) (ht:t^3+t^2-2*t-1=0):Inc (r t 2) (r t (row 2 1))=0:=by
  change Inc (-2*t - 3:E) (8*t^2 + 4*t - 19)=0;unfold Inc c0 c1 c2 c3;linear_combination (-4096*t^6 - 14336*t^5 + 41472*t^3 + 24064*t^2 - 29184*t - 20224:E)*ht
private theorem inc22 (t:E) (ht:t^3+t^2-2*t-1=0):Inc (r t 2) (r t (row 2 2))=0:=by
  change Inc (-2*t - 3:E) (0)=0;unfold Inc c0 c1 c2 c3;linear_combination (-8:E)*ht
private theorem inc30 (t:E) (ht:t^3+t^2-2*t-1=0):Inc (r t 3) (r t (row 3 0))=0:=by
  change Inc (8*t^2 + 4*t - 19:E) (-4*t^2 + 4*t + 1)=0;unfold Inc c0 c1 c2 c3;linear_combination (-32768*t^9 + 81920*t^8 + 147456*t^7 - 528384*t^6 + 16384*t^5 + 949248*t^4 - 560128*t^3 - 327936*t^2 + 199680*t + 57600:E)*ht
private theorem inc31 (t:E) (ht:t^3+t^2-2*t-1=0):Inc (r t 3) (r t (row 3 1))=0:=by
  change Inc (8*t^2 + 4*t - 19:E) (-4*t^2 - 8*t - 3)=0;unfold Inc c0 c1 c2 c3;linear_combination (-32768*t^9 - 212992*t^8 - 393216*t^7 + 208896*t^6 + 1380352*t^5 + 961536*t^4 - 874496*t^3 - 1182464*t^2 - 296448*t - 20224:E)*ht
private theorem inc32 (t:E) (ht:t^3+t^2-2*t-1=0):Inc (r t 3) (r t (row 3 2))=0:=by
  change Inc (8*t^2 + 4*t - 19:E) (-2*t - 3)=0;unfold Inc c0 c1 c2 c3;linear_combination (-4096*t^6 - 14336*t^5 + 41472*t^3 + 24064*t^2 - 29184*t - 20224:E)*ht
private theorem inc40 (t:E) (ht:t^3+t^2-2*t-1=0):Inc (r t 4) (r t (row 4 0))=0:=by
  change Inc (1 - 2*t^2:E) (-4*t^2 - 8*t - 3)=0;unfold Inc c0 c1 c2 c3;linear_combination (512*t^9 + 2560*t^8 + 3840*t^7 - 256*t^6 - 6272*t^5 - 6016*t^4 - 512*t^3 + 2560*t^2 + 1536*t + 256:E)*ht
private theorem inc41 (t:E) (ht:t^3+t^2-2*t-1=0):Inc (r t 4) (r t (row 4 1))=0:=by
  change Inc (1 - 2*t^2:E) (1 - 2*t^2)=0;unfold Inc c0 c1 c2 c3;linear_combination (64*t^9 - 64*t^8 - 192*t^7 + 128*t^6 + 128*t^5 - 64*t^4:E)*ht
private theorem inc42 (t:E) (ht:t^3+t^2-2*t-1=0):Inc (r t 4) (r t (row 4 2))=0:=by
  change Inc (1 - 2*t^2:E) (0)=0;unfold Inc c0 c1 c2 c3;linear_combination (-8*t^3 + 8*t^2 + 16*t - 8:E)*ht
private theorem inc50 (t:E) (ht:t^3+t^2-2*t-1=0):Inc (r t 5) (r t (row 5 0))=0:=by
  change Inc (2*t^2 + 2*t - 5:E) (-4*t^2 + 4*t + 1)=0;unfold Inc c0 c1 c2 c3;linear_combination (-512*t^9 + 512*t^8 + 3840*t^7 - 5632*t^6 - 7552*t^5 + 16256*t^4 - 384*t^3 - 11136*t^2 + 3456*t + 1152:E)*ht
private theorem inc51 (t:E) (ht:t^3+t^2-2*t-1=0):Inc (r t 5) (r t (row 5 1))=0:=by
  change Inc (2*t^2 + 2*t - 5:E) (2*t^2 + 2*t - 5)=0;unfold Inc c0 c1 c2 c3;linear_combination (64*t^9 + 320*t^8 - 1856*t^6 - 960*t^5 + 4288*t^4 + 1664*t^3 - 4480*t^2 - 192*t + 1152:E)*ht
private theorem inc52 (t:E) (ht:t^3+t^2-2*t-1=0):Inc (r t 5) (r t (row 5 2))=0:=by
  change Inc (2*t^2 + 2*t - 5:E) (0)=0;unfold Inc c0 c1 c2 c3;linear_combination (8*t^3 + 16*t^2 - 8*t - 8:E)*ht
private theorem inc60 (t:E) (ht:t^3+t^2-2*t-1=0):Inc (r t 6) (r t (row 6 0))=0:=by
  change Inc (0:E) (-2*t - 3)=0;unfold Inc c0 c1 c2 c3;linear_combination (-8:E)*ht
private theorem inc61 (t:E) (ht:t^3+t^2-2*t-1=0):Inc (r t 6) (r t (row 6 1))=0:=by
  change Inc (0:E) (1 - 2*t^2)=0;unfold Inc c0 c1 c2 c3;linear_combination (-8*t^3 + 8*t^2 + 16*t - 8:E)*ht
private theorem inc62 (t:E) (ht:t^3+t^2-2*t-1=0):Inc (r t 6) (r t (row 6 2))=0:=by
  change Inc (0:E) (2*t^2 + 2*t - 5)=0;unfold Inc c0 c1 c2 c3;linear_combination (8*t^3 + 16*t^2 - 8*t - 8:E)*ht
theorem roots (t:E) (ht:t^3+t^2-2*t-1=0) (i:Fin 7):F 0 (r t i)=0:=by
  fin_cases i
  · exact root0 t ht
  · exact root1 t ht
  · exact root2 t ht
  · exact root3 t ht
  · exact root4 t ht
  · exact root5 t ht
  · exact root6 t ht
theorem incid (t:E) (ht:t^3+t^2-2*t-1=0) (i:Fin 7) (j:Fin 3):Inc (r t i) (r t (row i j))=0:=by
  fin_cases i <;> fin_cases j
  · exact inc00 t ht
  · exact inc01 t ht
  · exact inc02 t ht
  · exact inc10 t ht
  · exact inc11 t ht
  · exact inc12 t ht
  · exact inc20 t ht
  · exact inc21 t ht
  · exact inc22 t ht
  · exact inc30 t ht
  · exact inc31 t ht
  · exact inc32 t ht
  · exact inc40 t ht
  · exact inc41 t ht
  · exact inc42 t ht
  · exact inc50 t ht
  · exact inc51 t ht
  · exact inc52 t ht
  · exact inc60 t ht
  · exact inc61 t ht
  · exact inc62 t ht
end MO430497.OddSepticReference
end

-- ReferencePoleBasis
section
namespace MO430497.ReferencePoleBasis
open SepticFanoChart SepticMarkedGram SepticPoleFrame SepticPoleAction FanoNormPublic FanoSpinAug
variable {E:Type*} [Field E] [CharZero E]
private theorem sum_fin (x:V E): add7 x=∑ i,x i:=by simp [Fin.sum_univ_succ,add7];ring
private theorem cn (x:V E):ctr (N x)=N (ctr x):=by ext i; rw [ctr,trace];fin_cases i <;> simp [N,ctr,add7] <;> ring
private theorem expand (a:Fin 6→E) (f:Fin 6→V E) (c:E) (i:Fin 7):
    ctr (fun x=>c+∑j,a j*f j x) i=∑j,a j*ctr (f j) i:=by
  have tr : add7 (fun x=>c+∑j,a j*f j x)=7*c+∑j,a j*add7 (f j):=by
    simp only [sum_fin,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul, Nat.cast_ofNat]
    congr 1
    rw [Finset.sum_comm];simp only [Finset.mul_sum]
  simp only [ctr,tr,mul_sub,Finset.sum_sub_distrib,←mul_div_assoc,←Finset.sum_div]
  ring
private abbrev r:=@OddSepticReference.r
theorem centeredLaw (T:E) (ht:T^3+T^2-2*T-1=0) (t:Fin 6) (i:Fin 7):
   N (col (r T) t) i=∑ j:Fin 6,(matrixC j t:E)*col (r T) j i:=by
  have hh:=law 0 (r T) (r T) (OddSepticReference.inj T ht) (OddSepticReference.roots T ht) (OddSepticReference.incid T ht)
  unfold col;rw [←cn]
  rw [show N (fun j=>poles (r T j) t)=_ from funext fun h=>hh h t]
  exact expand _ (fun j x=>poles (r T x) j) _ _
private theorem rmap (g:E≃+*E) (T:E) (hg:g T=T) (i:Fin 7):g (r T i)=r T i:=by
  fin_cases i <;> simp [r,OddSepticReference.r,hg, map_ofNat]
private theorem gcol (g:E≃+*E) (T:E) (hg:g T=T) (k:Fin 6) (i:Fin 7):g (col (r T) k i)=col (r T) k i:=by
  have he (i:Fin 7):g (poles (r T i) k)=poles (r T i) k:=by fin_cases k <;> simp [poles,pole,rmap g T hg]
  simp [col,ctr,add7,he,show g (7:E)=7 from map_ofNat g 7]
theorem basis (T m δ ℓ:E) (ht:T^3+T^2-2*T-1=0) (hd:δ^2=m^2-2) (hl:ℓ=m+δ)
    (hl':2/ℓ=m-δ) (l0:ℓ≠0) (l2:ℓ^2≠2):
    ∃ Y:Module.Basis (Fin 6) E (Aug E),
      (∀ a b,ℓ*dot7 (Y a) (Y b)=2*SepticSchur.B m 0 a b) ∧
      (∀ (g:E≃+*E),g T=T → ℓ*g ℓ=2 → ∀ a i,N (fun j=>g ((Y a).val j)) i/ℓ=(Y a).val i) ∧
      (∀ (g:E≃+*E),g T=T → g ℓ=ℓ → ∀ a i,g ((Y a).val i)=(Y a).val i):=by
  have ri:=OddSepticReference.inj T ht
  have hh:=OddSepticReference.roots T ht
  have hh':∀ i,F (-0:E) (r T i)=0:=by simpa using hh
  have law:=centeredLaw T ht
  obtain ⟨Y,y⟩:=SepticPoleBasis.basis 0 ℓ l0 l2 (r T) (r T) ri hh (by norm_num [Cb]) law
  refine ⟨Y,?_,?_,?_⟩
  · intro a b;rw [y,y];change ℓ*dot7 (join _ _ _ _) (join _ _ _ _)=_
    rw [SepticFrameGram.joined 0 ℓ l0 (r T) (r T) ri ri hh hh' law law,hl',hl]
    simpa only [zero_mul] using (SepticSchur.actual m δ 0 hd a b)
  · intro g gt gℓ a i;rw [y];exact odd_frame g ℓ gℓ (r T) (r T) (rmap _ _ gt) (rmap _ _ gt) a i
  · intro g gt gℓ a i;rw [y];change g (join _ _ _ _ i)=_
    have hhN:g (N (col (r T) a) i)=N (col (r T) a) i:=by fin_cases i <;> simp [N,gcol g T gt]
    simp [SepticPoleBasis.vector,join,gcol g T gt,hhN,gℓ]
end MO430497.ReferencePoleBasis
end

-- ComparisonPoleFrames
section
namespace MO430497.ComparisonPoleFrames
open FanoSpinAug FanoNormPublic SepticSchur
universe u v
variable {E:Type u} {D:Type v} [Field E] [Field D] [CharZero E] [CharZero D]
variable (φ:E→+*D)
private theorem nmap (x:Fin 7→E) (i:Fin 7):φ (N x i)=N (fun j=>φ (x j)) i:=by fin_cases i <;> simp [N]
private theorem dotmap (x y:Fin 7→E):φ (dot7 x y)=dot7 (fun j=>φ (x j)) (fun j=>φ (y j)):=by simp [dot7]
theorem extendFrame (Y:Module.Basis (Fin 6) E (Aug E)) (m h l:E) (s v:E≃+*E) (S V:D≃+*D)
    (hs:∀ x,S (φ x)=φ (s x)) (hv:∀ x,V (φ x)=φ (v x))
    (gr:∀ a b,l*dot7 (Y a) (Y b)=2*B m h a b)
    (tr:∀ a i,N (fun j=>s ((Y a).val j)) i/l=(Y a).val i ∧ v ((Y a).val i)=(Y a).val (SepticGenerators.A i)):
    ∃ Z:Module.Basis (Fin 6) D (Aug D), (∀ a b,φ l*dot7 (Z a) (Z b)=2*B (φ m) (φ h) a b) ∧
    (∀ a i,N (fun j=>S ((Z a).val j)) i/φ l=(Z a).val i ∧ V ((Z a).val i)=(Z a).val (SepticGenerators.A i)):=by
  obtain ⟨Z,hZ⟩:=AugScalarExtension.basis φ Y
  refine ⟨Z,?_,?_⟩
  · intro a b
    have ha:(Z a).val=(fun i=>φ ((Y a).val i)):=funext (hZ a)
    have hb:(Z b).val=(fun i=>φ ((Y b).val i)):=funext (hZ b)
    rw [ha,hb,←dotmap,←map_mul,gr,map_mul,map_ofNat,SepticFrameNaturality.mB]
  · intro a i
    simp only [hZ,hs,hv]
    exact ⟨by rw [←nmap,←map_div₀,(tr a i).1],congrArg φ (tr a i).2⟩
end MO430497.ComparisonPoleFrames
end

-- SepticKrylov
section
namespace MO430497.SepticKrylov
open Matrix SepticPencil
variable {F:Type*} [Field F] [CharZero F]
private abbrev Mat (F:Type*) := Matrix (Fin 8) (Fin 8) F
def U (m:F):Mat F:=!![0,0,m^2-2,0,35*(212*m-363)*(m^2-2)/372,-35*(151*m-61)*(m^2-2)/93,5862899*(m^2-2)^2/53568,104615*(m^2-2)^2/248;
  0,0,0,m^2-2,35*(46*m-89)*(m^2-2)/744,-35*(43*m-3)*(m^2-2)/186,5145*(m^2-2)^2/1984,4010699*(m^2-2)^2/53568;
  0,0,0,0,35*(11*m-26)*(m^2-2)/93,-140*(15*m+4)*(m^2-2)/93,12005*(m^2-2)^2/744,22295*(m^2-2)^2/186;
  0,0,0,0,35*(24*m-37)*(m^2-2)/744,-35*(13*m-11)*(m^2-2)/186,8575*(m^2-2)^2/2976,39445*(m^2-2)^2/1488;
  1,0,35*(212*m-363)/372,-35*(151*m-61)/93,5862899*(m^2-2)/53568,104615*(m^2-2)/248,1596665*(212*m-363)*(m^2-2)/321408,-1596665*(151*m-61)*(m^2-2)/80352;
  0,1,35*(46*m-89)/744,-35*(43*m-3)/186,5145*(m^2-2)/1984,4010699*(m^2-2)/53568,1596665*(46*m-89)*(m^2-2)/642816,-1596665*(43*m-3)*(m^2-2)/160704;
  0,0,35*(11*m-26)/93,-140*(15*m+4)/93,12005*(m^2-2)/744,22295*(m^2-2)/186,1596665*(11*m-26)*(m^2-2)/80352,-1596665*(15*m+4)*(m^2-2)/20088;
  0,0,35*(24*m-37)/744,-35*(13*m-11)/186,8575*(m^2-2)/2976,39445*(m^2-2)/1488,1596665*(24*m-37)*(m^2-2)/642816,-1596665*(13*m-11)*(m^2-2)/160704]
def N (m:F):Mat F:=!![-49*(197*m+41)*(m^2-2)/2160,-49*(238*m+435)*(m^2-2)/540,49*(29763*m+10049)*(m^2-2)/86400,49*(2815*m+4826)*(m^2-2)/10800,(m^2-2)^2,0,-11873*(m^2-2)^2/3600,-727*(m^2-2)^2/450;
  -49*(156*m-353)*(m^2-2)/8640,49*(197*m+41)*(m^2-2)/2160,49*(19714*m-49477)*(m^2-2)/345600,-49*(2011*m+804)*(m^2-2)/43200,0,(m^2-2)^2,-(m^2-2)^2/16,-1627*(m^2-2)^2/1800;
  -6739*(m^2-2)/270,1172*(m^2-2)/27,723881*(m^2-2)/10800,26083*(m^2-2)/450,0,0,-(2971*m+4473)*(m^2-2)/3150,4*(10415*m+14888)*(m^2-2)/1575;
  293*(m^2-2)/108,-293*(m^2-2)/90,-7967*(m^2-2)/1080,-49121*(m^2-2)/5400,0,0,(1502*m+1469)*(m^2-2)/12600,-(4473*m+5942)*(m^2-2)/1575;
  4*(13*m-11)/245,16*(2*m+15)/245,-(261*m-197)/350,-4*(5*m+22)/175,0,0,372*(m^2-2)/8575,-2976*(m^2-2)/8575;
  (24*m-37)/245,-4*(13*m-11)/245,-(458*m-719)/1400,(17*m-12)/175,0,0,0,-744*(m^2-2)/8575;
  736/1715,-256/343,-9628/8575,-9696/8575,0,0,96*(59*m+117)/420175,-768*(235*m+352)/420175;
  -16/343,96/1715,212/1715,1496/8575,0,0,-24*(58*m+1)/420175,192*(117*m+118)/420175]
set_option maxHeartbeats 6000000 in
theorem basis (m:F): N m * U m = (d m)^2 • (1:Mat F):=by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_succ,U,N,d,Matrix.one_apply] <;> ring
end MO430497.SepticKrylov
end

-- ArithmeticCore
section
namespace MO430497.ArithmeticSide.Resultant
open Polynomial
variable {R : Type*} [CommRing R]
end MO430497.ArithmeticSide.Resultant
namespace MO430497.ArithmeticSide.VandermondeDiscr
open Polynomial Matrix Finset
variable {R : Type*} [CommRing R] [IsDomain R]
end MO430497.ArithmeticSide.VandermondeDiscr
namespace MO430497.ArithmeticSide.Multiplier
variable {R : Type*} [CommRing R]
end MO430497.ArithmeticSide.Multiplier
namespace MO430497.ArithmeticSide.IntegralOctic
open Polynomial
end MO430497.ArithmeticSide.IntegralOctic
namespace MO430497.ArithmeticSide.UniversalSevenChart
def V {R : Type*} [CommRing R] (d h : R) : R :=
  49*d^4 + 98*d^3 + 217*d^2 + 161*d + 282 + 343*h
def remnant {R : Type*} [CommRing R] (d h : R) : R := d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(34034175*d + 272273400) + 1419711300) + 5153746500) + 952956900*h + 15251477850) + 5717741400*h + 36854149500) + 24096195900*h + 77208758550) + 67659939900*h + 138188928780) + 10006047450*h^2 + 160738546500*h + 219484469295) + 40024189800*h^2 + 298722816000*h + 301351654800) + 128649181500*h^2 + 491570175600*h + 370223390250) + 243004009500*h^2 + 645616600020*h + 388110331980) + 46694888100*h^3 + 442920753450*h^2 + 770457931740*h + 364118009355) + 93389776200*h^3 + 521539697700*h^2 + 702361763460*h + 276862835520) + 206791647300*h^3 + 618070342050*h^2 + 597197144880*h + 188121566836) + 153426060900*h^3 + 378725384520*h^2 + 311582912760*h + 85437281520) + 81716054175*h^4 + 268733845800*h^3 + 331370619300*h^2 + 181580194800*h + 37307801282
def B {R : Type*} [CommRing R] (d h : R) : R := 1+7*remnant d h
def S0 {K : Type*} [Field K] (d h : K) : K := 4050*(V d h)^2/(B d h)
def T {K : Type*} [Field K] (d h : K) : K := d*(S0 d h)^2
theorem exact_den {R : Type*} [CommRing R] (d h : R) : let v := V d h
    49*B d h = 2025*v^4+887040*v^2*d-121500*v^2+97285888*d^2+35229600*d+3189375 := by
  dsimp [B, remnant, V]
  ring
theorem residual {F : Type*} [Field F] [CharP F 7] (d h : F) :
    V d h = 2 ∧ B d h = 1 ∧ S0 d h = 2 ∧ T d h = 4*d := by
  have hp : (7:F) = 0 := CharP.cast_eq_zero F 7
  have hv : V d h = 2 := by unfold V; linear_combination (7*d^4+14*d^3+31*d^2+23*d+40+49*h)*hp
  have hb : B d h = 1 := by simp [B,hp]
  have hs : S0 d h = 2 := by rw [S0,hb,hv,div_one]; linear_combination 2314*hp
  exact ⟨hv,hb,hs,by rw [T,hs]; ring⟩
theorem signed_norm {K : Type*} [Field K] [CharZero K] (w d h : K) (hw : w^2 = 7)
    (hb : B d h ≠ 0) (hu : V d h ≠ 0) :
    ∃ Y Z : K, Y^2-30*(2-w)*Z^2 =
        1 - T d h*(60-30*w)*((-2816:K)/15435-7456/108045*w) := by
  let U : K := 1/49
  let v := V d h/49
  let z := (-30*U^2+d*((-7456:K)/108045))/(2*v)
  let A := 60*U^2-v^2-7*z^2+d*((-2816:K)/15435)
  let s := S0 d h
  refine ⟨1+(60-30*w)*s*U,s*(v+z*w),?_⟩
  have hv : v ≠ 0 := div_ne_zero hu (by norm_num)
  have hz : 2*v*z = -30*U^2+d*((-7456:K)/108045) := by dsimp [z]; field_simp
  have hB : B d h = (2025*(V d h)^4+887040*(V d h)^2*d-121500*(V d h)^2+97285888*d^2+35229600*d+3189375)/49 := by
    apply (eq_div_iff (by norm_num)).2
    simpa [mul_comm] using exact_den d h
  have hs : s*A = -2*U := by
    dsimp only [s,S0]
    rw [div_mul_eq_mul_div,div_eq_iff hb,hB]
    dsimp [A,z,v,U]
    field_simp [hu] <;> ring
  have h0 : (60-30*w)*U^2-(v+z*w)^2+d*((-2816:K)/15435-7456/108045*w) = A := by
    dsimp only [A]; linear_combination (-w)*hz -z^2*hw
  change _ = 1-d*s^2*(60-30*w)*_
  linear_combination (60-30*w)*s^2*h0+(60-30*w)*s*hs
end MO430497.ArithmeticSide.UniversalSevenChart
namespace MO430497.ArithmeticSide.ProjectiveQuadratic
open Polynomial IntegralOctic UniversalSevenChart Resultant
variable {R K L E : Type*} [CommRing R] [Field K] [Field L] [Field E] [CharP E 7]
    [Algebra K L]
end MO430497.ArithmeticSide.ProjectiveQuadratic
namespace MO430497.ArithmeticSide.IntegralRoots
open Polynomial
variable {R S L : Type*} [CommRing R] [CommRing S] [CommRing L] [IsDomain L]
  [IsDomain S] [Algebra R S] [Algebra S L] [Algebra R L] [IsScalarTower R S L] [IsIntegralClosure S R L]
theorem split_roots (f : R[X]) (hm : f.Monic) (hf : (f.map (algebraMap R L)).Splits) :
    (f.map (algebraMap R S)).Splits := by
  apply Splits.of_splits_map_of_injective (i := algebraMap S L) (IsIntegralClosure.algebraMap_injective S R L)
  · simpa only [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] using hf
  · intro a ha
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at ha
    have hm' := (mem_roots (hm.map (algebraMap R L)).ne_zero).1 ha
    have hint : IsIntegral R a := ⟨f,hm, by simpa only [IsRoot.def,eval_map,aeval_def] using hm'⟩
    exact IsIntegralClosure.isIntegral_iff (A := S) |>.mp hint
end MO430497.ArithmeticSide.IntegralRoots
namespace MO430497.ArithmeticSide.UnramifiedRoots
open Polynomial
variable {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsDomain S]
  [Group G] [MulSemiringAction G S] [SMulCommClass G R S]
theorem inj_reduction {f : R[X]} (hf : (f.map (algebraMap R S)).Splits) (hm : f.Monic)
    (P : Ideal S) [P.IsPrime] (hs : (f.map (algebraMap R (S ⧸ P))).Separable) :
    Set.InjOn (Ideal.Quotient.mk P) (f.rootSet S) := by
  classical
  let π : S →ₐ[R] S ⧸ P := Ideal.Quotient.mkₐ R P
  have he := hf.image_rootSet_of_map_ne_zero π (hm.map _).ne_zero
  have hsp : (f.map (algebraMap R (S ⧸ P))).Splits := by
    simpa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq R S (S ⧸ P)] using hf.map (Ideal.Quotient.mk P)
  refine Set.injOn_of_ncard_image_eq ?_ (f.rootSet_finite S)
  apply le_antisymm (Set.ncard_image_le)
  change (f.rootSet S).ncard ≤ (π '' f.rootSet S).ncard
  rw [he, rootSet_def f (S ⧸ P), Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (nodup_roots hs)]
  rw [← hsp.natDegree_eq_card_roots, hm.natDegree_map]
  exact f.ncard_rootSet_le S
theorem ramIdx_one [IsDomain R] [Module.Finite R S] [Module.Flat R S] [Finite G]
    [IsGaloisGroup G R S] {f : R[X]}
    (hf : (f.map (algebraMap R S)).Splits) (hm : f.Monic)
    (p : Ideal R) (P : Ideal S) [P.LiesOver p] [p.IsPrime] [P.IsPrime]
    [PerfectField p.ResidueField] (hs : (f.map (algebraMap R (S ⧸ P))).Separable)
    (ha : Function.Injective (MulAction.toPermHom G (f.rootSet S))) :
    P.ramificationIdx R = 1 := by
  classical
  have hinj := inj_reduction hf hm P hs
  have hi : P.inertia G = ⊥ := by
    apply bot_unique
    intro g hg
    apply ha
    rw [map_one]
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change g • (x : S) = (x : S)
    exact hinj (g • x).property x.property ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (hg (x : S)))
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx p P G, ← Ideal.card_inertia_eq_ramificationIdxIn (G := G) p P, hi]
  exact Nat.card_unique
end MO430497.ArithmeticSide.UnramifiedRoots
namespace MO430497.ArithmeticSide.NumberFieldPrime
open Polynomial NumberField
open scoped NumberField
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L]
theorem splitfield_prime (f : (𝓞 K)[X]) (hm : f.Monic)
    [IsSplittingField K L (f.map (algebraMap (𝓞 K) K))]
    (P : Ideal (𝓞 L)) [P.IsPrime] [PerfectField (P.under (𝓞 K)).ResidueField]
    (hs : (f.map (algebraMap (𝓞 K) ((𝓞 L) ⧸ P))).Separable) :
    P.ramificationIdx (𝓞 K) = 1 := by
  classical
  let F := f.map (algebraMap (𝓞 K) K)
  have hsplit : (f.map (algebraMap (𝓞 K) L)).Splits := by
    simpa only [F,Polynomial.map_map, ← IsScalarTower.algebraMap_eq] using IsSplittingField.splits L F
  have hf := MO430497.ArithmeticSide.IntegralRoots.split_roots (S := 𝓞 L) f hm hsplit
  apply MO430497.ArithmeticSide.UnramifiedRoots.ramIdx_one (G := L ≃ₐ[K] L) hf hm (P.under (𝓞 K)) P hs
  intro g h he
  apply AlgEquiv.ext
  intro x
  apply (AlgHom.mem_equalizer g.toAlgHom h.toAlgHom x).mp
  have htop := IsSplittingField.adjoin_rootSet L F
  have hle : Algebra.adjoin K (F.rootSet L : Set L) ≤ g.toAlgHom.equalizer h.toAlgHom := by
    apply Algebra.adjoin_le
    intro a ha
    have haroot := ((hm.map (algebraMap (𝓞 K) K)).mem_rootSet).mp ha
    have hh : aeval a f = 0 := by
      simpa only [F,aeval_map_algebraMap] using haroot
    obtain ⟨b, hb⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 L) (R := 𝓞 K) (B := L)).mp
      (show IsIntegral (𝓞 K) a from ⟨f,hm,hh⟩)
    have hbr : b ∈ f.rootSet (𝓞 L) := by
      apply hm.mem_rootSet.mpr
      apply IsIntegralClosure.algebraMap_injective (𝓞 L) (𝓞 K) L
      rw [map_zero,← aeval_algebraMap_apply,hb]; exact hh
    have heq := congrArg (fun σ : Equiv.Perm (f.rootSet (𝓞 L)) => (σ ⟨b,hbr⟩).val) he
    have heq' := congrArg (algebraMap (𝓞 L) L) heq
    change g a = h a
    rw [← hb]
    exact heq'
  apply hle
  rw [htop]; trivial
end MO430497.ArithmeticSide.NumberFieldPrime
namespace MO430497.ArithmeticSide.GoodReduction
open Polynomial
end MO430497.ArithmeticSide.GoodReduction
namespace MO430497.ArithmeticSide.ScaleSeparable
open Polynomial
end MO430497.ArithmeticSide.ScaleSeparable
namespace MO430497.ArithmeticSide.SevenNF
open Polynomial UniversalSevenChart IntegralOctic GoodReduction NumberField
open scoped NumberField
end MO430497.ArithmeticSide.SevenNF
namespace MO430497.ArithmeticSide.OrderedRoots
open Polynomial
variable {F : Type*} [Field F]
private theorem ordered (s : Multiset F) (n : ℕ) (hn : s.card=n) :
    ∃ r : Fin n → F, (s.map fun x => X-C x).prod = ∏ i, (X-C (r i)) := by
  induction s using Multiset.induction_on generalizing n with
  | empty =>
    simp only [Multiset.card_zero] at hn
    subst n; exact ⟨Fin.elim0, by simp⟩
  | cons a s ih =>
    obtain ⟨r,hr⟩ := ih s.card rfl
    rw [Multiset.card_cons] at hn; subst n
    exact ⟨Fin.cons a r, by simp [Fin.prod_univ_succ,hr]⟩
theorem indexing (f : F[X]) (n : ℕ) (hm : f.Monic) (hs : f.Splits) (hn : f.natDegree=n) :
    ∃ r : Fin n → F, f=∏ i, (X-C (r i)) := by
  obtain ⟨r,hr⟩ := ordered f.roots n (hs.natDegree_eq_card_roots.symm.trans hn)
  exact ⟨r,(hs.eq_prod_roots_of_monic hm).trans hr⟩
end MO430497.ArithmeticSide.OrderedRoots
namespace MO430497.ArithmeticSide.PrimeAboveSeven
open scoped NumberField
open NumberField
variable (K : Type*) [Field K] [NumberField K]
end MO430497.ArithmeticSide.PrimeAboveSeven
namespace MO430497.ArithmeticSide.SplittingFieldConstruction
open Polynomial NumberField UniversalSevenChart IntegralOctic Resultant
open scoped NumberField
noncomputable section
end
end MO430497.ArithmeticSide.SplittingFieldConstruction
namespace MO430497.ArithmeticSide
open Polynomial
theorem splitting_model (K : Type) [Field K] [NumberField K] (f : K[X]) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L), IsGalois K L ∧ IsSplittingField K L f := by
  let L := f.SplittingField
  letI : NumberField L := NumberField.of_module_finite K L
  exact ⟨L,inferInstance,inferInstance,inferInstance,⟨⟩,inferInstance⟩
end MO430497.ArithmeticSide
namespace MO430497.ArithmeticSide.QuadraticFixing
open Polynomial
variable {K L : Type*} [Field K] [Field L] [CharZero L] [Algebra K L]
end MO430497.ArithmeticSide.QuadraticFixing
namespace MO430497.ArithmeticSide.RootLabels
open Polynomial
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
theorem faithful (f : K[X]) [IsSplittingField K L f] :
    Function.Injective (MulAction.toPermHom (L ≃ₐ[K] L) (f.rootSet L)) := by
  intro g h he
  apply AlgEquiv.ext
  intro x
  apply (AlgHom.mem_equalizer g.toAlgHom h.toAlgHom x).mp
  have hle : Algebra.adjoin K (f.rootSet L : Set L) ≤ g.toAlgHom.equalizer h.toAlgHom := by
    apply Algebra.adjoin_le
    intro a ha
    exact congrArg (fun p : Equiv.Perm (f.rootSet L) => (p ⟨a,ha⟩).val) he
  apply hle
  rw [IsSplittingField.adjoin_rootSet]; trivial
theorem representation (f : K[X]) [IsSplittingField K L f] (hm : f.Monic) {n : ℕ} (r : Fin n → L)
    (hr : f.map (algebraMap K L) = ∏ i, (X-C (r i))) (hi : Function.Injective r) :
    ∃ ρ : (L ≃ₐ[K] L) →* Equiv.Perm (Fin n), Function.Injective ρ ∧ ∀ g i, g (r i) = r (ρ g i) := by
  classical
  have hmem (z : L) : z ∈ f.rootSet L ↔ ∃ i, r i=z := by
    rw [hm.mem_rootSet,aeval_def,← eval_map,hr,eval_prod,Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ,true_and,eval_sub,eval_X,eval_C,sub_eq_zero,eq_comm]
  let v : Fin n → f.rootSet L := fun i => ⟨r i,(hmem _).2 ⟨i,rfl⟩⟩
  have hv : Function.Bijective v := ⟨fun i j h => hi (congrArg Subtype.val h),fun a => by
    obtain ⟨i,hr⟩ := (hmem _).1 a.property; exact ⟨i,Subtype.ext hr⟩⟩
  let e := Equiv.ofBijective v hv
  let ρ := e.symm.permCongrHom.toMonoidHom.comp (MulAction.toPermHom (L ≃ₐ[K] L) (f.rootSet L))
  refine ⟨ρ,e.symm.permCongrHom.injective.comp (faithful f),fun g i => ?_⟩
  exact (congrArg Subtype.val (e.apply_symm_apply (g • e i))).symm
end MO430497.ArithmeticSide.RootLabels
namespace MO430497.ArithmeticSide.ArithmeticModel
open Polynomial NumberField
open scoped NumberField
noncomputable section
end
end MO430497.ArithmeticSide.ArithmeticModel
namespace MO430497.ArithmeticSide.ThreePlaces
variable {K : Type*} [Field K] [NumberField K]
private theorem sep (e₀ e₁ e₂ : K →+* ℝ) (h0 : e₀ ≠ e₂) (h1 : e₁ ≠ e₂) :
    ∃ x : K, e₀ x ≠ e₂ x ∧ e₁ x ≠ e₂ x := by
  have hx (e : K →+* ℝ) (h : e ≠ e₂) : ∃ x, e x ≠ e₂ x := by
    by_contra! he
    exact h (RingHom.ext he)
  obtain ⟨u,hu⟩ := hx e₀ h0
  obtain ⟨v,hv⟩ := hx e₁ h1
  by_cases h : e₁ u = e₂ u
  · by_cases h' : e₀ v = e₂ v
    · exact ⟨u+v,by simpa only [map_add,h',ne_eq,add_left_inj] using hu,
        by simpa only [map_add,h,ne_eq,add_right_inj] using hv⟩
    · exact ⟨v,h',hv⟩
  · exact ⟨u,hu,h⟩
theorem separate (e : Fin 3 ≃ (K →+* ℝ)) : ∃ x : K, 0 < e 2 x ∧ ∀ j, j ≠ 2 → e j x < 0 := by
  obtain ⟨t,h₀,h₁⟩ := sep (e 0) (e 1) (e 2) (e.injective.ne (by decide)) (e.injective.ne (by decide))
  let a := e 0 t
  let b := e 1 t
  let c := e 2 t
  let δ := min |a-c| |b-c|
  have hδ : 0 < δ := lt_min (abs_pos.mpr (sub_ne_zero.mpr h₀)) (abs_pos.mpr (sub_ne_zero.mpr h₁))
  obtain ⟨l,hl,hcl⟩ := exists_rat_btwn (show c-δ < c by linarith)
  obtain ⟨u,hcu,hu⟩ := exists_rat_btwn (show c < c+δ by linarith)
  have outside (z : ℝ) (hz : δ ≤ |z-c|) : (z-(l:ℝ))*((u:ℝ)-z) < 0 := by
    rcases le_abs.mp hz with hz|hz
    · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    · exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  refine ⟨(t-(l:K))*((u:K)-t),?_,?_⟩
  · simp only [map_mul,map_sub,map_ratCast]; exact mul_pos (sub_pos.mpr hcl) (sub_pos.mpr hcu)
  · intro j hj
    simp only [map_mul,map_sub,map_ratCast]
    fin_cases j
    · exact outside _ (min_le_left ..)
    · exact outside _ (min_le_right ..)
    · exact (hj rfl).elim
end MO430497.ArithmeticSide.ThreePlaces
namespace MO430497.ArithmeticSide.UniversalSignedPlaces
open scoped NumberField
variable {K : Type*} [Field K] [NumberField K]
theorem adjust {J : Type*} [Fintype J] (e : J → (K →+* ℝ)) (i : J) (x : K)
    (hx : 0 < e i x) (hn : ∀ j, j ≠ i → e j x < 0) :
    ∃ h : 𝓞 K,
      0 < (1119917 : ℝ) + 4873603 * e i (h : K) ∧
      ∀ j, j ≠ i → (1119917 : ℝ) + 4873603 * e j (h : K) < 0 := by
  classical
  obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hb0 : (b : K) ≠ 0 := by
    exact fun h => nonZeroDivisors.ne_zero hb (Subtype.ext h)
  have hb' (j : J) : e j (b : K) ≠ 0 := by simpa using (e j).injective.ne hb0
  have harr (j : J) : e j ((a*b : 𝓞 K) : K) = e j x * (e j (b : K))^2 := by
    change e j ((a : K) * (b : K)) = _
    have h' : (a : K) / (b : K) = x := hab
    rw [← h',map_div₀,map_mul]
    field_simp
  have hi : 0 < e i ((a*b : 𝓞 K) : K) := by rw [harr]; exact mul_pos hx (sq_pos_of_ne_zero (hb' i))
  have hneg (j : J) (hj : j ≠ i) : e j ((a*b : 𝓞 K) : K) < 0 := by
    rw [harr]; exact mul_neg_of_neg_of_pos (hn j hj) (sq_pos_of_ne_zero (hb' j))
  have hthreshold (j : J) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → j ≠ i →
      1119917 + 4873603 * ((n:ℝ) * e j ((a*b : 𝓞 K) : K)) < 0 := by
    by_cases hj : j = i
    · exact ⟨0,fun _ _ h => (h hj).elim⟩
    have hp : 0 < -(4873603 * e j ((a*b : 𝓞 K) : K)) := by linarith [hneg j hj]
    obtain ⟨N,hN⟩ := exists_nat_gt ((1119917:ℝ) / -(4873603*e j ((a*b : 𝓞 K) : K)))
    refine ⟨N,fun n h _ => ?_⟩
    have hlt := (div_lt_iff₀ hp).mp (hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast h))
    linarith
  choose N hN using hthreshold
  let M := Finset.univ.sup N + 1
  refine ⟨(M : 𝓞 K)*(a*b),?_,?_⟩
  · change 0 < (1119917:ℝ)+4873603*e i ((M:K)*((a*b:𝓞 K):K))
    rw [map_mul,map_natCast]; positivity
  · intro j hj
    change (1119917:ℝ)+4873603*e j ((M:K)*((a*b:𝓞 K):K)) < 0
    rw [map_mul,map_natCast]
    apply hN j _ _ hj
    exact (Finset.le_sup (f := N) (Finset.mem_univ j)).trans (Nat.le_succ _)
end MO430497.ArithmeticSide.UniversalSignedPlaces
namespace MO430497.ArithmeticSide.UniversalCRT
open UniversalSevenChart
def d {R : Type*} [CommRing R] (z:R) : R := 1119917+4873603*z
theorem good7 {R : Type*} [CommRing R] (z:R) : IsCoprime (d z) 7 := by
  refine ⟨1,-159988-696229*z,?_⟩
  unfold d
  ring
private theorem map_B {E F : Type*} [CommRing E] [CommRing F] (φ : E →+* F) (a h:E) :
    φ (B a h) = B (φ a) (φ h) := by simp only [B,remnant,map_add,map_mul,map_pow,map_ofNat,map_one,map_sub,map_neg]
private theorem map_V {E F : Type*} [CommRing E] [CommRing F] (φ : E →+* F) (a h:E) :
    φ (V a h) = V (φ a) (φ h) := by simp only [V,map_add,map_mul,map_pow,map_ofNat]
private theorem map_T {E F : Type*} [Field E] [Field F] (φ : E →+* F) (a h:E) :
    φ (T a h) = T (φ a) (φ h) := by simp only [T,S0,map_add,map_mul,map_pow,map_div₀,map_ofNat,map_B,map_V]
section
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
private theorem raw31 : B (11 : ZMod 31) 0 = 6 ∧ V (11:ZMod 31) 0 = 4 ∧ T (11:ZMod 31) 0 = 3 := by decide +kernel
theorem fiber31 {F : Type*} [Field F] [CharP F 31] (z : F) :
    B (d z) 411122 = 6 ∧ V (d z) 411122 = 4 ∧ T (d z) 411122 = 3 := by
  let φ := ZMod.castHom (dvd_refl 31) F
  have hp : (31:F) = 0 := CharP.cast_eq_zero F 31
  have ha : d z = 11 := by unfold d; linear_combination (36126+157213*z)*hp
  have hb : (411122:F) = 0 := by linear_combination 13262*hp
  rw [ha,hb]
  obtain ⟨h₁,h₂,h₃⟩ := raw31
  exact ⟨by simpa only [map_B,map_ofNat,map_zero,map_one] using congrArg φ h₁,
    by simpa only [map_V,map_ofNat,map_zero,map_one] using congrArg φ h₂,
    by simpa only [map_T,map_ofNat,map_zero,map_one] using congrArg φ h₃⟩
end
section
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩
private theorem raw37 : B (1 : ZMod 37) 15 = 18 ∧ V (1:ZMod 37) 15 = 32 ∧ T (1:ZMod 37) 15 = 1 := by decide +kernel
theorem fiber37 {F : Type*} [Field F] [CharP F 37] (z : F) :
    B (d z) 411122 = 18 ∧ V (d z) 411122 = 32 ∧ T (d z) 411122 = 1 := by
  let φ := ZMod.castHom (dvd_refl 37) F
  have hp : (37:F) = 0 := CharP.cast_eq_zero F 37
  have ha : d z = 1 := by unfold d; linear_combination (30268+131719*z)*hp
  have hb : (411122:F) = 15 := by linear_combination 11111*hp
  rw [ha,hb]
  obtain ⟨h₁,h₂,h₃⟩ := raw37
  exact ⟨by simpa only [map_B,map_ofNat,map_zero,map_one] using congrArg φ h₁,
    by simpa only [map_V,map_ofNat,map_zero,map_one] using congrArg φ h₂,
    by simpa only [map_T,map_ofNat,map_zero,map_one] using congrArg φ h₃⟩
end
section
local instance : Fact (Nat.Prime 607) := ⟨by norm_num⟩
end
end MO430497.ArithmeticSide.UniversalCRT
namespace MO430497.ArithmeticSide.MixedData
open NumberField
open scoped NumberField
theorem exists_parameter (K : Type*) [Field K] [NumberField K] (e : Fin 3 ≃ (K →+* ℝ)) :
    ∃ z : 𝓞 K, IsCoprime (UniversalCRT.d z) 7 ∧ 0 < e 2 ((UniversalCRT.d z : 𝓞 K):K) ∧
       ∀ j, j ≠ 2 → e j ((UniversalCRT.d z : 𝓞 K):K) < 0 := by
  obtain ⟨x,hx,hx'⟩ := ThreePlaces.separate e
  obtain ⟨z,h₁,h₂⟩ := UniversalSignedPlaces.adjust e 2 x hx hx'
  refine ⟨z,UniversalCRT.good7 z,?_,?_⟩
  · simpa only [UniversalCRT.d,NumberField.RingOfIntegers.coe_eq_algebraMap,map_add,map_mul,map_ofNat] using h₁
  · intro j hj
    simpa only [UniversalCRT.d,NumberField.RingOfIntegers.coe_eq_algebraMap,map_add,map_mul,map_ofNat] using h₂ j hj
end MO430497.ArithmeticSide.MixedData
namespace MO430497.ArithmeticSide.IntegralLabels
open Polynomial NumberField
open scoped NumberField
variable {K L I : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] [Fintype I]
theorem descend (f : (𝓞 K)[X]) (hm : f.Monic) (r : I → L)
    (hr : f.map (algebraMap (𝓞 K) L) = ∏ i,(X-C (r i))) :
    ∃ a : I → 𝓞 L, (∀ i,(a i : L)=r i) ∧ f.map (algebraMap (𝓞 K) (𝓞 L)) = ∏ i,(X-C (a i)) := by
  classical
  have h0 (i : I) : aeval (r i) f = 0 := by
    rw [aeval_def,← eval_map,hr,eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  have h1 (i : I) := (IsIntegralClosure.isIntegral_iff (A:=𝓞 L) (R:=𝓞 K) (B:=L)).mp
    (show IsIntegral (𝓞 K) (r i) from ⟨f,hm,h0 i⟩)
  choose a ha using h1
  refine ⟨a,ha,?_⟩
  apply Polynomial.map_injective (algebraMap (𝓞 L) L) Subtype.val_injective
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq,hr]
  simp only [Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,ha]
end MO430497.ArithmeticSide.IntegralLabels
end

-- InnerContact
section
namespace MO430497.InnerContact
open IsLocalRing WithZero ArithmeticSide ArithmeticSide.UniversalSevenChart
variable {F:Type*} [Field F] [CharZero F]
private theorem branchConst (w:F) (hw:w^2=7) :
    (60-30*w)*((-2816:F)/15435-7456/108045*w)=(8512+3200*w)/2401 := by
  linear_combination (14912/7203:F)*hw
theorem branchNorm (w d h α:F) (hw:w^2=7) (ht:(8512+3200*w)*α=2401)
    (hb:B d h ≠ 0) (hu:V d h ≠ 0) :
    ∃ Y Z:F, Y^2-30*(2-w)*Z^2 = -(T d h-α)/α :=by
  obtain ⟨Y,Z,eq⟩:=signed_norm w d h hw hb hu
  have ha:α≠0:=by rintro rfl;norm_num at ht
  refine ⟨Y,Z,eq.trans ?_⟩
  rw [mul_assoc,branchConst w hw]
  field_simp
  linear_combination -(T d h)*ht
end MO430497.InnerContact
end

-- BranchCliffordTransport
section
namespace MO430497.BranchCliffordTransport
open ArithmeticSide.UniversalSevenChart
variable {F:Type*} [Field F] [CharZero F]
private abbrev Q (a b:F):=QuaternionAlgebra F a 0 b
def trDet (a c0 c1:F):F:=4*a*(c0^2-a*c1^2)
private theorem change (a c0 c1 u:F) (ha:a≠0):
    trDet a (c0-u*c1) (c1-u*c0/a)=trDet a c0 c1*(1-u^2/a):=by
  unfold trDet;field_simp [ha];ring
end MO430497.BranchCliffordTransport
end

-- FourBlockSimilarity
section
namespace MO430497.FourBlockSimilarity
variable {F:Type*} [Field F] [CharZero F]
private abbrev V (F:Type*) := (F × F) × (F × F)
def norm2 (δ:F) (x:F×F) := x.1^2-δ*x.2^2
def diag (δ a b:F) (x:V F) := a*norm2 δ x.1+b*norm2 δ x.2
def raw (δ a b c:F) (x:V F) := a*norm2 δ x.1+2*b*(x.1.1*x.2.1-δ*x.1.2*x.2.2)+c*norm2 δ x.2
noncomputable def shear (h:F) : V F ≃ₗ[F] V F where
  toFun x:=(x.1+h • x.2,x.2)
  invFun x:=(x.1-h • x.2,x.2)
  left_inv x:=by simp
  right_inv x:=by simp
  map_add' x y:=by simp [smul_add]; abel
  map_smul' t x:=by simp [smul_add,smul_comm h t]
noncomputable def scaleNorm (δ y z:F) (hc:norm2 δ (y,z)≠0): (F×F) ≃ₗ[F] (F×F) where
  toFun x:=(y*x.1+δ*z*x.2,z*x.1+y*x.2)
  invFun x:=((y*x.1-δ*z*x.2)/norm2 δ (y,z),(y*x.2-z*x.1)/norm2 δ (y,z))
  left_inv x:=by ext <;> simp <;> field_simp [hc] <;> unfold norm2 <;> ring
  right_inv x:=by ext <;> simp <;> field_simp [hc] <;> unfold norm2 <;> ring
  map_add' x z:=by ext <;> simp <;> ring
  map_smul' t x:=by ext <;> simp <;> ring
private theorem square (δ y z:F) (hc:norm2 δ (y,z)≠0) (x:F×F):
    norm2 δ (scaleNorm δ y z hc x)=norm2 δ (y,z)*norm2 δ x:= by
  simp [scaleNorm,norm2]; ring
private theorem diag_shear (δ a b c:F) (ha:a≠0) (x:V F):
    diag δ a ((a*c-b^2)/a) (shear (b/a) x)=raw δ a b c x:=by
  dsimp [diag,norm2,raw,shear]
  field_simp; ring
theorem exists_sim (δ a b c a' b' c' y z:F) (ha:a≠0) (ha':a'≠0) (hn:norm2 δ (y,z)≠0)
    (hdet:a'*c'-b'^2=(a*c-b^2)*norm2 δ (y,z)):
    ∃ e:V F ≃ₗ[F] V F, ∀ x,raw δ a' b' c' x=(a'/a)*raw δ a b c (e x):=by
  let u:=y*a/a'
  let v:=z*a/a'
  have hnorm:norm2 δ (u,v)=(a/a')^2*norm2 δ (y,z):=by dsimp [u,v,norm2];ring
  have hnon:norm2 δ (u,v)≠0:=hnorm.trans_ne (mul_ne_zero (pow_ne_zero 2 (div_ne_zero ha ha')) hn)
  let l:V F ≃ₗ[F] V F:=(LinearEquiv.refl F (F×F)).prodCongr (scaleNorm δ u v hnon)
  refine ⟨((shear (b'/a')).trans l).trans (shear (b/a)).symm,?_⟩
  intro x
  rw [←diag_shear δ a' b' c' ha',←diag_shear δ a b c ha]
  simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  generalize shear (b'/a') x=w
  change a'*norm2 δ w.1+((a'*c'-b'^2)/a')*norm2 δ w.2 =
    a'/a*(a*norm2 δ w.1+((a*c-b^2)/a)*norm2 δ (scaleNorm δ u v hnon w.2))
  rw [square,hnorm,hdet];field_simp <;> ring
end MO430497.FourBlockSimilarity
end

-- SepticTraceSimilarity
section
namespace MO430497.SepticTraceSimilarity
open FourBlockSimilarity
open ArithmeticSide.UniversalSevenChart
variable {F:Type*} [Field F] [CharZero F]
private abbrev V (F:Type*) := (F × F) × (F × F)
private theorem pivots (δ a b c:F) (hn:a*c-b^2≠0):
    ∃ A B C:F, A≠0 ∧ A*C-B^2=a*c-b^2 ∧
    ∃ e:V F ≃ₗ[F] V F,∀ x,raw δ A B C (e x)=raw δ a b c x:=by
  by_cases ha:a=0
  · by_cases hc:c=0
    · subst a;subst c
      have hb:b≠0:=by rintro rfl;simp at hn
      refine ⟨2*b,b,0,mul_ne_zero (by norm_num) hb,by ring, (LinearEquiv.prodComm F (F×F) (F×F)).trans ((shear (-1)).trans (LinearEquiv.prodComm F (F×F) (F×F))),?_⟩
      intro x;rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩;simp [raw,norm2,shear];ring
    · refine ⟨c,b,a,hc,by ring,LinearEquiv.prodComm F (F×F) (F×F),?_⟩
      intro x;rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩;simp [raw,norm2];ring
  · exact ⟨a,b,c,ha,rfl,LinearEquiv.refl F _,fun _=>rfl⟩
theorem sim (δ a b c a' b' c' y z:F) (hd:a*c-b^2≠0) (hn:norm2 δ (y,z)≠0)
    (he:a'*c'-b'^2=(a*c-b^2)*norm2 δ (y,z)):
    ∃ v:F, v≠0 ∧ ∃ e:V F ≃ₗ[F] V F, ∀ x,raw δ a' b' c' x=v*raw δ a b c (e x):=by
  obtain ⟨A,B,C,ha,he1,e,hm⟩:=pivots δ a b c hd
  obtain ⟨A',B',C',hb,he2,f,hf⟩:=pivots δ a' b' c' (he.trans_ne (mul_ne_zero hd hn))
  obtain ⟨L,hL⟩:=exists_sim δ A B C A' B' C' y z ha hb hn (he2.trans (he.trans (by rw [he1])))
  refine ⟨A'/A,div_ne_zero hb ha,(f.trans L).trans e.symm,fun x=>?_⟩
  rw [←hf,hL,←hm];simp
def traceForm (δ a c0 c1:F):V F→F :=raw δ (2*c0) (2*a*c1) (2*a*c0)
end MO430497.SepticTraceSimilarity
end

-- BranchMoments
section
namespace MO430497.BranchMoments
open Matrix SepticPencil SepticKrylov
variable {F:Type*} [Field F] [CharZero F]
def kap (w:F):F:=(45619-17150*w)/1728
def kip (w:F):F:=(45619+17150*w)*64/823543
def ev (m w:F):Fin 3→F:=![70560*(620*m*w-859*m-155*w+1261)/961,282240*(465*m*w+402*m+1085*w-457)/961,1128960*(1550*m*w-55*m+2015*w+347)/961]
def od (m w:F):Fin 3→F:=![-725760/31,-2903040/31,11612160/31]
@[simp] private theorem ev2 (m w:F):ev m w 2=1128960*(1550*m*w-55*m+2015*w+347)/961:=rfl
@[simp] private theorem od2 (m w:F):od m w 2=11612160/31:=rfl
def X0 (m w:F) (i:Fin 3):F:=ev m w i*d m*w/30732800
def X1 (m w:F) (i:Fin 3):F:=od m w i*(d m)^2*w/30732800
def branch (m h w:F) (i:Fin 3) (t:Fin 7):F:=2*(d m)^(t.val/2)*(kap w)^((t.val+1)/2)*(if t.val%2=1 then X1 m w i-h*d m*kip w*X0 m w i else X0 m w i-h*X1 m w i)
def moments (m h:F):Matrix (Fin 3) (Fin 7) F:=!![9*(4*m-1)*(m^2-2)/868,-3*(m^2-2)^2*(48*h*m-12*h-245)/3472,-7*(m^2-2)^2*(22320*h*m^2-44640*h-175574*m+117131)/738048,-49*(m^2-2)^3*(150492*h*m-100398*h-1010135)/4428288,-16807*(m^2-2)^3*(848160*h*m^2-1696320*h-6648376*m+4445119)/1275346944,-117649*(m^2-2)^4*(11397216*h*m-7620204*h-76565195)/15304163328,-5764801*(m^2-2)^4*(225007920*h*m^2-450015840*h-1763727518*m+1179239117)/2203799519232;
  9*(3*m+7)*(m^2-2)/217,-3*(m^2-2)^2*(36*h*m+84*h-245)/868,-7*(m^2-2)^2*(22320*h*m^2-44640*h-58443*m-234017)/184512,-49*(m^2-2)^3*(50094*h*m+200586*h-1010135)/1107072,-16807*(m^2-2)^3*(848160*h*m^2-1696320*h-2203257*m-8851633)/318836736,-117649*(m^2-2)^4*(3777012*h*m+15174228*h-76565195)/3826040832,-5764801*(m^2-2)^4*(225007920*h*m^2-450015840*h-584488401*m-2348215919)/550949879808;
  36*(10*m+13)*(m^2-2)/217,-3*(m^2-2)^2*(120*h*m+156*h+245)/217,7*(m^2-2)^2*(22320*h*m^2-44640*h+292460*m+350903)/46128,-49*(m^2-2)^3*(250680*h*m+300774*h+1010135)/276768,16807*(m^2-2)^3*(848160*h*m^2-1696320*h+11054890*m+13258147)/79709184,-117649*(m^2-2)^4*(18951240*h*m+22728252*h+76565195)/956510208,5764801*(m^2-2)^4*(225007920*h*m^2-450015840*h+2932704320*m+3517192721)/137737469952]
private theorem cell00 (m h w:F) (hw:w^2=7):branch m h w 0 0+branch m h (-w) 0 0=moments m h 0 0:=by
  change branch m h w 0 0+branch m h (-w) 0 0=(9*(4*m-1)*(m^2-2)/868)
  simp only [branch,X0,X1,ev2,od2]; norm_num [branch,X0,X1,moments,ev,od,kap,kip,d] <;> linear_combination (9*(4*m-1)*(m^2-2)/6076)*hw
private theorem cell01 (m h w:F) (hw:w^2=7):branch m h w 0 1+branch m h (-w) 0 1=moments m h 0 1:=by
  change branch m h w 0 1+branch m h (-w) 0 1=(-3*(m^2-2)^2*(48*h*m-12*h-245)/3472)
  simp only [branch,X0,X1,ev2,od2]; norm_num [branch,X0,X1,moments,ev,od,kap,kip,d] <;> linear_combination ((m^2-2)^2*(40000*h*m*w^2-3024*h*m-10000*h*w^2+756*h+15435)/510384)*hw
private theorem cell02 (m h w:F) (hw:w^2=7):branch m h w 0 2+branch m h (-w) 0 2=moments m h 0 2:=by
  change branch m h w 0 2+branch m h (-w) 0 2=(-7*(m^2-2)^2*(22320*h*m^2-44640*h-175574*m+117131)/738048)
  simp only [branch,X0,X1,ev2,od2]; norm_num [branch,X0,X1,moments,ev,od,kap,kip,d] <;> linear_combination (-(m^2-2)^2*(22320*h*m^2-44640*h-175574*m+117131)/738048)*hw
private theorem cell03 (m h w:F) (hw:w^2=7):branch m h w 0 3+branch m h (-w) 0 3=moments m h 0 3:=by
  change branch m h w 0 3+branch m h (-w) 0 3=(-49*(m^2-2)^3*(150492*h*m-100398*h-1010135)/4428288)
  simp only [branch,X0,X1,ev2,od2]; norm_num [branch,X0,X1,moments,ev,od,kap,kip,d] <;> linear_combination ((m^2-2)^3*(125410000*h*m*w^2-9480996*h*m-83665000*h*w^2+6325074*h+63638505)/39854592)*hw
private theorem cell04 (m h w:F) (hw:w^2=7):branch m h w 0 4+branch m h (-w) 0 4=moments m h 0 4:=by
  change branch m h w 0 4+branch m h (-w) 0 4=(-16807*(m^2-2)^3*(848160*h*m^2-1696320*h-6648376*m+4445119)/1275346944)
  simp only [branch,X0,X1,ev2,od2]; norm_num [branch,X0,X1,moments,ev,od,kap,kip,d] <;> linear_combination (2401*(m^2-2)^3*(-848160*h*m^2+1696320*h+310000*m*w^2+6648376*m-77500*w^2-4445119)/1275346944)*hw
private theorem cell05 (m h w:F) (hw:w^2=7):branch m h w 0 5+branch m h (-w) 0 5=moments m h 0 5:=by
  change branch m h w 0 5+branch m h (-w) 0 5=(-117649*(m^2-2)^4*(11397216*h*m-7620204*h-76565195)/15304163328)
  simp only [branch,X0,X1,ev2,od2]; norm_num [branch,X0,X1,moments,ev,od,kap,kip,d] <;> linear_combination (343*(m^2-2)^4*(3100000000*h*m*w^4+44549400000*h*m*w^2-5026172256*h*m-775000000*h*w^4-38967600000*h*w^2+3360509964*h+1196212500*w^2+33765250995)/137737469952)*hw
private theorem cell06 (m h w:F) (hw:w^2=7):branch m h w 0 6+branch m h (-w) 0 6=moments m h 0 6:=by
  change branch m h w 0 6+branch m h (-w) 0 6=(-5764801*(m^2-2)^4*(225007920*h*m^2-450015840*h-1763727518*m+1179239117)/2203799519232)
  simp only [branch,X0,X1,ev2,od2]; norm_num [branch,X0,X1,moments,ev,od,kap,kip,d] <;> linear_combination (-117649*(m^2-2)^4*(55800000*h*m^2*w^2+1575055440*h*m^2-111600000*h*w^2-3150110880*h-1016155000*m*w^2-12346092626*m+437132500*w^2+8254673819)/2203799519232)*hw
private theorem cell10 (m h w:F) (hw:w^2=7):branch m h w 1 0+branch m h (-w) 1 0=moments m h 1 0:=by
  change branch m h w 1 0+branch m h (-w) 1 0=(9*(3*m+7)*(m^2-2)/217)
  simp only [branch,X0,X1,ev2,od2]; norm_num [branch,X0,X1,moments,ev,od,kap,kip,d] <;> linear_combination (9*(3*m+7)*(m^2-2)/1519)*hw
private theorem cell11 (m h w:F) (hw:w^2=7):branch m h w 1 1+branch m h (-w) 1 1=moments m h 1 1:=by
  change branch m h w 1 1+branch m h (-w) 1 1=(-3*(m^2-2)^2*(36*h*m+84*h-245)/868)
  simp only [branch,X0,X1,ev2,od2]; norm_num [branch,X0,X1,moments,ev,od,kap,kip,d] <;> linear_combination ((m^2-2)^2*(30000*h*m*w^2-2268*h*m+70000*h*w^2-5292*h+15435)/127596)*hw
private theorem cell12 (m h w:F) (hw:w^2=7):branch m h w 1 2+branch m h (-w) 1 2=moments m h 1 2:=by
  change branch m h w 1 2+branch m h (-w) 1 2=(-7*(m^2-2)^2*(22320*h*m^2-44640*h-58443*m-234017)/184512)
  simp only [branch,X0,X1,ev2,od2]; norm_num [branch,X0,X1,moments,ev,od,kap,kip,d] <;> linear_combination (-(m^2-2)^2*(22320*h*m^2-44640*h-58443*m-234017)/184512)*hw
private theorem cell13 (m h w:F) (hw:w^2=7):branch m h w 1 3+branch m h (-w) 1 3=moments m h 1 3:=by
  change branch m h w 1 3+branch m h (-w) 1 3=(-49*(m^2-2)^3*(50094*h*m+200586*h-1010135)/1107072)
  simp only [branch,X0,X1,ev2,od2]; norm_num [branch,X0,X1,moments,ev,od,kap,kip,d] <;> linear_combination ((m^2-2)^3*(41745000*h*m*w^2-3155922*h*m+167155000*h*w^2-12636918*h+63638505)/9963648)*hw
private theorem cell14 (m h w:F) (hw:w^2=7):branch m h w 1 4+branch m h (-w) 1 4=moments m h 1 4:=by
  change branch m h w 1 4+branch m h (-w) 1 4=(-16807*(m^2-2)^3*(848160*h*m^2-1696320*h-2203257*m-8851633)/318836736)
  simp only [branch,X0,X1,ev2,od2]; norm_num [branch,X0,X1,moments,ev,od,kap,kip,d] <;> linear_combination (2401*(m^2-2)^3*(-848160*h*m^2+1696320*h+232500*m*w^2+2203257*m+542500*w^2+8851633)/318836736)*hw
private theorem cell15 (m h w:F) (hw:w^2=7):branch m h w 1 5+branch m h (-w) 1 5=moments m h 1 5:=by
  change branch m h w 1 5+branch m h (-w) 1 5=(-117649*(m^2-2)^4*(3777012*h*m+15174228*h-76565195)/3826040832)
  simp only [branch,X0,X1,ev2,od2]; norm_num [branch,X0,X1,moments,ev,od,kap,kip,d] <;> linear_combination (343*(m^2-2)^4*(2325000000*h*m*w^4+5581800000*h*m*w^2-1665662292*h*m+5425000000*h*w^4+50131200000*h*w^2-6691834548*h+1196212500*w^2+33765250995)/34434367488)*hw
private theorem cell16 (m h w:F) (hw:w^2=7):branch m h w 1 6+branch m h (-w) 1 6=moments m h 1 6:=by
  change branch m h w 1 6+branch m h (-w) 1 6=(-5764801*(m^2-2)^4*(225007920*h*m^2-450015840*h-584488401*m-2348215919)/550949879808)
  simp only [branch,X0,X1,ev2,od2]; norm_num [branch,X0,X1,moments,ev,od,kap,kip,d] <;> linear_combination (-117649*(m^2-2)^4*(55800000*h*m^2*w^2+1575055440*h*m^2-111600000*h*w^2-3150110880*h-579022500*m*w^2-4091418807*m-1595177500*w^2-16437511433)/550949879808)*hw
private theorem cell20 (m h w:F) (hw:w^2=7):branch m h w 2 0+branch m h (-w) 2 0=moments m h 2 0:=by
  change branch m h w 2 0+branch m h (-w) 2 0=(36*(10*m+13)*(m^2-2)/217)
  simp only [branch,X0,X1,ev2,od2]; norm_num [branch,X0,X1,moments,ev,od,kap,kip,d] <;> linear_combination (36*(10*m+13)*(m^2-2)/1519)*hw
private theorem cell21 (m h w:F) (hw:w^2=7):branch m h w 2 1+branch m h (-w) 2 1=moments m h 2 1:=by
  change branch m h w 2 1+branch m h (-w) 2 1=(-3*(m^2-2)^2*(120*h*m+156*h+245)/217)
  simp only [branch,X0,X1,ev2,od2]; norm_num [branch,X0,X1,moments,ev,od,kap,kip,d] <;> linear_combination ((m^2-2)^2*(100000*h*m*w^2-7560*h*m+130000*h*w^2-9828*h-15435)/31899)*hw
private theorem cell22 (m h w:F) (hw:w^2=7):branch m h w 2 2+branch m h (-w) 2 2=moments m h 2 2:=by
  change branch m h w 2 2+branch m h (-w) 2 2=(7*(m^2-2)^2*(22320*h*m^2-44640*h+292460*m+350903)/46128)
  simp only [branch,X0,X1,ev2,od2]; norm_num [branch,X0,X1,moments,ev,od,kap,kip,d] <;> linear_combination ((m^2-2)^2*(22320*h*m^2-44640*h+292460*m+350903)/46128)*hw
private theorem cell23 (m h w:F) (hw:w^2=7):branch m h w 2 3+branch m h (-w) 2 3=moments m h 2 3:=by
  change branch m h w 2 3+branch m h (-w) 2 3=(-49*(m^2-2)^3*(250680*h*m+300774*h+1010135)/276768)
  simp only [branch,X0,X1,ev2,od2]; norm_num [branch,X0,X1,moments,ev,od,kap,kip,d] <;> linear_combination ((m^2-2)^3*(208900000*h*m*w^2-15792840*h*m+250645000*h*w^2-18948762*h-63638505)/2490912)*hw
private theorem cell24 (m h w:F) (hw:w^2=7):branch m h w 2 4+branch m h (-w) 2 4=moments m h 2 4:=by
  change branch m h w 2 4+branch m h (-w) 2 4=(16807*(m^2-2)^3*(848160*h*m^2-1696320*h+11054890*m+13258147)/79709184)
  simp only [branch,X0,X1,ev2,od2]; norm_num [branch,X0,X1,moments,ev,od,kap,kip,d] <;> linear_combination (2401*(m^2-2)^3*(848160*h*m^2-1696320*h+775000*m*w^2+11054890*m+1007500*w^2+13258147)/79709184)*hw
private theorem cell25 (m h w:F) (hw:w^2=7):branch m h w 2 5+branch m h (-w) 2 5=moments m h 2 5:=by
  change branch m h w 2 5+branch m h (-w) 2 5=(-117649*(m^2-2)^4*(18951240*h*m+22728252*h+76565195)/956510208)
  simp only [branch,X0,X1,ev2,od2]; norm_num [branch,X0,X1,moments,ev,od,kap,kip,d] <;> linear_combination (343*(m^2-2)^4*(7750000000*h*m*w^4+55713000000*h*m*w^2-8357496840*h*m+10075000000*h*w^4+61294800000*h*w^2-10023159132*h-1196212500*w^2-33765250995)/8608591872)*hw
private theorem cell26 (m h w:F) (hw:w^2=7):branch m h w 2 6+branch m h (-w) 2 6=moments m h 2 6:=by
  change branch m h w 2 6+branch m h (-w) 2 6=(5764801*(m^2-2)^4*(225007920*h*m^2-450015840*h+2932704320*m+3517192721)/137737469952)
  simp only [branch,X0,X1,ev2,od2]; norm_num [branch,X0,X1,moments,ev,od,kap,kip,d] <;> linear_combination (117649*(m^2-2)^4*(55800000*h*m^2*w^2+1575055440*h*m^2-111600000*h*w^2-3150110880*h+2174200000*m*w^2+20528930240*m+2753222500*w^2+24620349047)/137737469952)*hw
theorem pair (m h w:F) (hw:w^2=7) (i:Fin 3) (t:Fin 7):branch m h w i t+branch m h (-w) i t=moments m h i t:=by
  fin_cases i <;> fin_cases t
  · exact cell00 m h w hw
  · exact cell01 m h w hw
  · exact cell02 m h w hw
  · exact cell03 m h w hw
  · exact cell04 m h w hw
  · exact cell05 m h w hw
  · exact cell06 m h w hw
  · exact cell10 m h w hw
  · exact cell11 m h w hw
  · exact cell12 m h w hw
  · exact cell13 m h w hw
  · exact cell14 m h w hw
  · exact cell15 m h w hw
  · exact cell16 m h w hw
  · exact cell20 m h w hw
  · exact cell21 m h w hw
  · exact cell22 m h w hw
  · exact cell23 m h w hw
  · exact cell24 m h w hw
  · exact cell25 m h w hw
  · exact cell26 m h w hw
def ht (i j:Fin 8):Fin 7:=⟨i.val/2+j.val/2,by omega⟩
def ch (i j:Fin 8):Fin 3:=⟨i.val%2+j.val%2,by omega⟩
def mat (m h:F):Matrix (Fin 8) (Fin 8) F:=fun i j=>moments m h (ch i j) (ht i j)
end MO430497.BranchMoments
end

-- FastKrylovBase
section
namespace MO430497.BranchKrylov
open Matrix SepticKrylov SepticPencil BranchMoments
variable {F:Type*} [Field F] [CharZero F]
def mid (m h:F):Matrix (Fin 8) (Fin 8) F:=!![-9*h*(4*m-1)*(m^2-2)/868,-9*h*(3*m+7)*(m^2-2)/217,49*(274*m-381)*(m^2-2)/7936,-49*(107*m-167)*(m^2-2)/1984,-49*(m^2-2)^2*(101928*h*m-141732*h-340795)/2952192,49*(m^2-2)^2*(39804*h*m-62124*h+789145)/738048,-2401*(m^2-2)^2*(1001520*h*m^2-2003040*h-15761144*m+21978411)/425115648,-2401*(m^2-2)^2*(2319120*h*m^2-4638240*h+6217267*m-9543877)/106278912;
  -9*h*(3*m+7)*(m^2-2)/217,-36*h*(10*m+13)*(m^2-2)/217,-49*(107*m-167)*(m^2-2)/1984,49*(60*m-47)*(m^2-2)/496,49*(m^2-2)^2*(39804*h*m-62124*h-107555)/738048,-49*(m^2-2)^2*(22320*h*m-17484*h+340795)/184512,2401*(m^2-2)^2*(316080*h*m^2-632160*h-6217267*m+9543877)/106278912,2401*(m^2-2)^2*(1001520*h*m^2-2003040*h+3326610*m-2890657)/26569728;
  9*h*(65*m-24)*(m^2-2)/3472,9*h*(41*m+106)*(m^2-2)/868,-343*(535*m-742)*(m^2-2)/31744,343*(207*m-328)*(m^2-2)/7936,343*(m^2-2)^2*(99510*h*m-138012*h-335615)/5904384,-343*(m^2-2)^2*(25668*h*m-40672*h+514465)/984064,2401*(m^2-2)^2*(13808160*h*m^2-27616320*h-215280275*m+299479964)/1700462592,2401*(m^2-2)^2*(31749840*h*m^2-63499680*h+84199689*m-131080586)/425115648;
  9*h*(8*m+29)*(m^2-2)/434,18*h*(37*m+45)*(m^2-2)/217,343*(16*m-27)*(m^2-2)/3968,-343*(11*m-5)*(m^2-2)/992,-343*(m^2-2)^2*(992*h*m-1674*h-2765)/246016,343*(m^2-2)^2*(2046*h*m-930*h+28735)/184512,-2401*(m^2-2)^2*(341280*h*m^2-682560*h-6574232*m+10512999)/212557824,-2401*(m^2-2)^2*(1182240*h*m^2-2364480*h+3938767*m-2635465)/53139456;
  9*(4*m-1)*(m^2-2)/868,9*(3*m+7)*(m^2-2)/217,-3*(m^2-2)^2*(48*h*m-12*h-245)/3472,-3*(m^2-2)^2*(36*h*m+84*h-245)/868,-7*(m^2-2)^2*(22320*h*m^2-44640*h-175574*m+117131)/738048,-7*(m^2-2)^2*(22320*h*m^2-44640*h-58443*m-234017)/184512,-49*(m^2-2)^3*(150492*h*m-100398*h-1010135)/4428288,-49*(m^2-2)^3*(50094*h*m+200586*h-1010135)/1107072;
  9*(3*m+7)*(m^2-2)/217,36*(10*m+13)*(m^2-2)/217,-3*(m^2-2)^2*(36*h*m+84*h-245)/868,-3*(m^2-2)^2*(120*h*m+156*h+245)/217,-7*(m^2-2)^2*(22320*h*m^2-44640*h-58443*m-234017)/184512,7*(m^2-2)^2*(22320*h*m^2-44640*h+292460*m+350903)/46128,-49*(m^2-2)^3*(50094*h*m+200586*h-1010135)/1107072,-49*(m^2-2)^3*(250680*h*m+300774*h+1010135)/276768;
  -9*(65*m-24)*(m^2-2)/3472,-9*(41*m+106)*(m^2-2)/868,(m^2-2)^2*(585*h*m-216*h-2695)/3472,3*(m^2-2)^2*(492*h*m+1272*h-4165)/3472,7*(m^2-2)^2*(327360*h*m^2-654720*h-2913295*m+2322894)/2952192,7*(m^2-2)^2*(379440*h*m^2-758880*h-590401*m-3503696)/738048,343*(m^2-2)^3*(535095*h*m-426654*h-3174710)/26569728,343*(m^2-2)^3*(72294*h*m+429024*h-2453185)/4428288;
  -9*(8*m+29)*(m^2-2)/434,-18*(37*m+45)*(m^2-2)/217,9*(m^2-2)^2*(16*h*m+58*h-245)/868,2*(m^2-2)^2*(333*h*m+405*h+980)/217,7*(m^2-2)^2*(133920*h*m^2-267840*h-181888*m-1274539)/369024,-7*(m^2-2)^2*(119040*h*m^2-238080*h+1456427*m+1638315)/92256,343*(m^2-2)^3*(3712*h*m+26011*h-144305)/369024,343*(m^2-2)^3*(267507*h*m+300915*h+1154440)/830304]
theorem dotSum (A B:Matrix (Fin 8) (Fin 8) F) (i j:Fin 8):(A*B) i j=
A i 0*B 0 j+(A i 1*B 1 j+(A i 2*B 2 j+(A i 3*B 3 j+(A i 4*B 4 j+(A i 5*B 5 j+(A i 6*B 6 j+(A i 7*B 7 j))))))):=by simp [Matrix.mul_apply,Fin.sum_univ_succ]
end MO430497.BranchKrylov
end

namespace MO430497.RationalCertificate
abbrev E := Lean.Grind.CommRing.Expr
inductive P where
  | lit (k : ℕ)
  | m | h
  | neg (a : P)
  | add (a b : P)
  | sub (a b : P)
  | mul (a b : P)
  | pow (a : P) (k : ℕ)
  | divBySucc (a : P) (k : ℕ)
private def valueNat {F:Type*} [Field F]: ℕ→F
  | 0 => 0
  | 1 => 1
  | k+2 => (k+2:ℕ)
private theorem valueNat_cast {F:Type*} [Field F] (k:ℕ): valueNat (F:=F) k=(k:F) := by
  cases k with
  | zero => simp [valueNat]
  | succ k => cases k <;> simp [valueNat] <;> ring
def P.val {F : Type*} [Field F] (m h : F) : P → F
  | .lit k => valueNat k
  | .m => m
  | .h => h
  | .neg a => -a.val m h
  | .add a b => a.val m h + b.val m h
  | .sub a b => a.val m h - b.val m h
  | .mul a b => a.val m h * b.val m h
  | .pow a k => a.val m h ^ k
  | .divBySucc a k => a.val m h / (k+1:ℕ)
def P.numDen : P → E × ℕ
  | .lit k => (.natCast k,1)
  | .m => (.var 0,1)
  | .h => (.var 1,1)
  | .neg a => (.neg a.numDen.1, a.numDen.2)
  | .add a b =>
    (.add (.mul a.numDen.1 (.natCast b.numDen.2)) (.mul b.numDen.1 (.natCast a.numDen.2)), a.numDen.2*b.numDen.2)
  | .sub a b =>
    (.sub (.mul a.numDen.1 (.natCast b.numDen.2)) (.mul b.numDen.1 (.natCast a.numDen.2)), a.numDen.2*b.numDen.2)
  | .mul a b => (.mul a.numDen.1 b.numDen.1,a.numDen.2*b.numDen.2)
  | .pow a k => (.pow a.numDen.1 k,a.numDen.2^k)
  | .divBySucc a k => (a.numDen.1,a.numDen.2*(k+1))
private theorem P.denPos (p:P): 0<p.numDen.2 := by
  induction p with
  | lit | m | h => exact Nat.zero_lt_one
  | neg _ ih => exact ih
  | add _ _ ih jh | sub _ _ ih jh | mul _ _ ih jh => exact Nat.mul_pos ih jh
  | pow _ _ ih => exact pow_pos ih _
  | divBySucc _ k ih => exact Nat.mul_pos ih (Nat.succ_pos k)
private def vec {F : Type*} (m h : F) : Lean.RArray F := .branch 1 (.leaf m) (.leaf h)
private theorem P.val_spec {F:Type*} [Field F] [CharZero F] (m h:F) (p:P) :
    p.numDen.1.denote (vec m h) = p.val m h*(p.numDen.2:F) := by
  induction p with
  | lit k => change (k:F)=valueNat k*((1:ℕ):F);simp [valueNat_cast]
  | m => change m=m*((1:ℕ):F);simp
  | h => change h=h*((1:ℕ):F);simp
  | neg a ih => change -a.numDen.1.denote _= -(a.val m h)*(a.numDen.2:F);rw [ih,neg_mul]
  | add a b ih jh =>
    change a.numDen.1.denote _ * (b.numDen.2:F) + b.numDen.1.denote _ * (a.numDen.2:F) = (a.val m h + b.val m h)*((a.numDen.2*b.numDen.2:ℕ):F)
    rw [ih,jh,Nat.cast_mul];ring
  | sub a b ih jh =>
    change a.numDen.1.denote _ * (b.numDen.2:F) - b.numDen.1.denote _ * (a.numDen.2:F) = (a.val m h - b.val m h)*((a.numDen.2*b.numDen.2:ℕ):F)
    rw [ih,jh,Nat.cast_mul];ring
  | mul a b ih jh =>
    change a.numDen.1.denote _ * b.numDen.1.denote _ = (a.val m h * b.val m h)*((a.numDen.2*b.numDen.2:ℕ):F)
    rw [ih,jh,Nat.cast_mul];ring
  | pow a k ih =>
    change a.numDen.1.denote _ ^ k = a.val m h ^ k * ((a.numDen.2^k:ℕ):F)
    rw [ih,Nat.cast_pow,mul_pow]
  | divBySucc a k ih =>
    change a.numDen.1.denote _ = a.val m h / ((k+1:ℕ):F) * ((a.numDen.2*(k+1):ℕ):F)
    rw [ih,Nat.cast_mul];have hn:((k+1:ℕ):F)≠0:=by exact_mod_cast (Nat.succ_ne_zero k)
    field_simp

def P.same (a b:P) : Bool :=
  ((Lean.Grind.CommRing.Expr.mul a.numDen.1 (.natCast b.numDen.2)).toPoly == (Lean.Grind.CommRing.Expr.mul b.numDen.1 (.natCast a.numDen.2)).toPoly)
theorem P.equal_of_same {F:Type*} [Field F] [CharZero F] (m h:F) (a b:P) (hc:a.same b) : a.val m h=b.val m h := by
  have eq:=Lean.Grind.CommRing.Expr.eq_of_toPoly_eq (vec m h) (.mul a.numDen.1 (.natCast b.numDen.2)) (.mul b.numDen.1 (.natCast a.numDen.2)) hc
  change a.numDen.1.denote _ * (b.numDen.2:F) = b.numDen.1.denote _ * (a.numDen.2:F) at eq
  rw [a.val_spec,b.val_spec] at eq
  exact (mul_right_cancel₀ (b:=(a.numDen.2:F)*(b.numDen.2:F)) (by exact mul_ne_zero (by exact_mod_cast (Nat.ne_of_gt a.denPos)) (by exact_mod_cast (Nat.ne_of_gt b.denPos)))) (by linear_combination eq)
end MO430497.RationalCertificate

-- FastKrylovJoin
section
namespace MO430497.BranchKrylov
open Matrix RationalCertificate SepticKrylov SepticPencil BranchMoments
variable {F:Type*} [Field F] [CharZero F]
local instance (n:ℕ) : OfNat P n := ⟨.lit n⟩
local instance : Neg P := ⟨P.neg⟩
local instance : Add P := ⟨P.add⟩
local instance : Sub P := ⟨P.sub⟩
local instance : Mul P := ⟨P.mul⟩
local instance : HPow P ℕ P := ⟨P.pow⟩
local instance : HDiv P ℕ P := ⟨fun a n => match n with | 0 => .lit 0 | k+1 => .divBySucc a k⟩
set_option maxHeartbeats 1600000 in
private def c0 (m h:P) : ℕ→P
  | 0 => 0
  | 1 => 1
  | 2 => ((49*(274*m-381)/7936)+h*(105*(m^2-2)/496))
  | 3 => ((-49*(107*m-167)/1984)+h*(105*(m^2-2)/124))
  | 4 => ((-343*(535*m-742)/31744)+h*(-385*(m^2-2)/496))
  | 5 => ((343*(16*m-27)/3968)+h*(-315*(m^2-2)/124))
  | 6 => ((0)+h*(-9*(4*m-1)*(m^2-2)/868))
  | 7 => ((0)+h*(-9*(3*m+7)*(m^2-2)/217))
  | 8 => ((0)+h*(9*(65*m-24)*(m^2-2)/3472))
  | 9 => ((0)+h*(9*(8*m+29)*(m^2-2)/434))
  | 10 => ((49*(60*m-47)/496)+h*(-105*(m^2-2)/31))
  | 11 => ((343*(207*m-328)/7936)+h*(-1785*(m^2-2)/496))
  | 12 => ((-343*(11*m-5)/992)+h*(280*(m^2-2)/31))
  | 13 => ((0)+h*(-36*(10*m+13)*(m^2-2)/217))
  | 14 => ((0)+h*(9*(41*m+106)*(m^2-2)/868))
  | 15 => ((0)+h*(18*(37*m+45)*(m^2-2)/217))
  | 16 => ((343*(7338*m-10147)/126976)+h*(23205*(m^2-2)/7936))
  | 17 => ((-343*(115*m-196)/7936)+h*(2205*(m^2-2)/248))
  | 18 => ((0)+h*(-3*(3068*m-1387)*(m^2-2)/13888))
  | 19 => ((0)+h*(-3*(195*m+641)*(m^2-2)/868))
  | 20 => ((343*(26*m-9)/1984)+h*(-1155*(m^2-2)/124))
  | 21 => ((0)+h*(-3*(296*m+391)*(m^2-2)/217))
  | 22 => ((9*(4*m-1)*(m^2-2)/868)+h*(0))
  | 23 => ((9*(3*m+7)*(m^2-2)/217)+h*(0))
  | _ => .lit 0
set_option maxHeartbeats 1600000 in
private def c1 (m h:P) : ℕ→P
  | 0 => ((-9*(65*m-24)*(m^2-2)/3472)+h*(0))
  | 1 => ((-9*(8*m+29)*(m^2-2)/434)+h*(0))
  | 2 => ((36*(10*m+13)*(m^2-2)/217)+h*(0))
  | 3 => ((-9*(41*m+106)*(m^2-2)/868)+h*(0))
  | 4 => ((-18*(37*m+45)*(m^2-2)/217)+h*(0))
  | 5 => ((3*(3068*m-1387)*(m^2-2)/13888)+h*(0))
  | 6 => ((3*(195*m+641)*(m^2-2)/868)+h*(0))
  | 7 => ((3*(296*m+391)*(m^2-2)/217)+h*(0))
  | 8 => m^2-2
  | 9 => 35*(212*m-363)*(m^2-2)/372
  | 10 => -35*(151*m-61)*(m^2-2)/93
  | 11 => 5862899*(m^2-2)^2/53568
  | 12 => 104615*(m^2-2)^2/248
  | 13 => 35*(46*m-89)*(m^2-2)/744
  | 14 => -35*(43*m-3)*(m^2-2)/186
  | 15 => 5145*(m^2-2)^2/1984
  | 16 => 4010699*(m^2-2)^2/53568
  | 17 => 35*(11*m-26)*(m^2-2)/93
  | 18 => -140*(15*m+4)*(m^2-2)/93
  | 19 => 12005*(m^2-2)^2/744
  | 20 => 22295*(m^2-2)^2/186
  | 21 => 35*(24*m-37)*(m^2-2)/744
  | 22 => -35*(13*m-11)*(m^2-2)/186
  | 23 => 8575*(m^2-2)^2/2976
  | _ => .lit 0
set_option maxHeartbeats 1600000 in
private def c2 (m h:P) : ℕ→P
  | 0 => 39445*(m^2-2)^2/1488
  | 1 => 35*(212*m-363)/372
  | 2 => -35*(151*m-61)/93
  | 3 => 5862899*(m^2-2)/53568
  | 4 => 104615*(m^2-2)/248
  | 5 => 1596665*(212*m-363)*(m^2-2)/321408
  | 6 => -1596665*(151*m-61)*(m^2-2)/80352
  | 7 => 35*(46*m-89)/744
  | 8 => -35*(43*m-3)/186
  | 9 => 5145*(m^2-2)/1984
  | 10 => 4010699*(m^2-2)/53568
  | 11 => 1596665*(46*m-89)*(m^2-2)/642816
  | 12 => -1596665*(43*m-3)*(m^2-2)/160704
  | 13 => 35*(11*m-26)/93
  | 14 => -140*(15*m+4)/93
  | 15 => 12005*(m^2-2)/744
  | 16 => 22295*(m^2-2)/186
  | 17 => 1596665*(11*m-26)*(m^2-2)/80352
  | 18 => -1596665*(15*m+4)*(m^2-2)/20088
  | 19 => 35*(24*m-37)/744
  | 20 => -35*(13*m-11)/186
  | 21 => 8575*(m^2-2)/2976
  | 22 => 39445*(m^2-2)/1488
  | 23 => 1596665*(24*m-37)*(m^2-2)/642816
  | _ => .lit 0
set_option maxHeartbeats 1600000 in
private def c3 (m h:P) : ℕ→P
  | 0 => -1596665*(13*m-11)*(m^2-2)/160704
  | 1 => -9*h*(4*m-1)*(m^2-2)/868
  | 2 => -9*h*(3*m+7)*(m^2-2)/217
  | 3 => 49*(274*m-381)*(m^2-2)/7936
  | 4 => -49*(107*m-167)*(m^2-2)/1984
  | 5 => -49*(m^2-2)^2*(101928*h*m-141732*h-340795)/2952192
  | 6 => 49*(m^2-2)^2*(39804*h*m-62124*h+789145)/738048
  | 7 => -2401*(m^2-2)^2*(1001520*h*m^2-2003040*h-15761144*m+21978411)/425115648
  | 8 => -2401*(m^2-2)^2*(2319120*h*m^2-4638240*h+6217267*m-9543877)/106278912
  | 9 => -36*h*(10*m+13)*(m^2-2)/217
  | 10 => 49*(60*m-47)*(m^2-2)/496
  | 11 => 49*(m^2-2)^2*(39804*h*m-62124*h-107555)/738048
  | 12 => -49*(m^2-2)^2*(22320*h*m-17484*h+340795)/184512
  | 13 => 2401*(m^2-2)^2*(316080*h*m^2-632160*h-6217267*m+9543877)/106278912
  | 14 => 2401*(m^2-2)^2*(1001520*h*m^2-2003040*h+3326610*m-2890657)/26569728
  | 15 => 9*h*(65*m-24)*(m^2-2)/3472
  | 16 => 9*h*(41*m+106)*(m^2-2)/868
  | 17 => -343*(535*m-742)*(m^2-2)/31744
  | 18 => 343*(207*m-328)*(m^2-2)/7936
  | 19 => 343*(m^2-2)^2*(99510*h*m-138012*h-335615)/5904384
  | 20 => -343*(m^2-2)^2*(25668*h*m-40672*h+514465)/984064
  | 21 => 2401*(m^2-2)^2*(13808160*h*m^2-27616320*h-215280275*m+299479964)/1700462592
  | 22 => 2401*(m^2-2)^2*(31749840*h*m^2-63499680*h+84199689*m-131080586)/425115648
  | 23 => 9*h*(8*m+29)*(m^2-2)/434
  | _ => .lit 0
set_option maxHeartbeats 1600000 in
private def c4 (m h:P) : ℕ→P
  | 0 => 18*h*(37*m+45)*(m^2-2)/217
  | 1 => 343*(16*m-27)*(m^2-2)/3968
  | 2 => -343*(11*m-5)*(m^2-2)/992
  | 3 => -343*(m^2-2)^2*(992*h*m-1674*h-2765)/246016
  | 4 => 343*(m^2-2)^2*(2046*h*m-930*h+28735)/184512
  | 5 => -2401*(m^2-2)^2*(341280*h*m^2-682560*h-6574232*m+10512999)/212557824
  | 6 => -2401*(m^2-2)^2*(1182240*h*m^2-2364480*h+3938767*m-2635465)/53139456
  | 7 => 9*(4*m-1)*(m^2-2)/868
  | 8 => 9*(3*m+7)*(m^2-2)/217
  | 9 => -3*(m^2-2)^2*(48*h*m-12*h-245)/3472
  | 10 => -3*(m^2-2)^2*(36*h*m+84*h-245)/868
  | 11 => -7*(m^2-2)^2*(22320*h*m^2-44640*h-175574*m+117131)/738048
  | 12 => -7*(m^2-2)^2*(22320*h*m^2-44640*h-58443*m-234017)/184512
  | 13 => -49*(m^2-2)^3*(150492*h*m-100398*h-1010135)/4428288
  | 14 => -49*(m^2-2)^3*(50094*h*m+200586*h-1010135)/1107072
  | 15 => 36*(10*m+13)*(m^2-2)/217
  | 16 => -3*(m^2-2)^2*(120*h*m+156*h+245)/217
  | 17 => 7*(m^2-2)^2*(22320*h*m^2-44640*h+292460*m+350903)/46128
  | 18 => -49*(m^2-2)^3*(250680*h*m+300774*h+1010135)/276768
  | 19 => -9*(65*m-24)*(m^2-2)/3472
  | 20 => -9*(41*m+106)*(m^2-2)/868
  | 21 => (m^2-2)^2*(585*h*m-216*h-2695)/3472
  | 22 => 3*(m^2-2)^2*(492*h*m+1272*h-4165)/3472
  | 23 => 7*(m^2-2)^2*(327360*h*m^2-654720*h-2913295*m+2322894)/2952192
  | _ => .lit 0
set_option maxHeartbeats 1600000 in
private def c5 (m h:P) : ℕ→P
  | 0 => 7*(m^2-2)^2*(379440*h*m^2-758880*h-590401*m-3503696)/738048
  | 1 => 343*(m^2-2)^3*(535095*h*m-426654*h-3174710)/26569728
  | 2 => 343*(m^2-2)^3*(72294*h*m+429024*h-2453185)/4428288
  | 3 => -9*(8*m+29)*(m^2-2)/434
  | 4 => -18*(37*m+45)*(m^2-2)/217
  | 5 => 9*(m^2-2)^2*(16*h*m+58*h-245)/868
  | 6 => 2*(m^2-2)^2*(333*h*m+405*h+980)/217
  | 7 => 7*(m^2-2)^2*(133920*h*m^2-267840*h-181888*m-1274539)/369024
  | 8 => -7*(m^2-2)^2*(119040*h*m^2-238080*h+1456427*m+1638315)/92256
  | 9 => 343*(m^2-2)^3*(3712*h*m+26011*h-144305)/369024
  | 10 => 343*(m^2-2)^3*(267507*h*m+300915*h+1154440)/830304
  | 11 => -16807*(m^2-2)^3*(848160*h*m^2-1696320*h-6648376*m+4445119)/1275346944
  | 12 => -16807*(m^2-2)^3*(848160*h*m^2-1696320*h-2203257*m-8851633)/318836736
  | 13 => 16807*(m^2-2)^3*(848160*h*m^2-1696320*h+11054890*m+13258147)/79709184
  | 14 => -117649*(m^2-2)^4*(11397216*h*m-7620204*h-76565195)/15304163328
  | 15 => -117649*(m^2-2)^4*(3777012*h*m+15174228*h-76565195)/3826040832
  | 16 => -117649*(m^2-2)^4*(18951240*h*m+22728252*h+76565195)/956510208
  | 17 => -5764801*(m^2-2)^4*(225007920*h*m^2-450015840*h-1763727518*m+1179239117)/2203799519232
  | 18 => -5764801*(m^2-2)^4*(225007920*h*m^2-450015840*h-584488401*m-2348215919)/550949879808
  | 19 => 5764801*(m^2-2)^4*(225007920*h*m^2-450015840*h+2932704320*m+3517192721)/137737469952
  | _ => .lit 0
private def cEntry (n:ℕ):P := if n<24 then c0 .m .h (n-0) else if n<48 then c1 .m .h (n-24) else if n<72 then c2 .m .h (n-48) else if n<96 then c3 .m .h (n-72) else if n<120 then c4 .m .h (n-96) else c5 .m .h (n-120)
private def mEnt0 : Matrix (Fin 8) (Fin 8) ℕ := !![2,3,4,5,6,7,8,9;
    3,10,11,12,7,13,14,15;
    4,11,16,17,8,14,18,19;
    5,12,17,20,9,15,19,21;
    6,7,8,9,22,23,24,25;
    7,13,14,15,23,26,27,28;
    8,14,18,19,24,27,29,30;
    9,15,19,21,25,28,30,31]
private def mEnt1 : Matrix (Fin 8) (Fin 8) ℕ := !![0,0,32,0,33,34,35,36;
    0,0,0,32,37,38,39,40;
    0,0,0,0,41,42,43,44;
    0,0,0,0,45,46,47,48;
    1,0,49,50,51,52,53,54;
    0,1,55,56,57,58,59,60;
    0,0,61,62,63,64,65,66;
    0,0,67,68,69,70,71,72]
private def mEnt2 : Matrix (Fin 8) (Fin 8) ℕ := !![73,74,75,76,77,78,79,80;
    74,81,76,82,83,84,85,86;
    87,88,89,90,91,92,93,94;
    95,96,97,98,99,100,101,102;
    103,104,105,106,107,108,109,110;
    104,111,106,112,108,113,110,114;
    115,116,117,118,119,120,121,122;
    123,124,125,126,127,128,129,130]
private def mEnt3 : Matrix (Fin 8) (Fin 8) ℕ := !![0,0,0,0,1,0,0,0;
    0,0,0,0,0,1,0,0;
    32,0,0,0,49,55,61,67;
    0,32,0,0,50,56,62,68;
    33,37,41,45,51,57,63,69;
    34,38,42,46,52,58,64,70;
    35,39,43,47,53,59,65,71;
    36,40,44,48,54,60,66,72]
private def mEnt4 : Matrix (Fin 8) (Fin 8) ℕ := !![103,104,105,106,107,108,109,110;
    104,111,106,112,108,113,110,114;
    105,106,107,108,109,110,131,132;
    106,112,108,113,110,114,132,133;
    107,108,109,110,131,132,134,135;
    108,113,110,114,132,133,135,136;
    109,110,131,132,134,135,137,138;
    110,114,132,133,135,136,138,139]
private def productEntry (X Y: Matrix (Fin 8) (Fin 8) ℕ) (i j:Fin 8):P :=
  (.add (.mul (cEntry (X i 0)) (cEntry (Y 0 j))) (.add (.mul (cEntry (X i 1)) (cEntry (Y 1 j))) (.add (.mul (cEntry (X i 2)) (cEntry (Y 2 j))) (.add (.mul (cEntry (X i 3)) (cEntry (Y 3 j))) (.add (.mul (cEntry (X i 4)) (cEntry (Y 4 j))) (.add (.mul (cEntry (X i 5)) (cEntry (Y 5 j))) (.add (.mul (cEntry (X i 6)) (cEntry (Y 6 j))) (.mul (cEntry (X i 7)) (cEntry (Y 7 j))))))))))
set_option maxHeartbeats 1500000 in
private theorem mEnt0_eq (m h:F) (i j:Fin 8):((L0 m+h • L m)) i j =(cEntry (mEnt0 i j)).val m h:=by
  fin_cases i <;> (fin_cases j <;> rfl)
set_option maxHeartbeats 1500000 in
private theorem mEnt1_eq (m h:F) (i j:Fin 8):(U m) i j =(cEntry (mEnt1 i j)).val m h:=by
  fin_cases i <;> (fin_cases j <;> rfl)
set_option maxHeartbeats 1500000 in
private theorem mEnt2_eq (m h:F) (i j:Fin 8):(mid m h) i j =(cEntry (mEnt2 i j)).val m h:=by
  fin_cases i <;> (fin_cases j <;> rfl)
set_option maxRecDepth 42000 in
private theorem eq_prodA : ∀ i j, (productEntry mEnt0 mEnt1 i j).same (cEntry (mEnt2 i j)) := by decide +kernel
theorem prodA (m h:F):(L0 m+h • L m)*U m=mid m h:=by
  ext i j
  rw [dotSum]; simp only [mEnt0_eq m h,mEnt1_eq m h,mEnt2_eq m h]
  exact P.equal_of_same m h _ _ (eq_prodA i j)
set_option maxHeartbeats 1500000 in
private theorem mEnt3_eq (m h:F) (i j:Fin 8):((U m)ᵀ) i j =(cEntry (mEnt3 i j)).val m h:=by
  fin_cases i <;> (fin_cases j <;> rfl)
set_option maxHeartbeats 1500000 in
private theorem mEnt4_eq (m h:F) (i j:Fin 8):(mat m h) i j =(cEntry (mEnt4 i j)).val m h:=by
  fin_cases i <;> (fin_cases j <;> rfl)
set_option maxRecDepth 42000 in
private theorem eq_prodB : ∀ i j, (productEntry mEnt3 mEnt2 i j).same (cEntry (mEnt4 i j)) := by decide +kernel
theorem prodB (m h:F):(U m)ᵀ*mid m h=mat m h:=by
  ext i j
  rw [dotSum]; simp only [mEnt3_eq m h,mEnt2_eq m h,mEnt4_eq m h]
  exact P.equal_of_same m h _ _ (eq_prodB i j)
theorem actual (m h:F):(U m)ᵀ*(L0 m+h • L m)*U m=mat m h:=by rw [Matrix.mul_assoc,prodA,prodB]
end MO430497.BranchKrylov
end

-- BinaryDiscriminant
section
namespace MO430497.BinaryDiscriminant
variable {F:Type*} [Field F] [CharZero F]
def bin (a b c:F) (X:F×F):F:=a*X.1^2+2*b*X.1*X.2+c*X.2^2
def norm (δ:F) (X:F×F):F:=X.1^2-δ*X.2^2
private noncomputable def iso (t u:F) (hu:u≠0):(F×F)≃ₗ[F](F×F) where
  toFun X:=(X.1+t*X.2,u*X.2)
  invFun X:=(X.1-t*(X.2/u),X.2/u)
  map_add' x y:=by ext <;> simp <;> ring
  map_smul' a x:=by ext <;> simp <;> ring
  left_inv x:=by ext <;> dsimp <;> field_simp [hu] <;> ring
  right_inv x:=by ext <;> dsimp <;> field_simp [hu] <;> ring
private theorem easy (a b c δ v:F) (ha:a≠0) (hv:v≠0) (hd:b^2-a*c=δ*v^2):
  ∃ T:(F×F)≃ₗ[F](F×F),∀ X,bin a b c X=a*norm δ (T X):=by
  refine ⟨iso (b/a) (v/a) (div_ne_zero hv ha),?_⟩
  intro X;dsimp [iso,norm,bin];field_simp [ha];linear_combination -(X.2^2)*hd
theorem normal (a b c δ v:F) (hv:v≠0) (hδ:δ≠0) (hd:b^2-a*c=δ*v^2):
  ∃ A:F,A≠0 ∧ ∃ T:(F×F)≃ₗ[F](F×F),∀ X,bin a b c X=A*norm δ (T X):=by
  by_cases ha:a=0
  · by_cases hc:c=0
    · subst a;subst c
      have hb:b≠0:=by rintro rfl;apply (mul_ne_zero hδ (pow_ne_zero 2 hv));simpa using hd.symm
      have hb2:2*b≠0:=mul_ne_zero (by norm_num) hb
      have hi: b^2-(2*b)*0=δ*v^2:=by simpa using hd
      obtain ⟨T,hT⟩:=easy (2*b) b 0 δ v hb2 hv hi
      let S: (F×F)≃ₗ[F](F×F):=(LinearEquiv.prodComm F F F).trans ((iso (-1) 1 one_ne_zero).trans (LinearEquiv.prodComm F F F))
      refine ⟨2*b,hb2,S.trans T,?_⟩
      intro X;change _=(2*b)*norm δ (T (S X));rw [←hT];simp [bin,S,iso];ring
    · obtain ⟨T,hT⟩:=easy c b a δ v hc hv (by rw [mul_comm c a];exact hd)
      refine ⟨c,hc,(LinearEquiv.prodComm F F F).trans T,?_⟩
      intro X;change _=c*norm δ (T (X.2,X.1));rw [←hT];unfold bin;ring
  · exact ⟨a,ha,easy a b c δ v ha hv hd⟩
end MO430497.BinaryDiscriminant
end

-- BranchTransfer
section
namespace MO430497.BranchTransfer
open QuadraticAlgebra BinaryDiscriminant SepticTraceSimilarity FourBlockSimilarity
variable {F:Type*} [Field F] [CharZero F] (a:F)
abbrev T:Type _ :=QuadraticAlgebra F a 0
private abbrev V (F:Type*) := (F×F)×(F×F)
noncomputable def coords: (T a×T a)≃ₗ[F] V F where
  toFun x:=((x.1.re,x.2.re),(x.1.im,x.2.im))
  invFun x:=(⟨x.1.1,x.2.1⟩,⟨x.1.2,x.2.2⟩)
  left_inv _:=rfl
  right_inv _:=rfl
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def tr (t:T a):F:=2*t.re
def delta (δ:F):T a:=algebraMap F _ δ
def twist (h:F):T a:=⟨1,-h/a⟩
variable [Fact (∀ x:F,x^2≠a+0*x)]
private theorem normalTr (δ:F) (A:T a) (x:T a×T a):tr a (A*BinaryDiscriminant.norm (delta a δ) x)=traceForm δ a A.re A.im (coords a x):=by
  simp [tr,BinaryDiscriminant.norm,traceForm,raw,norm2,delta,coords,pow_two];ring
private theorem twist_A (h:F) (A:T a) (ha:a≠0):(twist a h*A).re=A.re-h*A.im ∧ (twist a h*A).im=A.im-h*A.re/a:=by
  constructor <;> simp [twist] <;> field_simp [ha] <;> ring
theorem transfer (δ h:F) (aa bb cc v:T a) (ha:a≠0) (hδ:δ≠0) (hv:v≠0)
    (det:bb^2-aa*cc=delta a δ*v^2)
    (Y Z:F) (hn:Y^2-δ*Z^2=1-h^2/a) (ng:1-h^2/a≠0):
   ∃ lam:F,lam≠0 ∧ ∃ R:(T a×T a) ≃ₗ[F] (T a×T a),∀ x,
   tr a (twist a h*bin aa bb cc x)=lam*tr a (bin aa bb cc (R x)):=by
  have nd:delta a δ≠0:=(_root_.map_ne_zero (algebraMap F (T a))).mpr hδ
  obtain ⟨A,A0,J,hJ⟩:=normal aa bb cc (delta a δ) v hv nd det
  let S: (T a×T a)≃ₗ[F] V F:=(J.restrictScalars F).trans (coords a)
  have eq0 (x:T a×T a):tr a (bin aa bb cc x)=traceForm δ a A.re A.im (S x):=by rw [hJ,normalTr];rfl
  have eq1 (x:T a×T a):tr a (twist a h*bin aa bb cc x)=traceForm δ a (A.re-h*A.im) (A.im-h*A.re/a) (S x):=by
    rw [hJ,←mul_assoc,normalTr]
    rw [(twist_A a h A ha).1,(twist_A a h A ha).2];rfl
  have na:A.re^2-a*A.im^2≠0:=by
    have hh:=mt (@QuadraticAlgebra.norm_eq_zero_iff_eq_zero F _ a 0 _ A).mp A0
    simpa [QuadraticAlgebra.norm_def,pow_two,mul_assoc] using hh
  obtain ⟨γ,hγ,R,hR⟩:=sim δ (2*A.re) (2*a*A.im) (2*a*A.re) (2*(A.re-h*A.im))
       (2*a*(A.im-h*A.re/a)) (2*a*(A.re-h*A.im)) Y Z (by
         rw [show (2*A.re)*(2*a*A.re)-(2*a*A.im)^2=4*a*(A.re^2-a*A.im^2) by ring]
         exact mul_ne_zero (mul_ne_zero (by norm_num) ha) na)
       (by change Y^2-δ*Z^2≠0;exact hn.trans_ne ng) (by
         unfold norm2;rw [hn];field_simp [ha] <;> ring)
  refine ⟨γ,hγ,(S.trans R).trans S.symm,?_⟩
  intro x;rw [eq1,eq0]
  simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  exact hR (S x)
end MO430497.BranchTransfer
end

-- BranchMinor
section
namespace MO430497.BranchMinor
open BranchMoments SepticPencil SepticBinaryBranch BranchTransfer
variable {F:Type*} [Field F] [CharZero F]
def D (m w z:F) (i:Fin 3):F:=X0 m w i+X1 m w i*z
theorem ce0 (m w z:F) (hr:1728*(m^2-2)*z^2=45619-17150*w):
    (m^2-2)*D m w z 0=w/30732800*aa m z:=by
  change (m^2-2)*((70560*(620*m*w-859*m-155*w+1261)/961)*d m*w/30732800+(-725760/31)*(d m)^2*w/30732800*z)=w/30732800*aa m z
  unfold d aa;linear_combination (9*w*(4*m-1)*(m^2-2)^2/416813600)*hr
theorem ce1 (m w z:F) (hr:1728*(m^2-2)*z^2=45619-17150*w):
    (m^2-2)*D m w z 1=w/30732800*bb m z:=by
  change (m^2-2)*((282240*(465*m*w+402*m+1085*w-457)/961)*d m*w/30732800+(-2903040/31)*(d m)^2*w/30732800*z)=w/30732800*bb m z
  unfold d bb;linear_combination (9*w*(3*m+7)*(m^2-2)^2/104203400)*hr
theorem ce2 (m w z:F) (hr:1728*(m^2-2)*z^2=45619-17150*w):
    (m^2-2)*D m w z 2=w/30732800*cc m z:=by
  change (m^2-2)*((1128960*(1550*m*w-55*m+2015*w+347)/961)*d m*w/30732800+(11612160/31)*(d m)^2*w/30732800*z)=w/30732800*cc m z
  unfold d cc;linear_combination (9*w*(10*m+13)*(m^2-2)^2/26050850)*hr
theorem concrete (m w z:F) (hw:w^2=7) (hr:1728*(m^2-2)*z^2=45619-17150*w) (hz:z≠0) (hd:m^2-2≠0):
    ∃ v:F,v≠0 ∧ D m w z 1^2-D m w z 0*D m w z 2=30*(2-w)*v^2:=by
  let c:=w/30732800/(m^2-2)
  have hn:w≠0:=by rintro rfl;norm_num at hw
  have hnum:(3073280:F)-960400*w≠0:=by
    intro e
    have hold:w=(3073280/960400:F):=by linear_combination -e/960400
    rw [hold] at hw;norm_num at hw
  let v:=((m^2-2)^2*(3073280-960400*w))/(31*z)
  have H0:D m w z 0=c*aa m z:=by
    rw [show c= w/30732800*(m^2-2)⁻¹ from by simp [c,div_eq_mul_inv],mul_right_comm,←div_eq_mul_inv];apply (eq_div_iff hd).2;simpa only [mul_comm (D m w z 0) (m^2-2)] using ce0 m w z hr
  have H1:D m w z 1=c*bb m z:=by
    rw [show c= w/30732800*(m^2-2)⁻¹ from by simp [c,div_eq_mul_inv],mul_right_comm,←div_eq_mul_inv];apply (eq_div_iff hd).2;simpa only [mul_comm (D m w z 1) (m^2-2)] using ce1 m w z hr
  have H2:D m w z 2=c*cc m z:=by
    rw [show c= w/30732800*(m^2-2)⁻¹ from by simp [c,div_eq_mul_inv],mul_right_comm,←div_eq_mul_inv];apply (eq_div_iff hd).2;simpa only [mul_comm (D m w z 2) (m^2-2)] using ce2 m w z hr
  refine ⟨c*v,mul_ne_zero (div_ne_zero (div_ne_zero hn (by norm_num)) hd) (div_ne_zero (mul_ne_zero (pow_ne_zero 2 hd) hnum) (mul_ne_zero (by norm_num) hz)),?_⟩
  rw [H0,H1,H2]; have e:=binary_disc m z w hw hr hz
  dsimp [v];linear_combination c^2*e
end MO430497.BranchMinor
end

-- CliffordDiscEquiv
section
namespace MO430497.CliffordDiscEquiv
open CliffordAlgebra GradedCliffordTwist CliffordDiscFour
variable {F:Type*} [Field F] [CharZero F]
private def weights (w:V F):F:=(w 0*w 1)*(w 2*w 3)
private theorem scaled (w w':V F) (c:F) (hc:∀ i,w' i=c*w i) (x:V F):
    Form w' x=c*Form w x:=by
  simp only [QuadraticMap.weightedSumSquares_apply,smul_eq_mul,Finset.mul_sum,hc,mul_assoc]
private noncomputable def compare (w w':V F) (c t:F) (hc:∀ i,w' i=c*w i) (ht:t≠0) (he:t^2=weights w):
    CliffordAlgebra (Form w') →ₐ[F] CliffordAlgebra (Form w) :=
  CliffordAlgebra.lift _ ⟨(LinearMap.mulLeft F (twist c (vol w t))).comp (ι (Form w)),by
    intro x
    change (twist c (vol w t)*ι (Form w) x)*(twist c (vol w t)*ι (Form w) x)=_
    rw [pair c _ _ _ (vol_sq w t ht he) (anti_vol w t x),ι_sq_scalar,scaled w w' c hc]
    simp [Algebra.smul_def]⟩
private theorem gen (w w':V F) (c t:F) (hc ht he) (x:V F):
    compare w w' c t hc ht he (ι _ x)=twist c (vol w t)*ι (Form w) x:=by simp [compare]
private theorem pairImage (w w':V F) (c t:F) (hc ht he) (i j:Fin 4):
    compare w w' c t hc ht he (v w' i*v w' j)=c • (v w i*v w j):=by
  rw [map_mul];unfold v;rw [gen,gen,pair _ _ _ _ (vol_sq w t ht he) (anti_vol w t (E i))]
private theorem volImage (w w':V F) (c t t':F) (hc ht he) (hc0:c≠0) (ht':t'=c^2*t):
    compare w w' c t hc ht he (vol w' t')=vol w t:=by
  change compare w w' c t hc ht he (t'⁻¹ • ((v w' 0*v w' 1)*(v w' 2*v w' 3)))=
    t⁻¹ • ((v w 0*v w 1)*(v w 2*v w 3))
  rw [map_smul,map_mul,pairImage,pairImage,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,smul_smul,ht']
  congr 1
  field_simp
private theorem back (w w':V F) (c b t t':F) (hw hb ht he ht' he')
    (hcb:b*c=1) (htv:t'=c^2*t) (hc0:c≠0):
    (compare w w' c t hw ht he).comp (compare w' w b t' hb ht' he')=AlgHom.id F _:=by
  apply CliffordAlgebra.hom_ext
  apply LinearMap.ext
  intro x
  change compare w w' c t hw ht he (compare w' w b t' hb ht' he' (ι _ x))=ι _ x
  simp only [gen,map_mul]
  rw [show (compare w w' c t hw ht he) (twist b (vol w' t'))=twist b (vol w t) by
    simp [twist,volImage w w' c t t' hw ht he hc0 htv]]
  rw [←mul_assoc,inverse b c _ (vol_sq w t ht he),hcb,one,one_mul]
noncomputable def equiv (w w':V F) (c t:F) (h0:c≠0) (hc:∀ i,w' i=c*w i) (ht:t≠0) (he:t^2=weights w):
    CliffordAlgebra (Form w') ≃ₐ[F] CliffordAlgebra (Form w) :=by
  let t':=c^2*t
  have hb (i:Fin 4):w i=c⁻¹*w' i:=by rw [hc];field_simp
  have hh:t'≠0:=mul_ne_zero (pow_ne_zero 2 h0) ht
  have hg:t'^2=weights w':=by dsimp [t',weights];simp only [hc]; have:=he;dsimp [weights] at this;linear_combination c^4*this
  refine AlgEquiv.ofAlgHom (compare w w' c t hc ht he) (compare w' w c⁻¹ t' hb hh hg)
    (back w w' c c⁻¹ t t' hc hb ht he hh hg (inv_mul_cancel₀ h0) rfl h0) ?_
  apply back
  · exact mul_inv_cancel₀ h0
  · dsimp [t'];field_simp
  · exact inv_ne_zero h0
theorem equiv_graded (w w':V F) (c t:F) (h0 hc ht he):
    CliffordAlgebra.involute.comp (equiv w w' c t h0 hc ht he).toAlgHom=
      (equiv w w' c t h0 hc ht he).toAlgHom.comp CliffordAlgebra.involute:=by
  change CliffordAlgebra.involute.comp (compare w w' c t hc ht he)=_
  ext x
  simp [equiv,gen,twist]
end MO430497.CliffordDiscEquiv
end

-- TraceClifford
section
namespace MO430497.TraceClifford
open CliffordAlgebra CliffordDiscFour FourBlockSimilarity
variable {F:Type*} [Field F] [CharZero F]
private abbrev V0 (F:Type*) :=(F×F)×(F×F)
private theorem pivots (δ a b c:F) (hn:a*c-b^2≠0):
    ∃ A B C:F, A≠0 ∧ A*C-B^2=a*c-b^2 ∧
    ∃ e:V0 F ≃ₗ[F] V0 F,∀ x,raw δ A B C (e x)=raw δ a b c x:=by
  by_cases ha:a=0
  · by_cases hc:c=0
    · subst a;subst c
      have hb:b≠0:=by rintro rfl;simp at hn
      refine ⟨2*b,b,0,mul_ne_zero (by norm_num) hb,by ring, (LinearEquiv.prodComm F (F×F) (F×F)).trans ((shear (-1)).trans (LinearEquiv.prodComm F (F×F) (F×F))),?_⟩
      intro x;rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩;simp [raw,norm2,shear];ring
    · refine ⟨c,b,a,hc,by ring,LinearEquiv.prodComm F (F×F) (F×F),?_⟩
      intro x;rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩;simp [raw,norm2];ring
  · exact ⟨a,b,c,ha,rfl,LinearEquiv.refl F _,fun _=>rfl⟩
private theorem diag_shear (δ a b c:F) (ha:a≠0) (x:V0 F):
    diag δ a ((a*c-b^2)/a) (shear (b/a) x)=raw δ a b c x:=by
  dsimp [diag,norm2,raw,shear]
  field_simp; ring
private noncomputable def flatten:V0 F ≃ₗ[F] (Fin 4→F) where
  toFun x:=![x.1.1,x.1.2,x.2.1,x.2.2]
  invFun x:=((x 0,x 1),(x 2,x 3))
  left_inv x:=rfl
  right_inv x:=by funext i;fin_cases i <;> rfl
  map_add' x y:=by funext i;fin_cases i <;> rfl
  map_smul' c x:=by funext i;fin_cases i <;> rfl
private theorem toDiag (δ a b c:F) (hδ:δ≠0) (hd:a*c-b^2≠0):
   ∃ (w:Fin 4→F) (t:F),t≠0 ∧ t^2=(w 0*w 1)*(w 2*w 3) ∧
   ∃ L:V0 F≃ₗ[F](Fin 4→F),∀ x,Form w (L x)=raw δ a b c x:=by
  obtain ⟨A,B,C,HA,hd',E,hE⟩:=pivots δ a b c hd
  let q:=(A*C-B^2)/A
  have hq:q≠0:=div_ne_zero (hd'.trans_ne hd) HA
  let W:Fin 4→F:=![A,-δ*A,q,-δ*q]
  refine ⟨W,A*q*δ,mul_ne_zero (mul_ne_zero HA hq) hδ,?_,(E.trans (shear (B/A))).trans flatten,?_⟩
  · change (A*q*δ)^2=(A*(-δ*A))*(q*(-δ*q));ring
  · intro x
    rw [←hE,←diag_shear δ A B C HA]
    change Form W (flatten (shear (B/A) (E x)))=diag δ A ((A*C-B^2)/A) (shear (B/A) (E x))
    generalize shear (B/A) (E x) = Y
    rcases Y with ⟨⟨x1,x2⟩,⟨y1,y2⟩⟩
    change Form W (![x1,x2,y1,y2]:Fin 4→F)=diag δ A q ((x1,x2),(y1,y2))
    simp [CliffordDiscFour.Form,QuadraticMap.weightedSumSquares_apply,Fin.sum_univ_succ,flatten,W,diag,q,norm2]
    ring
private theorem gradedIso {V W:Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {Q:QuadraticForm F V} {R:QuadraticForm F W} (I:Q.IsometryEquiv R):
    involute.comp (equivOfIsometry I).toAlgHom = (equivOfIsometry I).toAlgHom.comp involute:=by
  ext x;simp [equivOfIsometry_apply]
private theorem glue {V W Z:Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    {Q:QuadraticForm F V} {R:QuadraticForm F W} {T:QuadraticForm F Z}
    (P:CliffordAlgebra Q≃ₐ[F]CliffordAlgebra R) (J:CliffordAlgebra R≃ₐ[F]CliffordAlgebra T)
    (hp:involute.comp P.toAlgHom=P.toAlgHom.comp involute)
    (hj:involute.comp J.toAlgHom=J.toAlgHom.comp involute):
    involute.comp (P.trans J).toAlgHom=(P.trans J).toAlgHom.comp involute:=by
  apply DFunLike.ext;intro x;exact (DFunLike.congr_fun hj (P x)).trans (congrArg J (DFunLike.congr_fun hp x))
theorem transfer {V W:Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (Q:QuadraticForm F V) (R:QuadraticForm F W)
    (L:V≃ₗ[F] V0 F) (δ a b c:F) (hδ:δ≠0) (hd:a*c-b^2≠0) (hQ:∀ v,raw δ a b c (L v)=Q v)
    (P:W≃ₗ[F]V) (l:F) (hl:l≠0) (hR:∀ x,R x=l*Q (P x)):
    ∃ e:CliffordAlgebra R≃ₐ[F]CliffordAlgebra Q,involute.comp e.toAlgHom=e.toAlgHom.comp involute:=by
  obtain ⟨w,t,ht,det,Y,eY⟩:=toDiag δ a b c hδ hd
  let Z:=L.trans Y
  have hZ (v):Form w (Z v)=Q v:=(eY _).trans (hQ _)
  let I : Q.IsometryEquiv (Form w):=⟨Z,hZ⟩
  let w':Fin 4→F:=fun i=>l*w i
  let J:R.IsometryEquiv (Form w'):=⟨P.trans Z,fun x=>by
    rw [hR,←hZ]
    simp [Z, w',QuadraticMap.weightedSumSquares_apply,Finset.mul_sum,smul_eq_mul,mul_assoc]⟩
  let e:=CliffordDiscEquiv.equiv w w' l t hl (fun _=>rfl) ht det
  exact ⟨((equivOfIsometry J).trans e).trans (equivOfIsometry I.symm),
    glue _ _ (glue _ _ (gradedIso J) (CliffordDiscEquiv.equiv_graded w w' l t hl (fun _=>rfl) ht det)) (gradedIso I.symm)⟩
end MO430497.TraceClifford
end

-- ActualTraceBranch
section
namespace MO430497.ActualTraceBranch
open BranchTransfer BranchMoments BranchMinor SepticPencil BinaryDiscriminant QuadraticAlgebra
variable {F:Type*} [Field F] [CharZero F] (a:F) [Fact (∀ x:F,x^2≠a+0*x)]
private abbrev j:F→+*T a:=algebraMap F _
private abbrev z:T a:=QuadraticAlgebra.omega
noncomputable def coeff (m w:F) (i:Fin 3):T a:=⟨X0 m w i,X1 m w i⟩
private theorem valX (m w:F) (i:Fin 3):coeff a m w i=D (j a m) (j a w) (z a) i:=by
  have evh:(ev (j a m) (j a w) i)=j a (ev m w i):=by
    fin_cases i <;> change _=_ <;> simp [ev,j,map_sub,map_add,map_mul,map_div₀,Matrix.cons_val] <;> rfl
  have odh:(od (j a m) (j a w) i)=j a (od m w i):=by
    fin_cases i <;> change _=_ <;> simp [od,j,map_div₀,Matrix.cons_val] <;> rfl
  have XD: d (j a m)=j a (d m):=by simp only [d,map_sub,map_pow,map_ofNat]
  unfold D;rw [show X0 (j a m) (j a w) i=j a (X0 m w i) by simp only [X0,evh,XD,map_mul,map_div₀,map_ofNat]]
  rw [show X1 (j a m) (j a w) i=j a (X1 m w i) by simp only [X1,odh,XD,map_mul,map_pow,map_div₀,map_ofNat]]
  ext <;> simp [coeff,j,z,omega]
theorem disc (m w:F) (hw:w^2=7) (ha:1728*(m^2-2)*a=45619-17150*w) (hd:m^2-2≠0):
    ∃ v:T a,v≠0 ∧ coeff a m w 1^2-coeff a m w 0*coeff a m w 2=delta a (30*(2-w))*v^2:=by
  have zsq:(z a)^2=j a a:=by rw [pow_two];exact QuadraticAlgebra.omega_mul_omega_eq_algebraMap (a:=a) (b:=(0:F)) |>.trans (by simp [z,j])
  have hr:1728*((j a m)^2-2)*(z a)^2=45619-17150*j a w:=by rw [zsq];simpa only [map_mul,map_sub,map_pow,map_ofNat] using congrArg (j a) ha
  have hz:z a≠0:=by intro e;have h:=congrArg QuadraticAlgebra.im e; simpa [z,omega] using h
  have hh:(j a w)^2=7:=by simpa only [map_pow,map_ofNat] using congrArg (j a) hw
  have DD:(j a m)^2-2 ≠ 0:=by simpa only [map_sub,map_pow,map_ofNat] using (_root_.map_ne_zero (j a)).mpr hd
  obtain ⟨v,hv,h⟩:=concrete (j a m) (j a w) (z a) hh hr hz DD
  exact ⟨v,hv,by simpa only [valX,delta,map_mul,map_sub,map_ofNat] using h⟩
end MO430497.ActualTraceBranch
end

-- BranchCoordinates
section
namespace MO430497.BranchCoordinates
open QuadraticAlgebra
variable {F:Type*} [Field F] [CharZero F]
private abbrev T (a:F):=QuadraticAlgebra F a 0
private abbrev pair (a:F):=T a×T a
def evalAt (d k a:F) (x:Fin 8→F):pair a:=
  (⟨x 0+d*k*x 4,d*x 2+d^2*k*x 6⟩,⟨x 1+d*k*x 5,d*x 3+d^2*k*x 7⟩)
noncomputable def evalLin (d k a:F):(Fin 8→F)→ₗ[F]pair a where
  toFun:=evalAt d k a
  map_add' x y:=by ext <;> simp [evalAt] <;> ring
  map_smul' x y:=by ext <;> simp [evalAt] <;> ring
private def revert (d k l a b:F) (e:pair a×pair b):Fin 8→F:=
  ![(k*e.2.1.re-l*e.1.1.re)/(k-l),(k*e.2.2.re-l*e.1.2.re)/(k-l),
    (k*e.2.1.im-l*e.1.1.im)/(d*(k-l)),(k*e.2.2.im-l*e.1.2.im)/(d*(k-l)),
    (e.1.1.re-e.2.1.re)/(d*(k-l)),(e.1.2.re-e.2.2.re)/(d*(k-l)),
    (e.1.1.im-e.2.1.im)/(d^2*(k-l)),(e.1.2.im-e.2.2.im)/(d^2*(k-l))]
noncomputable def chinese (d k l a b:F) (hd:d≠0) (hkl:k≠l):(Fin 8→F)≃ₗ[F](pair a×pair b):=
  LinearEquiv.ofBijective ((evalLin d k a).prod (evalLin d l b)) (by
    have hh:k-l≠0:=sub_ne_zero.mpr hkl
    have left (x:Fin 8→F):revert d k l a b (evalAt d k a x,evalAt d l b x)=x:=by
      funext i;fin_cases i <;> simp [revert,evalAt] <;> field_simp [hd,hh] <;> ring
    have right (e:pair a×pair b):
        (evalAt d k a (revert d k l a b e),evalAt d l b (revert d k l a b e))=e:=by
      ext <;> simp [evalAt,revert] <;> field_simp [hd,hh] <;> ring
    exact ⟨fun x y h=> (left x).symm.trans ((congrArg (revert d k l a b) h).trans (left y)),
       fun e=>⟨_,right e⟩⟩)
end MO430497.BranchCoordinates
end

-- TraceBlockGeometry
section
namespace MO430497.TraceBlockGeometry
open QuadraticAlgebra BranchTransfer ActualTraceBranch BinaryDiscriminant SepticTraceSimilarity FourBlockSimilarity
variable {F:Type*} [Field F] [CharZero F] (a:F) [Fact (∀ x:F,x^2≠a+0*x)]
private abbrev P:=(T a)×(T a)
noncomputable def traceLin : T a→ₗ[F]F where
  toFun:=tr a
  map_add' _ _:=by simp [tr,mul_add]
  map_smul' _ _:=by simp [tr];ring
noncomputable def Q (a0 b0 c0 t:T a):QuadraticForm F (P a):=
  let e: P a→ₗ[F] T a:=LinearMap.fst F _ _
  let f: P a→ₗ[F] T a:=LinearMap.snd F _ _
  (traceLin a).compQuadraticMap ((t*a0) • QuadraticMap.linMulLin e e +
    (t*(2*b0)) • QuadraticMap.linMulLin e f + (t*c0) • QuadraticMap.linMulLin f f)
theorem eval (a0 b0 c0 t:T a) (x:P a): Q a a0 b0 c0 t x=tr a (t*bin a0 b0 c0 x):=by
  unfold Q;change tr a (_+_+_)=_;congr 1;change
     t*a0*(x.1*x.1)+(t*(2*b0))*(x.1*x.2)+t*c0*(x.2*x.2)=_
  unfold bin;ring
theorem transport (m w h:F) (hw:w^2=7) (hr:1728*(m^2-2)*a=45619-17150*w)
    (hd:m^2-2≠0) (ha:a≠0) (Y Z:F) (hy:Y^2-30*(2-w)*Z^2=1-h^2/a) (ng:1-h^2/a≠0):
    let Q0:=Q a (coeff a m w 0) (coeff a m w 1) (coeff a m w 2) 1
    let Q1:=Q a (coeff a m w 0) (coeff a m w 1) (coeff a m w 2) (twist a h)
    ∃ e:CliffordAlgebra Q1≃ₐ[F]CliffordAlgebra Q0,CliffordAlgebra.involute.comp e.toAlgHom=e.toAlgHom.comp CliffordAlgebra.involute:=by
  dsimp only
  let δ:=30*(2-w)
  have hδ:δ≠0:=by
    dsimp only [δ];apply mul_ne_zero (by norm_num);intro hh
    have he:=sub_eq_zero.mp hh; rw [←he] at hw;norm_num at hw
  obtain ⟨v,hv,hdet⟩:=disc a m w hw hr hd
  obtain ⟨l,hl,E,hE⟩:=BranchTransfer.transfer a δ h _ _ _ v ha hδ hv hdet Y Z hy ng
  obtain ⟨A,hA,J,hJ⟩:=normal _ _ _ (delta a δ) v hv ((_root_.map_ne_zero (algebraMap F (T a))).mpr hδ) hdet
  let X:= (J.restrictScalars F).trans (coords a)
  have hraw (x:P a):raw δ (2*A.re) (2*a*A.im) (2*a*A.re) (X x)=
      Q a (coeff a m w 0) (coeff a m w 1) (coeff a m w 2) 1 x:=by
    rw [eval,one_mul,hJ]
    change raw δ _ _ _ (coords a (J x))=tr a (A*BinaryDiscriminant.norm (delta a δ) (J x))
    generalize J x=Y
    simp [tr,BinaryDiscriminant.norm,raw,norm2,delta,coords,pow_two];ring
  have non:A.re^2-a*A.im^2≠0:=by
    have hh:=mt (@QuadraticAlgebra.norm_eq_zero_iff_eq_zero F _ a 0 _ A).mp hA
    simpa [QuadraticAlgebra.norm_def,pow_two,mul_assoc] using hh
  have nd:2*A.re*(2*a*A.re)-(2*a*A.im)^2≠0:=by
    rw [show 2*A.re*(2*a*A.re)-(2*a*A.im)^2=4*a*(A.re^2-a*A.im^2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ha) non
  exact TraceClifford.transfer _ _ X δ _ _ _ hδ nd hraw E l hl (by intro x;rw [eval,eval,one_mul];exact hE x)
end MO430497.TraceBlockGeometry
end

-- TraceCharacters
section
namespace MO430497.TraceCharacters
open BranchTransfer BranchMoments QuadraticAlgebra ActualTraceBranch SepticPencil
variable {F:Type*} [Field F] [CharZero F] (a:F) [Fact (∀ x:F,x^2≠a+0*x)]
private abbrev j:F→+*T a:=algebraMap F _
private abbrev z:T a:=QuadraticAlgebra.omega
def v (d:F):T a:=j a d*z a
private theorem sqv (d k:F) (eq:a*d=k):v a d^2=j a (d*k):=by
  have hz:(z a)^2=j a a:=by rw [pow_two];exact QuadraticAlgebra.omega_mul_omega_eq_algebraMap (a:=a) (b:=(0:F)) |>.trans (by simp [j])
  unfold v; rw [mul_pow,hz,←map_pow,←map_mul,←eq];congr 1;ring
private theorem complexTr (h d x y:F):
   tr a (twist a h*⟨x,y⟩*v a d)=2*a*d*(y-h*x/a):=by
  simp [tr,twist,v,z,j,omega];ring
private theorem realTr (h x y:F) (ha:a≠0):
   tr a (twist a h*⟨x,y⟩)=2*(x-h*y):=by
  simp [tr,twist];field_simp;ring
private theorem evenPower (U:T a) (d k:F) (eq:a*d=k) (q:ℕ):
    tr a (U*v a d^(2*q))=(d*k)^q*tr a U:=by
  rw [pow_mul,sqv a d k eq,←map_pow];generalize (d*k)^q=y; simp only [tr,j,re_mul,algebraMap_re,algebraMap_im,mul_zero,add_zero];ring
private theorem oddPower (U:T a) (d k:F) (eq:a*d=k) (q:ℕ):
    tr a (U*v a d^(2*q+1))=(d*k)^q*tr a (U*v a d):=by
  rw [pow_succ,←mul_assoc,mul_right_comm,evenPower a (U*v a d) d k eq q]
theorem coeffTr (m h w:F) (hw:w^2=7) (ha:a≠0) (eq:a*d m=kap w) (i:Fin 3) (t:Fin 7):
   tr a (twist a h*coeff a m w i*v a (d m)^t.val)=branch m h w i t:=by
  have invk:kap w*kip w=1:=by unfold kap kip;linear_combination (-294122500*64/(1728*823543): F)*hw
  have inva:a*(d m*kip w)=1:=by rw [←mul_assoc,eq,invk]
  have rat:d m*kip w=1/a:=by field_simp;linear_combination inva
  unfold branch
  by_cases ho:t.val%2=1
  · rw [if_pos ho]
    have ex:t.val=2*(t.val/2)+1:=by omega
    have ex':(t.val+1)/2=t.val/2+1:=by omega
    rw [show v a (d m)^t.val=v a (d m)^(2*(t.val/2)+1) from congrArg (fun i=>v a (d m)^i) ex,oddPower a _ _ _ eq,ex']
    rw [show tr a (twist a h*coeff a m w i*v a (d m))=2*a*(d m)*(X1 m w i-h*X0 m w i/a) from complexTr ..,mul_pow,pow_succ]
    rw [show h*d m*kip w=h/a by rw [mul_assoc,rat];ring,show 2*a*d m=2*kap w by rw [mul_assoc,eq]];ring
  · rw [if_neg ho]
    have ex:t.val=2*(t.val/2):=by omega
    have ex':(t.val+1)/2=t.val/2:=by omega
    rw [show v a (d m)^t.val=v a (d m)^(2*(t.val/2)) from congrArg (fun i=>v a (d m)^i) ex,evenPower a _ _ _ eq,ex',
       show tr a (twist a h*coeff a m w i)=2*(X0 m w i-h*X1 m w i) from realTr a h _ _ ha,mul_pow];ring
end MO430497.TraceCharacters
end

-- TracePolarization
section
namespace MO430497.TracePolarization
open BranchCoordinates (evalAt)
open BranchTransfer BranchMoments TraceBlockGeometry TraceCharacters ActualTraceBranch BinaryDiscriminant SepticPencil
variable {F:Type*} [Field F] [CharZero F] (a:F) [Fact (∀ x:F,x^2≠a+0*x)]
private abbrev U:=(T a)×(T a)
def pol (aa bb cc:T a) (x y:U a):T a:=aa*x.1*y.1+bb*x.1*y.2+bb*x.2*y.1+cc*x.2*y.2
theorem bil [Invertible (2:F)] (aa bb cc t:T a) (x y:U a):
    (Q a aa bb cc t).associated x y=tr a (t*pol a aa bb cc x y):=by
  rw [QuadraticMap.associated_apply,eval,eval,eval]
  change (⅟(2:F)) * _ = _
  rw [invOf_eq_inv]
  have he:t*bin aa bb cc (x+y)-t*bin aa bb cc x-t*bin aa bb cc y=
      (2:F) • (t*pol a aa bb cc x y):=by
    simp [bin,pol,two_smul];ring
  have hh:=congrArg (traceLin a) he
  simp only [map_sub,map_smul,smul_eq_mul] at hh
  change tr a (t*bin aa bb cc (x+y))-tr a (t*bin aa bb cc x)-tr a (t*bin aa bb cc y)=2*tr a (t*pol a aa bb cc x y) at hh
  change (2:F)⁻¹ * (tr a (t*bin aa bb cc (x+y))-tr a (t*bin aa bb cc x)-tr a (t*bin aa bb cc y))=_
  rw [hh];ring
def vec (d:F) (i:Fin 8):U a:=if i.val%2=0 then (v a d^(i.val/2),0) else (0,v a d^(i.val/2))
theorem singleton_eval (d k:F) (eq:a*d=k) (i:Fin 8):
   evalAt d k a (Pi.single i 1)=vec a d i:=by
  have vm:v a d=(⟨0,d⟩:T a):=by
    change algebraMap F (T a) d*QuadraticAlgebra.omega=_;ext <;> simp [QuadraticAlgebra.omega]
  have zo:(1:T a).re=1:=rfl
  have zi:(1:T a).im=0:=rfl
  fin_cases i <;> ext <;> norm_num [evalAt,vec,Pi.single_apply,Fin.ext_iff,vm,pow_succ,zo,zi]
      <;> try rw [←eq] <;> ring
theorem pairCoeff (m h w:F) (hw:w^2=7) (ha:a≠0) (eq:a*d m=kap w) (i j:Fin 8):
   tr a (twist a h * pol a (coeff a m w 0) (coeff a m w 1) (coeff a m w 2)
        (vec a (d m) i) (vec a (d m) j))=branch m h w (ch i j) (ht i j):=by
  rw [←coeffTr a m h w hw ha eq]
  change _=tr a (twist a h*coeff a m w (ch i j)*v a (d m)^(i.val/2+j.val/2))
  rw [pow_add];congr 1
  by_cases hi:i.val%2=0 <;> by_cases hj:j.val%2=0
  · have ec:ch i j=0:=by apply Fin.ext;change i.val%2+j.val%2=0;omega
    simp [ec,vec,hi,hj,pol];ring
  · have ec:ch i j=1:=by apply Fin.ext;change i.val%2+j.val%2=1;omega
    simp [ec,vec,hi,hj,pol];ring
  · have ec:ch i j=1:=by apply Fin.ext;change i.val%2+j.val%2=1;omega
    simp [ec,vec,hi,hj,pol];ring
  · have ec:ch i j=2:=by apply Fin.ext;change i.val%2+j.val%2=2;omega
    simp [ec,vec,hi,hj,pol];ring
end MO430497.TracePolarization
end

-- NonSplitRealBranches
section
namespace MO430497.NonSplitRealBranches
open BranchMoments SepticPencil
variable {F:Type*} [Field F] [CharZero F]
theorem kap_pos (r:ℝ) (h:r^2=7):0<kap r:=by
  rw [kap]; apply div_pos _ (by norm_num)
  have H:(17150*r)^2 < (45619:ℝ)^2:=by rw [mul_pow,h];norm_num
  nlinarith [sq_nonneg (17150*r-45619)]
theorem normFact (m w:F) (φ:F→+*ℝ) (hφ:φ (d m)<0) (hw:w^2=7):
    Fact (∀ x:F,x^2≠kap w/d m+0*x):=by
  have hp:0<kap (φ w):=kap_pos (φ w) (by simpa only [map_pow,map_ofNat] using congrArg φ hw)
  have eq:φ (kap w)=kap (φ w):=by unfold kap;simp only [map_div₀,map_sub,map_mul,map_ofNat]
  refine ⟨fun x hx=>?_⟩
  have he: (φ x)^2=kap (φ w)/φ (d m):=by simpa only [zero_mul,add_zero,map_pow,map_div₀,eq] using congrArg φ hx
  exact (not_lt_of_ge (sq_nonneg (φ x))) (he ▸ div_neg_of_pos_of_neg hp hφ)
end MO430497.NonSplitRealBranches
end

-- ParameterTraceComparison
section
namespace MO430497.ParameterTraceComparison
open BranchMoments SepticPencil BranchTransfer TraceBlockGeometry ActualTraceBranch
open ArithmeticSide.UniversalSevenChart
variable {F:Type*} [Field F] [CharZero F]
theorem kap_ne_zero (w:F) (hw:w^2=7):kap w≠0:=by
  have eq:kap w*kip w=1:=by unfold kap kip;linear_combination (-294122500*64/(1728*823543):F)*hw
  intro e;rw [e,zero_mul] at eq;exact zero_ne_one eq
theorem actual (m h w D H:F) (φ:F→+*ℝ) (hn:φ (d m)<0) (hw:w^2=7)
    (hb:B D H≠0) (hv:ArithmeticSide.UniversalSevenChart.V D H≠0)
    (ha:(d m)*h^2=T D H) (hnk:T D H≠kap w):
    let a:=kap w/d m
    letI:=NonSplitRealBranches.normFact m w φ hn hw
    let Q0:=Q a (coeff a m w 0) (coeff a m w 1) (coeff a m w 2) 1
    let Q1:=Q a (coeff a m w 0) (coeff a m w 1) (coeff a m w 2) (twist a h)
    ∃ e:CliffordAlgebra Q1≃ₐ[F]CliffordAlgebra Q0,CliffordAlgebra.involute.comp e.toAlgHom=e.toAlgHom.comp CliffordAlgebra.involute:=by
  let a:=kap w/d m
  letI:=NonSplitRealBranches.normFact m w φ hn hw
  have hd:d m≠0:=by intro e;rw [e,map_zero] at hn;exact (lt_irrefl _ hn)
  have hk:=kap_ne_zero w hw
  have haz:a≠0:=div_ne_zero hk hd
  have hh:(8512+3200*w)*kap w=2401:=by unfold kap;linear_combination (-3200*17150/1728:F)*hw
  obtain ⟨Y,Z,hY⟩:=InnerContact.branchNorm w D H (kap w) hw hh hb hv
  have ht:h^2/a=T D H/kap w:=by dsimp only [a];rw [←ha];field_simp <;> ring
  have eY:Y^2-30*(2-w)*Z^2=1-h^2/a:=by rw [ht,hY];field_simp [hk] <;> ring
  have nY:1-h^2/a≠0:=by rw [ht];exact sub_ne_zero.mpr (fun e=>hnk ((div_eq_one_iff_eq hk).mp e.symm))
  exact transport a m w h hw (by dsimp only [a,kap,d];field_simp [show m^2-2≠0 from hd]) hd haz Y Z eY nY
end MO430497.ParameterTraceComparison
end

-- TracePairIsometry
section
namespace MO430497.TracePairIsometry
open BranchCoordinates (evalAt evalLin)
open BranchTransfer BranchMoments TraceBlockGeometry TraceCharacters ActualTraceBranch BinaryDiscriminant SepticPencil TracePolarization
variable {F:Type*} [Field F] [CharZero F] (a b:F) [Fact (∀ x:F,x^2≠a+0*x)] [Fact (∀ x:F,x^2≠b+0*x)]
noncomputable def form (m h w:F) :=Q a (coeff a m w 0) (coeff a m w 1) (coeff a m w 2) (twist a h)
theorem entry [Invertible (2:F)] (m h w:F) (hw:w^2=7) (ha:a≠0) (hb:b≠0) (ex:a*d m=kap w) (ey:b*d m=kap (-w))
    (i j:Fin 8):
    (((form a m h w).prod (form b m h (-w))).associated
        ((evalLin (d m) (kap w) a).prod (evalLin (d m) (kap (-w)) b) (Pi.single i 1))
        ((evalLin (d m) (kap w) a).prod (evalLin (d m) (kap (-w)) b) (Pi.single j 1)))=mat m h i j:=by
  rw [QuadraticMap.associated_prod]
  change (form a m h w).associated (evalAt _ _ _ _) (evalAt _ _ _ _) +
      (form b m h (-w)).associated (evalAt _ _ _ _) (evalAt _ _ _ _)=_
  rw [singleton_eval a _ _ ex,singleton_eval a _ _ ex,singleton_eval b _ _ ey,singleton_eval b _ _ ey]
  rw [form,form,bil,bil,pairCoeff a m h w hw ha ex,pairCoeff b m h (-w) (by simpa using hw) hb ey]
  exact pair m h w hw _ _
end MO430497.TracePairIsometry
end

-- PencilTraceComparison
section
namespace MO430497.PencilTraceComparison
open BranchTransfer BranchMoments TracePairIsometry SepticPencil TraceBlockGeometry ActualTraceBranch
open ArithmeticSide.UniversalSevenChart CliffordAlgebra
variable {F:Type*} [Field F] [CharZero F]
theorem nonroot (w t:F) (hw:w^2=7) (hg:110592*t^2-5839232*t+823543≠0):t≠kap w:=by
  rintro rfl;apply hg;unfold kap;linear_combination (110592*17150^2/1728^2:F)*hw
end MO430497.PencilTraceComparison
end

-- KrylovIso
section
namespace MO430497.KrylovIso
open Matrix SepticKrylov SepticPencil BranchKrylov BranchMoments
variable {F:Type*} [Field F] [CharZero F] {i:Type*} [Fintype i] [DecidableEq i]
noncomputable def congr (A M T:Matrix i i F) (hi:IsUnit A) (he:Aᵀ*M*A=T):
    T.toQuadraticForm'.IsometryEquiv M.toQuadraticForm':=by
  letI:=hi.invertible
  refine ⟨A.toLinearEquiv' inferInstance,?_⟩
  intro x
  change Matrix.toLinearMap₂' F M (A.toLin' x) (A.toLin' x)=Matrix.toLinearMap₂' F T x x
  rw [←he,←Matrix.toLinearMap₂'_comp]
  rfl
theorem unit (m:F) (hd:d m≠0):IsUnit (U m):=by
  have he:=congrArg Matrix.det (basis m)
  rw [Matrix.det_mul,Matrix.det_smul,Matrix.det_one,mul_one] at he
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  exact isUnit_iff_ne_zero.mpr (fun hh=>by rw [hh,mul_zero] at he;exact pow_ne_zero _ (pow_ne_zero _ hd) he.symm)
noncomputable def actual (m h:F) (hd:d m≠0):
    (mat m h).toQuadraticForm'.IsometryEquiv (L0 m+h • L m).toQuadraticForm':=
  congr (U m) _ _ (unit m hd) (BranchKrylov.actual m h)
end MO430497.KrylovIso
end

-- FastSchurJoin
section
namespace MO430497.SchurTransport
open Matrix RationalCertificate SepticSchur SepticPencil
variable {F:Type*} [Field F] [CharZero F]
local instance (n:ℕ) : OfNat P n := ⟨.lit n⟩
local instance : Neg P := ⟨P.neg⟩
local instance : Add P := ⟨P.add⟩
local instance : Sub P := ⟨P.sub⟩
local instance : Mul P := ⟨P.mul⟩
local instance : HPow P ℕ P := ⟨P.pow⟩
local instance : HDiv P ℕ P := ⟨fun a n => match n with | 0 => .lit 0 | k+1 => .divBySucc a k⟩
set_option maxHeartbeats 1600000 in
private def c0 (m h:P) : ℕ→P
  | 0 => 0
  | 1 => 1
  | 2 => 3*(32*h*m-8*h-805)/868
  | 3 => (72*h*m+168*h-35)/217
  | 4 => -3*(65*h*m-24*h-1043)/434
  | 5 => -4*(24*h*m+87*h-35)/217
  | 6 => (72*h*m+168*h-455)/1736
  | 7 => 3*(80*h*m+104*h-63)/434
  | 8 => -(984*h*m+2544*h-7273)/6944
  | 9 => -(444*h*m+540*h-973)/434
  | 10 => h
  | 11 => -3*(32*h*m-8*h-805)/868
  | 12 => -(72*h*m+168*h-35)/217
  | 13 => 3*(65*h*m-24*h-1043)/434
  | 14 => 4*(24*h*m+87*h-35)/217
  | 15 => -(72*h*m+168*h-455)/1736
  | 16 => -3*(80*h*m+104*h-63)/434
  | 17 => (984*h*m+2544*h-7273)/6944
  | 18 => (444*h*m+540*h-973)/434
  | 19 => -h
  | 20 => 7*(10*m+13)/16
  | 21 => -7*(3*m+7)/8
  | 22 => 7*(4*m-1)/4
  | 23 => ((49*(274*m-381)/7936)+h*(105*(m^2-2)/496))
  | _ => .lit 0
set_option maxHeartbeats 1600000 in
private def c1 (m h:P) : ℕ→P
  | 0 => ((-49*(107*m-167)/1984)+h*(105*(m^2-2)/124))
  | 1 => ((-343*(535*m-742)/31744)+h*(-385*(m^2-2)/496))
  | 2 => ((343*(16*m-27)/3968)+h*(-315*(m^2-2)/124))
  | 3 => ((0)+h*(-9*(4*m-1)*(m^2-2)/868))
  | 4 => ((0)+h*(-9*(3*m+7)*(m^2-2)/217))
  | 5 => ((0)+h*(9*(65*m-24)*(m^2-2)/3472))
  | 6 => ((0)+h*(9*(8*m+29)*(m^2-2)/434))
  | 7 => ((49*(60*m-47)/496)+h*(-105*(m^2-2)/31))
  | 8 => ((343*(207*m-328)/7936)+h*(-1785*(m^2-2)/496))
  | 9 => ((-343*(11*m-5)/992)+h*(280*(m^2-2)/31))
  | 10 => ((0)+h*(-36*(10*m+13)*(m^2-2)/217))
  | 11 => ((0)+h*(9*(41*m+106)*(m^2-2)/868))
  | 12 => ((0)+h*(18*(37*m+45)*(m^2-2)/217))
  | 13 => ((343*(7338*m-10147)/126976)+h*(23205*(m^2-2)/7936))
  | 14 => ((-343*(115*m-196)/7936)+h*(2205*(m^2-2)/248))
  | 15 => ((0)+h*(-3*(3068*m-1387)*(m^2-2)/13888))
  | 16 => ((0)+h*(-3*(195*m+641)*(m^2-2)/868))
  | 17 => ((343*(26*m-9)/1984)+h*(-1155*(m^2-2)/124))
  | 18 => ((0)+h*(-3*(296*m+391)*(m^2-2)/217))
  | 19 => ((9*(4*m-1)*(m^2-2)/868)+h*(0))
  | 20 => ((9*(3*m+7)*(m^2-2)/217)+h*(0))
  | 21 => ((-9*(65*m-24)*(m^2-2)/3472)+h*(0))
  | 22 => ((-9*(8*m+29)*(m^2-2)/434)+h*(0))
  | 23 => ((36*(10*m+13)*(m^2-2)/217)+h*(0))
  | _ => .lit 0
set_option maxHeartbeats 1600000 in
private def c2 (m h:P) : ℕ→P
  | 0 => ((-9*(41*m+106)*(m^2-2)/868)+h*(0))
  | 1 => ((-18*(37*m+45)*(m^2-2)/217)+h*(0))
  | 2 => ((3*(3068*m-1387)*(m^2-2)/13888)+h*(0))
  | 3 => ((3*(195*m+641)*(m^2-2)/868)+h*(0))
  | 4 => ((3*(296*m+391)*(m^2-2)/217)+h*(0))
  | 5 => (24*h*m^2-48*h-735*m-910)/64
  | 6 => 7*(m+4)/16
  | 7 => -(408*h*m^2-816*h-7371*m-8855)/256
  | 8 => (12*h*m^2-24*h-49*m-161)/16
  | 9 => 35*(5*m+16)/32
  | 10 => (24*h*m^2-48*h-21*m+14)/8
  | 11 => (24*h*m^2-48*h-1484*m-5887)/128
  | 12 => -(48*h*m^2-96*h-112*m+63)/8
  | 13 => -(2304*h^2*m^3-576*h^2*m^2-4608*h^2*m+1152*h^2-11760*h*m^2+23520*h-93982*m+130683)/55552
  | 14 => -(1728*h^2*m^3+4032*h^2*m^2-3456*h^2*m-8064*h^2-11760*h*m^2+23520*h+36701*m-57281)/13888
  | 15 => (37440*h^2*m^3-13824*h^2*m^2-74880*h^2*m+27648*h^2-172480*h*m^2+344960*h-1284535*m+1781542)/222208
  | 16 => (4608*h^2*m^3+16704*h^2*m^2-9216*h^2*m-33408*h^2-70560*h*m^2+141120*h+38416*m-64827)/27776
  | 17 => -9*h*(4*m-1)*(m^2-2)/868
  | 18 => -9*h*(3*m+7)*(m^2-2)/217
  | 19 => 9*h*(65*m-24)*(m^2-2)/3472
  | 20 => 9*h*(8*m+29)*(m^2-2)/434
  | 21 => -(5760*h^2*m^3+7488*h^2*m^2-11520*h^2*m-14976*h^2+11760*h*m^2-23520*h-20580*m+16121)/3472
  | 22 => (23616*h^2*m^3+61056*h^2*m^2-47232*h^2*m-122112*h^2-199920*h*m^2+399840*h+497007*m-787528)/55552
  | 23 => (21312*h^2*m^3+25920*h^2*m^2-42624*h^2*m-51840*h^2+62720*h*m^2-125440*h-26411*m+12005)/6944
  | _ => .lit 0
set_option maxHeartbeats 1600000 in
private def c3 (m h:P) : ℕ→P
  | 0 => -36*h*(10*m+13)*(m^2-2)/217
  | 1 => 9*h*(41*m+106)*(m^2-2)/868
  | 2 => 18*h*(37*m+45)*(m^2-2)/217
  | 3 => -(589056*h^2*m^3-266304*h^2*m^2-1178112*h^2*m+532608*h^2-2598960*h*m^2+5197920*h-17618538*m+24362947)/888832
  | 4 => -(37440*h^2*m^3+123072*h^2*m^2-74880*h^2*m-246144*h^2-493920*h*m^2+987840*h+276115*m-470596)/55552
  | 5 => -3*h*(3068*m-1387)*(m^2-2)/13888
  | 6 => -3*h*(195*m+641)*(m^2-2)/868
  | 7 => -(56832*h^2*m^3+75072*h^2*m^2-113664*h^2*m-150144*h^2+129360*h*m^2-258720*h-62426*m+21609)/13888
  | 8 => -3*h*(296*m+391)*(m^2-2)/217
  | 9 => 9*(4*m-1)*(m^2-2)/868
  | 10 => 9*(3*m+7)*(m^2-2)/217
  | 11 => -9*(65*m-24)*(m^2-2)/3472
  | 12 => -9*(8*m+29)*(m^2-2)/434
  | 13 => 36*(10*m+13)*(m^2-2)/217
  | 14 => -9*(41*m+106)*(m^2-2)/868
  | 15 => -18*(37*m+45)*(m^2-2)/217
  | 16 => 3*(3068*m-1387)*(m^2-2)/13888
  | 17 => 3*(195*m+641)*(m^2-2)/868
  | 18 => 3*(296*m+391)*(m^2-2)/217
  | 19 => -(480*h*m^2-960*h-8246*m-8351)/256
  | 20 => -7*(29*m+11)/64
  | 21 => (3232*h*m^2-6464*h-42420*m-38997)/512
  | 22 => -3*(120*h*m^2-240*h-266*m-1183)/128
  | 23 => -(96*h*m^2-192*h-112*m+91)/16
  | _ => .lit 0
set_option maxHeartbeats 1600000 in
private def c4 (m h:P) : ℕ→P
  | 0 => -(36*h*m^2-72*h-1197*m-35)/128
  | 1 => (584*h*m^2-1168*h-301*m+217)/32
  | 2 => (384*h^2*m^3-480*h^2*m^2-768*h^2*m+960*h^2-281904*h*m^2+563808*h+3086069*m+2491601)/14336
  | 3 => -(288*h^2*m^3-192*h^2*m^2-576*h^2*m+384*h^2-13272*h*m^2+26544*h+22197*m+129605)/1792
  | 4 => (768*h^2*m^3+384*h^2*m^2-1536*h^2*m-768*h^2-15792*h*m^2+31584*h+15190*m-11515)/448
  | 5 => -(-9*(4*m-1)*(m^2-2)/868)
  | 6 => -(-9*(3*m+7)*(m^2-2)/217)
  | 7 => -(9*(65*m-24)*(m^2-2)/3472)
  | 8 => -(9*(8*m+29)*(m^2-2)/434)
  | 9 => -(-36*(10*m+13)*(m^2-2)/217)
  | 10 => -(9*(41*m+106)*(m^2-2)/868)
  | 11 => -(18*(37*m+45)*(m^2-2)/217)
  | 12 => -(-3*(3068*m-1387)*(m^2-2)/13888)
  | 13 => -(-3*(195*m+641)*(m^2-2)/868)
  | 14 => -(-3*(296*m+391)*(m^2-2)/217)
  | _ => .lit 0
private def cEntry (n:ℕ):P := if n<24 then c0 .m .h (n-0) else if n<48 then c1 .m .h (n-24) else if n<72 then c2 .m .h (n-48) else if n<96 then c3 .m .h (n-72) else c4 .m .h (n-96)
private def mEnt0 : Matrix (Fin 10) (Fin 10) ℕ := !![1,0,2,3,4,5,0,0,0,0;
    0,1,6,7,8,9,0,0,0,0;
    0,0,1,0,0,0,0,0,0,0;
    0,0,0,1,0,0,0,0,0,0;
    0,0,0,0,1,0,0,0,0,0;
    0,0,0,0,0,1,0,0,0,0;
    0,0,10,0,0,0,1,0,0,0;
    0,0,0,10,0,0,0,1,0,0;
    0,0,0,0,10,0,0,0,1,0;
    0,0,0,0,0,10,0,0,0,1]
private def mEnt1 : Matrix (Fin 10) (Fin 10) ℕ := !![1,0,11,12,13,14,0,0,0,0;
    0,1,15,16,17,18,0,0,0,0;
    0,0,1,0,0,0,0,0,0,0;
    0,0,0,1,0,0,0,0,0,0;
    0,0,0,0,1,0,0,0,0,0;
    0,0,0,0,0,1,0,0,0,0;
    0,0,19,0,0,0,1,0,0,0;
    0,0,0,19,0,0,0,1,0,0;
    0,0,0,0,19,0,0,0,1,0;
    0,0,0,0,0,19,0,0,0,1]
private def mEnt2 : Matrix (Fin 10) (Fin 10) ℕ := !![1,0,0,0,0,0,0,0,0,0;
    0,1,0,0,0,0,0,0,0,0;
    0,0,1,0,0,0,0,0,0,0;
    0,0,0,1,0,0,0,0,0,0;
    0,0,0,0,1,0,0,0,0,0;
    0,0,0,0,0,1,0,0,0,0;
    0,0,0,0,0,0,1,0,0,0;
    0,0,0,0,0,0,0,1,0,0;
    0,0,0,0,0,0,0,0,1,0;
    0,0,0,0,0,0,0,0,0,1]
private def mEnt3 : Matrix (Fin 10) (Fin 10) ℕ := !![20,21,0,0,0,0,0,0,0,0;
    21,22,0,0,0,0,0,0,0,0;
    0,0,23,24,25,26,27,28,29,30;
    0,0,24,31,32,33,28,34,35,36;
    0,0,25,32,37,38,29,35,39,40;
    0,0,26,33,38,41,30,36,40,42;
    0,0,27,28,29,30,43,44,45,46;
    0,0,28,34,35,36,44,47,48,49;
    0,0,29,35,39,40,45,48,50,51;
    0,0,30,36,40,42,46,49,51,52]
private def mEnt4 : Matrix (Fin 10) (Fin 10) ℕ := !![20,21,53,54,55,56,0,0,0,0;
    21,22,57,58,59,60,0,0,0,0;
    0,0,61,62,63,64,65,66,67,68;
    0,0,62,69,70,71,66,72,73,74;
    0,0,63,70,75,76,67,73,77,78;
    0,0,64,71,76,79,68,74,78,80;
    0,0,0,0,0,0,81,82,83,84;
    0,0,0,0,0,0,82,85,86,87;
    0,0,0,0,0,0,83,86,88,89;
    0,0,0,0,0,0,84,87,89,90]
private def mEnt5 : Matrix (Fin 10) (Fin 10) ℕ := !![1,0,0,0,0,0,0,0,0,0;
    0,1,0,0,0,0,0,0,0,0;
    2,6,1,0,0,0,10,0,0,0;
    3,7,0,1,0,0,0,10,0,0;
    4,8,0,0,1,0,0,0,10,0;
    5,9,0,0,0,1,0,0,0,10;
    0,0,0,0,0,0,1,0,0,0;
    0,0,0,0,0,0,0,1,0,0;
    0,0,0,0,0,0,0,0,1,0;
    0,0,0,0,0,0,0,0,0,1]
private def mEnt6 : Matrix (Fin 10) (Fin 10) ℕ := !![20,21,53,54,55,56,0,0,0,0;
    21,22,57,58,59,60,0,0,0,0;
    53,57,91,92,93,94,0,0,0,0;
    54,58,92,95,96,97,0,0,0,0;
    55,59,93,96,98,99,0,0,0,0;
    56,60,94,97,99,100,0,0,0,0;
    0,0,0,0,0,0,101,102,103,104;
    0,0,0,0,0,0,102,105,106,107;
    0,0,0,0,0,0,103,106,108,109;
    0,0,0,0,0,0,104,107,109,110]
private def productEntry (X Y: Matrix (Fin 10) (Fin 10) ℕ) (i j:Fin 10):P :=
  (.add (.mul (cEntry (X i 0)) (cEntry (Y 0 j))) (.add (.mul (cEntry (X i 1)) (cEntry (Y 1 j))) (.add (.mul (cEntry (X i 2)) (cEntry (Y 2 j))) (.add (.mul (cEntry (X i 3)) (cEntry (Y 3 j))) (.add (.mul (cEntry (X i 4)) (cEntry (Y 4 j))) (.add (.mul (cEntry (X i 5)) (cEntry (Y 5 j))) (.add (.mul (cEntry (X i 6)) (cEntry (Y 6 j))) (.add (.mul (cEntry (X i 7)) (cEntry (Y 7 j))) (.add (.mul (cEntry (X i 8)) (cEntry (Y 8 j))) (.mul (cEntry (X i 9)) (cEntry (Y 9 j))))))))))))
set_option maxHeartbeats 1500000 in
private theorem mEnt0_eq (m h:F) (i j:Fin 10):(S m h) i j =(cEntry (mEnt0 i j)).val m h:=by
  fin_cases i <;> (fin_cases j <;> rfl)
set_option maxHeartbeats 1500000 in
private theorem mEnt1_eq (m h:F) (i j:Fin 10):(Sinv m h) i j =(cEntry (mEnt1 i j)).val m h:=by
  fin_cases i <;> (fin_cases j <;> rfl)
set_option maxHeartbeats 1500000 in
private theorem mEnt2_eq (m h:F) (i j:Fin 10):(1:Mat F) i j =(cEntry (mEnt2 i j)).val m h:=by
  fin_cases i <;> (fin_cases j <;> rfl)
set_option maxRecDepth 42000 in
private theorem eq_invR : ∀ i j, (productEntry mEnt0 mEnt1 i j).same (cEntry (mEnt2 i j)) := by decide +kernel
theorem invR (m h:F):S m h*Sinv m h=1:=by
  ext i j
  rw [dotSum]; simp only [mEnt0_eq m h,mEnt1_eq m h,mEnt2_eq m h]
  exact P.equal_of_same m h _ _ (eq_invR i j)
set_option maxRecDepth 42000 in
private theorem eq_invL : ∀ i j, (productEntry mEnt1 mEnt0 i j).same (cEntry (mEnt2 i j)) := by decide +kernel
theorem invL (m h:F):Sinv m h*S m h=1:=by
  ext i j
  rw [dotSum]; simp only [mEnt1_eq m h,mEnt0_eq m h,mEnt2_eq m h]
  exact P.equal_of_same m h _ _ (eq_invL i j)
set_option maxHeartbeats 1500000 in
private theorem mEnt3_eq (m h:F) (i j:Fin 10):(right m h) i j =(cEntry (mEnt3 i j)).val m h:=by
  fin_cases i <;> (fin_cases j <;> rfl)
set_option maxHeartbeats 1500000 in
private theorem mEnt4_eq (m h:F) (i j:Fin 10):(mid m h) i j =(cEntry (mEnt4 i j)).val m h:=by
  fin_cases i <;> (fin_cases j <;> rfl)
set_option maxRecDepth 42000 in
private theorem eq_mid_ok : ∀ i j, (productEntry mEnt3 mEnt0 i j).same (cEntry (mEnt4 i j)) := by decide +kernel
theorem mid_ok (m h:F):right m h*S m h=mid m h:=by
  ext i j
  rw [dotSum]; simp only [mEnt3_eq m h,mEnt0_eq m h,mEnt4_eq m h]
  exact P.equal_of_same m h _ _ (eq_mid_ok i j)
set_option maxHeartbeats 1500000 in
private theorem mEnt5_eq (m h:F) (i j:Fin 10):((S m h)ᵀ) i j =(cEntry (mEnt5 i j)).val m h:=by
  fin_cases i <;> (fin_cases j <;> rfl)
set_option maxHeartbeats 1500000 in
private theorem mEnt6_eq (m h:F) (i j:Fin 10):(left m h) i j =(cEntry (mEnt6 i j)).val m h:=by
  fin_cases i <;> (fin_cases j <;> rfl)
set_option maxRecDepth 42000 in
private theorem eq_left_ok : ∀ i j, (productEntry mEnt5 mEnt4 i j).same (cEntry (mEnt6 i j)) := by decide +kernel
theorem left_ok (m h:F):(S m h)ᵀ*mid m h=left m h:=by
  ext i j
  rw [dotSum]; simp only [mEnt5_eq m h,mEnt4_eq m h,mEnt6_eq m h]
  exact P.equal_of_same m h _ _ (eq_left_ok i j)
theorem congruence (m h:F):(S m h)ᵀ*right m h*S m h=left m h:=by rw [mul_assoc,mid_ok,left_ok]
end MO430497.SchurTransport
end

-- MatrixBlockForm
section
namespace MO430497.MatrixBlockForm
open Matrix SepticPencil SepticSchur SchurTransport
variable {F:Type*} [Field F] [CharZero F]
variable {a b:ℕ}
private noncomputable def split :(Fin (a+b)→F)≃ₗ[F](Fin a→F)×(Fin b→F) where
  toFun x:=(fun i=>x (Fin.castAdd b i),fun i=>x (Fin.natAdd a i))
  invFun x:=Fin.append x.1 x.2
  left_inv x:=by funext i;refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  right_inv x:=by ext i <;> simp
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
noncomputable def block (A:Matrix (Fin a) (Fin a) F) (B:Matrix (Fin b) (Fin b) F) (C:Matrix (Fin (a+b)) (Fin (a+b)) F)
    (c00:∀ i j,C (Fin.castAdd b i) (Fin.castAdd b j)=A i j)
    (c01:∀ i j,C (Fin.castAdd b i) (Fin.natAdd a j)=0)
    (c10:∀ i j,C (Fin.natAdd a i) (Fin.castAdd b j)=0)
    (c11:∀ i j,C (Fin.natAdd a i) (Fin.natAdd a j)=B i j):
    C.toQuadraticForm'.IsometryEquiv (A.toQuadraticForm'.prod B.toQuadraticForm'):=by
  refine ⟨split,?_⟩
  intro x
  change Matrix.toLinearMap₂' F A (fun i=>x (Fin.castAdd b i)) (fun i=>x (Fin.castAdd b i))+Matrix.toLinearMap₂' F B (fun i=>x (Fin.natAdd a i)) (fun i=>x (Fin.natAdd a i))=Matrix.toLinearMap₂' F C x x
  simp only [Matrix.toLinearMap₂'_apply,Fin.sum_univ_add,c00,c01,c10,c11,smul_zero,Finset.sum_const_zero,add_zero,zero_add]
noncomputable def leftIso (m h:F):
    (left m h).toQuadraticForm'.IsometryEquiv ((B m h).toQuadraticForm'.prod (-T2 m).toQuadraticForm'):=by
  apply block (a:=6) (b:=4)
  · intro i j;simp [left]
  · intro i j;simp [left]
  · intro i j;simp [left]
  · intro i j;simp [left]
noncomputable def rightIso (m h:F):
    (right m h).toQuadraticForm'.IsometryEquiv ((J m).toQuadraticForm'.prod (L0 m+h • L m).toQuadraticForm'):=by
  apply block (a:=2) (b:=8)
  · intro i j;simp [right] <;> split_ifs <;> first | rfl | omega
  · intro i j;simp [right] <;> split_ifs <;> first | rfl | omega
  · intro i j;simp [right] <;> split_ifs <;> first | rfl | omega
  · intro i j;simp [right] <;> split_ifs <;> first | rfl | omega
noncomputable def both (m h:F):
    ((B m h).toQuadraticForm'.prod (-T2 m).toQuadraticForm').IsometryEquiv ((J m).toQuadraticForm'.prod (L0 m+h • L m).toQuadraticForm'):=by
  let U:Units (Mat F):=⟨S m h,Sinv m h,invR m h,invL m h⟩
  exact ((leftIso m h).symm.trans (KrylovIso.congr (S m h) _ _ U.isUnit (congruence m h))).trans (rightIso m h)
end MO430497.MatrixBlockForm
end

-- MatrixTensorDescent
section
namespace MO430497.MatrixTensorDescent
open Matrix TensorProduct CliffordAlgebra QuadraticAlgebra QuadraticScalarDescent BaseMatrixIso
open scoped TensorProduct
variable {F i:Type*} [Field F] [CharZero F] [Fintype i] [DecidableEq i] (a:F) [Fact (∀ x:F,x^2≠a+0*x)] [Invertible (2:F)]
private abbrev S:=D a
private abbrev s:S a≃+*S a:=starRingAut
private theorem onF (v:F):s a (algebraMap F _ v)=algebraMap F _ v:=by ext <;> simp [s,starRingAut_apply]
private abbrev incl (A:Type*) [Ring A] [Algebra F A]:A→ₐ[F] (S a⊗[F]A):=Algebra.TensorProduct.includeRight
private abbrev q (M:Matrix i i F):=M.toQuadraticForm'
private abbrev qD (M:Matrix i i F):=(M.map (algebraMap F (S a))).toQuadraticForm'
theorem fixed (M:Matrix i i F) (u:CliffordAlgebra (qD a M)≃+*CliffordAlgebra (qD a M))
    (uc:∀ t:S a,u (algebraMap (S a) _ t)=algebraMap (S a) _ (s a t))
    (ug:∀ x,u (ι _ x)=ι _ (s a ∘ x)) (v:CliffordAlgebra (q M)):
    u (fromTensor M (incl a _ v))=fromTensor M (incl a _ v):=by
  let e:=fromTensor (D:=S a) M
  change u (e (incl a _ v))=e (incl a _ v)
  induction v using CliffordAlgebra.induction with
  | algebraMap x=>
    rw [AlgHom.commutes,IsScalarTower.algebraMap_apply F (S a) (S a⊗[F]CliffordAlgebra (q M)),AlgEquiv.commutes,uc,onF]
  | ι v=>
    change u (fromTensor M ((1:S a)⊗ₜ[F]ι _ v))=fromTensor M ((1:S a)⊗ₜ[F]ι _ v)
    rw [onPoint,ug];congr 1;funext j
    simp [Function.comp_apply,Algebra.smul_def];exact onF a _
  | add x y hx hy=>simpa only [map_add,hx,hy]
  | mul x y hx hy=>simpa only [map_mul,hx,hy]
theorem active (M:Matrix i i F) (u:CliffordAlgebra (qD a M)≃+*CliffordAlgebra (qD a M))
    (uc:∀ t:S a,u (algebraMap (S a) _ t)=algebraMap (S a) _ (s a t))
    (ug:∀ x,u (ι _ x)=ι _ (s a ∘ x)) (x:S a⊗[F]CliffordAlgebra (q M)):
    fromTensor M (action a _ x)=u (fromTensor M x):=by
  let e:=fromTensor (D:=S a) M
  induction x using TensorProduct.induction_on with
  | zero=>simp
  | add x y hx hy=>simp only [map_add,hx,hy]
  | tmul t v=>
    have ht:conjD a t=s a t:=by ext <;> simp [conjD,s]
    have ht' (w:S a):w⊗ₜ[F]v=algebraMap (S a) (S a⊗[F]CliffordAlgebra (q M)) w *incl a _ v:=by
      change _=algebraMap _ _ w * ((1:S a)⊗ₜ[F]v)
      rw [Algebra.TensorProduct.algebraMap_apply,Algebra.TensorProduct.tmul_mul_tmul];simp
    rw [action,LinearMap.rTensor_tmul,ht,ht',ht']
    rw [map_mul,map_mul,map_mul,AlgEquiv.commutes,AlgEquiv.commutes,uc]
    exact congrArg (fun y=>algebraMap (S a) _ (s a t)*y) (fixed a M u uc ug v).symm
end MO430497.MatrixTensorDescent
end

-- DescendMatrixClifford
section
namespace MO430497.DescendMatrixClifford
open TensorProduct CliffordAlgebra QuadraticScalarDescent BaseMatrixIso CliffordGradingTools
open scoped TensorProduct
variable {F i:Type*} [Field F] [CharZero F] [Fintype i] [DecidableEq i] (a:F) [Fact (∀ x:F,x^2≠a+0*x)] [Invertible (2:F)]
private abbrev S:=D a
private abbrev s:S a≃+*S a:=starRingAut
private abbrev q (M:Matrix i i F):=M.toQuadraticForm'
private abbrev qD (M:Matrix i i F):=(M.map (algebraMap F (S a))).toQuadraticForm'
private abbrev incl (A:Type*) [Ring A] [Algebra F A]:A→ₐ[F] (S a⊗[F]A):=Algebra.TensorProduct.includeRight
private theorem underInv (M:Matrix i i F) (x:CliffordAlgebra (q M)):
    fromTensor M (incl a _ (involute x))=involute (fromTensor M (incl a _ x)):=by
  induction x using CliffordAlgebra.induction with
  | algebraMap t=>rw [AlgHom.commutes,AlgHom.commutes,IsScalarTower.algebraMap_apply F (S a) (S a⊗[F]CliffordAlgebra (q M)),AlgEquiv.commutes,AlgHom.commutes]
  | ι x=>
    change fromTensor M (incl a _ (involute (ι _ x)))=involute (fromTensor M ((1:S a)⊗ₜ[F]ι _ x))
    rw [onPoint,CliffordAlgebra.involute_ι,CliffordAlgebra.involute_ι,map_neg,map_neg]
    congr 1;exact onPoint M 1 x
  | add x y hx hy=>simp only [map_add,hx,hy]
  | mul x y hx hy=>simp only [map_mul,hx,hy]
theorem descend (M N:Matrix i i F) (j:CliffordAlgebra (qD a M)≃ₐ[S a]CliffordAlgebra (qD a N))
    (u:CliffordAlgebra (qD a M)≃+*CliffordAlgebra (qD a M))
    (v:CliffordAlgebra (qD a N)≃+*CliffordAlgebra (qD a N))
    (hj:Gr j) (uc:∀ t:S a,u (algebraMap (S a) _ t)=algebraMap (S a) _ (s a t))
    (vc:∀ t:S a,v (algebraMap (S a) _ t)=algebraMap (S a) _ (s a t))
    (ug:∀ x,u (ι _ x)=ι _ (s a ∘ x)) (vg:∀ x,v (ι _ x)=ι _ (s a ∘ x))
    (jv:∀ x,j (u x)=v (j x)):
    ∃ g:CliffordAlgebra (q M)≃ₐ[F]CliffordAlgebra (q N),Gr g:=by
  let A:=fromTensor (D:=S a) M
  let B:=fromTensor (D:=S a) N
  let e:=(A.trans j).trans B.symm
  have eq (x:S a⊗[F]CliffordAlgebra (q M)):e (action a _ x)=action a _ (e x):=by
    apply B.injective
    change B (B.symm (j (A (action a _ x))))=B (action a _ (B.symm (j (A x))))
    rw [B.apply_symm_apply,MatrixTensorDescent.active a M u uc ug, jv,MatrixTensorDescent.active a N v vc vg,B.apply_symm_apply]
  let g:=QuadraticScalarDescent.descend a e eq
  have extg x:B (incl a _ (g x))=j (A (incl a _ x)):=by
    rw [show incl a _ (g x)=e (incl a _ x) from descend_include a e eq x]
    exact B.apply_symm_apply _
  refine ⟨g,?_⟩
  apply DFunLike.ext;intro x
  change involute (g x)=g (involute x)
  apply QuadraticScalarDescent.inject_include a
  apply B.injective
  rw [underInv,extg,extg,underInv]
  exact DFunLike.congr_fun hj _
end MO430497.DescendMatrixClifford
end

-- ConjugateTraceCoordinates
section
namespace MO430497.ConjugateTraceCoordinates
open BranchCoordinates (evalAt)
open BranchTransfer BranchMoments TracePairIsometry TraceBlockGeometry ActualTraceBranch SepticPencil
variable {F:Type*} [Field F] [CharZero F] (s:F≃+*F) (a b:F)
def fieldMap (x:T a):T b:=⟨s x.re,s x.im⟩
theorem mapadd (x y:T a):fieldMap s a b (x+y)=fieldMap s a b x+fieldMap s a b y:=by ext <;> simp [fieldMap]
theorem mapsmul (t:F) (x:T a):fieldMap s a b (t•x)=s t•fieldMap s a b x:=by ext <;> simp [fieldMap]
theorem mapmul (hab:s a=b) (x y:T a):fieldMap s a b (x*y)=fieldMap s a b x*fieldMap s a b y:=by ext <;> simp [fieldMap,hab]
theorem maptwo:fieldMap s a b 2=2:=by ext <;> change s _ = _ <;> first | exact map_ofNat s 2 | exact map_zero s
theorem maptrace (x:T a):tr b (fieldMap s a b x)=s (tr a x):=by simp [fieldMap,tr,map_ofNat]
theorem mapcoeff [Fact (∀ x:F,x^2≠a+0*x)] [Fact (∀ x:F,x^2≠b+0*x)]
    (m w:F) (i:Fin 3):fieldMap s a b (coeff a m w i)=coeff b (s m) (s w) i:=by
  have evh:s (ev m w i)=ev (s m) (s w) i:=by fin_cases i <;> simp [ev, Matrix.cons_val,map_div₀,map_ofNat] <;> rfl
  have odh:s (od m w i)=od (s m) (s w) i:=by fin_cases i <;> simp [od, Matrix.cons_val,map_div₀,map_ofNat] <;> rfl
  ext <;> simp [fieldMap,coeff,X0,X1,d,evh,odh,map_ofNat]
theorem maptwist (h:F) (hab:s a=b):fieldMap s a b (twist a h)=twist b (s h):=by ext <;> simp [fieldMap,twist,hab]
def pairMap (x:T a×T a):T b×T b:=(fieldMap s a b x.1,fieldMap s a b x.2)
theorem mapform [Fact (∀ x:F,x^2≠a+0*x)] [Fact (∀ x:F,x^2≠b+0*x)]
    (m h w:F) (hab:s a=b) (x:T a×T a):
    form b (s m) (s h) (s w) (pairMap s a b x)=s (form a m h w x):=by
  simp only [form,eval,←maptrace s a b,mapmul s a b hab,maptwist s a b h hab]
  congr 2
  unfold BinaryDiscriminant.bin pairMap
  simp only [pow_two,mapadd,mapmul s a b hab,maptwo,mapcoeff]
theorem mapeval (d k:F) (x:Fin 8→F):pairMap s a b (evalAt d k a x)=evalAt (s d) (s k) b (s ∘ x):=by ext <;> simp [pairMap,evalAt,fieldMap]
end MO430497.ConjugateTraceCoordinates
end

-- SemiCliffordIso
section
namespace MO430497.SemiCliffordIso
open CliffordAlgebra
variable {F V W:Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
variable (Q:QuadraticForm F V) (R:QuadraticForm F W) (s:F≃+*F) (f:V→W)
    (ha:∀ x y,f (x+y)=f x+f y) (hs:∀ t x,f (t•x)=s t•f x) (hq:∀ x,R (f x)=s (Q x))
noncomputable def hom :CliffordAlgebra Q→+*CliffordAlgebra R:=
  SemiClifford.lift Q s.toRingHom (fun x=>ι R (f x)) (fun x y=>by rw [ha,map_add])
    (fun t x=>by rw [hs,map_smul];rfl) (fun x=>by rw [ι_sq_scalar,hq];rfl)
@[simp] theorem scal (t:F):hom Q R s f ha hs hq (algebraMap F _ t)=algebraMap F _ (s t):=SemiClifford.onScalar ..
@[simp] theorem gen (v:V):hom Q R s f ha hs hq (ι Q v)=ι R (f v):=SemiClifford.onGenerator ..
variable (g:W→V) (ga:∀ x y,g (x+y)=g x+g y) (gs:∀ t x,g (t•x)=s.symm t•g x)
    (gq:∀ x,Q (g x)=s.symm (R x)) (gf:∀ x,g (f x)=x) (fg:∀ x,f (g x)=x)
noncomputable def equiv:CliffordAlgebra Q≃+*CliffordAlgebra R where
  __:=hom Q R s f ha hs hq
  invFun:=hom R Q s.symm g ga gs gq
  left_inv x:=by
    have e:(hom R Q s.symm g ga gs gq).comp (hom Q R s f ha hs hq)=RingHom.id _:=by
      apply SemiClifford.unique
      · intro t;simp
      · intro v;simp [gf]
    exact DFunLike.congr_fun e x
  right_inv x:=by
    have e:(hom Q R s f ha hs hq).comp (hom R Q s.symm g ga gs gq)=RingHom.id _:=by
      apply SemiClifford.unique
      · intro t;simp
      · intro v;simp [fg]
    exact DFunLike.congr_fun e x
theorem graded (x:CliffordAlgebra Q):
    hom Q R s f ha hs hq (involute x)=involute (hom Q R s f ha hs hq x):=by
  induction x using CliffordAlgebra.induction with
  | algebraMap x=>simp
  | ι x=>simp
  | mul x y hx hy=>simp [hx,hy]
  | add x y hx hy=>simp [hx,hy]
end MO430497.SemiCliffordIso
end

-- PolarChartIso
section
namespace MO430497.PolarChartIso
open TracePairIsometry BranchTransfer BranchMoments BranchCoordinates TraceBlockGeometry TraceCharacters ActualTraceBranch BinaryDiscriminant SepticPencil TracePolarization
variable {F:Type*} [Field F] [CharZero F] (a b:F) [Fact (∀ x:F,x^2≠a+0*x)] [Fact (∀ x:F,x^2≠b+0*x)]
theorem isometry (m h w:F) (hw:w^2=7) (ha:a≠0) (hb:b≠0) (hd:d m≠0)
    (ex:a*d m=kap w) (ey:b*d m=kap (-w)):
    ∃ I:(mat m h).toQuadraticForm'.IsometryEquiv ((form a m h w).prod (form b m h (-w))), ∀ x,I x=(evalAt (d m) (kap w) a x,evalAt (d m) (kap (-w)) b x):=by
  letI:Invertible (2:F):=invertibleOfNonzero two_ne_zero
  have hk:kap w≠kap (-w):=by
    intro e
    have W:w=0:=by unfold kap at e;linear_combination -864/17150*e
    rw [W,zero_pow (by decide)] at hw;norm_num at hw
  let C:=chinese (d m) (kap w) (kap (-w)) a b hd hk
  let Qp:=(form a m h w).prod (form b m h (-w))
  have eq:LinearMap.toMatrix₂' F ((Qp.comp C.toLinearMap).associated)=mat m h:=by
    ext i j;rw [LinearMap.toMatrix₂'_apply]
    rw [show (Qp.comp C.toLinearMap).associated=(Qp.associated).compl₁₂ C.toLinearMap C.toLinearMap from QuadraticMap.associated_comp F Qp C.toLinearMap]
    exact (by
      change Qp.associated (C (Pi.single i 1)) (C (Pi.single j 1))=_
      exact entry a b m h w hw ha hb ex ey i j)
  refine ⟨⟨C,?_⟩,fun _=>rfl⟩
  intro x
  rw [←eq]
  change Qp (C x)=((Matrix.toLinearMap₂' F (LinearMap.toMatrix₂' F ((Qp.comp C.toLinearMap).associated))) x x)
  rw [Matrix.toLinearMap₂'_toMatrix']
  exact ((Qp.comp C.toLinearMap).associated_eq_self_apply ℕ x).symm
end MO430497.PolarChartIso
end

-- BranchConjugacy
section
namespace MO430497.BranchConjugacy
open ConjugateTraceCoordinates BranchTransfer TracePairIsometry CliffordAlgebra
variable {F:Type*} [Field F] [CharZero F] (s:F≃+*F) (a b:F)
variable [Fact (∀ x:F,x^2≠a+0*x)] [Fact (∀ x:F,x^2≠b+0*x)]
private abbrev V (a:F):=T a×T a
private theorem addp (x y:V a):pairMap s a b (x+y)=pairMap s a b x+pairMap s a b y:=by ext1 <;> apply mapadd
private theorem smp (c:F) (x:V a):pairMap s a b (c•x)=s c•pairMap s a b x:=by ext1 <;> apply mapsmul
private theorem invp (x:V a):pairMap s.symm b a (pairMap s a b x)=x:=by ext <;> simp [pairMap,fieldMap]
private theorem revp (x:V b):pairMap s a b (pairMap s.symm b a x)=x:=by ext <;> simp [pairMap,fieldMap]
theorem Conj (m h w:F) (hab:s a=b) (hm:s m=m) (hh:s h=h) (hw:s w= -w):
    ∃ E:CliffordAlgebra (form a m h w)≃+*CliffordAlgebra (form b m h (-w)),
     (∀ t:F,E (algebraMap F _ t)=algebraMap F _ (s t)) ∧
     (∀ t:F,E.symm (algebraMap F _ t)=algebraMap F _ (s.symm t)) ∧
     (∀ x:V a,E (ι _ x)=ι _ (pairMap s a b x)) ∧
     (∀ x:V b,E.symm (ι _ x)=ι _ (pairMap s.symm b a x)) ∧
     (∀ x,E (involute x)=involute (E x)) ∧
     (∀ x,E.symm (involute x)=involute (E.symm x)):=by
  have hq (x:V a):form b m h (-w) (pairMap s a b x)=s (form a m h w x):=by
    simpa only [hm,hh,hw] using mapform s a b m h w hab x
  have gq (x:V b):form a m h w (pairMap s.symm b a x)=s.symm (form b m h (-w) x):=by
    apply s.injective;rw [s.apply_symm_apply,←hq,revp]
  let E:=SemiCliffordIso.equiv (form a m h w) (form b m h (-w)) s (pairMap s a b) (addp s a b) (smp s a b) hq (pairMap s.symm b a) (addp s.symm b a) (smp s.symm b a) gq (invp s a b) (revp s a b)
  exact ⟨E,SemiCliffordIso.scal _ _ s (pairMap s a b) (addp s a b) (smp s a b) hq,
    SemiCliffordIso.scal _ _ s.symm (pairMap s.symm b a) (addp s.symm b a) (smp s.symm b a) gq,
    SemiCliffordIso.gen _ _ s (pairMap s a b) (addp s a b) (smp s a b) hq,
    SemiCliffordIso.gen _ _ s.symm (pairMap s.symm b a) (addp s.symm b a) (smp s.symm b a) gq,
    SemiCliffordIso.graded _ _ s (pairMap s a b) (addp s a b) (smp s a b) hq,
    SemiCliffordIso.graded _ _ s.symm (pairMap s.symm b a) (addp s.symm b a) (smp s.symm b a) gq⟩
end MO430497.BranchConjugacy
end

-- BranchSwap
section
namespace MO430497.BranchSwap
open CliffordAlgebra
variable {F V W:Type*} [Field F] [CharZero F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
variable (Q:QuadraticForm F V) (R:QuadraticForm F W) (s:F≃+*F) (hs:s.symm=s)
variable (f:V→W) (g:W→V) (fa:∀ x y,f (x+y)=f x+f y) (ga:∀ x y,g (x+y)=g x+g y)
    (fs:∀ t x,f (t•x)=s t•f x) (gs:∀ t x,g (t•x)=s t•g x)
    (fq:∀ x,R (f x)=s (Q x)) (gq:∀ x,Q (g x)=s (R x)) (gf:∀ x,g (f x)=x) (fg:∀ x,f (g x)=x)
include hs fa ga fs gs fq gq gf fg in
theorem action :
    ∃ u:CliffordAlgebra (Q.prod R)≃+*CliffordAlgebra (Q.prod R),
      (∀ t:F,u (algebraMap F _ t)=algebraMap F _ (s t)) ∧
      (∀ x:V×W,u (ι _ x)=ι _ (g x.2,f x.1)):=by
  let B:V×W→V×W:=fun x=>(g x.2,f x.1)
  have ha x y:B (x+y)=B x+B y:=by ext1 <;> first | apply ga | apply fa
  have hS t x:B (t•x)=s t•B x:=by ext1 <;> first | apply gs | apply fs
  have hQ x:(Q.prod R) (B x)=s ((Q.prod R) x):=by
    change Q (g x.2)+R (f x.1)=s (Q x.1+R x.2);rw [fq,gq,map_add,add_comm]
  have hin x:B (B x)=x:=by ext1 <;> first | apply gf | apply fg
  let u:=SemiCliffordIso.equiv (Q.prod R) (Q.prod R) s B ha hS hQ B ha (by rw [hs];exact hS) (by rw [hs];exact hQ) hin hin
  exact ⟨u,SemiCliffordIso.scal _ _ s B ha hS hQ,SemiCliffordIso.gen _ _ s B ha hS hQ⟩
theorem map_left (u:CliffordAlgebra (Q.prod R)≃+*CliffordAlgebra (Q.prod R))
    (a:CliffordAlgebra Q≃+*CliffordAlgebra R)
    (u0:∀ t:F,u (algebraMap F _ t)=algebraMap F _ (s t))
    (u1:∀ x:V×W,u (ι _ x)=ι _ (g x.2,f x.1))
    (a0:∀ t:F,a (algebraMap F _ t)=algebraMap F _ (s t))
    (a1:∀ x:V,a (ι _ x)=ι _ (f x)) (g0:g 0=0) (x:CliffordAlgebra Q):
    u (map (.inl Q R) x)=map (.inr Q R) (a x):=by
  induction x using CliffordAlgebra.induction with
  | algebraMap t=>rw [AlgHom.commutes,u0,a0,AlgHom.commutes]
  | ι x=>rw [map_apply_ι,u1,a1,map_apply_ι];congr 1;exact Prod.ext g0 rfl
  | add x y hx hy=>simp [hx,hy]
  | mul x y hx hy=>simp [hx,hy]
theorem map_right (u:CliffordAlgebra (Q.prod R)≃+*CliffordAlgebra (Q.prod R))
    (a:CliffordAlgebra Q≃+*CliffordAlgebra R)
    (u0:∀ t:F,u (algebraMap F _ t)=algebraMap F _ (s t))
    (u1:∀ x:V×W,u (ι _ x)=ι _ (g x.2,f x.1))
    (a0:∀ t:F,a.symm (algebraMap F _ t)=algebraMap F _ (s t))
    (a1:∀ x:W,a.symm (ι _ x)=ι _ (g x)) (f0:f 0=0) (x:CliffordAlgebra R):
    u (map (.inr Q R) x)=map (.inl Q R) (a.symm x):=by
  induction x using CliffordAlgebra.induction with
  | algebraMap t=>rw [AlgHom.commutes,u0,a0,AlgHom.commutes]
  | ι x=>rw [map_apply_ι,u1,a1,map_apply_ι];congr 1;exact Prod.ext rfl f0
  | add x y hx hy=>simp [hx,hy]
  | mul x y hx hy=>simp [hx,hy]
end MO430497.BranchSwap
end

-- TracePacket
section
namespace MO430497.TracePacket
open BranchConjugacy BranchTransfer ConjugateTraceCoordinates TracePairIsometry CliffordAlgebra
variable {F:Type*} [Field F] [CharZero F] (s:F≃+*F) (a b:F)
variable [Fact (∀ x:F,x^2≠a+0*x)] [Fact (∀ x:F,x^2≠b+0*x)]
abbrev Pa (a:F):=T a×T a
theorem packet (m h w:F) (hs:s.symm=s) (hab:s a=b) (hm:s m=m) (hh:s h=h) (hw:s w= -w):
    let Q:=form a m h w
    let R:=form b m h (-w)
    ∃ (A:CliffordAlgebra Q≃+*CliffordAlgebra R) (U:CliffordAlgebra (Q.prod R)≃+*CliffordAlgebra (Q.prod R)),
      (∀ t:F,A (algebraMap F _ t)=algebraMap F _ (s t)) ∧
      (∀ t:F,A.symm (algebraMap F _ t)=algebraMap F _ (s t)) ∧
      (∀ x,A (involute x)=involute (A x)) ∧
      (∀ x,A.symm (involute x)=involute (A.symm x)) ∧
      (∀ t:F,U (algebraMap F _ t)=algebraMap F _ (s t)) ∧
      (∀ x:Pa a×Pa b,U (ι _ x)=ι _ (pairMap s b a x.2,pairMap s a b x.1)) ∧
      (∀ x,U (map (.inl Q R) x)=map (.inr Q R) (A x)) ∧
      (∀ x,U (map (.inr Q R) x)=map (.inl Q R) (A.symm x)):=by
  dsimp only
  obtain ⟨A,Ac,Ac',Ai,Ai',Ag,Ag'⟩:=Conj s a b m h w hab hm hh hw
  rw [hs] at Ac' Ai'
  let f:=pairMap s a b
  let g:=pairMap s b a
  have ga (x y:Pa b):g (x+y)=g x+g y:=by ext1 <;> apply mapadd
  have fa (x y:Pa a):f (x+y)=f x+f y:=by ext1 <;> apply mapadd
  have gs (c:F) (x:Pa b):g (c•x)=s c•g x:=by ext1 <;> apply mapsmul
  have fs (c:F) (x:Pa a):f (c•x)=s c•f x:=by ext1 <;> apply mapsmul
  have invol (t:F):s (s t)=t:=(congrArg (fun (r:F≃+*F)=>r (s t)) hs.symm).trans (s.symm_apply_apply _) 
  have gf (x:Pa a):g (f x)=x:=by ext <;> simp [g,f,pairMap,fieldMap,invol]
  have fg (x:Pa b):f (g x)=x:=by ext <;> simp [g,f,pairMap,fieldMap,invol]
  have fq (x:Pa a):form b m h (-w) (f x)=s (form a m h w x):=by simpa only [hm,hh,hw] using mapform s a b m h w hab x
  have gq (x:Pa b):form a m h w (g x)=s (form b m h (-w) x):=by rw [←invol (form a m h w (g x)),←fq,fg]
  obtain ⟨U,Uc,Ui⟩:=BranchSwap.action (form a m h w) (form b m h (-w)) s hs f g fa ga fs gs fq gq gf fg
  exact ⟨A,U,Ac,Ac',Ag,Ag',Uc,Ui,BranchSwap.map_left _ _ s f g U A Uc Ui Ac Ai (by ext <;> simp [g,pairMap,fieldMap]),
    BranchSwap.map_right _ _ s f g U A Uc Ui Ac' Ai' (by ext <;> simp [f,pairMap,fieldMap])⟩
end MO430497.TracePacket
end

-- CoherentTraceEquiv
section
namespace MO430497.CoherentTraceEquiv
open TracePairIsometry TracePacket ConjugateTraceCoordinates CliffordAlgebra CliffordGradingTools
variable {F:Type*} [Field F] [CharZero F] (s:F≃+*F) (a b:F)
variable [Fact (∀ x:F,x^2≠a+0*x)] [Fact (∀ x:F,x^2≠b+0*x)]
theorem coherent (m h w:F) (hs:s.symm=s) (hab:s a=b) (hm:s m=m) (hh:s h=h) (hw:s w= -w)
    (f:CliffordAlgebra (form a m h w)≃ₐ[F]CliffordAlgebra (form a m 0 w)) (hf:Gr f):
    let Q:=(form a m h w).prod (form b m h (-w))
    let R:=(form a m 0 w).prod (form b m 0 (-w))
    ∃ (J:CliffordAlgebra Q≃ₐ[F]CliffordAlgebra R) (U:CliffordAlgebra Q≃+*CliffordAlgebra Q) (V:CliffordAlgebra R≃+*CliffordAlgebra R),
      Gr J ∧ (∀ t:F,U (algebraMap F _ t)=algebraMap F _ (s t)) ∧ (∀ t:F,V (algebraMap F _ t)=algebraMap F _ (s t)) ∧
      (∀ x:Pa a×Pa b,U (ι _ x)=ι _ (pairMap s b a x.2,pairMap s a b x.1)) ∧
      (∀ x:Pa a×Pa b,V (ι _ x)=ι _ (pairMap s b a x.2,pairMap s a b x.1)) ∧
      (∀ x,J (U x)=V (J x)):=by
  dsimp only
  obtain ⟨A,U,Ac,Ai,Ag,Ag',Uc,Ug,Ul,Ur⟩:=packet s a b m h w hs hab hm hh hw
  obtain ⟨B,V,Bc,Bi,Bg,Bg',Vc,Vg,Vl,Vr⟩:=packet s a b m 0 w hs hab hm (map_zero _) hw
  have sq (t:F):s (s t)=t:=(congrArg (fun (r:F≃+*F)=>r (s t)) hs.symm).trans (s.symm_apply_apply _)
  let g:=ConjugateGradedPair.conj s s sq A B Ai Bc f
  have eq y:g y=B (f (A.symm y)):=rfl
  have hg:Gr g:=by
    apply DFunLike.ext; intro y
    change involute (g y)=g (involute y)
    rw [eq,eq,←Bg,Ag',show f (involute (A.symm y))=involute (f (A.symm y)) from (DFunLike.congr_fun hf _).symm]
  exact ⟨CliffordGradedPair.equiv f g hf hg,U,V,pair f g hf hg,Uc,Vc,Ug,Vg,
    ConjugateGradedPair.descend U V s Uc Vc A B Ul Ur Vl Vr f g eq hf hg⟩
end MO430497.CoherentTraceEquiv
end

-- ConjugatePencil
section
namespace MO430497.ConjugatePencil
open BranchCoordinates (evalAt)
open CliffordAlgebra BranchTransfer BranchMoments TracePairIsometry TraceBlockGeometry ActualTraceBranch
open ArithmeticSide.UniversalSevenChart SepticPencil ConjugateTraceCoordinates
variable {F:Type*} [Field F] [CharZero F] (s:F≃+*F)
theorem evalswap (m w a b:F) (hm:s m=m) (hw:s w= -w) (x:Fin 8→F):
    (pairMap s b a (evalAt (d m) (kap (-w)) b x),pairMap s a b (evalAt (d m) (kap w) a x))=
      (evalAt (d m) (kap w) a (s ∘ x),evalAt (d m) (kap (-w)) b (s ∘ x)):=by
  rw [mapeval,mapeval]
  simp only [d,kap,map_div₀,map_pow,map_ofNat,map_mul,map_sub,map_neg,hm,hw,neg_neg]
theorem pull {V W:Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] {Q:QuadraticForm F V} {R:QuadraticForm F W}
    (I:Q.IsometryEquiv R) (U:CliffordAlgebra R≃+*CliffordAlgebra R)
    (u0:∀ t:F,U (algebraMap F _ t)=algebraMap F _ (s t))
    (f:V→V) (u1:∀ x:V,U (ι _ (I x))=ι _ (I (f x))):
    let e:=equivOfIsometry I
    let u:=(e.toRingEquiv.trans U).trans e.symm.toRingEquiv
    (∀ t:F,u (algebraMap F _ t)=algebraMap F _ (s t)) ∧ (∀ x:V,u (ι _ x)=ι _ (f x)):=by
  dsimp only;constructor
  · intro t;change (equivOfIsometry I).symm (U (equivOfIsometry I (algebraMap F _ t)))=_
    rw [AlgEquiv.commutes,u0,AlgEquiv.commutes]
  · intro x;change (equivOfIsometry I).symm (U (equivOfIsometry I (ι _ x)))=_
    apply (equivOfIsometry I).injective
    rw [AlgEquiv.apply_symm_apply,equivOfIsometry_apply,map_apply_ι,equivOfIsometry_apply,map_apply_ι]
    exact u1 x
theorem compare (m h w D H:F) (s2:s.symm=s) (hm:s m=m) (hh:s h=h) (hsw:s w= -w)
    (φ:F→+*ℝ) (hn:φ (d m)<0) (hw:w^2=7) (hb:B D H≠0) (hv:ArithmeticSide.UniversalSevenChart.V D H≠0)
    (ha:(d m)*h^2=T D H) (hc:110592*(T D H)^2-5839232*(T D H)+823543≠0):
    let Q:=(mat m h).toQuadraticForm'
    let R:=(mat m 0).toQuadraticForm'
    ∃ (j:CliffordAlgebra Q≃ₐ[F]CliffordAlgebra R) (u:CliffordAlgebra Q≃+*CliffordAlgebra Q) (v:CliffordAlgebra R≃+*CliffordAlgebra R),
      CliffordGradingTools.Gr j ∧ (∀ t:F,u (algebraMap F _ t)=algebraMap F _ (s t)) ∧
      (∀ t:F,v (algebraMap F _ t)=algebraMap F _ (s t)) ∧ (∀ x,u (ι _ x)=ι _ (s ∘ x)) ∧ (∀ x,v (ι _ x)=ι _ (s ∘ x)) ∧
      (∀ x,j (u x)=v (j x)):=by
  classical
  dsimp only
  let a:=kap w/d m
  let b:=kap (-w)/d m
  have hw':(-w)^2=7:=by simpa using hw
  have hd:d m≠0:=by intro e;rw [e,map_zero] at hn;exact lt_irrefl _ hn
  letI:=NonSplitRealBranches.normFact m w φ hn hw
  letI:=NonSplitRealBranches.normFact m (-w) φ hn hw'
  have aa:a≠0:=div_ne_zero (ParameterTraceComparison.kap_ne_zero w hw) hd
  have bb:b≠0:=div_ne_zero (ParameterTraceComparison.kap_ne_zero (-w) hw') hd
  have hab:s a=b:=by simp [a,b,kap,d,map_ofNat,hm,hsw]
  obtain ⟨A,hA⟩:=PolarChartIso.isometry a b m h w hw aa bb hd (div_mul_cancel₀ _ hd) (div_mul_cancel₀ _ hd)
  obtain ⟨B0,hB⟩:=PolarChartIso.isometry a b m 0 w hw aa bb hd (div_mul_cancel₀ _ hd) (div_mul_cancel₀ _ hd)
  obtain ⟨f,hf⟩:=ParameterTraceComparison.actual m h w D H φ hn hw hb hv ha (PencilTraceComparison.nonroot _ _ hw hc)
  have ft:∃ f:CliffordAlgebra (form a m h w)≃ₐ[F]CliffordAlgebra (form a m 0 w),CliffordGradingTools.Gr f:=by
    unfold form;rw [show twist a 0=1 by ext <;> simp [twist] <;> rfl];exact ⟨f,hf⟩
  obtain ⟨f,hf⟩:=ft
  obtain ⟨J,U,V,hJ,Uc,Vc,Ug,Vg,uv⟩:=CoherentTraceEquiv.coherent s a b m h w s2 hab hm hh hsw f hf
  have up:=pull s A U Uc (fun x=>s ∘ x) (by intro x;rw [Ug,hA,hA];exact congrArg (ι _) (evalswap s m w a b hm hsw x))
  have vp:=pull s B0 V Vc (fun x=>s ∘ x) (by intro x;rw [Vg,hB,hB];exact congrArg (ι _) (evalswap s m w a b hm hsw x))
  let e:=equivOfIsometry A
  let f0:=equivOfIsometry B0
  let j:=(e.trans J).trans f0.symm
  refine ⟨j,_,_,CliffordGradingTools.comp _ _ (CliffordGradingTools.comp _ _ (CliffordGradingTools.iso A) hJ) (CliffordGradingTools.iso B0.symm), up.1,vp.1,up.2,vp.2,?_⟩
  intro x
  change f0.symm (J (e (e.symm (U (e x)))))=f0.symm (V (f0 (f0.symm (J (e x)))))
  exact (congrArg (fun y=>f0.symm (J y)) (e.apply_symm_apply _)).trans ((congrArg f0.symm (uv (e x))).trans (congrArg (fun y=>f0.symm (V y)) (f0.apply_symm_apply _).symm))
end MO430497.ConjugatePencil
end

-- SepticScalarIdentities
section
namespace MO430497.SepticScalarIdentities
open BranchMoments ArithmeticSide.UniversalSevenChart
variable {F E:Type*} [Field F] [Field E] [CharZero F] [CharZero E] (i:F→+*E)
theorem moments_map (m h:F) (v:Fin 3) (w:Fin 7):i (moments m h v w)=moments (i m) (i h) v w:=by
  fin_cases v <;> fin_cases w <;> simp [moments,Matrix.cons_val,map_ofNat,map_div₀] <;> rfl
theorem matrix_map (m h:F):(mat m h).map i=mat (i m) (i h):=by ext r s; exact moments_map i m h _ _
theorem maps_B (x y:F):i (B x y)=B (i x) (i y):=by simp only [B,remnant,map_add,map_mul,map_pow,map_ofNat,map_one]
theorem maps_V (x y:F):i (V x y)=V (i x) (i y):=by simp only [V,map_add,map_mul,map_pow,map_ofNat,map_one,map_sub]
theorem maps_T (x y:F):i (T x y)=T (i x) (i y):=by simp only [T,S0,map_mul,map_div₀,map_pow,map_ofNat,maps_V,maps_B]
end MO430497.SepticScalarIdentities
end

-- OddRealSevenBase
section
namespace MO430497.OddRealSevenBase
open QuadraticAlgebra
variable (F:Type*) [Field F] [CharZero F] [Algebra ℚ F] [FiniteDimensional ℚ F]
theorem seven (h:Odd (Module.finrank ℚ F)):Fact (∀ x:F,x^2≠7+0*x):=by
  obtain ⟨n,hn⟩:=h
  refine ⟨fun x hx=>?_⟩
  have he:x^2=7:=by simpa using hx
  have H:(Algebra.norm ℚ x)^2=(7:ℚ)^(2*n+1):=by
    rw [←map_pow,he,show (7:F)=(7:ℕ) by norm_num,Algebra.norm_natCast,hn];rfl
  have z:((7:ℚ)^n)^2≠0:=pow_ne_zero 2 (pow_ne_zero _ (by norm_num))
  have y:(Algebra.norm ℚ x/(7:ℚ)^n)^2=7:=by
    rw [div_pow,H,pow_succ,Nat.mul_comm 2 n,pow_mul];field_simp <;> ring
  have bad:IsSquare (7:ℚ):=⟨_,by rw [←pow_two];exact y.symm⟩
  have n7:¬IsSquare (7:ℕ):=(Nat.Prime.prime (by norm_num : (7:ℕ).Prime)).not_isSquare
  exact n7 ((Rat.isSquare_natCast_iff (n:=7)).mp bad)
theorem realPlace (φ:F→+*ℝ):
    ∃ ψ:QuadraticAlgebra F 7 0→+*ℝ,∀ x:F,ψ (algebraMap F _ x)=φ x:=by
  letI:Algebra F ℝ:=φ.toAlgebra
  let τ:=QuadraticAlgebra.lift (R:=F) (a:=(7:F)) (b:=0) (A:=ℝ)
    ⟨Real.sqrt 7,by
      rw [Real.mul_self_sqrt (by norm_num)]
      simp only [Algebra.smul_def,mul_one, map_ofNat,map_zero,zero_mul,add_zero]⟩
  exact ⟨τ.toRingHom,fun x=>τ.commutes x⟩
end MO430497.OddRealSevenBase
end

-- RationalPencilClifford
section
namespace MO430497.RationalPencilClifford
open BranchMoments ArithmeticSide.UniversalSevenChart QuadraticAlgebra SepticPencil
variable {F:Type*} [Field F] [CharZero F]
theorem compare [Algebra ℚ F] [FiniteDimensional ℚ F] (m h D H:F) [Fact (∀ x:F,x^2≠7+0*x)] (φ:F→+*ℝ) (hn:φ (d m)<0)
    (hb:B D H≠0) (hv:V D H≠0) (ha:(d m)*h^2=T D H)
    (hc:110592*(T D H)^2-5839232*(T D H)+823543≠0):
    ∃ j:CliffordAlgebra ((mat m h).toQuadraticForm')≃ₐ[F]CliffordAlgebra ((mat m 0).toQuadraticForm'),CliffordGradingTools.Gr j:=by
  letI:Invertible (2:F):=invertibleOfNonzero two_ne_zero
  let L:=QuadraticAlgebra F 7 0
  let i:F→+*L:=algebraMap F _
  let s:L≃+*L:=starRingAut
  let w:L:=QuadraticAlgebra.omega
  have sj (x:F):s (i x)=i x:=by ext <;> simp [s,i,L,starRingAut_apply]
  have sw:s w= -w:=by ext <;> simp [s,w,L,omega]
  have s2:s.symm=s:=by apply RingEquiv.ext;intro x;rfl
  have ww:w^2=7:=by rw [pow_two];exact (QuadraticAlgebra.omega_mul_omega_eq_algebraMap (a:=(7:F)) (b:=(0:F))).trans (by simp [L,map_ofNat])
  obtain ⟨ψ,hψ⟩:=OddRealSevenBase.realPlace F φ
  have md:i (d m)=d (i m):=by simp [d,map_ofNat]
  have hn':ψ (d (i m))<0:=by rw [←md];change ψ (algebraMap F _ (d m))<0;rw [hψ];exact hn
  have bb:B (i D) (i H)≠0:=by rw [←SepticScalarIdentities.maps_B];exact (map_ne_zero i).mpr hb
  have vv:V (i D) (i H)≠0:=by rw [←SepticScalarIdentities.maps_V];exact (map_ne_zero i).mpr hv
  have aa:d (i m)*(i h)^2=T (i D) (i H):=by rw [←md,←map_pow,←map_mul,ha,SepticScalarIdentities.maps_T]
  have cc:110592*(T (i D) (i H))^2-5839232*T (i D) (i H)+823543≠0:=by
    simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,SepticScalarIdentities.maps_T] using (map_ne_zero i).mpr hc
  have Y:=ConjugatePencil.compare s (i m) (i h) w (i D) (i H) s2 (sj _) (sj _) sw ψ hn' ww bb vv aa cc
  have Z:mat (i m) (0:L)=(mat m (0:F)).map i:=by simpa only [map_zero] using (SepticScalarIdentities.matrix_map i m 0).symm
  dsimp only at Y
  rw [←SepticScalarIdentities.matrix_map i,Z] at Y
  obtain ⟨j,u,v,hj,uc,vc,ug,vg,jv⟩:=Y
  exact DescendMatrixClifford.descend (7:F) _ _ j u v hj uc vc ug vg jv
end MO430497.RationalPencilClifford
end

-- StableSepticComparison
section
namespace MO430497.StableSepticComparison
open MatrixBlockForm BranchMoments SepticSchur SepticPencil Matrix CliffordAlgebra CliffordGradingTools
open ArithmeticSide
variable {F:Type*} [Field F] [CharZero F] [Algebra ℚ F] [FiniteDimensional ℚ F]
private abbrev q {n:ℕ} (M:Matrix (Fin n) (Fin n) F):=M.toQuadraticForm'
theorem compare (m h D H:F) [Fact (∀ x:F,x^2≠7+0*x)] (φ:F→+*ℝ) (hn:φ (d m)<0)
    (hb:UniversalSevenChart.B D H≠0) (hv:UniversalSevenChart.V D H≠0) (ha:(d m)*h^2=UniversalSevenChart.T D H)
    (hc:110592*(UniversalSevenChart.T D H)^2-5839232*(UniversalSevenChart.T D H)+823543≠0):
    ∃ j:CliffordAlgebra ((q (B m h)).prod (q (-T2 m)))≃ₐ[F]CliffordAlgebra ((q (B m 0)).prod (q (-T2 m))),Gr j:=by
  obtain ⟨I,hI⟩:=RationalPencilClifford.compare m h D H φ hn hb hv ha hc
  have hd:d m≠0:=by intro e;rw [e,map_zero] at hn;exact lt_irrefl _ hn
  let U:=KrylovIso.actual m h hd
  let U0:=KrylovIso.actual m 0 hd
  let K:=((equivOfIsometry U.symm).trans I).trans (equivOfIsometry U0)
  have hK:Gr K:=comp _ _ (comp _ _ (iso _) hI) (iso _)
  let idj : CliffordAlgebra (q (J m))≃ₐ[F] CliffordAlgebra (q (J m)) := AlgEquiv.refl
  have hid:Gr idj:=rfl
  let P:=CliffordGradedPair.equiv idj K hid hK
  let A:=MatrixBlockForm.both m h
  let B0:=MatrixBlockForm.both m 0
  exact ⟨((equivOfIsometry A).trans P).trans (equivOfIsometry B0.symm),comp _ _ (comp _ _ (iso _) (pair _ _ hid hK)) (iso _)⟩
end MO430497.StableSepticComparison
end

-- ScaleCliffordActions
section
namespace MO430497.ScaleCliffordActions
open TensorProduct CliffordAlgebra ScaleCliffordTensor QuadraticScalarDescent
open scoped TensorProduct
variable {F V:Type*} [Field F] [CharZero F] [AddCommGroup V] [Module F V] (a:F)
noncomputable def cj:D a→ₐ[F] D a where
  __:=(starRingAut: D a ≃+*D a).toRingHom
  commutes' t:=by ext <;> simp [starRingAut_apply]
def fl (Q:QuadraticForm F V) (b:Bool):CliffordAlgebra Q→ₐ[F]CliffordAlgebra Q:=if b then involute else AlgHom.id _ _
noncomputable def act (Q:QuadraticForm F V) (b:Bool): TP (D a) Q→ₐ[F] TP (D a) Q:=
  Algebra.TensorProduct.map (cj a) (fl Q b)
noncomputable def parity (Q:QuadraticForm F V):TP (D a) Q→ₐ[D a]TP (D a) Q:=Algebra.TensorProduct.lTensor (D a) involute
theorem raw (Q:QuadraticForm F V) (x:TP (D a) Q):act a Q false x=action a _ x:=by
  induction x using TensorProduct.induction_on with
  | zero=>simp
  | add x y hx hy=>simp [hx,hy]
  | tmul t v=>change cj a t⊗ₜ[F]v=conjD a t⊗ₜ[F]v;congr 1;ext <;> simp [cj,conjD,starRingAut_apply]
theorem uniqF (P Q:QuadraticForm F V) {f g:TP (D a) P→ₐ[F]TP (D a) Q}
    (d:∀ t:D a,f (t⊗ₜ[F]1)=g (t⊗ₜ[F]1)) (e:∀ x:V, f ((1:D a)⊗ₜ[F]ι P x)=g ((1:D a)⊗ₜ[F]ι P x)):f=g:=by
  apply Algebra.TensorProduct.ext
  · exact AlgHom.ext d
  · apply CliffordAlgebra.hom_ext;exact LinearMap.ext e
theorem pt1 (P Q:QuadraticForm F V) (w:D a) (hw:∀ x,w*w*algebraMap F (D a) (Q x)=algebraMap F (D a) (P x)) (t:D a):
    mapT P Q w hw (t⊗ₜ[F](1:CliffordAlgebra P))=t⊗ₜ[F](1:CliffordAlgebra Q):=by
  exact (mapT P Q w hw).commutes t
theorem slide (P Q:QuadraticForm F V) (w:D a) (hw:∀ x,w*w*algebraMap F (D a) (Q x)=algebraMap F (D a) (P x))
    (hs:cj a w= -w) (x:TP (D a) P):
    act a Q true (mapT P Q w hw x)=mapT P Q w hw (act a P false x):=by
  suffices he:(act a Q true).comp ((mapT P Q w hw).restrictScalars F)=((mapT P Q w hw).restrictScalars F).comp (act a P false) from DFunLike.congr_fun he x
  apply uniqF
  · intro t
    change act a Q true (mapT P Q w hw (t⊗ₜ[F]1))=mapT P Q w hw (cj a t⊗ₜ[F]fl P false 1)
    rw [pt1,map_one,pt1];change cj a t⊗ₜ[F]fl Q true 1=_;rw [map_one]
  · intro v
    change act a Q true (mapT P Q w hw (1⊗ₜ[F]ι P v))=mapT P Q w hw (cj a 1⊗ₜ[F]fl P false (ι P v))
    rw [point,map_one];change cj a (1*w)⊗ₜ[F]involute (ι Q v)=mapT P Q w hw (1⊗ₜ[F]ι P v)
    rw [point,one_mul,involute_ι,hs,TensorProduct.neg_tmul,TensorProduct.tmul_neg,neg_neg]
theorem parSlide (P Q:QuadraticForm F V) (w:D a) (hw:∀ x,w*w*algebraMap F (D a) (Q x)=algebraMap F (D a) (P x)) (x:TP (D a) P):
    parity a Q (mapT P Q w hw x)=mapT P Q w hw (parity a P x):=by
  suffices he:(parity a Q).comp (mapT P Q w hw)=(mapT P Q w hw).comp (parity a P) from DFunLike.congr_fun he x
  apply ScaleCliffordTensor.uniq;intro v
  change parity a Q (mapT P Q w hw (1⊗ₜ[F]ι P v))=mapT P Q w hw (1⊗ₜ[F]involute (ι P v))
  rw [point,involute_ι,TensorProduct.tmul_neg,map_neg,point];change (1*w)⊗ₜ[F]involute (ι Q v)=_
  rw [involute_ι,TensorProduct.tmul_neg]
end MO430497.ScaleCliffordActions
end

-- ScaleGradedEquiv
section
namespace MO430497.ScaleGradedEquiv
open TensorProduct CliffordAlgebra ScaleCliffordTensor QuadraticScalarDescent CliffordGradingTools
open scoped TensorProduct
open ScaleCliffordActions
variable {F V W:Type*} [Field F] [CharZero F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
variable (a:F) (ha:a≠0)
private abbrev u:= (QuadraticAlgebra.omega:D a)
private abbrev v:= (algebraMap F (D a) a⁻¹)*u a
include ha in
private theorem uv:u a*v a=1:=by
  have hh:u a*u a=algebraMap F (D a) a:=by ext <;> simp [u,QuadraticAlgebra.omega]
  rw [v,mul_left_comm,hh,←map_mul,inv_mul_cancel₀ ha,map_one]
private theorem hu (Q:QuadraticForm F V) (x:V):u a*u a*algebraMap F (D a) (Q x)=algebraMap F (D a) ((a • Q) x):=by
  change _=algebraMap F (D a) (a*Q x)
  rw [map_mul];congr 1;ext <;> simp [u,QuadraticAlgebra.omega]
include ha in
private theorem hv (Q:QuadraticForm F V) (x:V):v a*v a*algebraMap F (D a) ((a • Q) x)=algebraMap F (D a) (Q x):=by
  rw [←hu];linear_combination (v a*u a+1)*algebraMap F (D a) (Q x)*(uv a ha)
noncomputable def e (a:F) (ha:a≠0) (Q:QuadraticForm F V):TP (D a) (a • Q) ≃ₐ[D a] TP (D a) Q:=
  ScaleCliffordTensor.pair _ _ (u a) (v a) (uv a ha) (hu a Q) (hv a ha Q)
private theorem eslide (Q:QuadraticForm F V) (x:TP (D a) (a • Q)):
    act a Q true (e a ha Q x)=e a ha Q (act a (a • Q) false x):=by
  apply slide
  ext <;> simp [cj,u,QuadraticAlgebra.omega,starRingAut_apply]
private theorem epar (Q:QuadraticForm F V) (x:TP (D a) (a • Q)):
    parity a Q (e a ha Q x)=e a ha Q (parity a (a • Q) x):=parSlide a _ _ _ _ _
variable {Q:QuadraticForm F V} {R:QuadraticForm F W}
variable (f:CliffordAlgebra Q≃ₐ[F]CliffordAlgebra R) (hf:Gr f)
private noncomputable def mid:TP (D a) Q ≃ₐ[D a] TP (D a) R:=Algebra.TensorProduct.congr AlgEquiv.refl f
include hf in
private theorem mAct (x:TP (D a) Q):act a R true (mid a f x)=mid a f (act a Q true x):=by
  induction x using TensorProduct.induction_on with
  | zero=>simp
  | add x y hx hy=>simp [hx,hy]
  | tmul t v=>change cj a t⊗ₜ[F]involute (f v)=cj a t⊗ₜ[F]f (involute v);exact congrArg (fun z=>cj a t⊗ₜ[F]z) (DFunLike.congr_fun hf v)
include hf in
private theorem mPar (x:TP (D a) Q):parity a R (mid a f x)=mid a f (parity a Q x):=by
  induction x using TensorProduct.induction_on with
  | zero=>simp
  | add x y hx hy=>simp [hx,hy]
  | tmul t v=>change t⊗ₜ[F]involute (f v)=t⊗ₜ[F]f (involute v);exact congrArg (fun z=>t⊗ₜ[F]z) (DFunLike.congr_fun hf v)
include ha hf in
theorem scaled:∃ t:CliffordAlgebra (a • Q)≃ₐ[F]CliffordAlgebra (a • R),Gr t:=by
  let j:=((e a ha Q).trans (mid a f)).trans (e a ha R).symm
  have eq (x):j (action a _ x)=action a _ (j x):=by
    rw [←raw,←raw];apply (e a ha R).injective
    change e a ha R ((e a ha R).symm (mid a f (e a ha Q (act a (a • Q) false x))))=_
    rw [AlgEquiv.apply_symm_apply,←eslide,←mAct a f hf,←eslide];change _=act a R true (e a ha R ((e a ha R).symm _));rw [AlgEquiv.apply_symm_apply];rfl
  have pg (x):j (parity a (a • Q) x)=parity a (a • R) (j x):=by
    apply (e a ha R).injective
    change e a ha R ((e a ha R).symm (mid a f (e a ha Q (parity a (a • Q) x))))=_
    rw [AlgEquiv.apply_symm_apply,←epar,←mPar a f hf,←epar];change _=parity a R (e a ha R ((e a ha R).symm _));rw [AlgEquiv.apply_symm_apply];rfl
  let t:=QuadraticScalarDescent.descend a j eq
  refine ⟨t,?_⟩;apply DFunLike.ext;intro x
  change involute (t x)=t (involute x)
  apply QuadraticScalarDescent.inject_include a
  have ee y:(1:D a)⊗ₜ[F]t y=j ((1:D a)⊗ₜ[F]y):=descend_include a j eq y
  change (1:D a)⊗ₜ[F]involute (t x)=(1:D a)⊗ₜ[F]t (involute x)
  rw [ee];change parity a (a • R) ((1:D a)⊗ₜ[F]t x)=j (parity a (a • Q) ((1:D a)⊗ₜ[F]x))
  rw [ee,pg]
end MO430497.ScaleGradedEquiv
end

-- ChartParameters
section
namespace MO430497.ArithmeticSide.LiftParameters
open UniversalSevenChart UniversalCRT
open Polynomial
def s {R : Type*} [CommRing R] (z:R) := B (d z) 411122 ^ 2
def w {R : Type*} [CommRing R] (z:R) := d z*(4050*V (d z) 411122 ^ 2)^2
theorem map_s {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (z:R) :
    φ (s z) = s (φ z) := by simp only [s,B,d,remnant,map_pow,map_add,map_mul,map_ofNat,map_one]
theorem map_w {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (z:R) :
    φ (w z) = w (φ z) := by simp only [w,V,d,map_pow,map_add,map_mul,map_ofNat]
theorem formula {F : Type*} [Field F] (z:F) : w z/s z=T (d z) 411122 := by simp only [w,s,T,S0,div_eq_mul_inv,mul_pow,inv_pow]; ring
theorem good31 {F : Type*} [Field F] [CharP F 31] (z:F) :
    s z ≠ 0 ∧ w z / s z = 3 := by
  have hh := fiber31 z
  refine ⟨?_,(formula z).trans hh.2.2⟩
  change B (d z) 411122 ^ 2 ≠ 0
  rw [hh.1]
  apply pow_ne_zero
  simpa only [Nat.cast_ofNat] using ((CharP.cast_eq_zero_iff F 31 6).not.mpr (by decide))
theorem good37 {F : Type*} [Field F] [CharP F 37] (z:F) :
    s z ≠ 0 ∧ w z / s z = 1 := by
  have hh := fiber37 z
  refine ⟨?_,(formula z).trans hh.2.2⟩
  change B (d z) 411122 ^ 2 ≠ 0
  rw [hh.1]
  apply pow_ne_zero
  simpa only [Nat.cast_ofNat] using ((CharP.cast_eq_zero_iff F 37 18).not.mpr (by decide))
end MO430497.ArithmeticSide.LiftParameters
end

-- ArithmeticLower
section
namespace MO430497.CubicOddPlace
open NumberField Finset
open scoped NumberField
theorem exists_place (K : Type*) [Field K] [NumberField K] (hc : Module.finrank ℚ K = 3)
    (ℓ : ℕ) (hℓ : ℓ.Prime) :
    ∃ P : Ideal (𝓞 K), P.IsMaximal ∧ P.LiesOver (Ideal.span {(ℓ:ℤ)}) ∧
       (P.inertiaDeg ℤ = 1 ∨ P.inertiaDeg ℤ = 3) ∧
         Nat.card ((𝓞 K) ⧸ P) = ℓ ^ P.inertiaDeg ℤ := by
  classical
  let q := Ideal.span ({(ℓ:ℤ)}:Set ℤ)
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  haveI : q.IsMaximal := Int.ideal_span_isMaximal_of_prime ℓ
  haveI : q.IsPrime := inferInstance
  let J := q.primesOver (𝓞 K)
  letI : Fintype J := Fintype.ofFinite _
  have tot : ∑ p : J, p.1.ramificationIdx ℤ * p.1.inertiaDeg ℤ = 3 := by
    rw [Ideal.sum_ramification_inertia_eq_finrank,NumberField.RingOfIntegers.rank,hc]
  have existsOdd : ∃ p : J, ¬ 2 ∣ p.1.inertiaDeg ℤ := by
    by_contra! h
    have ht : 2 ∣ ∑ p : J, p.1.ramificationIdx ℤ * p.1.inertiaDeg ℤ :=
      Finset.dvd_sum fun p _ => dvd_mul_of_dvd_right (h p) _
    omega
  obtain ⟨u,hu⟩ := existsOdd
  let P := u.1
  haveI hp : P.IsPrime := u.2.1
  haveI ho : P.LiesOver q := u.2.2
  haveI hm := Ideal.IsMaximal.of_liesOver_isMaximal P q
  have hs : P.ramificationIdx ℤ * P.inertiaDeg ℤ ≤ 3 := (Finset.single_le_sum
    (f:=fun u : J => u.1.ramificationIdx ℤ * u.1.inertiaDeg ℤ)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)).trans_eq tot
  have hle : P.inertiaDeg ℤ ≤ 3 := (Nat.le_mul_of_pos_left _ (P.ramificationIdx_pos ℤ)).trans hs
  have hp0 := P.inertiaDeg_pos ℤ
  change ¬ 2 ∣ P.inertiaDeg ℤ at hu
  refine ⟨P,hm,ho,(by omega),?_⟩
  rw [Ideal.pow_inertiaDeg ℓ P]
  rfl
end MO430497.CubicOddPlace
namespace MO430497.NumberFieldPeriod
open Polynomial NumberField Function
open scoped NumberField
theorem occurs {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L] (hK : Module.finrank ℚ K = 3)
    (p d : ℕ) (hp : p.Prime) (hd : d.Coprime 3)
    (he : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → (p:𝓞 L) ∈ Q →
      ∃ y : (𝓞 L) ⧸ Q, d ∣ minimalPeriod (fun t : (𝓞 L) ⧸ Q => t^p) y) :
    ∃ g : L ≃ₐ[K] L, d ∣ orderOf g := by
  obtain ⟨P,hP,ho,hf,hsize⟩ := CubicOddPlace.exists_place K hK p hp
  haveI := hP
  haveI := ho
  obtain ⟨Q,hQ,hPQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S:=𝓞 L) P
  haveI := hQ
  haveI := hPQ
  have hpQ : (p:𝓞 L) ∈ Q := by
    have ht : (p:ℤ) ∈ Ideal.span ({(p:ℤ)}:Set ℤ) := Ideal.subset_span (by simp)
    rw [Ideal.over_def P (Ideal.span ({(p:ℤ)}:Set ℤ))] at ht
    change algebraMap ℤ (𝓞 K) (p:ℤ) ∈ P at ht
    have ht' : (p:𝓞 K) ∈ P := by simpa using ht
    rw [Ideal.over_def Q P] at ht'
    change algebraMap (𝓞 K) (𝓞 L) p ∈ Q at ht'
    simpa only [map_natCast] using ht'
  obtain ⟨y,hy⟩ := he Q hQ hpQ
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ArithmeticFrobenius.period_dvd (R:=𝓞 K) (G:=L ≃ₐ[K] L) Q p (P.inertiaDeg ℤ) d (by rwa [← Ideal.over_def Q P]) x hy (by rcases hf with h|h <;> rw [h] <;> first | exact Nat.coprime_one_right _ | exact hd)
end MO430497.NumberFieldPeriod
end

-- SepticIntegral
section
namespace MO430497.SepticIntegral
open Polynomial
open SepticFanoChart
variable {R : Type*} [CommRing R]
def Ph (s x : R) : R := x * (x^3 + 7*s*x^2 + 7*s^2*x - 7*s^3) *
  (x^3 + 21*s*x^2 + 35*s^2*x + 7*s^3)
def Qh (s x : R) : R := 8*(x^2-s^2)^3
def H (w s x : R) : R := Ph s x ^ 2 - w*s*Qh s x ^ 2
def G (t x : R) : R := P x ^ 2 - t * Q x ^ 2
theorem monic [Nontrivial R] (w s : R) : (H (C w) (C s) X).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 14 <;> unfold H Ph Qh <;> compute_degree <;> norm_num
theorem map_H {S : Type*} [CommRing S] (f : R →+* S) (w s : R) :
    (H (C w) (C s) X).map f = H (C (f w)) (C (f s)) X := by
  simp only [H,Ph,Qh,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_ofNat,map_X,map_C]
theorem polynomial_scale {E : Type*} [Field E] (t v : E) :
    (H (C (t*v)) (C v) X).comp (C v*X) = C (v^14)*G (C t) X := by
  simp only [H,G,Ph,Qh,P,Q,add_comp,sub_comp,mul_comp,pow_comp,C_comp,X_comp,ofNat_comp,
    map_mul,map_pow]
  ring
theorem roots_rescale {E : Type*} [Field E] (w v : E) (hv : v ≠ 0) (r : Fin 14 → E)
    (hr : H (C w) (C v) X = ∏ i, (X-C (r i))) :
    G (C (w/v)) X = ∏ i, (X-C (r i/v)) := by
  have hc := polynomial_scale (w/v) v
  rw [div_mul_cancel₀ w hv,hr,prod_comp] at hc
  have h (i : Fin 14) : (X-C (r i)).comp (C v*X) = C v*(X-C (r i/v)) := by
    rw [sub_comp,X_comp,C_comp,mul_sub,← C_mul,mul_div_cancel₀ _ hv]
  simp_rw [h] at hc
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← map_pow] at hc
  exact mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero 14 hv)) hc.symm
theorem good_seven {E : Type*} [Field E] [CharP E 7] (w s : E) (hw : w ≠ 0) (hs : s ≠ 0) :
    (H (C w) (C s) X).Separable := by
  let Y:E[X] := X^2-(C s)^2
  let f:E[X] := X^14-C (w*s)*Y^6
  have h7 : (7:E[X]) = 0 := CharP.cast_eq_zero E[X] 7
  have h21 : (21:E[X])=0 := by linear_combination 3*h7
  have h35 : (35:E[X])=0 := by linear_combination 5*h7
  have h8 : (8:E[X])=1 := by linear_combination h7
  have hf : H (C w) (C s) X = f := by
    simp only [H,Ph,Qh,h7,h21,h35,h8,zero_mul,add_zero,sub_zero,one_mul,f,Y,map_mul]
    ring
  have h14 : (14:E[X])=0 := by linear_combination 2*h7
  have hd : derivative f = C (-(12:E)*(w*s))*X*Y^5 := by
    simp [f,Y,derivative_pow,derivative_mul,C_ofNat,h14]
    ring
  have cp (a:E) (hne : f.eval a ≠ 0) : IsCoprime f (X-C a) :=
    ((irreducible_X_sub_C a).coprime_iff_not_dvd.mpr (fun h => hne (dvd_iff_isRoot.mp h))).symm
  have hX : IsCoprime f X := by
    have := cp 0 (by simp [f,Y,hs,hw])
    simpa using this
  have hY : IsCoprime f Y := by
    have h1 := cp s (by simp [f,Y,hs])
    have h2 := cp (-s) (by simp [f,Y,hs,neg_sq])
    have h : Y=(X-C s)*(X-C (-s)) := by simp [Y];ring
    rw [h]
    exact h1.mul_right h2
  have hc : (12:E) ≠ 0 := by
    exact_mod_cast ((CharP.cast_eq_zero_iff E 7 12).not.mpr (by decide))
  have hu := (mul_ne_zero (neg_ne_zero.mpr hc) (mul_ne_zero hw hs)).isUnit.map (C:E→+*E[X])
  rw [hf,separable_def,hd,mul_assoc,isCoprime_mul_unit_left_right hu]
  exact hX.mul_right hY.pow_right
end MO430497.SepticIntegral
end

-- SepticArithmetic
section
namespace MO430497.SepticArithmetic
open Polynomial NumberField ArithmeticSide ArithmeticSide.LiftParameters
open scoped NumberField
noncomputable def model {R : Type*} [CommRing R] (z:R) : R[X] :=
  SepticIntegral.H (C (w z)) (C (s z)) X
theorem map_model {R S : Type*} [CommRing R] [CommRing S] (φ:R →+* S) (z:R) :
   (model z).map φ = SepticIntegral.H (C (w (φ z))) (C (s (φ z))) X := by
  rw [model,SepticIntegral.map_H,map_s,map_w]
private theorem good {R F : Type*} [CommRing R] [Field F] [CharP F 7] (φ:R→+*F) (z:R)
    (hd : φ (UniversalCRT.d z) ≠ 0) : ((model z).map φ).Separable := by
  have hz : (7:F)=0 := CharP.cast_eq_zero F 7
  have hv := (UniversalSevenChart.residual (UniversalCRT.d (φ z)) (411122:F)).1
  have h4 : (4:F) ≠ 0 := by exact_mod_cast ((CharP.cast_eq_zero_iff F 7 4).not.mpr (by decide))
  have hmap : φ (UniversalCRT.d z) = UniversalCRT.d (φ z) := by
    simp only [UniversalCRT.d,UniversalSevenChart.remnant,map_add,map_mul,map_ofNat]
  have hws : (4050:F)*(2:F)^2=2 := by linear_combination 2314*hz
  rw [hmap] at hd
  rw [map_model]
  apply SepticIntegral.good_seven
  · unfold w; rw [hv,hws]; exact mul_ne_zero hd (pow_ne_zero _ (by intro he; apply h4; linear_combination 2*he))
  · simp [s,UniversalSevenChart.B,hz]
theorem unram {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L] (z : 𝓞 K)
    [IsSplittingField K L ((model z).map (algebraMap (𝓞 K) K))]
    (P : Ideal (𝓞 L)) (hp : P.IsPrime) (h7 : (7 : 𝓞 L) ∈ P) : P.ramificationIdx (𝓞 K) = 1 := by
  classical
  let Q := P.under (𝓞 K)
  have : P ≠ ⊥ := by
    intro he
    rw [he,Ideal.mem_bot] at h7
    norm_num at h7
  have hP : P.IsMaximal := hp.isMaximal this
  have hQ : Q.IsMaximal := Ideal.IsMaximal.under (𝓞 K) P
  letI : Field ((𝓞 L) ⧸ P) := Ideal.Quotient.field P
  have hz : (7 : (𝓞 L) ⧸ P) = 0 := by
    rw [← map_ofNat (Ideal.Quotient.mk P) 7]; exact Ideal.Quotient.eq_zero_iff_mem.mpr h7
  have : CharP ((𝓞 L) ⧸ P) 7 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 7)).2 hz
  have hφ : algebraMap (𝓞 K) ((𝓞 L) ⧸ P) (UniversalCRT.d z) ≠ 0 := by
    obtain ⟨a,b,hab⟩ := UniversalCRT.good7 z
    intro hzero
    have hh := congrArg (algebraMap (𝓞 K) ((𝓞 L) ⧸ P)) hab
    simp only [map_add,map_mul,map_one,map_ofNat,hzero,hz,mul_zero,add_zero,zero_ne_one] at hh
  exact NumberFieldPrime.splitfield_prime (model z) (SepticIntegral.monic _ _) P (good _ z hφ)
set_option maxHeartbeats 1500000 in
theorem orders {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L] (hK : Module.finrank ℚ K = 3) (z : 𝓞 K) (r : Fin 14 → L)
    (hr : (model z).map (algebraMap (𝓞 K) L) = ∏ i,(X-C (r i))) :
    (∃ g : L ≃ₐ[K] L, 8 ∣ orderOf g) ∧ ∃ g : L ≃ₐ[K] L, 7 ∣ orderOf g := by
  classical
  obtain ⟨a,ha,hpoly⟩ := IntegralLabels.descend (model z) (SepticIntegral.monic _ _) r hr
  let zL := algebraMap (𝓞 K) (𝓞 L) z
  rw [map_model] at hpoly
  have split {F : Type} [Field F] (φ : (𝓞 L) →+* F) (hs:s (φ zL) ≠ 0) :
      (SepticIntegral.G (C (w (φ zL)/s (φ zL))) (X:F[X])).Splits := by
    have hh : SepticIntegral.H (C (w (φ zL))) (C (s (φ zL))) (X:F[X]) =
        ∏ i,(X-C (φ (a i))) := by
      have hh := congrArg (Polynomial.map φ) hpoly
      rw [SepticIntegral.map_H,(map_w φ _),(map_s φ _)] at hh
      simpa only [Polynomial.map_prod,Polynomial.map_sub,map_X,map_C] using hh
    rw [show SepticIntegral.G (C (w (φ zL)/s (φ zL))) (X:F[X]) =
      ∏ i,(X-C ((φ (a i))/s (φ zL))) from SepticIntegral.roots_rescale _ _ hs _ hh]
    exact Splits.prod (fun i _ => Splits.X_sub_C _)
  constructor
  · apply MO430497.NumberFieldPeriod.occurs hK 31 8 (by norm_num) (by decide)
    intro Q hQ hQp
    haveI := hQ
    let k := (𝓞 L) ⧸ Q
    letI : Field k := Ideal.Quotient.field Q
    let φ := Ideal.Quotient.mk Q
    have hℓ : (31:k)=0 := by
      rw [show (31:k)=φ (31:𝓞 L) from (map_ofNat φ _).symm]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hQp
    haveI : CharP k 31 := (CharP.charP_iff_prime_eq_zero (by norm_num : Nat.Prime 31)).2 hℓ
    have hh := good31 (φ zL)
    have h := split φ hh.1
    rw [hh.2] at h
    obtain ⟨x,hx⟩ := SepticFrobenius.P31.period (E:=k) (by simpa only [SepticIntegral.G,map_ofNat,map_one] using h)
    exact ⟨x,hx ▸ dvd_refl _⟩
  · apply MO430497.NumberFieldPeriod.occurs hK 37 7 (by norm_num) (by decide)
    intro Q hQ hQp
    haveI := hQ
    let k := (𝓞 L) ⧸ Q
    letI : Field k := Ideal.Quotient.field Q
    let φ := Ideal.Quotient.mk Q
    have hℓ : (37:k)=0 := by
      rw [show (37:k)=φ (37:𝓞 L) from (map_ofNat φ _).symm]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hQp
    haveI : CharP k 37 := (CharP.charP_iff_prime_eq_zero (by norm_num : Nat.Prime 37)).2 hℓ
    have hh := good37 (φ zL)
    have h := split φ hh.1
    rw [hh.2] at h
    obtain ⟨x,hx⟩ := SepticFrobenius.P37.period (E:=k) (by simpa only [SepticIntegral.G,map_ofNat,map_one] using h)
    exact ⟨x,hx ▸ dvd_refl _⟩
theorem arithmetic {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L] (hK : Module.finrank ℚ K = 3) (z : 𝓞 K)
    [IsSplittingField K L ((model z).map (algebraMap (𝓞 K) K))] :
    (∀ P : Ideal (𝓞 L), P.IsPrime → (7:𝓞 L) ∈ P → P.ramificationIdx (𝓞 K)=1) ∧
       (∃ g : L ≃ₐ[K] L, 8 ∣ orderOf g) ∧ ∃ g : L ≃ₐ[K] L, 7 ∣ orderOf g := by
  classical
  refine ⟨fun P hp h => unram z P hp h,?_⟩
  have hm : (model z).Monic := SepticIntegral.monic _ _
  have hn : (model z).natDegree=14 := by unfold model SepticIntegral.H SepticIntegral.Ph SepticIntegral.Qh; compute_degree <;> norm_num
  have hsp : ((model z).map (algebraMap (𝓞 K) L)).Splits := by
    simpa only [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] using
      IsSplittingField.splits L ((model z).map (algebraMap (𝓞 K) K))
  obtain ⟨r,hr⟩ := OrderedRoots.indexing _ 14 (hm.map _) hsp ((hm.natDegree_map _).trans hn)
  exact orders hK z r hr
end MO430497.SepticArithmetic
end

-- SepticGoodChart
section
namespace MO430497.SepticGoodChart
open Polynomial NumberField ArithmeticSide ArithmeticSide.LiftParameters
open scoped NumberField
private theorem residue_place (L : Type) [Field L] [NumberField L] (p : ℕ) (hp : p.Prime) :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ (p:𝓞 L) ∈ Q := by
  let q := Ideal.span ({(p:ℤ)}:Set ℤ)
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : q.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q,hQ,ho⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S:=𝓞 L) q
  refine ⟨Q,hQ,?_⟩
  have h : (p:ℤ) ∈ q := Ideal.subset_span (by simp)
  rw [Ideal.over_def Q q] at h
  change algebraMap ℤ (𝓞 L) (p:ℤ) ∈ Q at h
  simpa using h
theorem good {K:Type} [Field K] [NumberField K] (z:𝓞 K):
    (s z:K)≠0 ∧ (w z:K)/(s z:K)≠0 ∧
    110592*((w z:K)/(s z:K))^2-5839232*((w z:K)/(s z:K))+823543 ≠0:=by
  obtain ⟨Q,hQ,h31⟩:=residue_place K 31 (by norm_num)
  let F:=(𝓞 K)⧸Q
  letI:Field F:=Ideal.Quotient.field Q
  let φ:=Ideal.Quotient.mk Q
  have h31' : (31:F)=0:=by
    rw [show (31:F)=φ (31:𝓞 K) from (map_ofNat φ _).symm];exact Ideal.Quotient.eq_zero_iff_mem.mpr h31
  letI:CharP F 31:=(CharP.charP_iff_prime_eq_zero (by decide:Nat.Prime 31)).2 h31'
  obtain ⟨ns,tag⟩:=good31 (φ z)
  rw [←map_s,←map_w] at tag
  rw [←map_s] at ns
  have w3:φ (w z)=3*φ (s z):=(div_eq_iff ns).mp tag
  have n3:(3:F)≠0:=by exact_mod_cast ((CharP.cast_eq_zero_iff F 31 3).not.mpr (by decide))
  have n9:(9:F)≠0:=by exact_mod_cast ((CharP.cast_eq_zero_iff F 31 9).not.mpr (by decide))
  have wn:w z≠0:=by intro eq;rw [eq,map_zero] at w3;exact mul_ne_zero n3 ns w3.symm
  have sn:s z≠0:=by intro h;exact ns (h ▸ map_zero φ)
  have wk:(w z:K)≠0:=fun h=>wn (Subtype.val_injective h)
  have sk:(s z:K)≠0:=fun h=>sn (Subtype.val_injective h)
  refine ⟨sk,div_ne_zero wk sk,fun hc=>?_⟩
  have eq:110592*w z^2-5839232*w z*s z+823543*s z^2=0:=by
    apply (show Function.Injective (algebraMap (𝓞 K) K) from Subtype.val_injective)
    have hh:=hc;field_simp [sk] at hh
    simp only [NumberField.RingOfIntegers.coe_eq_algebraMap,map_add,map_sub,map_mul,map_pow,map_zero,map_ofNat,map_w,map_s] at hh ⊢
    linear_combination hh
  have hh:=congrArg φ eq
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,w3] at hh
  have val:(110592:F)*3^2-5839232*3+823543=9:=by linear_combination (-506414:F)*h31'
  have zz:(9:F)*φ (s z)^2=0:=by rw [←val];linear_combination hh
  exact mul_ne_zero n9 (pow_ne_zero 2 ns) zz
end MO430497.SepticGoodChart
end

-- SepticSevenRoots
section
namespace MO430497.SepticSevenRoots
open Polynomial SepticFanoChart
variable {L:Type*} [Field L] [CharZero L]
theorem sep (v:L) (hc:Cb v≠0) : (F (C v) X).Separable := by
  have h:∃ U V:L[X], U*F (C v) X+V*Dx (C v) X=8192*Cb (C v):=⟨_,_,jacobi (C v) X⟩
  obtain ⟨U,V,h⟩:=h
  have hh: (F (C v) X).derivative=Dx (C v) X:=by
    simp [F,P,Q,Dx,derivative_pow,derivative_mul,C_ofNat]
    ring
  have hn: (8192:L)*Cb v≠0:=mul_ne_zero (by norm_num) hc
  refine ⟨C ((8192:L)*Cb v)⁻¹*U,C ((8192:L)*Cb v)⁻¹*V,?_⟩
  rw [hh,mul_assoc,mul_assoc,← mul_add,h,show (8192:L[X])*Cb (C v)=C ((8192:L)*Cb v) by simp [Cb,C_ofNat],←map_mul,inv_mul_cancel₀ hn,map_one]
theorem indexed (v:L) (hc:Cb v≠0) (hs:(F (C v) X).Splits) :
    ∃ r : Fin 7→L, Function.Injective r ∧ F (C v) X = ∏ i, (X-C (r i)) := by
  classical
  let f:=F (C v) X
  have hm:f.Monic:=by apply monic_of_natDegree_le_of_coeff_eq_one 7 <;> unfold f F P Q <;> compute_degree <;> norm_num
  have hn:f.natDegree=7:=by unfold f F P Q;compute_degree <;> norm_num
  let S:=f.roots.toFinset
  have nod:=nodup_roots (sep v hc)
  have hS:S.card=7:=by change f.roots.toFinset.card=_;rw [Multiset.toFinset_card_of_nodup nod,←hs.natDegree_eq_card_roots,hn]
  let e:=Fintype.equivFinOfCardEq (show Fintype.card S=7 by simpa using hS)
  refine ⟨fun i=>(e.symm i).val,Subtype.val_injective.comp e.symm.injective,?_⟩
  calc
    f= (f.roots.map (fun t=> X-C t)).prod:=hs.eq_prod_roots_of_monic hm
    _=∏ i∈S,(X-C i):=by change _ = (S.val.map (fun t=>X-C t)).prod; rw [show S.val=f.roots from (Multiset.dedup_eq_self.mpr nod)]
    _=∏ i:Fin 7,(X-C (e.symm i: L)):=by
      rw [←Finset.prod_coe_sort];exact (e.symm.prod_comp (fun i:S=>X-C (i:L))).symm
theorem orientations (T:L) (ht:T≠0) (hc:110592*T^2-5839232*T+823543 ≠0)
    (hs:(SepticIntegral.G (C T) X).Splits) :
    ∃ v:L, v^2=T ∧ ∃ r s:Fin 7→L, Function.Injective r ∧ Function.Injective s ∧
      F (C v) X=∏ i,(X-C (r i)) ∧ F (C (-v)) X=∏ i,(X-C (s i)) ∧
      ∀ i j,r i≠s j := by
  classical
  let g:=SepticIntegral.G (C T) X
  have hn:g.natDegree=14:=by unfold g SepticIntegral.G P Q;compute_degree <;> norm_num
  obtain ⟨x,hx⟩:=hs.exists_eval_eq_zero (degree_ne_of_natDegree_ne (hn ▸ by decide))
  have hx': P x^2 = T * Q x ^2 := sub_eq_zero.mp (by simpa [SepticIntegral.G,P,Q] using hx)
  have no (y:L) (h:P y=0): Q y≠0:=by
    intro hh
    have hh':y^2=(1:L)^2:=by
      norm_num [Q] at hh;linear_combination hh
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh' with h1|h1 <;> rw [h1] at h <;> norm_num [P] at h
  have qx:Q x≠0:=by intro hh;rw [hh,zero_pow (by decide),mul_zero] at hx';exact no x ((pow_eq_zero_iff (by decide : 2≠0)).mp hx') hh
  let v:=P x/Q x
  have hv:v^2=T:=by unfold v;rw [div_pow,hx',mul_div_cancel_right₀ _ (pow_ne_zero 2 qx)]
  have vc:Cb v≠0:=by apply ne_of_eq_of_ne _ hc;unfold Cb;rw [←hv];ring
  have vnc:Cb (-v)≠0:=by intro h;apply vc;unfold Cb at *;linear_combination h
  have hg:g≠0:=by intro he;rw [he,natDegree_zero] at hn;omega
  have eq:g=F (C v) X*F (C (-v)) X:=by unfold g SepticIntegral.G F;rw [←hv,map_pow,map_neg];ring
  have hss:(F (C v) X).Splits ∧ (F (C (-v)) X).Splits:=⟨hs.of_dvd hg (show F (C v) X ∣ g by rw [eq];exact dvd_mul_right _ _),hs.of_dvd hg (show F (C (-v)) X ∣ g by rw [eq];exact dvd_mul_left _ _)⟩
  obtain ⟨r,hi,hr⟩:=indexed v vc hss.1
  obtain ⟨s,hj,hz⟩:=indexed (-v) vnc hss.2
  refine ⟨v,hv,r,s,hi,hj,hr,hz,?_⟩
  have ev {u:L} {b:Fin 7→L} (he:F (C u) X=∏ i,(X-C (b i))) (i:Fin 7):F u (b i)=0:=by
    have ee:=congrArg (Polynomial.eval (b i)) he
    rw [eval_prod,Finset.prod_eq_zero (Finset.mem_univ i) (by simp)] at ee
    simpa [F,P,Q] using ee
  intro i j he
  have H:=ev hr i
  have J:=ev hz j;rw [←he] at J
  unfold F at H J
  have p:P (r i)=0:=by linear_combination (H+J)/2
  exact no _ p ((mul_eq_zero.mp (by linear_combination p-H : v*Q (r i)=0)).resolve_left (by intro hz;rw [hz,zero_pow (by decide)] at hv;exact ht hv.symm))
end MO430497.SepticSevenRoots
end

-- SepticIncidenceRoots
section
namespace MO430497.SepticIncidenceRoots
open Polynomial SepticFanoChart SepticSevenRoots
variable {L : Type*} [Field L] [CharZero L]
private theorem Pmap (x:L):P (C x)=C (P x):=by simp [P,C_ofNat]
private theorem Qmap (x:L):Q (C x)=C (Q x):=by simp [Q,C_ofNat]
private noncomputable def cub (x:L) : L[X] := C (c3 x)*X^3+C (c2 x)*X^2+C (c1 x)*X+C (c0 x)
private theorem incmap (x:L):Inc (C x) X = cub x:= by simp [Inc,cub,c0,c1,c2,c3,C_ofNat]
private theorem lead (v x:L) (hx:F v x=0):c3 x≠0 ∧ Q x≠0:=by
  have h0:x≠1:=by rintro rfl;norm_num [F,P,Q] at hx
  have h1:x≠ -1:=by rintro rfl;norm_num [F,P,Q] at hx
  constructor
  · rw [show c3 x=(x+1)^3 by unfold c3;ring];apply pow_ne_zero;exact fun h=>h1 (by linear_combination h)
  · intro h
    norm_num [Q] at h
    have hz:x^2=(1:L)^2:=by linear_combination h
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hz).elim h0 h1
theorem triple (v x:L) (hx:F v x=0) (hc:Cb (-v)≠0) (hs:(F (C (-v)) X).Splits) :
    ∃ r:Fin 3→L, Function.Injective r ∧ (∀ j,F (-v) (r j)=0) ∧
      (∀ y:L, Inc x y=0 ↔ ∃ i,r i=y) ∧
      c0 x= -c3 x*r 0*r 1*r 2 ∧ c1 x=c3 x*(r 0*r 1+r 1*r 2+r 2*r 0) ∧
      c2 x= -c3 x*(r 0+r 1+r 2):=by
  classical
  obtain ⟨hl,hq⟩:=lead v x hx
  have hp:P x=v*Q x:=sub_eq_zero.mp hx
  have hI:=incidence (C x) (X:L[X])
  rw [Pmap,Qmap,incmap,hp,map_mul] at hI
  have div: cub x ∣ F (C (-v)) X:=by
    refine ⟨C (Q x)⁻¹*8*Other (C x) X,?_⟩
    unfold F
    rw [map_neg]
    have q : C (Q x)⁻¹ * C (Q x) = (1:L[X]) := by rw [← map_mul,inv_mul_cancel₀ hq,map_one]
    linear_combination C (Q x)⁻¹*hI-(P X+C v*Q X)*q
  have hg:(F (C (-v)) X)≠0:=(sep _ hc).ne_zero
  have hcub:=hs.of_dvd hg div
  have hsc:=(sep _ hc).of_dvd div
  have hdeg:(cub x).natDegree=3:=by unfold cub;compute_degree <;> simpa using hl
  have hlead:(cub x).leadingCoeff=c3 x:=by rw [leadingCoeff, hdeg];simp [cub,coeff_C_mul,coeff_X_pow,coeff_X]
  let S:Finset L:=(cub x).roots.toFinset
  have heq:S.val=(cub x).roots:=Multiset.dedup_eq_self.mpr (nodup_roots hsc)
  have hn:S.card=3:=by rw [←Finset.card_val,heq,←hcub.natDegree_eq_card_roots,hdeg]
  let e:=Fintype.equivFinOfCardEq (show Fintype.card S=3 by simpa using hn)
  let r:Fin 3→L:=fun i=>(e.symm i).val
  have hi:Function.Injective r:=Subtype.val_injective.comp e.symm.injective
  have eq: cub x=C (c3 x)*∏ i,(X-C (r i)):=by
    conv_lhs=>rw [hcub.eq_prod_roots]
    rw [hlead,←heq]
    congr 1
    change (∏ i∈S,(X-C i))=_
    rw [←Finset.prod_coe_sort];exact (e.symm.prod_comp (fun i:S=>X-C (i:L))).symm
  have sub (j:Fin 3):F (-v) (r j)=0:=by
    have hm:r j∈(cub x).roots:= (Multiset.mem_toFinset.mp (e.symm j).property)
    have hz:= dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr ((mem_roots hsc.ne_zero).mp hm)).trans div)
    simpa [IsRoot.def,F,P,Q] using hz
  have val (y:L):(cub x).eval y=Inc x y:=by simp [cub,Inc]
  have ze (y:L):Inc x y=0 ↔ ∃ i,r i=y:=by
    rw [← val,eq,eval_mul,eval_C,eval_prod]
    simp only [mul_eq_zero,hl,false_or,Finset.prod_eq_zero_iff,Finset.mem_univ,true_and,eval_sub,eval_X,eval_C,sub_eq_zero]; exact exists_congr fun i => eq_comm
  refine ⟨r,hi,sub,ze,?_,?_,?_⟩
  all_goals rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ] at eq
  · have hh:=congrArg (fun p:L[X]=>p.eval 0) eq
    simp [cub] at hh
    linear_combination hh
  · have hh:=congrArg (fun p:L[X]=>p.eval 1) eq
    have h0:=congrArg (fun p:L[X]=>p.eval 0) eq
    have hj:=congrArg (fun p:L[X]=>p.eval (-1)) eq
    simp [cub] at hh h0 hj
    linear_combination (hh-hj)/2
  · have hh:=congrArg (fun p:L[X]=>p.eval 1) eq
    have h0:=congrArg (fun p:L[X]=>p.eval 0) eq
    have hj:=congrArg (fun p:L[X]=>p.eval (-1)) eq
    simp [cub] at hh h0 hj
    linear_combination (hh+hj)/2-h0
end MO430497.SepticIncidenceRoots
end

-- SepticMarkedPlane
section
namespace MO430497.SepticMarkedPlane
open Polynomial SepticFanoChart SteinerSlots SteinerPolarMark SepticIncidenceRoots
variable {L:Type*} [Field L] [CharZero L]
private theorem roots {v:L} {r:I→L} (he:F (C v) X=∏ i,(X-C (r i))) (x:L):F v x=0 ↔ ∃ i,r i=x:=by
  have eq:=congrArg (Polynomial.eval x) he
  have h:F v x=∏ i,(x-r i):=by simpa [F,P,Q,eval_prod] using eq
  rw [h,Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ,true_and,sub_eq_zero]
  exact exists_congr fun i=>eq_comm
theorem plane (v:L) (r s:I→L) (ri:Function.Injective r)
    (rp:F (C v) X=∏ i,(X-C (r i))) (sp:F (C (-v)) X=∏ i,(X-C (s i)))
    (vc:Cb v≠0) (vn:Cb (-v)≠0) :
    ∃ π τ:Equiv.Perm I,∀ l x,Inc (r (π x)) (s (τ l))=0 ↔ On row l x:=by
  classical
  have allR (i:I):F v (r i)=0:=(roots rp _).mpr ⟨_,rfl⟩
  have allS (i:I):F (-v) (s i)=0:=(roots sp _).mpr ⟨_,rfl⟩
  have sr:(F (C v) X).Splits:=rp ▸ Splits.prod (fun i _=>Splits.X_sub_C _)
  have ss:(F (C (-v)) X).Splits:=sp ▸ Splits.prod (fun i _=>Splits.X_sub_C _)
  have er (l:I):∃ f:J→I, Function.Injective f ∧ ∀ x,Inc (r x) (s l)=0 ↔ ∃ i,f i=x:=by
    obtain ⟨u,ui,hu,he,_⟩:=triple (-v) (s l) (allS l) (by simpa using vc) (by simpa using sr)
    choose f hf using fun i:J=>(roots rp (u i)).mp (by simpa using hu i)
    refine ⟨f,fun i j hh=>ui ((hf i).symm.trans ((congrArg r hh).trans (hf j))),?_⟩
    intro x
    rw [symmetric, he]
    exact exists_congr fun i=>⟨fun h=>ri ((hf i).trans h),fun h=>(hf i).symm.trans (congrArg r h)⟩
  choose f hfi hf using er
  have shared (x y:I) (_:x≠y):∃ l,On f l x ∧ On f l y:=by
    obtain ⟨u,_,hu,he,h0,h1,h2⟩:=triple v (r x) (allR x) vn ss
    have lc:c3 (r x)≠0:=by
      rw [show c3 (r x)=(r x+1)^3 by unfold c3;ring]
      apply pow_ne_zero
      intro hz;have e:r x= -1:=by linear_combination hz
      have eq:=allR x;rw [e] at eq;norm_num [F,P,Q] at eq
    have common:=SepticFanoChart.common v (r x) (r y) (u 0) (u 1) (u 2) (allR x) (allR y) lc h0 (by linear_combination h1) h2
    have get (i:J) (hit:Inc (r y) (u i)=0):∃ l,On f l x ∧ On f l y:=by
      obtain ⟨l,hl⟩:=(roots sp _).mp (hu i)
      exact ⟨l,(hf l x).mp (hl ▸ (he _).mpr ⟨i,rfl⟩),(hf l y).mp (hl ▸ hit)⟩
    exact common.elim (get 0) (fun h=>h.elim (get 1) (get 2))
  obtain ⟨π,τ,h⟩:=SteinerPolarMark.plane f hfi shared
  exact ⟨π,τ,fun l x=>(hf _ _).trans (h l x)⟩
end MO430497.SepticMarkedPlane
end

-- SepticProjectiveData
section
namespace MO430497.SepticProjectiveData
open Polynomial SepticFanoChart SteinerPolarMark SteinerSlots
variable {L:Type*} [Field L] [CharZero L]
private theorem nzQ {v x:L} (h:F v x=0):Q x≠0:=by
  intro hh
  have hh':x^2=(1:L)^2:=by norm_num [Q] at hh;linear_combination hh
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh' with h1|h1 <;> rw [h1] at h <;> norm_num [F,P,Q] at h
private theorem noSide {v x y:L}(vne:v≠0)(hx:F v x=0)(hy:F v y=0):Inc x y≠0:=by
  intro h
  have j:=incidence x y;rw [h,mul_zero,zero_mul] at j
  have hp:P x=v*Q x:=sub_eq_zero.mp hx
  have hq:P y=v*Q y:=sub_eq_zero.mp hy
  have h0:2*v*Q x*Q y=0:=by rw [hp,hq] at j;linear_combination j
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) vne) (nzQ hx)) (nzQ hy) h0
private theorem ev {u:L}{f:Fin 7→L}(hh:F (C u) X=∏ i,(X-C (f i))) (i:Fin 7):F u (f i)=0:=by
  have ee:=congrArg (Polynomial.eval (f i)) hh
  rw [eval_prod,Finset.prod_eq_zero (Finset.mem_univ i) (by simp)] at ee
  simpa [F,P,Q] using ee
private theorem ll : ∀ i j: Fin 7, ¬ KleinGraph.E (Fin.castAdd 7 i) (Fin.castAdd 7 j):=by decide +kernel
private theorem rr : ∀ i j: Fin 7, ¬ KleinGraph.E (Fin.natAdd 7 i) (Fin.natAdd 7 j):=by decide +kernel
private theorem lr : ∀ i j: Fin 7, KleinGraph.E (Fin.castAdd 7 i) (Fin.natAdd 7 j) ↔ On row i j:=by unfold On;decide +kernel
private theorem rl : ∀ i j: Fin 7, KleinGraph.E (Fin.natAdd 7 i) (Fin.castAdd 7 j) ↔ On row j i:=by unfold On;decide +kernel
theorem data (T:L) (ht:T≠0) (hc:110592*T^2-5839232*T+823543 ≠0)
    (hs:(SepticIntegral.G (C T) X).Splits) : ∃ v:L, v^2=T ∧ ∃ f:Fin 14→L,Function.Injective f ∧
     SepticIntegral.G (C T) X=∏ i,(X-C (f i)) ∧
     (∀ i j, KleinGraph.E i j ↔ Inc (f i) (f j)=0) ∧
     (∀ i:Fin 7, F v (f (Fin.castAdd 7 i))=0 ∧ F (-v) (f (Fin.natAdd 7 i))=0):=by
  classical
  obtain ⟨v,hv,r,s,hi,hj,hr,hz,hd⟩:=SepticSevenRoots.orientations T ht hc hs
  have vn:v≠0:=by intro e;apply ht;rw [←hv,e,zero_pow (by decide)]
  have vc:Cb v≠0:=by apply ne_of_eq_of_ne _ hc;unfold Cb;rw [←hv];ring
  have vnc:Cb (-v)≠0:=by intro h;apply vc;unfold Cb at *;linear_combination h
  obtain ⟨π,τ,h⟩:=SepticMarkedPlane.plane v r s hi hr hz vc vnc
  let f:Fin (7+7)→L:=Fin.addCases (fun i=>r (π i)) (fun i=>s (τ i))
  have hl(i:Fin 7): f (Fin.castAdd 7 i)=r (π i):=Fin.addCases_left _
  have hrr(i:Fin 7): f (Fin.natAdd 7 i)=s (τ i):=Fin.addCases_right _
  refine ⟨v,hv,f,?_,?_,?_,?_⟩
  · intro x y
    refine Fin.addCases (motive:=fun x=> f x=f y → x=y) (fun i=>?_) (fun i=>?_) x
    · refine Fin.addCases (motive:=fun y=> f (Fin.castAdd 7 i)=f y → Fin.castAdd 7 i=y) (fun j=>?_) (fun j=>?_) y
      · rw [hl,hl];exact fun q=>congrArg (Fin.castAdd 7) (π.injective (hi q))
      · rw [hl,hrr];exact fun q=>(hd _ _ q).elim
    · refine Fin.addCases (motive:=fun y=> f (Fin.natAdd 7 i)=f y → Fin.natAdd 7 i=y) (fun j=>?_) (fun j=>?_) y
      · rw [hrr,hl];exact fun q=>(hd _ _ q.symm).elim
      · rw [hrr,hrr];exact fun q=>congrArg (Fin.natAdd 7) (τ.injective (hj q))
  · rw [Fin.prod_univ_add (a:=7) (b:=7) (fun i=>X-C (f i))]
    simp only [hl,hrr]
    rw [Equiv.prod_comp π (fun i=> X-C (r i)),Equiv.prod_comp τ (fun i=> X-C (s i)),←hr,←hz,←hv]
    simp [SepticIntegral.G,F,map_pow];ring
  · intro x y
    refine Fin.addCases (motive:=fun x=> KleinGraph.E x y ↔ Inc (f x) (f y)=0) (fun i=>?_) (fun i=>?_) x
    · refine Fin.addCases (motive:=fun y=> KleinGraph.E (Fin.castAdd 7 i) y ↔ Inc (f (Fin.castAdd 7 i)) (f y)=0) (fun j=>?_) (fun j=>?_) y
      · rw [hl,hl];exact iff_of_false (ll _ _) (noSide vn (ev hr _) (ev hr _))
      · rw [hl,hrr,lr];exact (show On row i j ↔ On row j i from (show ∀ a b, On row a b ↔ On row b a by unfold On;decide +kernel) _ _).trans (h j i).symm
    · refine Fin.addCases (motive:=fun y=> KleinGraph.E (Fin.natAdd 7 i) y ↔ Inc (f (Fin.natAdd 7 i)) (f y)=0) (fun j=>?_) (fun j=>?_) y
      · rw [hrr,hl,rl,symmetric];exact (show On row j i ↔ On row i j from (show ∀ a b, On row a b ↔ On row b a by unfold On;decide +kernel) _ _).trans (h i j).symm
      · rw [hrr,hrr];exact iff_of_false (rr _ _) (noSide (neg_ne_zero.mpr vn) (ev hz _) (ev hz _))
  · intro i;rw [hl,hrr];exact ⟨ev hr _,ev hz _⟩
end MO430497.SepticProjectiveData
end

-- SepticGalois
section
namespace MO430497.SepticGalois
open Polynomial KleinAction KleinGraph SepticIntegral SepticFanoChart
variable {K L:Type*} [Field K] [Field L] [CharZero K] [CharZero L] [Algebra K L]
private theorem unscale (w s:L) (sn:s≠0) (f:Fin 14→L) (hf:G (C (w/s)) X=∏ i,(X-C (f i))) :
    H (C w) (C s) X=∏ i,(X-C (s*f i)):=by
  have c:=polynomial_scale (w/s) s
  rw [div_mul_cancel₀ w sn,hf] at c
  have d:=congrArg (fun (q:L[X])=>q.comp (C s⁻¹*X)) c
  rw [comp_assoc,mul_comp,C_comp,X_comp,←mul_assoc,←C_mul,mul_inv_cancel₀ sn,map_one,one_mul,comp_X,mul_comp,C_comp,prod_comp] at d
  rw [d]
  have ee (i:Fin 14):X-C (s*f i)=C s*((X-C (f i)).comp (C s⁻¹*X)):=by
    rw [sub_comp,X_comp,C_comp,mul_sub,←mul_assoc,←C_mul,mul_inv_cancel₀ sn,map_one,one_mul,C_mul]
  conv_rhs => arg 2;intro i;rw [ee i]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,map_pow]
theorem marked (w s:K) (sn:s≠0) (ht:w/s≠0) (hc:110592*(w/s)^2-5839232*(w/s)+823543 ≠0)
   [IsSplittingField K L (H (C w) (C s) X)]
   (o7:∃ g:L≃ₐ[K]L,7∣orderOf g) (o8:∃ g:L≃ₐ[K]L,8∣orderOf g) :
    ∃ θ:(L ≃ₐ[K] L) ≃* M,∃ v:L, v^2=algebraMap K L (w/s) ∧ ∃ f:Fin 14→L,
       Function.Injective f ∧ G (C (algebraMap K L (w/s))) X=∏ i,(X-C (f i)) ∧
       (∀ i j, E i j ↔ Inc (f i) (f j)=0) ∧
       (∀ i:Fin 7, F v (f (Fin.castAdd 7 i))=0 ∧ F (-v) (f (Fin.natAdd 7 i))=0) ∧
       ∀ g i,g (f i)=f (action (θ g) i):=by
  classical
  let α:=algebraMap K L
  let u:=α w
  let b:=α s
  have bn:b≠0:=(_root_.map_ne_zero α).mpr sn
  have tn : u/b≠0:=by simpa only [u,b,←map_div₀] using ((_root_.map_ne_zero α).mpr ht)
  have cn : 110592*(u/b)^2-5839232*(u/b)+823543 ≠0:=by
    simpa only [map_add,map_sub,map_pow,map_div₀,map_mul,map_ofNat,u,b] using ((_root_.map_ne_zero α).mpr hc)
  let P0:=H (C w) (C s) X
  have hsp := IsSplittingField.splits L P0
  rw [show P0.map α=H (C u) (C b) X from map_H α _ _] at hsp
  have hm:=monic u b
  have hn: (H (C u) (C b) X).natDegree=14:=by unfold H Ph Qh;compute_degree <;> norm_num
  obtain ⟨r,hr⟩:=ArithmeticSide.OrderedRoots.indexing _ 14 hm hsp hn
  have split:(G (C (u/b)) X).Splits:=by rw [roots_rescale _ _ bn _ hr];exact Splits.prod (fun _ _=>Splits.X_sub_C _)
  obtain ⟨v,hv,f,hi,hf,hedge,hside⟩:=SepticProjectiveData.data _ tn cn split
  have scaled:P0.map α=∏ i,(X-C (b*f i)):= (map_H α _ _).trans (unscale _ _ bn _ hf)
  obtain ⟨ρ,hρ,hact⟩:=ArithmeticSide.RootLabels.representation P0 (monic _ _) (fun i=>b*f i) scaled (fun i j h=>hi (mul_left_cancel₀ bn h))
  have act (g:L≃ₐ[K]L) (i):g (f i)=f (ρ g i):=by
    have h:=hact g i;rw [map_mul,show g b=b from g.commutes s] at h;exact mul_left_cancel₀ bn h
  have ge (g:L≃ₐ[K]L):ρ g∈Γ:=by
    intro i j;rw [hedge,hedge,←act,←act]
    have cv:g (Inc (f i) (f j))=Inc (g (f i)) (g (f j)):=by simp [Inc,c0,c1,c2,c3,map_ofNat]
    rw [←cv,map_eq_zero]
  let S:=ρ.codRestrict Γ ge
  let φ:=iso.symm.toMonoidHom.comp S
  have phi :Function.Injective φ:=iso.symm.injective.comp (fun _ _ e=>hρ (congrArg Subtype.val e))
  obtain ⟨g,hg⟩:=o7;obtain ⟨h,hh⟩:=o8
  let θ:=MulEquiv.ofBijective φ ⟨phi,FullPGL.full φ phi g h hg hh⟩
  refine ⟨θ,v,by simpa [α,u,b] using hv,f,hi,by simpa [α,u,b] using hf,hedge,hside,?_⟩
  intro g i
  have e:action (θ g)=ρ g:=congrArg Subtype.val (iso.apply_symm_apply (S g))
  rw [e];exact act _ _
end MO430497.SepticGalois
end

-- SepticSigns
section
namespace MO430497.SepticSigns
open KleinAction KleinGraph KleinParity SepticFanoChart
variable {K L:Type*} [Field K] [Field L] [CharZero L] [Algebra K L]
theorem character (θ:(L ≃ₐ[K] L) ≃* M) (v:L) (f:Fin 14→L)
    (hside:∀ i:Fin 7, F v (f (Fin.castAdd 7 i))=0 ∧ F (-v) (f (Fin.natAdd 7 i))=0)
    (he:∀ g i,g (f i)=f (action (θ g) i)) :
    ∀ g:L≃ₐ[K]L, g v = (((sign (θ g):ℤˣ):ℤ):L)*v := by
  have all (i:Fin 14):F ((((col i:ℤˣ):ℤ):L)*v) (f i)=0:=by
    refine Fin.addCases (m:=7) (n:=7) (motive:=fun j=> F ((((col j:ℤˣ):ℤ):L)*v) (f j)=0) (fun a=>?_) (fun a=>?_) i
    · have c:col (Fin.castAdd 7 a)=1:=(show ∀ a:Fin 7,col (Fin.castAdd 7 a)=1 by decide +kernel) a
      rw [c];simpa using (hside a).1
    · have c:col (Fin.natAdd 7 a)= -1:=(show ∀ a:Fin 7,col (Fin.natAdd 7 a)= -1 by decide +kernel) a
      rw [c];simpa using (hside a).2
  intro g
  have f0:F v (f 0)=0:=(hside 0).1
  have q:Q (f 0)≠0:=by
    intro hh
    have eq:(f 0)^2=(1:L)^2:=by norm_num [Q] at hh;linear_combination hh
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with a|a <;> rw [a] at f0 <;> norm_num [F,SepticFanoChart.P,Q] at f0
  have qg:Q (g (f 0))≠0:=by simpa [Q,map_ofNat] using ((_root_.map_ne_zero g).mpr q)
  have fa:F (g v) (g (f 0))=0:=by simpa [F,SepticFanoChart.P,Q,map_ofNat] using congrArg g f0
  have fb:=all (action (θ g) 0)
  rw [law,col,if_pos (by decide),mul_one,←he] at fb
  exact mul_right_cancel₀ qg ((sub_eq_zero.mp fa).symm.trans (sub_eq_zero.mp fb))
end MO430497.SepticSigns
end

-- MixedNormTwo
section
namespace MO430497.MixedNormTwo
open ArithmeticSide
open scoped NumberField
private def ab : ℕ → ℕ×ℕ
  | 0 => (1,0)
  | n+1 => let (a,b):=ab n; (3*a+4*b,2*a+3*b)
private theorem pell (n:ℕ): n≤(ab n).1 ∧ (ab n).2≤(ab n).1 ∧
    (((ab n).1:ℕ):ℝ)^2-2*(((ab n).2:ℕ):ℝ)^2=1 :=by
  induction n with
  | zero => norm_num [ab]
  | succ n ih =>
    obtain ⟨x,y,z⟩:=ih
    have h:0<(ab n).1:=by by_contra! h;rw [Nat.eq_zero_of_le_zero h] at z;push_cast at z;nlinarith [sq_nonneg (((ab n).2:ℕ):ℝ)]
    simp only [ab, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact ⟨by omega,by omega,by linear_combination z⟩
private def P:ℕ:=4873603
private def A:ℕ:=758145
private def B:ℕ:=4828686
private def U {R:Type*} [CommRing R] (a:ℕ) (x:R):R:=(P:R)*a+A+P*x
private def V (b:ℕ):ℕ:=P*b+B
private def Z {R:Type*} [CommRing R] (a b:ℕ) (x:R):R:=
    (P:R)*(a+x)^2+2*A*(a+x)-2*P*(b:R)^2-4*B*(b:R)-9450428
private lemma crt {R:Type*} [CommRing R] (a b:ℕ) (x:R):
    UniversalCRT.d (Z a b x)=(U a x)^2-2*(V b:R)^2:=by
  simp only [UniversalCRT.d,Z,U,V,P,A,B,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring
theorem exists_parameter (K:Type*) [Field K] [NumberField K] (e:Fin 3≃(K→+*ℝ)) :
    ∃ z u:𝓞 K,∃ v:ℕ,0<v ∧ UniversalCRT.d z=u^2-2*(v:𝓞 K)^2 ∧
    0<e 2 ((UniversalCRT.d z:𝓞 K):K) ∧ ∀ j,j≠2 → e j ((UniversalCRT.d z:𝓞 K):K)<0 :=by
  obtain ⟨zz,_,hp,hm⟩:=MixedData.exists_parameter K e
  let c:=UniversalCRT.d zz
  let f (j:Fin 3):ℝ:=e j (c:K)
  have fn (j:Fin 3):f j≠0:=by by_cases h:j=2;exact h ▸ ne_of_gt hp;exact ne_of_lt (hm j h)
  have big (j:Fin 3):∃ l:ℕ, (20000000:ℝ)<l*|f j|:=by
    obtain ⟨l,hl⟩:=exists_nat_gt ((20000000:ℝ)/|f j|)
    exact ⟨l,(div_lt_iff₀ (abs_pos.mpr (fn j))).mp hl⟩
  choose l hl using big
  let L:=Finset.univ.sup l
  have big' (j:Fin 3): (20000000:ℝ)<L*|f j|:=
    (hl j).trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.le_sup (f:=l) (Finset.mem_univ j)) (abs_nonneg _))
  let x:𝓞 K:= (L:𝓞 K)*c
  let y (j:Fin 3):ℝ:=758145+4873603*((L:ℝ)*f j)
  have yp:10000000<y 2:=by have h:=big' 2;rw [abs_of_pos hp] at h;dsimp [y];linarith
  have yn (j:Fin 3) (hj:j≠2):y j< -1:=by have h:=big' j;rw [abs_of_neg (hm j hj),mul_neg] at h;dsimp [y];linarith
  obtain ⟨N,hN⟩:=exists_nat_gt (4873603^2+y 0^2+y 1^2+y 2^2)
  let a:=(ab N).1
  let b:=(ab N).2
  obtain ⟨hh1,hh2,hh3⟩:=pell N
  have aa:(N:ℝ)≤a:=by exact_mod_cast hh1
  have bb:(b:ℝ)≤a:=by exact_mod_cast hh2
  have va:0≤(a:ℝ):=by positivity
  have vb:0≤(b:ℝ):=by positivity
  have ep:(a:ℝ)^2-2*(b:ℝ)^2=1:=hh3
  let z:=Z a b x
  have atplace (j:Fin 3): e j ((UniversalCRT.d z:𝓞 K):K)=
      4873603^2+2*4873603*(a:ℝ)*y j-4*4873603*(b:ℝ)*4828686+(y j)^2-2*4828686^2:=by
    have h:=congrArg (fun w:𝓞 K=> e j (w:K)) (crt a b x)
    change e j ((UniversalCRT.d z:𝓞 K):K) =_ at h
    rw [h]
    simp only [U,V,P,A,B,x,y,f,NumberField.RingOfIntegers.coe_eq_algebraMap,map_sub,map_pow,map_mul,map_add,map_natCast,map_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linear_combination (4873603:ℝ)^2*ep
  refine ⟨z,U a x,V b,by unfold V B;omega,crt a b x,?_,?_⟩
  · rw [atplace]
    have h1:0≤(a:ℝ)*(y 2-10000000):=mul_nonneg va (by linarith)
    have h2:0≤(y 2-10000000)*(y 2+10000000):=mul_nonneg (by linarith) (by linarith)
    nlinarith
  · intro j hj
    rw [atplace]
    have hs:0≤(a:ℝ)*(-1-y j):=mul_nonneg va (by linarith [yn j hj])
    have hy:(y j)^2≤(y 0)^2+(y 1)^2+(y 2)^2:=by
      have hjj:j=0 ∨ j=1 ∨ j=2:=by omega
      rcases hjj with h|h|h <;> rw [h] <;> linarith only [sq_nonneg (y 0),sq_nonneg (y 1),sq_nonneg (y 2)]
    nlinarith
end MO430497.MixedNormTwo
end

-- SepticChartParameters
section
namespace MO430497.SepticChartParameters
open Polynomial NumberField ArithmeticSide ArithmeticSide.LiftParameters KleinAction KleinParity SepticFanoChart
open scoped NumberField
theorem exists_field (K:Type) [Field K] [NumberField K] (hK:Module.finrank ℚ K=3)
   (e:Fin 3≃(K→+*ℝ)):
    ∃ z u:𝓞 K, ∃ b:ℕ,0<b ∧ UniversalCRT.d z=u^2-2*(b:𝓞 K)^2 ∧
    0<e 2 ((UniversalCRT.d z:𝓞 K):K) ∧ (∀ i,i≠2 → e i ((UniversalCRT.d z:𝓞 K):K)<0) ∧
    ∃ (L:Type) (_:Field L) (_:NumberField L) (_:Algebra K L),IsGalois K L ∧
    ∃ θ:(L ≃ₐ[K] L)≃* M,∃ v t ℓ:L, v^2=algebraMap K L (w (z:K)/s (z:K)) ∧
       t^2=algebraMap K L ((UniversalCRT.d z:𝓞 K):K) ∧ ℓ≠0 ∧
       (∀ g:L≃ₐ[K] L, if sign (θ g)=1 then g ℓ=ℓ else ℓ*g ℓ=2) ∧
       (∀ P:Ideal (𝓞 L),P.IsPrime → (7:𝓞 L)∈P → P.ramificationIdx (𝓞 K)=1) ∧
       ∃ f:Fin 14→L, Function.Injective f ∧
       SepticIntegral.G (C (algebraMap K L (w (z:K)/s (z:K)))) X=∏ i,(X-C (f i)) ∧
       (∀ i j,KleinGraph.E i j ↔ Inc (f i) (f j)=0) ∧
       (∀ i:Fin 7, F v (f (Fin.castAdd 7 i))=0 ∧ F (-v) (f (Fin.natAdd 7 i))=0) ∧
       (∀ g i,g (f i)=f (action (θ g) i)) ∧ (∀ g:L≃ₐ[K]L, g t=(((sign (θ g):ℤˣ):ℤ):L)*t) ∧
       ∃ (m h:K) (δ:L), δ^2=(algebraMap K L m)^2-2 ∧ ℓ=algebraMap K L m+δ ∧
         2/ℓ=algebraMap K L m-δ ∧ v=algebraMap K L h*δ ∧
         m=(u:K)/(b:K) ∧ h=(b:K)*UniversalSevenChart.S0 ((UniversalCRT.d z:𝓞 K):K) 411122 :=by
  classical
  obtain ⟨z,u,b,hb,hd,hpos,hneg⟩:=MixedNormTwo.exists_parameter K e
  let F0:K[X]:=(SepticArithmetic.model z).map (algebraMap (𝓞 K) K)
  obtain ⟨L,fl,nl,aL,hGal,hSplit⟩:=splitting_model K F0
  letI:=hGal
  letI:=hSplit
  obtain ⟨unram,hh,hg⟩:=SepticArithmetic.arithmetic (L:=L) hK z
  let U:=w (z:K)
  let S:=s (z:K)
  have eq:F0=SepticIntegral.H (C U) (C S) X:=SepticArithmetic.map_model _ _
  haveI:IsSplittingField K L (SepticIntegral.H (C U) (C S) X):=eq ▸ hSplit
  obtain ⟨ns,nt,nc⟩:=SepticGoodChart.good z
  obtain ⟨θ,v,hv,f,hi,hf,hedge,hside,ha⟩:=SepticGalois.marked (L:=L) U S ns nt nc hg hh
  have sig:=SepticSigns.character θ v f hside ha
  let D0:=UniversalCRT.d (z:K)
  let A:=UniversalSevenChart.S0 D0 411122
  have eT:U/S=D0*A^2:=formula (z:K)
  have an:A≠0:=by intro qq;apply nt;change U/S=0;rw [eT,qq,zero_pow (by decide),mul_zero]
  let a:=algebraMap K L A
  have a0:a≠0:=(_root_.map_ne_zero _).mpr an
  let t:=v/a
  have td:t^2=algebraMap K L D0:=by unfold t;rw [div_pow,hv,eT,map_mul,map_pow,mul_div_cancel_right₀ _ (pow_ne_zero _ a0)]
  have deq:D0=((UniversalCRT.d z:𝓞 K):K):=by simp [D0,UniversalCRT.d,UniversalSevenChart.remnant,map_ofNat,NumberField.RingOfIntegers.coe_eq_algebraMap]
  rw [deq] at td
  have st (g:L≃ₐ[K]L):g t=(((sign (θ g):ℤˣ):ℤ):L)*t:=by
    dsimp only [t];rw [map_div₀,sig,show g a=a from g.commutes A,mul_div_assoc]
  let uL:=algebraMap K L (u:K)
  let ℓ:=(uL+t)/(b:L)
  have b0:(b:L)≠0:=by exact_mod_cast hb.ne'
  have t2:t^2=uL^2-2*(b:L)^2:=by rw [td,hd];simp only [NumberField.RingOfIntegers.coe_eq_algebraMap,uL,map_pow,map_sub,map_mul,map_ofNat,map_natCast]
  have hprod:ℓ*((uL-t)/(b:L))=2:=by dsimp only [ℓ];field_simp [b0];linear_combination -t2
  have l0:ℓ≠0:=by intro h;rw [h,zero_mul] at hprod;norm_num at hprod
  have mb:algebraMap K L ((u:K)/(b:K))=uL/(b:L):=by simp only [map_div₀,map_natCast,uL]
  have ha2:algebraMap K L ((b:K)*A)=(b:L)*a:=by simp only [map_mul,map_natCast,a]
  have ep : (t/(b:L))^2=(uL/(b:L))^2-2:=by field_simp [b0];linear_combination t2
  have em : ℓ=uL/(b:L)+t/(b:L):=by simp [ℓ,add_div]
  have en : 2/ℓ=uL/(b:L)-t/(b:L):=by
    rw [show 2/ℓ=(uL-t)/(b:L) from (div_eq_iff l0).mpr (by rw [mul_comm];exact hprod.symm),sub_div]
  have ev:v=(b:L)*a*(t/(b:L)):=by unfold t;field_simp [a0,b0]
  refine ⟨z,u,b,hb,hd,hpos,hneg,L,fl,nl,aL,hGal,θ,v,t,ℓ,hv,td,l0,?_,unram,f,hi,hf,hedge,hside,ha,st,
     (u:K)/(b:K),(b:K)*A,t/(b:L),mb.symm ▸ ep,mb.symm ▸ em,mb.symm ▸ en,ha2.symm ▸ ev,?_⟩
  rotate_left
  · exact ⟨rfl,by simp [A,deq]⟩
  intro g
  split_ifs with hp
  · have e1:g t=t:=by simpa [hp] using st g
    simp only [ℓ,uL,map_div₀,map_add,map_natCast,AlgEquiv.commutes,e1]
  · have hm:sign (θ g)= -1:=(Int.units_eq_one_or _).resolve_left hp
    have e1:g t= -t:=by simpa [hm] using st g
    simpa only [ℓ,uL,map_div₀,map_add,map_natCast,AlgEquiv.commutes,e1,sub_eq_add_neg] using hprod
end MO430497.SepticChartParameters
end

-- SignedArithmeticPoleBasis
section
namespace MO430497.SignedArithmeticPoleBasis
open NumberField ArithmeticSide ArithmeticSide.LiftParameters SepticFanoChart KleinAction KleinParity
open SepticMarkedGram SepticPoleFrame FanoNormPublic FanoSpinAug CartanSeven SignedSeven
open scoped NumberField
private theorem signS : sign (proj CartanSeven.s)= -1:=by
  have e:=law (proj CartanSeven.s) 0
  rw [KleinNormalizer.ruleS] at e
  change (-1:ℤˣ)=sign (proj CartanSeven.s)*1 at e
  simpa using e.symm
private theorem signRS : sign (proj (r*CartanSeven.s))=1:=by
  have e:=law (proj (r*CartanSeven.s)) 0
  rw [KleinNormalizer.ruleRS] at e
  change (1:ℤˣ)=sign (proj (r*CartanSeven.s))*1 at e
  simpa using e.symm
theorem arithmetic (K:Type) [Field K] [NumberField K] (hK:Module.finrank ℚ K=3) (e:Fin 3≃(K→+*ℝ)):
   ∃ z u:𝓞 K,∃ b:ℕ,0<b ∧ UniversalCRT.d z=u^2-2*(b:𝓞 K)^2 ∧
   0<e 2 ((UniversalCRT.d z:𝓞 K):K) ∧ (∀ i,i≠2 → e i ((UniversalCRT.d z:𝓞 K):K)<0) ∧
   ∃ (L:Type) (_:Field L) (_:NumberField L) (_:Algebra K L),IsGalois K L ∧
   ∃ θ:(L ≃ₐ[K] L)≃* M, ∃ t ℓ:L, ∃ m h:K,
     t^2=algebraMap K L ((UniversalCRT.d z:𝓞 K):K) ∧ ℓ≠0 ∧
     (∀ g:L≃ₐ[K]L, g t=(((sign (θ g):ℤˣ):ℤ):L)*t) ∧
     (∀ g:L≃ₐ[K] L, if sign (θ g)=1 then g ℓ=ℓ else ℓ*g ℓ=2) ∧
     (∀ P:Ideal (𝓞 L),P.IsPrime → (7:𝓞 L)∈P → P.ramificationIdx (𝓞 K)=1) ∧
     m=(u:K)/(b:K) ∧ h=(b:K)*UniversalSevenChart.S0 ((UniversalCRT.d z:𝓞 K):K) 411122 ∧
     ℓ^2≠2 ∧ (∃ δ:L,δ^2=(algebraMap K L m)^2-2 ∧ ℓ=algebraMap K L m+δ ∧ 2/ℓ=algebraMap K L m-δ) ∧
     ∃ Y:Module.Basis (Fin 6) L (Aug L),
       (∀ a b, ℓ*dot7 (Y a) (Y b)=2*SepticSchur.B (algebraMap K L m) (algebraMap K L h) a b) ∧
       (∀ a i, N (fun j=>(θ.symm (proj CartanSeven.s)) ((Y a).val j)) i/ℓ=(Y a).val i ∧
           (θ.symm (proj (r*CartanSeven.s))) ((Y a).val i)=(Y a).val (SepticGenerators.A i)):=by
  classical
  obtain ⟨z,u,b,b0,hd,pos,neg,L,fl,nl,kL,gal,θ,v,t,ℓ,hv,ht,l0,ls,good,f,hi,_,hedge,hside,hact,hsign,m,h,δ,d2,ell,invell,veq,mm,hh⟩:=SepticChartParameters.exists_field K hK e
  let rp:Fin 7→L:=f ∘ point
  let rl:Fin 7→L:=f ∘ line
  have ri:Function.Injective rp:=hi.comp (by intro a b e;apply Fin.ext;exact congrArg (fun x:Fin 14=>x.val) e)
  have si:Function.Injective rl:=hi.comp (by intro a b e;apply Fin.ext;have hh:=congrArg (fun x:Fin 14=>x.val) e;change 7+a.val=7+b.val at hh;omega)
  have ct:=SepticGoodChart.good z
  have vn:v≠0:=by intro hh;rw [hh,zero_pow (by decide)] at hv;exact ct.2.1 ((map_eq_zero _).mp hv.symm)
  have l2:ℓ^2≠2:=by
    intro hh;apply vn;have he:2/ℓ=ℓ:=(div_eq_iff l0).mpr (by rw [←hh,pow_two])
    have ee:δ=0:=by linear_combination (ell.symm.trans (he.symm.trans invell))/2
    rw [veq,ee,mul_zero]
  have H : Cb v≠0:=by
    have nz:=(_root_.map_ne_zero (algebraMap K L)).mpr ct.2.2
    unfold Cb;rw [show v^4=(v^2)^2 by ring,hv]
    simpa only [map_add,map_sub,map_mul,map_ofNat,map_pow] using nz
  have hp (a):F v (rp a)=0:=(hside a).1
  have hs (a):F (-v) (rl a)=0:=(hside a).2
  have ny:=SepticPoleFrame.frame v f hi hedge hside
  obtain ⟨Y,hY⟩:=SepticPoleBasis.basis v ℓ l0 l2 rp rl ri hp H (fun t i=>(ny i t).1)
  refine ⟨z,u,b,b0,hd,pos,neg,L,fl,nl,kL,gal,θ,t,ℓ,m,h,ht,l0,hsign,ls,good,mm,hh,l2,⟨δ,d2,ell,invell⟩,Y,?_,?_⟩
  · intro a b;rw [hY,hY];change ℓ*dot7 (join _ _ _ _) (join _ _ _ _)=_
    rw [SepticFrameGram.joined v ℓ l0 rp rl ri si hp hs (fun t i=>(ny i t).1) (fun t i=>(ny i t).2),invell,ell,veq]
    exact SepticSchur.actual _ _ _ d2 a b
  · have sco:ℓ*(θ.symm (proj CartanSeven.s)) ℓ=2:=by
      simpa [θ.apply_symm_apply,signS] using ls (θ.symm (proj CartanSeven.s))
    have rco:(θ.symm (proj (r*CartanSeven.s))) ℓ=ℓ:=by
      simpa only [θ.apply_symm_apply,signRS,ite_true,if_pos rfl] using ls (θ.symm (proj (r*CartanSeven.s)))
    intro a i;rw [hY];exact SepticGenerators.equivariant θ ℓ f hact sco rco a i
end MO430497.SignedArithmeticPoleBasis
end

-- StableAtArithmeticParameters
section
namespace MO430497.StableAtArithmeticParameters
open NumberField ArithmeticSide ArithmeticSide.LiftParameters SepticSchur SepticPencil Matrix CliffordGradingTools
open scoped NumberField
private abbrev q {F:Type*} [Field F] {n:ℕ} (M:Matrix (Fin n) (Fin n) F):=M.toQuadraticForm'
theorem at_params {K:Type} [Field K] [NumberField K] (hK:Module.finrank ℚ K=3)
    (e:K→+*ℝ) (z u:𝓞 K) (b:ℕ) (hb:0<b) (hd:UniversalCRT.d z=u^2-2*(b:𝓞 K)^2)
    (hn:e ((UniversalCRT.d z:𝓞 K):K)<0) (m h:K) (hm:m=(u:K)/(b:K)) (hh:h=(b:K)*UniversalSevenChart.S0 ((UniversalCRT.d z:𝓞 K):K) 411122):
    ∃ j:CliffordAlgebra ((2:K) • ((q (B m h)).prod (q (-T2 m))))≃ₐ[K]CliffordAlgebra ((2:K) • ((q (B m 0)).prod (q (-T2 m)))),Gr j:=by
  letI:=OddRealSevenBase.seven K (by rw [hK];decide)
  let D0:=((UniversalCRT.d z:𝓞 K):K)
  have eqD:UniversalCRT.d (z:K)=D0:=by simp [D0,UniversalCRT.d,NumberField.RingOfIntegers.coe_eq_algebraMap,map_ofNat]
  have eqv:D0=(u:K)^2-2*(b:K)^2:=by rw [show D0=((UniversalCRT.d z:𝓞 K):K) from rfl,hd];norm_cast
  have b0:(b:K)≠0:=by exact_mod_cast hb.ne'
  have he:d m=D0/(b:K)^2:=by rw [hm,eqv];unfold d;field_simp [b0]
  have neg:e (d m)<0:=by rw [he,map_div₀,map_pow,map_natCast];exact div_neg_of_neg_of_pos hn (by positivity)
  obtain ⟨ns,nt,cdisc⟩:=SepticGoodChart.good z
  have eqT:w (z:K)/s (z:K)=UniversalSevenChart.T D0 411122:=(formula _).trans (congrArg (fun t:K=>UniversalSevenChart.T t 411122) eqD)
  rw [eqT] at nt cdisc
  have den:UniversalSevenChart.B D0 411122≠0:=by intro hB;apply nt;simp [UniversalSevenChart.T,UniversalSevenChart.S0,hB]
  have num:UniversalSevenChart.V D0 411122≠0:=by intro hV;apply nt;simp [UniversalSevenChart.T,UniversalSevenChart.S0,hV]
  have target:d m*h^2=UniversalSevenChart.T D0 411122:=by rw [he,hh];change D0/(b:K)^2*((b:K)*UniversalSevenChart.S0 D0 411122)^2=_;unfold UniversalSevenChart.T;field_simp [b0]
  obtain ⟨J,gj⟩:=StableSepticComparison.compare m h D0 411122 e neg den num target cdisc
  exact ScaleGradedEquiv.scaled 2 (by norm_num) J gj
end MO430497.StableAtArithmeticParameters
end

-- OddIndexTransfer
section
namespace MO430497.OddIndexTransfer
variable {G I F : Type*} [Group G] [Fintype I] [MulAction G I] [Field F]
variable (α:G →* RingAut F) (S:Subgroup G) (s:I → G)
def correction (g:G) (i:I) := (s (g • i))⁻¹*g*s i
theorem cocycle_correct (g h:G) (i:I) : correction s (g*h) i = correction s g (h • i)*correction s h i := by
  unfold correction
  rw [mul_smul]
  group
variable (hs : ∀ g i,correction s g i ∈ S) (weight:S → F)
private def L (g:G) (i:I) := α (s (g • i)) (weight ⟨correction s g i,hs g i⟩)
def transfer (g:G) : F := ∏ i,L α S s hs weight g i
theorem mul_transfer (hw : ∀ a b:S,weight (a*b)=weight a*α (a:G) (weight b)) (g h:G) :
    transfer α S s hs weight (g*h)= transfer α S s hs weight g * α g (transfer α S s hs weight h) := by
  classical
  have localstep (i:I) : L α S s hs weight (g*h) i =
      L α S s hs weight g (h • i) * α g (L α S s hs weight h i) := by
    unfold L
    rw [show (⟨correction s (g*h) i,hs _ _⟩:S) = ⟨correction s g (h • i),hs _ _⟩ * ⟨correction s h i,hs _ _⟩ from Subtype.ext (cocycle_correct s _ _ _)]
    rw [hw,map_mul,mul_smul]
    congr 1
    change α (s (g • h • i)) (α (correction s g (h • i)) _) = α g (α (s (h • i)) _)
    rw [← RingAut.mul_apply,← RingAut.mul_apply,← map_mul,← map_mul]
    apply congrArg (fun a:G => α a _)
    unfold correction
    group
  unfold transfer
  simp_rw [localstep,Finset.prod_mul_distrib,map_prod]
  congr 1
  exact (MulAction.toPerm h).bijective.prod_comp _
theorem central_transfer (z:G) (hz:z ∈ S) (hc:z ∈ Subgroup.center G)
    (hI:∀ i:I,z • i=i) (hw:weight ⟨z,hz⟩ = -1) (ho:Odd (Fintype.card I)) :
    transfer α S s hs weight z = -1 := by
  have he (i:I) : correction s z i = z := by
    simp only [correction,hI]
    rw [mul_assoc,← Subgroup.mem_center_iff.mp hc (s i),inv_mul_cancel_left]
  have hl (i:I) : L α S s hs weight z i = -1 := by
    unfold L
    rw [show (⟨correction s z i,hs z i⟩:S) = ⟨z,hz⟩ from Subtype.ext (he i),hw,map_neg,map_one]
  simp only [transfer,hl,Finset.prod_const,Finset.card_univ,ho.neg_one_pow]
end MO430497.OddIndexTransfer
end

-- KummerWeight
section
open scoped commutatorElement
namespace MO430497.KummerWeight
variable {G K E : Type*} [Group G] [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
variable (π : G →* (E ≃ₐ[K] E)) (onto : Function.Surjective π) (w:G → Eˣ)
variable (cross : ∀ g h:G,w (g*h)=π g • w h * w g)
include onto cross in
theorem radical (hsq : ∀ g h:G,π g=π h → w g^2=w h^2) :
    ∃ x:Eˣ,∀ g:G, π g • x/x=w g^2 := by
  classical
  let s := Function.surjInv onto
  have hs (g:E ≃ₐ[K] E) : π (s g)=g := Function.rightInverse_surjInv onto g
  let v (g:E ≃ₐ[K] E) := w (s g)^2
  have hv (g:G) : v (π g)=w g^2 := hsq _ _ (hs _)
  have hc : groupCohomology.IsMulCocycle₁ v := by
    intro a b
    calc
      v (a*b) = (w (s a*s b))^2 := hsq _ _ (by rw [hs,map_mul,hs,hs])
      _ = a • v b * v a := by rw [cross,hs,mul_pow]; simp only [v,smul_pow']
  obtain ⟨x,hx⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units v hc
  exact ⟨x,fun g => (hx _).trans (hv g)⟩
include cross in
theorem nonsquare [CharZero E] (z:G) (hz : π z=1) (hcomm:z ∈ commutator G)
    (hn:w z= -1) (x:Eˣ) (hx:∀ g:G,π g • x/x=w g^2) :
    ¬∃ b:Eˣ,b^2=x := by
  rintro ⟨b,rfl⟩
  let u (g:G) := w g * b / (π g • b)
  have sq1 (g:G) : u g ^ 2 = 1 := by
    dsimp only [u]
    rw [div_pow,mul_pow,← hx g,smul_pow']
    rw [div_mul_cancel,div_self']
  have invariant (g h:G) : π g • u h = u h := by
    have hv : ((u h:Eˣ):E)^2=1 := congrArg Units.val (sq1 h)
    rcases sq_eq_one_iff.mp hv with hh|hh
    · have h1 : u h = 1 := Units.ext hh
      rw [h1,smul_one]
    · have h1 : u h = -1 := Units.ext hh
      rw [h1]; apply Units.ext; simp [AlgEquiv.smul_units_def]
  let χ : G →* Eˣ :=
    { toFun := u
      map_one' := by
        have he := cross 1 1
        simp only [one_mul,map_one,one_smul] at he
        have hw : w 1=1 := (mul_right_cancel (show w 1*w 1=1*w 1 by simpa only [one_mul] using he.symm))
        simp only [u,hw,map_one,one_smul,one_mul,div_self']
      map_mul' := by
        intro g h
        have he := invariant g h
        change w (g*h)*b/(π (g*h) • b)=w g*b/(π g • b)*(u h)
        rw [← he,map_mul,mul_smul,cross]
        simp only [u,smul_div',smul_mul']
        let A := π g • w h
        let B := π g • b
        let C := π g • π h • b
        change A * w g * b / C = w g * b / B * (A * B / C)
        rw [div_mul_div_comm, mul_comm _ B, ← mul_assoc, div_eq_div_iff_mul_eq_mul]
        ac_rfl }
  have hle : commutator G ≤ χ.ker := by
    rw [commutator_def]
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    change χ ⁅a,b⁆=1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  have h1 := hle hcomm
  change w z * b/(π z • b)=1 at h1
  rw [hz,one_smul,hn,mul_div_assoc,div_self',mul_one] at h1
  have hf : (-1:E)=1 := congrArg Units.val h1
  norm_num at hf
end MO430497.KummerWeight
end

-- ScalarActionLift
section
namespace MO430497.ScalarActionLift
open QuadraticAlgebra
variable {G K E : Type*} [Group G] [Field K] [Field E] [Algebra K E]
variable (π : G →* (E ≃ₐ[K] E)) (w:G → E) (x:E)
private abbrev T := QuadraticAlgebra E x 0
def act (g:G) (v:T x) : T x := ⟨π g v.re,w g*π g v.im⟩
theorem compose (cross:∀ g h,w (g*h)=w g*π g (w h)) (g h:G) (v:T x) :
    act π w x (g*h) v=act π w x g (act π w x h v) := by
  ext <;> simp [act,cross,mul_assoc]
theorem identity (hw:w 1=1) (v:T x) : act π w x 1 v=v := by ext <;> simp [act,hw]
def aut (hw:w 1=1) (cross:∀ g h,w (g*h)=w g*π g (w h)) (hx:∀ g,π g x=x*w g^2)
    (g:G) : T x ≃ₐ[K] T x where
  toFun := act π w x g
  invFun := act π w x g⁻¹
  left_inv v := by rw [← compose _ _ _ cross,inv_mul_cancel,identity _ _ _ hw]
  right_inv v := by rw [← compose _ _ _ cross,mul_inv_cancel,identity _ _ _ hw]
  map_add' a b := by ext <;> simp [act,mul_add]
  map_mul' a b := by ext <;> simp [act,hx] <;> ring
  commutes' k := by
    change (⟨π g (algebraMap K E k),w g*π g 0⟩:T x) = ⟨algebraMap K E k,0⟩
    rw [(π g).commutes,map_zero,mul_zero]
def action (hw:w 1=1) (cross:∀ g h,w (g*h)=w g*π g (w h)) (hx:∀ g,π g x=x*w g^2) :
    G →* (T x ≃ₐ[K] T x) where
  toFun := aut π w x hw cross hx
  map_one' := AlgEquiv.ext (identity _ _ _ hw)
  map_mul' a b := AlgEquiv.ext (compose _ _ _ cross _ _)
theorem faithful (hw:w 1=1) (cross:∀ g h,w (g*h)=w g*π g (w h)) (hx:∀ g,π g x=x*w g^2)
    (joint:∀ g,π g=1 → w g=1 → g=1) : Function.Injective (action π w x hw cross hx) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  apply joint
  · apply AlgEquiv.ext
    intro t
    have h := congrArg (fun e : T x ≃ₐ[K] T x => (e ⟨t,0⟩).re) hg
    exact h
  · have h := congrArg (fun e : T x ≃ₐ[K] T x => (e ⟨0,1⟩).im) hg
    change w g*π g 1=1 at h
    simpa using h
theorem realizes [Finite G] [FiniteDimensional K E] [IsGalois K E]
    (hir : Fact (∀ y:E,y^2≠x+0*y)) (hw:w 1=1)
    (cross:∀ g h,w (g*h)=w g*π g (w h)) (hx:∀ g,π g x=x*w g^2)
    (joint:∀ g,π g=1 → w g=1 → g=1)
    (hc:Nat.card G=2*Nat.card (E ≃ₐ[K] E)) : IsGalois K (T x) ∧
      Function.Bijective (action π w x hw cross hx) := by
  letI := hir
  haveI : FiniteDimensional K (T x) := Module.Finite.trans E _
  have hd : Nat.card G=Module.finrank K (T x) := by
    rw [hc,IsGalois.card_aut_eq_finrank,← Module.finrank_mul_finrank K E (T x),QuadraticAlgebra.finrank_eq_two,Nat.mul_comm]
  have hin := faithful π w x hw cross hx joint
  have h₁ := Nat.card_le_card_of_injective _ hin
  have h₂ : Nat.card (T x ≃ₐ[K] T x) ≤ Module.finrank K (T x) :=
    (Nat.card_le_card_of_injective (fun σ : T x ≃ₐ[K] T x => σ.toAlgHom) (fun σ τ h => AlgEquiv.ext (fun t => DFunLike.congr_fun h t))).trans (card_algHom_le_finrank K _ _)
  have hc' : Nat.card (T x ≃ₐ[K] T x) = Module.finrank K (T x) := le_antisymm h₂ (hd ▸ h₁)
  refine ⟨IsGalois.of_card_aut_eq_finrank K (T x) hc', Nat.bijective_iff_injective_and_card _ |>.2 ⟨hin,hd.trans hc'.symm⟩⟩
end MO430497.ScalarActionLift
end

-- LocalSignedLift
section
namespace MO430497.LocalSignedLift
open scoped commutatorElement
set_option maxHeartbeats 800000 in
theorem weight {G K E : Type*} [Group G] [Finite G] [Field K] [Field E] [Algebra K E]
    (π:G →* (E ≃ₐ[K] E)) (S:Subgroup G) (ho:Odd S.index)
    (z:G) (hc:z∈Subgroup.center G) (hz:z∈S)
    (v:S→Eˣ) (hv:∀ a b:S,v (a*b)=(π a • v b)*v a) (hn:v ⟨z,hz⟩= -1) :
    ∃ w:G → Eˣ,(∀ a b:G,w (a*b)=(π a • w b)*w a) ∧ w z= -1 := by
  classical
  letI := Fintype.ofFinite (G ⧸ S)
  let α : G →* RingAut E := { toFun := fun g=>(π g).toRingEquiv, map_one' := by ext; simp, map_mul' := by intro a b; ext; simp }
  let s (i:G ⧸ S) : G := i.out
  have hs (g:G) (i:G ⧸ S) : OddIndexTransfer.correction s g i∈S := by
    unfold OddIndexTransfer.correction
    rw [mul_assoc]
    apply QuotientGroup.eq.mp
    change QuotientGroup.mk (s (g • i)) = (QuotientGroup.mk (g*s i):G ⧸ S)
    rw [show QuotientGroup.mk (s (g • i)) = g • i from QuotientGroup.out_eq' _]
    change g • i=g • QuotientGroup.mk (s i)
    rw [show QuotientGroup.mk (s i)=i from QuotientGroup.out_eq' _]
  have hzI (i:G ⧸ S) : z • i=i := by
    induction i using QuotientGroup.induction_on with | _ i =>
      change QuotientGroup.mk (z*i)=QuotientGroup.mk i
      rw [(Subgroup.mem_center_iff.mp hc i).symm, QuotientGroup.mk_mul_of_mem i hz]
  let h (i:S):E := v i
  have c (a b:S):h (a*b)=h a*α a (h b) := by
    change ((v (a*b):Eˣ):E)=(v a:E)*π a (v b:E)
    rw [hv,Units.val_mul,mul_comm]
    rfl
  let t := OddIndexTransfer.transfer α S s hs h
  have ht (a b:G) : t (a*b)=t a*π a (t b) := OddIndexTransfer.mul_transfer _ _ _ _ _ c _ _
  have tz : t z= -1 := OddIndexTransfer.central_transfer _ _ _ _ _ z hz hc hzI (congrArg Units.val hn) (by rw [← Nat.card_eq_fintype_card]; exact ho)
  have hnz (g:G) : t g≠0 := by
    intro e
    have et := ht g (g⁻¹*z)
    rw [mul_inv_cancel_left,e,zero_mul,tz] at et
    exact neg_ne_zero.mpr one_ne_zero et
  let w (g:G):Eˣ := Units.mk0 _ (hnz g)
  refine ⟨w,?_,Units.ext tz⟩
  intro a b
  apply Units.ext
  change t (a*b)=π a (t b)*t a
  rw [ht,mul_comm]
end MO430497.LocalSignedLift
end

-- SignCompatibility
section
namespace MO430497.SignCompatibility
open Matrix Projectivization
open scoped MatrixGroups LinearAlgebra.Projectivization commutatorElement
private abbrev F := ZMod 7
private abbrev V := Fin 2 → F
private abbrev I := Fin 8
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private def D : GL (Fin 2) F := GeneralLinearGroup.mkOfDetNeZero (!![1,0;0,-1]:Matrix (Fin 2) (Fin 2) F) (by decide +kernel)
private theorem ddet : D.det = -1 := by decide +kernel
private def τ : Equiv.Perm I := Equiv.swap 1 3 * Equiv.swap 2 7 * Equiv.swap 4 5
private theorem mv : ∀ i:I,∃ c:F,c ≠ 0 ∧ c • MobiusModel.vec (τ i)= D.val.mulVec (MobiusModel.vec i) := by decide +kernel
private theorem acts : MobiusModel.linear D = τ := by
  apply Equiv.ext
  intro i
  apply MobiusModel.line.injective
  change MobiusModel.line (MobiusModel.line.symm (D • MobiusModel.line i))=MobiusModel.line (τ i)
  rw [MobiusModel.line.apply_symm_apply]
  change D • Projectivization.mk F (MobiusModel.vec i) _=Projectivization.mk F (MobiusModel.vec (τ i)) _
  rw [smul_mk,mk_eq_mk_iff]
  obtain ⟨c,hc,he⟩ := mv i
  exact ⟨Units.mk0 c hc,he⟩
private theorem dsgn : Equiv.Perm.sign (MobiusModel.linear D) = -1 := by
  rw [acts]
  simp [τ, Equiv.Perm.sign_swap (by decide : (1:I)≠3),Equiv.Perm.sign_swap (by decide : (2:I)≠7),
    Equiv.Perm.sign_swap (by decide : (4:I)≠5)]
set_option maxHeartbeats 1200000 in
theorem even_of_det1 (m:GL (Fin 2) F) (h:m.det=1) : Equiv.Perm.sign (MobiusModel.linear m)=1 := by
  let f := Equiv.Perm.sign.comp (MobiusModel.linear.comp (SpecialLinearGroup.toGL (n:=Fin 2) (R:=F)))
  let a : SL(2,F) := ⟨m.val,congrArg Units.val h⟩
  have hc : commutator SL(2,F) ≤ f.ker := by
    rw [commutator_def]
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    change f ⁅x,y⁆ = 1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  have hp := Matrix.SL2.commutator_eq_top (by decide : (2:F) ≠ 0) (by decide : (2:F)^2 ≠ 1)
  have ha := hc (show a ∈ commutator SL(2,F) from hp ▸ Subgroup.mem_top _)
  have h0 : SpecialLinearGroup.toGL a=m := Units.ext rfl
  change Equiv.Perm.sign (MobiusModel.linear (SpecialLinearGroup.toGL a))=1 at ha
  rwa [h0] at ha
theorem signed (m:GL (Fin 2) F) (hd : m.val.det=1 ∨ m.val.det= -1) :
    Equiv.Perm.sign (MobiusModel.linear m)=1 ↔ m.val.det=1 := by
  rcases hd with h|h
  · have hs := even_of_det1 m (Units.ext h)
    exact ⟨fun _ => h,fun _ => hs⟩
  · have hd' : m.det= -1 := Units.ext h
    have hq := even_of_det1 (m*D) (by rw [map_mul,ddet,hd']; simp)
    rw [map_mul,map_mul,dsgn] at hq
    constructor
    · intro h1
      rw [h1,one_mul] at hq
      exact False.elim ((by decide : (-1:ℤˣ) ≠ 1) hq)
    · intro h1
      exact False.elim ((by decide : (-1:F) ≠ 1) (h.symm.trans h1))
end MO430497.SignCompatibility
end

-- MixedSepticWeight
section
namespace MO430497.MixedSepticWeight
open CartanSeven SignedSeven KleinAction KleinParity FanoSpinAug FanoNormPublic NumberField
open scoped NumberField
private def par (g:group):Bool:=decide (g.val.det≠1)
private theorem oneP:par 1=false:=by simp [par]
private theorem mulP (g h:group):par (g*h)=xor (par g) (par h):=by
  simp only [par,Subgroup.coe_mul,map_mul]
  have hN:(-1:(ZMod 7)ˣ)≠1:=by decide
  rcases g.property with hg|hg <;> rcases h.property with hh|hh <;> simp [par,hg,hh,hN]
private theorem pr:par r=true:=by decide +kernel
private theorem ps:par s=true:=by decide +kernel
private theorem signP (g:group):(sign (proj g)=1) ↔ par g=false:=by
  change (Equiv.Perm.sign (ProjectiveAction.perm (proj g))=1) ↔ _
  rw [show ProjectiveAction.perm (proj g)=MobiusModel.linear g.val from ProjectiveAction.mk g.val,
    SignCompatibility.signed _ (g.property.imp (congrArg Units.val) (congrArg Units.val))]
  simp [par,Units.ext_iff,Matrix.GeneralLinearGroup.det]
theorem back {F V W:Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {Q:QuadraticForm F V} {R:QuadraticForm F W} (f:CliffordAlgebra Q≃ₐ[F]CliffordAlgebra R)
    (hf:CliffordAlgebra.involute.comp f.toAlgHom=f.toAlgHom.comp CliffordAlgebra.involute):
    CliffordAlgebra.involute.comp f.symm.toAlgHom=f.symm.toAlgHom.comp CliffordAlgebra.involute:=by
  apply DFunLike.ext;intro x
  apply f.injective
  change f (CliffordAlgebra.involute (f.symm x))=f (f.symm (CliffordAlgebra.involute x))
  rw [f.apply_symm_apply,←show CliffordAlgebra.involute (f (f.symm x))=f (CliffordAlgebra.involute (f.symm x)) from DFunLike.congr_fun hf _,f.apply_symm_apply]
variable {K E:Type} [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E]
theorem weight (θ:(E≃ₐ[K] E)≃*M) (l:E) (m h:K) (l0:l≠0) (l2:l^2≠2)
    (law:∀ g:E≃ₐ[K]E,if sign (θ g)=1 then g l=l else l*g l=2)
    (δ:E) (hd:δ^2=(algebraMap K E m)^2-2) (hl:l=algebraMap K E m+δ) (hl':2/l=algebraMap K E m-δ)
    (Y:Module.Basis (Fin 6) E (Aug E)) (gr:∀ a b,l*dot7 (Y a) (Y b)=2*SepticSchur.B (algebraMap K E m) (algebraMap K E h) a b)
    (tr:∀ a i,N (fun j=>(θ.symm (proj s)) ((Y a).val j)) i/l=(Y a).val i ∧ (θ.symm (proj (r*s))) ((Y a).val i)=(Y a).val (SepticGenerators.A i))
    (J:CliffordAlgebra (ArithmeticStableFrames.Q m 0)≃ₐ[K]CliffordAlgebra (ArithmeticStableFrames.Q m h))
    (gJ:CliffordGradingTools.Gr J):
    ∃ w:group→Eˣ,(∀ a b,w (a*b)=(θ.symm (proj a) • w b)*w a) ∧ w central= -1:=by
  let π:=θ.symm.toMonoidHom.comp proj
  obtain ⟨D,df,ed,fd,kd,tw,od,ρ,he,hc,T,hT,fT⟩:=ReferenceCartanExtension.extend π
  letI : CharZero D:=charZero_of_injective_algebraMap (algebraMap E D).injective
  letI : Invertible (2:D):=invertibleOfNonzero two_ne_zero
  letI : Invertible (2:K):=invertibleOfNonzero two_ne_zero
  let φ:=algebraMap E D
  have fs (a:K):φ (algebraMap K E a)=algebraMap K D a:=(IsScalarTower.algebraMap_apply K E D a).symm
  have pel (g):if par g then φ l*FrameGeneratorAction.rg ρ g (φ l)=2 else FrameGeneratorAction.rg ρ g (φ l)=φ l:=by
    have ww:=law (θ.symm (proj g));simp only [θ.apply_symm_apply,signP] at ww
    change if par g then φ l*ρ g (algebraMap E D l)=2 else ρ g (algebraMap E D l)=φ l
    rw [he];change if par g then φ l*φ (θ.symm (proj g) l)=2 else φ (θ.symm (proj g) l)=φ l
    cases hg:par g <;> simp [hg] at ww ⊢
    · rw [ww]
    · rw [←map_mul,ww,map_ofNat]
  obtain ⟨Z,grZ,trZ⟩:=ComparisonPoleFrames.extendFrame φ Y _ _ _ (π s).toRingEquiv (π (r*s)).toRingEquiv
    (ρ s).toRingEquiv (ρ (r*s)).toRingEquiv (he s) (he _) gr tr
  simp only [fs] at grZ
  have hδ:(φ δ)^2=(algebraMap K D m)^2-2:=by rw [←map_pow,hd,map_sub,map_pow,fs,map_ofNat]
  have hl1:φ l=algebraMap K D m+φ δ:=by rw [hl,map_add,fs]
  have hl2:2/φ l=algebraMap K D m-φ δ:=by
    have ee:=congrArg φ hl';simpa only [map_div₀,map_ofNat,map_sub,fs] using ee
  have hneq:(φ l)^2≠2:=by intro hh;apply l2;apply φ.injective;rw [map_pow,map_ofNat,hh]
  have lne:φ l≠0:=(_root_.map_ne_zero φ).mpr l0
  obtain ⟨Z0,gr0,odd,even⟩:=ReferencePoleBasis.basis T (algebraMap K D m) (φ δ) (φ l) hT hδ hl1 hl2 lne hneq
  have hcen:ρ central=1:=hc _ (by change θ.symm (proj central)=1;rw [proj_central,map_one])
  have p0:par central=false:=(signP _).mp (by rw [proj_central,map_one])
  have pRS:par (r*s)=false:=by rw [mulP,pr,ps];rfl
  have hsT:ρ s T=T:=by simpa only [CartanSpinMarked.sub_s] using fT (CartanSpinMarked.subword (0,true))
  have hrT:ρ (r*s) T=T:=by simpa only [CartanSpinMarked.sub_rs] using fT (CartanSpinMarked.subword (1,true))
  have so:φ l*ρ s (φ l)=2:=by have H:=pel s;rw [ps] at H;exact H
  have rr:ρ (r*s) (φ l)=φ l:=by have H:=pel (r*s);rw [pRS] at H;exact H
  have so0:=odd (ρ s).toRingEquiv hsT so
  have rr0:=even (ρ (r*s)).toRingEquiv hrT rr
  let cc:=FrameGeneratorAction.C ρ (φ l) par mulP oneP pel
  have o (Y':Module.Basis (Fin 6) D (Aug D))
      (hw:∀ a i,N (fun j=>ρ s ((Y' a).val j)) i/(φ l)=(Y' a).val i):∀ a,cc.a s (Y' a)=Y' a:=by
    intro a;apply Subtype.ext;funext i
    change (FanoVectorAction.act _ _ (par s) _).val i=_;rw [ps];exact hw a i
  have even0 (a):cc.a (r*s) (Z0 a)=Z0 a:=by
    apply Subtype.ext;funext i;change (FanoVectorAction.act (ρ (r*s)).toRingEquiv (φ l) (par (r*s)) (Z0 a)).val i=_;rw [pRS];exact rr0 a i
  have evenZ (a i): (cc.a (r*s) (Z a)).val i=(Z a).val (SepticGenerators.A i):=by
    change (FanoVectorAction.act (ρ (r*s)).toRingEquiv (φ l) (par (r*s)) (Z a)).val i=_;rw [pRS];exact (trZ a i).2
  have mn:(algebraMap K D m)^2≠2:=by
    intro hh;rw [hh,sub_self] at hδ
    have dz:φ δ=0:=by by_contra hh;exact (pow_ne_zero _ hh) hδ
    apply hneq;rw [hl1,dz,add_zero,hh]
  obtain ⟨w,ww,wc⟩:=StableTwoFrames.extract ρ m h (φ l) par mulP oneP pel lne mn pr ps hcen p0 Z Z0 grZ
    (by simpa only [map_zero] using gr0) (o Z (fun a i=>(trZ a i).1)) evenZ (o Z0 so0) even0 J gJ
  let π1:normalizer→*(E≃+*E):=(ReferenceCartanExtension.restrictRing.comp π).comp normalizer.subtype
  let π2:normalizer→*(D≃+*D):=(ReferenceCartanExtension.restrictRing.comp ρ).comp normalizer.subtype
  obtain ⟨v,hv,vz⟩:=OddBaseSpin.odd_norm_of_cross π1 π2 (fun g x=>he g x) od w ww ⟨central,central_mem⟩ wc
  apply LocalSignedLift.weight π normalizer (by rw [CartanSeven.index];decide) central SignedSeven.center central_mem v _ vz
  intro a b;apply Units.ext;change (v (a*b):E)=π a (v b:E)*(v a:E);rw [mul_comm];exact hv a b
end MO430497.MixedSepticWeight
end

-- ValuationTransport
section
namespace MO430497.ValuationTransport
open IsDedekindDomain Ideal WithZero
theorem integral {R:Type*} [CommRing R] [IsDedekindDomain R]
    (v w:HeightOneSpectrum R) (σ:R≃+*R) (hw:w.asIdeal=v.asIdeal.map σ) (x:R) :
    v.intValuation x=w.intValuation (σ x) := by
  by_cases hx:x=0
  · simp [hx]
  have hy : σ x ≠ 0 := by simpa only [map_zero] using σ.injective.ne hx
  let a:=multiplicity v.asIdeal (Ideal.span {x})
  let b:=multiplicity w.asIdeal (Ideal.span {σ x})
  have ha := v.intValuation_eq_exp_neg_multiplicity hx
  have hb := w.intValuation_eq_exp_neg_multiplicity hy
  have h (n:ℕ) : n≤a ↔ n≤b := by
    have hi : x∈v.asIdeal^n ↔ σ x ∈ w.asIdeal^n := by
      rw [hw,← Ideal.map_pow]
      change x∈v.asIdeal^n ↔ σ x∈(v.asIdeal^n).map (σ:R→+*R)
      rw [Ideal.map_comap_of_equiv]
      simp [Ideal.mem_comap]
    rw [← v.intValuation_le_pow_iff_mem,← w.intValuation_le_pow_iff_mem,ha,hb,exp_le_exp,exp_le_exp] at hi
    simpa [a,b] using hi
  rw [ha,hb]
  exact congrArg (fun t:ℕ => exp (-(t:ℤ))) (le_antisymm ((h a).mp le_rfl) ((h b).mpr le_rfl))
theorem field {R K:Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (v w:HeightOneSpectrum R) (σ:R≃+*R) (τ:K≃+*K) (he:∀ r,τ (algebraMap R K r)=algebraMap R K (σ r))
    (hw:w.asIdeal=v.asIdeal.map σ) (x:K) : v.valuation K x = w.valuation K (τ x) := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (A:=R) x
  rw [map_div₀,map_div₀,map_div₀,he,he]
  simp only [HeightOneSpectrum.valuation_of_algebraMap,integral v w σ hw]
open NumberField IsIntegralClosure
open scoped NumberField
theorem parity_over {K E:Type*} [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E] [IsGalois K E]
    (p:Ideal (𝓞 K)) (v w:HeightOneSpectrum (𝓞 E))
    (hv:v.asIdeal∈p.primesOver (𝓞 E)) (hw:w.asIdeal∈p.primesOver (𝓞 E))
    (x:Eˣ) (h:∀ g:E ≃ₐ[K] E,∃ b:Eˣ,g (x:E)=(x:E)*(b:E)^2) :
    (v.valuation E (x:E)).log % 2=(w.valuation E (x:E)).log % 2 := by
  obtain ⟨g,hg⟩ := Ideal.exists_comap_galRestrict_eq (𝓞 K) K E (𝓞 E) hw hv
  let σ := (galRestrict (𝓞 K) K E (𝓞 E) g).toRingEquiv
  have he : w.asIdeal=Ideal.map σ v.asIdeal := by
    rw [←hg]
    exact (Ideal.map_comap_of_surjective (σ:𝓞 E →+* 𝓞 E) σ.surjective _).symm
  have hval := field v w σ g.toRingEquiv (fun a => (algebraMap_galRestrict_apply (𝓞 K) g a).symm) he (x:E)
  obtain ⟨b,hb⟩ := h g
  change v.valuation E (x:E)=w.valuation E (g (x:E)) at hval
  rw [hb,map_mul,map_pow] at hval
  have h₁ : w.valuation E (x:E)≠0 := by simp
  have h₂ : w.valuation E (b:E)^2≠0 := by simp
  rw [hval,log_mul h₁ h₂,log_pow]
  simp only [two_nsmul]
  omega
end MO430497.ValuationTransport
end

-- TameTwistPlaces
section
namespace MO430497.TameTwistPlaces
open Function
theorem choose_scalar {R I : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
    [Fintype I] [Nonempty I] (P : I → Ideal R) (hPi : Injective P)
    (hP0 : ∀ i, P i ≠ ⊥) (hP1 : ∀ i, (P i).IsMaximal) (s : I → Bool) :
    ∃ a : R, a ≠ 0 ∧ ∀ i, (s i = true → a ∈ P i ∧ a ∉ P i ^ 2) ∧
      (s i = false → a ∉ P i) := by
  classical
  have hpi (i : I) := Ideal.exists_mem_pow_notMem_pow_succ (P i) (hP0 i) (hP1 i).ne_top 1
  simp only [pow_one] at hpi
  choose u hU using hpi
  let x (i : I) := if s i then u i else (1:R)
  have hcop : Pairwise (IsCoprime on (fun i => (P i)^2)) := by
    intro i j hij
    haveI := hP1 i
    haveI := hP1 j
    exact (Ideal.isCoprime_of_isMaximal (hPi.ne hij)).pow
  obtain ⟨a,ha⟩ := Ideal.exists_forall_sub_mem_ideal hcop x
  have h (i : I) := ha i
  have hl (i : I) : P i ^ 2 ≤ P i := Ideal.pow_le_self (by decide)
  have aux (i : I) : (s i = true → a ∈ P i ∧ a ∉ P i ^ 2) ∧ (s i = false → a ∉ P i) := by
    constructor
    · intro hs
      have ht : a-u i ∈ P i ^ 2 := by simpa only [x,hs,if_true,Bool.true_eq] using h i
      refine ⟨?_,fun hm => (hU i).2 ?_⟩
      · simpa using (P i).add_mem (hl i ht) (hU i).1
      · simpa using ((P i)^2).sub_mem hm ht
    · intro hs hm
      have ht : a-1 ∈ P i ^ 2 := by simpa only [x,hs,if_false,Bool.false_eq_true] using h i
      apply (hP1 i).ne_top
      apply (Ideal.eq_top_iff_one _).mpr
      simpa using (P i).sub_mem hm (hl i ht)
  refine ⟨a,?_,aux⟩
  rintro rfl
  obtain ⟨i⟩ := ‹Nonempty I›
  cases hi : s i with
  | false => exact (aux i).2 hi (P i).zero_mem
  | true => exact ((aux i).1 hi).2 ((P i)^2).zero_mem
end MO430497.TameTwistPlaces
end

-- CRTParityTwist
section
namespace MO430497.CRTParityTwist
open IsDedekindDomain Ideal WithZero NumberField
open scoped NumberField
variable {K E:Type*} [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E] [IsGalois K E]
private theorem base_one (v:HeightOneSpectrum (𝓞 K)) (a:𝓞 K) (ha:a≠0) (hm:a∈v.asIdeal)
    (hn:a∉v.asIdeal^2) : (v.valuation K (a:K)).log = -1 := by
  have h1 : v.intValuation a ≤ exp (-(1:ℤ)) := (v.intValuation_le_pow_iff_mem a 1).mpr (by simpa using hm)
  have h2 : ¬ v.intValuation a ≤ exp (-(2:ℤ)) := fun e=>hn ((v.intValuation_le_pow_iff_mem a 2).mp e)
  have hh := v.intValuation_eq_exp_neg_multiplicity ha
  rw [hh,exp_le_exp] at h1 h2
  change (v.valuation K (algebraMap (𝓞 K) K a)).log= -1
  rw [HeightOneSpectrum.valuation_of_algebraMap,hh,log_exp]
  omega
theorem correct {I:Type*} [Fintype I] [Nonempty I] (v:I→HeightOneSpectrum (𝓞 K))
    (vi:Function.Injective (fun i=>(v i).asIdeal))
    (he:∀ i,∀ w:HeightOneSpectrum (𝓞 E), w.asIdeal ∈ (v i).asIdeal.primesOver (𝓞 E) →
      (v i).asIdeal.ramificationIdx' w.asIdeal=1)
    (x:Eˣ) (h:∀ g:E≃ₐ[K]E,∃ b:Eˣ,g (x:E)=(x:E)*(b:E)^2) :
    ∃ a:𝓞 K,a≠0 ∧ ∀ i,∀ w:HeightOneSpectrum (𝓞 E),w.asIdeal∈(v i).asIdeal.primesOver (𝓞 E) →
      ∃ b:E,b≠0 ∧ w.valuation E (algebraMap K E (a:K)*(x:E))=(w.valuation E b)^2 := by
  classical
  have reps (i:I) : ∃ w:HeightOneSpectrum (𝓞 E), w.asIdeal∈(v i).asIdeal.primesOver (𝓞 E) := by
    obtain ⟨P,hmax,hover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S:=𝓞 E) (v i).asIdeal
    have hm : P∈(v i).asIdeal.primesOver (𝓞 E) := ⟨hmax.isPrime,hover⟩
    exact ⟨⟨P,hmax.isPrime,Ideal.ne_bot_of_mem_primesOver (v i).ne_bot hm⟩,hm⟩
  choose u hu using reps
  let par (i:I) := decide ((((u i).valuation E (x:E)).log % 2) = 1)
  obtain ⟨a,ha,hs⟩ := TameTwistPlaces.choose_scalar (fun i=>(v i).asIdeal) vi (fun i=>(v i).ne_bot)
    (fun i=>(v i).isMaximal) par
  refine ⟨a,ha,?_⟩
  intro i w hw
  letI := hw.2
  have hmap := (v i).valuation_liesOver E w (a:K)
  rw [he i w hw,pow_one] at hmap
  have haK : (a:K) ≠0 := by exact_mod_cast ha
  have ae:algebraMap K E (a:K)≠0 := (map_ne_zero (algebraMap K E)).mpr haK
  have vx : w.valuation E (x:E)≠0 := by simp
  have va : w.valuation E (algebraMap K E (a:K))≠0 := by simp [ae]
  have same := ValuationTransport.parity_over (v i).asIdeal (u i) w (hu i) hw x h
  let y := algebraMap K E (a:K)*(x:E)
  have hn : w.valuation E y≠0 := by simp [y,ae]
  have zero : (w.valuation E y).log%2=0 := by
    dsimp only [y]
    rw [map_mul,log_mul va vx,←hmap]
    cases e : par i with
    | true =>
      obtain ⟨h₁,h₂⟩ := (hs i).1 e
      rw [base_one _ _ ha h₁ h₂]
      have hor : ((u i).valuation E (x:E)).log%2=1 := of_decide_eq_true e
      omega
    | false =>
      have hn := (hs i).2 e
      rw [(v i).valuation_eq_one_iff_notMem.mpr hn,log_one,zero_add]
      have hfalse : ¬((u i).valuation E (x:E)).log%2=1 := of_decide_eq_false e
      omega
  obtain ⟨b,hb⟩ := w.valuation_surjective E (exp ((w.valuation E y).log / 2))
  refine ⟨b,(Valuation.ne_zero_iff _).mp (by rw [hb]; exact WithZero.coe_ne_zero),?_⟩
  change w.valuation E y = (w.valuation E b)^2
  calc
    _ = exp ((w.valuation E y).log) := (exp_log hn).symm
    _ = _ := by
      rw [hb,← exp_nsmul]
      apply congrArg exp
      simp only [two_nsmul]
      omega
end MO430497.CRTParityTwist
end

-- RadicalAction
section
namespace MO430497.SignedCocycleRealization
open scoped commutatorElement
theorem of_radical {G K E : Type*} [Group G] [Finite G] [Field K] [Field E] [CharZero E]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    (π : G →* (E ≃ₐ[K] E))
    (w:G → Eˣ) (cross : ∀ g h:G,w (g*h)=π g • w h * w g)
    (z:G) (hz:π z=1) (hn:w z= -1) (hcom:z∈commutator G)
    (hk:∀ g:G,π g=1 → g=1 ∨ g=z)
    (hc:Nat.card G=2*Nat.card (E ≃ₐ[K] E)) (x:Eˣ) (hx:∀ g:G,π g • x/x=w g^2) :
    ∃ (_ : Fact (∀ t:E,t^2≠(x:E)+0*t)), IsGalois K (QuadraticAlgebra E (x:E) 0) ∧
      ∃ ψ : G ≃* (QuadraticAlgebra E (x:E) 0 ≃ₐ[K] QuadraticAlgebra E (x:E) 0),
        ∀ g:G,∀ t:E,ψ g (QuadraticAlgebra.C t)=QuadraticAlgebra.C (π g t) := by
  classical
  have hu : w 1=1 := by
    have h := cross 1 1
    simp only [one_mul,map_one,one_smul] at h
    exact mul_right_cancel (show w 1*w 1=1*w 1 by simpa only [one_mul] using h.symm)
  have ns := KummerWeight.nonsquare π w cross z hz hcom hn x hx
  have hir : Fact (∀ t:E,t^2≠(x:E)+0*t) := ⟨by
    intro t ht
    have eq : t^2=(x:E) := by simpa using ht
    have h0 : t≠0 := by intro h; rw [h,zero_pow (by decide)] at eq; exact x.ne_zero eq.symm
    exact ns ⟨Units.mk0 t h0,Units.ext eq⟩⟩
  letI := hir
  let v (g:G) : E := w g
  have hunit : v 1=1 := congrArg Units.val hu
  have hcross (g h:G) : v (g*h) = v g*π g (v h) := by
    simpa only [v,Units.val_mul,AlgEquiv.smul_units_def,Units.coe_map,MonoidHom.coe_coe,mul_comm] using congrArg Units.val (cross g h)
  have hsq (g:G) : π g (x:E)=(x:E)*v g^2 := by
    have h := congrArg Units.val ((div_eq_iff_eq_mul.mp (hx g)))
    simpa only [v,Units.val_mul,Units.val_pow_eq_pow_val,AlgEquiv.smul_units_def,Units.coe_map,MonoidHom.coe_coe,mul_comm] using h
  have hj (g:G) (h:π g=1) (h':v g=1) : g=1 := by
    rcases hk _ h with he|he
    · exact he
    rw [he] at h'
    have hn' : v z=(-1:E) := congrArg Units.val hn
    rw [hn'] at h'
    norm_num at h'
  obtain ⟨hg,hbij⟩ := ScalarActionLift.realizes π v (x:E) hir hunit hcross hsq hj hc
  refine ⟨hir,hg,MulEquiv.ofBijective _ hbij,?_⟩
  intro g t
  apply QuadraticAlgebra.ext <;> simp [ScalarActionLift.action,ScalarActionLift.aut,ScalarActionLift.act]
end MO430497.SignedCocycleRealization
end

-- WeightedSignedExtension
section
namespace MO430497.WeightedSignedExtension
open NumberField IsDedekindDomain
open scoped NumberField
open CartanSeven SignedSeven
open scoped commutatorElement MatrixGroups
theorem exists_extension {K E:Type*} [Field K] [Field E] [NumberField K] [NumberField E]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E] (ψ : (E ≃ₐ[K] E) ≃* PGL(Fin 2,ZMod 7))
    {I:Type*} [Fintype I] [Nonempty I] (v:I→HeightOneSpectrum (𝓞 K))
    (vi:Function.Injective (fun i=>(v i).asIdeal))
    (he:∀ i,∀ w:HeightOneSpectrum (𝓞 E), w.asIdeal ∈ (v i).asIdeal.primesOver (𝓞 E) →
      (v i).asIdeal.ramificationIdx' w.asIdeal=1)
    (w:SignedSeven.group→Eˣ) (hw:∀ g h,w (g*h)=(ψ.symm (proj g) • w h)*w g) (hn:w central= -1) :
    ∃ (x:Eˣ) (_:Fact (∀ t:E,t^2≠(x:E)+0*t)), IsGalois K (QuadraticAlgebra E (x:E) 0) ∧
      (∀ i,∀ w:HeightOneSpectrum (𝓞 E),w.asIdeal∈(v i).asIdeal.primesOver (𝓞 E) →
        ∃ b:E,b≠0 ∧ w.valuation E (x:E)=(w.valuation E b)^2) ∧
      ∃ χ : SignedSeven.group ≃* (QuadraticAlgebra E (x:E) 0 ≃ₐ[K] QuadraticAlgebra E (x:E) 0),
        ∀ g:SignedSeven.group,∀ t:E,χ g (QuadraticAlgebra.C t)=QuadraticAlgebra.C (ψ.symm (proj g) t) := by
  classical
  let π := ψ.symm.toMonoidHom.comp SignedSeven.proj
  have hz : π central=1 := by change ψ.symm (proj central)=1; rw [proj_central,map_one]
  have hc (g h):w (g*h)=π g • w h*w g:=hw g h
  have hk (g) (h:π g=1) : g=1 ∨ g=central := kernel g (ψ.symm.injective (h.trans ψ.symm.map_one.symm))
  have hsq (g h:SignedSeven.group) (e:π g=π h) : w g^2=w h^2 := by
    have e' : π (g*h⁻¹)=1 := by rw [map_mul,e,map_inv,mul_inv_cancel]
    rcases hk _ e' with e0|ez
    · have t : g=h := mul_inv_eq_one.mp e0
      rw [t]
    · have t : g=central*h := by rw [← ez,inv_mul_cancel_right]
      rw [t,hc,hz,one_smul,hn,mul_pow,neg_one_sq,mul_one]
  have onto : Function.Surjective π := ψ.symm.surjective.comp surj
  obtain ⟨x,hx⟩ := KummerWeight.radical π onto w hc hsq
  have stable (σ:E≃ₐ[K]E) : ∃ b:Eˣ,σ (x:E)=(x:E)*(b:E)^2 := by
    obtain ⟨g,rfl⟩ := onto σ
    exact ⟨w g, by simpa [AlgEquiv.smul_units_def,mul_comm] using congrArg Units.val (div_eq_iff_eq_mul.mp (hx g))⟩
  obtain ⟨a,ha,even⟩ := CRTParityTwist.correct v vi he x stable
  have haK : (a:K)≠0 := by exact_mod_cast ha
  let c:Eˣ := Units.map (algebraMap K E).toMonoidHom (Units.mk0 (a:K) haK)
  have fixed (g:SignedSeven.group) : π g • c=c := by
    apply Units.ext
    change π g (algebraMap K E (a:K)) = algebraMap K E (a:K)
    exact (π g).commutes _
  have hy (g:SignedSeven.group) : π g • (c*x)/(c*x) = w g^2 := by
    rw [smul_mul',fixed,← hx, mul_div_mul_comm, div_self',one_mul]
  obtain ⟨hir,gal,χ,hχ⟩ := SignedCocycleRealization.of_radical π w hc central hz hn central_comm hk
    (by rw [SignedSeven.card,Nat.card_congr ψ.toEquiv]) (c*x) hy
  exact ⟨c*x,hir,gal,even,χ,hχ⟩
end MO430497.WeightedSignedExtension
end

-- EvenQuadratic
section
namespace MO430497.IntegralRoots
open Polynomial
variable {R S L : Type*} [CommRing R] [CommRing S] [CommRing L] [IsDomain L]
  [IsDomain S] [Algebra R S] [Algebra S L] [Algebra R L] [IsScalarTower R S L] [IsIntegralClosure S R L]
theorem split_roots (f : R[X]) (hm : f.Monic) (hf : (f.map (algebraMap R L)).Splits) :
    (f.map (algebraMap R S)).Splits := by
  apply Splits.of_splits_map_of_injective (i := algebraMap S L) (IsIntegralClosure.algebraMap_injective S R L)
  · simpa only [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] using hf
  · intro a ha
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at ha
    have hm' := (mem_roots (hm.map (algebraMap R L)).ne_zero).1 ha
    have hint : IsIntegral R a := ⟨f,hm, by simpa only [IsRoot.def,eval_map,aeval_def] using hm'⟩
    exact IsIntegralClosure.isIntegral_iff (A := S) |>.mp hint
end MO430497.IntegralRoots
namespace MO430497.UnramifiedRoots
open Polynomial
variable {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsDomain S]
  [Group G] [MulSemiringAction G S] [SMulCommClass G R S]
theorem inj_reduction {f : R[X]} (hf : (f.map (algebraMap R S)).Splits) (hm : f.Monic)
    (P : Ideal S) [P.IsPrime] (hs : (f.map (algebraMap R (S ⧸ P))).Separable) :
    Set.InjOn (Ideal.Quotient.mk P) (f.rootSet S) := by
  classical
  let π : S →ₐ[R] S ⧸ P := Ideal.Quotient.mkₐ R P
  have he := hf.image_rootSet_of_map_ne_zero π (hm.map _).ne_zero
  have hsp : (f.map (algebraMap R (S ⧸ P))).Splits := by
    simpa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq R S (S ⧸ P)] using hf.map (Ideal.Quotient.mk P)
  refine Set.injOn_of_ncard_image_eq ?_ (f.rootSet_finite S)
  apply le_antisymm (Set.ncard_image_le)
  change (f.rootSet S).ncard ≤ (π '' f.rootSet S).ncard
  rw [he, rootSet_def f (S ⧸ P), Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (nodup_roots hs)]
  rw [← hsp.natDegree_eq_card_roots, hm.natDegree_map]
  exact f.ncard_rootSet_le S
theorem ramIdx_one [IsDomain R] [Module.Finite R S] [Module.Flat R S] [Finite G]
    [IsGaloisGroup G R S] {f : R[X]}
    (hf : (f.map (algebraMap R S)).Splits) (hm : f.Monic)
    (p : Ideal R) (P : Ideal S) [P.LiesOver p] [p.IsPrime] [P.IsPrime]
    [PerfectField p.ResidueField] (hs : (f.map (algebraMap R (S ⧸ P))).Separable)
    (ha : Function.Injective (MulAction.toPermHom G (f.rootSet S))) :
    P.ramificationIdx R = 1 := by
  classical
  have hinj := inj_reduction hf hm P hs
  have hi : P.inertia G = ⊥ := by
    apply bot_unique
    intro g hg
    apply ha
    rw [map_one]
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change g • (x : S) = (x : S)
    exact hinj (g • x).property x.property ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (hg (x : S)))
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx p P G, ← Ideal.card_inertia_eq_ramificationIdxIn (G := G) p P, hi]
  exact Nat.card_unique
end MO430497.UnramifiedRoots
namespace MO430497.NumberFieldPrime
open Polynomial NumberField
open scoped NumberField
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L]
theorem splitfield_prime (f : (𝓞 K)[X]) (hm : f.Monic)
    [IsSplittingField K L (f.map (algebraMap (𝓞 K) K))]
    (P : Ideal (𝓞 L)) [P.IsPrime] [PerfectField (P.under (𝓞 K)).ResidueField]
    (hs : (f.map (algebraMap (𝓞 K) ((𝓞 L) ⧸ P))).Separable) :
    P.ramificationIdx (𝓞 K) = 1 := by
  classical
  let F := f.map (algebraMap (𝓞 K) K)
  have hsplit : (f.map (algebraMap (𝓞 K) L)).Splits := by
    simpa only [F,Polynomial.map_map, ← IsScalarTower.algebraMap_eq] using IsSplittingField.splits L F
  have hf := MO430497.IntegralRoots.split_roots (S := 𝓞 L) f hm hsplit
  apply MO430497.UnramifiedRoots.ramIdx_one (G := L ≃ₐ[K] L) hf hm (P.under (𝓞 K)) P hs
  intro g h he
  apply AlgEquiv.ext
  intro x
  apply (AlgHom.mem_equalizer g.toAlgHom h.toAlgHom x).mp
  have htop := IsSplittingField.adjoin_rootSet L F
  have hle : Algebra.adjoin K (F.rootSet L : Set L) ≤ g.toAlgHom.equalizer h.toAlgHom := by
    apply Algebra.adjoin_le
    intro a ha
    have haroot := ((hm.map (algebraMap (𝓞 K) K)).mem_rootSet).mp ha
    have hh : aeval a f = 0 := by
      simpa only [F,aeval_map_algebraMap] using haroot
    obtain ⟨b, hb⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 L) (R := 𝓞 K) (B := L)).mp
      (show IsIntegral (𝓞 K) a from ⟨f,hm,hh⟩)
    have hbr : b ∈ f.rootSet (𝓞 L) := by
      apply hm.mem_rootSet.mpr
      apply IsIntegralClosure.algebraMap_injective (𝓞 L) (𝓞 K) L
      rw [map_zero,← aeval_algebraMap_apply,hb]; exact hh
    have heq := congrArg (fun σ : Equiv.Perm (f.rootSet (𝓞 L)) => (σ ⟨b,hbr⟩).val) he
    have heq' := congrArg (algebraMap (𝓞 L) L) heq
    change g a = h a
    rw [← hb]
    exact heq'
  apply hle
  rw [htop]; trivial
end MO430497.NumberFieldPrime
namespace MO430497.QuadraticUnramified
open Polynomial NumberField
open scoped NumberField
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L]
theorem at_prime (P : Ideal (𝓞 L)) [P.IsMaximal] [PerfectField (P.under (𝓞 K)).ResidueField]
    (p : ℕ) (hp : p.Prime) (h2 : 2 < p) (hpP : (p:𝓞 L) ∈ P)
    (u : 𝓞 K) (hu : algebraMap (𝓞 K) (𝓞 L) u ∉ P)
    [IsSplittingField K L (((X : (𝓞 K)[X])^2-C u).map (algebraMap (𝓞 K) K))] :
    P.ramificationIdx (𝓞 K) = 1 := by
  let k := (𝓞 L) ⧸ P
  letI : Field k := Ideal.Quotient.field P
  haveI : Fact p.Prime := ⟨hp⟩
  have hpc : (p:k)=0 := by
    rw [show (p:k) = Ideal.Quotient.mk P (p:𝓞 L) from (map_natCast _ _).symm,Ideal.Quotient.eq_zero_iff_mem]
    exact hpP
  haveI : CharP k p := (CharP.charP_iff_prime_eq_zero hp).2 hpc
  apply NumberFieldPrime.splitfield_prime ((X : (𝓞 K)[X])^2-C u) (monic_X_pow_sub_C _ (by decide)) P
  have hunit : algebraMap (𝓞 K) k u ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) k]
    exact (Ideal.Quotient.eq_zero_iff_mem.not).2 hu
  simpa only [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C] using
    separable_X_pow_sub_C' p 2 (algebraMap (𝓞 K) k u)
      (fun hd => (not_le_of_gt h2) (Nat.le_of_dvd (by decide) hd)) hunit
end MO430497.QuadraticUnramified
namespace MO430497.LocalSquareRepair
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
theorem unit_rep {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)
    (x b : K) (hb : b ≠ 0) (hx : v.valuation K x = (v.valuation K b)^2) :
    ∃ a : R, a ∉ v.asIdeal ∧ ∃ c : K, c ≠ 0 ∧ x = algebraMap R K a * c^2 := by
  let w := v.valuation K
  let y := x/b^2
  have hwb : w b ≠ 0 := (Valuation.ne_zero_iff _).mpr hb
  have hy : w y = 1 := by
    dsimp only [y]
    rw [map_div₀,map_pow,hx,div_self (pow_ne_zero 2 hwb)]
  have hy' : y ∈ valuationSubringAtPrime K v := by
    rw [valuationSubringAtPrime_eq_valuationSubring]
    exact hy.le
  obtain ⟨a,s,hs,he⟩ := hy'
  have he' : algebraMap R K a / algebraMap R K s = y := by simpa only [div_eq_mul_inv] using he.symm
  have hs' : s ∉ v.asIdeal := hs
  have h0 : algebraMap R K s ≠ 0 := by
    intro h
    have hh := IsFractionRing.injective R K (h.trans (map_zero _).symm)
    exact hs' (hh ▸ v.asIdeal.zero_mem)
  have hsa : w (algebraMap R K s) = 1 := v.valuation_eq_one_iff_notMem.mpr hs'
  have hwa : w (algebraMap R K a) = 1 := by
    rw [← he',map_div₀,hsa,div_one] at hy
    exact hy
  have ha : a ∉ v.asIdeal := v.valuation_eq_one_iff_notMem.mp hwa
  refine ⟨a*s,fun h => v.isPrime.mul_mem_iff_mem_or_mem.mp h |>.elim ha hs',b/(algebraMap R K s),div_ne_zero hb h0,?_⟩
  dsimp only [y] at he'
  rw [map_mul]
  field_simp at he' ⊢
  linear_combination -he'
end MO430497.LocalSquareRepair
namespace MO430497.SquareclassField
open Polynomial
theorem change_radical {K L : Type*} [Field K] [Field L] [Algebra K L]
    (x u c : K) (hc : c ≠ 0) (hx : x=u*c^2)
    [IsSplittingField K L ((X:K[X])^2-C x)] : IsSplittingField K L ((X:K[X])^2-C u) := by
  let j := algebraMap K L
  have hj : j c ≠ 0 := by simpa only [map_zero] using j.injective.ne hc
  have hs := IsSplittingField.splits L ((X:K[X])^2-C x)
  simp only [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C] at hs
  obtain ⟨r,hr⟩ := hs.exists_eval_eq_zero (degree_ne_of_natDegree_ne (show (X^2-C (j x)).natDegree ≠ 0 by
    rw [natDegree_X_pow_sub_C]; decide))
  simp only [eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] at hr
  have sq (v:L) (hv:v^2=j x) : (v/j c)^2=j u := by rw [div_pow,hv,hx,map_mul,map_pow]; field_simp
  have hv := sq r hr
  constructor
  · rw [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,
      show X^2 - C (j u) = (X-C (r/j c))*(X-C (-(r/j c))) from (by rw [← hv,map_neg,map_pow]; ring)]
    exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)
  · apply top_unique
    rw [← IsSplittingField.adjoin_rootSet L ((X:K[X])^2-C x)]
    apply Algebra.adjoin_le
    intro y hy
    have hmon (s : K) : ((X:K[X])^2-C s).Monic := monic_X_pow_sub_C s (by decide)
    have hy' := (hmon x).mem_rootSet.mp hy
    have hy0 : y^2=j x := by simpa [j,sub_eq_zero] using hy'
    have hv0 : y/j c ∈ ((X:K[X])^2-C u).rootSet L := (hmon u).mem_rootSet.mpr (by simpa [j] using sub_eq_zero.mpr (sq y hy0))
    let S := Algebra.adjoin K (((X:K[X])^2-C u).rootSet L : Set L)
    have hdiv : y/j c ∈ S := Algebra.subset_adjoin hv0
    have hmul := S.mul_mem hdiv (S.algebraMap_mem c)
    change y / j c * j c ∈ S at hmul
    rwa [div_mul_cancel₀ _ hj] at hmul
end MO430497.SquareclassField
namespace MO430497.EvenQuadratic
open NumberField Polynomial IsDedekindDomain
open scoped NumberField
theorem unramified {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L]
    (P : Ideal (𝓞 L)) [P.IsMaximal] [PerfectField (P.under (𝓞 K)).ResidueField]
    (v : HeightOneSpectrum (𝓞 K)) (hP : v.asIdeal = P.under (𝓞 K))
    (p : ℕ) (hp : p.Prime) (hodd : 2 < p) (hpP : (p:𝓞 L) ∈ P)
    (x b : K) (hb : b ≠ 0) (he : v.valuation K x = (v.valuation K b)^2)
    [IsSplittingField K L ((X:K[X])^2-C x)] : P.ramificationIdx (𝓞 K) = 1 := by
  obtain ⟨u,hu,c,hc,hx⟩ := LocalSquareRepair.unit_rep v x b hb he
  have hs := SquareclassField.change_radical (L:=L) x _ c hc hx
  haveI : IsSplittingField K L (((X:(𝓞 K)[X])^2-C u).map (algebraMap (𝓞 K) K)) := by
    simpa only [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C] using hs
  rw [hP] at hu
  exact QuadraticUnramified.at_prime P p hp hodd hpP u hu
end MO430497.EvenQuadratic
end

-- QAUnramified
section
namespace MO430497.QAUnramified
open QuadraticAlgebra Polynomial IsDedekindDomain NumberField
open scoped QuadraticAlgebra NumberField
variable {E:Type*} [Field E] (x:E) [Fact (∀ t:E,t^2≠x+0*t)]
theorem split : IsSplittingField E (QuadraticAlgebra E x 0) ((X:E[X])^2-C x) := by
  let L := QuadraticAlgebra E x 0
  have sq : (ω:L)^2 = algebraMap E L x := by rw [pow_two,omega_mul_omega_eq_algebraMap]; simp [L]
  have mem : (ω:L) ∈ ((X:E[X])^2-C x).rootSet L :=
    (monic_X_pow_sub_C x (by decide : 2≠0)).mem_rootSet.mpr (by simpa using sub_eq_zero.mpr sq)
  constructor
  · rw [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,
      show (X:L[X])^2 - C (algebraMap E L x) = (X-C ω)*(X-C (-ω)) from (by rw [←sq,map_neg,map_pow]; ring)]
    exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)
  · apply top_unique
    rintro ⟨a,b⟩ _
    rw [mk_eq_add_smul_omega]
    exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.smul_mem _ (Algebra.subset_adjoin mem) _)
end MO430497.QAUnramified
end

-- WeightedRepairSeven
section
namespace MO430497.WeightedRepairSeven
open NumberField IsDedekindDomain Polynomial
open scoped NumberField MatrixGroups
open CartanSeven SignedSeven
private abbrev A := Ideal.span ({(7:ℤ)}:Set ℤ)
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : A.IsMaximal := Int.ideal_span_isMaximal_of_prime 7
private theorem ne_bot : A ≠ ⊥ := by simp [A]
private theorem lies {E:Type*} [Field E] [NumberField E] (P:Ideal (𝓞 E)) (hp:P.IsPrime) (h7:(7:𝓞 E)∈P) : P∈A.primesOver (𝓞 E) := by
  refine ⟨hp,⟨?_⟩⟩
  apply (inferInstance : A.IsMaximal).eq_of_le (inferInstance : (P.under ℤ).IsPrime).ne_top
  apply Ideal.span_le.mpr
  intro n hn
  have e:n=7 := hn
  subst n
  change algebraMap ℤ (𝓞 E) 7∈P
  simpa only [map_ofNat] using h7
private theorem seven {E:Type*} [Field E] [NumberField E] (P:Ideal (𝓞 E)) (hp:P∈A.primesOver (𝓞 E)) : (7:𝓞 E)∈P := by
  letI := hp.2
  have h : (7:ℤ)∈ A := Ideal.subset_span (by simp)
  rw [Ideal.over_def P A] at h
  change algebraMap ℤ (𝓞 E) 7∈P at h
  simpa only [map_ofNat] using h
theorem exists_extension {K E:Type} [Field K] [Field E] [NumberField K] [NumberField E]
    [Algebra K E] [IsGalois K E] (ψ : (E ≃ₐ[K] E) ≃* PGL(Fin 2,ZMod 7))
    (good : ∀ P:Ideal (𝓞 E),P.IsPrime → (7:𝓞 E)∈P → P.ramificationIdx (𝓞 K)=1)
    (w:SignedSeven.group→Eˣ) (hw:∀ g h,w (g*h)=(ψ.symm (proj g) • w h)*w g) (hn:w central= -1) :
    ∃ (L:Type) (_:Field L) (_:NumberField L) (_:Algebra K L) (j:E→ₐ[K]L), IsGalois K L ∧
      (∀ P:Ideal (𝓞 L),P.IsPrime → (7:𝓞 L)∈P → P.ramificationIdx (𝓞 K)=1) ∧
      ∃ χ : SignedSeven.group ≃* (L ≃ₐ[K] L),∀ g:SignedSeven.group,∀ t:E,χ g (j t)=j (ψ.symm (proj g) t) := by
  classical
  let I := A.primesOver (𝓞 K)
  let v (i:I) : HeightOneSpectrum (𝓞 K) := ⟨i.1,i.2.1,Ideal.ne_bot_of_mem_primesOver ne_bot i.2⟩
  have vi : Function.Injective (fun i=>(v i).asIdeal) := fun _ _ h=>Subtype.ext h
  have he (i:I) (w:HeightOneSpectrum (𝓞 E)) (h:w.asIdeal∈(v i).asIdeal.primesOver (𝓞 E)) :
      (v i).asIdeal.ramificationIdx' w.asIdeal=1 := by
    letI := h.2
    have h7 := seven i.1 i.2
    have hl : algebraMap (𝓞 K) (𝓞 E) 7 ∈ w.asIdeal := (Ideal.mem_of_liesOver w.asIdeal (v i).asIdeal 7).mp h7
    rw [Ideal.ramificationIdx'_eq_ramificationIdx (v i).asIdeal w.asIdeal (v i).ne_bot]
    exact good _ w.isPrime (by simpa only [map_ofNat] using hl)
  obtain ⟨x,hir,gal,even,χ,hχ⟩ := WeightedSignedExtension.exists_extension ψ v vi he w hw hn
  letI := hir
  let L := QuadraticAlgebra E (x:E) 0
  let nf : NumberField L := {to_finiteDimensional := Module.Finite.trans E L}
  letI := nf
  let j:E→ₐ[K]L := IsScalarTower.toAlgHom K E L
  refine ⟨L,inferInstance,nf,inferInstance,j,gal,?_,χ,hχ⟩
  intro P hp h7
  have hP : P ≠ ⊥ := by intro e; rw [e,Ideal.mem_bot] at h7; norm_num at h7
  haveI := hp
  haveI := hp.isMaximal hP
  let Q := P.under (𝓞 E)
  haveI : Q.IsMaximal := Ideal.IsMaximal.under (𝓞 E) P
  have hq7 : (7:𝓞 E)∈Q := by change algebraMap (𝓞 E) (𝓞 L) 7∈P; simpa only [map_ofNat] using h7
  have hQ : Q ≠ ⊥ := by intro e; rw [e,Ideal.mem_bot] at hq7; norm_num at hq7
  let w:HeightOneSpectrum (𝓞 E) := ⟨Q,inferInstance,hQ⟩
  let V := Q.under (𝓞 K)
  have hv7 : (7:𝓞 K)∈V := by change algebraMap (𝓞 K) (𝓞 E) 7∈Q; simpa only [map_ofNat] using hq7
  let i:I := ⟨V,lies _ inferInstance hv7⟩
  obtain ⟨b,hb,he⟩ := even i w ⟨inferInstance,inferInstance⟩
  letI : IsSplittingField E L ((X:E[X])^2-C (x:E)) := QAUnramified.split (x:E)
  letI : Normal E L := Normal.of_isSplittingField ((X:E[X])^2-C (x:E))
  letI : IsGalois E L := IsGalois.mk
  rw [Ideal.ramificationIdx_tower Q P,good Q inferInstance hq7,one_mul]
  exact EvenQuadratic.unramified P w rfl 7 (by decide) (by decide) h7 _ b hb he
end MO430497.WeightedRepairSeven
end

-- MixedSignedRoot
section
namespace MO430497.MixedSignedRoot
open NumberField Matrix SignedSeven CartanSeven KleinAction KleinParity
open scoped NumberField MatrixGroups
theorem real_embeddings_equiv_complex_exists (K : Type) [Field K]
    [NumberField.IsTotallyReal K] :
    Nonempty ((K →+* ℝ) ≃ (K →+* ℂ)) := by
  refine ⟨{
    toFun := fun σ => Complex.ofRealHom.comp σ
    invFun := fun φ =>
      have hreal : ∀ x : K, (φ x).im = 0 := by
        intro x
        have hconj : star (φ x) = φ x := by
          have hr := NumberField.IsTotallyReal.complexEmbedding_isReal φ
          exact DFunLike.congr_fun hr x
        have him : -(φ x).im = (φ x).im := congrArg Complex.im hconj
        linarith
      { toFun := fun x => (φ x).re
        map_one' := by simp
        map_mul' := fun x y => by
          rw [map_mul, Complex.mul_re, hreal x, hreal y, mul_zero, sub_zero]
        map_zero' := by simp
        map_add' := fun x y => by rw [map_add, Complex.add_re] }
    left_inv := fun σ => by
      ext x
      simp
    right_inv := fun φ => by
      ext x
      have hconj : star (φ x) = φ x := by
        have hr := NumberField.IsTotallyReal.complexEmbedding_isReal φ
        exact DFunLike.congr_fun hr x
      have him : (φ x).im = 0 := by
        have h1 : -(φ x).im = (φ x).im := congrArg Complex.im hconj
        linarith
      apply Complex.ext
      · simp
      · simp [him] }⟩
theorem exists_complex_conj_of_real_ext {K L : Type} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] (σ : K →+* ℝ) (v : L →+* ℂ)
    (hv : ∀ x : K, v (algebraMap K L x) = ((σ x : ℝ) : ℂ)) :
    ∃ c : L ≃ₐ[K] L, c * c = 1 ∧ ∀ x : L, v (c x) = star (v x) := by
  let : Algebra K ℂ := (Complex.ofRealHom.comp σ).toAlgebra
  let : Algebra L ℂ := v.toAlgebra
  have : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq fun x => by
    change ((σ x : ℝ) : ℂ) = v (algebraMap K L x)
    exact (hv x).symm
  let vConj : L →ₐ[K] ℂ :=
    { toRingHom := (starRingEnd ℂ).comp v
      commutes' := fun x => by
        change star (v (algebraMap K L x)) = ((σ x : ℝ) : ℂ)
        rw [hv x]
        exact Complex.conj_ofReal (σ x) }
  let c : L ≃ₐ[K] L := vConj.restrictNormal' L
  have hcomm : ∀ x : L, v (c x) = star (v x) := fun x => vConj.restrictNormal_commutes L x
  have hsq : c * c = 1 := by
    ext x
    apply v.injective
    change v (c (c x)) = v x
    rw [hcomm (c x), hcomm x, star_star]
  exact ⟨c, hsq, hcomm⟩
private theorem realSign (x:ℂ) (d:ℝ) (h:x^2=d) (η:ℤˣ) (c:star x=((η:ℤ):ℂ)*x):
    (η=1 → 0≤d) ∧ (η= -1 → d≤0):=by
  have r:=congrArg Complex.re h
  simp [pow_two,Complex.mul_re] at r
  constructor
  · intro one;have hi:=congrArg Complex.im c
    simp [one] at hi
    nlinarith [sq_nonneg x.re,sq_nonneg x.im]
  · intro neg;have hr:=congrArg Complex.re c
    simp [neg] at hr
    nlinarith [sq_nonneg x.re,sq_nonneg x.im]
private theorem signDet (a:group):sign (proj a)=1 ↔ a.val.val.det=1:=by
  change Equiv.Perm.sign (ProjectiveAction.perm (proj a))=1 ↔ _
  rw [show ProjectiveAction.perm (proj a)=MobiusModel.linear a.val from ProjectiveAction.mk a.val]
  exact SignCompatibility.signed _ (a.property.imp (congrArg Units.val) (congrArg Units.val))
theorem make {K E:Type} [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E] [IsGalois K E]
    (e:Fin 3≃(K→+*ℝ)) (d:K) (dp:0<e 2 d) (dn:∀ i,i≠2→ e i d<0)
    (θ:(E≃ₐ[K] E)≃*M) (t:E) (t2:t^2=algebraMap K E d)
    (hs:∀ g:E≃ₐ[K]E,g t=(((sign (θ g):ℤˣ):ℤ):E)*t)
    (good:∀ P:Ideal (𝓞 E),P.IsPrime → (7:𝓞 E)∈P → P.ramificationIdx (𝓞 K)=1)
    (w:group→Eˣ) (hw:∀ a b,w (a*b)=(θ.symm (proj a) • w b)*w a) (hn:w central= -1):
    ∃ (L:Type) (_:Field L) (_:NumberField L) (_:Algebra K L),IsGalois K L ∧
    ∃ ρ:(L≃ₐ[K]L)→*GL (Fin 2) (ZMod 7),Function.Injective ρ ∧
      (∀ A:GL (Fin 2) (ZMod 7),A.val.det=1 → A∈ρ.range) ∧
      (∀ P:Ideal (𝓞 L),P.IsPrime → (7:𝓞 L)∈P → P.ramificationIdx (𝓞 K)=1) ∧
      ∀ i:Fin 3,∃ (v:L→+*ℂ) (c:L≃ₐ[K]L),(∀ x:K,v (algebraMap K L x)=((e i x:ℝ):ℂ)) ∧
        (∀ x:L,v (c x)=star (v x)) ∧ (ρ c).val.det=(if i=2 then 1 else -1):=by
  obtain ⟨L,fL,nL,aL,j,gal,gd,χ,hχ⟩:=WeightedRepairSeven.exists_extension θ good w hw hn
  let ρ:=group.subtype.comp χ.symm.toMonoidHom
  refine ⟨L,fL,nL,aL,gal,ρ,Subtype.val_injective.comp χ.symm.injective,?_,gd,?_⟩
  · intro A ha;let a:group:=⟨A,Or.inl (Units.ext ha)⟩
    exact ⟨χ a,by change (χ.symm (χ a)).val=A;rw [χ.symm_apply_apply]⟩
  · intro i
    letI:Algebra K ℂ:=(Complex.ofRealHom.comp (e i)).toAlgebra
    letI:Algebra.IsAlgebraic K L:=gal.to_normal.toIsAlgebraic
    let vA:L→ₐ[K]ℂ:=IsAlgClosed.lift
    let v:=vA.toRingHom
    have hv (x:K):v (algebraMap K L x)=((e i x:ℝ):ℂ):=vA.commutes x
    obtain ⟨c,_,cc⟩:=exists_complex_conj_of_real_ext (e i) v hv
    refine ⟨v,c,hv,cc,?_⟩
    let a:=χ.symm c
    have zz:χ a=c:=χ.apply_symm_apply c
    have zt:v (j t)^2=((e i d:ℝ):ℂ):=by rw [←map_pow,←map_pow,t2,j.commutes,hv]
    have coy:star (v (j t))=(((sign (proj a):ℤˣ):ℤ):ℂ)*v (j t):=by
      rw [←cc (j t),←zz,hχ,hs,θ.apply_symm_apply,map_mul,map_intCast,map_mul,map_intCast]
    have rr:=realSign _ _ zt (sign (proj a)) coy
    by_cases h:i=2
    · rw [if_pos h];apply (signDet a).mp
      rcases Int.units_eq_one_or (sign (proj a)) with p|n
      · exact p
      · exact False.elim ((not_le.mpr (h ▸ dp)) (rr.2 n))
    · rw [if_neg h]
      have np:sign (proj a)≠1:=fun e=>(not_le.mpr (dn i h)) (rr.1 e)
      have neg: a.val.det= -1:=a.property.resolve_left (fun eq=>np ((signDet a).mpr (congrArg Units.val eq)))
      exact congrArg Units.val neg
end MO430497.MixedSignedRoot
end

-- MixedRootComplete
section
open MO430497
open scoped NumberField
theorem OMA.solution : type_of% @OMA.S_mo_430497.main := by
  intro K fK nK real hK
  classical
  obtain ⟨eRC⟩:=MixedSignedRoot.real_embeddings_equiv_complex_exists K
  letI:Fintype (K→+*ℝ):=Fintype.ofEquiv (K→+*ℂ) eRC.symm
  have hc:Fintype.card (K→+*ℝ)=3:=by rw [Fintype.card_congr eRC,NumberField.Embeddings.card K ℂ,hK]
  let e:Fin 3≃(K→+*ℝ):=(Fintype.equivFinOfCardEq hc).symm
  obtain ⟨z,u,b,b0,hd,dp,dn,E,fE,nE,kE,gal,θ,t,l,m,h,rt,l0,ts,ls,good,mm,hh,l2,⟨δ,d2,dl,dl'⟩,Y,gr,tr⟩:=
    SignedArithmeticPoleBasis.arithmetic K hK e
  obtain ⟨J,gJ⟩:=StableAtArithmeticParameters.at_params hK (e 0) z u b b0 hd (dn 0 (by decide)) m h mm hh
  let J0:=CliffordAlgebra.equivOfIsometry (ArithmeticStableFrames.split m 0)
  let Jh:=CliffordAlgebra.equivOfIsometry (ArithmeticStableFrames.split m h)
  let Z:=((Jh.symm.trans J).trans J0)
  have gZ:CliffordGradingTools.Gr Z:=CliffordGradingTools.comp _ _ (CliffordGradingTools.comp _ _
    (MixedSepticWeight.back Jh (CliffordGradingTools.iso _)) gJ) (CliffordGradingTools.iso _)
  obtain ⟨w,hw,hn⟩:=MixedSepticWeight.weight θ l m h l0 l2 ls δ d2 dl dl' Y gr tr Z.symm (MixedSepticWeight.back Z gZ)
  obtain ⟨L,fL,nL,kL,gL,ρ,hi,hs,gd,ev⟩:=MixedSignedRoot.make e _ dp dn θ t rt ts good w hw hn
  exact ⟨7,by decide,by decide,L,fL,nL,kL,gL,ρ,hi,hs,gd,e,ev⟩
end
