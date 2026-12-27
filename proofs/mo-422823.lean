import OMAStatements.S_mo_422823
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
open scoped Manifold ContDiff Topology
open OMA.S_mo_422823 Complex Filter Function Metric Set
namespace Mo422823
noncomputable section
open Metric Filter Set Function Complex MeasureTheory Topology
open Finset (sum_congr sum_le_sum sum_nonneg sum_add_distrib sum_sub_distrib mul_sum sum_mul)
abbrev rP:=Real.pi
open Real (sqrt pi_pos pi_ne_zero)
abbrev zC(n:ℕ):=𝓘(ℂ,Fin n→ℂ)
abbrev zR(n:ℕ):=𝓘(ℝ,Fin n→ℂ)
abbrev iC:=𝓘(ℂ,ℂ)
abbrev iR:=𝓘(ℝ,ℂ)
abbrev J:=ℂ
abbrev Q:=ℝ
abbrev fC(n:ℕ):=Fin n→ℂ
alias iO:=ball_subset_closedBall
abbrev iP:=TopologicalSpace
alias iQ:=dist_zero_right
alias iS:=mul_le_mul_of_nonneg_left
alias iT:=eventually_of_mem
alias iU:=mul_le_mul_of_nonneg_right
alias iV:=norm_nonneg
alias iX:=contDiff_const
abbrev iY(H:Type*)[TopologicalSpace H](M:Type*)[TopologicalSpace M]:=ChartedSpace H M
alias iZ:=congrArg
alias ia:=Complex.norm_of_nonneg
alias ib:=IsManifold.subset_maximalAtlas
alias ic:=ball_subset_ball
alias ie:=contDiff_apply
alias ig:=hasDerivAt_const
alias ii:=closedBall_subset_ball
abbrev ij(𝕜:Type*)[NontriviallyNormedField 𝕜]{E F:Type*}[NormedAddCommGroup E][NormedSpace 𝕜 E][NormedAddCommGroup F][NormedSpace 𝕜 F]:=fun(f:E→F)=>DifferentiableAt 𝕜 f
alias ik:=zero_le_one
abbrev il{𝕜:Type*}[NontriviallyNormedField 𝕜]{E:Type*}[NormedAddCommGroup E][NormedSpace 𝕜 E]{H:Type*}[TopologicalSpace H](I:ModelWithCorners 𝕜 E H){E':Type*}[NormedAddCommGroup E'][NormedSpace 𝕜 E']{H':Type*}[TopologicalSpace H'](I':ModelWithCorners 𝕜 E' H'){M:Type*}[TopologicalSpace M][ChartedSpace H M]{M':Type*}[TopologicalSpace M'][ChartedSpace H' M']:=fun(f:M→M')=>MDifferentiableAt I I' f
alias io:=isCompact_closedBall
alias ip:=Fin.sum_univ_three
alias iq:=mem_ball
alias ir:=Bool.false_eq_true
alias iu:=sum_congr
alias iv:=isOpen_ball
alias iw:=min_le_right
alias ix:=continuous_const
alias iy:=Quotient.exists_rep
abbrev iz(R:Type*)[CommSemiring R][StarRing R]:=starRingEnd R
alias i0:=dist_eq_norm
alias i1:=hasFDerivAt_const
alias i2:=mfderiv_comp
alias i3:=ContinuousLinearMap.opNorm_le_bound
alias i4:=lt_of_lt_of_le
alias i5:=le_max_right
alias i6:=min_le_left
alias i7:=le_max_left
alias i8:=hasDerivAt_id
alias i9:=zero_lt_one
alias jA:=Finset.mem_univ
alias jB:=intervalIntegral.integral_of_le
alias jC:=intervalIntegral.integral_congr
alias jD:=Fin.prod_univ_three
alias jE:=mem_ball_self
alias jF:=ball_mem_nhds
alias jG:=norm_exp_ofReal_mul_I
alias jH:=mul_nonneg
alias jI:=inter_subset_left
abbrev jJ{𝕜:Type*}[NontriviallyNormedField 𝕜]{E:Type*}[NormedAddCommGroup E][NormedSpace 𝕜 E]{H:Type*}[TopologicalSpace H](I:ModelWithCorners 𝕜 E H)(n:WithTop ℕ∞)(M:Type*)[TopologicalSpace M][ChartedSpace H M]:=IsManifold I n M
alias jK:=mem_closedBall
alias jL:=norm_mul
alias jM:=norm_add_le
alias jN:=contDiffOn_const
alias jO:=norm_inv
alias jP:=norm_zero
alias jQ:=ContinuousLinearMap.comp_apply
alias jR:=isOpen_univ
alias jS:=contDiff_id
alias jT:=lt_of_le_of_lt
alias jU:=Finset.sum_comm
alias jV:=Bool.true_eq_false
abbrev jX:=NormedAddCommGroup
alias jY:=Bool.false_ne_true
alias jZ:=isClosed_closedBall
alias ja:=sub_zero
alias jb:=continuous_apply
alias jc:=Finset.prod_congr
alias jd:=Finset.sum_neg_distrib
alias je:=inter_subset_right
alias jf:=intervalIntegral.integral_eq_sub_of_hasDerivAt
alias jg:=sum_sub_distrib
alias jh:=sum_add_distrib
alias ji:=mul_assoc
alias jj:=mul_one
alias jk:=Finset.induction_on
alias jl:=le_trans
alias jm:=one_mul
alias jn:=ContinuousOn.intervalIntegrable
alias jo:=div_eq_mul_inv
alias jp:=mul_comm
alias jq:=Int.toNat_of_nonneg
alias jr:=contDiff_snd
alias js:=closedBall_subset_closedBall
alias ju:=one_smul
alias jv:=inv_ne_zero
alias jw:=Measure.restrict_apply_univ
alias jx:=add_le_add
alias jy:=continuous_fst
alias jz:=mem_singleton_iff
alias j0:=Real.rpow_neg_one
alias j1:=Complex.re_add_im
alias j2:=norm_smul
alias j3:=add_left_cancel
alias j4:=half_pos
alias j5:=lt_min
alias j6:=Finset.sum_eq_zero
alias j7:=contDiff_fst
alias j8:=contDiffOn_id
alias j9:=pow_ne_zero
alias kA:=LinearMap.injective_iff_surjective_of_finrank_eq_finrank
alias kB:=smul_smul
alias kC:=Finset.sum_insert
alias kD:=Finset.fold_insert_idem
alias kE:=Module.finrank_fin_fun
alias kF:=LinearMap.mkContinuous
alias kG:=contDiffAt_const
alias kH:=Prod.ext
alias kI:=Int.natCast_nonneg
alias kJ:=contDiff_pi
alias kK:=Real.norm_of_nonneg
alias kL:=hasDerivAt_inv
alias kM:=Measure.real_def
alias kN:=intervalIntegral.integral_sub
alias kO:=mul_sum
alias kP:=Prod.dist_eq
alias kQ:=continuousOn_const
alias kR:=Real.mul_self_sqrt
alias kS:=mul_lt_mul_of_pos_left
alias kT:=differentiableAt_const
alias kU:=norm_neg
alias kV:=isCompact_Icc
alias kX:=ContinuousLinearMap.coe_restrictScalars'
alias kY:=mem_prod
alias kZ:=continuous_snd
alias ka:=Complex.normSq_apply
alias kb:=Measure.restrict_congr_set
alias kc:=norm_sub_rev
alias kd:=pi_pos
alias ke:=Int.toNat_of_nonpos
alias kf:=smul_sub
alias kg:=smul_add
alias kh:=Real.rpow_add
alias ki:=continuousWithinAt_const
alias kj:=Finset.sum_smul
alias kk:=abs_of_pos
alias kl:=zero_smul
alias km:=contDiff_iff_contDiffAt
alias kn:=Finset.prod_mul_distrib
alias ko:=sum_mul
alias kp:=Fin.ext
alias kq:=add_zero
alias kr:=sub_add_cancel
alias ks:=Fin.prod_univ_two
alias kt:=Complex.exp_mul_I
alias ku:=smul_zero
alias kv:=sum_le_sum
alias kw:=add_nonneg
alias kx:=Finset.prod_comm
alias ky:=ContinuousLinearMap.proj_apply
alias kz:=Real.rpow_neg
alias k0:=norm_pow
alias k1:=norm_div
alias k2:=norm_sum_le
alias k3:=contMDiffAt_iff
alias k4:=Real.volume_Ioo
alias k5:=mem_closedBall_self
alias k6:=Finset.prod_eq_zero
alias k7:=sub_self
alias k8:=hasFDerivAt_id
alias k9:=ContDiffOn.sum
alias lA:=Finset.prod_eq_one
alias lB:=Complex.ext
alias lC:=Real.sqrt_eq_rpow
alias lD:=abs_of_nonneg
alias lE:=Real.sqrt_mul
alias lF:=zero_add
alias lG:=map_smul
alias lH:=Complex.mul_conj
alias lI:=div_lt_div_of_pos_right
alias lJ:=LinearEquiv.ofBijective
alias lK:=Finset.prod_eq_zero_iff
alias lL:=one_div
alias lM:=map_add
alias lN:=Complex.exp_neg
alias lO:=le_add_of_nonneg_left
alias lP:=Measure.prod_restrict
alias lQ:=DifferentiableAt.differentiableWithinAt
alias lR:=mul_zero
alias lS:=map_zero
alias lT:=norm_sub_le
alias lU:=mul_ne_zero
alias lV:=isClosed_eq
alias lX:=lt_of_le_of_ne
alias lY:=Nat.one_lt_succ_succ
alias lZ:=Finset.add_sum_erase
alias la:=Continuous.clm_apply
alias lb:=OpenPartialHomeomorph.restrOpen_source
alias lc:=mul_pos
alias ld:=div_pos
alias lf:=sq_nonneg
alias lg:=add_sub_cancel_left
alias lh:=Module.finrank_prod
alias li:=Complex.reCLM_apply
alias lj:=Complex.imCLM_apply
alias lk:=contDiffAt_id
alias ll:=max_le
alias lm:=intervalIntegral.integral_comp_neg
alias ln:=half_lt_self
alias lo:=Real.sq_sqrt
alias lp:=Real.rpow_le_rpow
alias lq:=Finset.sum_eq_zero_iff_of_nonneg
alias lr:=ContinuousAt.continuousWithinAt
alias ls:=intervalIntegral.integral_neg
alias lu:=ContinuousLinearMap.le_opNorm
alias lv:=continuousOn_id
alias lw:=Fin.zero_ne_one
alias lx:=ContDiffAt.contDiffWithinAt
alias ly:=zero_mul
alias lz:=smul_neg
alias l0:=norm_one
alias l1:=Complex.re_sum
alias l2:=Complex.im_sum
alias l3:=div_le_div_of_nonneg_right
structure SmoothCompleteFan(r m:ℕ) where
 iF:Fin r->Fin 3->ℤ
 iE:Fin m->Fin 3->Fin r
 iD:Fin m->Fin 3->Fin 3->ℤ
 iG:Fin m->Fin m->Fin 3->ℤ
 go:∀(s:Fin m) (i j:Fin 3),(∑ d:Fin 3,iD s i d*iF (iE s j) d)=if i=j then 1 else 0
 gu:∀(s t:Fin m) (i:Fin 3),0<=∑ d:Fin 3,iG s t d*iF (iE s i) d
 gp:∀(s t:Fin m) (j:Fin 3),0<=∑ d:Fin 3,(-iG s t d)*iF (iE t j) d
 gv:∀(s t:Fin m) (i:Fin 3),(∑ d:Fin 3,iG s t d*iF (iE s i) d)=0 ->∃ j:Fin 3,iE t j=iE s i
 complete:∀ v:Fin 3->Q,∃ s:Fin m,∀ i:Fin 3,0<=∑ d:Fin 3,(iD s i d:Q)*v d
namespace SmoothCompleteFan
variable {r m:ℕ} (F:SmoothCompleteFan r m)
def f6(s t:Fin m) (j i:Fin 3):ℤ :=∑ d:Fin 3,F.iD t j d*F.iF (F.iE s i) d
lemma gT(s:Fin m) (j i:Fin 3) :
 F.f6 s s j i=if j=i then 1 else 0 :=
 F.go s j i
lemma gH(s:Fin m) (d e:Fin 3) :
 (∑ j:Fin 3,F.iF (F.iE s j) d*F.iD s j e)=if d=e then 1 else 0:=by
 let D:Matrix (Fin 3) (Fin 3) ℤ:=Matrix.of fun i c=>F.iD s i c;let R:Matrix (Fin 3) (Fin 3) ℤ:=Matrix.of fun c j=>F.iF (F.iE s j) c
 have a:D*R=1:=by
  ext i j;simp[D,R,Matrix.mul_apply,Matrix.one_apply,F.go]
 have b:R*D=1:=mul_eq_one_comm.mp a;simpa[D,R,Matrix.mul_apply,Matrix.one_apply] using congrFun (congrFun b d) e
lemma gS(s t u:Fin m) (k i:Fin 3) :
 (∑ j:Fin 3,F.f6 t u k j*F.f6 s t j i)=F.f6 s u k i:=by
 simp only[f6]
 calc
  ∑ j:Fin 3,(∑ d:Fin 3,F.iD u k d*F.iF (F.iE t j) d) *(∑ e:Fin 3,F.iD t j e*F.iF (F.iE s i) e)
  = ∑ d:Fin 3,∑ e:Fin 3,F.iD u k d*F.iF (F.iE s i) e *
     (∑ j:Fin 3,F.iF (F.iE t j) d*F.iD t j e):=by
     simp_rw [ko,kO];rw[jU]
     refine iu rfl fun d _ => ?_
     rw[jU]
     refine iu rfl fun e _ => ?_
     refine iu rfl fun j _=>by ring
  _=∑ d:Fin 3,F.iD u k d*F.iF (F.iE s i) d:=by
     simp[F.gH]
lemma f7{s t:Fin m} {i a:Fin 3} (h:F.iE t a=F.iE s i)
 (j:Fin 3):F.f6 s t j i=if j=a then 1 else 0:=by
 simp only[f6,←h,F.go]
lemma gG(s:Fin m):Function.Injective (F.iE s):=by
 intro i j a
 have:=F.go s i j
 rw[←a,F.go s i i] at this;simp only[↓reduceIte] at this
 by_contra b;simp[b] at this
def dom(s t:Fin m):Set (fC 3) :={z | ∀ i:Fin 3,z i=0->∃ j:Fin 3,F.iE t j=F.iE s i}
lemma gN(s t:Fin m):IsOpen (F.dom s t):=by
 have heq:F.dom s t =
  ⋂ i:Fin 3,{z:Fin 3->J | (∃ j:Fin 3,F.iE t j=F.iE s i)\/z i≠0}:=by
  ext z;simp only[dom,mem_ofPred_eq,mem_iInter,or_iff_not_imp_right,not_not]
 rw[heq]
 refine isOpen_iInter_of_finite fun i => ?_
 by_cases h:∃ j:Fin 3,F.iE t j=F.iE s i
 · simp[h]
 · simp only[h,false_or];exact isOpen_ne.preimage (jb i)
lemma gX(s:Fin m):F.dom s s=Set.univ:=by
 ext z;simp[dom]
def trans(s t:Fin m) (z:Fin 3->J):Fin 3->J :=fun j => ∏ i:Fin 3,(z i)^(F.f6 s t j i)
lemma gP(s:Fin m) (z:Fin 3->J):F.trans s s z=z:=by
 ext j;simp[trans,gT]
lemma neg_exp_ne_zero{s t:Fin m} {z:Fin 3->J} (hz:z∈F.dom s t) {j i:Fin 3}
 (a:F.f6 s t j i<0):z i≠0:=by
 intro c
 obtain⟨d,b⟩:=hz i c
 rw[F.f7 b j] at a
 split_ifs at a<;>omega
lemma gB{s t:Fin m} {z:Fin 3->J} (hz:z∈F.dom s t) (j:Fin 3) :
 F.trans s t z j=0↔∃ i:Fin 3,z i=0/\F.iE t j=F.iE s i:=by
 simp only[trans,lK,jA,true_and];constructor
 · rintro ⟨i,hi⟩
   have b:z i=0:=by
    by_contra e;exact zpow_ne_zero _ e hi
   obtain⟨d,a⟩:=hz i b
   rw[F.f7 a j] at hi
   by_cases c:j=d
   · exact⟨i,b,c▸a⟩
   · simp[c] at hi
 · rintro ⟨i,b,hij⟩
   exact⟨i,by rw[F.f7 hij j,if_pos rfl,zpow_one,b]⟩
lemma gO{s t:Fin m} {z:Fin 3->J} (hz:z∈F.dom s t) :
 F.trans s t z∈F.dom t s:=by
 intro j hj
 obtain⟨i,_,a⟩:=(F.gB hz j).mp hj
 exact⟨i,a.symm⟩
lemma gU{s t u:Fin m} {z:Fin 3->J} (a:z∈F.dom s t)
 (d:F.trans s t z∈F.dom t u):z∈F.dom s u:=by
 intro i b
 obtain⟨j,hj⟩:=a i b
 have c:F.trans s t z j=0:=(F.gB a j).mpr ⟨i,b,hj⟩
 obtain⟨k,hk⟩:=d j c
 exact⟨k,hk.trans hj⟩
lemma gR{s t u:Fin m} {z:Fin 3->J} (g:z∈F.dom s t)
 (p:F.trans s t z∈F.dom t u) :
 F.trans t u (F.trans s t z)=F.trans s u z:=by
 have w:z∈F.dom s u:=F.gU g p;ext k
 by_cases c:∃ i:Fin 3,z i=0/\F.iE u k=F.iE s i
 · rcases c with⟨i,b,hki⟩
   have l:F.trans s u z k=0:=(F.gB w k).mpr ⟨i,b,hki⟩
   obtain⟨j,hj⟩:=g i b
   have x:F.trans s t z j=0:=(F.gB g j).mpr ⟨i,b,hj⟩;have r:F.trans t u (F.trans s t z) k=0 :=(F.gB p k).mpr ⟨j,x,hki.trans hj.symm⟩;rw[r,l]
 · push Not at c;simp only[trans]
   have y:∀(f:Fin 3->J) (e:ℤ),(∏ i,f i)^e = ∏ i,f i^e:=fun f e=>by
    simp[Fin.prod_univ_three,mul_zpow]
   simp_rw [y];rw[kx]
   refine jc rfl fun i _ => ?_
   by_cases b:z i=0
   · obtain⟨n,a⟩:=g i b
     obtain⟨q,d⟩:=p n ((F.gB g n).mpr ⟨i,b,a⟩)
     have o:k≠q:=fun h=>c i b (h▸(d.trans a))
     have l:(z i)^F.f6 s u k i=1:=by
      rw[F.f7 (d.trans a) k,if_neg o,zpow_zero]
     rw[l]
     refine lA fun j _ => ?_
     by_cases v:j=n
     · subst v;rw[F.f7 d k,if_neg o,zpow_zero]
     · rw[F.f7 a j,if_neg v,zpow_zero,one_zpow]
   · calc
      ∏ j:Fin 3,((z i)^F.f6 s t j i)^F.f6 t u k j
      = ∏ j:Fin 3,(z i)^(F.f6 t u k j*F.f6 s t j i) :=jc rfl fun j _=>by rw[←zpow_mul,jp]
      _=(z i)^(∑ j:Fin 3,F.f6 t u k j*F.f6 s t j i) :=by rw[jD,ip,zpow_add₀ b,zpow_add₀ b]
      _=(z i)^F.f6 s u k i:=by rw[F.gS]
lemma gV{s t:Fin m} {z:Fin 3->J} (hz:z∈F.dom s t) :
 F.trans t s (F.trans s t z)=z:=by
 rw[F.gR hz (F.gO hz),F.gP]
lemma gL(s t:Fin m) :
 ContDiffOn J ∞ (F.trans s t) (F.dom s t):=by
 rw[contDiffOn_pi];intro j
 have a:∀ i:Fin 3,ContDiffOn J ∞ (fun z:Fin 3->J=>z i^F.f6 s t j i) (F.dom s t):=fun i=>by
  set e:ℤ:=F.f6 s t j i;rcases Int.lt_trichotomy e 0 with hneg | hzero | hpos
  · obtain⟨n,hn⟩:∃ n:ℕ,e = -(n:ℤ):=⟨(-e).toNat,by omega⟩
    have heq:(fun z:Fin 3->J=>(z i)^e)=fun z=>((z i)^n)⁻¹:=by
     ext z;rw[hn,zpow_neg,zpow_natCast]
    rw[heq]
    exact(((ie J J i).contDiffOn (s:=F.dom s t)).pow n).inv fun z hz =>j9 n (F.neg_exp_ne_zero hz hneg)
  · simp[hzero,contDiffOn_const]
  · obtain⟨n,hn⟩:∃ n:ℕ,e=(n:ℤ):=⟨e.toNat,by omega⟩
    have heq:(fun z:Fin 3->J=>(z i)^e)=fun z=>(z i)^n:=by
     ext z;rw[hn,zpow_natCast]
    rw[heq]
    exact(((ie J J i).contDiffOn (s:=F.dom s t)).pow n)
 have heqp:(fun z:Fin 3->J => ∏ i:Fin 3,z i^F.f6 s t j i) =
  fun z=>z 0^F.f6 s t j 0*z 1^F.f6 s t j 1*z 2^F.f6 s t j 2:=by
  ext z;simp[Fin.prod_univ_three]
 change ContDiffOn J ∞ (fun z => ∏ i,z i^F.f6 s t j i) (F.dom s t);rw[heqp]
 exact((a 0).mul (a 1)).mul (a 2)
lemma graph_iff(s t:Fin m) (z w:Fin 3->J) :
 (z∈F.dom s t/\F.trans s t z=w) ↔((∏ i:Fin 3,(z i)^(∑ d:Fin 3,F.iG s t d*F.iF (F.iE s i) d).toNat) *(∏ j:Fin 3,(w j)^(∑ d:Fin 3,(-F.iG s t d)*F.iF (F.iE t j) d).toNat) =
   1) ∧
  (∀ j:Fin 3,w j*(∏ i:Fin 3,(z i)^(-F.f6 s t j i).toNat) =
    ∏ i:Fin 3,(z i)^(F.f6 s t j i).toNat):=by
 let a:Fin 3->ℕ:=fun i=>(∑ d:Fin 3,F.iG s t d*F.iF (F.iE s i) d).toNat;let b:Fin 3->ℕ:=fun j=>(∑ d:Fin 3,(-F.iG s t d)*F.iF (F.iE t j) d).toNat;have ha:∀ i,(a i:ℤ)=∑ d:Fin 3,F.iG s t d*F.iF (F.iE s i) d:=fun i =>jq (F.gu s t i);have hb:∀ j,(b j:ℤ)=∑ d:Fin 3,(-F.iG s t d)*F.iF (F.iE t j) d:=fun j =>jq (F.gp s t j)
 have u:∀ i:Fin 3,(a i:ℤ)+∑ j:Fin 3,(b j:ℤ)*F.f6 s t j i=0:=by
  intro i
  have v:∑ j:Fin 3,(b j:ℤ)*F.f6 s t j i = -(a i:ℤ):=by
   simp only[hb,f6,ha]
   calc
    ∑ j:Fin 3,(∑ d:Fin 3,-F.iG s t d*F.iF (F.iE t j) d) *(∑ e:Fin 3,F.iD t j e*F.iF (F.iE s i) e)
    = ∑ d:Fin 3,∑ e:Fin 3,(-F.iG s t d)*F.iF (F.iE s i) e *
       (∑ j:Fin 3,F.iF (F.iE t j) d*F.iD t j e):=by
       simp_rw [ko,kO];rw[jU];refine iu rfl fun d _ => ?_
       rw[jU];refine iu rfl fun e _ => ?_
       refine iu rfl fun j _=>by ring
    _ = -(∑ d:Fin 3,F.iG s t d*F.iF (F.iE s i) d):=by
       simp[F.gH]
  omega
 constructor
 · rintro ⟨hz,rfl⟩
   refine⟨?_,?_⟩
   · change(∏ i,z i^a i)*(∏ j,F.trans s t z j^b j)=1
     simp only[trans]
     have n:∀ j:Fin 3,(∏ i:Fin 3,z i^F.f6 s t j i)^b j =
       ∏ i:Fin 3,(z i^F.f6 s t j i)^(b j:ℤ):=fun j=>by
      rw[←zpow_natCast,Finset.prod_zpow]
     simp_rw [n];rw[kx,←kn]
     refine lA fun i _ => ?_
     by_cases f:z i=0
     · obtain⟨g,h⟩:=hz i f
       have q:a i=0:=by
        have h1:=ha i;have h2:=hb g;rw[←h] at h1
        have h3:(a i:ℤ)+(b g:ℤ)=0:=by
         rw[h1,h2,←jh];exact j6 fun d _=>by ring
        omega
       have l:b g=0:=by
        have h1:=ha i;have h2:=hb g;rw[←h] at h1
        have h3:(a i:ℤ)+(b g:ℤ)=0:=by
         rw[h1,h2,←jh];exact j6 fun d _=>by ring
        omega
       rw[q,pow_zero,jm]
       refine lA fun j _ => ?_
       by_cases r:j=g
       · subst r;simp[l]
       · rw[F.f7 h j,if_neg r,zpow_zero,one_zpow]
     · rw[←zpow_natCast (z i) (a i)]
       calc
        z i^(a i:ℤ) * ∏ j:Fin 3,(z i^F.f6 s t j i)^(b j:ℤ)
        = z i^(a i:ℤ) * ∏ j:Fin 3,z i^((b j:ℤ)*F.f6 s t j i):=by
           congr 1;refine jc rfl fun j _=>by rw[←zpow_mul,jp]
        _=z i^((a i:ℤ)+∑ j:Fin 3,(b j:ℤ)*F.f6 s t j i):=by
           rw[jD,ip,←zpow_add₀ f,←zpow_add₀ f,←zpow_add₀ f]
        _=1:=by rw[u i,zpow_zero]
   · intro j;simp only[trans,←kn]
     refine jc rfl fun i _ => ?_
     set e:=F.f6 s t j i
     by_cases c:e<0
     · have f:=F.neg_exp_ne_zero hz c;have h1:((-e).toNat:ℤ) = -e:=jq (by omega)
       have h2:e.toNat=0:=ke c.le;rw[←zpow_natCast,h1,←zpow_add₀ f,add_neg_cancel,zpow_zero,h2,pow_zero]
     · push Not at c;have h1:(-e).toNat=0:=ke (by omega)
       have h2:(e.toNat:ℤ)=e:=jq c;rw[h1,pow_zero,jj,←zpow_natCast,h2]
 · rintro ⟨hsep,hrel⟩
   have hz:z∈F.dom s t:=by
    intro i f
    refine F.gv s t i ?_
    rw[←ha i]
    by_contra x
    have o:a i≠0:=by omega
    have k : ∏ i':Fin 3,z i'^a i'=0 :=k6 (jA i) (by rw[f,zero_pow o])
    change(∏ i',z i'^a i')*(∏ j,w j^b j)=1 at hsep
    rw[k,ly] at hsep;exact zero_ne_one hsep
   refine⟨hz,funext fun j => ?_⟩
   have p : ∏ i:Fin 3,z i^(-F.f6 s t j i).toNat≠0:=by
    rw[Finset.prod_ne_zero_iff];intro i _
    by_cases c:F.f6 s t j i<0
    · exact j9 _ (F.neg_exp_ne_zero hz c)
    · have : (-F.f6 s t j i).toNat=0:=ke (by omega)
      simp[this]
   refine mul_right_cancel₀ p ?_
   rw[hrel j];simp only[trans,←kn]
   refine jc rfl fun i _ => ?_
   set e:=F.f6 s t j i
   by_cases c:e<0
   · have f:=F.neg_exp_ne_zero hz c;have h1:((-e).toNat:ℤ) = -e:=jq (by omega)
     have h2:e.toNat=0:=ke c.le;rw[←zpow_natCast,h1,←zpow_add₀ f,add_neg_cancel,zpow_zero,h2,pow_zero]
   · push Not at c;have h1:(-e).toNat=0:=ke (by omega)
     have h2:(e.toNat:ℤ)=e:=jq c;rw[h1,pow_zero,jj,←zpow_natCast,h2]
def gJ:Setoid (Fin m×(fC 3)) where
 r p q:=p.2∈F.dom p.1 q.1/\F.trans p.1 q.1 p.2=q.2
 iseqv :={
   refl:=fun⟨s,z⟩=>⟨by simp[gX],F.gP s z⟩
   symm:=fun{p q} ⟨h1,h2⟩=>⟨h2▸F.gO h1,h2▸F.gV h1⟩
   trans:=fun{p q k} ⟨h1,h2⟩ ⟨h3,h4⟩ =>⟨F.gU h1 (h2▸h3),by rw[←F.gR h1 (h2▸h3),h2,h4]⟩}
def Manifold:Type:=Quotient F.gJ
instance:iP F.Manifold:=inferInstanceAs (iP (Quotient F.gJ))
def f5(s:Fin m) (z:Fin 3->J):F.Manifold:=Quotient.mk F.gJ (s,z)
lemma f9{s t:Fin m} {z w:Fin 3->J} :
 F.f5 s z=F.f5 t w↔z∈F.dom s t/\F.trans s t z=w :=
 Quotient.eq
lemma gK(s:Fin m):Function.Injective (F.f5 s):=by
 intro z w h
 have:=(F.f9.mp h).2
 rwa[F.gP] at this
lemma gD:IsOpenMap (Quotient.mk F.gJ):=by
 intro U e;rw[isOpen_coinduced]
 have d:Quotient.mk F.gJ ⁻¹' (Quotient.mk F.gJ '' U) =
  {p:Fin m×(fC 3) | ∃ t:Fin m,p.2∈F.dom p.1 t/\(t,F.trans p.1 t p.2)∈U}:=by
  ext ⟨s,z⟩
  simp only[mem_preimage,mem_image,Quotient.eq,Prod.exists];constructor
  · rintro ⟨t,w,htw,h1,h2⟩
    have a:=F.gJ.symm ⟨h1,h2⟩
    exact⟨t,a.1,a.2.symm▸htw⟩
  · rintro ⟨t,h1,h2⟩
    exact⟨t,F.trans s t z,h2,F.gJ.symm ⟨h1,rfl⟩⟩
 change IsOpen (Quotient.mk F.gJ ⁻¹' (Quotient.mk F.gJ '' U));rw[d,isOpen_iff_mem_nhds]
 rintro ⟨s,z⟩ ⟨t,hdom,hmem⟩
 have b:ContinuousAt (fun p:Fin m×(fC 3)=>(t,F.trans s t p.2)) (s,z) :=continuousAt_const.prodMk
   (((F.gL s t).continuousOn.continuousAt
    ((F.gN s t).mem_nhds hdom)).comp continuous_snd.continuousAt)
 have h1:({s}:Set (Fin m))×ˢF.dom s t ∈ 𝓝 (s,z) :=IsOpen.mem_nhds (isOpen_discrete _ |>.prod (F.gN s t)) ⟨rfl,hdom⟩;have h2:(fun p:Fin m×(fC 3)=>(t,F.trans s t p.2)) ⁻¹' U ∈ 𝓝 (s,z) :=b.preimage_mem_nhds (e.mem_nhds hmem)
 filter_upwards[h1,h2] with⟨s',z'⟩ ⟨c,hzd⟩ hzu
 simp only[jz] at c;subst c
 exact⟨t,hzd,hzu⟩
lemma isOpen_range_mkChart(s:Fin m):IsOpen (range (F.f5 s)):=by
 have : range (F.f5 s)=Quotient.mk F.gJ '' (({s}:Set (Fin m))×ˢSet.univ):=by
  ext x;constructor
  · rintro ⟨z,rfl⟩;exact⟨(s,z),⟨rfl,trivial⟩,rfl⟩
  · rintro ⟨⟨s',z⟩,⟨a,_⟩,rfl⟩
    rw[jz] at a;subst a;exact⟨z,rfl⟩
 rw[this];exact F.gD _ ((isOpen_discrete _).prod jR)
lemma gA(s:Fin m):IsOpenEmbedding (F.f5 s):=by
 have b:Continuous (F.f5 s) :=continuous_quot_mk.comp (Continuous.prodMk_right s)
 have a:IsOpenMap (F.f5 s):=fun U d=>by
  have : F.f5 s '' U=Quotient.mk F.gJ '' (({s}:Set (Fin m))×ˢU):=by
   ext x;constructor
   · rintro ⟨z,hz,rfl⟩;exact⟨(s,z),⟨rfl,hz⟩,rfl⟩
   · rintro ⟨⟨s',z⟩,⟨c,hz⟩,rfl⟩
     rw[jz] at c;subst c;exact⟨z,hz,rfl⟩
  rw[this];exact F.gD _ ((isOpen_discrete _).prod d)
 exact IsOpenEmbedding.of_continuous_injective_isOpenMap b (F.gK s)
  a
instance:T2Space F.Manifold:=by
 rw[t2_iff_isClosed_diagonal]
 have hq:IsQuotientMap
  (Prod.map (Quotient.mk F.gJ) (Quotient.mk F.gJ)) :=
  (F.gD.prodMap F.gD).isQuotientMap
   (continuous_quot_mk.prodMap continuous_quot_mk)
   (Quotient.mk_surjective.prodMap Quotient.mk_surjective)
 exact hq.isClosed_preimage.mp (by
 have e:Prod.map (Quotient.mk F.gJ) (Quotient.mk F.gJ) ⁻¹'
  diagonal F.Manifold =
  {pq | pq.1.2∈F.dom pq.1.1 pq.2.1/\F.trans pq.1.1 pq.2.1 pq.1.2=pq.2.2}:=by
  ext ⟨p,q⟩;exact Quotient.eq
 rw[e];rw[←isOpen_compl_iff,isOpen_iff_mem_nhds]
 rintro ⟨⟨s,z⟩,⟨t,w⟩⟩ hnot
 let G:(fC 3)×(fC 3)->Prop:=fun a =>((∏ i:Fin 3,(a.1 i)^(∑ d:Fin 3,F.iG s t d*F.iF (F.iE s i) d).toNat) *(∏ j:Fin 3,(a.2 j)^(∑ d:Fin 3,(-F.iG s t d)*F.iF (F.iE t j) d).toNat) =
   1) ∧
  (∀ j:Fin 3,a.2 j*(∏ i:Fin 3,(a.1 i)^(-F.f6 s t j i).toNat) =
    ∏ i:Fin 3,(a.1 i)^(F.f6 s t j i).toNat)
 have b:IsClosed {a | G a}:=by
  have h:{a | G a}={a:(fC 3)×(fC 3) | (∏ i,a.1 i^(∑ d,F.iG s t d*F.iF (F.iE s i) d).toNat)*(∏ j,a.2 j^(∑ d,-F.iG s t d*F.iF (F.iE t j) d).toNat)=1} ∩ ⋂ j:Fin 3,{a | a.2 j*(∏ i,a.1 i^(-F.f6 s t j i).toNat) = ∏ i,a.1 i^(F.f6 s t j i).toNat}:=by ext a;simp[G]
  rw[h]
  refine IsClosed.inter ?_ (isClosed_iInter fun j => ?_)
  · exact lV (by fun_prop) ix
  · exact lV (by fun_prop) (by fun_prop)
 have c:(z,w)∈{a | G a}ᶜ :=fun hg=>hnot ((F.graph_iff s t z w).mpr hg)
 have h1:(({s}:Set (Fin m))×ˢSet.univ)×ˢ(({t}:Set (Fin m))×ˢSet.univ) ∈
  𝓝 ((s,z),(t,w)) :=
  IsOpen.mem_nhds
   (((isOpen_discrete _).prod jR).prod ((isOpen_discrete _).prod jR))
   ⟨⟨rfl,trivial⟩,⟨rfl,trivial⟩⟩
 have h2:(fun pq:(Fin m×(fC 3))×(Fin m×(fC 3))=>(pq.1.2,pq.2.2)) ⁻¹'
  {a | G a}ᶜ ∈ 𝓝 ((s,z),(t,w)) :=
  (Continuous.continuousAt (by fun_prop)).preimage_mem_nhds (b.isOpen_compl.mem_nhds c)
 filter_upwards[h1,h2] with⟨⟨s',z'⟩,⟨t',w'⟩⟩ ⟨⟨f,_⟩,⟨g,_⟩⟩ hng
 simp only[jz] at f g;subst f;subst g;exact fun k=>hng ((F.graph_iff s' t' z' w').mp k))
instance:SecondCountableTopology F.Manifold:=by
 let B:=TopologicalSpace.countableBasis (Fin m×(fC 3))
 refine⟨⟨(fun U=>Quotient.mk F.gJ '' U) '' B,(TopologicalSpace.countable_countableBasis (Fin m×(fC 3))).image _,?_⟩⟩
 refine(@TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds F.Manifold _ _ ?_ ?_).eq_generateFrom
 · rintro _ ⟨U,hU,rfl⟩
   exact F.gD U
    ((TopologicalSpace.isBasis_countableBasis (Fin m×(fC 3))).isOpen hU)
 · intro x V hx d
   obtain⟨p,rfl⟩:=iy x
   obtain⟨U,a,b,c⟩:=(TopologicalSpace.isBasis_countableBasis (Fin m×(fC 3))).exists_subset_of_mem_open
    hx (d.preimage continuous_quot_mk)
   exact⟨_,⟨U,a,rfl⟩,⟨p,b,rfl⟩,image_subset_iff.mpr c⟩
instance:CompactSpace F.Manifold:=by
 rw[←isCompact_univ_iff];let P:Set (fC 3):={w | ∀ j:Fin 3,‖w j‖<=1}
 have hP:IsCompact P:=by
  have : P=pi Set.univ fun _:Fin 3=>closedBall (0:J) 1:=by
   ext w;simp[P]
  rw[this];exact isCompact_univ_pi fun _=>io 0 1
 suffices hcov:(Set.univ:Set F.Manifold) ⊆ ⋃ s:Fin m,F.f5 s '' P by
  have E:IsCompact (⋃ s:Fin m,F.f5 s '' P) :=isCompact_iUnion fun s=>hP.image (F.gA s).continuous;exact E.of_isClosed_subset isClosed_univ hcov
 intro x _
 obtain⟨⟨a,z⟩,rfl⟩:=iy x
 let c:ℕ->Fin 3->Q:=fun K i=>if z i=0 then(K:Q) else -Real.log ‖z i‖
 let v:ℕ->Fin 3->Q:=fun K d=>∑ i:Fin 3,c K i*(F.iF (F.iE a i) d:Q)
 have a0:∀ K:ℕ,∃ s:Fin m,∀ j:Fin 3,
  0<=∑ i:Fin 3,(F.f6 a s j i:Q)*c K i:=fun K=>by
  obtain⟨s,hs⟩:=F.complete (v K)
  refine⟨s,fun j => ?_⟩
  have heq:(∑ d:Fin 3,(F.iD s j d:Q)*v K d) =
   ∑ i:Fin 3,(F.f6 a s j i:Q)*c K i:=by
   simp only[v,f6,Int.cast_sum,Int.cast_mul,kO,ko];rw[jU]
   refine iu rfl fun i _=>iu rfl fun d _=>by ring
  exact heq▸hs j
 choose n D using a0
 have : Nonempty (Fin m):=⟨n 0⟩
 obtain⟨s,C⟩:=Finite.exists_infinite_fiber n
 have hs_inf':Set.Infinite {K:ℕ | n K=s}:=infinite_coe_iff.mp C
 have A:∀ j:Fin 3,
  0<=∑ i:Fin 3,if z i=0 then(F.f6 a s j i:Q) else 0:=fun j=>by
  by_contra T
  push Not at T;let B:Q:=∑ i:Fin 3,if z i=0 then 0 else |(F.f6 a s j i:Q)*(-Real.log ‖z i‖)|
  let G:Q := -(∑ i:Fin 3,if z i=0 then(F.f6 a s j i:Q) else 0)
  have Z:0<G:=by simp only[G];linarith
  obtain⟨N,hN⟩:=exists_nat_gt ((B+1)/G)
  obtain⟨K,S,Y⟩:=hs_inf'.exists_gt N
  have O:=D K j;rw[show n K=s from S] at O
  have X:(∑ i:Fin 3,(F.f6 a s j i:Q)*c K i) =
   (K:Q)*(-G) +∑ i:Fin 3,if z i=0 then 0 else(F.f6 a s j i:Q)*(-Real.log ‖z i‖):=by
   simp only[G,neg_neg,kO,←jh]
   refine iu rfl fun i _ => ?_
   by_cases f:z i=0<;>simp[c,f,mul_comm]
  have bp:(∑ i:Fin 3,
   if z i=0 then 0 else(F.f6 a s j i:Q)*(-Real.log ‖z i‖))<=B :=
   kv fun i _=>by
    by_cases f:z i=0
    · simp[f]
    · simp only[f,↓reduceIte];exact le_abs_self _
  have aI:B+1<(K:Q)*G:=by
   have h1:B+1<(N:Q)*G:=(div_lt_iff₀ Z).mp hN;have h2:(N:Q)<(K:Q):=by exact_mod_cast Y
   nlinarith
  linarith
 have k:z∈F.dom a s:=by
  intro o u
  refine F.gv a s o ?_
  let M:Fin 3->Q:=fun d=>∑ i:Fin 3,if z i=0 then(F.iF (F.iE a i) d:Q) else 0
  have y:∀ d:Fin 3,M d =
   ∑ j:Fin 3,(∑ i:Fin 3,if z i=0 then(F.f6 a s j i:Q) else 0) *
    (F.iF (F.iE s j) d:Q):=fun d=>by
   simp only[f6,Int.cast_sum,Int.cast_mul]
   calc
    M d=∑ e:Fin 3,M e*(if d=e then(1:Q) else 0):=by simp
    _=∑ e:Fin 3,M e *
       (∑ j:Fin 3,(F.iF (F.iE s j) d:Q)*(F.iD s j e:Q)):=by
       refine iu rfl fun e _ => ?_
       have:=iZ (Int.cast (R:=Q)) (F.gH s d e)
       simp only[Int.cast_sum,Int.cast_mul] at this;rw[this];split_ifs<;>simp
    _=∑ j:Fin 3,(∑ i:Fin 3,if z i=0 then
       (∑ e:Fin 3,(F.iD s j e:Q)*(F.iF (F.iE a i) e:Q)) else 0) *
       (F.iF (F.iE s j) d:Q):=by
       simp only[M,kO,ko];rw[jU]
       refine iu rfl fun j _ => ?_
       rw[jU]
       refine iu rfl fun i _ => ?_
       by_cases h:z i=0; · simp only[h,↓reduceIte,ko];exact iu rfl fun e _=>by ring
       · simp[h]
  have r:0<=∑ i:Fin 3,
   if z i=0 then(∑ d:Fin 3,(F.iG a s d:Q)*(F.iF (F.iE a i) d:Q)) else 0 :=
   sum_nonneg fun i _=>by
    split_ifs
    · exact_mod_cast F.gu a s i
    · exact le_rfl
  have t:(∑ i:Fin 3,
   if z i=0 then(∑ d:Fin 3,(F.iG a s d:Q)*(F.iF (F.iE a i) d:Q)) else 0) ≤
   0:=by
   have a2:(∑ i:Fin 3,if z i=0 then
    (∑ d:Fin 3,(F.iG a s d:Q)*(F.iF (F.iE a i) d:Q)) else 0) =
    -(∑ j:Fin 3,(∑ i:Fin 3,if z i=0 then(F.f6 a s j i:Q) else 0) *
     (∑ d:Fin 3,(-(F.iG a s d:Q))*(F.iF (F.iE s j) d:Q))):=by
    calc
     _=∑ d:Fin 3,(F.iG a s d:Q)*M d:=by
        simp only[M,kO];rw[jU]
        refine iu rfl fun i _=>by split_ifs<;>simp
     _=∑ d:Fin 3,(F.iG a s d:Q) *(∑ j:Fin 3,(∑ i:Fin 3,if z i=0 then(F.f6 a s j i:Q) else 0) *
         (F.iF (F.iE s j) d:Q)):=by
        refine iu rfl fun d _=>by rw[y d]
     _=_:=by
        rw[←jd];simp only[kO];rw[jU]
        refine iu rfl fun j _ => ?_
        rw[←jd]
        refine iu rfl fun d _=>by ring
   rw[a2,neg_nonpos]
   refine sum_nonneg fun j _=>jH (A j) ?_
   have:=F.gp a s j
   exact_mod_cast this
  have H:(∑ i:Fin 3,if z i=0 then
   (∑ d:Fin 3,(F.iG a s d:Q)*(F.iF (F.iE a i) d:Q)) else 0)=0 :=
   le_antisymm t r
  have l:=(lq fun i _=>by
   split_ifs
   · exact_mod_cast F.gu a s i
   · exact le_rfl).mp H o (jA o)
  simp only[u,↓reduceIte] at l
  exact_mod_cast l
 obtain⟨K,S⟩:=hs_inf'.nonempty
 refine mem_iUnion.mpr ⟨s,F.trans a s z,?_,?_⟩
 · intro j
   by_cases L:F.trans a s z j=0
   · simp[L]
   · have q:Real.log ‖F.trans a s z j‖<=0:=by
      have O:=D K j;rw[show n K=s from S] at O
      have b:∀ i:Fin 3,z i=0->F.f6 a s j i=0:=by
       intro i f
       obtain⟨U,p⟩:=k i f
       have a1:j≠U:=fun h =>L ((F.gB k j).mpr ⟨i,f,h▸p⟩);rw[F.f7 p j,if_neg a1]
      have g:‖F.trans a s z j‖ = ∏ i:Fin 3,‖z i‖^F.f6 a s j i:=by
       simp[trans]
      rw[g,Real.log_prod fun i _=>by
       by_cases f:z i=0
       · simp[b i f]
       · exact zpow_ne_zero _ (norm_ne_zero_iff.mpr f)]
      have heq:(∑ i:Fin 3,Real.log (‖z i‖^F.f6 a s j i)) =
       -(∑ i:Fin 3,(F.f6 a s j i:Q)*c K i):=by
       rw[←jd]
       refine iu rfl fun i _ => ?_
       by_cases f:z i=0
       · simp[b i f,c,f]
       · simp[c,f,Real.log_zpow]
      linarith
     have V:0<‖F.trans a s z j‖:=norm_pos_iff.mpr L
     exact(Real.log_nonpos_iff V.le).mp q
 · exact(F.f9.mpr ⟨k,rfl⟩).symm
instance:ConnectedSpace F.Manifold:=by
 obtain⟨d,_⟩:=F.complete 0
 let a:F.Manifold:=F.f5 d (fun _=>1)
 have b:∀ s:Fin m,a∈range (F.f5 s):=fun s=>by
  refine⟨fun _=>1,?_⟩
  symm;refine F.f9.mpr ⟨by simp[dom],?_⟩
  ext j;simp[trans]
 refine @ConnectedSpace.mk F.Manifold _ (@PreconnectedSpace.mk F.Manifold _ ?_) ⟨a⟩
 have c:(Set.univ:Set F.Manifold) = ⋃ s:Fin m,range (F.f5 s):=by
  ext x;simp only[mem_univ,mem_iUnion,mem_range,true_iff]
  obtain⟨⟨s,z⟩,rfl⟩:=iy x
  exact⟨s,z,rfl⟩
 rw[c]
 exact isPreconnected_of_forall_pair fun x hx y hy=>by
  obtain⟨s,hs⟩:=mem_iUnion.mp hx
  obtain⟨t,ht⟩:=mem_iUnion.mp hy
  refine⟨range (F.f5 s)∪range (F.f5 t),union_subset (subset_iUnion (fun u=>range (F.f5 u)) s) (subset_iUnion (fun u=>range (F.f5 u)) t),Or.inl hs,Or.inr ht,?_⟩
  exact(isPreconnected_range (F.gA s).continuous).union'
   ⟨a,b s,b t⟩ (isPreconnected_range (F.gA t).continuous)
def chart(s:Fin m):OpenPartialHomeomorph F.Manifold (fC 3) where
 toFun x :=open Classical in if h:x∈range (F.f5 s) then Classical.choose h else 0
 invFun:=F.f5 s
 source:=range (F.f5 s)
 target:=Set.univ
 map_source' _ _:=mem_univ _
 map_target' z _:=⟨z,rfl⟩
 left_inv' x hx:=by rw[dif_pos hx];exact Classical.choose_spec hx
 right_inv' z _:=by
  have hz:F.f5 s z∈range (F.f5 s):=⟨z,rfl⟩
  change(open Classical in if h:F.f5 s z∈range (F.f5 s) then Classical.choose h else 0)=z
  rw[dif_pos hz];exact F.gK s (Classical.choose_spec hz)
 open_source:=F.isOpen_range_mkChart s
 open_target:=jR
 continuousOn_toFun:=by
  rw[continuousOn_open_iff (F.isOpen_range_mkChart s)];intro U a
  have heq:range (F.f5 s) ∩
   (fun x=>open Classical in if h:x∈range (F.f5 s) then Classical.choose h else 0) ⁻¹' U =
   F.f5 s '' U:=by
   ext x;constructor
   · rintro ⟨hx,hU'⟩
     change(open Classical in if h:x∈range (F.f5 s) then Classical.choose h else 0)∈U at hU'
     rw[dif_pos hx] at hU'
     exact⟨Classical.choose hx,hU',Classical.choose_spec hx⟩
   · rintro ⟨z,hzU,rfl⟩
     have hx:F.f5 s z∈range (F.f5 s):=⟨z,rfl⟩
     refine⟨hx,?_⟩
     change(open Classical in if h:F.f5 s z∈range (F.f5 s) then Classical.choose h else 0)∈U
     rw[dif_pos hx];rwa[F.gK s (Classical.choose_spec hx)]
  rw[heq];exact(F.gA s).isOpenMap U a
 continuousOn_invFun:=(F.gA s).continuous.continuousOn
lemma gQ(s:Fin m) (z:Fin 3->J):(F.chart s).symm z=F.f5 s z:=rfl
lemma chart_source(s:Fin m):(F.chart s).source=range (F.f5 s):=rfl
lemma chart_target(s:Fin m):(F.chart s).target=Set.univ:=rfl
lemma gC(s:Fin m) (z:Fin 3->J):F.chart s (F.f5 s z)=z :=(F.chart s).right_inv (mem_univ z)
lemma chart_mkChart_trans{s t:Fin m} {z:Fin 3->J} (hz:z∈F.dom s t) :
 F.chart t (F.f5 s z)=F.trans s t z:=by
 rw[F.f9.mpr ⟨hz,rfl⟩,F.gC]
lemma chart_preimage_source(s t:Fin m) :
 (F.chart s).symm ⁻¹' (F.chart t).source=F.dom s t:=by
 ext z
 simp only[mem_preimage,gQ,chart_source,mem_range]
 exact⟨fun⟨w,hw⟩=>(F.f9.mp hw.symm).1,fun hz=>⟨F.trans s t z,(F.f9.mpr ⟨hz,rfl⟩).symm⟩⟩
noncomputable instance:iY (fC 3) F.Manifold where
 atlas:=range F.chart
 chartAt x:=F.chart (Classical.choose (iy x)).1
 mem_chart_source x:=by
  set p:=Classical.choose (iy x);have hp:Quotient.mk F.gJ p=x:=Classical.choose_spec (iy x);rw[chart_source];exact⟨p.2,hp⟩
 chart_mem_atlas x:=⟨_,rfl⟩
instance:jJ (zC 3) ∞ F.Manifold:=by
 refine isManifold_of_contDiffOn (zC 3) ∞ F.Manifold ?_
 rintro _ _ ⟨s,rfl⟩ ⟨t,rfl⟩
 simp only[mfld_simps];have a:(F.chart s).symm ⁻¹' (F.chart t).source=F.dom s t:=F.chart_preimage_source s t;rw[a,chart_target,univ_inter]
 exact(F.gL s t).congr fun z hz=>F.chart_mkChart_trans hz
lemma gM(s:Fin m):F.chart s∈atlas (fC 3) F.Manifold:=⟨s,rfl⟩
lemma f8(s:Fin m) :
 ContMDiff (zC 3) (zC 3) ∞ (F.f5 s) :=
 contMDiffOn_univ.mp (contMDiffOn_symm_of_mem_maximalAtlas
  (ib (F.gM s)))
lemma gF(s:Fin m) :
 ContMDiffOn (zC 3) (zC 3) ∞ (F.chart s) (F.chart s).source :=
 contMDiffOn_of_mem_maximalAtlas
  (ib (F.gM s))
end SmoothCompleteFan
def bY:Fin 7->Fin 3->ℤ :=![![1,0,0],![0,1,0],![0,0,1],![-1,-1,-1],![0,-1,-1],![-1,0,-1],![-1,-1,0]]
def aT:Fin 10->Fin 3->Fin 7 :=![![0,1,2],![3,4,5],![3,5,6],![3,6,4],![0,1,5],![0,5,4],![1,2,6],![1,6,5],![2,0,4],![2,4,6]]
def aN:Fin 10->Fin 3->Fin 3->ℤ :=![![![1,0,0],![0,1,0],![0,0,1]],![![-1,-1,1],![1,0,-1],![0,1,-1]],![![1,-1,-1],![-1,1,0],![-1,0,1]],![![-1,1,-1],![0,-1,1],![1,-1,0]],![![1,0,-1],![0,1,0],![0,0,-1]],![![1,1,-1],![0,1,-1],![0,-1,0]],![![-1,1,0],![0,0,1],![-1,0,0]],![![-1,1,1],![-1,0,1],![0,0,-1]],![![0,-1,1],![1,0,0],![0,-1,0]],![![1,-1,1],![1,-1,0],![-1,0,0]]]
def fO:Fin 7->ℤ:=![0,0,0,10,6,8,7]
def fD:Fin 10->Fin 3->ℤ :=![![0,0,0],![4,2,4],![5,2,3],![4,3,3],![0,0,0],![0,0,0],![7,0,0],![7,0,1],![0,6,0],![1,6,0]]
def fq:Fin 10->Fin 3->ℤ:=![![0,0,-1],![1,2,-1],![1,1,-1],![1,3,-2],![0,0,0],![0,1,0],![1,0,-2],![1,0,-1],![0,2,-1],![1,3,-2]]
def fo:Fin 10->Fin 3->ℤ:=![![0,-1,-1],![1,1,-1],![2,1,-2],![1,2,-2],![0,-1,0],![0,0,0],![2,-1,-3],![2,-1,-2],![0,1,-1],![1,2,-2]]
def cn(s t:Fin 10):Fin 3->ℤ :=
 if s=4 then fq t
 else if t=4 then fun d => -fq s d
 else if s=5 then fo t
 else if t=5 then fun d => -fo s d
 else fun d=>fD t d-fD s d
lemma fK(s t:Fin 10) (d:Fin 3):cn t s d = -cn s t d:=by
 unfold cn
 by_cases a:s=4<;>by_cases e:t=4 <;>
  by_cases b:s=5<;>by_cases c:t=5 <;>
  simp_all [fq,fo]<;>(fin_cases d<;>rfl)
lemma fu{s:Fin 10} (h4:s≠4) (h5:s≠5) (i:Fin 3) :
 (∑ d:Fin 3,fD s d*bY (aT s i) d) = -fO (aT s i):=by
 rw[ip]
 fin_cases s<;>first | exact absurd rfl h4 | exact absurd rfl h5 | (fin_cases i<;>rfl)
lemma fX{t:Fin 10} (h4:t≠4) (h5:t≠5) (q:Fin 7) :
 0<=(∑ d:Fin 3,fD t d*bY q d)+fO q ∧
  ((∑ d:Fin 3,fD t d*bY q d)+fO q=0->∃ j:Fin 3,aT t j=q):=by
 rw[ip]
 fin_cases t<;>first | exact absurd rfl h4 | exact absurd rfl h5 | (fin_cases q<;>refine⟨kI _,fun h => ?_⟩ <;>
   first | exact⟨0,rfl⟩ | exact⟨1,rfl⟩ | exact⟨2,rfl⟩ | nomatch h)
lemma eS(s t:Fin 10) (i:Fin 3) :
 0<=(∑ d:Fin 3,cn s t d*bY (aT s i) d) ∧
  ((∑ d:Fin 3,cn s t d*bY (aT s i) d)=0 ->∃ j:Fin 3,aT t j=aT s i):=by
 by_cases a:s=4
 · subst a;simp only[cn,↓reduceIte,ip]
   fin_cases t<;>fin_cases i<;>refine⟨kI _,fun h => ?_⟩ <;>
    first | exact⟨0,rfl⟩ | exact⟨1,rfl⟩ | exact⟨2,rfl⟩ | nomatch h
 · by_cases b:t=4
   · subst b;simp only[cn,a,↓reduceIte,ip]
     fin_cases s<;>first | exact absurd rfl a | (fin_cases i<;>refine⟨kI _,fun h => ?_⟩ <;>
       first | exact⟨0,rfl⟩ | exact⟨1,rfl⟩ | exact⟨2,rfl⟩ | nomatch h)
   · by_cases c:s=5
     · subst c;simp only[cn,a,b,↓reduceIte,ip]
       fin_cases t<;>first | exact absurd rfl b | (fin_cases i<;>refine⟨kI _,fun h => ?_⟩ <;>
         first | exact⟨0,rfl⟩ | exact⟨1,rfl⟩ | exact⟨2,rfl⟩ | nomatch h)
     · by_cases e:t=5
       · subst e;simp only[cn,a,b,c,↓reduceIte,ip]
         fin_cases s<;>first | exact absurd rfl a | exact absurd rfl c | (fin_cases i<;>refine⟨kI _,fun h => ?_⟩ <;>
           first | exact⟨0,rfl⟩ | exact⟨1,rfl⟩ | exact⟨2,rfl⟩ | nomatch h)
       · have heq:(∑ d:Fin 3,cn s t d*bY (aT s i) d) =
          (∑ d:Fin 3,fD t d*bY (aT s i) d)+fO (aT s i):=by
          simp only[cn,a,b,c,e,↓reduceIte,sub_mul,jg,fu a c i];ring
         rw[heq];exact fX b e _
lemma fI(v:Fin 3->Q) :
 ∃ s:Fin 10,∀ i:Fin 3,0<=∑ d:Fin 3,(aN s i d:Q)*v d:=by
 have check:∀ s:Fin 10,(0<=(aN s 0 0:Q)*v 0+(aN s 0 1:Q)*v 1+(aN s 0 2:Q)*v 2) ->(0<=(aN s 1 0:Q)*v 0+(aN s 1 1:Q)*v 1+(aN s 1 2:Q)*v 2) ->(0<=(aN s 2 0:Q)*v 0+(aN s 2 1:Q)*v 1+(aN s 2 2:Q)*v 2) ->
  ∀ i:Fin 3,0<=∑ d:Fin 3,(aN s i d:Q)*v d:=by
  intro s h0 h1 h2 i;rw[ip]
  fin_cases i<;>assumption
 by_cases a:0<=v 0/\0<=v 1/\0<=v 2
 · exact⟨0,check 0 (by simp[aN];linarith) (by simp[aN];linarith)
    (by simp[aN];linarith)⟩
 · rcases le_total (v 2) (v 0) with h20 | h02
   · rcases le_total (v 2) (v 1) with h21 | h12
     · have c:v 2<=0:=by by_contra h;exact a ⟨by linarith,by linarith,by linarith⟩
       rcases le_total 0 (v 1) with hy | hy
       · exact⟨4,check 4 (by simp[aN];linarith) (by simp[aN];linarith)
          (by simp[aN];linarith)⟩
       · rcases le_total (v 0+v 1) (v 2) with hsum | hsum
         · exact⟨1,check 1 (by simp[aN];linarith) (by simp[aN];linarith)
            (by simp[aN];linarith)⟩
         · exact⟨5,check 5 (by simp[aN];linarith) (by simp[aN];linarith)
            (by simp[aN];linarith)⟩
     · have b:v 1<=0:=by by_contra h;exact a ⟨by linarith,by linarith,by linarith⟩
       rcases le_total 0 (v 0) with hx | hx
       · exact⟨8,check 8 (by simp[aN];linarith) (by simp[aN];linarith)
          (by simp[aN];linarith)⟩
       · rcases le_total (v 0+v 2) (v 1) with hsum | hsum
         · exact⟨3,check 3 (by simp[aN];linarith) (by simp[aN];linarith)
            (by simp[aN];linarith)⟩
         · exact⟨9,check 9 (by simp[aN];linarith) (by simp[aN];linarith)
            (by simp[aN];linarith)⟩
   · rcases le_total (v 0) (v 1) with h01 | h10
     · have e:v 0<=0:=by by_contra h;exact a ⟨by linarith,by linarith,by linarith⟩
       rcases le_total 0 (v 2) with hz | hz
       · exact⟨6,check 6 (by simp[aN];linarith) (by simp[aN];linarith)
          (by simp[aN];linarith)⟩
       · rcases le_total (v 1+v 2) (v 0) with hsum | hsum
         · exact⟨2,check 2 (by simp[aN];linarith) (by simp[aN];linarith)
            (by simp[aN];linarith)⟩
         · exact⟨7,check 7 (by simp[aN];linarith) (by simp[aN];linarith)
            (by simp[aN];linarith)⟩
     · have b:v 1<=0:=by by_contra h;exact a ⟨by linarith,by linarith,by linarith⟩
       rcases le_total 0 (v 0) with hx | hx
       · exact⟨8,check 8 (by simp[aN];linarith) (by simp[aN];linarith)
          (by simp[aN];linarith)⟩
       · rcases le_total (v 0+v 2) (v 1) with hsum | hsum
         · exact⟨3,check 3 (by simp[aN];linarith) (by simp[aN];linarith)
            (by simp[aN];linarith)⟩
         · exact⟨9,check 9 (by simp[aN];linarith) (by simp[aN];linarith)
            (by simp[aN];linarith)⟩
def aA:SmoothCompleteFan 7 10 where
 iF:=bY
 iE:=aT
 iD:=aN
 iG:=cn
 go:=by
  intro s i j;rw[ip]
  fin_cases s<;>fin_cases i<;>fin_cases j<;>rfl
 gu:=fun s t i=>(eS s t i).1
 gp:=fun s t j=>by
  have : (∑ d:Fin 3,-cn s t d*bY (aT t j) d) =
   ∑ d:Fin 3,cn t s d*bY (aT t j) d :=
   iu rfl fun d _=>by rw[fK,neg_neg]
  rw[this];exact(eS t s j).1
 gv:=fun s t i h=>(eS s t i).2 h
 complete:=fI
abbrev aU:Type:=aA.Manifold
def ah:Fin 8->Fin 3->ℤ :=![![1,0,0],![0,1,0],![0,0,1],![-1,-1,-1],![0,-1,-1],![-1,0,-1],![-1,-1,0],![0,0,-1]]
def aM:Fin 12->Fin 3->Fin 8 :=![![0,1,2],![3,4,5],![3,5,6],![3,6,4],![0,1,7],![1,5,7],![0,7,4],![7,5,4],![1,2,6],![1,6,5],![2,0,4],![2,4,6]]
def bC:Fin 12->Fin 3->Fin 3->ℤ :=![![![1,0,0],![0,1,0],![0,0,1]],![![-1,-1,1],![1,0,-1],![0,1,-1]],![![1,-1,-1],![-1,1,0],![-1,0,1]],![![-1,1,-1],![0,-1,1],![1,-1,0]],![![1,0,0],![0,1,0],![0,0,-1]],![![0,1,0],![-1,0,0],![1,0,-1]],![![1,0,0],![0,1,-1],![0,-1,0]],![![1,1,-1],![-1,0,0],![0,-1,0]],![![-1,1,0],![0,0,1],![-1,0,0]],![![-1,1,1],![-1,0,1],![0,0,-1]],![![0,-1,1],![1,0,0],![0,-1,0]],![![1,-1,1],![1,-1,0],![-1,0,0]]]
def et:Fin 8->ℤ:=![0,0,0,10,6,8,7,5]
def bM:Fin 12->Fin 3->ℤ :=![![0,0,0],![4,2,4],![5,2,3],![4,3,3],![0,0,5],![3,0,5],![0,1,5],![3,1,5],![7,0,0],![7,0,1],![0,6,0],![1,6,0]]
def ej(s t:Fin 12) (d:Fin 3):ℤ:=bM t d-bM s d
lemma c8(s:Fin 12) (i:Fin 3) :
 (∑ d:Fin 3,bM s d*ah (aM s i) d) = -et (aM s i):=by
 rw[ip];fin_cases s<;>fin_cases i<;>rfl
lemma d5(t:Fin 12) (q:Fin 8) :
 0<=(∑ d:Fin 3,bM t d*ah q d)+et q ∧
  ((∑ d:Fin 3,bM t d*ah q d)+et q=0->∃ j:Fin 3,aM t j=q):=by
 rw[ip]
 fin_cases t<;>fin_cases q <;>
  refine⟨kI _,fun h => ?_⟩ <;>
  first | exact⟨0,rfl⟩ | exact⟨1,rfl⟩ | exact⟨2,rfl⟩ | nomatch h
lemma fk(v:Fin 3->Q) :
 ∃ s:Fin 12,∀ i:Fin 3,0<=∑ d:Fin 3,(bC s i d:Q)*v d:=by
 have check:∀ s:Fin 12,(0<=(bC s 0 0:Q)*v 0+(bC s 0 1:Q)*v 1+(bC s 0 2:Q)*v 2) ->(0<=(bC s 1 0:Q)*v 0+(bC s 1 1:Q)*v 1+(bC s 1 2:Q)*v 2) ->(0<=(bC s 2 0:Q)*v 0+(bC s 2 1:Q)*v 1+(bC s 2 2:Q)*v 2) ->
  ∀ i:Fin 3,0<=∑ d:Fin 3,(bC s i d:Q)*v d:=by
  intro s a b c i;rw[ip];fin_cases i<;>assumption
 obtain⟨f,e⟩:=fI v
 have h0:=e 0;have h1:=e 1;have h2:=e 2;rw[ip] at h0 h1 h2
 fin_cases f
 · exact⟨0,check 0 h0 h1 h2⟩
 · exact⟨1,check 1 h0 h1 h2⟩
 · exact⟨2,check 2 h0 h1 h2⟩
 · exact⟨3,check 3 h0 h1 h2⟩
 · have g0:0<=v 0-v 2:=by simpa[aN] using h0
   have g1:0<=v 1:=by simpa[aN] using h1
   have g2:0 <= -v 2:=by simpa[aN] using h2
   rcases le_total 0 (v 0) with hx | hx
   · exact⟨4,check 4 (by simp[bC];linarith) (by simp[bC];linarith)
      (by simp[bC];linarith)⟩
   · exact⟨5,check 5 (by simp[bC];linarith) (by simp[bC];linarith)
      (by simp[bC];linarith)⟩
 · have g0:0<=v 0+v 1-v 2:=by simpa[aN] using h0
   have g1:0<=v 1-v 2:=by simpa[aN] using h1
   have g2:0 <= -v 1:=by simpa[aN] using h2
   rcases le_total 0 (v 0) with hx | hx
   · exact⟨6,check 6 (by simp[bC];linarith) (by simp[bC];linarith)
      (by simp[bC];linarith)⟩
   · exact⟨7,check 7 (by simp[bC];linarith) (by simp[bC];linarith)
      (by simp[bC];linarith)⟩
 · exact⟨8,check 8 h0 h1 h2⟩
 · exact⟨9,check 9 h0 h1 h2⟩
 · exact⟨10,check 10 h0 h1 h2⟩
 · exact⟨11,check 11 h0 h1 h2⟩
lemma ek(s t:Fin 12) (i:Fin 3) :
 (∑ d:Fin 3,ej s t d*ah (aM s i) d) =
  (∑ d:Fin 3,bM t d*ah (aM s i) d)+et (aM s i):=by
 have : (∑ d:Fin 3,ej s t d*ah (aM s i) d) =
  (∑ d:Fin 3,bM t d*ah (aM s i) d) -
   (∑ d:Fin 3,bM s d*ah (aM s i) d):=by
  rw[←jg];exact iu rfl fun d _=>by simp[ej];ring
 rw[this,c8];ring
def aB:SmoothCompleteFan 8 12 where
 iF:=ah
 iE:=aM
 iD:=bC
 iG:=ej
 go:=by
  intro s i j;rw[ip]
  fin_cases s<;>fin_cases i<;>fin_cases j<;>rfl
 gu:=fun s t i=>by rw[ek];exact(d5 t _).1
 gp:=fun s t j=>by
  have : (∑ d:Fin 3,-ej s t d*ah (aM t j) d) =
   ∑ d:Fin 3,ej t s d*ah (aM t j) d :=
   iu rfl fun d _=>by simp[ej];try ring
  rw[this,ek];exact(d5 s _).1
 gv:=fun s t i h=>(d5 t _).2 (ek s t i▸h)
 complete:=fk
abbrev a8:Type:=aB.Manifold
section FubiniStudyAndFujiki
open OMA.S_mo_422823
def ak{N:ℕ} (A B:Fin N->J):J :=∑ a:Fin N,iz J (A a)*B a
def aX{N:ℕ} (Z:Fin N->J):Q :=∑ a:Fin N,Complex.normSq (Z a)
lemma b7{N:ℕ} {Z:Fin N->J} (b:Z≠0):0<aX Z:=by
 obtain⟨a,ha⟩:∃ a:Fin N,Z a≠0:=ne_iff.mp b
 exact Finset.sum_pos' (fun _ _=>Complex.normSq_nonneg _)
  ⟨a,jA a,Complex.normSq_pos.mpr ha⟩
lemma en{N:ℕ} (Z:Fin N->J):(ak Z Z).re=aX Z:=by
 simp only[ak,aX,l1]
 refine iu rfl fun a _ => ?_
 rw[jp,lH,ofReal_re]
lemma d8{N:ℕ} (Z:Fin N->J):(ak Z Z).im=0:=by
 simp only[ak,l2]
 refine j6 fun a _ => ?_
 rw[jp,lH,ofReal_im]
lemma dM{N:ℕ} (A B:Fin N->J):iz J (ak A B)=ak B A:=by
 simp only[ak,map_sum,map_mul,RingHomCompTriple.comp_apply,RingHom.id_apply,jp]
lemma dn{N:ℕ} (a b B:Fin N->J) :
 ak (a+b) B=ak a B+ak b B:=by
 simp[ak,add_mul,sum_add_distrib]
lemma dS{N:ℕ} (A b a:Fin N->J) :
 ak A (b+a)=ak A b+ak A a:=by
 simp[ak,mul_add,sum_add_distrib]
lemma dP{N:ℕ} (c:J) (A B:Fin N->J) :
 ak (c•A) B=iz J c*ak A B:=by
 simp[ak,mul_sum,mul_assoc]
lemma cG{N:ℕ} (c:J) (A B:Fin N->J) :
 ak A (c•B)=c*ak A B:=by
 simp[ak,mul_sum,mul_left_comm]
lemma dG{N:ℕ} (r:Q) (A B:Fin N->J) :
 ak (r•A) B=(r:J)*ak A B:=by
 have : r•A=(r:J)•A:=by ext a;simp[Complex.real_smul]
 rw[this,dP,Complex.conj_ofReal]
lemma dA{N:ℕ} (r:Q) (A B:Fin N->J) :
 ak A (r•B)=(r:J)*ak A B:=by
 have : r•B=(r:J)•B:=by ext a;simp[Complex.real_smul]
 rw[this,cG]
def dI{N:ℕ} (Z A B:Fin N->J):Q :=aX Z*(ak A B).im-(ak A Z*ak Z B).im
lemma fT{N:ℕ} (Z A:Fin N->J):dI Z A A=0:=by
 unfold dI
 rw[d8,lR,←dM Z A,jp,lH,ofReal_im,ja]
def bb{N:ℕ} (Z:Fin N->J):(Fin N->J) [⋀^Fin 2]→L[Q] Q where
 toFun v:=dI Z (v 0) (v 1)/(aX Z)^2
 map_update_add' v i x y:=by
  fin_cases i <;>
   simp[Function.update,dI,dn,dS,add_mul,mul_add,sub_eq_add_neg,add_div]<;>ring
 map_update_smul' v i r x:=by
  fin_cases i <;>
   simp[Function.update,dI,dG,dA]<;>ring
 cont:=by unfold dI ak;fun_prop
 map_eq_zero_of_eq' v i j h hij:=by
  fin_cases i<;>fin_cases j
  · exact absurd rfl hij
  · dsimp at h;rw[h,fT,zero_div]
  · dsimp at h;rw[h,fT,zero_div]
  · exact absurd rfl hij
lemma d6{N:ℕ} (Z A B:Fin N->J) :
 bb Z ![A,B]=dI Z A B/(aX Z)^2:=rfl
lemma eh{N:ℕ} (Z A B:Fin N->J) :
 bb Z ![I•A,I•B]=bb Z ![A,B]:=by
 simp only[d6,dI,dP,cG,Complex.conj_I];have h1:I*(-I*ak A B)=ak A B:=by rw[←ji];simp
 have h2:(-I*ak A Z)*(I*ak Z B)=ak A Z*ak Z B:=by
  calc
   (-I*ak A Z)*(I*ak Z B)=(-I*I)*(ak A Z*ak Z B):=by ring
   _=ak A Z*ak Z B:=by simp
 rw[h1,h2]
lemma fe{N:ℕ} {Z:Fin N->J} (j:Z≠0) {c:J} (hc:c≠0)
 (d a:J) (A B:Fin N->J) :
 bb (c•Z) ![d•Z+c•A,a•Z+c•B]=bb Z ![A,B]:=by
 have i:aX (c•Z)=Complex.normSq c*aX Z:=by
  simp[aX,mul_sum]
 have h:aX Z≠0:=(b7 j).ne';have f:Complex.normSq c≠0:=(Complex.normSq_pos.mpr hc).ne'
 have e:dI (c•Z) (d•Z+c•A) (a•Z+c•B) =
  (Complex.normSq c)^2*dI Z A B:=by
  simp only[dI,i,dn,dS,dP,cG];have g:ak Z Z=(aX Z:J) :=lB (by simp[en]) (by simp[d8])
  rw[g];have b:Complex.normSq c=c.re^2+c.im^2:=by simp[Complex.normSq_apply,sq]
  simp only[b,add_im,mul_im,mul_re,add_re,conj_re,conj_im,ofReal_re,ofReal_im];ring
 simp only[d6,e,i,mul_pow];field_simp [h,f]
lemma ft{N:ℕ} (Z A:Fin N->J) (b f:Fin N)
 (i:Z b=1) (g:A b=0) (j:A f≠0) :
 0<bb Z ![A,I•A]:=by
 have e:Z≠0:=fun h=>by simp[h] at i
 have m:0<aX Z:=b7 e;simp only[d6]
 refine ld ?_ (sq_pos_of_pos m)
 unfold dI
 rw[cG,cG]
 have h1:(I*ak A A).im=aX A:=by
  simp[mul_im,en,d8]
 have h2:(ak A Z*(I*ak Z A)).im=Complex.normSq (ak A Z):=by
  have : ak A Z*(I*ak Z A)=I*(ak A Z*iz J (ak A Z)):=by
   rw[dM];ring
  rw[this,lH];simp
 rw[h1,h2,sub_pos];let S':Finset (Fin N):=Finset.univ.erase b
 have c:aX Z=1+∑ a∈S',Complex.normSq (Z a):=by
  unfold aX
  rw[←lZ _ _ (jA b),i,Complex.normSq_one]
 have d:aX A=∑ a∈S',Complex.normSq (A a):=by
  unfold aX
  rw[←lZ _ _ (jA b),g,Complex.normSq_zero,lF]
 have k:ak A Z=∑ a∈S',iz J (A a)*Z a:=by
  unfold ak
  rw[←lZ _ _ (jA b),g,lS,ly,lF]
 have l:Complex.normSq (ak A Z) ≤
  (∑ a∈S',Complex.normSq (A a))*(∑ a∈S',Complex.normSq (Z a)):=by
  rw[k,←Complex.sq_norm]
  calc
   ‖∑ a∈S',iz J (A a)*Z a‖^2
   ≤ (∑ a∈S',‖A a‖*‖Z a‖)^2:=by
      gcongr
      refine(k2 _ _).trans (kv fun a _ => ?_)
      rw[jL,RingHomIsometric.norm_map]
   _<=(∑ a∈S',‖A a‖^2)*(∑ a∈S',‖Z a‖^2) :=Finset.sum_mul_sq_le_sq_mul_sq S' (fun a=>‖A a‖) (fun a=>‖Z a‖)
   _=(∑ a∈S',Complex.normSq (A a))*(∑ a∈S',Complex.normSq (Z a)):=by
      simp_rw [Complex.sq_norm]
 have n:0<aX A:=b7 (fun h=>j (by simp[h]))
 rw[c,one_add_mul];rw[←d] at l;linarith
def bn{N:ℕ} (b a:(Fin N->J) →L[Q] Q) :
 (Fin N->J) [⋀^Fin 2]→L[Q] Q where
 toFun v:=b (v 0)*a (v 1)-b (v 1)*a (v 0)
 map_update_add' v i x y:=by fin_cases i<;>simp[Function.update]<;>ring
 map_update_smul' v i r x:=by fin_cases i<;>simp[Function.update]<;>ring
 cont:=by fun_prop
 map_eq_zero_of_eq' v i j h hij:=by
  fin_cases i<;>fin_cases j
  · exact absurd rfl hij
  · dsimp at h;rw[h];ring
  · dsimp at h;rw[h];ring
  · exact absurd rfl hij
lemma eC{N:ℕ} (b a:(Fin N->J) →L[Q] Q) (v:Fin 2->Fin N->J) :
 bn b a v=b (v 0)*a (v 1)-b (v 1)*a (v 0):=rfl
def br{N:ℕ} (a:Fin N):(Fin N->J) →L[Q] Q :=Complex.reCLM.comp (ContinuousLinearMap.proj (R:=Q) a)
def bv{N:ℕ} (a:Fin N):(Fin N->J) →L[Q] Q :=Complex.imCLM.comp (ContinuousLinearMap.proj (R:=Q) a)
lemma fc{N:ℕ} (Z:Fin N->J) :
 bb Z =
  ((aX Z)⁻¹)•(∑ a:Fin N,bn (br a) (bv a)) -
  ((aX Z)^2)⁻¹ •
   (∑ a:Fin N,∑ b:Fin N,(((Z a).re*(Z b).re+(Z a).im*(Z b).im)•bn (br a) (bv b) -
     ((Z a).re*(Z b).im) •
      (bn (br a) (br b)+bn (bv a) (bv b)))):=by
 ext v
 simp only[ContinuousAlternatingMap.sub_apply,ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.add_apply,smul_eq_mul];change dI Z (v 0) (v 1)/(aX Z)^2=_
 by_cases i:Z=0
 · subst i;have h0:aX (0:Fin N->J)=0:=by simp[aX]
   simp[h0]
 · have h:aX Z≠0:=(b7 i).ne';have h1:(aX Z)⁻¹=aX Z/(aX Z)^2:=by field_simp [h]
   rw[h1]
   have c:(∑ a:Fin N,bn (br a) (bv a) v)=(ak (v 0) (v 1)).im:=by
    simp only[eC,br,bv,jQ,ky,li,lj,ak,l2,mul_im,conj_re,conj_im];exact iu rfl fun a _=>by ring
   have e:∀ F:Fin N->Fin N->Q,
    (∑ a,∑ b,F a b)=(1/2:Q)*(∑ a,∑ b,(F a b+F b a)):=fun F=>by
    have f:(∑ a,∑ b,F b a)=∑ a,∑ b,F a b:=jU;simp only[jh,f];ring
   have d:(∑ a:Fin N,∑ b:Fin N,(((Z a).re*(Z b).re+(Z a).im*(Z b).im)*bn (br a) (bv b) v -
     ((Z a).re*(Z b).im) *(bn (br a) (br b) v+bn (bv a) (bv b) v))) =
    (ak (v 0) Z*ak Z (v 1)).im:=by
    have g:(ak (v 0) Z*ak Z (v 1)).im=∑ a:Fin N,∑ b:Fin N,(((v 0 a).re*(Z a).re+(v 0 a).im*(Z a).im) *((Z b).re*(v 1 b).im-(Z b).im*(v 1 b).re) +((v 0 a).re*(Z a).im-(v 0 a).im*(Z a).re) *
       ((Z b).re*(v 1 b).re+(Z b).im*(v 1 b).im)):=by
     simp only[ak,mul_im,l1,l2,mul_re,mul_im,conj_re,conj_im];simp_rw [ko,kO];rw[←jh]
     refine iu rfl fun a _ => ?_
     rw[←jh];exact iu rfl fun b _=>by ring
    rw[g,e,eq_comm,e];congr 1
    refine iu rfl fun a _=>iu rfl fun b _ => ?_
    simp only[eC,br,bv,jQ,ky,li,lj];ring
   rw[c,d];unfold dI;ring
lemma el(N:ℕ):ContDiff Q ∞ (aX (N:=N)):=by
 have heq:(aX (N:=N)) =
  fun Z:Fin N->J=>∑ a:Fin N,((br a Z)^2+(bv a Z)^2):=by
  ext Z;simp[aX,Complex.normSq_apply,br,bv,sq]
 rw[heq];exact ContDiff.sum fun a _=>((br a).contDiff.pow 2).add ((bv a).contDiff.pow 2)
lemma cl(N:ℕ) :
 ContDiffOn Q ∞ (bb (N:=N)) {Z | Z≠0}:=by
 have heq:(bb (N:=N))=fun Z =>((aX Z)⁻¹)•(∑ a:Fin N,bn (br a) (bv a)) -
  ((aX Z)^2)⁻¹ •
   (∑ a:Fin N,∑ b:Fin N,(((br a Z)*(br b Z)+(bv a Z)*(bv b Z)) •
     bn (br a) (bv b) -
     ((br a Z)*(bv b Z)) •
      (bn (br a) (br b)+bn (bv a) (bv b)))):=by
  ext Z v;rw[fc];rfl
 rw[heq];have e:ContDiffOn Q ∞ (aX (N:=N)) {Z | Z≠0} :=(el N).contDiffOn;have c:∀ Z∈({Z:Fin N->J | Z≠0}),aX Z≠0 :=fun _ d=>(b7 d).ne'
 refine ContDiffOn.sub ((e.inv c).smul jN)
  (((e.pow 2).inv fun Z d=>j9 2 (c Z d)).smul ?_)
 refine k9 fun a _=>k9 fun b _=>ContDiffOn.sub ?_ ?_
 · exact(((br a).contDiff.mul (br b).contDiff).add
    ((bv a).contDiff.mul (bv b).contDiff)).contDiffOn.smul jN
 · exact((br a).contDiff.mul (bv b).contDiff).contDiffOn.smul jN
lemma fY{N:ℕ} {Z:Fin N->J} (s:Z≠0) (A B C:Fin N->J) :
 (fderiv Q (bb (N:=N)) Z A) ![B,C] -
  (fderiv Q (bb (N:=N)) Z B) ![A,C] +
  (fderiv Q (bb (N:=N)) Z C) ![A,B]=0:=by
 have m:ij Q (bb (N:=N)) Z :=((cl N).differentiableOn (by simp)).differentiableAt
   (isOpen_ne.mem_nhds s)
 have d:∀ U V W:Fin N->J,(fderiv Q (bb (N:=N)) Z U) ![V,W] =
   (aX Z*(-2*(ak Z U).re*(ak V W).im -
    (ak V U*ak Z W+ak V Z*ak U W).im) +
    4*(ak Z U).re*(ak V Z*ak Z W).im)/(aX Z)^3:=by
  intro U V W
  let ev:((Fin N->J) [⋀^Fin 2]→L[Q] Q) →L[Q] Q :={
    toLinearMap :=
    {
     toFun:=fun α=>α ![V,W]
     map_add':=fun _ _=>rfl
     map_smul':=fun _ _=>rfl}
    cont:=continuous_eval_const ![V,W]}
  have i:Z+(0:Q)•U=Z:=by simp
  have j:HasFDerivAt (fun X:Fin N->J=>bb X ![V,W])
   (ev.comp (fderiv Q (bb (N:=N)) Z)) (Z+(0:Q)•U):=by
   rw[i];exact ev.hasFDerivAt.comp Z m.hasFDerivAt
  have g:HasDerivAt (fun t:Q=>Z+t•U) U 0:=by
   simpa using((i8 (0:Q)).smul_const U).const_add Z
  have p:HasDerivAt ((fun X:Fin N->J=>bb X ![V,W])∘fun t:Q=>Z+t•U)
   ((fderiv Q (bb (N:=N)) Z U) ![V,W]) 0 :=
   HasFDerivAt.comp_hasDerivAt 0 j g
  have e:∀ a b c:Q,HasDerivAt (fun t:Q=>a+t*b+t^2*c) b 0:=by
   intro a b c;have h1:HasDerivAt (fun t:Q=>a+t*b) (0+1*b) 0 :=(ig (0:Q) a).add ((i8 (0:Q)).mul_const b);have h2:HasDerivAt (fun t:Q=>t^2*c) (((2:ℕ)*(0:Q)^(2-1)*1)*c) 0 :=((i8 (0:Q)).pow 2).mul_const c;have h3:HasDerivAt (fun t:Q=>(a+t*b)+t^2*c) _ 0:=h1.add h2
   convert h3 using 1;simp
  have n:HasDerivAt (fun t:Q=>aX (Z+t•U)) (2*(ak Z U).re) 0:=by
   have f:(fun t:Q=>aX (Z+t•U)) =
    fun t=>aX Z+t*(2*(ak Z U).re)+t^2*aX U:=by
    ext t
    simp only[aX,ak,Pi.add_apply,Pi.smul_apply,Complex.real_smul,ka,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,l1,conj_re,conj_im,kO,←jh];exact iu rfl fun a _=>by ring
   rw[f];exact e _ _ _
  have q:HasDerivAt (fun t:Q=>(ak V (Z+t•U)*ak (Z+t•U) W).im)
   ((ak V U*ak Z W+ak V Z*ak U W).im) 0:=by
   have f:(fun t:Q=>(ak V (Z+t•U)*ak (Z+t•U) W).im) =
    fun t=>(ak V Z*ak Z W).im +t*(ak V U*ak Z W+ak V Z*ak U W).im +t^2*(ak V U*ak U W).im:=by
    ext t
    simp only[dS,dn,dA,dG]
    have : (ak V Z+(t:J)*ak V U)*(ak Z W+(t:J)*ak U W) =
     ak V Z*ak Z W+(t:J)*(ak V U*ak Z W+ak V Z*ak U W) +(t:J)*((t:J)*(ak V U*ak U W)):=by ring
    rw[this];simp[add_im,mul_im];ring
   rw[f];exact e _ _ _
  have l:HasDerivAt (fun t:Q=>dI (Z+t•U) V W)
   (2*(ak Z U).re*(ak V W).im-(ak V U*ak Z W+ak V Z*ak U W).im) 0 :=
   (n.mul_const (ak V W).im).sub q
  have h:aX Z≠0:=(b7 s).ne'
  have k:HasDerivAt (fun t:Q=>(aX (Z+t•U))^2)
   (2*aX Z*(2*(ak Z U).re)) 0:=by
   have h3:=n.pow 2
   have o:((2:ℕ):Q)*aX (Z+(0:Q)•U)^(2-1)*(2*(ak Z U).re) =
    2*aX Z*(2*(ak Z U).re):=by rw[i];push_cast;ring
   exact o▸h3
  have r:=l.div k (by rw[i];exact j9 2 h)
  rw[p.unique r];simp only[i]
  unfold dI
  field_simp [h];ring
 rw[d A B C,d B A C,d C A B];have h:aX Z≠0:=(b7 s).ne';simp only[(dM A B).symm,(dM B C).symm,(dM Z A).symm,(dM Z B).symm,add_im,mul_im,conj_re,conj_im];field_simp [h];ring
def cR{N:ℕ} (F:(fC 3)->(Fin N->J)) (z:Fin 3->J) :
 (fC 3) [⋀^Fin 2]→L[Q] Q :=
 (bb (F z)).compContinuousLinearMap ((fderiv J F z).restrictScalars Q)
def fG{E:Type*} [jX E] [NormedSpace Q E]
 (α:E [⋀^Fin 2]→L[Q] Q) (u:E):E →L[Q] Q :=
 kF
  {
   toFun:=fun v=>α ![u,v]
   map_add':=fun a b=>by
    have h:=α.toAlternatingMap.map_update_add ![u,0] 1 a b
    have hu:∀ w:E,Function.update ![u,0] 1 w=![u,w]:=fun w=>by
     ext i;fin_cases i<;>rfl
    simp only[hu] at h;exact h
   map_smul':=fun r v=>by
    have h:=α.toAlternatingMap.map_update_smul ![u,0] 1 r v
    have hu:∀ w:E,Function.update ![u,0] 1 w=![u,w]:=fun w=>by
     ext i;fin_cases i<;>rfl
    simp only[hu,smul_eq_mul,RingHom.id_apply] at h ⊢; exact h}
  (‖α‖*‖u‖) fun v=>by
   calc
    ‖α ![u,v]‖<=‖α‖ * ∏ i:Fin 2,‖(![u,v]:Fin 2->E) i‖:=α.le_opNorm _
    _=‖α‖*‖u‖*‖v‖:=by simp[Fin.prod_univ_two];ring
def fd{E:Type*} [jX E] [NormedSpace Q E]
 (α:E [⋀^Fin 2]→L[Q] Q):E →L[Q] (E →L[Q] Q) :=
 kF
  {
   toFun:=fun u=>fG α u
   map_add':=fun b a=>by
    ext v
    have h:=α.toAlternatingMap.map_update_add ![0,v] 0 b a
    have hu:∀ w:E,Function.update ![0,v] 0 w=![w,v]:=fun w=>by
     ext i;fin_cases i<;>rfl
    change α.toAlternatingMap ![b+a,v] =
     α.toAlternatingMap ![b,v]+α.toAlternatingMap ![a,v]
    simp only[hu] at h;exact h
   map_smul':=fun r u=>by
    ext v
    have h:=α.toAlternatingMap.map_update_smul ![0,v] 0 r u
    have hu:∀ w:E,Function.update ![0,v] 0 w=![w,v]:=fun w=>by
     ext i;fin_cases i<;>rfl
    change α.toAlternatingMap ![r•u,v]=r*α.toAlternatingMap ![u,v];simp only[hu,smul_eq_mul] at h;exact h}
  ‖α‖ fun u=>i3 (fG α u)
   (jH (iV α) (iV u)) fun v=>by
    calc
     ‖α ![u,v]‖<=‖α‖ * ∏ i:Fin 2,‖(![u,v]:Fin 2->E) i‖:=α.le_opNorm _
     _=‖α‖*‖u‖*‖v‖:=by simp[Fin.prod_univ_two];ring
def bO(E:Type*) [jX E] [NormedSpace Q E] :
 (E [⋀^Fin 2]→L[Q] Q) →L[Q] (E →L[Q] (E →L[Q] Q)) :=
 kF
  {
   toFun:=fun α=>fd α
   map_add':=fun _ _=>by ext u v;rfl
   map_smul':=fun _ _=>by ext u v;rfl}
  1 fun α=>i3 (fd α)
   (jH ik (iV α)) fun u=>by
    rw[jm];exact i3 (fG α u)
     (jH (iV α) (iV u)) fun v=>by
      calc
       ‖α ![u,v]‖<=‖α‖ * ∏ i:Fin 2,‖(![u,v]:Fin 2->E) i‖:=α.le_opNorm _
       _=‖α‖*‖u‖*‖v‖:=by simp[Fin.prod_univ_two];ring
lemma ep{E:Type*} [jX E] [NormedSpace Q E]
 (α:E [⋀^Fin 2]→L[Q] Q) (u v:E):bO E α u v=α ![u,v]:=rfl
lemma cf{d:ℕ} {g:Type*} [jX g] [NormedSpace Q g]
 {α:g->g [⋀^Fin 2]→L[Q] Q} {F:(fC d)->g} {U:Set (fC d)} {V:Set g}
 (M:IsOpen U) (H:ContDiffOn Q ∞ α V) (K:ContDiffOn Q ∞ F U)
 (t:Set.MapsTo F U V) :
 ContDiffOn Q ∞
  (fun z=>(α (F z)).compContinuousLinearMap (fderiv Q F z)) U:=by
 let e:Fin d ⊕ Fin d->Fin d->J:=fun s k =>
  match s with
  | Sum.inl r=>if k=r then 1 else 0
  | Sum.inr r=>if k=r then I else 0
 let f:Fin d ⊕ Fin d->(fC d) →L[Q] Q:=fun s =>
  match s with
  | Sum.inl r=>Complex.reCLM.comp (ContinuousLinearMap.proj (R:=Q) r)
  | Sum.inr r=>Complex.imCLM.comp (ContinuousLinearMap.proj (R:=Q) r)
 let wedge:(Fin d ⊕ Fin d)->(Fin d ⊕ Fin d)->(fC d) [⋀^Fin 2]→L[Q] Q :=fun i j =>{
    toFun:=fun v =>
    (1/2:Q)*(f i (v 0)*f j (v 1)-f i (v 1)*f j (v 0))
    map_update_add':=fun v a x y=>by fin_cases a<;>simp[Function.update]<;>ring
    map_update_smul':=fun v a c x=>by fin_cases a<;>simp[Function.update]<;>ring
    cont:=by fun_prop
    map_eq_zero_of_eq':=fun v a b h B=>by
     fin_cases a<;>fin_cases b
     · exact absurd rfl B
     · dsimp at h;rw[h];ring
     · dsimp at h;rw[h];ring
     · exact absurd rfl B}
 have m:∀ i j (v:Fin 2->Fin d->J),wedge i j v =
  (1/2:Q)*(f i (v 0)*f j (v 1)-f i (v 1)*f j (v 0)) :=
  fun _ _ _=>rfl
 have n:∀(l:g [⋀^Fin 2]→L[Q] Q) (L:(fC d) →L[Q] g),l.compContinuousLinearMap L =
   ∑ i:Fin d ⊕ Fin d,∑ j:Fin d ⊕ Fin d,(l ![L (e i),L (e j)])•wedge i j:=by
  intro l L;ext v
  have o:∀ u:Fin d->J,L u=∑ i:Fin d ⊕ Fin d,f i u•L (e i):=fun u=>by
   have hu:u=∑ i:Fin d ⊕ Fin d,f i u•e i:=by
    ext k
    simp only[Fintype.sum_sum_type,Finset.sum_apply,Pi.smul_apply,f,e,jQ,ky,li,lj,Complex.real_smul,mul_ite,jj,lR];simp only[Finset.sum_ite_eq,jA,↓reduceIte]
    exact(j1 (u k)).symm
   conv_lhs=>rw[hu]
   simp[map_sum,map_smul]
  have w:∀ i j:Fin d ⊕ Fin d,
   l ![L (e j),L (e i)] = -l ![L (e i),L (e j)]:=fun i j=>by
   have G:=l.toAlternatingMap.map_swap ![L (e i),L (e j)]
    (show(0:Fin 2)≠1 by omega)
   have heq:![L (e i),L (e j)]∘Equiv.swap (0:Fin 2) 1 =
    ![L (e j),L (e i)]:=by
    ext a;fin_cases a<;>rfl
   change l.toAlternatingMap ![L (e j),L (e i)] =
    -l.toAlternatingMap ![L (e i),L (e j)]
   rw[←heq];exact G
  have A:l ![L (v 0),L (v 1)] =
   ∑ i:Fin d ⊕ Fin d,∑ j:Fin d ⊕ Fin d,(f i (v 0)*f j (v 1))*l ![L (e i),L (e j)]:=by
   have h0:![L (v 0),L (v 1)]=Function.update ![0,L (v 1)] 0 (L (v 0)):=by
    ext a;fin_cases a<;>rfl
   change l.toAlternatingMap ![L (v 0),L (v 1)]=_;rw[h0,o (v 0),l.toAlternatingMap.map_update_sum]
   refine iu rfl fun i _ => ?_
   rw[l.toAlternatingMap.map_update_smul]
   have h1:Function.update ![0,L (v 1)] 0 (L (e i)) =
    Function.update ![L (e i),0] 1 (L (v 1)):=by
    ext a;fin_cases a<;>rfl
   rw[h1,o (v 1),l.toAlternatingMap.map_update_sum,smul_eq_mul,kO]
   refine iu rfl fun j _ => ?_
   rw[l.toAlternatingMap.map_update_smul,smul_eq_mul,←ji];exact iZ (_ * ·) (iZ l.toAlternatingMap (by ext a;fin_cases a<;>rfl))
  have p:(∑ i:Fin d ⊕ Fin d,∑ j:Fin d ⊕ Fin d,(f i (v 1)*f j (v 0))*l ![L (e i),L (e j)]) =
   -(∑ i:Fin d ⊕ Fin d,∑ j:Fin d ⊕ Fin d,(f i (v 0)*f j (v 1))*l ![L (e i),L (e j)]):=by
   conv_lhs=>rw[jU]
   rw[←jd]
   refine iu rfl fun i _=>by
    rw[←jd];exact iu rfl fun j _=>by rw[w i j];ring
  have hv:(l.compContinuousLinearMap L) v=l ![L (v 0),L (v 1)]:=by
   change l (L∘v)=l ![L (v 0),L (v 1)];congr 1;ext a;fin_cases a<;>rfl
  rw[hv];simp only[ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul,m]
  have E:(∑ i:Fin d ⊕ Fin d,∑ j:Fin d ⊕ Fin d,l ![L (e i),L (e j)] *(1/2*(f i (v 0)*f j (v 1)-f i (v 1)*f j (v 0)))) =
   (1/2:Q) *((∑ i,∑ j,(f i (v 0)*f j (v 1))*l ![L (e i),L (e j)]) -
     (∑ i,∑ j,(f i (v 1)*f j (v 0))*l ![L (e i),L (e j)])):=by
   simp only[kO,←jg,mul_sub];exact iu rfl fun i _=>iu rfl fun j _=>by ring
  rw[A,E,p];ring
 have heq:(fun z=>(α (F z)).compContinuousLinearMap (fderiv Q F z))=fun z =>∑ i:Fin d ⊕ Fin d,∑ j:Fin d ⊕ Fin d,
   ((α (F z)) ![fderiv Q F z (e i),fderiv Q F z (e j)])•wedge i j:=by
  funext z;exact n _ _
 rw[heq];have C:ContDiffOn Q ∞ (fderiv Q F) U:=K.fderiv_of_isOpen M (by simp)
 have D:ContDiffOn Q ∞ (fun z=>α (F z)) U:=H.comp K t
 refine k9 fun i _=>k9 fun j _ => ?_
 have q:ContDiffOn Q ∞
  (fun z=>(α (F z)) ![fderiv Q F z (e i),fderiv Q F z (e j)]) U :=
  (((bO g).contDiff.comp_contDiffOn D).clm_apply
   (C.clm_apply jN)).clm_apply (C.clm_apply jN)
 exact q.smul jN
lemma cY{e d:Type*} [jX e] [NormedSpace Q e]
 [jX d] [NormedSpace Q d]
 {α:d->d [⋀^Fin 2]→L[Q] Q} {F:e->d} {U:Set e} {V:Set d}
 (S:IsOpen U) (R:IsOpen V) (K:ContDiffOn Q 1 α V) (T:ContDiffOn Q 2 F U)
 (r:Set.MapsTo F U V)
 (k:∀ y∈V,∀ A B C:d,(fderiv Q α y A) ![B,C]-(fderiv Q α y B) ![A,C]+(fderiv Q α y C) ![A,B]=0)
 {z:e} (hz:z∈U) (u v w:e) :
 let n:e->e [⋀^Fin 2]→L[Q] Q :=fun x=>(α (F x)).compContinuousLinearMap (fderiv Q F x)
 (fderiv Q n z u) ![v,w]-(fderiv Q n z v) ![u,w]+(fderiv Q n z w) ![u,v]=0:=by
 intro n;have t:F z∈V:=r hz;have D:ij Q α (F z) :=(K.differentiableOn one_ne_zero).differentiableAt (R.mem_nhds t);have q:ContDiffAt Q 2 F z:=T.contDiffAt (S.mem_nhds hz);have M:ij Q F z:=q.differentiableAt (by norm_num)
 have o:ij Q (fderiv Q F) z :=(q.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
 have j:∀ a b:e,fderiv Q (fderiv Q F) z a b=fderiv Q (fderiv Q F) z b a :=fun a b=>q.isSymmSndFDerivAt (by simp) a b
 have l:∀ A B:d,α (F z) ![B,A] = -α (F z) ![A,B]:=fun A B=>by
  have H:=(α (F z)).toAlternatingMap.map_swap ![A,B] (show(0:Fin 2)≠1 by omega)
  have heq:![A,B]∘Equiv.swap (0:Fin 2) 1=![B,A]:=by ext i;fin_cases i<;>rfl
  change(α (F z)).toAlternatingMap ![B,A] = -(α (F z)).toAlternatingMap ![A,B]
  rw[←heq];exact H
 have g:∀ a b c:e,ij Q n z ->(fderiv Q n z a) ![b,c] =
   (fderiv Q α (F z) (fderiv Q F z a)) ![fderiv Q F z b,fderiv Q F z c] +
   (α (F z)) ![fderiv Q (fderiv Q F) z a b,fderiv Q F z c] +
   (α (F z)) ![fderiv Q F z b,fderiv Q (fderiv Q F) z a c]:=by
  intro a b c f
  let ev:(e [⋀^Fin 2]→L[Q] Q) →L[Q] Q :={
    toLinearMap :=
    {toFun:=fun s=>s ![b,c],map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
    cont:=continuous_eval_const ![b,c]}
  have h1:HasFDerivAt (fun x:e=>(n x) ![b,c]) (ev.comp (fderiv Q n z)) z :=ev.hasFDerivAt.comp z f.hasFDerivAt;have E:HasFDerivAt (α∘F) ((fderiv Q α (F z)).comp (fderiv Q F z)) z :=D.hasFDerivAt.comp z M.hasFDerivAt
  have P:HasFDerivAt (fun x:e=>bO d (α (F x)))
   ((bO d).comp ((fderiv Q α (F z)).comp (fderiv Q F z))) z :=
   (IsBoundedLinearMap.hasFDerivAt (F:=d →L[Q] d →L[Q] Q)
    ⟨⟨(bO d).map_add,(bO d).map_smul⟩,1,i9,fun s =>i3 _ (by rw[jm];exact iV s) fun u =>
      i3 _ (by rw[jm];exact jH (iV s) (iV u)) fun v=>by
       have h:=s.le_opNorm ![u,v];rw[ks] at h;change |s ![u,v]| <= _;simpa[mul_assoc] using h⟩).comp z E
  have O:HasFDerivAt (fun x=>fderiv Q F x b)
   ((ContinuousLinearMap.apply Q d b).comp (fderiv Q (fderiv Q F) z)) z :=
   (ContinuousLinearMap.apply Q d b).hasFDerivAt.comp z o.hasFDerivAt
  have G:HasFDerivAt (fun x=>fderiv Q F x c)
   ((ContinuousLinearMap.apply Q d c).comp (fderiv Q (fderiv Q F) z)) z :=
   (ContinuousLinearMap.apply Q d c).hasFDerivAt.comp z o.hasFDerivAt
  have h2':=(P.clm_apply O).clm_apply G
  have N:(fun x:e=>bO d (α (F x)) (fderiv Q F x b) (fderiv Q F x c)) =
   fun x:e=>(n x) ![b,c]:=by
   ext x
   change(α (F x)) ![fderiv Q F x b,fderiv Q F x c]=(α (F x)) (fderiv Q F x∘![b,c])
   congr 1;ext i;fin_cases i<;>rfl
  have p:=iZ (fun L=>L a) (h1.unique (N▸h2'));simp only[jQ,add_apply,ContinuousLinearMap.flip_apply,ContinuousLinearMap.apply_apply,ev,ep] at p
  change(fderiv Q n z a) ![b,c]=_ at p
  linarith
 by_cases f:ij Q n z
 · rw[g u v w f,g v u w f,g w u v f];have X:=k (F z) t (fderiv Q F z u) (fderiv Q F z v) (fderiv Q F z w);simp only[j v u,j w u,j w v,l (fderiv Q (fderiv Q F) z u w) (fderiv Q F z v),l (fderiv Q (fderiv Q F) z v w) (fderiv Q F z u)];linarith
 · simp[fderiv_zero_of_not_differentiableAt f]
def c4:Fin 31->Fin 3->ℤ :=![![0,0,0],![1,0,0],![0,1,0],![0,0,1],![4,2,4],![3,1,5],![5,2,3],![4,3,3],![6,1,2],![3,4,2],![0,0,5],![1,0,5],![0,1,5],![0,0,4],![3,0,5],![2,0,5],![4,0,4],![1,1,5],![0,2,4],![2,1,5],![7,0,0],![6,1,0],![7,0,1],![6,0,0],![6,0,2],![0,6,0],![0,5,1],![1,6,0],![0,5,0],![2,5,1],![2,5,0]]
def dr:Fin 12->Fin 31 :=![0,4,6,7,10,14,12,5,20,22,25,27]
def dq:Fin 12->Fin 3->Fin 31 :=![![1,2,3],![5,6,7],![8,7,4],![9,4,6],![11,12,13],![5,15,16],![17,18,10],![4,19,14],![21,22,23],![8,24,20],![26,27,28],![29,30,25]]
def bx(s:Fin 12) (a:Fin 31) (i:Fin 3):ℤ :=∑ d:Fin 3,(c4 a d-bM s d)*ah (aM s i) d
lemma es(a:Fin 31) (q:Fin 8) :
 0<=(∑ d:Fin 3,c4 a d*ah q d)+et q:=by
 rw[ip]
 fin_cases a<;>fin_cases q<;>exact kI _
lemma fg(s:Fin 12) (a:Fin 31) (i:Fin 3):0<=bx s a i:=by
 have : bx s a i=(∑ d:Fin 3,c4 a d*ah (aM s i) d) -
  (∑ d:Fin 3,bM s d*ah (aM s i) d):=by
  simp only[bx,←jg];exact iu rfl fun d _=>by ring
 rw[this,c8,sub_neg_eq_add];exact es a (aM s i)
lemma fw(s:Fin 12) (i:Fin 3):bx s (dr s) i=0:=by
 unfold bx;rw[ip]
 fin_cases s<;>fin_cases i<;>rfl
lemma fs(s:Fin 12) (k i:Fin 3) :
 bx s (dq s k) i=if k=i then 1 else 0:=by
 unfold bx;rw[ip]
 fin_cases s<;>fin_cases k<;>fin_cases i<;>rfl
def aS(s:Fin 12) (z:Fin 3->J):Fin 31->J :=fun a => ∏ i:Fin 3,(z i)^(bx s a i).toNat
lemma bX(s:Fin 12):ContDiff J ∞ (aS s):=by
 rw[kJ];intro a
 have : (fun z:Fin 3->J=>aS s z a)=fun z =>
  z 0^(bx s a 0).toNat*z 1^(bx s a 1).toNat*z 2^(bx s a 2).toNat:=by
  ext z;simp[aS,Fin.prod_univ_three]
 rw[this]
 exact(((ie J J 0).pow _).mul ((ie J J 1).pow _)).mul
  ((ie J J 2).pow _)
lemma dp(s:Fin 12) (z:Fin 3->J):aS s z (dr s)=1:=by
 simp[aS,fw]
lemma cp(s:Fin 12) (z:Fin 3->J):aS s z≠0:=by
 intro h;have:=congrFun h (dr s);rw[dp] at this;exact one_ne_zero this
lemma fS(s:Fin 12) (k:Fin 3) (z:Fin 3->J) :
 aS s z (dq s k)=z k:=by
 simp only[aS,fs]
 calc
  ∏ i:Fin 3,z i^(if k=i then(1:ℤ) else 0).toNat
  = ∏ i:Fin 3,if k=i then z i else 1 :=
     jc rfl fun i _=>by split_ifs<;>simp
  _=z k:=by simp
def cq(s t:Fin 12) (z:Fin 3->J):J :=∏ i:Fin 3,(z i)^(∑ d:Fin 3,(bM s d-bM t d)*ah (aM s i) d)
lemma cD{s t:Fin 12} {i j:Fin 3}
 (h:aM t j=aM s i) :
 (∑ d:Fin 3,(bM s d-bM t d)*ah (aM s i) d)=0:=by
 have : (∑ d:Fin 3,(bM s d-bM t d)*ah (aM s i) d) =
  (∑ d:Fin 3,bM s d*ah (aM s i) d) -
   (∑ d:Fin 3,bM t d*ah (aM t j) d):=by
  rw[h,←jg];exact iu rfl fun d _=>by ring
 rw[this,c8,c8,h,k7]
lemma fM{s t:Fin 12} {z:Fin 3->J}
 (hz:z∈aB.dom s t):cq s t z≠0:=by
 rw[cq,Finset.prod_ne_zero_iff];intro i _
 by_cases a:z i=0
 · obtain⟨j,hj⟩:=hz i a
   change(z i)^(∑ d:Fin 3,(bM s d-bM t d)*ah (aM s i) d)≠0
   rw[cD hj,zpow_zero];exact one_ne_zero
 · exact zpow_ne_zero _ a
lemma dc(s t:Fin 12) :
 DifferentiableOn J (cq s t) (aB.dom s t):=by
 have a:∀ i:Fin 3,DifferentiableOn J
  (fun z:Fin 3->J=>z i^(∑ d:Fin 3,(bM s d-bM t d)*ah (aM s i) d))
  (aB.dom s t):=fun i z hz=>by
  by_cases b:z i=0
  · obtain⟨j,hj⟩:=hz i b
    have h0:(∑ d:Fin 3,(bM s d-bM t d)*ah (aM s i) d)=0 :=cD hj;simp only[h0,zpow_zero];exact differentiableWithinAt_const (1:J)
  · exact((differentiableAt_apply i z).zpow (Or.inl b)).differentiableWithinAt
 have heq:cq s t=fun z =>(z 0^(∑ d,(bM s d-bM t d)*ah (aM s 0) d) *z 1^(∑ d,(bM s d-bM t d)*ah (aM s 1) d)) *
   z 2^(∑ d,(bM s d-bM t d)*ah (aM s 2) d):=by
  ext z;simp[cq,Fin.prod_univ_three]
 rw[heq];exact((a 0).mul (a 1)).mul (a 2)
lemma eH{s t:Fin 12} {z:Fin 3->J}
 (hz:z∈aB.dom s t) :
 aS t (aB.trans s t z)=cq s t z•aS s z:=by
 ext a
 simp only[Pi.smul_apply,smul_eq_mul,aS,cq]
 have p:∀ i:Fin 3,(∑ j:Fin 3,bx t a j*aB.f6 s t j i) =
   (∑ d:Fin 3,(bM s d-bM t d)*ah (aM s i) d)+bx s a i:=fun i=>by
  have h1:(∑ j:Fin 3,bx t a j*aB.f6 s t j i) =
   ∑ d:Fin 3,(c4 a d-bM t d)*ah (aM s i) d:=by
   simp only[bx,SmoothCompleteFan.f6,aB]
   calc
    ∑ j:Fin 3,(∑ d:Fin 3,(c4 a d-bM t d)*ah (aM t j) d) *(∑ e:Fin 3,bC t j e*ah (aM s i) e)
    = ∑ d:Fin 3,∑ e:Fin 3,(c4 a d-bM t d)*ah (aM s i) e *
       (∑ j:Fin 3,ah (aM t j) d*bC t j e):=by
       simp_rw [ko,kO];rw[jU];refine iu rfl fun d _ => ?_
       rw[jU];refine iu rfl fun e _ => ?_
       exact iu rfl fun j _=>by ring
    _=∑ d:Fin 3,(c4 a d-bM t d)*ah (aM s i) d:=by
       have n:=aB.gH t;simp only[aB] at n;simp[n]
  rw[h1,bx,←jh];exact iu rfl fun d _=>by ring
 have k:∀(u:Fin 12) (j:Fin 3),((bx u a j).toNat:ℤ)=bx u a j :=fun u j=>jq (fg u a j)
 have m:∀ j:Fin 3,(aB.trans s t z j)^(bx t a j).toNat =
   ∏ i:Fin 3,(z i)^(bx t a j*aB.f6 s t j i):=fun j=>by
  rw[←zpow_natCast,k t j];simp only[SmoothCompleteFan.trans,jD,mul_zpow];simp only[←zpow_mul,jp _ (bx t a j)]
 simp_rw [m];rw[kx,←kn]
 refine jc rfl fun i _ => ?_
 by_cases g:z i=0
 · obtain⟨b,f⟩:=hz i g
   have o:=cD (s:=s) (t:=t) f
   have l:∀ j:Fin 3,aB.f6 s t j i=if j=b then 1 else 0 :=
    SmoothCompleteFan.f7 (F:=aB) f
   change(∏ j:Fin 3,z i^(bx t a j*aB.f6 s t j i)) =
    z i^(∑ d,(bM s d-bM t d)*ah (aM s i) d)*z i^(bx s a i).toNat
   rw[o,zpow_zero,jm,←zpow_natCast,k s i]
   have c:bx t a b=bx s a i:=by
    have:=p i;rw[o,lF] at this;rw[←this];simp[l]
   rw[←c]
   calc
    ∏ j:Fin 3,z i^(bx t a j*aB.f6 s t j i)
    = ∏ j:Fin 3,if j=b then z i^bx t a b else 1 :=
       jc rfl fun j _=>by rw[l j];split_ifs with h<;>simp[h]
    _=z i^bx t a b:=by simp
 · change(∏ j:Fin 3,z i^(bx t a j*aB.f6 s t j i)) =
    z i^(∑ d,(bM s d-bM t d)*ah (aM s i) d)*z i^(bx s a i).toNat
   rw[←zpow_natCast,k s i,←zpow_add₀ g,←p i,jD,ip,zpow_add₀ g,zpow_add₀ g]
lemma dO{s t:Fin 12} {z:Fin 3->J}
 (hz:z∈aB.dom s t) :
 (cR (aS t) (aB.trans s t z)).compContinuousLinearMap
  ((fderiv J (aB.trans s t) z).restrictScalars Q) =
  cR (aS s) z:=by
 ext v
 have b:=aB.gN s t
 have m:ij J (aB.trans s t) z :=((aB.gL s t).differentiableOn (by simp)).differentiableAt
   (b.mem_nhds hz)
 have k:ij J (cq s t) z :=(dc s t).differentiableAt (b.mem_nhds hz);have n:ij J (aS s) z :=(bX s).differentiable (by simp) z
 have j:ij J (aS t) (aB.trans s t z) :=(bX t).differentiable (by simp) _
 have c:=j.hasFDerivAt.comp z m.hasFDerivAt;have e:=k.hasFDerivAt.smul n.hasFDerivAt
 have l:(aS t∘aB.trans s t) =ᶠ[𝓝 z]
  fun w=>cq s t w•aS s w :=
  iT (b.mem_nhds hz) fun w hw=>eH hw
 have d:=(c.congr_of_eventuallyEq l.symm).unique e
 have f:∀ u:Fin 3->J,fderiv J (aS t) (aB.trans s t z)
   (fderiv J (aB.trans s t) z u) =
  (fderiv J (cq s t) z u)•aS s z +cq s t z•fderiv J (aS s) z u:=fun u=>by
  have:=iZ (fun L=>L u) d
  simpa[add_comm] using this
 have g:∀(i:(fC 3) [⋀^Fin 2]→L[Q] Q) (h:Fin 2->Fin 3->J),
  i h=i ![h 0,h 1]:=fun i h=>by
  congr 1;ext a;fin_cases a<;>rfl
 rw[g,g]
 change bb (aS t (aB.trans s t z))
  ![fderiv J (aS t) _ (fderiv J (aB.trans s t) z (v 0)),fderiv J (aS t) _ (fderiv J (aB.trans s t) z (v 1))] =
  bb (aS s z) ![fderiv J (aS s) z (v 0),fderiv J (aS s) z (v 1)]
 rw[eH hz,f (v 0),f (v 1)];exact fe (cp s z) (fM hz) _ _ _ _
def cC(x:a8) :
 TangentSpace (zC 3) x [⋀^Fin 2]→L[Q] Q :=
 let a:Fin 12:=(Classical.choose (iy x)).1
 cR (aS a) (aB.chart a x)
lemma cX(s:Fin 12) (z:Fin 3->J) :
 localTwoForm 3 cC (aB.chart s) z=cR (aS s) z:=by
 unfold localTwoForm cC
 set x:a8:=(aB.chart s).symm z;set a:Fin 12:=(Classical.choose (iy x)).1;have c:x∈(aB.chart a).source:=mem_chart_source (fC 3) x
 have b:z∈aB.dom s a:=by
  rw[←aB.chart_preimage_source];exact c
 have d:aB.chart a x=aB.trans s a z :=aB.chart_mkChart_trans b
 have f:mfderiv (zC 3) (zC 3) (aB.chart s).symm z =
  fderiv J (aB.trans s a) z:=by
  have h:il (zC 3) (zC 3)
   (aB.chart s).symm z :=
   (aB.f8 s).mdifferentiable (by simp) z
  have g:chartAt (fC 3) x=aB.chart a:=rfl
  have i:(chartAt (fC 3) x∘(aB.chart s).symm) =ᶠ[𝓝 z]
   aB.trans s a :=
   iT ((aB.gN s a).mem_nhds b) fun w hw=>by
    rw[comp_apply,g];exact aB.chart_mkChart_trans hw
  simp only[mfderiv,h,↓reduceIte,writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,modelWithCornersSelf_coe,range_id,fderivWithin_univ,id_eq]
  have e:(extChartAt (zC 3) x∘(aB.chart s).symm) =ᶠ[𝓝 z]
   aB.trans s a:=i
  exact e.fderiv_eq
 dsimp only;rw[d,f];exact dO b
lemma dh:IsKahlerManifold 3 a8:=by
 refine⟨cC,{smooth := ?_,closed := ?_,j_invariant := ?_,pos := ?_}⟩
 · rintro _ ⟨s,rfl⟩
   have n:=bX s;have f:ContDiff Q ∞ (aS s):=n.restrict_scalars Q
   have heq:localTwoForm 3 cC (aB.chart s)=fun z =>
    (bb (aS s z)).compContinuousLinearMap (fderiv Q (aS s) z):=by
    ext z v;rw[cX s z];have : (fderiv J (aS s) z).restrictScalars Q=fderiv Q (aS s) z :=((n.differentiable (by simp) z).hasFDerivAt.restrictScalars Q).fderiv.symm
    simp[cR,this]
   rw[heq]
   exact cf jR (cl 31) f.contDiffOn
    fun z _=>cp s z
 · rintro _ ⟨s,rfl⟩ z _ u v w
   have heq:localTwoForm 3 cC (aB.chart s) =
    fun y=>(bb (aS s y)).compContinuousLinearMap (fderiv Q (aS s) y):=by
    ext y a;rw[cX s y];have : (fderiv J (aS s) y).restrictScalars Q=fderiv Q (aS s) y :=(((bX s).differentiable (by simp) y).hasFDerivAt.restrictScalars Q).fderiv.symm
    simp[cR,this]
   rw[heq]
   exact cY jR isOpen_ne
    ((cl 31).of_le (WithTop.coe_le_coe.mpr le_top))
    (((bX s).restrict_scalars Q).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
    (fun y _=>cp s y)
    (fun y hy A B C=>fY hy A B C) (mem_univ z) u v w
 · intro x u v
   unfold cC cR
   set b:Fin 12:=(Classical.choose (iy x)).1;set z:=aB.chart b x;set L:(fC 3) →L[J] (fC 31):=fderiv J (aS b) z;have m:L (I•u)=I•L u:=L.map_smul I u;have g:L (I•v)=I•L v:=L.map_smul I v;change bb (aS b z) ![L (I•u),L (I•v)]=bb (aS b z) ![L u,L v];rw[m,g];exact eh _ _ _
 · intro x u hu
   unfold cC cR
   set b:Fin 12:=(Classical.choose (iy x)).1;set z:=aB.chart b x;set L:(fC 3) →L[J] (fC 31):=fderiv J (aS b) z;have c:ij J (aS b) z :=(bX b).differentiable (by simp) z
   have l:L u (dr b)=0:=by
    let pr:(fC 31) →L[J] J :=ContinuousLinearMap.proj (R:=J) (φ:=fun _:Fin 31=>J) (dr b);have hc:HasFDerivAt (pr∘aS b) (pr.comp L) z :=pr.hasFDerivAt.comp z c.hasFDerivAt
    have d:HasFDerivAt (pr∘aS b) (0:(fC 3) →L[J] J) z:=by
     have e:pr∘aS b=fun _:Fin 3->J=>(1:J):=funext (dp b);rw[e];exact i1 (1:J) z
    exact iZ (fun M=>M u) (hc.unique d)
   obtain⟨k,hk⟩:∃ k:Fin 3,u k≠0:=ne_iff.mp hu
   have i:L u (dq b k)=u k:=by
    let pr:(fC 31) →L[J] J :=ContinuousLinearMap.proj (R:=J) (φ:=fun _:Fin 31=>J) (dq b k);let pk:(fC 3) →L[J] J :=ContinuousLinearMap.proj (R:=J) (φ:=fun _:Fin 3=>J) k;have hc:HasFDerivAt (pr∘aS b) (pr.comp L) z :=pr.hasFDerivAt.comp z c.hasFDerivAt
    have j:HasFDerivAt (pr∘aS b) pk z:=by
     have e:pr∘aS b=pk:=funext (fS b k);rw[e];exact pk.hasFDerivAt (x:=z)
    exact iZ (fun M=>M u) (hc.unique j)
   have h:L (I•u)=I•L u:=L.map_smul I u;change 0<bb (aS b z) ![L u,L (I•u)];rw[h]
   exact ft (aS b z) (L u) (dr b) (dq b k)
    (dp b z) l (by rwa[i])
def aG:Fin 12->Fin 10:=![0,1,2,3,4,4,5,5,6,7,8,9]
def aR(s:Fin 12) (j i:Fin 3):ℤ :=∑ d:Fin 3,aN (aG s) j d*ah (aM s i) d
lemma fb{q:Fin 8} (hq:q≠7) :
 ah q=bY ⟨q.val,by omega⟩:=by
 ext d;fin_cases q<;>first | exact absurd rfl hq | (fin_cases d<;>rfl)
lemma ff(d:Fin 3):ah 7 d=bY 0 d+bY 5 d:=by
 fin_cases d<;>rfl
lemma cK{s:Fin 12} {i:Fin 3} (h:aM s i≠7) :
 ∃ k:Fin 3,(aT (aG s) k).val=(aM s i).val:=by
 fin_cases s<;>fin_cases i <;>
  first | exact absurd rfl h | exact⟨0,rfl⟩ | exact⟨1,rfl⟩ | exact⟨2,rfl⟩
lemma cM{s:Fin 12} {i:Fin 3} (h:aM s i=7) :
 (∃ k:Fin 3,aT (aG s) k=0)/\(∃ k:Fin 3,aT (aG s) k=5):=by
 fin_cases s<;>fin_cases i <;>
  first | exact⟨⟨0,rfl⟩,⟨2,rfl⟩⟩ | exact⟨⟨0,rfl⟩,⟨1,rfl⟩⟩ | (exfalso;simp[aM] at h)
lemma du{s:Fin 12} {i:Fin 3} (h:aM s i≠7) (j:Fin 3) :
 aR s j i=if(aT (aG s) j).val=(aM s i).val then 1 else 0:=by
 obtain⟨k,hk⟩:=cK h
 have b:ah (aM s i)=bY (aT (aG s) k):=by
  rw[fb h];congr 1;exact kp hk.symm
 have c:=aA.go (aG s) j k
 change(∑ d:Fin 3,aN (aG s) j d*bY (aT (aG s) k) d) =
  if j=k then 1 else 0 at c
 unfold aR;rw[b,c]
 by_cases a:j=k
 · subst a;simp[hk]
 · rw[if_neg a,if_neg];intro hv;exact a (aA.gG (aG s) (kp (hv.trans hk.symm)))
lemma ds{s:Fin 12} {i:Fin 3} (h:aM s i=7) (j:Fin 3) :
 aR s j i =
  (if aT (aG s) j=0 then 1 else 0) +
  (if aT (aG s) j=5 then 1 else 0):=by
 obtain⟨⟨b,a⟩,⟨k₅,hk₅⟩⟩:=cM h
 have h0:(∑ d:Fin 3,aN (aG s) j d*bY 0 d)=if j=b then 1 else 0:=by
  rw[←a];exact aA.go (aG s) j b
 have h5:(∑ d:Fin 3,aN (aG s) j d*bY 5 d)=if j=k₅ then 1 else 0:=by
  rw[←hk₅];exact aA.go (aG s) j k₅
 have c:aR s j i =
  (∑ d:Fin 3,aN (aG s) j d*bY 0 d) +
  (∑ d:Fin 3,aN (aG s) j d*bY 5 d):=by
  simp only[aR,h,ff,mul_add,jh]
 rw[c,h0,h5];have g:j=b↔aT (aG s) j=0 :=⟨fun e=>e▸a,fun e=>aA.gG _ (e.trans a.symm)⟩;have f:j=k₅↔aT (aG s) j=5 :=⟨fun e=>e▸hk₅,fun e=>aA.gG _ (e.trans hk₅.symm)⟩;simp[g,f]
lemma bV(s:Fin 12) (j i:Fin 3):0<=aR s j i:=by
 by_cases h7:aM s i=7
 · rw[ds h7];split_ifs<;>omega
 · rw[du h7];split_ifs<;>omega
lemma cr(s:Fin 12) (j i:Fin 3) :
 0<aR s j i ↔(aM s i≠7/\(aT (aG s) j).val=(aM s i).val) ∨
  (aM s i=7/\(aT (aG s) j=0\/aT (aG s) j=5)):=by
 by_cases h7:aM s i=7
 · rw[ds h7]
   split_ifs with h0 h5 h5
   · exact⟨fun _=>Or.inr ⟨h7,Or.inl h0⟩,fun _=>by omega⟩
   · exact⟨fun _=>Or.inr ⟨h7,Or.inl h0⟩,fun _=>by omega⟩
   · exact⟨fun _=>Or.inr ⟨h7,Or.inr h5⟩,fun _=>by omega⟩
   · simp[h7,h0,h5]
 · rw[du h7]
   split_ifs with hv<;>simp[h7,hv]
def aK(s:Fin 12) (z:Fin 3->J):Fin 3->J :=fun j => ∏ i:Fin 3,(z i)^(aR s j i).toNat
lemma eO(s:Fin 12):ContDiff J ∞ (aK s):=by
 rw[kJ];intro j
 have : (fun z:Fin 3->J=>aK s z j)=fun z =>z 0^(aR s j 0).toNat*z 1^(aR s j 1).toNat *
   z 2^(aR s j 2).toNat:=by
  ext z;simp[aK,Fin.prod_univ_three]
 rw[this]
 exact(((ie J J 0).pow _).mul ((ie J J 1).pow _)).mul
  ((ie J J 2).pow _)
lemma eb{s t:Fin 12} {z:Fin 3->J}
 (hz:z∈aB.dom s t) :
 aK s z∈aA.dom (aG s) (aG t) ∧
  aA.trans (aG s) (aG t) (aK s z) =
   aK t (aB.trans s t z):=by
 have w:∀ u j i,((aR u j i).toNat:ℤ)=aR u j i :=fun u j i=>jq (bV u j i)
 have o:∀(u:Fin 12) (q:Fin 10) (k i:Fin 3),(∑ j:Fin 3,aA.f6 (aG u) q k j*aR u j i) =
   ∑ d:Fin 3,aN q k d*ah (aM u i) d:=fun u q k i=>by
  simp only[SmoothCompleteFan.f6,aA,aR]
  calc
   ∑ j:Fin 3,(∑ d:Fin 3,aN q k d*bY (aT (aG u) j) d) *(∑ e:Fin 3,aN (aG u) j e*ah (aM u i) e)
   = ∑ d:Fin 3,∑ e:Fin 3,aN q k d*ah (aM u i) e *
      (∑ j:Fin 3,bY (aT (aG u) j) d*aN (aG u) j e):=by
      simp_rw [ko,kO];rw[jU];refine iu rfl fun d _ => ?_
      rw[jU];refine iu rfl fun e _ => ?_
      exact iu rfl fun j _=>by ring
   _=∑ d:Fin 3,aN q k d*ah (aM u i) d:=by
      have m:=aA.gH (aG u);simp only[aA] at m;simp[m]
 have r:aK s z∈aA.dom (aG s) (aG t):=by
  intro j hj;simp only[aK,lK,jA,true_and] at hj
  obtain⟨i,hi⟩:=hj
  have a:z i=0:=by by_contra B;exact j9 _ B hi
  have g:0<aR s j i:=by
   have R:=bV s j i
   by_contra N;have h0:(aR s j i).toNat=0:=by omega
   rw[h0,pow_zero] at hi;exact one_ne_zero hi
  obtain⟨l,b⟩:=hz i a
  change aM t l=aM s i at b;rcases (cr s j i).mp g with⟨hne7,hval⟩ | ⟨h7,h0 | h5⟩
  · obtain⟨k,hk⟩:=cK (s:=t) (i:=l) (by rwa[b])
    exact⟨k,kp (hk.trans (b▸hval.symm))⟩
  · obtain⟨⟨k,hk⟩,_⟩:=cM (s:=t) (i:=l) (b.trans h7)
    exact⟨k,hk.trans h0.symm⟩
  · obtain⟨_,⟨k,hk⟩⟩:=cM (s:=t) (i:=l) (b.trans h7)
    exact⟨k,hk.trans h5.symm⟩
 refine⟨r,?_⟩
 ext k
 have n:∀ i:Fin 3,(∑ j:Fin 3,aR t k j*aB.f6 s t j i) =
   ∑ d:Fin 3,aN (aG t) k d*ah (aM s i) d:=fun i=>by
  simp only[aR,SmoothCompleteFan.f6,aB]
  calc
   ∑ j:Fin 3,(∑ d:Fin 3,aN (aG t) k d*ah (aM t j) d) *(∑ e:Fin 3,bC t j e*ah (aM s i) e)
   = ∑ d:Fin 3,∑ e:Fin 3,aN (aG t) k d*ah (aM s i) e *
      (∑ j:Fin 3,ah (aM t j) d*bC t j e):=by
      simp_rw [ko,kO];rw[jU];refine iu rfl fun d _ => ?_
      rw[jU];refine iu rfl fun e _ => ?_
      exact iu rfl fun j _=>by ring
   _=∑ d:Fin 3,aN (aG t) k d*ah (aM s i) d:=by
      have m:=aB.gH t;simp only[aB] at m;simp[m]
 have G:aA.trans (aG s) (aG t) (aK s z) k =
  ∏ i:Fin 3,z i^(∑ d,aN (aG t) k d*ah (aM s i) d):=by
  simp only[SmoothCompleteFan.trans,aK]
  have hp:∀ j:Fin 3,(∏ i:Fin 3,z i^(aR s j i).toNat) ^
   aA.f6 (aG s) (aG t) k j =
   ∏ i:Fin 3,(z i^aR s j i) ^
    aA.f6 (aG s) (aG t) k j:=fun j=>by
   simp only[jD,mul_zpow,←zpow_natCast,w]
  simp_rw [hp];rw[kx]
  refine jc rfl fun i _ => ?_
  by_cases a:z i=0
  · obtain⟨l,b⟩:=hz i a
    have c:∀ j:Fin 3,0<aR s j i ->
     0<=aA.f6 (aG s) (aG t) k j:=fun j O=>by
     have H:aK s z j=0:=k6 (jA i) (by
      have B:(aR s j i).toNat≠0:=by have:=w s j i;omega
      rw[a,zero_pow B])
     obtain⟨M,C⟩:=r j H
     rw[SmoothCompleteFan.f7 (F:=aA) C k]
     split_ifs<;>omega
    have v:=SmoothCompleteFan.f7 (F:=aB) b
    have heq_j':(∑ j:Fin 3,aA.f6 (aG s) (aG t) k j*aR s j i) =
     aR t k l:=by
     rw[o,←n i];simp[v]
    rw[←o,heq_j']
    by_cases L:0<aR t k l
    · obtain⟨j,_,y⟩:∃ j∈Finset.univ,
       0<aA.f6 (aG s) (aG t) k j*aR s j i:=by
       by_contra p;push Not at p
       have:=Finset.sum_nonpos p;omega
      have K:0<aR s j i:=by
       have:=bV s j i
       by_contra h0;have : aR s j i=0:=by omega
       rw[this,lR] at y;omega
      have P:0<aA.f6 (aG s) (aG t) k j:=by
       have:=c j K;nlinarith
      rw[a,zero_zpow _ (by omega)]
      exact k6 (jA j)
       (by rw[zero_zpow _ (by omega),zero_zpow _ (by omega)])
    · have h0:aR t k l=0:=by have:=bV t k l;omega
      rw[h0,zpow_zero]
      have A:∀ j:Fin 3,
       aA.f6 (aG s) (aG t) k j*aR s j i=0:=by
       have x:=heq_j'.trans h0;intro j
       exact(lq fun f _=>by
        by_cases D:0<aR s f i
        · exact jH (c f D) D.le
        · have : aR s f i=0:=by have:=bV s f i;omega
          simp[this]).mp x j (jA j)
      refine lA fun j _ => ?_
      rcases mul_eq_zero.mp (A j) with h1 | h2
      · simp[h1]
      · simp[h2]
  · calc
     ∏ j:Fin 3,(z i^aR s j i) ^
      aA.f6 (aG s) (aG t) k j
     = ∏ j:Fin 3,z i ^
        (aA.f6 (aG s) (aG t) k j*aR s j i) :=
        jc rfl fun j _=>by rw[←zpow_mul,jp]
     _=z i^(∑ j:Fin 3,
        aA.f6 (aG s) (aG t) k j*aR s j i):=by
        rw[jD,ip,zpow_add₀ a,zpow_add₀ a]
     _=z i^(∑ d,aN (aG t) k d*ah (aM s i) d):=by rw[o]
 have E:aK t (aB.trans s t z) k =
  ∏ i:Fin 3,z i^(∑ d,aN (aG t) k d*ah (aM s i) d):=by
  simp only[aK,SmoothCompleteFan.trans]
  have hp:∀ j:Fin 3,(∏ i:Fin 3,z i^aB.f6 s t j i)^(aR t k j).toNat =
    ∏ i:Fin 3,(z i^aB.f6 s t j i)^aR t k j:=fun j=>by
   rw[←zpow_natCast,w t k j];simp[Fin.prod_univ_three,mul_zpow]
  simp_rw [hp];rw[kx]
  refine jc rfl fun i _ => ?_
  by_cases a:z i=0
  · obtain⟨l,b⟩:=hz i a
    have v:=SmoothCompleteFan.f7 (F:=aB) b;rw[←n i];simp only[v]
    calc
     ∏ j:Fin 3,(z i^if j=l then(1:ℤ) else 0)^aR t k j
     = ∏ j:Fin 3,if j=l then z i^aR t k l else 1 :=
        jc rfl fun j _=>by split_ifs with h<;>simp[h]
     _=_:=by simp
  · calc
     ∏ j:Fin 3,(z i^aB.f6 s t j i)^aR t k j
     = ∏ j:Fin 3,z i^(aR t k j*aB.f6 s t j i) :=jc rfl fun j _=>by rw[←zpow_mul,jp]
     _=z i^(∑ j,aR t k j*aB.f6 s t j i):=by
        rw[jD,ip,zpow_add₀ a,zpow_add₀ a]
     _=_:=by rw[n]
 rw[G,E]
def cd:a8->aU :=Quotient.lift (fun p:Fin 12×(fC 3)=>aA.f5 (aG p.1)
  (aK p.1 p.2)) fun _ _ a =>aA.f9.mpr (eb a.1 |> fun⟨hd,he⟩=>⟨hd,by
    rw[he,a.2]⟩)
lemma as(s:Fin 12) (z:Fin 3->J) :
 cd (aB.f5 s z)=aA.f5 (aG s) (aK s z) :=
 rfl
lemma fA :
 ContMDiff (zC 3) (zC 3) ∞ cd:=by
 intro x
 obtain⟨⟨s,z⟩,rfl⟩:=iy x
 have heq:∀ y∈(aB.chart s).source,cd y=aA.f5 (aG s)
   (aK s (aB.chart s y)):=by
  rintro _ ⟨w,rfl⟩
  rw[aB.gC,as]
 have a:ContMDiffOn (zC 3) (zC 3) ∞
  (fun y=>aA.f5 (aG s)
   (aK s (aB.chart s y)))
  (aB.chart s).source :=
  (aA.f8 (aG s)).comp_contMDiffOn
   ((eO s).contMDiff.comp_contMDiffOn
    (aB.gF s))
 exact(a.congr heq).contMDiffAt
  ((aB.chart s).open_source.mem_nhds ⟨z,rfl⟩)
def cH:Set a8 :=(aB.f5 4 '' {z | z 2=0}) ∪
 (aB.f5 5 '' {z | z 2=0}) ∪
 (aB.f5 6 '' {z | z 1=0}) ∪
 (aB.f5 7 '' {z | z 0=0})
def bP:Set aU :=(aA.f5 4 '' {u | u 0=0/\u 2=0}) ∪
 (aA.f5 5 '' {u | u 0=0/\u 1=0})
lemma al(s:Fin 12) (z:Fin 3->J) :
 aB.f5 s z∈cH ↔∃ i:Fin 3,aM s i=7/\z i=0:=by
 constructor
 · have a:∀(t:Fin 12) (j:Fin 3) (w:Fin 3->J),aM t j=7->w j=0 ->aB.f5 s z=aB.f5 t w ->
    ∃ i:Fin 3,aM s i=7/\z i=0:=by
    intro t j w g d heq
    obtain⟨c,f⟩:=aB.f9.mp heq
    obtain⟨i,b,e⟩:=(aB.gB c j).mp (f▸d)
    exact⟨i,e.symm.trans g,b⟩
   rintro (((⟨w,hw,h⟩ | ⟨w,hw,h⟩) | ⟨w,hw,h⟩) | ⟨w,hw,h⟩)
   · exact a 4 2 w rfl hw h.symm
   · exact a 5 2 w rfl hw h.symm
   · exact a 6 1 w rfl hw h.symm
   · exact a 7 0 w rfl hw h.symm
 · rintro ⟨i,hi7,b⟩
   fin_cases s<;>fin_cases i <;>
    first
    | exact Or.inl (Or.inl (Or.inl ⟨z,b,rfl⟩))
    | exact Or.inl (Or.inl (Or.inr ⟨z,b,rfl⟩))
    | exact Or.inl (Or.inr ⟨z,b,rfl⟩)
    | exact Or.inr ⟨z,b,rfl⟩
    | (exfalso;simp[aM] at hi7)
lemma ao(s:Fin 10) (u:Fin 3->J) :
 aA.f5 s u∈bP ↔(∃ i:Fin 3,aT s i=0/\u i=0) ∧
  (∃ j:Fin 3,aT s j=5/\u j=0):=by
 constructor
 · have c:∀(t:Fin 10) (a b:Fin 3) (w:Fin 3->J),aT t a=0->aT t b=5->w a=0->w b=0 ->aA.f5 s u=aA.f5 t w ->
    (∃ i,aT s i=0/\u i=0)/\(∃ j,aT s j=5/\u j=0):=by
    intro t a b w ha hb n k heq
    obtain⟨f,g⟩:=aA.f9.mp heq
    obtain⟨i,d,m⟩:=(aA.gB f a).mp (g▸n)
    obtain⟨j,e,l⟩:=(aA.gB f b).mp (g▸k)
    exact⟨⟨i,m.symm.trans ha,d⟩,⟨j,l.symm.trans hb,e⟩⟩
   rintro (⟨w,⟨hw0,hw2⟩,h⟩ | ⟨w,⟨hw0,hw1⟩,h⟩)
   · exact c 4 0 2 w rfl rfl hw0 hw2 h.symm
   · exact c 5 0 1 w rfl rfl hw0 hw1 h.symm
 · rintro ⟨⟨i,hi0,d⟩,⟨j,hj5,e⟩⟩
   fin_cases s<;>fin_cases i<;>fin_cases j <;>
    first
    | exact Or.inl ⟨u,⟨d,e⟩,rfl⟩
    | exact Or.inr ⟨u,⟨d,e⟩,rfl⟩
    | (exfalso;simp[aT] at hi0 hj5)
lemma dU:IsClosedAnalyticSubset 3 cH:=by
 refine⟨?_,?_⟩
 · rw[←isOpen_compl_iff,isOpen_iff_mem_nhds];intro x hx
   obtain⟨⟨s,z⟩,rfl⟩:=iy x
   let V:Set (fC 3) := ⋂ i:Fin 3,{w | aM s i=7->w i≠0}
   have g:IsOpen V:=isOpen_iInter_of_finite fun i=>by
    by_cases h:aM s i=7
    · have : {w:Fin 3->J | aM s i=7->w i≠0}={w | w i≠0}:=by ext w;simp[h]
      rw[this];exact isOpen_ne.preimage (jb i)
    · have : {w:Fin 3->J | aM s i=7->w i≠0}=Set.univ:=by ext w;simp[h]
      rw[this];exact jR
   have e:z∈V:=mem_iInter.mpr fun i hi f =>hx ((al s z).mpr ⟨i,hi,f⟩)
   refine mem_of_superset
    (((aB.gA s).isOpenMap V g).mem_nhds ⟨z,e,rfl⟩) ?_
   rintro _ ⟨w,hwV,rfl⟩ hmem
   obtain⟨i,hi,c⟩:=(al s w).mp hmem
   exact mem_iInter.mp hwV i hi c
 · intro x hx
   obtain⟨⟨s,z⟩,rfl⟩:=iy x
   obtain⟨a,b,_⟩:=(al s z).mp hx
   refine⟨(aB.chart s).source,1,fun _ y=>aB.chart s y a,(aB.chart s).open_source,⟨z,rfl⟩,fun _=>(ie J J a).contMDiff.comp_contMDiffOn
     (aB.gF s),?_⟩
   ext y;constructor
   · rintro ⟨⟨w,rfl⟩,hy⟩
     refine⟨⟨w,rfl⟩,fun _ => ?_⟩
     dsimp only;rw[aB.gC]
     obtain⟨i,hi,c⟩:=(al s w).mp hy
     have : i=a:=aB.gG s (hi.trans b.symm);exact this▸c
   · rintro ⟨⟨w,rfl⟩,hg⟩
     have d:=hg 0;dsimp only at d;rw[aB.gC] at d
     exact⟨⟨w,rfl⟩,(al s w).mpr ⟨a,b,d⟩⟩
lemma dB:IsClosedAnalyticSubset 3 bP:=by
 refine⟨?_,?_⟩
 · rw[←isOpen_compl_iff,isOpen_iff_mem_nhds];intro x hx
   obtain⟨⟨s,u⟩,rfl⟩:=iy x
   let Fset:Set (fC 3) :=(⋃ i:Fin 3,{w | aT s i=0/\w i=0}) ∩
    (⋃ j:Fin 3,{w | aT s j=5/\w j=0})
   have g:IsClosed Fset:=by
    refine(isClosed_iUnion_of_finite fun i => ?_).inter (isClosed_iUnion_of_finite fun j => ?_)
    · by_cases h:aT s i=0
      · simp only[h,true_and];exact lV (jb i) ix
      · simp[h]
    · by_cases h:aT s j=5
      · simp only[h,true_and];exact lV (jb j) ix
      · simp[h]
   have f:u∈Fsetᶜ :=fun⟨h1,h2⟩=>hx ((ao s u).mpr
    ⟨by simpa using h1,by simpa using h2⟩)
   refine mem_of_superset
    (((aA.gA s).isOpenMap Fsetᶜ g.isOpen_compl).mem_nhds
     ⟨u,f,rfl⟩) ?_
   rintro _ ⟨w,hwV,rfl⟩ hmem
   obtain⟨h1,h2⟩:=(ao s w).mp hmem
   exact hwV ⟨by simpa using h1,by simpa using h2⟩
 · intro x hx
   obtain⟨⟨s,u⟩,rfl⟩:=iy x
   obtain⟨⟨b,c,_⟩,⟨j₀,hj₀,_⟩⟩:=(ao s u).mp hx
   let d:Fin 2->Fin 3:=![b,j₀]
   refine⟨(aA.chart s).source,2,fun a y=>aA.chart s y (d a),(aA.chart s).open_source,⟨u,rfl⟩,fun a=>(ie J J (d a)).contMDiff.comp_contMDiffOn
     (aA.gF s),?_⟩
   ext y;constructor
   · rintro ⟨⟨w,rfl⟩,hy⟩
     obtain⟨⟨i,hi,l⟩,⟨j,hj,hwj⟩⟩:=(ao s w).mp hy
     have e:i=b:=aA.gG s (hi.trans c.symm);have k:j=j₀:=aA.gG s (hj.trans hj₀.symm)
     refine⟨⟨w,rfl⟩,fun a => ?_⟩
     dsimp only;rw[aA.gC]
     fin_cases a
     · change w b=0;rwa[←e]
     · change w j₀=0;rwa[←k]
   · rintro ⟨⟨w,rfl⟩,hg⟩
     have h0:=hg 0;have h1:=hg 1;dsimp only at h0 h1;rw[aA.gC] at h0 h1
     exact⟨⟨w,rfl⟩,(ao s w).mpr ⟨⟨b,c,h0⟩,⟨j₀,hj₀,h1⟩⟩⟩
lemma b6 :
 (∀ z,aK 0 z=z)/\(∀ z,aK 1 z=z) ∧
 (∀ z,aK 2 z=z)/\(∀ z,aK 3 z=z) ∧
 (∀ z,aK 4 z=![z 0*z 2,z 1,z 2]) ∧
 (∀ z,aK 5 z=![z 2,z 0,z 1*z 2]) ∧
 (∀ z,aK 6 z=![z 0*z 1,z 1,z 2]) ∧
 (∀ z,aK 7 z=![z 0,z 0*z 1,z 2]) ∧
 (∀ z,aK 8 z=z)/\(∀ z,aK 9 z=z) ∧
 (∀ z,aK 10 z=z)/\(∀ z,aK 11 z=z):=by
 have b:∀(s:Fin 12) (z:Fin 3->J) (j:Fin 3),aK s z j =
   z 0^(aR s j 0).toNat*z 1^(aR s j 1).toNat *z 2^(aR s j 2).toNat:=fun s z j=>by
  simp[aK,Fin.prod_univ_three]
 have a:∀(s:Fin 12) (j i:Fin 3),(aR s j i).toNat =
  (aN (aG s) j 0*ah (aM s i) 0 +aN (aG s) j 1*ah (aM s i) 1 +aN (aG s) j 2*ah (aM s i) 2).toNat:=fun s j i=>by
  unfold aR;rw[ip]
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
  (intro z;ext j;rw[b];fin_cases j <;>
   simp[a,aN,aG,ah,aM])
lemma dj:Set.MapsTo cd cHᶜ bPᶜ :=by
 intro y hy b
 obtain⟨⟨s,z⟩,rfl⟩:=iy y
 change cd (aB.f5 s z)∈bP at b;rw[as,ao] at b;have a:∀ i:Fin 3,aM s i=7->z i≠0:=fun i hi e =>hy ((al s z).mpr ⟨i,hi,e⟩)
 obtain⟨_,_,_,_,e4,e5,e6,e7,_,_,_,_⟩:=b6
 rcases b with⟨⟨i,hi0,hui⟩,⟨j,hj5,huj⟩⟩
 fin_cases s
 · fin_cases j<;>simp[aT,aG] at hj5
 · fin_cases i<;>simp[aT,aG] at hi0
 · fin_cases i<;>simp[aT,aG] at hi0
 · fin_cases i<;>simp[aT,aG] at hi0
 · have c:j=2:=by fin_cases j<;>first | rfl | (exfalso;simp[aT,aG] at hj5)
   subst c;change aK 4 z 2=0 at huj;rw[e4] at huj;exact a 2 rfl huj
 · have d:i=0:=by fin_cases i<;>first | rfl | (exfalso;simp[aT,aG] at hi0)
   subst d;change aK 5 z 0=0 at hui;rw[e5] at hui;exact a 2 rfl hui
 · have c:j=1:=by fin_cases j<;>first | rfl | (exfalso;simp[aT,aG] at hj5)
   subst c;change aK 6 z 1=0 at huj;rw[e6] at huj;exact a 1 rfl huj
 · have d:i=0:=by fin_cases i<;>first | rfl | (exfalso;simp[aT,aG] at hi0)
   subst d;change aK 7 z 0=0 at hui;rw[e7] at hui;exact a 0 rfl hui
 · fin_cases i<;>simp[aT,aG] at hi0
 · fin_cases i<;>simp[aT,aG] at hi0
 · fin_cases j<;>simp[aT,aG] at hj5
 · fin_cases i<;>simp[aT,aG] at hi0
def bf(s:Fin 12) (u:Fin 3->J):Fin 3->J :=
 match s with
 | 4=>![u 0/u 2,u 1,u 2]
 | 5=>![u 1,u 2/u 0,u 0]
 | 6=>![u 0/u 1,u 1,u 2]
 | 7=>![u 0,u 1/u 0,u 2]
 | _=>u
def c9(s:Fin 12):Set (fC 3) :=
 match s with
 | 4=>{u | u 2≠0}
 | 5=>{u | u 0≠0}
 | 6=>{u | u 1≠0}
 | 7=>{u | u 0≠0}
 | _=>Set.univ
lemma cT(s:Fin 12) {u:Fin 3->J} (hu:u∈c9 s) :
 aB.f5 s (bf s u)∈cHᶜ ∧
  cd (aB.f5 s (bf s u)) =
   aA.f5 (aG s) u:=by
 obtain⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11⟩:=b6
 have hd:aK s (bf s u)=u:=by
  fin_cases s
  · exact e0 u
  · exact e1 u
  · exact e2 u
  · exact e3 u
  · change aK 4 (bf 4 u)=u;rw[e4];ext j;fin_cases j<;>simp[bf,div_mul_cancel₀ _ (show u 2≠0 from hu)]
  · change aK 5 (bf 5 u)=u;rw[e5];ext j;fin_cases j<;>simp[bf,div_mul_cancel₀ _ (show u 0≠0 from hu)]
  · change aK 6 (bf 6 u)=u;rw[e6];ext j;fin_cases j<;>simp[bf,div_mul_cancel₀ _ (show u 1≠0 from hu)]
  · change aK 7 (bf 7 u)=u;rw[e7];ext j;fin_cases j<;>simp[bf,mul_div_cancel₀ _ (show u 0≠0 from hu)]
  · exact e8 u
  · exact e9 u
  · exact e10 u
  · exact e11 u
 refine⟨?_,by rw[as,hd]⟩
 intro a;rcases (al s _).mp a with⟨i,hi7,h0⟩
 fin_cases s<;>fin_cases i <;>
  first
  | (simp only[c9,bf] at hu h0;exact hu h0)
  | (exfalso;simp[aM] at hi7)
lemma er:Function.Surjective cd:=by
 intro x
 obtain⟨⟨q,u⟩,rfl⟩:=iy x
 obtain⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11⟩:=b6
 fin_cases q
 · exact⟨aB.f5 0 u,by rw[as,e0];rfl⟩
 · exact⟨aB.f5 1 u,by rw[as,e1];rfl⟩
 · exact⟨aB.f5 2 u,by rw[as,e2];rfl⟩
 · exact⟨aB.f5 3 u,by rw[as,e3];rfl⟩
 · by_cases b:u 2=0
   · refine⟨aB.f5 5 ![u 1,0,u 0],?_⟩
     rw[as,e5];change aA.f5 4 _=_;congr 1;ext j;fin_cases j<;>simp[b]
   · exact⟨_,(cT 4 b).2⟩
 · by_cases a:u 1=0
   · refine⟨aB.f5 7 ![u 0,0,u 2],?_⟩
     rw[as,e7];change aA.f5 5 _=_;congr 1;ext j;fin_cases j<;>simp[a]
   · exact⟨_,(cT 6 a).2⟩
 · exact⟨aB.f5 8 u,by rw[as,e8];rfl⟩
 · exact⟨aB.f5 9 u,by rw[as,e9];rfl⟩
 · exact⟨aB.f5 10 u,by rw[as,e10];rfl⟩
 · exact⟨aB.f5 11 u,by rw[as,e11];rfl⟩
lemma fi:Set.InjOn cd cHᶜ :=by
 intro E n A y heq
 obtain⟨⟨e,f⟩,rfl⟩:=iy E
 obtain⟨⟨d,b⟩,rfl⟩:=iy A
 have K:∀ i,aM e i=7->f i≠0:=fun i hi h0 =>n ((al e f).mpr ⟨i,hi,h0⟩);have H:∀ i,aM d i=7->b i≠0:=fun i hi h0 =>y ((al d b).mpr ⟨i,hi,h0⟩)
 change cd (aB.f5 e f) =
  cd (aB.f5 d b) at heq
 rw[as,as,aA.f9] at heq
 obtain⟨r,C⟩:=heq
 have l:f∈aB.dom e d:=by
  intro i z;have v:aM e i≠7:=fun h7=>K i h7 z
  obtain⟨j,o⟩:=cK v
  have F:0<aR e j i:=(cr e j i).mpr (Or.inl ⟨v,o⟩)
  have u:aK e f j=0:=k6 (jA i) (by
   have : (aR e j i).toNat≠0:=by
    have:=jq (bV e j i);omega
   rw[z,zero_pow this])
  obtain⟨k,hk⟩:=r j u
  have t:aK d b k=0:=C ▸
   (aA.gB r k).mpr ⟨j,u,hk⟩
  simp only[aK,lK,jA,true_and] at t
  obtain⟨g,m⟩:=t
  have D:b g=0:=by by_contra h;exact j9 _ h m
  have hne7':aM d g≠7:=fun h7=>H g h7 D
  have w:0<aR d k g:=by
   have:=bV d k g
   by_contra L;have h0:(aR d k g).toNat=0:=by omega
   rw[h0,pow_zero] at m;exact one_ne_zero m
  rcases (cr d k g).mp w with⟨_,hval2⟩ | ⟨h7,_⟩
  · have x:(aT (aG d) k).val=(aT (aG e) j).val :=iZ Fin.val hk
    exact⟨g,kp (hval2.symm.trans (x.trans o))⟩
  · exact absurd h7 hne7'
 set c:=aB.trans e d f;have q:aB.f5 e f=aB.f5 d c :=aB.f9.mpr ⟨l,rfl⟩;change aB.f5 e f=aB.f5 d b;rw[q];congr 1
 have G:aK d c=aK d b:=by
  rw[←(eb l).2,C]
 have B:∀ i,aM d i=7->c i≠0:=fun i hi h0 =>n (by
   change aB.f5 e f∈cH;rw[q]
   exact(al d c).mpr ⟨i,hi,h0⟩)
 obtain⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11⟩:=b6
 have p:∀ s:Fin 12,aK s c=aK s b ->
  (∀ i,aM s i=7->c i≠0)->c=b:=by
  intro s hs hn
  fin_cases s
  · simpa[e0] using hs
  · simpa[e1] using hs
  · simpa[e2] using hs
  · simpa[e3] using hs
  · change aK 4 c=aK 4 b at hs;rw[e4,e4] at hs;have h0:c 0*c 2=b 0*b 2:=congrFun hs 0;have h2:c 2=b 2:=congrFun hs 2;ext a;fin_cases a
    · exact mul_right_cancel₀ (hn 2 rfl) (h0.trans (by rw[h2];rfl))
    · exact congrFun hs 1
    · exact h2
  · change aK 5 c=aK 5 b at hs;rw[e5,e5] at hs;have h0:c 2=b 2:=congrFun hs 0;have h2:c 1*c 2=b 1*b 2:=congrFun hs 2;ext a;fin_cases a
    · exact congrFun hs 1
    · exact mul_right_cancel₀ (hn 2 rfl) (h2.trans (by rw[h0];rfl))
    · exact h0
  · change aK 6 c=aK 6 b at hs;rw[e6,e6] at hs;have h0:c 0*c 1=b 0*b 1:=congrFun hs 0;have h1:c 1=b 1:=congrFun hs 1;ext a;fin_cases a
    · exact mul_right_cancel₀ (hn 1 rfl) (h0.trans (by rw[h1];rfl))
    · exact h1
    · exact congrFun hs 2
  · change aK 7 c=aK 7 b at hs;rw[e7,e7] at hs;have h0:c 0=b 0:=congrFun hs 0;have h1:c 0*c 1=b 0*b 1:=congrFun hs 1;ext a;fin_cases a
    · exact h0
    · exact mul_left_cancel₀ (hn 0 rfl) (h1.trans (by rw[h0];rfl))
    · exact congrFun hs 2
  · simpa[e8] using hs
  · simpa[e9] using hs
  · simpa[e10] using hs
  · simpa[e11] using hs
 exact p d G B
lemma eJ:IsBimeromorphicModification 3 cd:=by
 have z:∀ x∈bPᶜ,∃ y∈cHᶜ,cd y=x:=by
  intro x hx
  obtain⟨⟨q,u⟩,rfl⟩:=iy x
  have c:¬((∃ i,aT q i=0/\u i=0)/\(∃ j,aT q j=5/\u j=0)) :=fun h=>hx ((ao q u).mpr h)
  have k:∃ s:Fin 12,aG s=q/\u∈c9 s:=by
   fin_cases q
   · exact⟨0,rfl,trivial⟩
   · exact⟨1,rfl,trivial⟩
   · exact⟨2,rfl,trivial⟩
   · exact⟨3,rfl,trivial⟩
   · by_cases l:u 2=0
     · exact⟨5,rfl,fun h0=>c ⟨⟨0,rfl,h0⟩,⟨2,rfl,l⟩⟩⟩
     · exact⟨4,rfl,l⟩
   · by_cases o:u 1=0
     · exact⟨7,rfl,fun h0=>c ⟨⟨0,rfl,h0⟩,⟨1,rfl,o⟩⟩⟩
     · exact⟨6,rfl,o⟩
   · exact⟨8,rfl,trivial⟩
   · exact⟨9,rfl,trivial⟩
   · exact⟨10,rfl,trivial⟩
   · exact⟨11,rfl,trivial⟩
  obtain⟨s,rfl,v⟩:=k
  exact⟨_,(cT s v).1,(cT s v).2⟩
 let g:aU->a8:=fun x =>open Classical in
  if hx:x∈bPᶜ then Classical.choose (z x hx)
  else aB.f5 0 0
 have e:∀ x∈bPᶜ,g x∈cHᶜ :=fun x hx=>by
  simp only[g,dif_pos hx];exact(Classical.choose_spec (z x hx)).1
 have b:∀ x∈bPᶜ,cd (g x)=x:=fun x hx=>by
  simp only[g,dif_pos hx];exact(Classical.choose_spec (z x hx)).2
 have d:∀ y∈cHᶜ,g (cd y)=y:=fun y hy =>fi (e _ (dj hy)) hy (b _ (dj hy))
 have r:cH≠Set.univ:=fun h=>by
  have : aB.f5 0 0∈cH:=h▸mem_univ _
  obtain⟨i,hi,_⟩:=(al 0 0).mp this
  fin_cases i<;>nomatch hi
 have t:bP≠Set.univ:=fun h=>by
  have : aA.f5 0 0∈bP:=h▸mem_univ _
  obtain⟨_,⟨j,hj,_⟩⟩:=(ao 0 0).mp this
  fin_cases j<;>nomatch hj
 have p:ContMDiffOn (zC 3) (zC 3) ∞ g bPᶜ :=by
  intro x hx
  refine ContMDiffAt.contMDiffWithinAt ?_
  obtain⟨⟨q,u⟩,rfl⟩:=iy x
  have c:¬((∃ i,aT q i=0/\u i=0)/\(∃ j,aT q j=5/\u j=0)) :=fun h=>hx ((ao q u).mpr h)
  have k:∃ s:Fin 12,aG s=q/\u∈c9 s/\IsOpen (c9 s) ∧
   ContDiffOn J ∞ (bf s) (c9 s):=by
   have B:ContDiffOn J ∞ (fun w:Fin 3->J=>![w 0/w 2,w 1,w 2])
    {w | w 2≠0}:=by
    rw[contDiffOn_pi];intro a;fin_cases a
    · exact(ie J J 0).contDiffOn.div (ie J J 2).contDiffOn fun _ h=>h
    · exact(ie J J 1).contDiffOn
    · exact(ie J J 2).contDiffOn
   have D:ContDiffOn J ∞ (fun w:Fin 3->J=>![w 1,w 2/w 0,w 0])
    {w | w 0≠0}:=by
    rw[contDiffOn_pi];intro a;fin_cases a
    · exact(ie J J 1).contDiffOn
    · exact(ie J J 2).contDiffOn.div (ie J J 0).contDiffOn fun _ h=>h
    · exact(ie J J 0).contDiffOn
   have E:ContDiffOn J ∞ (fun w:Fin 3->J=>![w 0/w 1,w 1,w 2])
    {w | w 1≠0}:=by
    rw[contDiffOn_pi];intro a;fin_cases a
    · exact(ie J J 0).contDiffOn.div (ie J J 1).contDiffOn fun _ h=>h
    · exact(ie J J 1).contDiffOn
    · exact(ie J J 2).contDiffOn
   have C:ContDiffOn J ∞ (fun w:Fin 3->J=>![w 0,w 1/w 0,w 2])
    {w | w 0≠0}:=by
    rw[contDiffOn_pi];intro a;fin_cases a
    · exact(ie J J 0).contDiffOn
    · exact(ie J J 1).contDiffOn.div (ie J J 0).contDiffOn fun _ h=>h
    · exact(ie J J 2).contDiffOn
   fin_cases q
   · exact⟨0,rfl,trivial,jR,j8⟩
   · exact⟨1,rfl,trivial,jR,j8⟩
   · exact⟨2,rfl,trivial,jR,j8⟩
   · exact⟨3,rfl,trivial,jR,j8⟩
   · by_cases l:u 2=0
     · exact⟨5,rfl,fun h0=>c ⟨⟨0,rfl,h0⟩,⟨2,rfl,l⟩⟩,isOpen_ne.preimage (jb 0),D⟩
     · exact⟨4,rfl,l,isOpen_ne.preimage (jb 2),B⟩
   · by_cases o:u 1=0
     · exact⟨7,rfl,fun h0=>c ⟨⟨0,rfl,h0⟩,⟨1,rfl,o⟩⟩,isOpen_ne.preimage (jb 0),C⟩
     · exact⟨6,rfl,o,isOpen_ne.preimage (jb 1),E⟩
   · exact⟨8,rfl,trivial,jR,j8⟩
   · exact⟨9,rfl,trivial,jR,j8⟩
   · exact⟨10,rfl,trivial,jR,j8⟩
   · exact⟨11,rfl,trivial,jR,j8⟩
  obtain⟨s,L,v,A,G⟩:=k
  subst L;let W:Set aU:=aA.f5 (aG s) '' c9 s;have f:IsOpen W:=(aA.gA _).isOpenMap _ A;have H:aA.f5 (aG s) u∈W:=⟨u,v,rfl⟩;let loc:aU->a8:=fun y =>aB.f5 s (bf s (aA.chart (aG s) y))
  have n:∀ y∈W,g y=loc y:=by
   rintro _ ⟨w,hw,rfl⟩
   obtain⟨F,K⟩:=cT s hw
   simp only[loc,aA.gC];rw[←K,d _ F]
  have m:ContMDiffOn (zC 3) (zC 3) ∞ loc W :=(aB.f8 s).comp_contMDiffOn
    (G.contMDiffOn.comp
     ((aA.gF (aG s)).mono fun _ ⟨w,_,hw⟩=>⟨w,hw⟩)
     fun _ ⟨w,hw,heq⟩=>by
      rw[←heq];change aA.chart (aG s) _∈c9 s;rw[aA.gC];exact hw)
  exact(m.congr n).contMDiffAt (f.mem_nhds H)
 exact⟨fA,er,cH,bP,g,dU,r,dB,t,p,dj,e,d,b⟩
lemma ew :
 IsBimeromorphicModification 3 (id:a8->a8) :=
 ⟨contMDiff_id,surjective_id, ∅, ∅,id,⟨isClosed_empty,fun _ h=>False.elim h⟩,empty_ne_univ,⟨isClosed_empty,fun _ h=>False.elim h⟩,empty_ne_univ,contMDiffOn_id,fun _ h=>h,fun _ h=>h,fun _ _=>rfl,fun _ _=>rfl⟩
lemma de:InFujikiClassC 3 aU :=⟨a8,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,dh,⟨a8,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,cd,id,eJ,ew⟩⟩
end FubiniStudyAndFujiki
section Pompeiu
open scoped Real
open MeasureTheory
def aC(p:Q×Q):J:=(p.1:J)+(p.2:J)*I
def bq(z:J):Q×Q:=(z.re,z.im)
lemma ba(z:J):aC (bq z)=z:=j1 z
lemma ca(p:Q×Q):bq (aC p)=p:=by
 ext<;>simp[bq,aC]
lemma fr(p q:Q×Q):aC (p+q)=aC p+aC q:=by
 simp[aC];ring
lemma c3(p q:Q×Q):aC (p-q)=aC p-aC q:=by
 simp[aC];ring
lemma aQ:Continuous aC:=by
 unfold aC;fun_prop
lemma f2(p:Q×Q):‖aC p‖ = √(p.1^2+p.2^2):=by
 rw[Complex.norm_def,ka];simp[aC,sq]
lemma ag(a b:Q) :
 aC (polarCoord.symm (a,b))=(a:J)*exp ((b:J)*I):=by
 simp only[aC,polarCoord_symm_apply,kt];push_cast;ring
def aL(c:J) (r:Q):Set (Q×Q):={p | ‖aC p-c‖<r}
lemma ae{c:J} {r:Q} {p:Q×Q} (hp:p∈aL c r) :
 aC p∈ball c r:=by
 rwa[iq,i0]
lemma dv(c:J) (r:Q):IsOpen (aL c r) :=isOpen_lt (continuous_norm.comp (aQ.sub ix)) ix
lemma aE(c:J) (r:Q):MeasurableSet (aL c r) :=(dv c r).measurableSet
lemma am(c:J) (r:Q):volume (aL c r)<⊤:=by
 have a:aL c r⊆closedBall (bq c) (max r 0+1):=by
  intro p hp;have d:‖aC p-c‖<r:=hp;rw[jK,kP,Real.dist_eq,Real.dist_eq];simp only[bq]
  have b : |p.1-c.re| <= ‖aC p-c‖:=by
   simpa[aC,sub_re,bq] using Complex.abs_re_le_norm (aC p-c)
  have e : |p.2-c.im| <= ‖aC p-c‖:=by
   simpa[aC,sub_im,bq] using Complex.abs_im_le_norm (aC p-c)
  exact ll (by linarith [i7 r 0]) (by linarith [i7 r 0])
 exact jT (measure_mono a) (io _ _).measure_lt_top
lemma eG(c:J) {r:Q} (hr:0<r) :
 (volume (aL c r)).toReal<=rP*r^2:=by
 have h1:(volume (aL c r)).toReal=∫ _ in aL c r,(1:Q):=by
  simp[Measure.real_def]
 have h2:∫ _ in aL c r,(1:Q)=∫ _ in aL 0 r,(1:Q):=by
  have heq:(fun p:Q×Q=>(aL c r).indicator (fun _=>(1:Q)) p) =
   fun p=>(aL 0 r).indicator (fun _=>(1:Q)) (p-bq c):=by
   ext p;simp[aL,indicator_apply,c3,ba]
  rw[←integral_indicator (aE c r),heq,integral_sub_right_eq_self,integral_indicator (aE 0 r)]
 rw[h1,h2,←integral_indicator (aE 0 r), ←integral_comp_polarCoord_symm]
 have a:∀ q∈polarCoord.target,q.1•(aL 0 r).indicator (fun _=>(1:Q)) (polarCoord.symm q) =
   (Ioo 0 r).indicator id q.1*(1:Q):=by
  rintro ⟨d,θ⟩ hq
  simp only[polarCoord_target,kY,mem_Ioi,mem_Ioo] at hq
  have b:‖aC (polarCoord.symm (d,θ))‖=d:=by
   rw[ag,jL,ia hq.1.le,jG,jj]
  simp only[aL,ja,indicator_apply,mem_ofPred_eq,b,mem_Ioo,hq.1,true_and,smul_eq_mul,id_eq,jj]
  split_ifs<;>ring
 rw[setIntegral_congr_fun polarCoord.open_target.measurableSet a,polarCoord_target]
 have e:=integral_prod_mul
  (μ:=volume.restrict (Set.Ioi 0)) (ν:=volume.restrict (Ioo (-rP) rP))
  (fun d:Q=>(Ioo 0 r).indicator id d) (fun _:Q=>(1:Q))
 rw[lP] at e
 change(∫ z:Q×Q in Set.Ioi 0×ˢIoo (-rP) rP,(Ioo 0 r).indicator id z.1*(1:Q) ∂(volume.prod volume))<=_
 rw[e]
 have g:∫ _:Q in Ioo (-rP) rP,(1:Q)=2*rP:=by
  simp[Measure.real_def,Real.volume_Ioo,pi_pos.le];ring
 have f:∫ d:Q in Set.Ioi 0,(Ioo 0 r).indicator id d=r^2/2:=by
  rw[setIntegral_indicator measurableSet_Ioo,Ioi_inter_Ioo,show max (0:Q) 0=0 from max_self 0, ←integral_Ioc_eq_integral_Ioo, ←jB hr.le];simp[id_eq,integral_id]
 rw[f,g];exact le_of_eq (by ring)
lemma di{r α:Q} (hr:0<r) (g:α<2) :
 ∫ p in aL 0 r,‖aC p‖^(-α)=2*rP*(r^(2 - α)/(2 - α)):=by
 rw[←integral_indicator (aE 0 r), ←integral_comp_polarCoord_symm]
 have b:∀ q∈polarCoord.target,q.1•(aL 0 r).indicator (fun p=>‖aC p‖^(-α)) (polarCoord.symm q) =
   (Ioo 0 r).indicator (fun a=>a^(1 - α)) q.1*(1:Q):=by
  rintro ⟨a,θ⟩ hq
  simp only[polarCoord_target,kY,mem_Ioi,mem_Ioo] at hq
  have c:‖aC (polarCoord.symm (a,θ))‖=a:=by
   rw[ag,jL,ia hq.1.le,jG,jj]
  simp only[aL,ja,indicator_apply,mem_ofPred_eq,c,mem_Ioo,hq.1,true_and,smul_eq_mul,jj]
  split_ifs with h
  · calc
     a*a^(-α)=a^(1:Q)*a^(-α):=by rw[Real.rpow_one]
     _=a^((1:Q)+(-α)):=(kh hq.1 1 (-α)).symm
     _=a^(1 - α):=by ring_nf
  · simp
 rw[setIntegral_congr_fun polarCoord.open_target.measurableSet b,polarCoord_target]
 have d:=integral_prod_mul
  (μ:=volume.restrict (Set.Ioi 0)) (ν:=volume.restrict (Ioo (-rP) rP))
  (fun a:Q=>(Ioo 0 r).indicator (fun t=>t^(1 - α)) a) (fun _:Q=>(1:Q))
 rw[lP] at d
 change(∫ z:Q×Q in Set.Ioi 0×ˢIoo (-rP) rP,(Ioo 0 r).indicator (fun t=>t^(1 - α)) z.1*(1:Q) ∂(volume.prod volume))=_
 rw[d]
 have f:∫ _:Q in Ioo (-rP) rP,(1:Q)=2*rP:=by
  simp[Measure.real_def,Real.volume_Ioo,pi_pos.le];ring
 have e:∫ a:Q in Set.Ioi 0,(Ioo 0 r).indicator (fun t=>t^(1 - α)) a =
  r^(2 - α)/(2 - α):=by
  rw[setIntegral_indicator measurableSet_Ioo,Ioi_inter_Ioo,show max (0:Q) 0=0 from max_self 0, ←integral_Ioc_eq_integral_Ioo, ←jB hr.le,integral_rpow (Or.inl (by linarith)),Real.zero_rpow (by linarith),ja]
  have h2:1 - α+1=2 - α:=by ring
  rw[h2]
 rw[e,f];ring
lemma bi{r α:Q} (j:α<2) :
 IntegrableOn (fun p:Q×Q=>‖aC p‖^(-α)) (aL 0 r):=by
 rw[←integrable_indicator_iff (aE 0 r)]
 refine⟨((continuous_norm.comp aQ).measurable.pow_const (-α)).aestronglyMeasurable.indicator
  (aE 0 r),?_⟩
 rw[hasFiniteIntegral_iff_ofReal
  (ae_of_all _ fun p=>indicator_nonneg (fun _ _=>by positivity) p),
  ←lintegral_comp_polarCoord_symm]
 have e:IntegrableOn ((Ioo 0 r).indicator fun c:Q=>c^(1 - α)) (Set.Ioi 0):=by
  rw[integrableOn_indicator_iff measurableSet_Ioo,inter_comm,Ioi_inter_Ioo,show max (0:Q) 0=0 from max_self 0]
  exact(intervalIntegral.intervalIntegrable_rpow' (by linarith) (a:=0) (b:=r)).1.mono_set
   Ioo_subset_Ioc_self
 have f:IntegrableOn (fun _:Q=>(1:Q)) (Ioo (-rP) rP):=by simp
 have d:IntegrableOn
  (fun q:Q×Q=>(Ioo 0 r).indicator (fun c=>c^(1 - α)) q.1*(1:Q))
  polarCoord.target:=by
  rw[polarCoord_target];rw[show(volume:Measure (Q×Q))=volume.prod volume from rfl,IntegrableOn,←lP];exact e.mul_prod f
 have h:=(hasFiniteIntegral_iff_ofReal
  (ae_restrict_of_forall_mem polarCoord.open_target.measurableSet fun q _ =>jH (indicator_nonneg (fun c (i:c∈Ioo 0 r) =>Real.rpow_nonneg i.1.le _) _) ik)).mp d.hasFiniteIntegral
 refine lt_of_eq_of_lt (setLIntegral_congr_fun polarCoord.open_target.measurableSet ?_) h
 rintro ⟨c,θ⟩ hq
 simp only[polarCoord_target,kY,mem_Ioi,mem_Ioo] at hq
 have g:‖aC (polarCoord.symm (c,θ))‖=c:=by
  rw[ag,jL,ia hq.1.le,jG,jj]
 simp only[aL,ja,indicator_apply,mem_ofPred_eq,g,mem_Ioo,hq.1,true_and,smul_eq_mul,jj]
 split_ifs with k
 · rw[←ENNReal.ofReal_mul hq.1.le]
   exact iZ ENNReal.ofReal (by
    calc
     c*c^(-α)=c^(1:Q)*c^(-α):=by rw[Real.rpow_one]
     _=c^((1:Q)+(-α)):=(kh hq.1 1 (-α)).symm
     _=c^(1 - α):=by ring_nf)
 · simp
lemma ax(c z:J) {r α:Q} (hr:0<r) (b:α<2) :
 IntegrableOn (fun p:Q×Q=>‖z-aC p‖^(-α)) (aL c r):=by
 let R:Q:=r+‖c-z‖+1;have d:0<R:=by positivity
 have a:aL c r⊆aL z R:=by
  intro p hp;simp only[aL,mem_ofPred_eq] at hp ⊢
  calc
   ‖aC p-z‖=‖(aC p-c)+(c-z)‖:=by congr 1;ring
   _<=‖aC p-c‖+‖c-z‖:=jM _ _
   _<r+‖c-z‖+1:=by linarith
 refine IntegrableOn.mono_set ?_ a
 rw[←integrable_indicator_iff (aE z R)]
 have h0:=(integrable_indicator_iff (aE 0 R)).mpr
  (bi b)
 have heq:(aL z R).indicator (fun p:Q×Q=>‖z-aC p‖^(-α)) =
  fun p=>(aL 0 R).indicator (fun q=>‖aC q‖^(-α)) (p-bq z):=by
  ext p;simp only[aL,ja,indicator_apply,mem_ofPred_eq,c3,ba,kc]
 rw[heq];exact h0.comp_sub_right (bq z)
lemma bu(c z:J) {r α:Q} (hr:0<r)
 (h:0<=α) (f:α<2) :
 ∫ p in aL c r,‖z-aC p‖^(-α) ≤
  rP*(2/(2 - α)+1)*r^(2 - α):=by
 have b:=aE c r;have a:=aE z r;have d:=ax c z hr f
 have e:∫ p in aL c r,‖z-aC p‖^(-α) =
  (∫ p in aL c r∩aL z r,‖z-aC p‖^(-α)) +∫ p in aL c r \ aL z r,‖z-aC p‖^(-α):=by
  rw[←setIntegral_union (disjoint_sdiff_self_right.mono_left je) (b.diff a)
   (d.mono_set jI) (d.mono_set sdiff_subset),
   inter_union_sdiff]
 have h1:∫ p in aL c r∩aL z r,‖z-aC p‖^(-α) ≤
  2*rP*(r^(2 - α)/(2 - α)):=by
  calc
   ∫ p in aL c r∩aL z r,‖z-aC p‖^(-α)
   ≤ ∫ p in aL z r,‖z-aC p‖^(-α) :=setIntegral_mono_set (ax z z hr f)
       (ae_of_all _ fun _=>by positivity) (ae_of_all _ je)
   _=∫ p in aL 0 r,‖aC p‖^(-α):=by
      rw[←integral_indicator a, ←integral_indicator (aE 0 r)]
      have heq:(aL z r).indicator (fun p:Q×Q=>‖z-aC p‖^(-α)) =
       fun p=>(aL 0 r).indicator (fun q=>‖aC q‖^(-α)) (p-bq z):=by
       ext p;simp[aL,indicator_apply,c3,ba,norm_sub_rev]
      rw[heq,integral_sub_right_eq_self]
   _=2*rP*(r^(2 - α)/(2 - α)):=di hr f
 have h2:∫ p in aL c r \ aL z r,‖z-aC p‖^(-α) ≤
  rP*r^(2 - α):=by
  have j:∀ p∈aL c r \ aL z r,‖z-aC p‖^(-α)<=r^(-α):=by
   rintro p ⟨_,hpz⟩
   simp only[aL,mem_ofPred_eq,not_lt,kc] at hpz;rw[kz (by linarith),kz hr.le]
   exact inv_anti₀ (Real.rpow_pos_of_pos hr α) (lp hr.le hpz h)
  have i:volume (aL c r \ aL z r)<⊤:=jT (measure_mono sdiff_subset) (am c r)
  calc
   ∫ p in aL c r \ aL z r,‖z-aC p‖^(-α)
   ≤ ∫ _ in aL c r \ aL z r,r^(-α) :=setIntegral_mono_on (d.mono_set sdiff_subset)
       (integrableOn_const i.ne) (b.diff a) j
   _=(volume (aL c r \ aL z r)).toReal*r^(-α):=by
      simp[Measure.real_def]
   _<=(volume (aL c r)).toReal*r^(-α):=by
      have g:volume (aL c r)≠⊤:=(am c r).ne
      exact iU
       (ENNReal.toReal_mono g (measure_mono sdiff_subset)) (by positivity)
   _<=(rP*r^2)*r^(-α) :=iU (eG c hr) (by positivity)
   _=rP*r^(2 - α):=by
      rw[ji,←Real.rpow_natCast r 2,←kh hr];push_cast;ring_nf
 rw[e]
 calc
  (∫ p in aL c r∩aL z r,‖z-aC p‖^(-α)) +∫ p in aL c r \ aL z r,‖z-aC p‖^(-α)
  ≤ 2*rP*(r^(2 - α)/(2 - α))+rP*r^(2 - α):=jx h1 h2
  _=rP*(2/(2 - α)+1)*r^(2 - α):=by ring
lemma eI(c z:J) {r:Q} (hr:0<r) :
 ∫ p in aL c r,‖z-aC p‖⁻¹<=3*rP*r:=by
 have h:=bu c z hr (α:=1) (by norm_num) (by norm_num)
 have heq:(fun p:Q×Q=>‖z-aC p‖^(-(1:Q)))=fun p=>‖z-aC p‖⁻¹:=by
  ext p;rw[j0]
 rw[heq] at h
 calc
  ∫ p in aL c r,‖z-aC p‖⁻¹
  ≤ rP*(2/(2-1)+1)*r^((2:Q)-1):=h
  _=3*rP*r:=by rw[show(2:Q)-1=1 by norm_num,Real.rpow_one];linarith
def aq(c:J) (r:Q) (h:J->J) (z:J):J :=((rP:J)⁻¹)*∫ p in aL c r,h (aC p)/(z-aC p)
lemma a9(c z:J) {r M:Q} (hr:0<r) {h:J->J}
 (a:ContinuousOn h (ball c r)) (b:∀ w∈ball c r,‖h w‖<=M) :
 IntegrableOn (fun p:Q×Q=>h (aC p)/(z-aC p)) (aL c r):=by
 have e:IntegrableOn (fun p:Q×Q=>M*‖z-aC p‖⁻¹) (aL c r):=by
  have h1:=(ax c z hr (α:=1) (by norm_num)).const_mul M
  exact IntegrableOn.congr_fun h1 (fun p _=>by rw[j0]) (aE c r)
 have hcont':ContinuousOn (fun p:Q×Q=>h (aC p)/(z-aC p))
  (aL c r \ {bq z}):=by
  intro p ⟨hp,hpz⟩;have d:aC p∈ball c r:=ae hp
  have f:z-aC p≠0:=by
   intro heq;apply hpz
   have : aC p=z:=(sub_eq_zero.mp heq).symm;rw[←this,ca];rfl
  refine ContinuousWithinAt.div ?_ ?_ f
  · exact(a _ d).comp aQ.continuousWithinAt fun _ hq=>ae hq.1
  · exact(continuous_const.sub aQ).continuousWithinAt
 have i:AEStronglyMeasurable (fun p:Q×Q=>h (aC p)/(z-aC p))
  (volume.restrict (aL c r)):=by
  have g:volume.restrict (aL c r \ {bq z})=volume.restrict (aL c r):=by
   rw[kb];exact sdiff_null_ae_eq_self (by simp)
  rw[←g];exact hcont'.aestronglyMeasurable ((aE c r).diff (measurableSet_singleton _))
 refine e.mono' i ?_
 filter_upwards[ae_restrict_mem (aE c r)] with p hp
 rw[k1,jo];exact iU (b _ (ae hp)) (inv_nonneg.mpr (iV _))
lemma dN(c z:J) {r M:Q} (hr:0<r) (d:0<=M) {h:J->J}
 (a:∀ w∈ball c r,‖h w‖<=M) :
 ‖aq c r h z‖<=3*r*M:=by
 unfold aq
 rw[jL,jO,ia pi_pos.le]
 have b:IntegrableOn (fun p:Q×Q=>M*‖z-aC p‖⁻¹) (aL c r):=by
  exact IntegrableOn.congr_fun
   ((ax c z hr (α:=1) (by norm_num)).const_mul M)
   (fun p _=>by simp[Real.rpow_neg_one]) (aE c r)
 have h1:‖∫ p in aL c r,h (aC p)/(z-aC p)‖ ≤
  ∫ p in aL c r,M*‖z-aC p‖⁻¹:=by
  refine norm_integral_le_of_norm_le b ?_
  filter_upwards[ae_restrict_mem (aE c r)] with p hp
  rw[k1,jo];exact iU (a _ (ae hp)) (inv_nonneg.mpr (iV _))
 calc
  rP⁻¹*‖∫ p in aL c r,h (aC p)/(z-aC p)‖
  ≤ rP⁻¹*(M*∫ p in aL c r,‖z-aC p‖⁻¹):=by
     rw[←integral_const_mul];exact iS h1 (inv_nonneg.mpr pi_pos.le)
  _<=rP⁻¹*(M*(3*rP*r)) :=iS
      (iS (eI c z hr) d)
      (inv_nonneg.mpr pi_pos.le)
  _=3*r*M:=by field_simp [pi_pos.ne']
lemma eg(c e f:J) {r M:Q} (hr:0<r) (N:0<=M) {h:J->J}
 (m:ContinuousOn h (ball c r)) (l:∀ w∈ball c r,‖h w‖<=M) :
 ‖aq c r h e-aq c r h f‖<=18 * √r*M * √‖e-f‖:=by
 have i:∀ p:Q×Q,aC p≠e->aC p≠f ->‖(e-aC p)⁻¹-(f-aC p)⁻¹‖ ≤
   √2 * √‖e-f‖ *(‖e-aC p‖^(-(3/2:Q))+‖f-aC p‖^(-(3/2:Q))):=by
  intro p o s;set a:Q:=‖e-aC p‖;set b:Q:=‖f-aC p‖;set d:Q:=‖e-f‖;have ha:0<a:=norm_pos_iff.mpr (sub_ne_zero.mpr o.symm);have hb:0<b:=norm_pos_iff.mpr (sub_ne_zero.mpr s.symm)
  have L:d<=a+b:=by
   calc
    ‖e-f‖=‖(e-aC p)+(aC p-f)‖:=by congr 1;ring
    _<=a+b:=by simpa[a,b,norm_sub_rev] using jM (e-aC p) (aC p-f)
  have H:(e-aC p)⁻¹-(f-aC p)⁻¹ =
   (f-e)/((e-aC p)*(f-aC p)):=by
   rw[inv_sub_inv (sub_ne_zero.mpr o.symm) (sub_ne_zero.mpr s.symm)];congr 1;ring
  rw[H,k1,jL,kc]
  have t:d/(a*b) <= √(2*d)*(a^(-(3/2:Q))+b^(-(3/2:Q))):=by
   rcases le_total a b with hab | hba
   · have y:d<=2*b:=by linarith
     have F : √d <= √(2*b):=Real.sqrt_le_sqrt y;have K:0<=a^(-(3/2:Q)):=by positivity
     have C:0<=b^(-(3/2:Q)):=by positivity
     calc
      d/(a*b) = √d * √d/(a*b):=by rw[kR (iV _)]
      _ <= √d * √(2*b)/(a*b):=by gcongr
      _ = √(2*d)*(a⁻¹*(√b/b)):=by
         rw[lE (by norm_num:(0:Q)<=2),
          lE (by norm_num:(0:Q)<=2)];ring
      _ = √(2*d)*(a⁻¹*b^(-(1/2:Q))):=by
         congr 2
         rw[lC,jo,←j0 b, ←kh hb];norm_num
      _ <= √(2*d)*(a⁻¹*a^(-(1/2:Q))):=by
         have u:b^(-(1/2:Q))<=a^(-(1/2:Q)):=by
          rw[kz hb.le,kz ha.le];exact inv_anti₀ (by positivity) (lp ha.le hab (by norm_num))
         gcongr
      _ = √(2*d)*a^(-(3/2:Q)):=by
         congr 1;rw[←j0 a,←kh ha];norm_num
      _ <= √(2*d)*(a^(-(3/2:Q))+b^(-(3/2:Q))):=by
         gcongr;linarith
   · have B:d<=2*a:=by linarith
     have F : √d <= √(2*a):=Real.sqrt_le_sqrt B
     calc
      d/(a*b) = √d * √d/(a*b):=by rw[kR (iV _)]
      _ <= √d * √(2*a)/(a*b):=by gcongr
      _ = √(2*d)*(b⁻¹*(√a/a)):=by
         rw[lE (by norm_num:(0:Q)<=2),
          lE (by norm_num:(0:Q)<=2)];ring
      _ = √(2*d)*(b⁻¹*a^(-(1/2:Q))):=by
         congr 2
         rw[lC,jo,←j0 a, ←kh ha];norm_num
      _ <= √(2*d)*(b⁻¹*b^(-(1/2:Q))):=by
         have u:a^(-(1/2:Q))<=b^(-(1/2:Q)):=by
          rw[kz ha.le,kz hb.le];exact inv_anti₀ (by positivity) (lp hb.le hba (by norm_num))
         gcongr
      _ = √(2*d)*b^(-(3/2:Q)):=by
         congr 1;rw[←j0 b,←kh hb];norm_num
      _ <= √(2*d)*(a^(-(3/2:Q))+b^(-(3/2:Q))):=by
         gcongr;exact lO (by positivity)
  simpa[Real.sqrt_mul (by norm_num:(0:Q)<=2)] using t
 unfold aq
 rw[←mul_sub,jL,jO,ia pi_pos.le, ←integral_sub (a9 c e hr m l)
   (a9 c f hr m l)]
 have n:=ax c e hr (α:=3/2) (by norm_num)
 have k:=ax c f hr (α:=3/2) (by norm_num)
 let C0:Q:=M*(√2 * √‖e-f‖);have E:0<=C0:=by positivity
 have A:∀ᵐ p ∂volume.restrict (aL c r),aC p≠e:=by
  refine ae_restrict_of_ae ?_
  have j:{p:Q×Q | ¬aC p≠e}={bq e}:=by
   ext p;simp only[mem_ofPred_eq,not_not,jz]
   exact⟨fun h=>by rw[←h,ca],fun h=>by rw[h,ba]⟩
  rw[ae_iff,j];simp
 have x:∀ᵐ p ∂volume.restrict (aL c r),aC p≠f:=by
  refine ae_restrict_of_ae ?_
  have j:{p:Q×Q | ¬aC p≠f}={bq f}:=by
   ext p;simp only[mem_ofPred_eq,not_not,jz]
   exact⟨fun h=>by rw[←h,ca],fun h=>by rw[h,ba]⟩
  rw[ae_iff,j];simp
 have g :
  ‖∫ p in aL c r,(h (aC p)/(e-aC p)-h (aC p)/(f-aC p))‖ ≤
   C0*((∫ p in aL c r,‖e-aC p‖^(-(3/2:Q))) +∫ p in aL c r,‖f-aC p‖^(-(3/2:Q))):=by
  rw[←integral_add n k,←integral_const_mul]
  refine norm_integral_le_of_norm_le ((n.add k).const_mul C0) ?_
  filter_upwards[ae_restrict_mem (aE c r),A,x] with p hp o s
  have z:h (aC p)/(e-aC p)-h (aC p)/(f-aC p) =
   h (aC p)*((e-aC p)⁻¹-(f-aC p)⁻¹):=by ring
  rw[z,jL]
  calc
   ‖h (aC p)‖*‖(e-aC p)⁻¹-(f-aC p)⁻¹‖
   ≤ M*(√2 * √‖e-f‖ *(‖e-aC p‖^(-(3/2:Q))+‖f-aC p‖^(-(3/2:Q)))) :=mul_le_mul (l _ (ae hp)) (i p o s) (iV _) N
   _=C0*(‖e-aC p‖^(-(3/2:Q))+‖f-aC p‖^(-(3/2:Q))):=by
      simp[C0,mul_assoc]
 have G:∫ p in aL c r,‖e-aC p‖^(-(3/2:Q))<=5*rP * √r:=by
  have h:=bu c e hr (α:=3/2) (by norm_num) (by norm_num)
  have v:r^((2:Q)-3/2) = √r:=by
   rw[lC];congr 1;norm_num
  rw[v] at h
  calc
   ∫ p in aL c r,‖e-aC p‖^(-(3/2:Q))
   ≤ rP*(2/(2-3/2)+1) * √r:=h
   _=5*rP * √r:=by linarith
 have D:∫ p in aL c r,‖f-aC p‖^(-(3/2:Q))<=5*rP * √r:=by
  have h:=bu c f hr (α:=3/2) (by norm_num) (by norm_num)
  have v:r^((2:Q)-3/2) = √r:=by
   rw[lC];congr 1;norm_num
  rw[v] at h
  calc
   ∫ p in aL c r,‖f-aC p‖^(-(3/2:Q))
   ≤ rP*(2/(2-3/2)+1) * √r:=h
   _=5*rP * √r:=by linarith
 have q:(10:Q) * √2<=18:=by
  nlinarith [lo (show(0:Q)<=2 by norm_num),Real.sqrt_nonneg 2]
 calc
  rP⁻¹ *‖∫ p in aL c r,(h (aC p)/(e-aC p)-h (aC p)/(f-aC p))‖
  ≤ rP⁻¹*(C0*(5*rP * √r+5*rP * √r)) :=iS
      (g.trans (iS (jx G D) E))
      (inv_nonneg.mpr pi_pos.le)
  _=(10 * √2)*(√r*M * √‖e-f‖):=by
     simp only[C0];field_simp [pi_pos.ne'];ring
  _<=18*(√r*M * √‖e-f‖) :=iU q (by positivity)
  _=18 * √r*M * √‖e-f‖:=by ring
lemma db(c:J) {r M:Q} (hr:0<r) (f:0<=M) {h:J->J}
 (a:ContinuousOn h (ball c r)) (d:∀ w∈ball c r,‖h w‖<=M) :
 Continuous (aq c r h):=by
 rw[Metric.continuous_iff];intro z b g;let K:Q:=18 * √r*M+1;have e:0<K:=by positivity
 refine⟨(b/K)^2,by positivity,fun w hw => ?_⟩
 rw[i0] at hw ⊢
 calc
  ‖aq c r h w-aq c r h z‖
  ≤ 18 * √r*M * √‖w-z‖:=eg c w z hr f a d
  _<=K * √‖w-z‖:=by
     refine iU ?_ (Real.sqrt_nonneg _)
     simp only[K];linarith
  _<K*(b/K):=by
     refine kS ?_ e
     calc
      √‖w-z‖ < √((b/K)^2):=Real.sqrt_lt_sqrt (iV _) hw
      _=b/K:=Real.sqrt_sq (by positivity)
  _=b:=mul_div_cancel₀ b e.ne'
lemma bg{f:J->J} {z:J} {L:J →L[Q] J}
 (hf:HasFDerivAt f L z) (b:L 1+I*L I=0) :
 ij J f z:=by
 have c:L I=I*L 1:=by
  have h1:I*L I = -L 1:=eq_neg_of_add_eq_zero_right b
  calc
   L I = -(I*(I*L I)):=by rw[←ji,Complex.I_mul_I];ring
   _ = -(I*(-L 1)):=by rw[h1]
   _=I*L 1:=by ring
 have a:∀ u:J,L u=u*L 1:=fun u=>by
  have hu:u=u.re•(1:J)+u.im•I:=by
   simp only[Complex.real_smul,jj];exact(j1 u).symm
  conv_lhs=>rw[hu]
  rw[lM,L.map_smul,L.map_smul,c];simp only[Complex.real_smul]
  conv_rhs=>rw[←j1 u]
  ring
 have hd:HasDerivAt f (L 1) z:=by
  rw[hasDerivAt_iff_isLittleO_nhds_zero]
  exact(hasFDerivAt_iff_isLittleO_nhds_zero.mp hf).congr_left fun u=>by
   rw[a u,smul_eq_mul]
 exact hd.differentiableAt
lemma bj(c a:J) {r:Q} (hr:0<r) {h:J->J}
 (i:ContDiff Q 1 h) (o:∀ w:J,w∉ball c r->h w=0) :
 ∃ L:J →L[Q] J,HasFDerivAt (aq c r h) L a/\L 1+I*L I=2*h a:=by
 let S:Q:=r+‖c-a‖+2;have hS:0<S:=by positivity
 have Z:∀ z∈ball a 1,
  aq c r h z = -((rP:J)⁻¹)*∫ q in aL 0 S,h (z+aC q)/aC q:=by
  intro z hz;rw[iq,i0] at hz
  unfold aq
  have c2:∀ p:Q×Q,h (aC p)≠0->p∈aL c r:=by
   intro p hp;by_contra e0;exact hp (o _ fun hb=>e0 (by simpa[aL,mem_ball,dist_eq_norm] using hb))
  have c1:∀ p:Q×Q,h (aC p)≠0->p-bq z∈aL 0 S:=by
   intro p hp;have g1:‖aC p-c‖<r:=by simpa[aL] using c2 p hp
   simp only[aL,ja,mem_ofPred_eq,c3,ba]
   calc
    ‖aC p-z‖=‖(aC p-c)+(c-a)+(a-z)‖:=by congr 1;ring
    _<=‖aC p-c‖+‖c-a‖+‖a-z‖ :=(jM _ _).trans (add_le_add_left (jM _ _) _)
    _<r+‖c-a‖+1:=by rw[kc a z];linarith
    _<S:=by simp only[S];linarith
  have e7:∫ p in aL c r,h (aC p)/(z-aC p) =
   ∫ p:Q×Q,h (aC p)/(z-aC p):=by
   rw[←integral_indicator (aE c r)];congr 1;ext p;classical rw[indicator_apply]
   by_cases hp:p∈aL c r
   · exact if_pos hp
   · rw[if_neg hp];exact(div_eq_zero_iff.mpr (Or.inl (o _ fun hb=>hp (by rwa[iq,i0] at hb)))).symm
  have eL:∫ q in aL 0 S,-(h (z+aC q)/aC q) =
   ∫ q:Q×Q,-(h (z+aC q)/aC q):=by
   rw[←integral_indicator (aE 0 S)];congr 1;ext q;classical rw[indicator_apply]
   by_cases hq:q∈aL 0 S
   · rw[if_pos hq]
   · have T:h (z+aC q)=0:=by
      by_contra g0
      have c0:=c1 (bq z+q) (by rwa[fr,ba])
      rw[lg] at c0;exact hq c0
     rw[if_neg hq];symm;simp[T]
  rw[e7,neg_mul,←mul_neg,←integral_neg,eL];congr 1
  rw[←integral_sub_right_eq_self
   (fun q:Q×Q => -(h (z+aC q)/aC q)) (bq z)]
  congr 1;ext p
  have eE:z+aC (p-bq z)=aC p:=by
   rw[c3,ba];ring
  have hq:aC (p-bq z) = -(z-aC p):=by
   rw[c3,ba];ring
  rw[eE,hq,div_neg,neg_neg]
 let Kset:Set J:=closedBall c r
 obtain⟨e3,cP⟩:=io c r |>.exists_bound_of_continuousOn
  i.continuous.continuousOn
 obtain⟨e1,dw⟩:=io c r |>.exists_bound_of_continuousOn
  (i.continuous_fderiv one_ne_zero).continuousOn
 let O:Q:=max e3 0;let k:Q:=max e1 0
 have Y:∀ w:J,‖h w‖<=O:=fun w=>by
  by_cases hw:w∈ball c r
  · exact(cP w (iO hw)).trans (i7 _ _)
  · simp[o w hw,O]
 have l:∀ w:J,‖fderiv Q h w‖<=k:=fun w=>by
  by_cases hw:w∈closedBall c r
  · exact(dw w hw).trans (i7 _ _)
  · have T:fderiv Q h w=0:=by
     have eB:h =ᶠ[𝓝 w] fun _=>(0:J) :=iT (isClosed_closedBall.isOpen_compl.mem_nhds hw) fun u hu =>o u fun e4=>hu (iO e4);simpa using eB.fderiv_eq
    simp[T,k]
 let μ:Measure (Q×Q):=volume.restrict (aL 0 S);let F:J->Q×Q->J:=fun z q=>h (z+aC q)/aC q;let F':J->Q×Q->J →L[Q] J:=fun z q=>(aC q)⁻¹•(fderiv Q h (z+aC q));have d2:∀ᵐ q ∂μ,q≠(0,0) :=ae_restrict_of_ae (by rw[ae_iff];simp)
 have ct:∀ q:Q×Q,q≠(0,0)->aC q≠0:=by
  intro q hq heq;apply hq
  have:=iZ bq heq
  rwa[ca] at this
 have P:∀ᶠ z in 𝓝 a,AEStronglyMeasurable (F z) μ :=Filter.Eventually.of_forall fun z=>by
   have hc:Continuous (fun q:Q×Q=>h (z+aC q)) :=i.continuous.comp (continuous_const.add aQ);have V:ContinuousOn (fun q:Q×Q=>(aC q)⁻¹) ({(0,0)}ᶜ) :=ContinuousOn.inv₀ aQ.continuousOn fun q hq=>ct q hq;have d1:volume.restrict (aL 0 S \ {(0,0)})=μ :=kb (sdiff_null_ae_eq_self (by simp))
   rw[←d1];have eY:(F z)=fun q=>h (z+aC q)*(aC q)⁻¹:=by ext q;simp[F,div_eq_mul_inv]
   rw[eY]
   exact(hc.continuousOn.mul (V.mono fun _ hq=>hq.2)).aestronglyMeasurable
    ((aE 0 S).diff (measurableSet_singleton _))
 have b0:Integrable (F a) μ:=by
  have d3:Integrable (fun q:Q×Q=>O*‖aC q‖⁻¹) μ:=by
   exact IntegrableOn.congr_fun
    ((bi (r:=S) (α:=1) (by norm_num)).const_mul O)
    (fun p _=>by simp[Real.rpow_neg_one]) (aE 0 S)
  refine d3.mono' P.self_of_nhds ?_
  filter_upwards with q
  change ‖h (a+aC q)/aC q‖<=O*‖aC q‖⁻¹;rw[k1,jo];exact iU (Y _) (inv_nonneg.mpr (iV _))
 have A:AEStronglyMeasurable (F' a) μ:=by
  have d1:volume.restrict (aL 0 S \ {(0,0)})=μ :=kb (sdiff_null_ae_eq_self (by simp))
  rw[←d1];have e8:Continuous (fun q:Q×Q=>fderiv Q h (a+aC q)) :=(i.continuous_fderiv one_ne_zero).comp (continuous_const.add aQ);have V:ContinuousOn (fun q:Q×Q=>(aC q)⁻¹) (aL 0 S \ {(0,0)}) :=ContinuousOn.inv₀ aQ.continuousOn fun q hq=>ct q hq.2
  exact(V.smul e8.continuousOn).aestronglyMeasurable
   ((aE 0 S).diff (measurableSet_singleton _))
 have N:∀ᵐ q ∂μ,∀ z∈ball a 1,‖F' z q‖<=k*‖aC q‖⁻¹:=by
  filter_upwards with q z _
  simp only[F',j2,jO,jp k];exact iS (l _) (inv_nonneg.mpr (iV _))
 have m:Integrable (fun q:Q×Q=>k*‖aC q‖⁻¹) μ:=by
  exact IntegrableOn.congr_fun
   ((bi (r:=S) (α:=1) (by norm_num)).const_mul k)
   (fun p _=>by simp[Real.rpow_neg_one]) (aE 0 S)
 have ch:∀ᵐ q ∂μ,∀ z∈ball a 1,HasFDerivAt (F · q) (F' z q) z:=by
  filter_upwards[d2] with q _ z _
  have hh:HasFDerivAt (fun w:J=>h (w+aC q)) (fderiv Q h (z+aC q)) z :=((i.differentiable one_ne_zero (z+aC q)).hasFDerivAt).comp z
    ((k8 z).add_const (aC q))
  have h1:HasFDerivAt (fun w:J=>(aC q)⁻¹*h (w+aC q)) (F' z q) z :=hh.const_mul ((aC q)⁻¹);exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w=>by simp[F,div_eq_inv_mul])
 have H:HasFDerivAt (fun z=>∫ q,F z q ∂μ) (∫ q,F' a q ∂μ) a :=(hasFDerivAt_integral_of_dominated_of_fderiv_le (jF a i9)
   P b0 A N m ch)
 have a1:HasFDerivAt (aq c r h) (-((rP:J)⁻¹)•∫ q,F' a q ∂μ) a :=(H.const_mul (-((rP:J)⁻¹))).congr_of_eventuallyEq
   (iT (jF a i9) fun z hz=>Z z hz)
 refine⟨-((rP:J)⁻¹)•∫ q,F' a q ∂μ,a1,?_⟩
 have M:Integrable (F' a) μ :=m.mono' A (by
   filter_upwards[N] with q hq
   exact hq a (jE i9))
 have bt:∀ u:J,(∫ q,F' a q ∂μ) u =
  ∫ q in aL 0 S,(aC q)⁻¹*(fderiv Q h (a+aC q) u):=fun u=>by
  exact((ContinuousLinearMap.apply Q J u).integral_comp_comm M).symm
 simp only[smul_apply,smul_eq_mul,bt]
 have X:∀ u:J,IntegrableOn (fun q:Q×Q=>(aC q)⁻¹*fderiv Q h (a+aC q) u)
   (aL 0 S):=fun u=>by
  exact(ContinuousLinearMap.apply Q J u).integrable_comp M
 have dz :
  (-((rP:J)⁻¹)*∫ q in aL 0 S,(aC q)⁻¹*fderiv Q h (a+aC q) 1) +I*(-((rP:J)⁻¹)*∫ q in aL 0 S,(aC q)⁻¹*fderiv Q h (a+aC q) I) =
  -((rP:J)⁻¹)*∫ q in aL 0 S,(aC q)⁻¹*(fderiv Q h (a+aC q) 1+I*fderiv Q h (a+aC q) I):=by
  have d0:I*(∫ q in aL 0 S,(aC q)⁻¹*fderiv Q h (a+aC q) I) =
   ∫ q in aL 0 S,I*((aC q)⁻¹*fderiv Q h (a+aC q) I) :=
   (integral_const_mul I _).symm
  have h1 :
   (-((rP:J)⁻¹)*∫ q in aL 0 S,(aC q)⁻¹*fderiv Q h (a+aC q) 1) +I*(-((rP:J)⁻¹) *∫ q in aL 0 S,(aC q)⁻¹*fderiv Q h (a+aC q) I) =
   -((rP:J)⁻¹) *((∫ q in aL 0 S,(aC q)⁻¹*fderiv Q h (a+aC q) 1) +I*∫ q in aL 0 S,(aC q)⁻¹*fderiv Q h (a+aC q) I):=by ring
  rw[h1,d0];congr 1
  rw[←integral_add (X 1) ((X I).const_mul I)]
  refine integral_congr_ae ?_
  filter_upwards with q;ring
 rw[dz];let G:Q×Q->J:=fun q =>(aC q)⁻¹*(fderiv Q h (a+aC q) 1+I*fderiv Q h (a+aC q) I);let g:Q->Q->J:=fun d b=>h (a+(d:J)*exp ((b:J)*I));let j:Q->Q->J:=fun d b =>fderiv Q h (a+(d:J)*exp ((b:J)*I)) (exp ((b:J)*I));let e:Q->Q->J:=fun d b =>I*fderiv Q h (a+(d:J)*exp ((b:J)*I)) (I*exp ((b:J)*I))
 have U:∀ d b:Q,0<d ->
  d•G (polarCoord.symm (d,b))=j d b+e d b:=by
  intro d b a2;have hL:=fderiv Q h (a+(d:J)*exp ((b:J)*I));set Lh:=fderiv Q h (a+(d:J)*exp ((b:J)*I))
  have cx:exp ((b:J)*I)=(Real.cos b:J)+(Real.sin b:J)*I:=by
   rw[kt,ofReal_cos,ofReal_sin]
  have a0:(exp ((b:J)*I))⁻¹=(Real.cos b:J)-(Real.sin b:J)*I:=by
   rw[←lN,show -((b:J)*I)=((-b:Q):J)*I by push_cast;ring,
    kt,←ofReal_cos,←ofReal_sin,Real.cos_neg,Real.sin_neg]
   push_cast;ring
  have e5:Lh (exp ((b:J)*I)) =
   (Real.cos b:J)*Lh 1+(Real.sin b:J)*Lh I:=by
   rw[cx,show(Real.cos b:J)=Real.cos b•(1:J) by simp,
    show(Real.sin b:J)*I=Real.sin b•I by simp,lM,Lh.map_smul,Lh.map_smul]
   simp[Complex.real_smul]
  have eK:Lh (I*exp ((b:J)*I)) =
   -(Real.sin b:J)*Lh 1+(Real.cos b:J)*Lh I:=by
   have cE:I*exp ((b:J)*I) =
    (-Real.sin b)•(1:J)+Real.cos b•I:=by
    calc
     I*exp ((b:J)*I)
     = (Real.cos b:J)*I+(Real.sin b:J)*(I*I):=by rw[cx];ring
     _ = -(Real.sin b:J)+(Real.cos b:J)*I:=by rw[Complex.I_mul_I];ring
     _=(-Real.sin b)•(1:J)+Real.cos b•I:=by simp[Complex.real_smul]
   rw[cE,lM,Lh.map_smul,Lh.map_smul];simp[Complex.real_smul]
  have bp:(d:J)≠0:=Complex.ofReal_ne_zero.mpr a2.ne';simp only[G,j,e,ag,Complex.real_smul,mul_inv_rev]
  change(d:J)*((exp ((b:J)*I))⁻¹*(d:J)⁻¹*(Lh 1+I*Lh I)) =
   Lh (exp ((b:J)*I))+I*Lh (I*exp ((b:J)*I))
  have aI:(d:J)*((exp ((b:J)*I))⁻¹*(d:J)⁻¹*(Lh 1+I*Lh I)) =
   (exp ((b:J)*I))⁻¹*(Lh 1+I*Lh I):=by
   field_simp [bp]
  rw[aI,a0,e5,eK];have cB:I*(I*Lh I) = -Lh I:=by rw[←ji,Complex.I_mul_I,neg_one_mul]
  linear_combination -(Real.sin b:J)*cB
 have b1:∫ q in aL 0 S,G q =
  ∫ p:Q×Q in Ioo 0 S×ˢIoo (-rP) rP,(j p.1 p.2+e p.1 p.2):=by
  rw[←integral_indicator (aE 0 S), ←integral_comp_polarCoord_symm]
  have B:∀ p∈polarCoord.target,p.1•(aL 0 S).indicator G (polarCoord.symm p) =
    (Ioo 0 S×ˢIoo (-rP) rP).indicator
     (fun q=>j q.1 q.2+e q.1 q.2) p:=by
   rintro ⟨d,b⟩ hp
   simp only[polarCoord_target,kY,mem_Ioi,mem_Ioo] at hp
   have dm:‖aC (polarCoord.symm (d,b))‖=d:=by
    rw[ag,jL,ia hp.1.le,jG,jj]
   simp only[aL,ja,indicator_apply,mem_ofPred_eq,dm,kY,mem_Ioo,hp.1,hp.2,true_and,and_true]
   split_ifs with g2
   · exact U d b hp.1
   · simp
  rw[setIntegral_congr_fun polarCoord.open_target.measurableSet B,setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  have bI:polarCoord.target∩Ioo 0 S×ˢIoo (-rP) rP =
   Ioo 0 S×ˢIoo (-rP) rP :=
   inter_eq_right.mpr fun⟨d,b⟩ h=>⟨h.1.1,h.2⟩
  rw[bI]
 change -((rP:J)⁻¹)*∫ q in aL 0 S,G q=2*h a;rw[b1];let rect:Set (Q×Q):=Ioo 0 S×ˢIoo (-rP) rP
 have s:volume rect≠⊤:=by
  have : rect⊆Icc 0 S×ˢIcc (-rP) rP :=prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  exact(jT (measure_mono this)
   (isCompact_Icc.prod kV).measure_lt_top).ne
 have n:Continuous fun p:Q×Q=>j p.1 p.2:=by
  have h1:Continuous fun p:Q×Q =>fderiv Q h (a+(p.1:J)*exp ((p.2:J)*I)) :=(i.continuous_fderiv one_ne_zero).comp (by fun_prop)
  have h2:Continuous fun p:Q×Q=>exp ((p.2:J)*I):=by fun_prop
  exact la h1 h2
 have R:Continuous fun p:Q×Q=>e p.1 p.2:=by
  have h1:Continuous fun p:Q×Q =>fderiv Q h (a+(p.1:J)*exp ((p.2:J)*I)) :=(i.continuous_fderiv one_ne_zero).comp (by fun_prop)
  have h2:Continuous fun p:Q×Q=>I*exp ((p.2:J)*I):=by fun_prop
  exact continuous_const.mul (la h1 h2)
 have v:IntegrableOn (fun p:Q×Q=>j p.1 p.2) rect:=by
  refine(integrableOn_const (C:=k) s).mono'
   n.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  calc
   ‖j p.1 p.2‖
   ≤ ‖fderiv Q h (a+(p.1:J)*exp ((p.2:J)*I))‖ *‖exp ((p.2:J)*I)‖:=lu _ _
   _=‖fderiv Q h (a+(p.1:J)*exp ((p.2:J)*I))‖:=by
      rw[jG,jj]
   _<=k:=l _
 have y:IntegrableOn (fun p:Q×Q=>e p.1 p.2) rect:=by
  refine(integrableOn_const (C:=k) s).mono'
   R.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  calc
   ‖e p.1 p.2‖
   = ‖fderiv Q h (a+(p.1:J)*exp ((p.2:J)*I))
      (I*exp ((p.2:J)*I))‖:=by
      simp[e]
   _<=‖fderiv Q h (a+(p.1:J)*exp ((p.2:J)*I))‖ *‖I*exp ((p.2:J)*I)‖:=lu _ _
   _=‖fderiv Q h (a+(p.1:J)*exp ((p.2:J)*I))‖:=by
      rw[jL,norm_I,jm,jG,jj]
   _<=k:=l _
 rw[integral_add v y]
 have eQ:∫ p in rect,j p.1 p.2 = -(2*(rP:J))*h a:=by
  rw[show rect=Ioo 0 S×ˢIoo (-rP) rP from rfl,show(volume:Measure (Q×Q))=volume.prod volume from rfl, ←setIntegral_prod_swap];rw[setIntegral_prod (f:=fun z:Q×Q=>j z.swap.1 z.swap.2) v.swap]
  have K:∀ b:Q,∫ d in Ioo 0 S,j d b = -h a:=fun b=>by
   rw[←integral_Ioc_eq_integral_Ioo,←jB hS.le]
   have E:∀ d∈uIcc 0 S,HasDerivAt (fun t:Q=>g t b) (j d b) d:=by
    intro d _
    have D:HasDerivAt (fun t:Q=>a+(t:J)*exp ((b:J)*I))
     (exp ((b:J)*I)) d:=by
     have:=((ofRealCLM.hasDerivAt (x:=d)).mul_const
      (exp ((b:J)*I))).const_add a
     simpa using this
    exact((i.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt d D)
   have V:IntervalIntegrable (fun d=>j d b) volume 0 S :=(n.comp (Continuous.prodMk_left b)).intervalIntegrable 0 S;rw[jf E V]
   have eM:g S b=0:=by
    refine o _ ?_
    rw[iq,i0,not_lt]
    have cs:‖a+(S:J)*exp ((b:J)*I)-c‖ ≥
     ‖(S:J)*exp ((b:J)*I)‖-‖c-a‖:=by
     have:=norm_sub_norm_le ((S:J)*exp ((b:J)*I)) (c-a)
     have heq:(S:J)*exp ((b:J)*I)-(c-a) =
      a+(S:J)*exp ((b:J)*I)-c:=by ring
     linarith [heq▸this]
    have eF:‖(S:J)*exp ((b:J)*I)‖=S:=by
     rw[jL,ia hS.le,jG,jj]
    rw[eF] at cs;simp only[S] at cs;linarith
   have e6:g 0 b=h a:=by simp[g]
   rw[eM,e6,zero_sub]
  simp_rw [Prod.swap_prod_mk,K,setIntegral_const,kM,k4,
   ENNReal.toReal_ofReal (by linarith [kd]:0<=rP - -rP),
   Complex.real_smul]
  push_cast;ring
 have cB:∫ p in rect,e p.1 p.2=0:=by
  rw[show rect=Ioo 0 S×ˢIoo (-rP) rP from rfl,show(volume:Measure (Q×Q))=volume.prod volume from rfl,setIntegral_prod (f:=fun p:Q×Q=>e p.1 p.2) y]
  have K:∀ d:Q,0<d->∫ b in Ioo (-rP) rP,e d b=0:=by
   intro d a2;rw[←integral_Ioc_eq_integral_Ioo, ←jB (by linarith [kd])]
   have bp:(d:J)≠0:=Complex.ofReal_ne_zero.mpr a2.ne'
   have heq:(fun b:Q=>e d b)=fun b:Q =>(I/(d:J)) *fderiv Q h (a+(d:J)*exp ((b:J)*I))
      ((d:J)*(I*exp ((b:J)*I))):=by
    ext b
    have gs:(d:J)*(I*exp ((b:J)*I)) =
     d•(I*exp ((b:J)*I)):=by simp[Complex.real_smul]
    rw[gs,ContinuousLinearMap.map_smul,Complex.real_smul];simp only[e];field_simp [bp]
   rw[heq,intervalIntegral.integral_const_mul]
   have E:∀ b∈uIcc (-rP) rP,HasDerivAt (fun t:Q=>g d t)
     (fderiv Q h (a+(d:J)*exp ((b:J)*I))
      ((d:J)*(I*exp ((b:J)*I)))) b:=by
    intro b _
    have b2:HasDerivAt (fun t:Q=>exp ((t:J)*I))
     (I*exp ((b:J)*I)) b:=by
     have h1:HasDerivAt (fun t:Q=>(t:J)*I) I b:=by
      simpa using(ofRealCLM.hasDerivAt (x:=b)).mul_const I
     have h2:=h1.cexp;simpa[mul_comm] using h2
    have D:HasDerivAt (fun t:Q=>a+(d:J)*exp ((t:J)*I))
     ((d:J)*(I*exp ((b:J)*I))) b :=
     (b2.const_mul (d:J)).const_add a
    exact(i.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt b D
   have V:IntervalIntegrable
    (fun b=>fderiv Q h (a+(d:J)*exp ((b:J)*I))
     ((d:J)*(I*exp ((b:J)*I)))) volume (-rP) rP:=by
    have hc:Continuous (fun b:Q =>fderiv Q h (a+(d:J)*exp ((b:J)*I))
      ((d:J)*(I*exp ((b:J)*I)))) :=
     la
      ((i.continuous_fderiv one_ne_zero).comp (by fun_prop)) (by fun_prop)
    exact hc.intervalIntegrable _ _
   rw[jf E V]
   have e2:g d rP=g d (-rP):=by
    have ev:exp (((-rP:Q):J)*I) = -1:=by
     rw[ofReal_neg,neg_mul,lN,Complex.exp_pi_mul_I,inv_neg,inv_one]
    simp only[g,ev,Complex.exp_pi_mul_I]
   rw[e2,k7,lR]
  have B:∀ d∈Ioo 0 S,∫ b in Ioo (-rP) rP,e d b=0 :=fun d a2=>K d a2.1;rw[setIntegral_congr_fun measurableSet_Ioo B,integral_zero]
 rw[eQ,cB,kq];have e9:(rP:J)≠0:=Complex.ofReal_ne_zero.mpr pi_pos.ne';field_simp [e9]
lemma dT(c:J) {r M:Q} (hr:0<r) (hM:0<=M) {h:J->J}
 (y:ContDiffOn Q 1 h (ball c r)) (K:∀ w∈ball c r,‖h w‖<=M)
 {a:J} (O:a∈ball c r) :
 ∃ L:J →L[Q] J,HasFDerivAt (aq c r h) L a/\L 1+I*L I=2*h a:=by
 have V:‖a-c‖<r:=by simpa[mem_ball,dist_eq_norm] using O
 let q:Q:=(r-‖a-c‖)/3;have H:0<q:=by simp only[q];linarith
 let B:ContDiffBump a:=⟨q,2*q,H,by linarith⟩
 let f:J->J:=fun w=>(B w:J)*h w
 have i:closedBall a (2*q)⊆ball c r:=by
  intro w hw;rw[jK,i0] at hw;rw[iq,i0]
  calc
   ‖w-c‖=‖(w-a)+(a-c)‖:=by congr 1;ring
   _<=‖w-a‖+‖a-c‖:=jM _ _
   _<r:=by simp only[q] at hw;linarith
 have g:ContDiff Q 1 f:=by
  rw[km];intro w
  by_cases hw:w∈ball c r
  · exact((ofRealCLM.contDiff.comp B.contDiff).contDiffAt).mul
     (y.contDiffAt (isOpen_ball.mem_nhds hw))
  · have j:w∉closedBall a (2*q):=fun h=>hw (i h)
    have b0:f =ᶠ[𝓝 w] fun _=>(0:J) :=iT (isClosed_closedBall.isOpen_compl.mem_nhds j)
      fun u hu=>by
       have bt:B u=0:=B.zero_of_le_dist (by
        change u∉closedBall a (2*q) at hu;rw[jK,not_le] at hu;exact hu.le)
       simp[f,bt]
    exact(kG (c:=(0:J))).congr_of_eventuallyEq b0
 have k:∀ w:J,w∉ball c r->f w=0:=fun w hw=>by
  have j:w∉closedBall a (2*q):=fun h=>hw (i h)
  have bp:B w=0:=B.zero_of_le_dist (by
   rw[jK,not_le] at j;exact j.le)
  simp[f,bp]
 obtain⟨n,P,t⟩:=bj c a hr g k
 have o:f a=h a:=by
  have aI:B a=1:=B.one_of_mem_closedBall (k5 H.le);simp[f,aI]
 rw[o] at t;let b:J->J:=fun w=>(1-(B w:J))*h w
 have s:∀ w∈ball c r,‖f w‖<=M:=fun w hw=>by
  dsimp only[f];rw[jL,ia B.nonneg]
  exact(mul_le_of_le_one_left (iV _) B.le_one).trans (K w hw)
 have e:∀ w∈ball c r,‖b w‖<=M:=fun w hw=>by
  have a2:0<=1-B w:=sub_nonneg.mpr B.le_one;have U:1-B w<=1:=sub_le_self 1 B.nonneg;have T:(1:J)-(B w:J)=((1-B w:Q):J):=by push_cast;ring
  simp only[b,T,jL,ia a2]
  exact(mul_le_of_le_one_left (iV _) U).trans (K w hw)
 have d:ContinuousOn b (ball c r) :=(continuous_const.sub (continuous_ofReal.comp B.continuous)).continuousOn.mul
   y.continuousOn
 have D:∀ z:J,aq c r h z=aq c r f z+aq c r b z:=fun z=>by
  unfold aq
  rw[←mul_add,←integral_add
   (a9 c z hr g.continuous.continuousOn s)
   (a9 c z hr d e)]
  congr 1;refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only[f,b];ring
 have l:ij J (aq c r b) a:=by
  let μ:Measure (Q×Q):=volume.restrict (aL c r);let F:J->Q×Q->J:=fun z p=>b (aC p)/(z-aC p);let F':J->Q×Q->J:=fun z p => -(b (aC p)/(z-aC p)^2)
  have N:∀ p:Q×Q,b (aC p)≠0->∀ z∈ball a (q/2),
   q/2<=‖z-aC p‖:=by
   intro p hp z hz
   have j:aC p∉closedBall a q:=fun Z=>by
    apply hp;simp[b,B.one_of_mem_closedBall Z]
   rw[jK,i0,not_le] at j;rw[iq,i0] at hz;have a0:=norm_sub_norm_le (aC p-a) (z-a);have heq:(aC p-a)-(z-a)=aC p-z:=by ring
   rw[heq,kc (aC p) z] at a0;linarith
  have A:∀ᶠ z in 𝓝 a,AEStronglyMeasurable (F z) μ :=Filter.Eventually.of_forall fun z =>(a9 c z hr d e).aestronglyMeasurable;have G:Integrable (F a) μ:=a9 c a hr d e
  have v:AEStronglyMeasurable (F' a) μ:=by
   have hc:ContinuousOn (F' a) (aL c r \ {bq a}):=by
    intro p ⟨hp,hpz⟩
    have R:(a-aC p)^2≠0:=j9 2 fun heq=>hpz (by
     have : aC p=a:=(sub_eq_zero.mp heq).symm;rw[←this,ca];rfl)
    exact(ContinuousWithinAt.div
     ((d _ (ae hp)).comp aQ.continuousWithinAt
      fun _ hq=>ae hq.1)
     (((continuous_const.sub aQ).pow 2).continuousWithinAt) R).neg
   have a1:volume.restrict (aL c r \ {bq a})=μ :=kb (sdiff_null_ae_eq_self (by simp))
   rw[←a1];exact hc.aestronglyMeasurable ((aE c r).diff (measurableSet_singleton _))
  let Cbd:Q:=M/(q/2)^2
  have x:∀ᵐ p ∂μ,∀ z∈ball a (q/2),‖F' z p‖<=Cbd:=by
   filter_upwards[ae_restrict_mem (aE c r)] with p hp z hz
   by_cases h0:b (aC p)=0
   · simp only[F',h0,zero_div,neg_zero,jP,Cbd];positivity
   · have hd:=N p h0 z hz;simp only[F',kU,k1,k0,Cbd]
     exact div_le_div₀ hM (e _ (ae hp)) (by positivity)
      (pow_le_pow_left₀ (by positivity) hd 2)
  have Y:μ Set.univ<⊤:=by simp only[μ,jw];exact am _ _
  have : IsFiniteMeasure μ:=⟨Y⟩;have m:Integrable (fun _:Q×Q=>Cbd) μ:=integrable_const Cbd
  have E:∀ᵐ p ∂μ,∀ z∈ball a (q/2),HasDerivAt (F · p) (F' z p) z:=by
   filter_upwards with p z hz
   by_cases h0:b (aC p)=0
   · simp[F,F',h0,hasDerivAt_const]
   · have hd:=N p h0 z hz;have R:z-aC p≠0:=norm_pos_iff.mp (i4 (j4 H) hd)
     have h1:HasDerivAt (fun w:J=>(w-aC p)⁻¹) (-((z-aC p)^2)⁻¹) z:=by
      have:=((i8 z).sub_const (aC p)).inv R
      have heq : -1/(z-aC p)^2 = -((z-aC p)^2)⁻¹:=by ring
      rw[←heq];exact this
     have h2:=h1.const_mul (b (aC p));simpa only[F,F',jo,mul_neg] using h2
  have hd:=(hasDerivAt_integral_of_dominated_loc_of_deriv_le
   (jF a (j4 H)) A G v x m E).2
  exact(hd.const_mul ((rP:J)⁻¹)).differentiableAt
 have S:=l.hasFDerivAt.restrictScalars Q
 have C:(fderiv J (aq c r b) a).restrictScalars Q 1 +
  I*(fderiv J (aq c r b) a).restrictScalars Q I=0:=by
  have X:(fderiv J (aq c r b) a) I=I*(fderiv J (aq c r b) a) 1:=by
   simpa only[smul_eq_mul,jj] using(fderiv J (aq c r b) a).map_smul I (1:J)
  change(fderiv J (aq c r b) a) 1+I*(fderiv J (aq c r b) a) I=0
  rw[X,←ji,Complex.I_mul_I];ring
 refine⟨n+(fderiv J (aq c r b) a).restrictScalars Q,?_,?_⟩
 · have : aq c r h=fun z=>aq c r f z+aq c r b z:=funext D;rw[this];exact P.add S
 · simp only[add_apply]
   calc
    n 1+(fderiv J (aq c r b) a).restrictScalars Q 1 +I*(n I+(fderiv J (aq c r b) a).restrictScalars Q I)
    = (n 1+I*n I)+((fderiv J (aq c r b) a).restrictScalars Q 1 +I*(fderiv J (aq c r b) a).restrictScalars Q I):=by ring
    _=2*h a:=by rw[t,C,kq]
def cQ(R:Q) (h:J->J) (a:J):J :=
 if a=0 then((rP:J)⁻¹)*∫ p in aL 0 R,h (aC p)
 else a⁻¹*aq 0 R h a⁻¹
lemma dY{R:Q} (h:J->J) {a:J} (b:‖a‖*R<1) :
 cQ R h a=((rP:J)⁻¹)*∫ p in aL 0 R,h (aC p)/(1-a*aC p):=by
 unfold cQ aq
 by_cases h0:a=0
 · simp[h0]
 · simp only[h0,↓reduceIte];rw[←ji,jp a⁻¹ ((rP:J)⁻¹),ji];congr 1
   rw[←integral_const_mul]
   refine setIntegral_congr_fun (aE 0 R) fun p hp => ?_
   simp only[aL,ja,mem_ofPred_eq] at hp
   have h1:1-a*aC p≠0:=by
    intro heq
    have c:‖a*aC p‖=1:=by
     rw[show a*aC p=1 from(sub_eq_zero.mp heq).symm,l0]
    have d:‖a*aC p‖<1:=by
     rw[jL]
     exact(iS (show ‖aC p‖<R from hp).le (iV _)).trans_lt b
    linarith
   have h2:a⁻¹-aC p≠0:=by
    intro heq;apply h1
    have : a⁻¹=aC p:=sub_eq_zero.mp heq;rw[←this,mul_inv_cancel₀ h0,k7]
   field_simp [h0,h1,h2]
lemma ez(R:Q) (h:J->J) {z:J} (hz:z≠0) :
 cQ R h z⁻¹=z*aq 0 R h z:=by
 simp[cQ,inv_ne_zero hz]
lemma ec{R M:Q} (l:1<=R) (j:0<=M) {h:J->J}
 (d:∀ w∈ball 0 R,‖h w‖<=M) (b:J) :
 ‖cQ R h b‖<=6*R^2*M:=by
 have c:0<R:=by linarith
 by_cases a:‖b‖<=(2*R)⁻¹
 · have i:‖b‖*R<1:=by
    calc
     ‖b‖*R<=(2*R)⁻¹*R:=iU a c.le
     _=1/2:=by field_simp [c.ne']
     _<1:=by norm_num
   rw[dY h i,jL,jO,ia pi_pos.le];have g:volume (aL 0 R)≠⊤:=(am 0 R).ne
   have h1:‖∫ p in aL 0 R,h (aC p)/(1-b*aC p)‖ ≤
    ∫ _ in aL 0 R,(2*M):=by
    refine norm_integral_le_of_norm_le (integrableOn_const g) ?_
    filter_upwards[ae_restrict_mem (aE 0 R)] with p hp
    simp only[aL,ja,mem_ofPred_eq] at hp
    have f:(1/2:Q)<=‖1-b*aC p‖:=by
     have e:=norm_sub_norm_le (1:J) (b*aC p)
     have k:‖b*aC p‖<=1/2:=by
      rw[jL]
      calc
       ‖b‖*‖aC p‖<=(2*R)⁻¹*R:=mul_le_mul a (show ‖aC p‖<R from hp).le (iV _) (by positivity)
       _=1/2:=by field_simp [c.ne']
     rw[l0] at e;linarith
    rw[k1]
    calc
     ‖h (aC p)‖/‖1-b*aC p‖<=M/(1/2) :=div_le_div₀ j (d _ (by rwa[iq,iQ])) (by norm_num) f
     _=2*M:=by ring
   calc
    rP⁻¹*‖∫ p in aL 0 R,h (aC p)/(1-b*aC p)‖
    ≤ rP⁻¹*((volume (aL 0 R)).toReal*(2*M)):=by
       refine iS (h1.trans_eq ?_) (inv_nonneg.mpr pi_pos.le)
       simp[Measure.real_def]
    _<=rP⁻¹*((rP*R^2)*(2*M)) :=iS
        (iU (eG 0 c) (by positivity))
        (inv_nonneg.mpr pi_pos.le)
    _=2*R^2*M:=by field_simp [pi_pos.ne']
    _<=6*R^2*M:=by nlinarith [lf R]
 · push Not at a;have h0:b≠0:=norm_pos_iff.mp (lt_trans (by positivity) a)
   simp only[cQ,h0,↓reduceIte,jL,jO]
   calc
    ‖b‖⁻¹*‖aq 0 R h b⁻¹‖
    ≤ (2*R)*(3*R*M):=by
       refine mul_le_mul ?_ (dN 0 b⁻¹ c j d) (iV _)
        (by positivity)
       rw[←inv_inv (2*R)];exact inv_anti₀ (by positivity) a.le
    _=6*R^2*M:=by ring
lemma dC{R M:Q} (D:1<=R) (C:0<=M) {h:J->J}
 (m:ContinuousOn h (ball 0 R)) (q:∀ w∈ball 0 R,‖h w‖<=M) :
 DifferentiableOn J (cQ R h) (ball 0 ((2*R)⁻¹)):=by
 have r:0<R:=by linarith
 intro a i
 refine lQ ?_
 rw[iq,i0,ja] at i;let e:Q:=(2*R)⁻¹-‖a‖;have d:0<e:=sub_pos.mpr i;let μ:Measure (Q×Q):=volume.restrict (aL 0 R);have t:μ Set.univ<⊤:=by simp only[μ,jw];exact am _ _
 have : IsFiniteMeasure μ:=⟨t⟩;let F:J->Q×Q->J:=fun b p=>h (aC p)/(1-b*aC p);let F':J->Q×Q->J:=fun b p=>h (aC p)*aC p/(1-b*aC p)^2
 have f:∀ b∈ball a e,∀ p∈aL 0 R,(1/2:Q)<=‖1-b*aC p‖:=by
  intro b c p hp;rw[iq,i0] at c
  have k:‖b‖<=(2*R)⁻¹:=by
   have:=jM (b-a) a
   simp only[kr] at this;simp only[e] at c;linarith
  simp only[aL,ja,mem_ofPred_eq] at hp;have u:=norm_sub_norm_le (1:J) (b*aC p)
  have B:‖b*aC p‖<=1/2:=by
   rw[jL]
   calc
    ‖b‖*‖aC p‖<=(2*R)⁻¹*R :=mul_le_mul k (show ‖aC p‖<R from hp).le (iV _) (by positivity)
    _=1/2:=by field_simp [r.ne']
  rw[l0] at u;linarith
 have g:∀ᶠ b in 𝓝 a,AEStronglyMeasurable (F b) μ :=iT (jF a d) fun b c=>by
   have hc:ContinuousOn (F b) (aL 0 R):=fun p hp =>ContinuousWithinAt.div
     ((m _ (ae hp)).comp aQ.continuousWithinAt fun _ hq=>ae hq)
     (continuous_const.sub (continuous_const.mul aQ)).continuousWithinAt
     (norm_pos_iff.mp (i4 (by norm_num) (f b c p hp)))
   exact hc.aestronglyMeasurable (aE 0 R)
 have o:Integrable (F a) μ :=(integrable_const (2*M)).mono' g.self_of_nhds (by
   filter_upwards[ae_restrict_mem (aE 0 R)] with p hp
   simp only[F,k1]
   calc
    ‖h (aC p)‖/‖1-a*aC p‖<=M/(1/2) :=div_le_div₀ C (q _ (ae hp)) (by norm_num)
      (f a (jE d) p hp)
    _=2*M:=by ring)
 have j:AEStronglyMeasurable (F' a) μ:=by
  have hc:ContinuousOn (F' a) (aL 0 R):=fun p hp =>ContinuousWithinAt.div
    (((m _ (ae hp)).comp aQ.continuousWithinAt fun _ hq=>ae hq).mul
     aQ.continuousWithinAt)
    ((continuous_const.sub (continuous_const.mul aQ)).pow 2).continuousWithinAt
    (j9 2 (norm_pos_iff.mp (i4 (by norm_num)
     (f a (jE d) p hp))))
  exact hc.aestronglyMeasurable (aE 0 R)
 have l:∀ᵐ p ∂μ,∀ b∈ball a e,‖F' b p‖<=4*R*M:=by
  filter_upwards[ae_restrict_mem (aE 0 R)] with p hp b c
  have x:‖aC p‖<=R:=(show ‖aC p‖<R by simpa[aL] using hp).le
  simp only[F',k1,jL,k0]
  calc
   ‖h (aC p)‖*‖aC p‖/‖1-b*aC p‖^2
   ≤ (M*R)/(1/2:Q)^2 :=div_le_div₀ (by positivity) (mul_le_mul (q _ (ae hp)) x (iV _) C)
       (by norm_num) (pow_le_pow_left₀ (by norm_num) (f b c p hp) 2)
   _=4*R*M:=by ring
 have n:∀ᵐ p ∂μ,∀ b∈ball a e,HasDerivAt (F · p) (F' b p) b:=by
  filter_upwards[ae_restrict_mem (aE 0 R)] with p hp b c
  have y:1-b*aC p≠0 :=norm_pos_iff.mp (i4 (by norm_num) (f b c p hp))
  have h1:HasDerivAt (fun w:J=>1-w*aC p) (-aC p) b:=by
   simpa using((i8 b).mul_const (aC p)).const_sub 1
  have h2:=(h1.inv y).const_mul (h (aC p))
  have z:(fun w:J=>h (aC p)*((1-w*aC p)⁻¹))=(F · p):=by
   ext w;simp[F,div_eq_mul_inv]
  have s:h (aC p)*(-(-aC p)/(1-b*aC p)^2)=F' b p:=by
   simp only[F'];ring
  rw[←z,←s];exact h2
 have hd:=(hasDerivAt_integral_of_dominated_loc_of_deriv_le (jF a d)
  g o j l (integrable_const _) n).2
 have A:(fun b=>((rP:J)⁻¹)*∫ p,F b p ∂μ) =ᶠ[𝓝 a] cQ R h :=iT (jF a d) fun b c=>by
   rw[iq,i0] at c
   have k:‖b‖<(2*R)⁻¹:=by
    have:=jM (b-a) a
    simp only[kr] at this;simp only[e] at c;linarith
   have v:‖b‖*R<1:=by
    calc
     ‖b‖*R<=(2*R)⁻¹*R:=iU k.le r.le
     _=1/2:=by field_simp [r.ne']
     _<1:=by norm_num
   exact(dY h v).symm
 exact((hd.const_mul ((rP:J)⁻¹)).congr_of_eventuallyEq A.symm).differentiableAt
lemma dX{R:Q} (F:2<=R) {h:J->J}
 (d:ContDiff Q 1 h) (p:∀ w:J,w∉ball 0 (R-1)->h w=0) (c:J) :
 ∃ L:J →L[Q] J,HasFDerivAt (cQ R h) L c ∧
  L 1+I*L I =
   if c=0 then 0 else 2*(-c⁻¹*((iz J c)^2)⁻¹*h c⁻¹):=by
 have A:1<=R:=by linarith
 have x:0<R:=by linarith
 have k:∀ w:J,w∉ball 0 R->h w=0:=fun w hw =>p w fun D=>hw (ic (by linarith) D)
 obtain⟨v,o⟩:=(io (0:J) R).exists_bound_of_continuousOn
  d.continuous.continuousOn
 let M:Q:=max v 0;have E:0<=M:=i5 _ _;have u:∀ w∈ball 0 R,‖h w‖<=M:=fun w hw =>(o w (iO hw)).trans (i7 _ _)
 by_cases f:c=0
 · subst f
   have s:=(dC A E d.continuous.continuousOn u)
    |>.differentiableAt (jF 0 (by positivity))
   let Lc:=fderiv J (cQ R h) 0
   refine⟨Lc.restrictScalars Q,s.hasFDerivAt.restrictScalars Q,?_⟩
   simp only[↓reduceIte];change Lc 1+I*Lc I=0;have : Lc I=I*Lc 1:=by simpa only[smul_eq_mul,jj] using Lc.map_smul I (1:J)
   rw[this,←ji,Complex.I_mul_I];ring
 · obtain⟨b,r,g⟩:=bj 0 c⁻¹ x d k
   let a:J := -(c^2)⁻¹;let Linv:J →L[Q] J :=((ContinuousLinearMap.id J J).smulRight a).restrictScalars Q;have e:HasFDerivAt Inv.inv Linv c :=(kL f).hasFDerivAt.restrictScalars Q;have l:HasFDerivAt (fun w:J=>aq 0 R h w⁻¹) (b.comp Linv) c :=r.comp c e
   have C:cQ R h =ᶠ[𝓝 c] (fun w:J=>w⁻¹*aq 0 R h w⁻¹) :=iT (isOpen_ne.mem_nhds f) fun w (hw:w≠0)=>by
     simp only[cQ,hw,↓reduceIte]
   have n:=(e.mul l).congr_of_eventuallyEq C
   refine⟨_,n,?_⟩
   have i:Linv 1=a:=by simp[Linv]
   have j:Linv I=I*a:=by simp[Linv]
   simp only[f,↓reduceIte,add_apply,smul_apply,jQ,i,j,smul_eq_mul]
   have m:∀ w:J,b w+I*b (I*w)=(iz J w)*(b 1+I*b I):=by
    intro w
    have B:b w=(w.re:J)*b 1+(w.im:J)*b I:=by
     have : w=w.re•(1:J)+w.im•I:=by simp only[Complex.real_smul,jj];exact(j1 w).symm
     conv_lhs=>rw[this]
     rw[lM,b.map_smul,b.map_smul];simp[Complex.real_smul]
    have y:b (I*w) = -(w.im:J)*b 1+(w.re:J)*b I:=by
     have : I*w=(-w.im)•(1:J)+w.re•I:=by
      have hw:w=(w.re:J)+(w.im:J)*I:=(j1 w).symm
      calc
       I*w=I*((w.re:J)+(w.im:J)*I):=iZ (I * ·) hw
       _=(w.re:J)*I+(w.im:J)*(I*I):=by ring
       _ = -(w.im:J)+(w.re:J)*I:=by rw[Complex.I_mul_I];ring
       _=(-w.im)•(1:J)+w.re•I:=by simp[Complex.real_smul]
     rw[this,lM,b.map_smul,b.map_smul];simp[Complex.real_smul]
    have q:iz J w=(w.re:J)-(w.im:J)*I:=by
     apply lB<;>simp
    calc
     b w+I*b (I*w)=((w.re:J)-(w.im:J)*I)*b 1+((w.re:J)*I+(w.im:J))*b I:=by rw[B,y];ring
     _=((w.re:J)-(w.im:J)*I)*(b 1+I*b I):=by
        have h1:((w.re:J)-(w.im:J)*I)*(b 1+I*b I) =
         ((w.re:J)-(w.im:J)*I)*b 1 +((w.re:J)*I-(w.im:J)*(I*I))*b I:=by ring
        rw[h1,Complex.I_mul_I];ring
     _=iz J w*(b 1+I*b I):=by rw[q]
   have t:c⁻¹*b a+aq 0 R h c⁻¹*a +I*(c⁻¹*b (I*a)+aq 0 R h c⁻¹*(I*a)) =
    aq 0 R h c⁻¹*(a+I*(I*a))+c⁻¹*(b a+I*b (I*a)):=by ring
   rw[t,show a+I*(I*a)=0 by rw[←ji,Complex.I_mul_I];ring,
    lR,lF,m a,g]
   have z:iz J a = -((iz J c)^2)⁻¹:=by
    simp[a]
   rw[z];ring
end Pompeiu
open MeasureTheory
section StokesAndFultonOdaCurves
open OMA.S_mo_422823
lemma az{𝕜 : Type*} [NontriviallyNormedField 𝕜]
 {b a:Type*} [jX b] [NormedSpace 𝕜 b]
 [jX a] [NormedSpace 𝕜 a] {f:b->a} {x:b}
 (hf:ij 𝕜 f x) :
 mfderiv 𝓘(𝕜,b) 𝓘(𝕜,a) f x=fderiv 𝕜 f x:=by
 ext v
 change(mfderiv 𝓘(𝕜,b) 𝓘(𝕜,a) f x v:a)=fderiv 𝕜 f x v
 simp[mfderiv,hf.mdifferentiableAt,writtenInExtChartAt,chartAt_self_eq,mfld_simps];rfl
lemma bF{E:Type*} [jX E]
 [NormedSpace Q E] {f:E×Q->Q} {S:Set E} {a b:Q} (c:a<=b)
 (e:IsCompact S) (hf:ContinuousOn f (S×ˢIcc a b)) :
 ContinuousOn (fun x=>∫ t in a..b,f (x,t)) S:=by
 obtain⟨M,d⟩:=(e.prod kV).exists_bound_of_continuousOn hf
 simp_rw [jB c]
 refine continuousOn_of_dominated (bound:=fun _=>max M 0)
  (fun x hx=>((hf.comp (continuousOn_const.prodMk lv)
   fun t ht=>⟨hx,Ioc_subset_Icc_self ht⟩).aestronglyMeasurable
   measurableSet_Ioc))
  (fun x hx=>iT (ae_restrict_mem measurableSet_Ioc) fun t ht =>(d (x,t) ⟨hx,Ioc_subset_Icc_self ht⟩).trans (i7 _ _))
  (integrableOn_const (by simp))
  (iT (ae_restrict_mem measurableSet_Ioc) fun t ht x hx =>(hf.comp (continuousOn_id.prodMk kQ)
    fun y hy=>⟨hy,Ioc_subset_Icc_self ht⟩) x hx)
lemma bd{f:Q->Q->Q} {a b c d:Q}
 (h:a<=b) (g:c<=d)
 (hf:ContinuousOn (fun p:Q×Q=>f p.1 p.2) (Icc a b×ˢIcc c d)) :
 ∫ x in a..b,∫ y in c..d,f x y=∫ y in c..d,∫ x in a..b,f x y:=by
 simp only[jB h,jB g]
 have e:IntegrableOn (fun p:Q×Q=>f p.1 p.2) (Ioc a b×ˢIoc c d) :=(hf.integrableOn_compact (isCompact_Icc.prod kV)).mono_set
   (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
 have hint':IntegrableOn (fun p:Q×Q=>f p.2 p.1) (Ioc c d×ˢIoc a b) :=((hf.comp continuous_swap.continuousOn fun p hp=>⟨hp.2,hp.1⟩).integrableOn_compact
   (isCompact_Icc.prod kV)).mono_set
   (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
 refine(setIntegral_prod (fun p:Q×Q=>f p.1 p.2) e).symm.trans ?_
 refine(setIntegral_prod_swap (Ioc a b) (Ioc c d)
  (fun p:Q×Q=>f p.1 p.2)).symm.trans ?_
 exact setIntegral_prod (fun p:Q×Q=>f p.2 p.1) hint'
structure aV(n:ℕ)
 {X:Type} [iP X] [iY (fC n) X]
 (η:∀ x:X,TangentSpace (zC n) x [⋀^Fin 2]→L[Q] Q):Prop where
 smooth:∀ e∈atlas (fC n) X,ContDiffOn Q ∞ (localTwoForm n η e) e.target
 closed:∀ e∈atlas (fC n) X,∀ z∈e.target,∀ u v w:Fin n->J,(fderiv Q (localTwoForm n η e) z u) ![v,w] -
   (fderiv Q (localTwoForm n η e) z v) ![u,w] +
   (fderiv Q (localTwoForm n η e) z w) ![u,v]=0
lemma bQ{n:ℕ}
 {X:Type} [iP X] [iY (fC n) X]
 {a:∀ x:X,TangentSpace (zC n) x [⋀^Fin 2]→L[Q] Q} (b:IsKahlerForm n a) :
 aV n a :=
 ⟨b.smooth,b.closed⟩
lemma aH(n:ℕ) (X:Type) [iP X]
 [iY (fC n) X] [jJ (zC n) ∞ X] :
 jJ (zR n) ∞ X:=by
 refine isManifold_of_contDiffOn (zR n) ∞ X fun e b he a => ?_
 have hc:=StructureGroupoid.compatible (contDiffGroupoid ∞ (zC n)) he a;rw[contDiffGroupoid,mem_groupoid_of_pregroupoid] at hc
 have h1:ContDiffOn J ∞ (e.symm ≫ₕ b) (e.symm ≫ₕ b).source:=by
  simpa only[contDiffPregroupoid,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,id_comp,comp_id,preimage_id_eq,id_eq,range_id,inter_univ] using hc.1
 simpa only[modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,id_comp,comp_id,preimage_id_eq,id_eq,range_id,inter_univ] using
  h1.restrict_scalars Q
lemma bU{n:ℕ} {E:Type*} [jX E] [NormedSpace Q E]
 {X:Type} [iP X] [iY (fC n) X]
 [jJ (zC n) ∞ X]
 (o:∀ x:X,TangentSpace (zC n) x [⋀^Fin 2]→L[Q] Q)
 {e:OpenPartialHomeomorph X (fC n)} (he:e∈atlas (fC n) X)
 {f:E->X} {p:E} (j:f p∈e.source)
 (hf:il 𝓘(Q,E) (zR n) f p) (u v:E) :
 o (f p) ![mfderiv 𝓘(Q,E) (zR n) f p u,mfderiv 𝓘(Q,E) (zR n) f p v] =
  (localTwoForm n o e (e (f p)))
   ![fderiv Q (e∘f) p u,fderiv Q (e∘f) p v]:=by
 have : jJ (zR n) ∞ X:=aH n X
 have d:il (zC n) (zC n) e.symm (e (f p)) :=((contMDiffOn_symm_of_mem_maximalAtlas (n:=∞)
   (ib he)).mdifferentiableOn (by simp)).mdifferentiableAt
   (e.open_target.mem_nhds (e.map_source j))
 have c:il (zR n) (zR n) e.symm (e (f p)) :=((contMDiffOn_symm_of_mem_maximalAtlas (I:=(zR n)) (n:=∞)
   (ib he)).mdifferentiableOn (by simp)).mdifferentiableAt
   (e.open_target.mem_nhds (e.map_source j))
 have r:il (zR n) (zR n) e (f p) :=((contMDiffOn_of_mem_maximalAtlas (I:=(zR n)) (n:=∞)
   (ib he)).mdifferentiableOn (by simp)).mdifferentiableAt
   (e.open_source.mem_nhds j)
 have h:(mfderiv (zC n) (zC n) e.symm (e (f p))).restrictScalars Q =
  mfderiv (zR n) (zR n) e.symm (e (f p)):=by
  ext w
  have t:ij J (chartAt (fC n) (e.symm (e (f p)))∘e.symm) (e (f p)) :=(Exists.choose_spec d.2).differentiableWithinAt.differentiableAt (by simp[chartAt_self_eq,mfld_simps])
  have h1:(mfderiv (zC n) (zC n) e.symm (e (f p)) w:Fin n->J) =
   fderiv J (chartAt (fC n) (e.symm (e (f p)))∘e.symm) (e (f p)) w:=by
   simp[mfderiv,d,writtenInExtChartAt,mfld_simps];rfl
  have h2:(mfderiv (zR n) (zR n) e.symm (e (f p)) w:Fin n->J) =
   fderiv Q (chartAt (fC n) (e.symm (e (f p)))∘e.symm) (e (f p)) w:=by
   simp[mfderiv,c,writtenInExtChartAt,mfld_simps];rfl
  change(mfderiv (zC n) (zC n) e.symm (e (f p)) w:Fin n->J) =
   (mfderiv (zR n) (zR n) e.symm (e (f p)) w:Fin n->J)
  rw[h1,h2,(t.hasFDerivAt.restrictScalars Q).fderiv];rfl
 have g:il 𝓘(Q,E) (zR n) (e∘f) p:=r.comp p hf
 have i:mfderiv 𝓘(Q,E) (zR n) f p =
  (mfderiv (zR n) (zR n) e.symm (e (f p))).comp
   (fderiv Q (e∘f) p):=by
  have s:f =ᶠ[𝓝 p] (e.symm∘(e∘f)) :=iT (hf.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds j))
    fun q hq=>(e.left_inv hq).symm
  have h1:mfderiv 𝓘(Q,E) (zR n) f p =
   mfderiv 𝓘(Q,E) (zR n) (e.symm∘(e∘f)) p :=
   s.mfderiv_eq
  have l:ij Q (e∘f) p :=(Exists.choose_spec g.2).differentiableWithinAt.differentiableAt (by simp[chartAt_self_eq,mfld_simps])
  rw[h1,i2 p c g];congr 1;exact az l
 unfold localTwoForm
 rw[h];have m:e.symm (e (f p))=f p:=e.left_inv j
 have hu:mfderiv 𝓘(Q,E) (zR n) f p u =
  (mfderiv (zR n) (zR n) e.symm (e (f p))) (fderiv Q (e∘f) p u) :=
  iZ (fun L=>L u) i
 have hv:mfderiv 𝓘(Q,E) (zR n) f p v =
  (mfderiv (zR n) (zR n) e.symm (e (f p))) (fderiv Q (e∘f) p v) :=
  iZ (fun L=>L v) i
 symm
 have y:((o (e.symm (e (f p)))).compContinuousLinearMap
  (mfderiv (zR n) (zR n) e.symm (e (f p))))
  ![fderiv Q (e∘f) p u,fderiv Q (e∘f) p v] =
  (o (e.symm (e (f p)))) ![(mfderiv (zR n) (zR n) e.symm (e (f p)))
   (fderiv Q (e∘f) p u),
   (mfderiv (zR n) (zR n) e.symm (e (f p)))
    (fderiv Q (e∘f) p v)]:=iZ (o (e.symm (e (f p)))) (by ext k;fin_cases k<;>rfl)
 refine y.trans ?_
 rw[←hu,←hv]
 generalize e.symm (e (f p))=q,mfderiv 𝓘(Q,E) (zR n) f p u=a,mfderiv 𝓘(Q,E) (zR n) f p v=b at m ⊢
 subst m;rfl
def a7(m n:ℕ)
 {X:Type} [iP X] [iY (fC m) X]
 {Y:Type} [iP Y] [iY (fC n) Y]
 (f:X->Y) (a:∀ y:Y,TangentSpace (zC n) y [⋀^Fin 2]→L[Q] Q)
 (x:X):TangentSpace (zC m) x [⋀^Fin 2]→L[Q] Q :=
 (a (f x)).compContinuousLinearMap (mfderiv (zR m) (zR n) f x)
lemma bZ{m n:ℕ}
 {X:Type} [iP X] [iY (fC m) X]
 [jJ (zC m) ∞ X]
 {Y:Type} [iP Y] [iY (fC n) Y]
 [jJ (zC n) ∞ Y]
 {f:X->Y} (hf:ContMDiff (zR m) (zR n) ∞ f)
 {q:∀ y:Y,TangentSpace (zC n) y [⋀^Fin 2]→L[Q] Q}
 (B:aV n q) :
 aV m (a7 m n f q):=by
 have : jJ (zR m) ∞ X:=aH m X;have : jJ (zR n) ∞ Y:=aH n Y
 have x:∀(e:OpenPartialHomeomorph X (fC m)),e∈atlas (fC m) X ->∀ b∈e.target,let j:=chartAt (fC n) (f (e.symm b))
  let U:Set (fC m):=e.target∩(f∘e.symm) ⁻¹' j.source;let F:(fC m)->(fC n):=j∘f∘e.symm
  IsOpen U/\b∈U/\ContDiffOn Q ∞ F U/\Set.MapsTo F U j.target ∧
   ∀ z∈U,localTwoForm m (a7 m n f q) e z =
    (localTwoForm n q j (F z)).compContinuousLinearMap (fderiv Q F z):=by
  intro e he b g j U F;have l:ContMDiffOn (zR m) (zR m) ∞ e.symm e.target :=contMDiffOn_symm_of_mem_maximalAtlas (ib he);have C:ContMDiffOn (zR m) (zR n) ∞ (f∘e.symm) e.target :=hf.comp_contMDiffOn l;have t:IsOpen U:=C.continuousOn.isOpen_inter_preimage e.open_target j.open_source;have c:b∈U:=⟨g,mem_chart_source (fC n) _⟩;have K:ContMDiffOn (zR n) (zR n) ∞ j j.source :=contMDiffOn_of_mem_maximalAtlas (ib (chart_mem_atlas _ _));have k:ContDiffOn Q ∞ F U :=(K.comp (C.mono jI) je).contDiffOn;have h:Set.MapsTo F U j.target:=fun z hz=>j.map_source hz.2
  refine⟨t,c,k,h,fun z hz => ?_⟩
  ext v
  have A:∀(M:(fC m) [⋀^Fin 2]→L[Q] Q),M v=M ![v 0,v 1]:=fun M=>by
   congr 1;ext a;fin_cases a<;>rfl
  rw[A,A]
  have i:il (zC m) (zC m) e.symm z :=((contMDiffOn_symm_of_mem_maximalAtlas (I:=(zC m)) (n:=∞)
    (ib he)).mdifferentiableOn (by simp)).mdifferentiableAt
    (e.open_target.mem_nhds hz.1)
  have d:il (zR m) (zR m) e.symm z :=(l.mdifferentiableOn (by simp)).mdifferentiableAt (e.open_target.mem_nhds hz.1)
  have r:(mfderiv (zC m) (zC m) e.symm z).restrictScalars Q =
   mfderiv (zR m) (zR m) e.symm z:=by
   ext w
   have H:ij J (chartAt (fC m) (e.symm z)∘e.symm) z :=(Exists.choose_spec i.2).differentiableWithinAt.differentiableAt (by simp[chartAt_self_eq,mfld_simps])
   have h1:(mfderiv (zC m) (zC m) e.symm z w:Fin m->J) =
    fderiv J (chartAt (fC m) (e.symm z)∘e.symm) z w:=by
    simp[mfderiv,i,writtenInExtChartAt,mfld_simps];rfl
   have h2:(mfderiv (zR m) (zR m) e.symm z w:Fin m->J) =
    fderiv Q (chartAt (fC m) (e.symm z)∘e.symm) z w:=by
    simp[mfderiv,d,writtenInExtChartAt,mfld_simps];rfl
   change(mfderiv (zC m) (zC m) e.symm z w:Fin m->J) =
    (mfderiv (zR m) (zR m) e.symm z w:Fin m->J)
   rw[h1,h2,(H.hasFDerivAt.restrictScalars Q).fderiv];rfl
  have s:il (zR m) (zR n) f (e.symm z) :=(hf.mdifferentiable (by simp)) (e.symm z)
  have o:=(i2 z s d).symm
  unfold localTwoForm a7
  rw[r]
  have h1:=bU q (chart_mem_atlas (fC n) (f (e.symm b)))
   (f:=f∘e.symm) (p:=z) hz.2 (s.comp z d) (v 0) (v 1)
  have h0:mfderiv (zR m) (zR n) (f∘e.symm) z (v 0) =
   mfderiv (zR m) (zR n) f (e.symm z)
    (mfderiv (zR m) (zR m) e.symm z (v 0)):=iZ (fun L=>L (v 0)) o.symm
  have h2:mfderiv (zR m) (zR n) (f∘e.symm) z (v 1) =
   mfderiv (zR m) (zR n) f (e.symm z)
    (mfderiv (zR m) (zR m) e.symm z (v 1)):=iZ (fun L=>L (v 1)) o.symm
  have G:(((q (f (e.symm z))).compContinuousLinearMap
   (mfderiv (zR m) (zR n) f (e.symm z))).compContinuousLinearMap
   (mfderiv (zR m) (zR m) e.symm z)) v =
   (q (f (e.symm z))) ![mfderiv (zR m) (zR n) (f∘e.symm) z (v 0),mfderiv (zR m) (zR n) (f∘e.symm) z (v 1)]:=by
   rw[h0,h2];exact iZ (q (f (e.symm z))) (by ext a;fin_cases a<;>rfl)
  have E:=iZ (localTwoForm n q (chartAt (fC n) (f (e.symm b)))
   ((chartAt (fC n) (f (e.symm b))∘(f∘e.symm)) z))
   (show ![fderiv Q (chartAt (fC n) (f (e.symm b))∘(f∘e.symm)) z (v 0),fderiv Q (chartAt (fC n) (f (e.symm b))∘(f∘e.symm)) z (v 1)] =
    fderiv Q (chartAt (fC n) (f (e.symm b))∘(f∘e.symm)) z∘v by
     ext a;fin_cases a<;>rfl)
  exact(iZ _ (by ext a;fin_cases a<;>rfl)).symm.trans
   ((G.trans h1).trans (E.trans (iZ _ (by ext a;fin_cases a<;>rfl))))
 refine⟨?_,?_⟩
 · intro e he b g
   obtain⟨D,c,k,h,heq⟩:=x e he b g
   have O:=cf D
    (B.smooth _ (chart_mem_atlas _ _)) k h
   exact((O.congr heq).contDiffAt (D.mem_nhds c)).contDiffWithinAt
 · intro e he b g u v w
   obtain⟨D,c,k,h,heq⟩:=x e he b g
   set j:=chartAt (fC n) (f (e.symm b))
   have N:localTwoForm m (a7 m n f q) e =ᶠ[𝓝 b]
    fun z=>(localTwoForm n q j ((j∘f∘e.symm) z)).compContinuousLinearMap
     (fderiv Q (j∘f∘e.symm) z) :=
    iT (D.mem_nhds c) heq
   rw[N.fderiv_eq]
   exact cY D j.open_target
    ((B.smooth j (chart_mem_atlas _ _)).of_le (WithTop.coe_le_coe.mpr le_top))
    (k.of_le (WithTop.coe_le_coe.mpr le_top)) h
    (B.closed j (chart_mem_atlas _ _)) c u v w
structure aO(n:ℕ) (X:Type) [iP X] [iY (fC n) X] where
 g0:J->X
 gInf:J->X
 gx:ContMDiffOn iR (zR n) ∞ g0 (ball 0 (9/8))
 gl:ContMDiffOn iR (zR n) ∞ gInf (ball 0 (9/8))
 glue:∀ z:J,‖z‖=1->gInf z⁻¹=g0 z
def aO.comp{m n:ℕ}
 {X:Type} [iP X] [iY (fC m) X]
 {Y:Type} [iP Y] [iY (fC n) Y]
 (a:aO m X) (f:X->Y)
 (hf:ContMDiff (zR m) (zR n) ∞ f):aO n Y where
 g0:=f∘a.g0
 gInf:=f∘a.gInf
 gx:=hf.comp_contMDiffOn a.gx
 gl:=hf.comp_contMDiffOn a.gl
 glue z hz:=by simp[a.glue z hz]
def aF(n:ℕ)
 {X:Type} [iP X] [iY (fC n) X]
 (a:∀ x:X,TangentSpace (zC n) x [⋀^Fin 2]→L[Q] Q)
 (g:J->X) (z:J):Q :=
 a (g z) ![mfderiv iR (zR n) g z (1:J),mfderiv iR (zR n) g z I]
def bA(n:ℕ)
 {X:Type} [iP X] [iY (fC n) X]
 (a:∀ x:X,TangentSpace (zC n) x [⋀^Fin 2]→L[Q] Q)
 (g:J->X) (r:Q):Q :=
 ∫ p in aL 0 r,aF n a g (aC p)
def ab(n:ℕ)
 {X:Type} [iP X] [iY (fC n) X]
 (a:∀ x:X,TangentSpace (zC n) x [⋀^Fin 2]→L[Q] Q)
 (b:aO n X):Q :=
 bA n a b.g0 1+bA n a b.gInf 1
lemma aY{n:ℕ}
 {X:Type} [iP X] [iY (fC n) X]
 [jJ (zC n) ∞ X]
 {h:∀ x:X,TangentSpace (zC n) x [⋀^Fin 2]→L[Q] Q}
 (k:aV n h) {g:J->X} {U:Set J} (l:IsOpen U)
 (hg:ContMDiffOn iR (zR n) ∞ g U) :
 ContinuousOn (aF n h g) U:=by
 have : jJ (zR n) ∞ X:=aH n X;intro c i
 refine lr ?_
 let e:=chartAt (fC n) (g c);let W:Set J:=U∩g ⁻¹' e.source;have o:IsOpen W:=hg.continuousOn.isOpen_inter_preimage l e.open_source;have b:c∈W:=⟨i,mem_chart_source _ _⟩;have he:ContMDiffOn (zR n) (zR n) ∞ e e.source :=contMDiffOn_of_mem_maximalAtlas (ib (chart_mem_atlas _ _));have j:ContDiffOn Q ∞ (e∘g) W :=(he.comp (hg.mono jI) je).contDiffOn;have d:ContinuousOn (fderiv Q (e∘g)) W :=(j.fderiv_of_isOpen o (m:=∞) (by norm_cast)).continuousOn
 have a:ContinuousOn (fun z=>localTwoForm n h e ((e∘g) z)) W :=(k.smooth e (chart_mem_atlas _ _)).continuousOn.comp j.continuousOn
   fun z hz=>e.map_source hz.2
 have f:ContinuousOn (fun z:J =>(localTwoForm n h e ((e∘g) z)) ![fderiv Q (e∘g) z 1,fderiv Q (e∘g) z I]) W :=(((bO (fC n)).continuous.comp_continuousOn a).clm_apply
   (d.clm_apply kQ)).clm_apply (d.clm_apply kQ)
 have heq:∀ z∈W,aF n h g z =
  (localTwoForm n h e ((e∘g) z)) ![fderiv Q (e∘g) z 1,fderiv Q (e∘g) z I] :=
  fun z hz=>bU h (chart_mem_atlas _ _) hz.2
   ((hg.mdifferentiableOn (by simp)).mdifferentiableAt (l.mem_nhds hz.1)) (1:J) I
 exact(f.congr heq).continuousAt (o.mem_nhds b)
lemma bG{m n:ℕ}
 {X:Type} [iP X] [iY (fC m) X]
 [jJ (zC m) ∞ X]
 {Y:Type} [iP Y] [iY (fC n) Y]
 [jJ (zC n) ∞ Y]
 {f:X->Y} (hf:ContMDiff (zR m) (zR n) ∞ f)
 (d:∀ y:Y,TangentSpace (zC n) y [⋀^Fin 2]→L[Q] Q)
 (b:aO m X) :
 ab m (a7 m n f d) b=ab n d (b.comp f hf):=by
 have : jJ (zR m) ∞ X:=aH m X;have : jJ (zR n) ∞ Y:=aH n Y
 have a:∀(g:J->X),ContMDiffOn iR (zR m) ∞ g
  (ball 0 (9/8)) ->
  bA m (a7 m n f d) g 1=bA n d (f∘g) 1:=by
  intro g hg
  refine setIntegral_congr_fun (aE 0 1) fun p (hp:‖aC p-0‖<1) => ?_
  have hz:aC p∈ball (0:J) (9/8):=by
   simp only[iq,iQ];rw[ja] at hp;linarith
  have c:il iR (zR m) g (aC p) :=(hg.mdifferentiableOn (by simp)).mdifferentiableAt (isOpen_ball.mem_nhds hz)
  have e:il (zR m) (zR n) f (g (aC p)) :=(hf.mdifferentiable (by simp)) _
  simp only[aF,a7,comp_apply,i2 (aC p) e c]
  change(d (f (g (aC p)))) (mfderiv (zR m) (zR n) f (g (aC p))∘_)=_
  congr 1;ext k;fin_cases k<;>rfl
 exact congrArg₂ (· + ·) (a b.g0 b.gx) (a b.gInf b.gl)
lemma d4{n:ℕ}
 {X:Type} [iP X] [iY (fC n) X]
 [jJ (zC n) ∞ X]
 {a:∀ x:X,TangentSpace (zC n) x [⋀^Fin 2]→L[Q] Q} (q:IsKahlerForm n a)
 (b:aO n X)
 (l:ContMDiffOn iC (zC n) ∞ b.g0 (ball 0 (9/8)))
 (k:ContMDiffOn iC (zC n) ∞ b.gInf (ball 0 (9/8)))
 (v:mfderiv iC (zC n) b.g0 0 (1:J)≠0) :
 0<ab n a b:=by
 have : jJ (zR n) ∞ X:=aH n X
 have e:∀(g:J->X),ContMDiffOn iC (zC n) ∞ g
  (ball 0 (9/8))->∀ z∈ball (0:J) (9/8),
  mfderiv iR (zR n) g z =
   (mfderiv iC (zC n) g z).restrictScalars Q:=by
  intro g hg z hz;have r:il iC (zC n) g z :=(hg.mdifferentiableOn (by simp)).mdifferentiableAt (isOpen_ball.mem_nhds hz)
  have t:ij J (chartAt (fC n) (g z)∘g) z :=(Exists.choose_spec r.2).differentiableWithinAt.differentiableAt (by simp[chartAt_self_eq,mfld_simps])
  have G:il iR (zR n) g z :=⟨r.continuousAt.continuousWithinAt,(t.hasFDerivAt.restrictScalars Q).differentiableAt.differentiableWithinAt⟩;ext w
  have h1:(mfderiv iC (zC n) g z w:Fin n->J) =
   fderiv J (chartAt (fC n) (g z)∘g) z w:=by
   simp[mfderiv,r,writtenInExtChartAt,mfld_simps];rfl
  have h2:(mfderiv iR (zR n) g z w:Fin n->J) =
   fderiv Q (chartAt (fC n) (g z)∘g) z w:=by
   simp[mfderiv,G,writtenInExtChartAt,mfld_simps];rfl
  change(mfderiv iR (zR n) g z w:Fin n->J) =
   (mfderiv iC (zC n) g z w:Fin n->J)
  rw[h2,h1,(t.hasFDerivAt.restrictScalars Q).fderiv];rfl
 have u:∀(g:J->X),ContMDiffOn iC (zC n) ∞ g
  (ball 0 (9/8))->∀ z∈ball (0:J) (9/8),
  0<=aF n a g z:=by
  intro g hg z hz;simp only[aF,e g hg z hz];change 0<=a (g z) ![mfderiv iC (zC n) g z (1:J),mfderiv iC (zC n) g z (I:J)]
  have B:mfderiv iC (zC n) g z (I:J) =
   I•mfderiv iC (zC n) g z (1:J):=by
   have:=(mfderiv iC (zC n) g z).map_smul I (1:J)
   exact(iZ (mfderiv iC (zC n) g z) (jj I).symm).trans this
  rw[B]
  by_cases h0:mfderiv iC (zC n) g z (1:J)=0
  · rw[h0,ku]
    exact((a (g z)).toAlternatingMap.map_eq_zero_of_eq ![0,0] (i:=0) (j:=1) rfl (by omega)).ge
  · exact(q.pos (g z) _ h0).le
 have d:=bQ q;have h2:0<=bA n a b.gInf 1 :=setIntegral_nonneg (aE 0 1) fun p (hp:‖aC p-0‖<1) =>u b.gInf k (aC p) (by simp[mem_ball,dist_zero_right];rw[ja] at hp;linarith)
 have h1:0<bA n a b.g0 1:=by
  have f:0<aF n a b.g0 0:=by
   have E:(0:J)∈ball (0:J) (9/8):=jE (by norm_num)
   simp only[aF,e b.g0 l 0 E];change 0<a (b.g0 0) ![mfderiv iC (zC n) b.g0 0 (1:J),mfderiv iC (zC n) b.g0 0 (I:J)]
   have B:mfderiv iC (zC n) b.g0 0 (I:J) =
    I•mfderiv iC (zC n) b.g0 0 (1:J):=by
    have:=(mfderiv iC (zC n) b.g0 0).map_smul I (1:J)
    exact(iZ (mfderiv iC (zC n) b.g0 0) (jj I).symm).trans this
   rw[B];exact q.pos _ _ v
  have h:ContinuousOn (fun p:Q×Q=>aF n a b.g0 (aC p))
   (aL 0 (9/8)) :=
   (aY d iv b.gx).comp
    aQ.continuousOn fun p (hp:‖aC p-0‖<9/8) =>by simpa[mem_ball,dist_zero_right] using hp
  have m:IntegrableOn (fun p:Q×Q=>aF n a b.g0 (aC p)) (aL 0 1):=by
   have F:IsCompact (closedBall (0:J) 1):=io 0 1
   obtain⟨M,H⟩:=F.exists_bound_of_continuousOn
    ((aY d iv b.gx).mono
     (ii (by norm_num)))
   have : IsFiniteMeasure (volume.restrict (aL 0 1)) :=⟨by simp only[jw];exact am 0 1⟩
   refine(integrable_const M).mono'
    ((h.mono fun p (hp:‖aC p-0‖<1) =>show ‖aC p-0‖<9/8 by linarith).aestronglyMeasurable (aE 0 1))
    ?_
   filter_upwards[ae_restrict_mem (aE 0 1)] with p (hp:‖aC p-0‖<1)
   exact H _ (by simp only[jK,iQ];rw[ja] at hp;exact hp.le)
  have s:((0:Q),(0:Q))∈aL 0 1:=by simp[aL,aC]
  obtain⟨y,A,c⟩:∃ y>0,ball ((0:Q),(0:Q)) y ⊆
   aL 0 1∩{p | aF n a b.g0 (aC p)>aF n a b.g0 0/2}:=by
   have C:ContinuousAt (fun p:Q×Q=>aF n a b.g0 (aC p)) (0,0) :=h.continuousAt ((dv 0 (9/8)).mem_nhds (by simp[aL,aC]))
   have D:{p:Q×Q | aF n a b.g0 (aC p)>aF n a b.g0 0/2} ∈
    𝓝 ((0:Q),(0:Q)) :=
    C.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by simpa[aC] using ln f))
   exact Metric.mem_nhds_iff.mp (inter_mem ((dv 0 1).mem_nhds s) D)
  let o:=ball ((0:Q),(0:Q)) y
  calc
   (0:Q)<(volume o).toReal*(aF n a b.g0 0/2) :=lc (ENNReal.toReal_pos (measure_ball_pos volume _ A).ne'
     (jT (measure_mono (fun p hp=>(c hp).1))
      (am 0 1)).ne) (j4 f)
   _=∫ _ in o,(aF n a b.g0 0/2):=by simp[Measure.real_def]
   _<=∫ p in o,aF n a b.g0 (aC p) :=setIntegral_mono_on
       (integrableOn_const (jT (measure_mono (fun p hp=>(c hp).1))
        (am 0 1)).ne)
       (m.mono_set fun p hp=>(c hp).1) isOpen_ball.measurableSet
       fun p hp=>le_of_lt (c hp).2
   _<=bA n a b.g0 1 :=setIntegral_mono_set m
       (ae_restrict_of_forall_mem (aE 0 1) fun p (hp:‖aC p-0‖<1) =>u b.g0 l (aC p)
         (by simp[mem_ball,dist_zero_right];rw[ja] at hp;linarith))
       (ae_of_all _ fun p hp=>(c hp).1)
 unfold ab;linarith
lemma fh{E:Type*} [jX E] [NormedSpace Q E]
 (α:E [⋀^Fin 2]→L[Q] Q) (a b c d:Q) (u v:E) :
 α ![a•u+b•v,c•u+d•v]=(a*d-b*c)*α ![u,v]:=by
 have l:α ![u,u]=0:=α.map_eq_zero_of_eq ![u,u] (i:=0) (j:=1) rfl lw;have m:α ![v,v]=0:=α.map_eq_zero_of_eq ![v,v] (i:=0) (j:=1) rfl lw
 have hl:∀(e f:Q) (w:E),α ![e•u+f•v,w]=e*α ![u,w]+f*α ![v,w] :=fun e f w=>by
   have h:![e•u+f•v,w]=Function.update ![0,w] 0 (e•u+f•v):=by
    ext k;fin_cases k<;>rfl
   rw[h,α.map_update_add,α.map_update_smul,α.map_update_smul,smul_eq_mul,smul_eq_mul]
   exact congrArg₂ (· + ·) (iZ (e * ·) (iZ α (by ext k;fin_cases k<;>rfl)))
    (iZ (f * ·) (iZ α (by ext k;fin_cases k<;>rfl)))
 have g:∀ x y:E,α ![y,x] = -α ![x,y]:=fun x y =>(iZ α (by ext k;fin_cases k<;>rfl)).trans
   (α.toAlternatingMap.map_swap ![x,y] lw)
 have hr:∀ w:E,α ![w,c•u+d•v]=c*α ![w,u]+d*α ![w,v]:=fun w=>by
  rw[g,hl,g w u,g w v];ring
 rw[hl,hr,hr,l,m,g u v];ring
lemma cV{n:ℕ}
 {X:Type} [iP X] [iY (fC n) X]
 [jJ (zC n) ∞ X]
 {η:∀ x:X,TangentSpace (zC n) x [⋀^Fin 2]→L[Q] Q}
 (ho:aV n η) {G:Q×J->X} {ε:Q} (mm:0<ε)
 (hG:ContMDiffOn 𝓘(Q,Q×J) (zR n) ∞ G
  (Ioo (-ε) (1+ε)×ˢball 0 (9/8))) :
 let P:(Fin 3->Q)->X:=fun q =>G (q 0,(q 1:J)*exp ((q 2:J)*I))
 let bdry:Q->Q->Q:=fun s d =>η (P ![s,1,d])
   ![mfderiv 𝓘(Q,Fin 3->Q) (zR n) P ![s,1,d] ![1,0,0],mfderiv 𝓘(Q,Fin 3->Q) (zR n) P ![s,1,d] ![0,0,1]]
 bA n η (fun z=>G (1,z)) 1-bA n η (fun z=>G (0,z)) 1 =
  ∫ s in(0:Q)..1,∫ d in(-rP)..Real.pi,bdry s d:=by
 have : jJ (zR n) ∞ X:=aH n X;intro P bdry;let e9:(Fin 3->Q)->Q×J:=fun q=>(q 0,(q 1:J)*exp ((q 2:J)*I));let C:Set (Fin 3->Q) :={q | q 0∈Ioo (-ε) (1+ε) /\ |q 1| < 9/8}
 have l:IsOpen C :=(isOpen_Ioo.preimage (jb 0)).inter
   (isOpen_lt (continuous_abs.comp (jb 1)) ix)
 have e3:ContDiff Q ∞ e9:=by
  refine(ie Q Q 0).prodMk ?_
  exact(ofRealCLM.contDiff.comp (ie Q Q 1)).mul
   (((ofRealCLM.contDiff.comp (ie Q Q 2)).mul iX).cexp)
 have hy:Set.MapsTo e9 C (Ioo (-ε) (1+ε)×ˢball 0 (9/8)):=by
  rintro q ⟨eB,hq1⟩
  refine⟨eB,?_⟩
  simp only[e9,iq,iQ,jL,norm_real,Real.norm_eq_abs,jG,jj];exact hq1
 have H:ContMDiffOn 𝓘(Q,Fin 3->Q) (zR n) ∞ P C :=hG.comp e3.contMDiff.contMDiffOn hy;let e0:Fin 3->Q:=![1,0,0];let e1:Fin 3->Q:=![0,1,0];let e2:Fin 3->Q:=![0,0,1];let A:(Fin 3->Q)->Fin 3->Fin 3->Q:=fun q i j =>η (P q) ![mfderiv 𝓘(Q,Fin 3->Q) (zR n) P q (![e0,e1,e2] i),mfderiv 𝓘(Q,Fin 3->Q) (zR n) P q (![e0,e1,e2] j)]
 have o:∀ i j:Fin 3,ContDiffOn Q ∞ (fun q=>A q i j) C:=by
  intro i j hl hn;let e:=chartAt (fC n) (P hl);let W:Set (Fin 3->Q):=C∩P ⁻¹' e.source;have hW:IsOpen W:=H.continuousOn.isOpen_inter_preimage l e.open_source;have g3:hl∈W:=⟨hn,mem_chart_source _ _⟩;have he:ContMDiffOn (zR n) (zR n) ∞ e e.source :=contMDiffOn_of_mem_maximalAtlas (ib (chart_mem_atlas _ _));have g4:ContDiffOn Q ∞ (e∘P) W :=(he.comp (H.mono jI) je).contDiffOn;have hj:ContDiffOn Q ∞ (fderiv Q (e∘P)) W :=g4.fderiv_of_isOpen hW (m:=∞) (by norm_cast)
  have hZ:ContDiffOn Q ∞ (fun q=>localTwoForm n η e ((e∘P) q)) W :=(ho.smooth e (chart_mem_atlas _ _)).comp g4 fun q hq=>e.map_source hq.2
  have mj:ContDiffOn Q ∞ (fun q =>(localTwoForm n η e ((e∘P) q))
    ![fderiv Q (e∘P) q (![e0,e1,e2] i),fderiv Q (e∘P) q (![e0,e1,e2] j)]) W :=
   (((bO (fC n)).contDiff.comp_contDiffOn hZ).clm_apply
    (hj.clm_apply jN)).clm_apply (hj.clm_apply jN)
  have heq:∀ q∈W,A q i j=(localTwoForm n η e ((e∘P) q))
   ![fderiv Q (e∘P) q (![e0,e1,e2] i),fderiv Q (e∘P) q (![e0,e1,e2] j)] :=
   fun q hq=>bU η (chart_mem_atlas _ _) hq.2
    ((H.mdifferentiableOn (by simp)).mdifferentiableAt (l.mem_nhds hq.1)) _ _
  exact((mj.congr heq).contDiffAt (hW.mem_nhds g3)).contDiffWithinAt
 have d3:∀ q∈C,deriv (fun s=>A ![s,q 1,q 2] 1 2) (q 0) -
   deriv (fun g=>A ![q 0,g,q 2] 0 2) (q 1) +
   deriv (fun d=>A ![q 0,q 1,d] 0 1) (q 2)=0:=by
  intro q hq;let e:=chartAt (fC n) (P q);let W:Set (Fin 3->Q):=C∩P ⁻¹' e.source;have hW:IsOpen W:=H.continuousOn.isOpen_inter_preimage l e.open_source;have hB:q∈W:=⟨hq,mem_chart_source _ _⟩;have he:ContMDiffOn (zR n) (zR n) ∞ e e.source :=contMDiffOn_of_mem_maximalAtlas (ib (chart_mem_atlas _ _));have g4:ContDiffOn Q ∞ (e∘P) W :=(he.comp (H.mono jI) je).contDiffOn;let β:(Fin 3->Q)->(Fin 3->Q) [⋀^Fin 2]→L[Q] Q:=fun x =>(localTwoForm n η e ((e∘P) x)).compContinuousLinearMap (fderiv Q (e∘P) x)
  have N:∀ x∈W,∀ i j:Fin 3,A x i j=β x ![![e0,e1,e2] i,![e0,e1,e2] j] :=fun x hx i j=>(bU η (chart_mem_atlas _ _) hx.2
    ((H.mdifferentiableOn (by simp)).mdifferentiableAt (l.mem_nhds hx.1))
    (![e0,e1,e2] i) (![e0,e1,e2] j)).trans
    (iZ (localTwoForm n η e (e (P x))) (by ext a;fin_cases a<;>rfl))
  have ct:=cY hW e.open_target
   ((ho.smooth e (chart_mem_atlas _ _)).of_le (WithTop.coe_le_coe.mpr le_top))
   (g4.of_le (WithTop.coe_le_coe.mpr le_top)) (fun x hx=>e.map_source hx.2)
   (ho.closed e (chart_mem_atlas _ _)) hB e0 e1 e2
  have it:ij Q β q:=by
   let w01:(Fin 3->Q) [⋀^Fin 2]→L[Q] Q :={
     toFun:=fun v=>v 0 0*v 1 1-v 1 0*v 0 1
     map_update_add':=fun v a x y=>by fin_cases a<;>simp[Function.update]<;>ring
     map_update_smul':=fun v a c x=>by fin_cases a<;>simp[Function.update]<;>ring
     cont:=by fun_prop
     map_eq_zero_of_eq':=fun v a b h e7=>by
      fin_cases a<;>fin_cases b <;>
       first | exact absurd rfl e7 | (dsimp at h;rw[h];ring)}
   let w02:(Fin 3->Q) [⋀^Fin 2]→L[Q] Q :={
     toFun:=fun v=>v 0 0*v 1 2-v 1 0*v 0 2
     map_update_add':=fun v a x y=>by fin_cases a<;>simp[Function.update]<;>ring
     map_update_smul':=fun v a c x=>by fin_cases a<;>simp[Function.update]<;>ring
     cont:=by fun_prop
     map_eq_zero_of_eq':=fun v a b h e7=>by
      fin_cases a<;>fin_cases b <;>
       first | exact absurd rfl e7 | (dsimp at h;rw[h];ring)}
   let w12:(Fin 3->Q) [⋀^Fin 2]→L[Q] Q :={
     toFun:=fun v=>v 0 1*v 1 2-v 1 1*v 0 2
     map_update_add':=fun v a x y=>by fin_cases a<;>simp[Function.update]<;>ring
     map_update_smul':=fun v a c x=>by fin_cases a<;>simp[Function.update]<;>ring
     cont:=by fun_prop
     map_eq_zero_of_eq':=fun v a b h e7=>by
      fin_cases a<;>fin_cases b <;>
       first | exact absurd rfl e7 | (dsimp at h;rw[h];ring)}
   have e6:∀ x∈W,β x=A x 0 1•w01+A x 0 2•w02+A x 1 2•w12:=by
    intro x hx;ext v
    rw[N x hx 0 1,N x hx 0 2,N x hx 1 2];set O:=β x
    have hu:∀ u:Fin 3->Q,u=u 0•e0+u 1•e1+u 2•e2:=fun u=>by
     ext k;fin_cases k<;>simp[e0,e1,e2]
    have hU:O v=O ![v 0,v 1]:=by congr 1;ext a;fin_cases a<;>rfl
    have V:∀ a b:Fin 3->Q,O ![b,a] = -O ![a,b]:=fun a b=>by
     have:=O.toAlternatingMap.map_swap ![a,b] (show(0:Fin 2)≠1 by omega)
     exact(iZ O (by ext k;fin_cases k<;>rfl)).trans this
    have c0:∀ a:Fin 3->Q,O ![a,a]=0:=fun a =>O.toAlternatingMap.map_eq_zero_of_eq ![a,a] (i:=0) (j:=1) rfl (by omega)
    have cs:∀ a b c:Fin 3->Q,∀ r s:Q,
     O ![r•a+s•b,c]=r*O ![a,c]+s*O ![b,c]:=fun a b c r s=>by
     have : ![r•a+s•b,c]=Function.update ![0,c] 0 (r•a+s•b):=by
      ext k;fin_cases k<;>rfl
     rw[this,O.map_update_add,O.map_update_smul,O.map_update_smul];simp only[smul_eq_mul]
     exact congrArg₂ (· + ·) (iZ (r * ·) (iZ O (by ext k;fin_cases k<;>rfl)))
      (iZ (s * ·) (iZ O (by ext k;fin_cases k<;>rfl)))
    have me:∀ a b c:Fin 3->Q,∀ r s:Q,
     O ![a,r•b+s•c]=r*O ![a,b]+s*O ![a,c]:=fun a b c r s=>by
     rw[V,cs,V b a,V c a];ring
    have l6:∀ r0 r1 r2:Q,∀ c:Fin 3->Q,O ![r0•e0+r1•e1+r2•e2,c] =
      r0*O ![e0,c]+r1*O ![e1,c]+r2*O ![e2,c]:=fun r0 r1 r2 c=>by
     have:=cs (r0•e0+r1•e1) e2 c 1 r2
     simp only[ju,jm] at this;rw[this,cs]
    have h5:∀ a:Fin 3->Q,∀ r0 r1 r2:Q,O ![a,r0•e0+r1•e1+r2•e2] =
      r0*O ![a,e0]+r1*O ![a,e1]+r2*O ![a,e2]:=fun a r0 r1 r2=>by
     rw[V,l6,V e0,V e1,V e2];ring
    rw[hU,hu (v 0),l6,hu (v 1),h5,h5,h5,c0,c0,c0,V e1 e0,V e2 e0,V e2 e1];have hV:A x 0 1=O ![e0,e1]:=N x hx 0 1;have hS:A x 0 2=O ![e0,e2]:=N x hx 0 2;have hL:A x 1 2=O ![e1,e2]:=N x hx 1 2
    trans (A x 0 1*(v 0 0*v 1 1-v 1 0*v 0 1) +A x 0 2*(v 0 0*v 1 2-v 1 0*v 0 2) +A x 1 2*(v 0 1*v 1 2-v 1 1*v 0 2))
    · rw[hV,hS,hL,V e1 e0,V e2 e0,V e2 e1];ring
    · simp only[hV,hS,hL];rfl
   have hK:∀ i j,ij Q (fun x=>A x i j) q:=fun i j =>((o i j).differentiableOn (by simp)).differentiableAt (l.mem_nhds hq)
   exact((((hK 0 1).smul_const w01).add ((hK 0 2).smul_const w02)).add
    ((hK 1 2).smul_const w12)).congr_of_eventuallyEq
    (iT (hW.mem_nhds hB) fun x hx=>e6 x hx)
  have eK:∀(k i j:Fin 3) (c:Q->Fin 3->Q),c (q k)=q->HasDerivAt c (![e0,e1,e2] k) (q k) ->deriv (fun t=>A (c t) i j) (q k) =
    (fderiv Q β q (![e0,e1,e2] k)) ![![e0,e1,e2] i,![e0,e1,e2] j]:=by
   intro k i j c h4 l5
   let ev:((Fin 3->Q) [⋀^Fin 2]→L[Q] Q) →L[Q] Q :={
     toLinearMap :=
     {
      toFun:=fun O=>O ![![e0,e1,e2] i,![e0,e1,e2] j]
      map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
     cont:=continuous_eval_const _}
   have h1:HasDerivAt (fun t=>ev (β (c t)))
    ((fderiv Q β q (![e0,e1,e2] k)) ![![e0,e1,e2] i,![e0,e1,e2] j]) (q k):=by
    have hT:HasFDerivAt β (fderiv Q β (c (q k))) (c (q k)):=h4.symm▸it.hasFDerivAt
    have:=((ev.hasFDerivAt.comp (c (q k)) hT).comp_hasDerivAt (q k) l5)
    rw[h4] at this;exact this
   have l9:(fun t=>A (c t) i j) =ᶠ[𝓝 (q k)] fun t=>ev (β (c t)) :=iT (l5.continuousAt.preimage_mem_nhds (hW.mem_nhds (h4.symm▸hB)))
     fun t ht=>N (c t) ht i j
   exact(h1.congr_of_eventuallyEq l9).deriv
  have mf:HasDerivAt (fun s:Q=>(![s,q 1,q 2]:Fin 3->Q)) e0 (q 0):=by
   rw[hasDerivAt_pi];intro a;fin_cases a
   · exact i8 _
   · exact ig _ _
   · exact ig _ _
  have ha:HasDerivAt (fun g:Q=>(![q 0,g,q 2]:Fin 3->Q)) e1 (q 1):=by
   rw[hasDerivAt_pi];intro a;fin_cases a
   · exact ig _ _
   · exact i8 _
   · exact ig _ _
  have e4:HasDerivAt (fun d:Q=>(![q 0,q 1,d]:Fin 3->Q)) e2 (q 2):=by
   rw[hasDerivAt_pi];intro a;fin_cases a
   · exact ig _ _
   · exact ig _ _
   · exact i8 _
  have eB:(![q 0,q 1,q 2]:Fin 3->Q)=q:=by ext a;fin_cases a<;>rfl
  rw[eK 0 1 2 (fun s=>![s,q 1,q 2]) eB mf,eK 1 0 2 (fun g=>![q 0,g,q 2]) eB ha,eK 2 0 1 (fun d=>![q 0,q 1,d]) eB e4];exact ct
 let K:Set (Fin 3->Q) :={q | q 0∈Icc 0 1/\q 1∈Icc 0 1/\q 2∈Icc (-rP) rP}
 have B:K⊆C:=by
  rintro q ⟨h0,h1,_⟩
  exact⟨⟨by linarith [h0.1],by linarith [h0.2]⟩,
   by rw[lD h1.1];linarith [h1.2]⟩
 let d0:(Fin 3->Q)->Q:=fun q=>fderiv Q (fun x=>A x 1 2) q e0;let d1:(Fin 3->Q)->Q:=fun q=>fderiv Q (fun x=>A x 0 2) q e1;let d2:(Fin 3->Q)->Q:=fun q=>fderiv Q (fun x=>A x 0 1) q e2;have hr:ContinuousOn d0 C :=((o 1 2).fderiv_of_isOpen l (m:=∞) (by norm_cast)).continuousOn.clm_apply kQ
 have hD:ContinuousOn d1 C :=((o 0 2).fderiv_of_isOpen l (m:=∞) (by norm_cast)).continuousOn.clm_apply kQ
 have hF:ContinuousOn d2 C :=((o 0 1).fderiv_of_isOpen l (m:=∞) (by norm_cast)).continuousOn.clm_apply kQ
 have dz:∀ q∈C,HasDerivAt (fun s=>A ![s,q 1,q 2] 1 2) (d0 q) (q 0):=by
  intro q hq
  have hc:HasDerivAt (fun s:Q=>(![s,q 1,q 2]:Fin 3->Q)) e0 (q 0):=by
   rw[hasDerivAt_pi];intro a;fin_cases a
   · exact i8 _
   · exact ig _ _
   · exact ig _ _
  have hq':(![q 0,q 1,q 2]:Fin 3->Q)=q:=by ext a;fin_cases a<;>rfl
  have hd:=((o 1 2).differentiableOn (by simp)).differentiableAt
   (l.mem_nhds hq) |>.hasFDerivAt
  exact(show HasFDerivAt (fun x=>A x 1 2) (fderiv Q (fun x=>A x 1 2) q) (![q 0,q 1,q 2]) from hq'.symm▸hd).comp_hasDerivAt (q 0) hc
 have dm:∀ q∈C,HasDerivAt (fun g=>A ![q 0,g,q 2] 0 2) (d1 q) (q 1):=by
  intro q hq
  have hc:HasDerivAt (fun g:Q=>(![q 0,g,q 2]:Fin 3->Q)) e1 (q 1):=by
   rw[hasDerivAt_pi];intro a;fin_cases a
   · exact ig _ _
   · exact i8 _
   · exact ig _ _
  have hq':(![q 0,q 1,q 2]:Fin 3->Q)=q:=by ext a;fin_cases a<;>rfl
  have hd:=((o 0 2).differentiableOn (by simp)).differentiableAt
   (l.mem_nhds hq) |>.hasFDerivAt
  exact(show HasFDerivAt (fun x=>A x 0 2) (fderiv Q (fun x=>A x 0 2) q) (![q 0,q 1,q 2]) from hq'.symm▸hd).comp_hasDerivAt (q 1) hc
 have dw:∀ q∈C,HasDerivAt (fun d=>A ![q 0,q 1,d] 0 1) (d2 q) (q 2):=by
  intro q hq
  have hc:HasDerivAt (fun d:Q=>(![q 0,q 1,d]:Fin 3->Q)) e2 (q 2):=by
   rw[hasDerivAt_pi];intro a;fin_cases a
   · exact ig _ _
   · exact ig _ _
   · exact i8 _
  have hq':(![q 0,q 1,q 2]:Fin 3->Q)=q:=by ext a;fin_cases a<;>rfl
  have hd:=((o 0 1).differentiableOn (by simp)).differentiableAt
   (l.mem_nhds hq) |>.hasFDerivAt
  exact(show HasFDerivAt (fun x=>A x 0 1) (fderiv Q (fun x=>A x 0 1) q) (![q 0,q 1,q 2]) from hq'.symm▸hd).comp_hasDerivAt (q 2) hc
 have g2:∀ q∈K,d0 q=d1 q-d2 q:=fun q hq=>by
  have h:=d3 q (B hq);rw[(dz q (B hq)).deriv,(dm q (B hq)).deriv,(dw q (B hq)).deriv] at h;linarith
 have S:∀ s∈Icc (0:Q) 1,bA n η (fun z=>G (s,z)) 1 =
   ∫ g in(0:Q)..1,∫ d in(-rP)..Real.pi,A ![s,g,d] 1 2:=by
  intro s hs
  unfold bA
  rw[←integral_indicator (aE 0 1), ←integral_comp_polarCoord_symm]
  have g1:∀ p∈polarCoord.target,p.1•(aL 0 1).indicator (fun q=>aF n η (fun z=>G (s,z)) (aC q))
    (polarCoord.symm p) =
   (Ioo 0 1×ˢIoo (-rP) rP).indicator
    (fun q=>A ![s,q.1,q.2] 1 2) p:=by
   rintro ⟨g,d⟩ hp
   simp only[polarCoord_target,kY,mem_Ioi,mem_Ioo] at hp
   have h3:‖aC (polarCoord.symm (g,d))‖=g:=by
    rw[ag,jL,ia hp.1.le,jG,jj]
   simp only[aL,ja,indicator_apply,mem_ofPred_eq,h3,kY,mem_Ioo,hp.1,hp.2,true_and,and_true,smul_eq_mul]
   split_ifs with ml
   ·
    let gs:J->X:=fun z=>G (s,z);let z:J:=(g:J)*exp ((d:J)*I);have eM:(![s,g,d]:Fin 3->Q)∈C :=⟨⟨by dsimp;linarith [hs.1],by dsimp;linarith [hs.2]⟩,by dsimp;rw[kk hp.1];linarith⟩
    have hz:z∈ball (0:J) (9/8):=by
     simp only[z,iq,iQ,jL,ia hp.1.le,jG,jj];linarith
    have Y:il iR (zR n) gs z:=by
     have h1:ContMDiffOn iR (zR n) ∞ gs (ball 0 (9/8)) :=hG.comp (contDiff_const.prodMk jS).contMDiff.contMDiffOn
       fun w hw=>⟨⟨by dsimp;linarith [hs.1],by dsimp;linarith [hs.2]⟩,hw⟩
     exact(h1.mdifferentiableOn (by simp)).mdifferentiableAt (isOpen_ball.mem_nhds hz)
    let pol:(Fin 3->Q)->J:=fun q=>(q 1:J)*exp ((q 2:J)*I)
    have F:ContDiff Q ∞ pol :=(ofRealCLM.contDiff.comp (ie Q Q 1)).mul
      (((ofRealCLM.contDiff.comp (ie Q Q 2)).mul iX).cexp)
    have g5:fderiv Q pol ![s,g,d] e1=exp ((d:J)*I):=by
     have hc:HasDerivAt (fun t:Q=>(![s,t,d]:Fin 3->Q)) e1 g:=by
      rw[hasDerivAt_pi];intro a;fin_cases a
      · exact ig _ _
      · exact i8 _
      · exact ig _ _
     have h1:=(F.differentiable (by simp) ![s,g,d]).hasFDerivAt.comp_hasDerivAt g hc
     have h2:HasDerivAt (fun t:Q=>(t:J)*exp ((d:J)*I))
      (exp ((d:J)*I)) g:=by
      simpa using(ofRealCLM.hasDerivAt (x:=g)).mul_const
       (exp ((d:J)*I))
     exact h1.unique h2
    have g8:fderiv Q pol ![s,g,d] e2 =
     (g:J)*(I*exp ((d:J)*I)):=by
     have hc:HasDerivAt (fun t:Q=>(![s,g,t]:Fin 3->Q)) e2 d:=by
      rw[hasDerivAt_pi];intro a;fin_cases a
      · exact ig _ _
      · exact ig _ _
      · exact i8 _
     have h1:=(F.differentiable (by simp) ![s,g,d]).hasFDerivAt.comp_hasDerivAt d hc
     have h2:HasDerivAt (fun t:Q=>(g:J)*exp ((t:J)*I))
      ((g:J)*(I*exp ((d:J)*I))) d:=by
      have he:=((ofRealCLM.hasDerivAt (x:=d)).mul_const I).cexp;simpa[mul_comm] using he.const_mul (g:J)
     exact h1.unique h2
    have h7:mfderiv 𝓘(Q,Fin 3->Q) (zR n) P ![s,g,d] e1 =
     mfderiv iR (zR n) gs z (exp ((d:J)*I)):=by
     have h1:=i2 (![s,g,d]) Y
      ((F.contMDiff.mdifferentiable (by simp)) ![s,g,d])
     have T:mfderiv 𝓘(Q,Fin 3->Q) iR pol ![s,g,d] =
      fderiv Q pol ![s,g,d] :=
      az (F.differentiable (by simp) ![s,g,d])
     let c1:Q->Fin 3->Q:=fun t=>![s,t,d]
     have ha:ContMDiff 𝓘(Q,Q) 𝓘(Q,Fin 3->Q) ∞ c1:=by
      rw[contMDiff_iff_contDiff,kJ];intro a;fin_cases a
      · exact iX
      · exact jS
      · exact iX
     have jt:mfderiv 𝓘(Q,Q) 𝓘(Q,Fin 3->Q) c1 g (1:Q)=e1:=by
      have hd:HasDerivAt c1 e1 g:=by
       rw[hasDerivAt_pi];intro a;fin_cases a
       · exact ig _ _
       · exact i8 _
       · exact ig _ _
      rw[az hd.differentiableAt]
      change(fderiv Q _ _ (1:Q):Fin 3->Q)=_
      rw[hd.hasFDerivAt.fderiv];simp
     have Z:il 𝓘(Q,Fin 3->Q) (zR n) P ![s,g,d] :=(H.mdifferentiableOn (by simp)).mdifferentiableAt (l.mem_nhds eM)
     have a0:=i2 g Z ((ha.mdifferentiable (by simp)) g)
     have bp:=i2 g (Y.comp ![s,g,d]
      ((F.contMDiff.mdifferentiable (by simp)) _)) ((ha.mdifferentiable (by simp)) g)
     have cB:P∘c1=(gs∘pol)∘c1:=rfl;have bt:=iZ (fun L=>L (1:Q)) (a0.symm.trans (cB▸bp))
     change(mfderiv 𝓘(Q,Fin 3->Q) (zR n) P ![s,g,d]) (mfderiv 𝓘(Q,Q) 𝓘(Q,Fin 3->Q) c1 g (1:Q)) =
      (mfderiv 𝓘(Q,Fin 3->Q) (zR n) (gs∘pol) ![s,g,d]) (mfderiv 𝓘(Q,Q) 𝓘(Q,Fin 3->Q) c1 g (1:Q)) at bt
     rw[jt,h1] at bt
     change _=(mfderiv iR (zR n) gs (pol ![s,g,d]))
      ((mfderiv 𝓘(Q,Fin 3->Q) iR pol ![s,g,d]) e1) at bt
     rw[T] at bt;exact bt.trans (iZ (mfderiv iR (zR n) gs (pol ![s,g,d])) g5)
    have hA:mfderiv 𝓘(Q,Fin 3->Q) (zR n) P ![s,g,d] e2 =
     mfderiv iR (zR n) gs z ((g:J)*(I*exp ((d:J)*I))):=by
     have h1:=i2 (![s,g,d]) Y
      ((F.contMDiff.mdifferentiable (by simp)) ![s,g,d])
     have T:mfderiv 𝓘(Q,Fin 3->Q) iR pol ![s,g,d] =
      fderiv Q pol ![s,g,d] :=
      az (F.differentiable (by simp) ![s,g,d])
     let c2:Q->Fin 3->Q:=fun t=>![s,g,t]
     have e4:ContMDiff 𝓘(Q,Q) 𝓘(Q,Fin 3->Q) ∞ c2:=by
      rw[contMDiff_iff_contDiff,kJ];intro a;fin_cases a
      · exact iX
      · exact iX
      · exact jS
     have eF:mfderiv 𝓘(Q,Q) 𝓘(Q,Fin 3->Q) c2 d (1:Q)=e2:=by
      have hd:HasDerivAt c2 e2 d:=by
       rw[hasDerivAt_pi];intro a;fin_cases a
       · exact ig _ _
       · exact ig _ _
       · exact i8 _
      rw[az hd.differentiableAt]
      change(fderiv Q _ _ (1:Q):Fin 3->Q)=_
      rw[hd.hasFDerivAt.fderiv];simp
     have Z:il 𝓘(Q,Fin 3->Q) (zR n) P ![s,g,d] :=(H.mdifferentiableOn (by simp)).mdifferentiableAt (l.mem_nhds eM)
     have a0:=i2 d Z ((e4.mdifferentiable (by simp)) d)
     have bp:=i2 d (Y.comp ![s,g,d]
      ((F.contMDiff.mdifferentiable (by simp)) _)) ((e4.mdifferentiable (by simp)) d)
     have cB:P∘c2=(gs∘pol)∘c2:=rfl;have b0:=iZ (fun L=>L (1:Q)) (a0.symm.trans (cB▸bp))
     change(mfderiv 𝓘(Q,Fin 3->Q) (zR n) P ![s,g,d]) (mfderiv 𝓘(Q,Q) 𝓘(Q,Fin 3->Q) c2 d (1:Q)) =
      (mfderiv 𝓘(Q,Fin 3->Q) (zR n) (gs∘pol) ![s,g,d]) (mfderiv 𝓘(Q,Q) 𝓘(Q,Fin 3->Q) c2 d (1:Q)) at b0
     rw[eF,h1] at b0
     change _=(mfderiv iR (zR n) gs (pol ![s,g,d]))
      ((mfderiv 𝓘(Q,Fin 3->Q) iR pol ![s,g,d]) e2) at b0
     rw[T] at b0;exact b0.trans (iZ (mfderiv iR (zR n) gs (pol ![s,g,d])) g8)
    simp only[A,aF];have ih:aC (polarCoord.symm (g,d))=z:=ag g d;rw[ih]
    change g*η (gs z) ![mfderiv iR (zR n) gs z (1:J),mfderiv iR (zR n) gs z I] =
     η (gs z) ![mfderiv 𝓘(Q,Fin 3->Q) (zR n) P ![s,g,d] e1,mfderiv 𝓘(Q,Fin 3->Q) (zR n) P ![s,g,d] e2]
    rw[h7,hA];set L:=mfderiv iR (zR n) gs z;set α:=η (gs z)
    have ma:L (exp ((d:J)*I))=Real.cos d•L (1:J)+Real.sin d•L I:=by
     have : exp ((d:J)*I)=Real.cos d•(1:J)+Real.sin d•I:=by
      rw[kt,←ofReal_cos,←ofReal_sin];simp[Complex.real_smul]
     rw[this];exact(L.map_add _ _).trans (congrArg₂ (· + ·) (L.map_smul _ (1:J)) (L.map_smul _ I))
    have mh:L ((g:J)*(I*exp ((d:J)*I))) =
     (-(g*Real.sin d))•L (1:J)+(g*Real.cos d)•L I:=by
     have : (g:J)*(I*exp ((d:J)*I)) =
      (-(g*Real.sin d))•(1:J)+(g*Real.cos d)•I:=by
      rw[kt,←ofReal_cos,←ofReal_sin]
      calc
       (g:J)*(I*((Real.cos d:J)+(Real.sin d:J)*I))
       = (g:J)*(Real.cos d:J)*I+(g:J)*(Real.sin d:J)*(I*I):=by ring
       _ = -((g:J)*(Real.sin d:J))+(g:J)*(Real.cos d:J)*I:=by
          rw[Complex.I_mul_I];ring
       _=(-(g*Real.sin d))•(1:J)+(g*Real.cos d)•I:=by
          simp[Complex.real_smul]
     rw[this];exact(L.map_add _ _).trans (congrArg₂ (· + ·) (L.map_smul _ (1:J)) (L.map_smul _ I))
    rw[ma,mh];symm;refine(fh (E:=Fin n->J) α _ _ _ _ (L (1:J)) (L I)).trans ?_
    have mc:Real.cos d*(g*Real.cos d)-Real.sin d * -(g*Real.sin d)=g:=by
     calc
      _=g*(Real.cos d^2+Real.sin d^2):=by ring
      _=g:=by rw[Real.cos_sq_add_sin_sq,jj]
    rw[mc];rfl
   · simp
  rw[setIntegral_congr_fun polarCoord.open_target.measurableSet g1,setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  have hg:polarCoord.target∩Ioo 0 1×ˢIoo (-rP) rP =
   Ioo 0 1×ˢIoo (-rP) rP :=
   inter_eq_right.mpr fun⟨g,d⟩ h=>⟨h.1.1,h.2⟩
  rw[hg]
  have gI:ContinuousOn (fun p:Q×Q=>A ![s,p.1,p.2] 1 2)
   (Icc 0 1×ˢIcc (-rP) rP) :=
   (o 1 2).continuousOn.comp
    (by
     rw[continuous_pi_iff];intro a;fin_cases a<;>fun_prop :
     Continuous fun p:Q×Q=>(![s,p.1,p.2]:Fin 3->Q)).continuousOn
    fun p hp=>B ⟨hs,hp.1,hp.2⟩
  have hm:IntegrableOn (fun p:Q×Q=>A ![s,p.1,p.2] 1 2)
   (Ioo 0 1×ˢIoo (-rP) rP) :=
   (gI.integrableOn_compact (isCompact_Icc.prod kV)).mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw[show(volume:Measure (Q×Q))=volume.prod volume from rfl,setIntegral_prod _ hm, ←integral_Ioc_eq_integral_Ioo, ←jB ik]
  refine jC fun g D => ?_
  rw[←integral_Ioc_eq_integral_Ioo, ←jB (by linarith [kd])]
 have hI:∀ s∈Icc (0:Q) 1,∀ d:Q,A ![s,0,d] 0 2=0:=by
  intro s hs d;have eQ:(![s,0,d]:Fin 3->Q)∈C :=⟨⟨by dsimp;linarith [hs.1],by dsimp;linarith [hs.2]⟩,by simp⟩
  let c2:Q->Fin 3->Q:=fun t=>![s,0,t]
  have e4:ContMDiff 𝓘(Q,Q) 𝓘(Q,Fin 3->Q) ∞ c2:=by
   rw[contMDiff_iff_contDiff,kJ];intro a;fin_cases a
   · exact iX
   · exact iX
   · exact jS
  have eF:mfderiv 𝓘(Q,Q) 𝓘(Q,Fin 3->Q) c2 d (1:Q)=e2:=by
   have hd:HasDerivAt c2 e2 d:=by
    rw[hasDerivAt_pi];intro a;fin_cases a
    · exact ig _ _
    · exact ig _ _
    · exact i8 _
   rw[az hd.differentiableAt]
   change(fderiv Q _ _ (1:Q):Fin 3->Q)=_
   rw[hd.hasFDerivAt.fderiv];simp
  have Z:il 𝓘(Q,Fin 3->Q) (zR n) P ![s,0,d] :=(H.mdifferentiableOn (by simp)).mdifferentiableAt (l.mem_nhds eQ)
  have aI:=iZ (fun L=>L (1:Q))
   (i2 d Z ((e4.mdifferentiable (by simp)) d))
  have hh:P∘c2=fun _:Q=>G (s,0):=by ext t;simp[P,c2]
  rw[hh,mfderiv_const] at aI
  have l7:mfderiv 𝓘(Q,Fin 3->Q) (zR n) P ![s,0,d] e2=0:=by
   have h0:=aI.symm
   change(mfderiv 𝓘(Q,Fin 3->Q) (zR n) P ![s,0,d])
    (mfderiv 𝓘(Q,Q) 𝓘(Q,Fin 3->Q) c2 d (1:Q))=0 at h0
   rwa[eF] at h0
  change η (P ![s,0,d]) ![_,mfderiv 𝓘(Q,Fin 3->Q) (zR n) P ![s,0,d] e2]=0;rw[l7]
  have : ∀(α:TangentSpace (zC n) (P ![s,0,d]) [⋀^Fin 2]→L[Q] Q) u,
   α ![u,0]=0:=fun α u=>by
   have h1:(![u,(0:TangentSpace (zC n) (P ![s,0,d]))]) =
    Function.update ![u,0] 1 ((0:Q)•(0:TangentSpace (zC n) (P ![s,0,d]))):=by
    ext k;fin_cases k<;>simp
   rw[h1,α.map_update_smul];simp
  exact this _ _
 have hb:∀ s∈Icc (0:Q) 1,∀ g∈Icc (0:Q) 1,
  A ![s,g,rP] 0 1=A ![s,g,-rP] 0 1:=by
  intro s hs g D;let shift:(Fin 3->Q)->(Fin 3->Q):=fun q=>![q 0,q 1,q 2+2*rP]
  have ch:P∘shift=P:=by
   ext q;simp only[comp_apply,P];congr 2
   have : ((q 2+2*rP:Q):J)*I=(q 2:J)*I+2*(rP:J)*I:=by
    push_cast;ring
   have e6:exp (2*(rP:J)*I)=1:=Complex.exp_two_pi_mul_I;simp only[shift,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_zero,Matrix.tail_cons,Matrix.head_cons];rw[this,exp_add,e6,jj]
  have cE:ContDiff Q ∞ shift:=by
   rw[kJ];intro a;fin_cases a
   · exact ie Q Q 0
   · exact ie Q Q 1
   · exact(ie Q Q 2).add iX
  have hP:∀ q v,fderiv Q shift q v=v:=by
   intro q v
   have hd:HasFDerivAt shift (ContinuousLinearMap.pi fun a:Fin 3 =>
    ContinuousLinearMap.proj (R:=Q) (φ:=fun _:Fin 3=>Q) a) q:=by
    refine hasFDerivAt_pi.mpr fun a => ?_;fin_cases a
    · exact(ContinuousLinearMap.proj (R:=Q) (φ:=fun _:Fin 3=>Q) 0).hasFDerivAt
    · exact(ContinuousLinearMap.proj (R:=Q) (φ:=fun _:Fin 3=>Q) 1).hasFDerivAt
    · simpa using((ContinuousLinearMap.proj (R:=Q) (φ:=fun _:Fin 3=>Q) 2).hasFDerivAt (x:=q)).add_const
       (2*rP)
   rw[hd.fderiv];rfl
  let qm:Fin 3->Q:=![s,g,-rP]
  have hQ:shift qm=![s,g,rP]:=by
   ext a;fin_cases a<;>simp[shift,qm];ring
  have eQ:(![s,g,rP]:Fin 3->Q)∈C :=⟨⟨by dsimp;linarith [hs.1],by dsimp;linarith [hs.2]⟩,by dsimp;rw[lD D.1];linarith [D.2]⟩
  have Z:il 𝓘(Q,Fin 3->Q) (zR n) P (shift qm) :=hQ.symm▸(H.mdifferentiableOn (by simp)).mdifferentiableAt (l.mem_nhds eQ)
  have aI:=i2 qm Z ((cE.contMDiff.mdifferentiable (by simp)) qm)
  have bI:∀ v,mfderiv 𝓘(Q,Fin 3->Q) (zR n) P qm v =
   mfderiv 𝓘(Q,Fin 3->Q) (zR n) P (shift qm) v:=fun v=>by
   have:=iZ (fun L=>L v) aI
   rw[ch] at this
   change _=(mfderiv 𝓘(Q,Fin 3->Q) (zR n) P (shift qm))
    ((mfderiv 𝓘(Q,Fin 3->Q) 𝓘(Q,Fin 3->Q) shift qm) v) at this
   rw[az (cE.differentiable (by simp) qm)] at this
   exact this.trans (iZ (mfderiv 𝓘(Q,Fin 3->Q) (zR n) P (shift qm)) (hP qm v))
  have mi:P qm=P (shift qm):=(congrFun ch qm).symm
  have mg:∀(x1 x2:X) (a1 b1 a2 b2:Fin n->J),
   x1=x2->a1=a2->b1=b2->(η x1) ![a1,b1]=(η x2) ![a2,b2]:=by
   rintro x _ a b _ _ rfl rfl rfl;rfl
  symm;dsimp only[A];rw[←hQ];exact mg (P qm) (P (shift qm)) _ _ _ _ mi (bI e0) (bI e1)
 have cx:Continuous (fun t:Q×Q×Q=>(![t.1,t.2.1,t.2.2]:Fin 3->Q)):=by
  rw[continuous_pi_iff];intro a;fin_cases a<;>fun_prop
 have U:Icc (0:Q) 1×ˢ(Icc (0:Q) 1×ˢIcc (-rP) rP) ⊆(fun t:Q×Q×Q=>(![t.1,t.2.1,t.2.2]:Fin 3->Q)) ⁻¹' C :=fun t ht=>B ⟨ht.1,ht.2.1,ht.2.2⟩
 have hk:ContinuousOn (fun t:Q×Q×Q=>d0 ![t.1,t.2.1,t.2.2])
  (Icc 0 1×ˢ(Icc 0 1×ˢIcc (-rP) rP)) :=
  hr.comp cx.continuousOn U
 have cP:ContinuousOn (fun t:Q×Q×Q=>d1 ![t.1,t.2.1,t.2.2])
  (Icc 0 1×ˢ(Icc 0 1×ˢIcc (-rP) rP)) :=
  hD.comp cx.continuousOn U
 have e8:ContinuousOn (fun t:Q×Q×Q=>d2 ![t.1,t.2.1,t.2.2])
  (Icc 0 1×ˢ(Icc 0 1×ˢIcc (-rP) rP)) :=
  hF.comp cx.continuousOn U
 have hv:∀(f:(Fin 3->Q)->Q),ContinuousOn (fun t:Q×Q×Q=>f ![t.1,t.2.1,t.2.2])
   (Icc 0 1×ˢ(Icc 0 1×ˢIcc (-rP) rP)) ->
  (∫ g in(0:Q)..1,∫ d in(-rP)..Real.pi,∫ s in(0:Q)..1,f ![s,g,d]) =
   ∫ s in(0:Q)..1,∫ g in(0:Q)..1,∫ d in(-rP)..Real.pi,f ![s,g,d]:=by
  intro f gE
  have hN:∀ g∈Icc (0:Q) 1,(∫ d in(-rP)..Real.pi,∫ s in(0:Q)..1,f ![s,g,d]) =
    ∫ s in(0:Q)..1,∫ d in(-rP)..Real.pi,f ![s,g,d]:=fun g D=>by
   exact bd (by linarith [kd]) ik
    (gE.comp (by fun_prop:Continuous fun p:Q×Q=>(p.2,g,p.1)).continuousOn
     fun p hp=>⟨hp.2,D,hp.1⟩)
  have h1:(∫ g in(0:Q)..1,∫ d in(-rP)..Real.pi,∫ s in(0:Q)..1,f ![s,g,d]) =
   ∫ g in(0:Q)..1,∫ s in(0:Q)..1,∫ d in(-rP)..Real.pi,f ![s,g,d] :=
   jC fun g D =>hN g (uIcc_of_le (ik:(0:Q)<=1)▸D)
  rw[h1]
  exact bd ik ik
   (bF (by linarith [kd])
    (isCompact_Icc.prod kV)
    (gE.comp (by fun_prop:Continuous fun q:(Q×Q)×Q=>(q.1.2,q.1.1,q.2)).continuousOn
     fun q hq=>⟨hq.1.2,hq.1.1,hq.2⟩))
 rw[S 1 ⟨ik,le_rfl⟩,S 0 ⟨le_rfl,ik⟩]
 have eL:∀ s∈Icc (0:Q) 1,
  IntervalIntegrable (fun g=>∫ d in(-rP)..Real.pi,A ![s,g,d] 1 2) volume 0 1:=by
  intro s hs
  refine jn ?_
  rw[uIcc_of_le ik]
  exact bF (by linarith [kd]) kV
   ((o 1 2).continuousOn.comp
    (show Continuous fun p:Q×Q=>(![s,p.1,p.2]:Fin 3->Q) by
     rw[continuous_pi_iff];intro a;fin_cases a<;>fun_prop).continuousOn
    fun p hp=>B ⟨hs,hp.1,hp.2⟩)
 rw[←kN (eL 1 ⟨ik,le_rfl⟩)
  (eL 0 ⟨le_rfl,ik⟩)]
 have hR:(∫ g in(0:Q)..1,((∫ d in(-rP)..Real.pi,A ![1,g,d] 1 2) -
   ∫ d in(-rP)..Real.pi,A ![0,g,d] 1 2)) =
  ∫ g in(0:Q)..1,∫ d in(-rP)..Real.pi,∫ s in(0:Q)..1,d0 ![s,g,d]:=by
  refine jC fun g D => ?_
  rw[uIcc_of_le ik] at D
  have eE:∀ s∈Icc (0:Q) 1,IntervalIntegrable (fun d=>A ![s,g,d] 1 2) volume (-rP) rP:=fun s hs =>(((o 1 2).continuousOn.comp
    (by
     rw[continuous_pi_iff];intro a;fin_cases a<;>fun_prop :
     Continuous fun d:Q=>(![s,g,d]:Fin 3->Q)).continuousOn
    fun d M=>by
     rw[uIcc_of_le (by linarith [kd])] at M
     exact B ⟨hs,D,M⟩)).intervalIntegrable
  rw[←kN (eE 1 ⟨ik,le_rfl⟩)
   (eE 0 ⟨le_rfl,ik⟩)]
  refine jC fun d M => ?_
  rw[uIcc_of_le (by linarith [kd])] at M
  symm
  refine jf (f:=fun s=>A ![s,g,d] 1 2)
   (f':=fun s=>d0 ![s,g,d])
   (fun s hs=>dz ![s,g,d] (B ⟨uIcc_of_le (ik:(0:Q)<=1)▸hs,D,M⟩))
   (jn (hk.comp (continuous_id.prodMk (continuous_const.prodMk ix)).continuousOn fun s hs =>⟨uIcc_of_le (ik:(0:Q)<=1)▸hs,D,M⟩))
 rw[hR,hv d0 hk]
 refine jC fun s hs => ?_
 rw[uIcc_of_le ik] at hs
 have hf:(∫ g in(0:Q)..1,∫ d in(-rP)..Real.pi,d0 ![s,g,d]) =
  (∫ g in(0:Q)..1,∫ d in(-rP)..Real.pi,d1 ![s,g,d]) -
  (∫ g in(0:Q)..1,∫ d in(-rP)..Real.pi,d2 ![s,g,d]):=by
  have hi:∀(f:(Fin 3->Q)->Q),ContinuousOn (fun t:Q×Q×Q=>f ![t.1,t.2.1,t.2.2])
    (Icc 0 1×ˢ(Icc 0 1×ˢIcc (-rP) rP)) ->
   IntervalIntegrable (fun g=>∫ d in(-rP)..Real.pi,f ![s,g,d]) volume 0 1:=by
   intro f gE;refine jn ?_
   rw[uIcc_of_le ik]
   exact bF (by linarith [kd]) kV
    (gE.comp (by fun_prop:Continuous fun p:Q×Q=>(s,p.1,p.2)).continuousOn
     fun p hp=>⟨hs,hp.1,hp.2⟩)
  rw[←kN (hi d1 cP) (hi d2 e8)]
  refine jC fun g D => ?_
  rw[uIcc_of_le ik] at D
  have l8:IntervalIntegrable (fun d=>d1 ![s,g,d]) volume (-rP) rP :=jn (cP.comp (by fun_prop:Continuous fun d:Q=>(s,g,d)).continuousOn fun d M =>
    ⟨hs,D,by rwa[uIcc_of_le (by linarith [kd])] at M⟩)
  have md:IntervalIntegrable (fun d=>d2 ![s,g,d]) volume (-rP) rP :=jn (e8.comp (by fun_prop:Continuous fun d:Q=>(s,g,d)).continuousOn fun d M =>
    ⟨hs,D,by rwa[uIcc_of_le (by linarith [kd])] at M⟩)
  rw[←kN l8 md]
  refine jC fun d M => ?_
  rw[uIcc_of_le (by linarith [kd])] at M
  exact g2 ![s,g,d] ⟨hs,D,M⟩
 have g0:(∫ g in(0:Q)..1,∫ d in(-rP)..Real.pi,d2 ![s,g,d])=0:=by
  have : ∀ g∈uIcc (0:Q) 1,∫ d in(-rP)..Real.pi,d2 ![s,g,d]=0:=by
   intro g D;rw[uIcc_of_le ik] at D;have e5:uIcc (-rP) rP=Icc (-rP) rP :=uIcc_of_le (by linarith [kd])
   have hM:∀ d∈uIcc (-rP) rP,HasDerivAt (fun t=>A ![s,g,t] 0 1) (d2 ![s,g,d]) d :=fun d M=>dw ![s,g,d] (B ⟨hs,D,e5▸M⟩)
   have l4:IntervalIntegrable (fun t=>d2 ![s,g,t]) volume (-rP) rP :=(e8.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
     fun d M=>⟨hs,D,e5▸M⟩).intervalIntegrable
   rw[jf hM l4,hb s hs g D,k7]
  rw[jC this,intervalIntegral.integral_zero]
 have eY:(∫ g in(0:Q)..1,∫ d in(-rP)..Real.pi,d1 ![s,g,d]) =
  ∫ d in(-rP)..Real.pi,bdry s d:=by
  have mb:(∫ g in(0:Q)..1,∫ d in(-rP)..Real.pi,d1 ![s,g,d]) =
   ∫ d in(-rP)..Real.pi,∫ g in(0:Q)..1,d1 ![s,g,d]:=by
   exact bd ik (by linarith [kd])
    (cP.comp (by fun_prop:Continuous fun p:Q×Q=>(s,p.1,p.2)).continuousOn
     fun p hp=>⟨hs,hp.1,hp.2⟩)
  rw[mb]
  refine jC fun d M => ?_
  rw[uIcc_of_le (by linarith [kd])] at M
  rw[jf (f:=fun g=>A ![s,g,d] 0 2)
   (f':=fun g=>d1 ![s,g,d])
   (fun g D=>dm ![s,g,d]
    (B ⟨hs,uIcc_of_le (ik:(0:Q)<=1)▸D,M⟩))
   (jn (cP.comp (continuous_const.prodMk (continuous_id.prodMk ix)).continuousOn fun g D =>⟨hs,uIcc_of_le (ik:(0:Q)<=1)▸D,M⟩)),
   hI s hs d,ja]
  rfl
 rw[hf,eY,g0,ja]
lemma cO{n:ℕ}
 {X:Type} [iP X] [iY (fC n) X]
 [jJ (zC n) ∞ X]
 {w:∀ x:X,TangentSpace (zC n) x [⋀^Fin 2]→L[Q] Q}
 (a0:aV n w)
 (i l:aO n X) {H0 HInf:Q×J->X} {E:Q} (bp:0<E)
 (aI:ContMDiffOn 𝓘(Q,Q×J) (zR n) ∞ H0
  (Ioo (-E) (1+E)×ˢball 0 (9/8)))
 (K:ContMDiffOn 𝓘(Q,Q×J) (zR n) ∞ HInf
  (Ioo (-E) (1+E)×ˢball 0 (9/8)))
 (T:∀ s∈Ioo (-E) (1+E),∀ z:J,‖z‖=1->HInf (s,z⁻¹)=H0 (s,z))
 (h0:(∀ z∈ball (0:J) (9/8),H0 (0,z)=i.g0 z) ∧
  (∀ ζ∈ball (0:J) (9/8),HInf (0,ζ)=i.gInf ζ))
 (h1:(∀ z∈ball (0:J) (9/8),H0 (1,z)=l.g0 z) ∧
  (∀ ζ∈ball (0:J) (9/8),HInf (1,ζ)=l.gInf ζ)) :
 ab n w l=ab n w i:=by
 have : jJ (zR n) ∞ X:=aH n X
 have u:∀(D C:J->X),(∀ z∈ball (0:J) (9/8),D z=C z) ->
  bA n w D 1=bA n w C 1:=fun D C heq=>by
  refine setIntegral_congr_fun (aE 0 1) fun p (hp:‖aC p-0‖<1) => ?_
  have hz:aC p∈ball (0:J) (9/8):=by
   simp only[iq,iQ];rw[ja] at hp;linarith
  have c2:D =ᶠ[𝓝 (aC p)] C :=iT (isOpen_ball.mem_nhds hz) heq;simp only[aF,c2.mfderiv_eq];rw[heq _ hz]
 have U:=cV a0 bp aI;have G:=cV a0 bp K;rw[u _ _ h1.1,u _ _ h0.1] at U;rw[u _ _ h1.2,u _ _ h0.2] at G
 suffices hcancel :
  (bA n w l.g0 1-bA n w i.g0 1) +(bA n w l.gInf 1-bA n w i.gInf 1)=0 by
  unfold ab;linarith
 rw[U,G];set P0:(Fin 3->Q)->X:=fun q=>H0 (q 0,(q 1:J)*exp ((q 2:J)*I));set PInf:(Fin 3->Q)->X:=fun q=>HInf (q 0,(q 1:J)*exp ((q 2:J)*I))
 set b0:Q->Q->Q:=fun s c =>w (P0 ![s,1,c])
   ![mfderiv 𝓘(Q,Fin 3->Q) (zR n) P0 ![s,1,c] ![1,0,0],mfderiv 𝓘(Q,Fin 3->Q) (zR n) P0 ![s,1,c] ![0,0,1]]
 set y:Q->Q->Q:=fun s c =>w (PInf ![s,1,c])
   ![mfderiv 𝓘(Q,Fin 3->Q) (zR n) PInf ![s,1,c] ![1,0,0],mfderiv 𝓘(Q,Fin 3->Q) (zR n) PInf ![s,1,c] ![0,0,1]]
 have P:∀ s∈Icc (0:Q) 1,∀ c:Q,y s (-c) = -b0 s c:=by
  intro s hs c;have f:s∈Ioo (-E) (1+E):=⟨by linarith [hs.1],by linarith [hs.2]⟩
  have R:∀ M∈Ioo (-E) (1+E),∀ g:Q,
   PInf ![M,1,-g]=P0 ![M,1,g]:=fun M S g=>by
   change HInf (M,(1:Q)*exp (((-g:Q):J)*I)) =
    H0 (M,(1:Q)*exp ((g:J)*I))
   simp only[ofReal_one,jm]
   have bI:exp (((-g:Q):J)*I)=(exp ((g:J)*I))⁻¹:=by
    rw[←lN];congr 1;push_cast;ring
   rw[bI];exact T M S _ (jG g)
  have r:∀ q:Fin 3->Q,il 𝓘(Q,Fin 3->Q) 𝓘(Q,Q×J)
   (fun q:Fin 3->Q=>(q 0,(q 1:J)*exp ((q 2:J)*I))) q:=fun q=>by
   have hm:ContDiff Q ∞ (fun q:Fin 3->Q =>(q 0,(q 1:J)*exp ((q 2:J)*I))) :=(ie Q Q 0).prodMk
     ((ofRealCLM.contDiff.comp (ie Q Q 1)).mul
      (((ofRealCLM.contDiff.comp (ie Q Q 2)).mul iX).cexp))
   exact(hm.contMDiff.mdifferentiable (by simp)) q
  have v:∀ t:Q,((1:Q):J)*exp ((t:J)*I)∈ball (0:J) (9/8) :=fun t=>by simp[mem_ball,dist_zero_right];norm_num
  have A:∀ M∈Ioo (-E) (1+E),∀ g:Q,il 𝓘(Q,Fin 3->Q) (zR n) P0 ![M,1,g]:=fun M S g =>((aI.mdifferentiableOn (by simp)).mdifferentiableAt
    ((isOpen_Ioo.prod iv).mem_nhds ⟨S,v g⟩)).comp _ (r _)
  have o:il 𝓘(Q,Fin 3->Q) (zR n) PInf ![s,1,-c] :=((K.mdifferentiableOn (by simp)).mdifferentiableAt
    ((isOpen_Ioo.prod iv).mem_nhds ⟨f,v (-c)⟩)).comp _ (r _)
  have c1:(fun t:Q=>PInf ![t,1,-c]) =ᶠ[𝓝 s] (fun t:Q=>P0 ![t,1,c]) :=iT (isOpen_Ioo.mem_nhds f) fun t ht=>R t ht c;have Y:∀ t:Q,PInf ![s,1,-t]=P0 ![s,1,t]:=fun t=>R s f t;let cs:Q->Q->Fin 3->Q:=fun d t=>![t,1,d]
  have B:∀ d t,il 𝓘(Q,Q) 𝓘(Q,Fin 3->Q) (cs d) t:=fun d t=>by
   have hc:ContDiff Q ∞ (cs d):=by
    rw[kJ];intro a;fin_cases a
    · exact jS
    · exact iX
    · exact iX
   exact(hc.contMDiff.mdifferentiable (by simp)) t
  have H:∀ d t,mfderiv 𝓘(Q,Q) 𝓘(Q,Fin 3->Q) (cs d) t (1:Q)=![1,0,0]:=fun d t=>by
   have hd:HasDerivAt (cs d) (![1,0,0]:Fin 3->Q) t:=by
    rw[hasDerivAt_pi];intro a;fin_cases a
    · exact i8 _
    · exact ig _ _
    · exact ig _ _
   rw[az hd.differentiableAt]
   change(fderiv Q _ _ (1:Q):Fin 3->Q)=_
   rw[hd.hasFDerivAt.fderiv];simp
  have hds':PInf∘cs (-c) =ᶠ[𝓝 s] P0∘cs c:=c1
  have h1:=iZ (fun L=>L (1:Q))
   ((i2 s o (B (-c) s)).symm.trans
    (hds'.mfderiv_eq.trans (i2 s (A s f c) (B c s))))
  change(mfderiv 𝓘(Q,Fin 3->Q) (zR n) PInf (cs (-c) s))
   ((mfderiv 𝓘(Q,Q) 𝓘(Q,Fin 3->Q) (cs (-c)) s) (1:Q)) =
   (mfderiv 𝓘(Q,Fin 3->Q) (zR n) P0 (cs c s))
    ((mfderiv 𝓘(Q,Q) 𝓘(Q,Fin 3->Q) (cs c) s) (1:Q)) at h1
  rw[H,H] at h1;let m:Q->Fin 3->Q:=fun t=>![s,1,t];let e:Q->Fin 3->Q:=fun t=>![s,1,-t]
  have j:HasDerivAt m ![0,0,1] c:=by
   rw[hasDerivAt_pi];intro a;fin_cases a
   · exact ig _ _
   · exact ig _ _
   · exact i8 _
  have h:HasDerivAt e ![0,0,-1] c:=by
   rw[hasDerivAt_pi];intro a;fin_cases a
   · exact ig _ _
   · exact ig _ _
   · exact(i8 c).neg
  have F:PInf∘e =ᶠ[𝓝 c] P0∘m:=Filter.Eventually.of_forall Y
  have h2:=iZ (fun L=>L (1:Q))
   ((i2 c o h.differentiableAt.mdifferentiableAt).symm.trans
    (F.mfderiv_eq.trans
     (i2 c (A s f c) j.differentiableAt.mdifferentiableAt)))
  have V:(mfderiv 𝓘(Q,Q) 𝓘(Q,Fin 3->Q) e c (1:Q):Fin 3->Q) = -![0,0,1]:=by
   rw[az h.differentiableAt];change fderiv Q e c 1=_;rw[h.hasFDerivAt.fderiv];ext a;fin_cases a<;>simp
  have bt:(mfderiv 𝓘(Q,Q) 𝓘(Q,Fin 3->Q) m c (1:Q):Fin 3->Q)=![0,0,1]:=by
   rw[az j.differentiableAt];change fderiv Q m c 1=_;rw[j.hasFDerivAt.fderiv];simp
  change(mfderiv 𝓘(Q,Fin 3->Q) (zR n) PInf (e c))
   (mfderiv 𝓘(Q,Q) 𝓘(Q,Fin 3->Q) e c (1:Q):Fin 3->Q) =
   (mfderiv 𝓘(Q,Fin 3->Q) (zR n) P0 (m c))
    (mfderiv 𝓘(Q,Q) 𝓘(Q,Fin 3->Q) m c (1:Q):Fin 3->Q) at h2
  rw[V,bt] at h2
  rw[show(mfderiv 𝓘(Q,Fin 3->Q) (zR n) PInf (e c)) (-![0,0,1]:Fin 3->Q) =
   -(mfderiv 𝓘(Q,Fin 3->Q) (zR n) PInf (e c)) (![0,0,1]:Fin 3->Q) from
   (mfderiv 𝓘(Q,Fin 3->Q) (zR n) PInf (e c)).map_neg ![0,0,1]] at h2
  have h2':mfderiv 𝓘(Q,Fin 3->Q) (zR n) PInf ![s,1,-c] ![0,0,1] =
   -mfderiv 𝓘(Q,Fin 3->Q) (zR n) P0 ![s,1,c] ![0,0,1] :=
   neg_eq_iff_eq_neg.mp h2
  have Z:PInf ![s,1,-c]=P0 ![s,1,c]:=R s f c;simp only[y,b0]
  have ct:∀(x1 x2:X) (a1 b1 a2 b2:Fin n->J),
   x1=x2->a1=a2->b1 = -b2->(w x1) ![a1,b1] = -(w x2) ![a2,b2]:=by
   intro x1 x2 a1 b1 a2 b2 hx ha hb;subst hx;subst ha;subst hb;let v0:Fin 2->TangentSpace (zC n) x1:=![a1,b2];have c0:=(w x1).map_update_smul v0 1 (-1:Q) b2
   have ch:(![a1,-b2]:Fin 2->TangentSpace (zC n) x1) =
    Function.update v0 1 ((-1:Q)•b2):=by
    ext k;fin_cases k
    · rfl
    · change(-b2:Fin n->J)=(-1:Q)•b2;simp
   have cx:Function.update v0 1 b2=v0:=by ext k;fin_cases k<;>rfl
   exact(iZ (w x1) ch).trans (c0.trans (by rw[cx,smul_eq_mul];ring))
  exact ct _ _ _ _ _ _ Z h1 h2'
 have N:∀ s∈uIcc (0:Q) 1,
  (∫ c in(-rP)..Real.pi,y s c) = -(∫ c in(-rP)..Real.pi,b0 s c):=fun s hs=>by
  rw[uIcc_of_le ik] at hs;have O:=lm (fun c=>y s c) (a := -rP) (b:=rP);simp only[neg_neg] at O;rw[←O,←ls];exact jC fun c _=>P s hs c
 rw[jC N,ls,add_neg_cancel]
end StokesAndFultonOdaCurves
open MeasureTheory
section FultonOdaCurves
open OMA.S_mo_422823
def aj:Fin 10->Fin 10:=![0,2,3,1,6,7,8,9,4,5]
def bN(s:Fin 10):Fin 3->Fin 3 :=if s=0 then ![2,0,1] else ![0,1,2]
def a3(s:Fin 10) (z:Fin 3->J):Fin 3->J :=fun j=>z (bN s j)
lemma ey(s t:Fin 10) (j i:Fin 3) :
 aA.f6 (aj s) (aj t) j i =
  aA.f6 s t (bN t j) (bN s i):=by
 have c:∀(u:Fin 10) (a:Fin 3) (d:Fin 3),bY (aT (aj u) a) d =
   bY (aT u (bN u a)) (![2,0,1] d):=by
  intro u a d;fin_cases u<;>fin_cases a<;>fin_cases d<;>rfl
 have b:∀(u:Fin 10) (a:Fin 3) (d:Fin 3),aN (aj u) a d =
   aN u (bN u a) (![2,0,1] d):=by
  intro u a d;fin_cases u<;>fin_cases a<;>fin_cases d<;>rfl
 simp only[SmoothCompleteFan.f6,aA,ip];rw[b t j 0,b t j 1,b t j 2,c s i 0,c s i 1,c s i 2];dsimp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val];ring
lemma fR{s t:Fin 10} {z:Fin 3->J} (hz:z∈aA.dom s t) :
 a3 s z∈aA.dom (aj s) (aj t) ∧
  aA.trans (aj s) (aj t) (a3 s z) =
   a3 t (aA.trans s t z):=by
 have d:∀ u:Fin 10,∃ inv:Fin 3->Fin 3,
  (∀ a,inv (bN u a)=a)/\(∀ a,bN u (inv a)=a):=fun u=>by
  by_cases hu:u=0
  · refine⟨![1,2,0],fun a => ?_,fun a => ?_⟩<;>(fin_cases a<;>simp[bN,hu])
  · refine⟨![0,1,2],fun a => ?_,fun a => ?_⟩<;>(fin_cases a<;>simp[bN,hu])
 have c:∀(u:Fin 10) (a:Fin 3),aT (aj u) a=(![1,2,0,3,5,6,4]:Fin 7->Fin 7)
   (aT u (bN u a)):=by
  intro u a;fin_cases u<;>fin_cases a<;>rfl
 refine⟨?_,?_⟩
 · intro i g
   obtain⟨j,hj⟩:=hz (bN s i) g
   change aT t j=aT s (bN s i) at hj
   obtain⟨inv,_,e⟩:=d t
   refine⟨inv j,?_⟩
   change aT (aj t) (inv j)=aT (aj s) i;rw[c,c,e,hj]
 · ext j
   simp only[SmoothCompleteFan.trans,a3,ey]
   obtain⟨inv,f,e⟩:=d s
   exact Finset.prod_bij (fun i _=>bN s i) (fun _ _=>jA _)
    (fun a _ b _ h=>by have:=iZ inv h;rwa[f,f] at this)
    (fun b _=>⟨inv b,jA _,e b⟩) (fun _ _=>rfl)
def ai:aU->aU :=Quotient.lift (fun p:Fin 10×(fC 3) =>aA.f5 (aj p.1) (a3 p.1 p.2)) fun _ _ a =>aA.f9.mpr (fR a.1 |> fun⟨hd,he⟩ =>⟨hd,by rw[he,a.2]⟩)
lemma cc(s:Fin 10) (z:Fin 3->J) :
 ai (aA.f5 s z) =
  aA.f5 (aj s) (a3 s z):=rfl
lemma dg(x:aU):ai (ai (ai x))=x:=by
 obtain⟨⟨s,z⟩,rfl⟩:=iy x
 change ai (ai (ai (aA.f5 s z)))=aA.f5 s z;simp only[cc];have hc:aj (aj (aj s))=s:=by fin_cases s<;>rfl
 have hz:∀ u:Fin 10,a3 (aj (aj u))
   (a3 (aj u) (a3 u z))=z:=by
  intro u;ext j;fin_cases u<;>fin_cases j<;>rfl
 generalize hq:a3 (aj (aj s))
  (a3 (aj s) (a3 s z))=w
 rw[hz s] at hq;subst hq;rw[hc]
lemma bh:ContMDiff (zC 3) (zC 3) ∞ ai:=by
 intro x
 obtain⟨⟨s,z⟩,rfl⟩:=iy x
 have a:ContDiff J ∞ (a3 s):=by
  rw[kJ];intro j;exact ie J J (bN s j)
 have b:ContMDiffOn (zC 3) (zC 3) ∞
  (fun y=>aA.f5 (aj s) (a3 s (aA.chart s y)))
  (aA.chart s).source :=
  (aA.f8 _).comp_contMDiffOn
   (a.contMDiff.comp_contMDiffOn (aA.gF s))
 have heq:∀ y∈(aA.chart s).source,ai y =
  aA.f5 (aj s) (a3 s (aA.chart s y)):=by
  rintro _ ⟨w,rfl⟩;rw[aA.gC,cc]
 exact(b.congr heq).contMDiffAt ((aA.chart s).open_source.mem_nhds ⟨z,rfl⟩)
lemma ap{m n:ℕ}
 {X:Type} [iP X] [iY (fC m) X]
 {Y:Type} [iP Y] [iY (fC n) Y]
 {f:X->Y} (hf:ContMDiff (zC m) (zC n) ∞ f) :
 ContMDiff (zR m) (zR n) ∞ f:=by
 intro x;have h:=hf x;rw[k3] at h ⊢
 exact⟨h.1,h.2.restrict_scalars Q⟩
lemma bz{n:ℕ}
 {X:Type} [iP X] [iY (fC n) X]
 {g:J->X} {U:Set J} (a:IsOpen U)
 (hg:ContMDiffOn iC (zC n) ∞ g U) :
 ContMDiffOn iR (zR n) ∞ g U:=by
 intro z hz;have h:=hg.contMDiffAt (a.mem_nhds hz);rw[k3] at h
 exact(contMDiffAt_iff.mpr ⟨h.1,h.2.restrict_scalars Q⟩).contMDiffWithinAt
lemma aP:ContMDiff (zR 3) (zR 3) ∞ ai :=ap bh
lemma c7(a y z:J) (hz:z≠0) :
 aA.f5 0 ![a,y,z]=aA.f5 4 ![a*z⁻¹,y,z⁻¹]:=by
 refine aA.f9.mpr ⟨fun i hi => ?_,?_⟩
 · fin_cases i
   · exact⟨0,rfl⟩
   · exact⟨1,rfl⟩
   · exact absurd hi hz
 · ext j;fin_cases j <;>
    simp[SmoothCompleteFan.trans,Fin.prod_univ_three,SmoothCompleteFan.f6,Fin.sum_univ_three,aA,aN,bY,aT]
lemma dd(a y z:J) (hy:y≠0) :
 aA.f5 0 ![a,y,z]=aA.f5 8 ![y⁻¹*z,a,y⁻¹]:=by
 refine aA.f9.mpr ⟨fun i hi => ?_,?_⟩
 · fin_cases i
   · exact⟨1,rfl⟩
   · exact absurd hi hy
   · exact⟨0,rfl⟩
 · ext j;fin_cases j <;>
    simp[SmoothCompleteFan.trans,Fin.prod_univ_three,SmoothCompleteFan.f6,Fin.sum_univ_three,aA,aN,bY,aT]
lemma c5(a y b:J) (hy:y≠0) :
 aA.f5 4 ![a,y,b]=aA.f5 5 ![a*y,y*b,y⁻¹]:=by
 refine aA.f9.mpr ⟨fun i hi => ?_,?_⟩
 · fin_cases i
   · exact⟨0,rfl⟩
   · exact absurd hi hy
   · exact⟨1,rfl⟩
 · ext j;fin_cases j <;>
    simp[SmoothCompleteFan.trans,Fin.prod_univ_three,SmoothCompleteFan.f6,Fin.sum_univ_three,aA,aN,bY,aT]
lemma cZ(a w b:J) (hw:w≠0) :
 aA.f5 5 ![a,w,b]=aA.f5 8 ![w⁻¹,a*w⁻¹,b]:=by
 refine aA.f9.mpr ⟨fun i hi => ?_,?_⟩
 · fin_cases i
   · exact⟨1,rfl⟩
   · exact absurd hi hw
   · exact⟨2,rfl⟩
 · ext j;fin_cases j <;>
    simp[SmoothCompleteFan.trans,Fin.prod_univ_three,SmoothCompleteFan.f6,Fin.sum_univ_three,aA,aN,bY,aT]
lemma aa(s:Fin 10) (f:J->Fin 3->J)
 (hf:ContDiff Q ∞ f) :
 ContMDiffOn iR (zR 3) ∞ (fun z=>aA.f5 s (f z))
  (ball 0 (9/8)) :=
 ((ap (aA.f8 s)).comp hf.contMDiff).contMDiffOn
lemma bB(s:Fin 10) (f:Q×J->Fin 3->J)
 (hf:ContDiff Q ∞ f) :
 ContMDiffOn 𝓘(Q,Q×J) (zR 3) ∞
  (fun p=>aA.f5 s (f p))
  (Ioo (-(1:Q)) (1+1)×ˢball 0 (9/8)) :=
 ((ap (aA.f8 s)).comp hf.contMDiff).contMDiffOn
lemma bS{E:Type*} [jX E] [NormedSpace Q E]
 {a b c:E->J} (ha:ContDiff Q ∞ a) (hb:ContDiff Q ∞ b)
 (hc:ContDiff Q ∞ c):ContDiff Q ∞ (fun x:E=>(![a x,b x,c x]:Fin 3->J)):=by
 rw[kJ];intro i;fin_cases i
 · exact ha
 · exact hb
 · exact hc
def bc:aO 3 aU where
 g0 y:=aA.f5 4 ![0,y,0]
 gInf ζ:=aA.f5 5 ![0,0,ζ]
 gx:=aa 4 _ (bS iX jS iX)
 gl:=aa 5 _ (bS iX iX jS)
 glue y hy:=by
  have a:y≠0:=fun h=>by simp[h] at hy
  simpa using(c5 0 y 0 a).symm
def dt:aO 3 aU :=bc.comp ai aP
def ex:aO 3 aU :=dt.comp ai aP
def bH:aO 3 aU where
 g0 y:=aA.f5 0 ![0,y,0]
 gInf ζ:=aA.f5 8 ![0,0,ζ]
 gx:=aa 0 _ (bS iX jS iX)
 gl:=aa 8 _ (bS iX iX jS)
 glue y hy:=by
  have a:y≠0:=fun h=>by simp[h] at hy
  simpa using(dd 0 y 0 a).symm
def bT:aO 3 aU where
 g0 z:=aA.f5 0 ![0,0,z]
 gInf b:=aA.f5 4 ![0,0,b]
 gx:=aa 0 _ (bS iX iX jS)
 gl:=aa 4 _ (bS iX iX jS)
 glue z hz:=by
  have a:z≠0:=fun h=>by simp[h] at hz
  simpa using(c7 0 0 z a).symm
def cI:aO 3 aU where
 g0 w:=aA.f5 5 ![0,w,0]
 gInf τ:=aA.f5 8 ![τ,0,0]
 gx:=aa 5 _ (bS iX jS iX)
 gl:=aa 8 _ (bS jS iX iX)
 glue w hw:=by
  have a:w≠0:=fun h=>by simp[h] at hw
  simpa using(cZ 0 w 0 a).symm
lemma eZ
 {d:∀ x:aU,TangentSpace (zC 3) x [⋀^Fin 2]→L[Q] Q}
 (f:aV 3 d) :
 ab 3 d cI=ab 3 d bT:=by
 let a:aO 3 aU :={
   g0:=fun z=>aA.f5 0 ![0,1,z]
   gInf:=fun b=>aA.f5 4 ![0,1,b]
   gx:=aa 0 _ (bS iX iX jS)
   gl:=aa 4 _ (bS iX iX jS)
   glue:=fun z hz=>by
    simpa using(c7 0 1 z (fun h=>by simp[h] at hz)).symm}
 let c:aO 3 aU :={
   g0:=fun w=>aA.f5 5 ![0,w,1]
   gInf:=fun i=>aA.f5 8 ![i,0,1]
   gx:=aa 5 _ (bS iX jS iX)
   gl:=aa 8 _ (bS jS iX iX)
   glue:=fun w hw=>by
    simpa using(cZ 0 w 1 (fun h=>by simp[h] at hw)).symm}
 have h1:ab 3 d a=ab 3 d bT :=cO f bT a i9
   (H0:=fun p=>aA.f5 0 ![0,(p.1:J),p.2])
   (HInf:=fun p=>aA.f5 4 ![0,(p.1:J),p.2])
   (bB 0 _
    (bS iX (ofRealCLM.contDiff.comp j7) jr))
   (bB 4 _
    (bS iX (ofRealCLM.contDiff.comp j7) jr))
   (fun s _ z hz=>by
    simpa using(c7 0 (s:J) z (fun h=>by simp[h] at hz)).symm)
   ⟨fun _ _=>by simp[bT],fun _ _=>by simp[bT]⟩
   ⟨fun _ _=>by simp[a],fun _ _=>by simp[a]⟩
 have h2:ab 3 d c=ab 3 d cI :=cO f cI c i9
   (H0:=fun p=>aA.f5 5 ![0,p.2,(p.1:J)])
   (HInf:=fun p=>aA.f5 8 ![p.2,0,(p.1:J)])
   (bB 5 _
    (bS iX jr (ofRealCLM.contDiff.comp j7)))
   (bB 8 _
    (bS jr iX (ofRealCLM.contDiff.comp j7)))
   (fun s _ w hw=>by
    simpa using(cZ 0 w (s:J) (fun h=>by simp[h] at hw)).symm)
   ⟨fun _ _=>by simp[cI],fun _ _=>by simp[cI]⟩
   ⟨fun _ _=>by simp[c],fun _ _=>by simp[c]⟩
 have j:ab 3 d c=ab 3 d a:=by
  have g:c.g0=a.gInf:=funext fun w=>by
   simpa using(c5 0 1 w one_ne_zero).symm
  have e:c.gInf=a.g0:=funext fun i=>by
   simpa using(dd 0 1 i one_ne_zero).symm
  unfold ab;rw[g,e,add_comm]
 linarith
lemma af
 (l:∀ x:aU,TangentSpace (zC 3) x [⋀^Fin 2]→L[Q] Q)
 (s:Fin 10) {F:J->Fin 3->J} {z:J} (i:ij J F z) :
 aF 3 l (fun w=>aA.f5 s (F w)) z =
  (localTwoForm 3 l (aA.chart s) (F z)) ![deriv F z,I•deriv F z]:=by
 let g:J->aU:=fun w=>aA.f5 s (F w);have h:ij Q F z:=i.restrictScalars Q
 have b:il iR (zR 3) g z :=((ap (aA.f8 s)).mdifferentiable
   (by simp) (F z)).comp z h.mdifferentiableAt
 have e:g z∈(aA.chart s).source:=⟨F z,rfl⟩;have c:=bU l ⟨s,rfl⟩ e b (1:J) I;have a:aA.chart s∘g=F:=funext fun w=>aA.gC s (F w);have k:fderiv Q F z=(fderiv J F z).restrictScalars Q :=(i.hasFDerivAt.restrictScalars Q).fderiv
 have d:fderiv J F z 1=deriv F z:=by
  rw[i.hasDerivAt.hasFDerivAt.fderiv];simp
 have j:fderiv J F z I=I•deriv F z:=by
  rw[←d,←(fderiv J F z).map_smul I (1:J),smul_eq_mul,jj]
 unfold aF
 have f:aA.chart s (g z)=F z:=aA.gC s (F z);rw[c,f,a,k];simp[d,j]
lemma cv
 (p:∀ x:aU,TangentSpace (zC 3) x [⋀^Fin 2]→L[Q] Q)
 {g:J->aU} {φ:J->J} {z:J}
 (hg:il iR (zR 3) g (φ z))
 (l:ij J φ z) :
 aF 3 p (g∘φ) z=‖deriv φ z‖^2*aF 3 p g (φ z):=by
 have : jJ (zR 3) ∞ aU:=aH 3 aU;have f:ij Q φ z:=l.restrictScalars Q
 have q:∀ w:J,fderiv Q φ z w=deriv φ z*w:=fun w=>by
  rw[(l.hasFDerivAt.restrictScalars Q).fderiv,kX]
  have:=iZ (fun L:J →L[J] J=>L w) l.hasDerivAt.hasFDerivAt.fderiv
  simp[this,mul_comm]
 have h:=i2 z hg f.mdifferentiableAt
 have m:∀ w:J,mfderiv iR (zR 3) (g∘φ) z w =
  mfderiv iR (zR 3) g (φ z) (deriv φ z*w):=fun w=>by
  rw[h];change(mfderiv iR (zR 3) g (φ z))
   ((mfderiv iR iR φ z) w)=_
  rw[az f];exact iZ (mfderiv iR (zR 3) g (φ z)) (q w)
 simp only[aF,comp_apply,m,jj];set c:J:=deriv φ z;set L:J →L[Q] TangentSpace (zC 3) (g (φ z)) :=mfderiv iR (zR 3) g (φ z);set α:=p (g (φ z))
 have r:L c=c.re•L (1:J)+c.im•L (I:J):=by
  have : c=c.re•(1:J)+c.im•I:=by simp[Complex.real_smul,Complex.re_add_im]
  conv_lhs=>rw[this]
  rw[lM,lG,lG]
 have o:L (c*I)=(-c.im)•L (1:J)+c.re•L (I:J):=by
  have : c*I=(-c.im)•(1:J)+c.re•I:=by
   calc
    c*I=(c.re+c.im*I)*I:=by rw[j1]
    _=c.re*I+c.im*(I*I):=by ring
    _=(-c.im)•(1:J)+c.re•I:=by rw[Complex.I_mul_I];simp[Complex.real_smul];ring
  rw[this,lM,lG,lG]
 have e:∀ u v,α ![v,u] = -α ![u,v]:=fun u v=>by
  have n:=α.toAlternatingMap.map_swap ![u,v] (show(0:Fin 2)≠1 by omega)
  have he:![u,v]∘Equiv.swap (0:Fin 2) 1=![v,u]:=by ext k;fin_cases k<;>rfl
  change α.toAlternatingMap ![v,u] = -α.toAlternatingMap ![u,v];rw[←he];exact n
 have d:∀ u,α ![u,u]=0:=fun u =>α.toAlternatingMap.map_eq_zero_of_eq ![u,u] (i:=0) (j:=1) rfl (by omega)
 have hl:∀(a b:Q) u v w,α ![a•u+b•v,w]=a*α ![u,w]+b*α ![v,w] :=fun a b u v w=>by
   have : ![a•u+b•v,w]=Function.update ![0,w] 0 (a•u+b•v):=by
    ext k;fin_cases k<;>rfl
   change α.toAlternatingMap _=_;rw[this,α.toAlternatingMap.map_update_add,α.toAlternatingMap.map_update_smul,α.toAlternatingMap.map_update_smul];simp only[smul_eq_mul];have t:Function.update ![0,w] 0 u=![u,w]:=by ext k;fin_cases k<;>rfl
   have s:Function.update ![0,w] 0 v=![v,w]:=by ext k;fin_cases k<;>rfl
   change _*α (Function.update ![0,w] 0 u)+_*α (Function.update ![0,w] 0 v)=_;rw[t,s]
 have hr:∀ w (a b:Q) u v,α ![w,a•u+b•v]=a*α ![w,u]+b*α ![w,v] :=fun w a b u v=>by rw[e,hl,e u w,e v w];ring
 calc
  α ![L c,L (c*I)]=α ![c.re•L 1+c.im•L I,(-c.im)•L 1+c.re•L I]:=by
   congr 1;ext k;fin_cases k;exact r;exact o
  _=‖c‖^2*α ![L 1,L I]:=by
     rw[hl,hr,hr,d,d,e (L I) (L 1),←Complex.normSq_eq_norm_sq,ka];ring
lemma bL
 {d:∀ x:aU,TangentSpace (zC 3) x [⋀^Fin 2]→L[Q] Q}
 (e:aV 3 d) (s:Fin 10) :
 ∃ M:Q,0<=M/\∀(w u:Fin 3->J),(∀ k,‖w k‖<=1)->‖u‖<=1 ->‖(localTwoForm 3 d (aA.chart s) w) ![u,I•u]‖<=M:=by
 let P:Set (fC 3):=pi Set.univ fun _:Fin 3=>closedBall (0:J) 1;have g:IsCompact P:=isCompact_univ_pi fun _=>io 0 1
 obtain⟨b,c⟩:=g.exists_bound_of_continuousOn
  ((e.smooth _ ⟨s,rfl⟩).continuousOn.mono (subset_univ _))
 refine⟨max b 0,i5 _ _,fun w u hw hu => ?_⟩
 have f:w∈P:=fun k _=>by simpa using hw k
 have h:‖I•u‖=‖u‖:=by rw[j2,norm_I,jm]
 calc
  ‖(localTwoForm 3 d (aA.chart s) w) ![u,I•u]‖
  ≤ ‖localTwoForm 3 d (aA.chart s) w‖ *∏ a:Fin 2,‖(![u,I•u]:Fin 2->Fin 3->J) a‖ :=(localTwoForm 3 d (aA.chart s) w).le_opNorm _
  _=‖localTwoForm 3 d (aA.chart s) w‖*(‖u‖*‖u‖):=by
     simp[Fin.prod_univ_two,h]
  _<=max b 0*1:=mul_le_mul ((c w f).trans (i7 _ _))
     (by nlinarith [iV u]) (jH (iV u) (iV u))
     (i5 _ _)
  _=max b 0:=jj _
lemma dL
 {e:∀ x:aU,TangentSpace (zC 3) x [⋀^Fin 2]→L[Q] Q}
 (v:aV 3 e) :
 ab 3 e bH=ab 3 e bc+ab 3 e cI:=by
 have : jJ (zR 3) ∞ aU:=aH 3 aU
 let Lcurve:∀ s:Q,0<s->aO 3 aU:=fun s hs =>{
   g0:=fun y=>aA.f5 4 ![0,y,(s:J)]
   gInf:=fun N=>aA.f5 8 ![N*((s:J))⁻¹,0,N]
   gx:=aa 4 _ (bS iX jS iX)
   gl:=aa 8 _
    (bS (contDiff_id.mul iX) iX jS)
   glue:=fun y hy=>by
    have hi:y≠0:=fun h=>by simp[h] at hy
    have a0:(s:J)≠0:=Complex.ofReal_ne_zero.mpr hs.ne';rw[c5 0 y (s:J) hi,ly,cZ 0 (y*(s:J)) y⁻¹ (lU hi a0)];congr 1;ext k;fin_cases k<;>simp[mul_comm]}
 have h5:∀(s:Q) (hs:0<s),ab 3 e (Lcurve s hs)=ab 3 e bH:=by
  intro s hs;have a0:(s:J)≠0:=Complex.ofReal_ne_zero.mpr hs.ne'
  exact cO v bH (Lcurve s hs) i9
   (H0:=fun p=>aA.f5 0 ![0,p.2,(p.1:J)*(s:J)⁻¹])
   (HInf:=fun p=>aA.f5 8 ![p.2*((p.1:J)*(s:J)⁻¹),0,p.2])
   (bB 0 _ (bS iX jr
    ((ofRealCLM.contDiff.comp j7).mul iX)))
   (bB 8 _ (bS
    (contDiff_snd.mul ((ofRealCLM.contDiff.comp j7).mul iX))
    iX jr))
   (fun t _ y hy=>by
    simpa using(dd 0 y ((t:J)*(s:J)⁻¹) (fun h=>by simp[h] at hy)).symm)
   ⟨fun _ _=>by simp[bH],fun _ _=>by simp[bH]⟩
   ⟨fun y _=>by
    simp only[ofReal_one,jm,Lcurve];rw[c7 0 y (s:J)⁻¹ (jv a0)];simp,
    fun _ _=>by simp[Lcurve]⟩
 let ann:Q->Q->Set (Q×Q):=fun a b=>{p | a<‖aC p‖/\‖aC p‖<b}
 have j:∀ a b,IsOpen (ann a b):=fun a b =>(isOpen_lt ix (continuous_norm.comp aQ)).inter
   (isOpen_lt (continuous_norm.comp aQ) ix)
 have g:∀ r:Q,volume {p:Q×Q | ‖aC p‖=r}=0:=by
  intro r
  by_cases hr:0<r
  · have eQ:MeasurableSet {p:Q×Q | ‖aC p‖=r} :=(lV (continuous_norm.comp aQ) ix).measurableSet;rw[←lintegral_indicator_one eQ,←lintegral_comp_polarCoord_symm]
    have h0:∀ q∈polarCoord.target,ENNReal.ofReal q.1•({p:Q×Q | ‖aC p‖=r}).indicator 1 (polarCoord.symm q) =
     ({r}×ˢIoo (-rP) rP).indicator (fun x=>ENNReal.ofReal x.1) q:=by
     rintro ⟨O,H⟩ hq
     simp only[polarCoord_target,kY,mem_Ioi,mem_Ioo] at hq
     have hn:‖aC (polarCoord.symm (O,H))‖=O:=by
      rw[ag,jL,ia hq.1.le,jG,jj]
     classical
     simp only[indicator_apply,mem_ofPred_eq,hn,kY,jz,mem_Ioo,hq.2,and_true,Pi.one_apply]
     split_ifs<;>simp[mul_zero]
    rw[setLIntegral_congr_fun polarCoord.open_target.measurableSet h0]
    have ht:∫⁻ q in polarCoord.target,({r}×ˢIoo (-rP) rP).indicator (fun x=>ENNReal.ofReal x.1) q ≤
     ENNReal.ofReal r*volume ({r}×ˢIoo (-rP) rP):=by
     calc
      _<=∫⁻ q:Q×Q,
         ({r}×ˢIoo (-rP) rP).indicator (fun _=>ENNReal.ofReal r) q:=by
         refine(setLIntegral_le_lintegral _ _).trans
          (lintegral_mono fun q => ?_)
         classical simp only[indicator_apply,kY,jz]
         split_ifs with h<;>simp[h]
      _=ENNReal.ofReal r*volume ({r}×ˢIoo (-rP) rP):=by
         rw[lintegral_indicator_const
          ((measurableSet_singleton r).prod measurableSet_Ioo)]
    have ho:volume ({r}×ˢIoo (-rP) rP)=0:=by
     rw[show(volume:Measure (Q×Q))=volume.prod volume from rfl,Measure.prod_prod]
     simp
    rw[ho,lR] at ht;exact nonpos_iff_eq_zero.mp ht
  · rcases lt_or_eq_of_le (not_lt.mp hr) with hneg | rfl
    · have hT:{p:Q×Q | ‖aC p‖=r} = ∅ :=by
       ext p;simp only[mem_ofPred_eq,mem_empty_iff_false,iff_false]
       have:=iV (aC p);linarith
      rw[hT,measure_empty]
    · have : {p:Q×Q | ‖aC p‖=0}={(0,0)}:=by
       ext ⟨x,y⟩;simp only[mem_ofPred_eq,norm_eq_zero,jz,Prod.mk.injEq]
       exact⟨fun h=>⟨by simpa[aC] using iZ Complex.re h,
        by simpa[aC] using iZ Complex.im h⟩,fun⟨hx,hy⟩=>by simp[aC,hx,hy]⟩
      rw[this];simp
 have X:∀(s:Q) (hs:0<s),s<1 ->bA 3 e (Lcurve s hs).gInf 1 =
   (∫ p in ann (sqrt s) 1,aF 3 e (fun N=>aA.f5 5 ![0,(s:J)*N⁻¹,N]) (aC p)) +
   (∫ p in ann (sqrt s) 1,aF 3 e (fun l=>aA.f5 5 ![0,l,(s:J)*l⁻¹]) (aC p)) +
   (∫ p in ann 0 1,aF 3 e (fun E=>aA.f5 8 ![E,0,(s:J)*E]) (aC p)):=by
  intro s hs hj;have i:0<sqrt s:=Real.sqrt_pos.mpr hs;have o:sqrt s<1:=by rwa[Real.sqrt_lt' i9,one_pow]
  have cB:s<sqrt s:=by
   calc
    s=sqrt s*sqrt s:=(kR hs.le).symm
    _<1*sqrt s:=mul_lt_mul_of_pos_right o i
    _=sqrt s:=jm _
  set D:=(Lcurve s hs).gInf
  have c2:IntegrableOn (fun p=>aF 3 e D (aC p)) (aL 0 1):=by
   obtain⟨M,hM⟩:=(io (0:J) 1).exists_bound_of_continuousOn
    ((aY v iv (Lcurve s hs).gl).mono
     (ii (by norm_num)))
   have : IsFiniteMeasure (volume.restrict (aL 0 1)) :=⟨by rw[jw];exact am 0 1⟩
   refine(integrable_const M).mono'
    (((aY v iv (Lcurve s hs).gl).comp
     aQ.continuousOn fun p (hp:‖aC p-0‖<1) =>mem_ball.mpr (by simpa using lt_trans hp (by norm_num))).aestronglyMeasurable
     (aE 0 1)) ?_
   filter_upwards[ae_restrict_mem (aE 0 1)] with p (hp:‖aC p-0‖<1)
   exact hM _ (mem_closedBall.mpr (by simpa using hp.le))
  let Uall:Set (Q×Q):=(ann 0 s∪ann s (sqrt s))∪ann (sqrt s) 1
  have G:Uall⊆aL 0 1:=by
   rintro p ((hp | hp) | hp)<;>simp only[aL,ja,mem_ofPred_eq] <;>
    linarith [hp.2]
  have a1:volume (aL 0 1 \ Uall)=0:=by
   refine measure_mono_null (fun p ⟨(hp:‖aC p-0‖<1),hnot⟩ => ?_)
    (measure_union_null (measure_union_null (g 0) (g s))
     (g (sqrt s)))
   rw[ja] at hp;have hI:=iV (aC p);simp only[Uall,ann,mem_union,mem_ofPred_eq] at hnot ⊢
   by_cases h0:‖aC p‖=0
   · exact Or.inl (Or.inl h0)
   · by_cases h1:‖aC p‖=s
     · exact Or.inl (Or.inr h1)
     · by_cases h2:‖aC p‖=sqrt s
       · exact Or.inr h2
       · exfalso;rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
         · exact hnot (Or.inl (Or.inl ⟨lX hI (Ne.symm h0),hlt1⟩))
         · rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
           · exact hnot (Or.inl (Or.inr ⟨hgt1,hlt2⟩))
           · exact hnot (Or.inr ⟨hgt2,hp⟩)
  have d3:bA 3 e D 1 =
   (∫ p in ann (sqrt s) 1,aF 3 e D (aC p)) +
   (∫ p in ann s (sqrt s),aF 3 e D (aC p)) +
   (∫ p in ann 0 s,aF 3 e D (aC p)):=by
   unfold bA
   rw[setIntegral_congr_set
    (ae_eq_set.mpr ⟨a1,by rw[sdiff_eq_empty.mpr G,measure_empty]⟩)]
   have hS:Disjoint (ann 0 s∪ann s (sqrt s)) (ann (sqrt s) 1) :=disjoint_left.mpr fun p hp hq=>by rcases hp with hp | hp<;>linarith [hp.2,hq.1]
   have hQ:Disjoint (ann 0 s) (ann s (sqrt s)) :=disjoint_left.mpr fun p hp hq=>by linarith [hp.2,hq.1]
   rw[setIntegral_union hS ((j _ _).measurableSet)
    (c2.mono_set fun p hp=>G (Or.inl hp))
    (c2.mono_set fun p hp=>G (Or.inr hp)),
    setIntegral_union hQ ((j _ _).measurableSet)
    (c2.mono_set fun p hp=>G (Or.inl (Or.inl hp)))
    (c2.mono_set fun p hp=>G (Or.inl (Or.inr hp)))]
   ring
  have a0:(s:J)≠0:=Complex.ofReal_ne_zero.mpr hs.ne'
  have T:∀ N:J,N≠0->D N=aA.f5 5 ![0,(s:J)*N⁻¹,N]:=by
   intro N hG;rw[cZ 0 ((s:J)*N⁻¹) N (lU a0 (jv hG))];simp[D,Lcurve,mul_comm]
  have e8:(∫ p in ann (sqrt s) 1,aF 3 e D (aC p)) =
   ∫ p in ann (sqrt s) 1,aF 3 e (fun N=>aA.f5 5 ![0,(s:J)*N⁻¹,N]) (aC p):=by
   refine setIntegral_congr_fun (j _ _).measurableSet fun p hp => ?_
   have hk:aC p≠0:=fun h=>by
    have : sqrt s<‖aC p‖:=hp.1;rw[h,jP] at this;linarith
   have e4:D =ᶠ[𝓝 (aC p)] fun N=>aA.f5 5 ![0,(s:J)*N⁻¹,N] :=iT (isOpen_ne.mem_nhds hk) T;simp only[aF,e4.mfderiv_eq];rw[T _ hk]
  have n:∀(a b:Q),0<=a->a<b->b<=1->∀(f:J->Q),ContinuousOn f {z | a<‖z‖/\‖z‖<b} ->(∃ B:Q,∀ z,a<‖z‖->‖z‖<b->‖f z‖<=B) ->(∫ p in ann a b,f (aC p)) =
    ∫ O in Ioo a b,O*(∫ H in Ioo (-rP) rP,f ((O:J)*exp ((H:J)*I))):=by
   intro a b ha hab hb1 f hcf ⟨B,hB⟩;rw[←integral_indicator (j a b).measurableSet, ←integral_comp_polarCoord_symm];let R:Set (Q×Q):=Ioo a b×ˢIoo (-rP) rP
   have e0:∀ q∈polarCoord.target,q.1•(ann a b).indicator (fun p=>f (aC p)) (polarCoord.symm q) =
     R.indicator (fun q=>q.1*f ((q.1:J)*exp ((q.2:J)*I))) q:=by
    rintro ⟨O,H⟩ hq
    simp only[polarCoord_target,kY,mem_Ioi,mem_Ioo] at hq
    have hn:‖aC (polarCoord.symm (O,H))‖=O:=by
     rw[ag,jL,ia hq.1.le,jG,jj]
    classical
    simp only[ann,R,indicator_apply,mem_ofPred_eq,kY,mem_Ioo,hq.2,and_true,smul_eq_mul,ag]
    have hn':‖(O:J)*exp ((H:J)*I)‖=O:=by
     rw[←ag];exact hn
    rw[hn'];split_ifs<;>simp
   rw[setIntegral_congr_fun polarCoord.open_target.measurableSet e0,setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),inter_eq_right.mpr fun⟨O,H⟩ h=>⟨jT ha h.1.1,h.2⟩]
   have eM:IntegrableOn (fun q:Q×Q =>
    q.1*f ((q.1:J)*exp ((q.2:J)*I))) R:=by
    have : IsFiniteMeasure (volume.restrict R):=⟨by
     rw[jw,show(volume:Measure (Q×Q))=volume.prod volume from rfl,Measure.prod_prod,k4,k4];exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
    have e2:ContinuousOn (fun q:Q×Q =>q.1*f ((q.1:J)*exp ((q.2:J)*I))) R :=continuousOn_fst.mul (hcf.comp
      ((ofRealCLM.continuous.comp jy).mul
       (((ofRealCLM.continuous.comp kZ).mul ix).cexp)).continuousOn
      fun⟨O,H⟩ h=>by
       simp only[mem_ofPred_eq,jL,ia (ha.trans h.1.1.le),jG,jj];exact h.1)
    refine(integrable_const (max B 0)).mono'
     (e2.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)) ?_
    filter_upwards[ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with⟨O,H⟩ hq
    have S:0<O:=jT ha hq.1.1;have bt:O<=1:=hq.1.2.le.trans hb1;rw[jL,kK S.le]
    have hK:‖f ((O:J)*exp ((H:J)*I))‖<=max B 0 :=(hB _ (by simp[abs_of_pos S,hq.1.1]) (by simp[abs_of_pos S,hq.1.2])).trans
      (i7 _ _)
    calc
     O*‖f ((O:J)*exp ((H:J)*I))‖<=1*max B 0 :=mul_le_mul bt hK (iV _) ik
     _=max B 0:=jm _
   rw[show(volume:Measure (Q×Q))=volume.prod volume from rfl,setIntegral_prod _ eM]
   refine setIntegral_congr_fun measurableSet_Ioo fun O _ => ?_
   rw[integral_const_mul]
  obtain⟨M5,d2,gE⟩:=bL v 5
  let g4:J->aU:=fun l=>aA.f5 5 ![0,l,(s:J)*l⁻¹]
  have eF:ContMDiffOn iR (zR 3) ∞ g4 {l | l≠0}:=by
   refine(ap (aA.f8 5)).comp_contMDiffOn ?_
   refine ContDiffOn.contMDiffOn ?_
   rw[contDiffOn_pi];intro k;fin_cases k
   · exact jN
   · exact j8
   · exact contDiffOn_const.mul (contDiffOn_id.inv fun _ h=>h)
  have e3:∀ l:J,sqrt s<‖l‖->‖l‖<1->‖aF 3 e g4 l‖<=M5:=by
   intro l h1 h2;have c1:l≠0:=fun h=>by simp[h] at h1;linarith
   have Y:HasDerivAt (fun w:J=>(![0,w,(s:J)*w⁻¹]:Fin 3->J))
    ![0,1,-((s:J)*(l^2)⁻¹)] l:=by
    rw[hasDerivAt_pi];intro k;fin_cases k
    · exact ig l 0
    · exact i8 l
    · simpa[mul_neg,neg_div,div_eq_mul_inv] using(kL c1).const_mul (s:J)
   rw[af e 5 Y.differentiableAt,Y.deriv]
   refine gE _ _ (fun k => ?_) ?_
   · fin_cases k
     · simp
     · exact h2.le
     · change ‖(s:J)*l⁻¹‖<=1;rw[jL,ia hs.le,jO]
       calc
        s*‖l‖⁻¹<=s*(sqrt s)⁻¹ :=iS (inv_anti₀ i h1.le) hs.le
        _=sqrt s:=by
           exact((eq_mul_inv_iff_mul_eq₀ i.ne').mpr (kR hs.le)).symm
        _<=1:=o.le
   · refine pi_norm_le_iff_of_nonneg ik |>.mpr fun k => ?_
     fin_cases k
     · simp
     · simp
     · change ‖-((s:J)*(l^2)⁻¹)‖<=1;rw[kU,jL,ia hs.le,jO,k0]
       have hD:s<=‖l‖^2:=by
        calc
         s=sqrt s^2:=(lo hs.le).symm
         _<=‖l‖^2:=sq_le_sq' (by linarith) h1.le
       exact(mul_inv_le_iff₀ (sq_pos_of_pos (lt_trans i h1))).mpr (by linarith)
  have ct:∃ B:Q,∀ z:J,‖z‖<1->‖aF 3 e D z‖<=B:=by
   obtain⟨B,hB⟩:=(io (0:J) 1).exists_bound_of_continuousOn
    ((aY v iv (Lcurve s hs).gl).mono
     (ii (by norm_num)))
   exact⟨B,fun z hz=>hB z (by simpa using hz.le)⟩
  have hP:(∫ p in ann s (sqrt s),aF 3 e D (aC p)) =
   ∫ p in ann (sqrt s) 1,aF 3 e g4 (aC p):=by
   rw[n s (sqrt s) hs.le cB o.le (aF 3 e D)
    ((aY v iv (Lcurve s hs).gl).mono
     fun z hz=>mem_ball.mpr (by simpa using lt_trans hz.2 (by linarith)))
    (let ⟨B,hB⟩:=ct;⟨B,fun z _ hz=>hB z (lt_trans hz o)⟩),
    n (sqrt s) 1 i.le o le_rfl (aF 3 e g4)
     ((aY v isOpen_ne eF).mono
      fun z hz=>fun h=>by simp[h] at hz;linarith)
     ⟨M5,e3⟩]
   let ψ:Q->Q:=fun u=>s*u⁻¹
   have P:ψ '' Ioo (sqrt s) 1=Ioo s (sqrt s):=by
    ext O;simp only[ψ,mem_image,mem_Ioo];constructor
    · rintro ⟨u,⟨hu1,hu2⟩,rfl⟩
      have bp:0<u:=lt_trans i hu1
      refine⟨?_,?_⟩
      · rw[lt_mul_inv_iff₀ bp];nlinarith
      · rw[mul_inv_lt_iff₀ bp]
        calc
         s=sqrt s*sqrt s:=(kR hs.le).symm
         _<sqrt s*u:=kS hu1 i
    · rintro ⟨bt,hρ2⟩
      have S:0<O:=lt_trans hs bt
      refine⟨s*O⁻¹,⟨?_,?_⟩,?_⟩
      · rw[lt_mul_inv_iff₀ S]
        calc
         sqrt s*O<sqrt s*sqrt s:=kS hρ2 i
         _=s:=kR hs.le
      · exact(mul_inv_lt_iff₀ S).mpr (by linarith)
      · field_simp [hs.ne',S.ne']
   have b2:∀ u∈Ioo (sqrt s) 1,
    HasDerivWithinAt ψ (-(s*(u^2)⁻¹)) (Ioo (sqrt s) 1) u:=fun u hu=>by
    have bp:u≠0:=(lt_trans i hu.1).ne'
    simpa[ψ,mul_neg,neg_div,div_eq_mul_inv] using
     ((kL bp).const_mul s).hasDerivWithinAt
   have U:Set.InjOn ψ (Ioo (sqrt s) 1):=fun it hF jt hN heq =>inv_injective (mul_left_cancel₀ hs.ne' heq)
   rw[←P,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    b2 U]
   refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
   have bp:0<u:=lt_trans i hu.1;simp only[ψ,smul_eq_mul,abs_neg,kk (lc hs (inv_pos.mpr (sq_pos_of_pos bp)))]
   have hZ:(∫ H in Ioo (-rP) rP,aF 3 e D (((s*u⁻¹:Q):J)*exp ((H:J)*I))) =
    ∫ H in Ioo (-rP) rP,aF 3 e D (((s*u⁻¹:Q):J)*exp (((-H:Q):J)*I)):=by
    have hh:=lm (a := -rP) (b:=rP)
     (fun H=>aF 3 e D (((s*u⁻¹:Q):J)*exp ((H:J)*I)))
    rw[neg_neg] at hh
    rw[←integral_Ioc_eq_integral_Ioo,
     ←jB (by linarith [kd]),
     ←hh,jB (by linarith [kd]),
     integral_Ioc_eq_integral_Ioo]
   rw[hZ]
   have e7:∀ H∈Ioo (-rP) rP,(s*(u^2)⁻¹)^2 *aF 3 e D (((s*u⁻¹:Q):J)*exp (((-H:Q):J)*I)) =
    aF 3 e g4 ((u:J)*exp ((H:J)*I)):=by
    intro H _;let l:J:=(u:J)*exp ((H:J)*I)
    have d1:‖l‖=u:=by
     rw[jL,ia bp.le,jG,jj]
    have c1:l≠0:=fun h=>by rw[h,jP] at d1;linarith
    let φ:J->J:=fun w=>(s:J)*w⁻¹
    have g5:φ l=((s*u⁻¹:Q):J)*exp (((-H:Q):J)*I):=by
     simp only[φ,l,mul_inv,ofReal_mul,ofReal_inv,←lN];have : -((H:J)*I)=((-H:Q):J)*I:=by push_cast;ring
     rw[this];ring
    have aI:HasDerivAt φ (-((s:J)*(l^2)⁻¹)) l:=by
     simpa[φ,mul_neg,neg_div,div_eq_mul_inv] using(kL c1).const_mul (s:J)
    have eE:‖deriv φ l‖=s*(u^2)⁻¹:=by
     rw[aI.deriv,kU,jL,ia hs.le,jO,k0,d1]
    have Z:φ l∈ball (0:J) (9/8):=by
     simp only[φ,iq,iQ,jL,ia hs.le,jO,d1];have d0:s*u⁻¹∈Ioo s (sqrt s):=P▸⟨u,hu,rfl⟩;linarith [d0.2]
    have dw:il iR (zR 3) D (φ l) :=((Lcurve s hs).gl.mdifferentiableOn (by simp)).mdifferentiableAt
      (isOpen_ball.mem_nhds Z)
    have K:=cv e dw aI.differentiableAt;rw[eE,g5] at K;rw[←K]
    have e4:D∘φ =ᶠ[𝓝 l] g4:=iT (isOpen_ne.mem_nhds c1)
     fun w hw=>by
      simp only[comp_apply];rw[T (φ w) (lU a0 (jv hw))];simp only[φ,g4,mul_inv,inv_inv];congr 2;field_simp [a0]
    have heqpt:(D∘φ) l=g4 l:=e4.self_of_nhds;simp only[aF,comp_apply] at heqpt ⊢
    have hA:mfderiv iR (zR 3) (D∘φ) l =
     mfderiv iR (zR 3) g4 l:=e4.mfderiv_eq
    have h1:mfderiv iR (zR 3) (D∘φ) l (1:J) =
     mfderiv iR (zR 3) g4 l (1:J):=iZ (fun L=>L (1:J)) hA
    have h2:mfderiv iR (zR 3) (D∘φ) l (I:J) =
     mfderiv iR (zR 3) g4 l (I:J):=iZ (fun L=>L I) hA
    change(e (D (φ l))) ![mfderiv iR (zR 3) (D∘φ) l (1:J),mfderiv iR (zR 3) (D∘φ) l I] =
     (e (g4 l)) ![mfderiv iR (zR 3) g4 l (1:J),mfderiv iR (zR 3) g4 l I]
    revert h1 h2;rw[heqpt];intro h1 h2;rw[h1,h2]
   have dm:s*(u^2)⁻¹*(s*u⁻¹)=u*(s*(u^2)⁻¹)^2:=by
    field_simp [bp.ne']
   rw[←ji,dm,ji,←integral_const_mul];congr 1
   exact setIntegral_congr_fun measurableSet_Ioo e7
  let g8:J->aU:=fun E=>aA.f5 8 ![E,0,(s:J)*E];have c0:ContMDiffOn iR (zR 3) ∞ g8 (ball 0 (9/8)) :=aa 8 _ (bS jS iX (contDiff_const.mul jS))
  have eB:∃ B:Q,∀ z:J,‖z‖<1->‖aF 3 e g8 z‖<=B:=by
   obtain⟨B,hB⟩:=(io (0:J) 1).exists_bound_of_continuousOn
    ((aY v iv c0).mono
     (ii (by norm_num)))
   exact⟨B,fun z hz=>hB z (by simpa using hz.le)⟩
  have ih:(∫ p in ann 0 s,aF 3 e D (aC p)) =
   ∫ p in ann 0 1,aF 3 e g8 (aC p):=by
   rw[n 0 s le_rfl hs hj.le (aF 3 e D)
    ((aY v iv (Lcurve s hs).gl).mono
     fun z hz=>mem_ball.mpr (by simpa using lt_trans hz.2 (by linarith)))
    (let ⟨B,hB⟩:=ct;⟨B,fun z _ hz=>hB z (lt_trans hz hj)⟩),
    n 0 1 le_rfl i9 le_rfl (aF 3 e g8)
     ((aY v iv c0).mono
      fun z hz=>mem_ball.mpr (by simpa using lt_trans hz.2 (by norm_num)))
     (let ⟨B,hB⟩:=eB;⟨B,fun z _ hz=>hB z hz⟩)]
   let ψ:Q->Q:=fun u=>s*u
   have P:ψ '' Ioo 0 1=Ioo 0 s:=by
    ext O;simp only[ψ,mem_image,mem_Ioo]
    exact⟨fun⟨u,⟨hu1,hu2⟩,h⟩=>h▸⟨lc hs hu1,by nlinarith⟩,
     fun⟨bt,hρ2⟩=>⟨s⁻¹*O,⟨lc (inv_pos.mpr hs) bt,(inv_mul_lt_iff₀ hs).mpr (by linarith)⟩,by field_simp [hs.ne']⟩⟩
   have b2:∀ u∈Ioo (0:Q) 1,HasDerivWithinAt ψ s (Ioo 0 1) u:=fun u _=>by
    simpa[ψ] using((i8 u).const_mul s).hasDerivWithinAt
   have U:Set.InjOn ψ (Ioo 0 1):=fun _ _ _ _ h=>mul_left_cancel₀ hs.ne' h
   rw[←P,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    b2 U]
   refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
   simp only[ψ,smul_eq_mul,kk hs];have dm:s*(s*u)=u*s^2:=by ring
   rw[←ji,dm,ji,←integral_const_mul];congr 1
   refine setIntegral_congr_fun measurableSet_Ioo fun H _ => ?_
   let E:J:=(u:J)*exp ((H:J)*I);let φ:J->J:=fun w=>(s:J)*w;have aI:HasDerivAt φ (s:J) E:=by simpa[φ] using(i8 E).const_mul (s:J)
   have a2:φ E∈ball (0:J) (9/8):=by
    simp only[φ,E,iq,iQ,jL,ia hs.le,ia hu.1.le,jG,jj];nlinarith [hu.2]
   have dw:il iR (zR 3) D (φ E) :=((Lcurve s hs).gl.mdifferentiableOn (by simp)).mdifferentiableAt
     (isOpen_ball.mem_nhds a2)
   have K:=cv e dw aI.differentiableAt;rw[aI.deriv,ia hs.le] at K
   have e6:D∘φ=g8:=by
    ext w;simp only[comp_apply,D,Lcurve,φ,g8];congr 1;ext k;fin_cases k<;>simp[mul_comm,a0]
   rw[e6] at K
   have hf:φ E=((s*u:Q):J)*exp ((H:J)*I):=by
    simp[φ,E,mul_assoc]
   rw[←hf,←K]
  rw[d3,e8,hP,ih]
 let sm:ℕ->Q:=fun m=>((m+2:ℕ):Q)⁻¹;have d:∀ m,0<sm m:=fun m=>inv_pos.mpr (by positivity)
 have A:∀ m,sm m<1:=fun m=>inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega:1<m+2))
 have C:Filter.Tendsto sm atTop (𝓝 0) :=tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
 have cE:Filter.Tendsto (fun m=>sqrt (sm m)) atTop (𝓝 0):=by
  have h:=(Real.continuous_sqrt.tendsto 0).comp C;rwa[Real.sqrt_zero] at h
 have : IsFiniteMeasure (volume.restrict (aL 0 1)) :=⟨by rw[jw];exact am 0 1⟩
 have ev:∀ᵐ p ∂(volume.restrict (aL 0 1)),0<‖aC p‖:=by
  rw[ae_iff,Measure.restrict_apply' (aE 0 1)]
  refine measure_mono_null (fun p ⟨hp,_⟩ => ?_) (g 0)
  exact le_antisymm (not_lt.mp hp) (iV _)
 obtain⟨M4,_,hL⟩:=bL v 4
 have g1:Filter.Tendsto (fun m=>bA 3 e (Lcurve (sm m) (d m)).g0 1)
  atTop (𝓝 (bA 3 e bc.g0 1)):=by
  refine tendsto_integral_of_dominated_convergence (fun _=>M4) ?_
   (integrable_const M4) ?_ ?_
  · intro m
    exact(((aY v iv
     (Lcurve (sm m) (d m)).gx).comp aQ.continuousOn
     fun p (hp:‖aC p-0‖<1) =>mem_ball.mpr (by simpa using lt_trans hp (by norm_num)))).aestronglyMeasurable
     (aE 0 1)
  · intro m
    filter_upwards[ae_restrict_mem (aE 0 1)] with p (hp:‖aC p-0‖<1)
    rw[ja] at hp
    have hd:HasDerivAt (fun y:J=>(![0,y,(sm m:J)]:Fin 3->J)) ![0,1,0] (aC p):=by
     rw[hasDerivAt_pi];intro k;fin_cases k
     · exact ig _ _
     · exact i8 _
     · exact ig _ _
    change ‖aF 3 e (fun y=>aA.f5 4 ![0,y,(sm m:J)]) (aC p)‖<=M4;rw[af e 4 hd.differentiableAt,hd.deriv]
    refine hL _ _ (fun k=>by
     fin_cases k
     · simp
     · exact hp.le
     · simp[abs_of_pos (d m),(A m).le])
     (pi_norm_le_iff_of_nonneg ik |>.mpr fun k=>by fin_cases k<;>simp)
  · filter_upwards[ae_restrict_mem (aE 0 1)] with p (hp:‖aC p-0‖<1)
    have hd:∀ c:J,HasDerivAt (fun y:J=>(![0,y,c]:Fin 3->J)) ![0,1,0] (aC p) :=fun c=>by
      rw[hasDerivAt_pi];intro k;fin_cases k
      · exact ig _ _
      · exact i8 _
      · exact ig _ _
    have b1:∀ m,aF 3 e (Lcurve (sm m) (d m)).g0 (aC p) =
     (localTwoForm 3 e (aA.chart 4) ![0,aC p,(sm m:J)])
      ![![0,1,0],I•![0,1,0]]:=fun m=>by
     change aF 3 e (fun y=>aA.f5 4 ![0,y,(sm m:J)]) (aC p)=_;rw[af e 4 (hd _).differentiableAt,(hd _).deriv]
    have bI:aF 3 e bc.g0 (aC p) =
     (localTwoForm 3 e (aA.chart 4) ![0,aC p,0])
      ![![0,1,0],I•![0,1,0]]:=by
     change aF 3 e (fun y=>aA.f5 4 ![0,y,0]) (aC p)=_;rw[af e 4 (hd 0).differentiableAt,(hd 0).deriv]
    simp_rw [b1,bI]
    have hc:Continuous (fun s:Q =>(localTwoForm 3 e (aA.chart 4) ![0,aC p,(s:J)])
      ![![0,1,0],I•![0,1,0]]):=by
     have hw:Continuous (fun s:Q=>(![0,aC p,(s:J)]:Fin 3->J)):=by
      rw[continuous_pi_iff];intro k;fin_cases k<;>fun_prop
     have hl:Continuous (fun s:Q =>localTwoForm 3 e (aA.chart 4) ![0,aC p,(s:J)]) :=(v.smooth _ ⟨4,rfl⟩).continuousOn.comp_continuous hw fun _=>mem_univ _
     exact(((bO (fC 3)).continuous.comp hl).clm_apply ix).clm_apply
      ix
    exact(hc.tendsto 0).comp C
 obtain⟨M5,d2,gE⟩:=bL v 5
 have V:∀ swap:Bool,let F:Q->J->Fin 3->J:=fun s z =>
   if swap then ![0,z,(s:J)*z⁻¹] else ![0,(s:J)*z⁻¹,z]
  Filter.Tendsto (fun m=>∫ p in ann (sqrt (sm m)) 1,aF 3 e (fun z=>aA.f5 5 (F (sm m) z)) (aC p))
   atTop
   (𝓝 (bA 3 e (fun z=>aA.f5 5 (F 0 z)) 1)):=by
  intro swap F
  have Y:∀(s:Q) {z:J},z≠0->HasDerivAt (F s)
   (if swap then ![0,1,-((s:J)*(z^2)⁻¹)] else ![0,-((s:J)*(z^2)⁻¹),1]) z:=by
   intro s z hz
   cases swap<;>(
    simp only[F,ir,↓reduceIte];rw[hasDerivAt_pi];intro k;fin_cases k
    · exact ig z 0
    · first | exact i8 z |
       (simpa[mul_neg,neg_div,div_eq_mul_inv] using(kL hz).const_mul (s:J))
    · first | exact i8 z |
       (simpa[mul_neg,neg_div,div_eq_mul_inv] using(kL hz).const_mul (s:J)))
  have hv:∀ m,(∫ p in ann (sqrt (sm m)) 1,aF 3 e (fun z=>aA.f5 5 (F (sm m) z)) (aC p)) =
   ∫ p in aL 0 1,(ann (sqrt (sm m)) 1).indicator
    (fun q=>aF 3 e (fun z=>aA.f5 5 (F (sm m) z)) (aC q)) p:=by
   intro m;rw[setIntegral_indicator (j _ _).measurableSet,inter_eq_right.mpr fun p hp=>by simp[aL,hp.2]]
  simp_rw [hv]
  refine tendsto_integral_of_dominated_convergence (fun _=>M5) ?_
   (integrable_const M5) ?_ ?_
  · intro m
    have h3:ContMDiffOn iR (zR 3) ∞
     (fun z=>aA.f5 5 (F (sm m) z)) {z | z≠0}:=by
     refine(ap (aA.f8 5)).comp_contMDiffOn
      (ContDiffOn.contMDiffOn ?_)
     cases swap<;>(
      simp only[F,ir,↓reduceIte];rw[contDiffOn_pi];intro k;fin_cases k
      · exact jN
      · first | exact j8 | exact contDiffOn_const.mul (contDiffOn_id.inv fun _ h=>h)
      · first | exact j8 | exact contDiffOn_const.mul (contDiffOn_id.inv fun _ h=>h))
    have hR:ContinuousOn
     (fun q=>aF 3 e (fun z=>aA.f5 5 (F (sm m) z)) (aC q))
     (ann (sqrt (sm m)) 1) :=
     (aY v isOpen_ne h3).comp aQ.continuousOn
      fun q hq h0=>by
       have h1:=Real.sqrt_pos.mpr (d m);have h2:sqrt (sm m)<‖aC q‖:=hq.1;rw[h0,jP] at h2;linarith
    exact((aestronglyMeasurable_indicator_iff
     (j _ _).measurableSet).mpr
     (hR.aestronglyMeasurable (j _ _).measurableSet)).restrict
  · intro m
    filter_upwards[ae_restrict_mem (aE 0 1)] with p _
    classical rw[indicator_apply]
    split_ifs with hp
    · have ch:0<sqrt (sm m):=Real.sqrt_pos.mpr (d m);have b0:aC p≠0:=fun h=>by have h1:=hp.1;rw[h,jP] at h1;linarith
      rw[af e 5 (Y (sm m) b0).differentiableAt,(Y (sm m) b0).deriv]
      have g3:‖(sm m:J)*(aC p)⁻¹‖<=1:=by
       rw[jL,ia (d m).le,jO]
       calc
        sm m*‖aC p‖⁻¹<=sm m*(sqrt (sm m))⁻¹ :=iS (inv_anti₀ ch hp.1.le) (d m).le
        _=sqrt (sm m) :=by field_simp [ch.ne'];exact(lo (d m).le).symm
        _<=1:=(by
           have:=A m;rwa[Real.sqrt_lt' i9,one_pow] :
           sqrt (sm m)<1).le
      have g2:‖-((sm m:J)*(aC p^2)⁻¹)‖<=1:=by
       rw[kU,jL,ia (d m).le,jO,k0]
       refine(mul_inv_le_iff₀ (sq_pos_of_pos (lt_trans ch hp.1))).mpr ?_
       rw[jm]
       calc
        sm m=sqrt (sm m)^2:=(lo (d m).le).symm
        _<=‖aC p‖^2:=by nlinarith [hp.1,ch]
      refine gE _ _ (fun k => ?_) (pi_norm_le_iff_of_nonneg ik |>.mpr fun k => ?_)
      · have hrat1' : |sm m| * ‖aC p‖⁻¹<=1:=by simpa using g3
        cases swap<;>fin_cases k<;>simp[F,hp.2.le,hrat1',zero_le_one]
      · have hrat2' : |sm m| * (‖aC p‖^2)⁻¹<=1:=by simpa using g2
        cases swap<;>fin_cases k<;>simp[hrat2',zero_le_one]
    · simp[d2]
  · filter_upwards[ae_restrict_mem (aE 0 1),ev] with p
     (e8:‖aC p-0‖<1) hp0
    rw[ja] at e8;have b0:aC p≠0:=fun h=>by simp[h] at hp0
    let cs:Q->Fin 3->J:=fun s=>F s (aC p)
    let cx:Q->Fin 3->J:=fun s =>
     if swap then ![0,1,-((s:J)*(aC p^2)⁻¹)]
     else ![0,-((s:J)*(aC p^2)⁻¹),1]
    let val:Q->Q:=fun s =>(localTwoForm 3 e (aA.chart 5) (cs s)) ![cx s,I•cx s]
    have e1:Continuous val:=by
     have eL:Continuous cs:=by
      cases swap<;>(simp only[cs,F,ir,↓reduceIte];rw[continuous_pi_iff];intro k;fin_cases k<;>fun_prop)
     have dz:Continuous cx:=by
      cases swap<;>(simp only[cx,ir,↓reduceIte];rw[continuous_pi_iff];intro k;fin_cases k<;>fun_prop)
     have hb:Continuous (fun s=>localTwoForm 3 e (aA.chart 5) (cs s)) :=(v.smooth _ ⟨5,rfl⟩).continuousOn.comp_continuous eL fun _=>mem_univ _
     exact(((bO (fC 3)).continuous.comp hb).clm_apply dz).clm_apply
      ((ix (y:=I)).smul dz)
    have he:aF 3 e (fun z=>aA.f5 5 (F 0 z)) (aC p)=val 0:=by
     rw[af e 5 (Y 0 b0).differentiableAt,(Y 0 b0).deriv]
    rw[he]
    refine((e1.tendsto 0).comp C).congr' ?_
    filter_upwards[cE.eventually (gt_mem_nhds hp0)] with m hm
    have h7:p∈ann (sqrt (sm m)) 1:=⟨hm,e8⟩
    classical rw[indicator_apply,if_pos h7,af e 5 (Y (sm m) b0).differentiableAt,(Y (sm m) b0).deriv];rfl
 have gs:Filter.Tendsto (fun m=>∫ p in ann (sqrt (sm m)) 1,aF 3 e (fun N=>aA.f5 5 ![0,(sm m:J)*N⁻¹,N]) (aC p))
  atTop (𝓝 (bA 3 e bc.gInf 1)):=by
  simpa[bc] using V false
 have hg:Filter.Tendsto (fun m=>∫ p in ann (sqrt (sm m)) 1,aF 3 e (fun l=>aA.f5 5 ![0,l,(sm m:J)*l⁻¹]) (aC p))
  atTop (𝓝 (bA 3 e cI.g0 1)):=by
  simpa[cI] using V true
 obtain⟨M8,_,hU⟩:=bL v 8
 have eY:Filter.Tendsto (fun m=>∫ p in ann 0 1,aF 3 e (fun E=>aA.f5 8 ![E,0,(sm m:J)*E]) (aC p))
  atTop (𝓝 (bA 3 e cI.gInf 1)):=by
  have e9:∀ f:Q×Q->Q,(∫ p in ann 0 1,f p)=∫ p in aL 0 1,f p:=fun f=>by
   refine setIntegral_congr_set (ae_eq_set.mpr ⟨?_,?_⟩)
   · rw[sdiff_eq_empty.mpr fun p hp=>by simp[aL,hp.2],measure_empty]
   · refine measure_mono_null (fun p ⟨(hp:‖aC p-0‖<1),hnot⟩ => ?_) (g 0)
     rw[ja] at hp;exact le_antisymm (not_lt.mp fun h4=>hnot ⟨h4,hp⟩) (iV _)
  simp_rw [e9]
  have cP:∀(c z:J),HasDerivAt (fun E:J=>(![E,0,c*E]:Fin 3->J)) ![1,0,c] z :=fun c z=>by
    rw[hasDerivAt_pi];intro k;fin_cases k
    · exact i8 z
    · exact ig z 0
    · simpa using(i8 z).const_mul c
  refine tendsto_integral_of_dominated_convergence (fun _=>M8) ?_
   (integrable_const M8) ?_ ?_
  · intro m
    exact((aY v iv
     (aa 8 _
      (bS jS iX (contDiff_const.mul jS)))).comp
     aQ.continuousOn fun p (hp:‖aC p-0‖<1) =>mem_ball.mpr (by simpa using lt_trans hp (by norm_num))).aestronglyMeasurable
     (aE 0 1)
  · intro m
    filter_upwards[ae_restrict_mem (aE 0 1)] with p (hp:‖aC p-0‖<1)
    rw[ja] at hp;rw[af e 8 (cP _ _).differentiableAt,(cP _ _).deriv]
    refine hU _ _ (fun k=>by
     fin_cases k
     · exact hp.le
     · simp
     · change ‖(sm m:J)*aC p‖<=1;rw[jL,ia (d m).le];nlinarith [A m,hp.le,iV (aC p)])
     (pi_norm_le_iff_of_nonneg ik |>.mpr fun k=>by
      fin_cases k<;>simp[abs_of_pos (d m),(A m).le])
  · filter_upwards[ae_restrict_mem (aE 0 1)] with p _
    have b1:∀ m,aF 3 e (fun E=>aA.f5 8 ![E,0,(sm m:J)*E]) (aC p) =
     (localTwoForm 3 e (aA.chart 8) ![aC p,0,(sm m:J)*aC p])
      ![![1,0,(sm m:J)],I•![1,0,(sm m:J)]]:=fun m=>by
     rw[af e 8 (cP _ _).differentiableAt,(cP _ _).deriv]
    have bI:aF 3 e cI.gInf (aC p) =
     (localTwoForm 3 e (aA.chart 8) ![aC p,0,(0:J)*aC p])
      ![![1,0,0],I•![1,0,0]]:=by
     have hV:cI.gInf=fun E=>aA.f5 8 ![E,0,(0:J)*E]:=by
      ext E;simp[cI]
     rw[hV,af e 8 (cP 0 (aC p)).differentiableAt,(cP 0 (aC p)).deriv]
    simp_rw [b1,bI]
    have eL:Continuous (fun s:Q=>(![aC p,0,(s:J)*aC p]:Fin 3->J)):=by
     rw[continuous_pi_iff];intro k;fin_cases k<;>fun_prop
    have dz:Continuous (fun s:Q=>(![1,0,(s:J)]:Fin 3->J)):=by
     rw[continuous_pi_iff];intro k;fin_cases k<;>fun_prop
    have hb:Continuous (fun s:Q =>localTwoForm 3 e (aA.chart 8) ![aC p,0,(s:J)*aC p]) :=(v.smooth _ ⟨8,rfl⟩).continuousOn.comp_continuous eL fun _=>mem_univ _
    have hc:Continuous (fun s:Q =>(localTwoForm 3 e (aA.chart 8) ![aC p,0,(s:J)*aC p])
      ![![1,0,(s:J)],I•![1,0,(s:J)]]) :=
     (((bO (fC 3)).continuous.comp hb).clm_apply dz).clm_apply
      ((ix (y:=I)).smul dz)
    have h0:(localTwoForm 3 e (aA.chart 8) ![aC p,0,((0:Q):J)*aC p])
     ![![1,0,((0:Q):J)],I•![1,0,((0:Q):J)]] =
     (localTwoForm 3 e (aA.chart 8) ![aC p,0,0])
      ![![1,0,0],I•![1,0,0]]:=by simp only[ofReal_zero,ly]
    exact h0▸(hc.tendsto 0).comp C
 have eK:=g1.add ((gs.add hg).add eY)
 have e5:(fun m=>bA 3 e (Lcurve (sm m) (d m)).g0 1 +((∫ p in ann (sqrt (sm m)) 1,aF 3 e (fun N=>aA.f5 5 ![0,(sm m:J)*N⁻¹,N]) (aC p)) +(∫ p in ann (sqrt (sm m)) 1,aF 3 e (fun l=>aA.f5 5 ![0,l,(sm m:J)*l⁻¹]) (aC p)) +(∫ p in ann 0 1,aF 3 e (fun E=>aA.f5 8 ![E,0,(sm m:J)*E]) (aC p)))) =
  fun _=>ab 3 e bH:=by
  ext m
  rw[←X (sm m) (d m) (A m)];exact h5 (sm m) (d m)
 rw[e5] at eK;have heq:=tendsto_nhds_unique tendsto_const_nhds eK
 unfold ab at heq ⊢
 linarith
lemma cu
 {f:∀ x:aU,TangentSpace (zC 3) x [⋀^Fin 2]→L[Q] Q}
 (l:aV 3 f) :
 ab 3 f bc+ab 3 f dt+ab 3 f ex=0:=by
 have g:∀{α:∀ x:aU,TangentSpace (zC 3) x [⋀^Fin 2]→L[Q] Q},aV 3 α ->
  ab 3 α bc=ab 3 α bH-ab 3 α bT:=by
  intro α j;have h1:=dL j;have h2:=eZ j;linarith
 have b:bH.comp ai aP=bT:=by
  have h0:ai∘bH.g0=bT.g0:=by
   ext y;change ai (aA.f5 0 _)=_;rw[cc];congr 1;ext k;fin_cases k<;>rfl
  have o:ai∘bH.gInf=bT.gInf:=by
   ext n;change ai (aA.f5 8 _)=_;rw[cc];congr 1;ext k;fin_cases k<;>rfl
  rcases h1:bH with⟨a0,aI,_,_,_⟩
  rcases h2:bT with⟨b0,bI,_,_,_⟩
  rw[h1,h2] at h0 o;exact by simp[aO.comp,h0,o]
 let a:=a7 3 3 ai f;let c:=a7 3 3 ai a;have e:aV 3 a:=bZ aP l;have h:aV 3 c:=bZ aP e;have e0:=g l;have e1:=g e;have e2:=g h;have m:ab 3 a bc=ab 3 f dt :=bG aP f bc
 have p:ab 3 c bc=ab 3 f ex :=(bG aP a bc).trans
   (bG aP f dt)
 have s:ab 3 a bH=ab 3 f bT:=by
  rw[bG aP f bH,b]
 have r:ab 3 c bH=ab 3 a bT:=by
  rw[bG aP a bH,b]
 have q:ab 3 c bT=ab 3 f bH:=by
  rw[bG aP a bT,bG aP f (bT.comp ai aP)];congr 1
  have i:((bT.comp ai aP).comp
   ai aP).g0=bH.g0:=by
   ext y;rw[←b];exact dg (bH.g0 y)
  have d:((bT.comp ai aP).comp
   ai aP).gInf=bH.gInf:=by
   ext n;rw[←b];exact dg (bH.gInf n)
  cases hA:(bT.comp ai aP).comp
   ai aP
  cases hB:bH
  rw[hA,hB] at i d;simp only at i d;subst i d;rfl
 linarith
end FultonOdaCurves
section FiberProjectionAndLift
open OMA.S_mo_422823
lemma b9{a b:Type}
 [jX a] [NormedSpace J a] [CompleteSpace a]
 [jX b] [NormedSpace J b] [CompleteSpace b]
 {f:a->b} {l:Set a} {d:a} (j:IsOpen l) (i:d∈l)
 (z:ContDiffOn J ∞ f l)
 (e:a ≃L[J] b) (P:HasFDerivAt f (e:a →L[J] b) d) :
 ∃ φ:OpenPartialHomeomorph a b,d∈φ.source/\(∀ x∈φ.source,φ x=f x) ∧
  ContDiffOn J ∞ φ φ.source/\ContDiffOn J ∞ φ.symm φ.target:=by
 have h:∀ x∈l,ContDiffAt J ∞ f x :=fun x hx=>z.contDiffAt (j.mem_nhds hx);have hf:ContDiffAt J ∞ f d:=h d i;have q:∀ x∈l,ij J f x :=fun x hx=>(h x hx).differentiableAt (by simp)
 have p:HasStrictFDerivAt f (e:a →L[J] b) d :=hf.hasStrictFDerivAt' P (by simp)
 let s:OpenPartialHomeomorph a b:=p.toOpenPartialHomeomorph f
 let Uinv:Set a:={x | (fderiv J f x) ∈
  (fun L:a →L[J] b=>L) '' range (fun g:a ≃L[J] b=>(g:a →L[J] b))}
 have t:∀ᶠ x in 𝓝 d,∃ g:a ≃L[J] b,HasFDerivAt f (g:a →L[J] b) x:=by
  have T:ContinuousAt (fderiv J f) d :=(hf.fderiv_right (m:=(1:ℕ∞)) (by norm_cast)).continuousAt
  have O:fderiv J f d=(e:a →L[J] b):=P.fderiv;let c:Q:=‖(e.symm:b →L[J] a)‖;have K:ball (1:a →L[J] a) 1 ∈ 𝓝 (1:a →L[J] a) :=jF 1 i9
  have D:ContinuousAt (fun x=>(e.symm:b →L[J] a).comp (fderiv J f x)) d :=((ContinuousLinearMap.compL J a b a) (e.symm:b →L[J] a)).continuous.continuousAt.comp
    T
  have w:(e.symm:b →L[J] a).comp (fderiv J f d)=1:=by
   ext v;simp[O]
  have A:∀ᶠ x in 𝓝 d,ij J f x :=iT (j.mem_nhds i) fun x hx =>q x hx
  filter_upwards[A,D.eventually (w▸K)] with x X M
  have hu:IsUnit ((e.symm:b →L[J] a).comp (fderiv J f x)):=by
   have hn:‖1-(e.symm:b →L[J] a).comp (fderiv J f x)‖<1:=by
    rw[kc];simpa[mem_ball,dist_eq_norm,w] using M
   have h1:=Units.isUnit (Units.oneSub (1-(e.symm:b →L[J] a).comp (fderiv J f x)) hn)
   have h2:(1:a →L[J] a)-(1-(e.symm:b →L[J] a).comp (fderiv J f x)) =
    (e.symm:b →L[J] a).comp (fderiv J f x):=sub_sub_cancel _ _
   exact h2▸h1
  let G:a ≃L[J] a:=ContinuousLinearEquiv.equivOfInverse
   ((e.symm:b →L[J] a).comp (fderiv J f x)) (↑hu.unit⁻¹:a →L[J] a)
   (fun v=>iZ (fun L:a →L[J] a=>L v) hu.unit.inv_val)
   (fun v=>iZ (fun L:a →L[J] a=>L v) hu.unit.val_inv)
  refine⟨G.trans e,?_⟩
  have N:((G.trans e:a ≃L[J] b):a →L[J] b)=fderiv J f x:=by
   ext v;change e (e.symm (fderiv J f x v))=fderiv J f x v;simp
  rw[N];exact X.hasFDerivAt
 obtain⟨R,u,o,n⟩:=_root_.mem_nhds_iff.mp t
 let U:Set a:=s.source∩(l∩R);have B:IsOpen U:=s.open_source.inter (j.inter o);have C:d∈U:=⟨p.mem_toOpenPartialHomeomorph_source,i,n⟩;let φ:OpenPartialHomeomorph a b:=s.restrOpen U B
 have k:φ.source=U:=by
  simp only[φ,lb];exact inter_eq_right.mpr jI
 refine⟨φ,k▸C,fun x _=>rfl,?_,?_⟩
 · exact fun x hx=>(h x (k▸hx).2.1).contDiffWithinAt
 · intro y hy;have a1:φ.symm y∈φ.source:=φ.map_target hy;have S:φ.symm y∈U:=k▸a1;have F:ContDiffAt J ∞ f (φ.symm y) :=h _ S.2.1
   obtain⟨g,E⟩:=u S.2.2
   have r:ContDiffAt J ∞ (F.hasStrictFDerivAt' E (by simp)).localInverse
    (f (φ.symm y)) :=
    F.to_localInverse E (by simp)
   have Z:f (φ.symm y)=y:=φ.right_inv hy;rw[Z] at r
   have a0:(F.hasStrictFDerivAt' E (by simp)).localInverse =ᶠ[𝓝 y] φ.symm:=by
    have Y:=(F.hasStrictFDerivAt' E (by simp)).eventually_left_inverse
    filter_upwards[φ.open_target.mem_nhds hy,(φ.symm.continuousAt hy).eventually Y] with y' V H
    have hfy':f (φ.symm y')=y':=φ.right_inv V;simpa[hfy'] using H
   exact(r.congr_of_eventuallyEq a0.symm).contDiffWithinAt
structure ac(n k:ℕ)
 {E:Type} [iP E] [iY (Fin (n+k)->J) E]
 {B:Type} [iP B] (π:E->B) (eB:OpenPartialHomeomorph B (fC k)) (b₀:B) where
 φ:OpenPartialHomeomorph E ((fC n)×(fC k))
 δ:Q
 hδ:0<δ
 target_eq:φ.target=ball 0 3×ˢball 0 δ
 gr:∀ t∈ball (0:Fin k->J) δ,eB b₀+t∈eB.target
 smooth:ContMDiffOn (zC (n+k)) 𝓘(J,(fC n)×(fC k)) ∞ φ φ.source
 smooth_symm:ContMDiffOn 𝓘(J,(fC n)×(fC k)) (zC (n+k)) ∞
  φ.symm φ.target
 proj:∀ q∈φ.target,π (φ.symm q)=eB.symm (eB b₀+q.2)
lemma bl{n k:ℕ}
 {E:Type} [iP E] [iY (Fin (n+k)->J) E]
 [jJ (zC (n+k)) ∞ E]
 {B:Type} [iP B] [iY (fC k) B]
 [jJ (zC k) ∞ B]
 {π:E->B} (hπ:ContMDiff (zC (n+k)) (zC k) ∞ π)
 (eQ:∀ p:E,Function.Surjective (mfderiv (zC (n+k)) (zC k) π p))
 {d:B} {e:E} (O:π e=d) :
 let f:=chartAt (fC k) d
 ∃ c:ac n k π f d,e∈c.φ.source/\c.φ e=(0,0):=by
 intro f;let h:=chartAt (Fin (n+k)->J) e;let b:Fin (n+k)->J:=h e;let T:Set (Fin (n+k)->J):=h.target∩(π∘h.symm) ⁻¹' f.source
 have l:ContMDiffOn (zC (n+k)) (zC (n+k)) ∞
  h.symm h.target :=
  contMDiffOn_symm_of_mem_maximalAtlas (ib (chart_mem_atlas _ _))
 have g5:ContMDiffOn (zC (n+k)) (zC (n+k)) ∞ h h.source :=contMDiffOn_of_mem_maximalAtlas (ib (chart_mem_atlas _ _));have g2:ContMDiffOn (zC k) (zC k) ∞ f f.source :=contMDiffOn_of_mem_maximalAtlas (ib (chart_mem_atlas _ _));have j:IsOpen T :=(hπ.comp_contMDiffOn l).continuousOn.isOpen_inter_preimage h.open_target f.open_source;have i:b∈T:=⟨h.map_source (mem_chart_source _ _),by change π (h.symm b)∈f.source;rw[h.left_inv (mem_chart_source _ e),O];exact mem_chart_source _ d⟩
 let πloc:(Fin (n+k)->J)->(fC k):=fun w=>f (π (h.symm w))-f d
 have K:ContDiffOn J ∞ πloc T :=((g2.comp ((hπ.comp_contMDiffOn l).mono jI)
   je).contDiffOn).sub jN
 have m:ContDiffAt J ∞ πloc b:=K.contDiffAt (j.mem_nhds i)
 have ch:πloc b=0:=by
  simp[πloc,b,h.left_inv (mem_chart_source _ e),O]
 let L:(Fin (n+k)->J) →L[J] (fC k):=fderiv J πloc b
 have cB:Function.Surjective L:=by
  intro v
  have b0:il (zC k) (zC k) f.symm (f d) :=((contMDiffOn_symm_of_mem_maximalAtlas (n:=∞) (ib
    (chart_mem_atlas (fC k) d))).mdifferentiableOn (by simp)).mdifferentiableAt
    (f.open_target.mem_nhds (f.map_source (mem_chart_source _ _)))
  have a0:il (zC k) (zC k) f d :=(g2.mdifferentiableOn (by simp)).mdifferentiableAt
    (f.open_source.mem_nhds (mem_chart_source _ _))
  obtain⟨u,hu⟩:=eQ e (mfderiv (zC k) (zC k) f.symm (f d) v)
  have d1:il (zC (n+k)) (zC (n+k)) h e :=(g5.mdifferentiableOn (by simp)).mdifferentiableAt
    (h.open_source.mem_nhds (mem_chart_source _ _))
  have G:il (zC (n+k)) (zC (n+k)) h.symm b :=(l.mdifferentiableOn (by simp)).mdifferentiableAt
    (h.open_target.mem_nhds i.1)
  refine⟨mfderiv (zC (n+k)) (zC (n+k)) h e u,?_⟩
  have bt:(f∘π∘h.symm)=fun w=>πloc w+f d :=funext fun w=>(kr _ _).symm
  have h1:fderiv J (f∘π∘h.symm) b=L:=by
   rw[bt];exact((m.differentiableAt (by simp)).hasFDerivAt.add_const (f d)).fderiv
  have bI:mfderiv (zC (n+k)) (zC k) (f∘π∘h.symm) b =
   ((mfderiv (zC k) (zC k) f d).comp
    (mfderiv (zC (n+k)) (zC k) π e)).comp
    (mfderiv (zC (n+k)) (zC (n+k)) h.symm b):=by
   have hp0':h.symm b=e:=h.left_inv (mem_chart_source _ e);have aI:il (zC (n+k)) (zC k) π (h.symm b) :=(hπ.mdifferentiable (by simp)) _
   have heB_md':il (zC k) (zC k) f (π (h.symm b)):=by
    rw[hp0',O];exact a0
   have hf:=i2 b heB_md' (aI.comp b G);have hi:=i2 b aI G;rw[hf,hi,←ContinuousLinearMap.comp_assoc];ext x;simp only[jQ];have e7:(π∘h.symm) b=d:=by simp[hp0',O]
   have h1':(mfderiv (zC (n+k)) (zC k) π (h.symm b)
    (mfderiv (zC (n+k)) (zC (n+k)) h.symm b x):Fin k->J) =
    (mfderiv (zC (n+k)) (zC k) π e
     (mfderiv (zC (n+k)) (zC (n+k)) h.symm b x):Fin k->J):=by
    generalize (mfderiv (zC (n+k)) (zC (n+k)) h.symm b x:Fin (n+k)->J)=a
    rw[hp0']
   change(mfderiv (zC k) (zC k) f ((π∘h.symm) b)
    (mfderiv (zC (n+k)) (zC k) π (h.symm b)
     (mfderiv (zC (n+k)) (zC (n+k)) h.symm b x)):Fin k->J) =
    (mfderiv (zC k) (zC k) f d
     (mfderiv (zC (n+k)) (zC k) π e
      (mfderiv (zC (n+k)) (zC (n+k)) h.symm b x)):Fin k->J)
   generalize (mfderiv (zC (n+k)) (zC k) π (h.symm b)
    (mfderiv (zC (n+k)) (zC (n+k)) h.symm b x):Fin k->J)=y1,
    (mfderiv (zC (n+k)) (zC k) π e
     (mfderiv (zC (n+k)) (zC (n+k)) h.symm b x):Fin k->J)=y2 at h1' ⊢
   have U:∀(b1 b2:B) (a1 a2:Fin k->J),b1=b2->a1=a2 ->(mfderiv (zC k) (zC k) f b1 a1:Fin k->J) =
     (mfderiv (zC k) (zC k) f b2 a2:Fin k->J) :=
    fun _ _ _ _ hb ha=>by subst hb;subst ha;rfl
   exact U ((π∘h.symm) b) d y1 y2 e7 h1'
  have gE:(mfderiv (zC (n+k)) (zC (n+k)) h.symm b)
   (mfderiv (zC (n+k)) (zC (n+k)) h e u)=u:=by
   have e9:h.symm∘h =ᶠ[𝓝 e] id :=iT (h.open_source.mem_nhds (mem_chart_source _ _))
     fun p hp=>h.left_inv hp
   have hc:=(i2 e G d1).symm.trans (e9.mfderiv_eq.trans mfderiv_id);exact iZ (fun M=>M u) hc
  have g4:(mfderiv (zC k) (zC k) f d)
   (mfderiv (zC k) (zC k) f.symm (f d) v)=v:=by
   have e9:f∘f.symm =ᶠ[𝓝 (f d)] id :=iT (f.open_target.mem_nhds (f.map_source (mem_chart_source _ _)))
     fun z hz=>f.right_inv hz
   have heB_md':il (zC k) (zC k) f (f.symm (f d)):=by
    rw[f.left_inv (mem_chart_source _ _)];exact a0
   have hc:=(i2 (f d) heB_md' b0).symm.trans
    (e9.mfderiv_eq.trans mfderiv_id)
   have h0:f.symm (f d)=d:=f.left_inv (mem_chart_source _ _)
   have ev:(mfderiv (zC k) (zC k) f (f.symm (f d)))
    ((mfderiv (zC k) (zC k) f.symm (f d)) v)=v :=
    iZ (fun M=>M v) hc
   have U:∀(b1 b2:B) (a:Fin k->J),b1=b2 ->(mfderiv (zC k) (zC k) f b1 a:Fin k->J) =
     (mfderiv (zC k) (zC k) f b2 a:Fin k->J) :=
    fun _ _ _ hb=>by subst hb;rfl
   exact(U _ _ _ h0.symm).trans ev
  have hd:ij J (f∘π∘h.symm) b:=by
   rw[bt];exact(m.differentiableAt (by simp)).add (kT (f d))
  have ev:=iZ (fun M=>M (mfderiv (zC (n+k)) (zC (n+k)) h e u))
   (h1.symm.trans ((az hd).symm.trans bI))
  change L _=(mfderiv (zC k) (zC k) f d)
   ((mfderiv (zC (n+k)) (zC k) π e)
    ((mfderiv (zC (n+k)) (zC (n+k)) h.symm b) _)) at ev
  rw[ev,gE,hu,g4]
 let Ksub:Submodule J (Fin (n+k)->J):=LinearMap.ker L.toLinearMap
 have e2:Module.finrank J Ksub=n:=by
  have g8:=LinearMap.finrank_range_add_finrank_ker L.toLinearMap;have he:LinearMap.range L.toLinearMap=⊤:=LinearMap.range_eq_top.mpr cB;rw[he,finrank_top,kE,kE] at g8;change k+Module.finrank J Ksub=n+k at g8;omega
 let eK:Ksub ≃ₗ[J] (fC n) :=LinearEquiv.ofFinrankEq Ksub (fC n) (by rw[e2,kE])
 obtain⟨Qsub,g1⟩:=Submodule.exists_isCompl Ksub
 let P:(Fin (n+k)->J) →L[J] (fC n) :=(eK.toLinearMap.comp (Ksub.projectionOnto Qsub g1)).toContinuousLinearMap
 have S:Function.Injective (P.prod L).toLinearMap:=LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr <| by
  intro u hu;have hh:P u=0:=iZ Prod.fst hu;have e8:u∈Ksub:=iZ Prod.snd hu
  have : eK ⟨u,e8⟩=0:=by
   simpa[P,Submodule.projectionOnto_apply_left g1 ⟨u,e8⟩] using hh
  have h0:(⟨u,e8⟩:Ksub)=0:=eK.injective (this.trans eK.map_zero.symm);exact iZ Subtype.val h0
 have c1:Module.finrank J (Fin (n+k)->J) =
  Module.finrank J ((fC n)×(fC k)):=by
  simp[Module.finrank_prod]
 have cx:Function.Bijective (P.prod L).toLinearMap :=⟨S,(kA c1).mp S⟩;let gs:(Fin (n+k)->J) ≃L[J] ((fC n)×(fC k)) :=(lJ (P.prod L).toLinearMap cx).toContinuousLinearEquiv;let Ψ:(Fin (n+k)->J)->(fC n)×(fC k):=fun w=>(P (w-b),πloc w);have e0:ContDiffOn J ∞ Ψ T :=(P.contDiff.comp (contDiff_id.sub iX)).contDiffOn.prodMk K
 have d3:HasFDerivAt Ψ (gs:(Fin (n+k)->J) →L[J] _) b:=by
  have h1:HasFDerivAt (fun w=>P (w-b)) P b:=by
   simpa using P.hasFDerivAt.comp b ((k8 b).sub_const b)
  have h2:HasFDerivAt πloc L b:=(m.differentiableAt (by simp)).hasFDerivAt
  exact h1.prodMk h2
 obtain⟨V,N,bp,d0,c0⟩:=b9 j i e0 gs d3
 let g:OpenPartialHomeomorph (Fin (n+k)->J) ((fC n)×(fC k)) :=V.restrOpen T j;have s:b∈g.source:=⟨N,i⟩;have A:g b=(0,0):=by change V b=(0,0);rw[bp b N];simp[Ψ,ch]
 have d2:((0:Fin n->J),(0:Fin k->J))∈g.target:=A▸g.map_source s
 obtain⟨R,e4,Y⟩:=Metric.isOpen_iff.mp g.open_target (0,0) d2
 obtain⟨eM,e3,ct⟩:=Metric.isOpen_iff.mp f.open_target (f d)
  (f.map_source (mem_chart_source _ _))
 let r:Q:=R/4;have hr:0<r:=by positivity
 have dm:(r:J)≠0:=Complex.ofReal_ne_zero.mpr hr.ne';let δ:Q:=min (R/2) eM;have eY:0<δ:=j5 (by positivity) e3
 let sc:OpenPartialHomeomorph ((fC n)×(fC k)) ((fC n)×(fC k)) :={
   toFun:=fun q=>((r:J)⁻¹•q.1,q.2)
   invFun:=fun q=>((r:J)•q.1,q.2)
   source:=Set.univ
   target:=Set.univ
   map_source':=fun _ _=>mem_univ _
   map_target':=fun _ _=>mem_univ _
   left_inv':=fun q _=>kH (by rw[kB,mul_inv_cancel₀ dm,ju]) rfl
   right_inv':=fun q _=>kH (by rw[kB,inv_mul_cancel₀ dm,ju]) rfl
   open_source:=jR
   open_target:=jR
   continuousOn_toFun:=by fun_prop
   continuousOn_invFun:=by fun_prop}
 let box:Set ((fC n)×(fC k)):=ball 0 3×ˢball 0 δ;have H:IsOpen box:=isOpen_ball.prod iv
 have C:∀ q∈box,((r:J)•q.1,q.2)∈g.target:=by
  rintro ⟨y,t⟩ ⟨hy,ht⟩
  refine Y ?_
  rw[iq,iQ] at hy ht;rw[iq,kP,max_lt_iff];simp only[iQ]
  refine⟨?_,i4 ht ((i6 _ _).trans (half_le_self e4.le))⟩
  rw[j2,ia hr.le]
  calc
   r*‖y‖<(R/4)*3:=kS hy hr
   _<R:=by linarith
 let D:OpenPartialHomeomorph E ((fC n)×(fC k)):=(h.trans g).trans sc;let φ:OpenPartialHomeomorph E ((fC n)×(fC k)) :=(D.symm.restrOpen box H).symm
 have F:box⊆D.target:=by
  intro q hq;have c2:sc.symm q∈g.target:=C q hq
  refine⟨mem_univ q,c2,?_⟩
  exact(g.map_target c2).2.1
 have o:φ.target=box:=by
  change(D.symm.restrOpen box H).source=box
  simp only[lb];exact inter_eq_right.mpr F
 have dz:ContDiff J ∞ sc :=by dsimp[sc];fun_prop
 have cP:ContDiff J ∞ sc.symm :=by dsimp[sc];fun_prop
 have dw:ContMDiffOn (zC (n+k)) 𝓘(J,(fC n)×(fC k)) ∞
  φ φ.source:=by
  have h1:ContMDiffOn (zC (n+k)) 𝓘(J,(fC n)×(fC k)) ∞
   (sc∘V∘h) φ.source :=
   dz.contMDiff.comp_contMDiffOn
    (d0.contMDiffOn.comp (g5.mono fun p hp=>hp.1.1.1) fun p hp=>hp.1.1.2.1)
  exact h1
 have cE:ContMDiffOn 𝓘(J,(fC n)×(fC k)) (zC (n+k)) ∞
  φ.symm φ.target :=
  l.comp (c0.contMDiffOn.comp cP.contMDiff.contMDiffOn
   fun q hq=>(C q (o▸hq)).1) fun q hq=>(F (o▸hq)).2.2
 have e5:∀ t∈ball (0:Fin k->J) δ,f d+t∈f.target:=fun t ht =>ct (by
   simp only[iq,i0,lg];have ht':‖t‖<δ:=by simpa[mem_ball,dist_zero_right] using ht
   exact i4 ht' (iw _ _))
 have eF:∀ q∈φ.target,π (φ.symm q)=f.symm (f d+q.2):=by
  intro q hq;have gI:q∈box:=o▸hq;have c2:sc.symm q∈g.target:=C q gI;set w:=g.symm (sc.symm q);have Z:w∈g.source:=g.map_target c2
  have g0:Ψ w=sc.symm q:=by
   have:=g.right_inv c2;rwa[←bp w Z.1]
  have g3:f (π (h.symm w))-f d=q.2:=iZ Prod.snd g0;have heq:f (π (h.symm w))=f d+q.2:=eq_add_of_sub_eq' g3;have e6:π (h.symm w)∈f.source:=Z.2.2;change π (h.symm w)=f.symm (f d+q.2);rw[←heq,f.left_inv e6]
 have X:e∈φ.source:=by
  have eL:((0:Fin n->J),(0:Fin k->J))∈box :=⟨jE (by norm_num),jE eY⟩
  have hg:D e=(0,0):=by
   change sc (g (h e))=(0,0);rw[A];simp[sc]
  have e1:e∈D.source:=⟨⟨mem_chart_source _ _,s⟩,mem_univ _⟩
  refine⟨e1,?_⟩;change D e∈box;rw[hg];exact eL
 have cs:φ e=(0,0):=by change sc (g (h e))=(0,0);rw[A];simp[sc]
 exact⟨⟨φ,δ,eY,o,e5,dw,cE,eF⟩,X,cs⟩
lemma cN{n k:ℕ}
 {E:Type} [iP E] [iY (Fin (n+k)->J) E]
 {B:Type} [iP B] {π:E->B} {b:OpenPartialHomeomorph B (fC k)} {a:B}
 (c:ac n k π b a) :
 ContMDiffOn (zR (n+k)) 𝓘(Q,(fC n)×(fC k)) ∞ c.φ c.φ.source ∧
 ContMDiffOn 𝓘(Q,(fC n)×(fC k)) (zR (n+k)) ∞
  c.φ.symm c.φ.target:=by
 constructor
 · intro p hp;have h:=c.smooth.contMDiffAt (c.φ.open_source.mem_nhds hp);rw[k3] at h
   exact(contMDiffAt_iff.mpr ⟨h.1,h.2.restrict_scalars Q⟩).contMDiffWithinAt
 · intro q hq;have h:=c.smooth_symm.contMDiffAt (c.φ.open_target.mem_nhds hq);rw[k3] at h
   exact(contMDiffAt_iff.mpr ⟨h.1,h.2.restrict_scalars Q⟩).contMDiffWithinAt
def aZ{n k:ℕ}
 {E:Type} [iP E] [T2Space E] [iY (Fin (n+k)->J) E]
 {B:Type} [iP B] {π:E->B} {e:OpenPartialHomeomorph B (fC k)} {a:B}
 (c:ac n k π e a) (t:Fin k->J) (p:E):E :=
 open Classical in
 let b:ContDiffBump (0:Fin n->J):=⟨1,2,i9,one_lt_two⟩;let d:ContDiffBump (0:Fin k->J) :=⟨c.δ/2,3*c.δ/4,by linarith [c.hδ],by linarith [c.hδ]⟩
 if p∈c.φ.source then
  let q:=c.φ p;let w:Q:=b q.1*d q.2
  c.φ.symm (q.1,(1-w)•q.2+w•t)
 else p
lemma eU{n k:ℕ}
 {E:Type} [iP E] [T2Space E] [iY (Fin (n+k)->J) E]
 [jJ (zC (n+k)) ∞ E]
 {B:Type} [iP B] {π:E->B} {u:OpenPartialHomeomorph B (fC k)} {d:B}
 (c:ac n k π u d) (C:Set.InjOn u.symm u.target) :
 (∀ t∈ball (0:Fin k->J) (c.δ/2),ContMDiff (zR (n+k)) (zR (n+k)) ∞ (aZ c t)) ∧
 ContinuousOn (fun tp:(fC k)×E=>aZ c tp.1 tp.2)
  (ball 0 (c.δ/2)×ˢSet.univ) ∧
 (d∈u.source->∀ p:E,π p=d->aZ c 0 p=p) ∧
 (∀ t∈ball (0:Fin k->J) (c.δ/2),∀ p:E,π p=u.symm (u d+t)->π (aZ c t p)=u.symm (u d+t)) ∧
 (∀ t∈ball (0:Fin k->J) (c.δ/2),∀ p∈c.φ.source,‖(c.φ p).1‖<=1->‖(c.φ p).2‖<=c.δ/2 ->π (aZ c t p)=u.symm (u d+t)):=by
 have : jJ (zR (n+k)) ∞ E:=aH (n+k) E;let l:ContDiffBump (0:Fin n->J):=⟨1,2,i9,one_lt_two⟩;let i:ContDiffBump (0:Fin k->J) :=⟨c.δ/2,3*c.δ/4,by linarith [c.hδ],by linarith [c.hδ]⟩
 let b:(fC n)×(fC k)->Q:=fun q=>l q.1*i q.2;have o:ContDiff Q ∞ b :=(l.contDiff.comp j7).mul (i.contDiff.comp jr);have H:∀ q,0<=b q:=fun q=>jH l.nonneg i.nonneg;have L:∀ q,b q<=1:=fun q=>mul_le_one₀ l.le_one i.nonneg i.le_one;have r:ball (0:Fin k->J) (c.δ/2)⊆ball 0 c.δ :=ic (by linarith [c.hδ])
 have m:∀{t:Fin k->J},t∈ball 0 (c.δ/2)->∀{p:E},p∈c.φ.source ->
  ((c.φ p).1,(1-b (c.φ p))•(c.φ p).2+b (c.φ p)•t)∈c.φ.target:=by
  intro t ht p hp;have hq:c.φ p∈ball 0 3×ˢball 0 c.δ:=c.target_eq▸c.φ.map_source hp;rw[c.target_eq];refine⟨hq.1,?_⟩
  have ht':=r ht;simp only[iq,iQ] at ht' ⊢;have v:‖(c.φ p).2‖<c.δ:=by simpa[mem_ball,dist_zero_right] using hq.2
  have iL:=H (c.φ p);have a1:=L (c.φ p)
  by_cases hr:b (c.φ p)=0
  · simpa[hr] using v
  · have a0:0<b (c.φ p):=lX iL (Ne.symm hr)
    calc
     ‖(1-b (c.φ p))•(c.φ p).2+b (c.φ p)•t‖
     ≤ (1-b (c.φ p))*‖(c.φ p).2‖+b (c.φ p)*‖t‖:=by
        refine(jM _ _).trans ?_
        rw[j2,j2,kK (by linarith),kK iL]
     _<(1-b (c.φ p))*c.δ+b (c.φ p)*c.δ :=add_lt_add_of_le_of_lt (iS v.le (by linarith))
         (kS ht' a0)
     _=c.δ:=by ring
 let Kbox:Set ((fC n)×(fC k)) :=closedBall 0 2×ˢclosedBall 0 (3*c.δ/4)
 have e:Kbox⊆c.φ.target:=by
  rw[c.target_eq]
  exact prod_mono (ii (by norm_num))
   (ii (by linarith [c.hδ]))
 let K:Set E:=c.φ.symm '' Kbox
 have s:IsClosed K :=((io 0 2).prod (io 0 (3*c.δ/4))).image_of_continuousOn
   (c.φ.continuousOn_invFun.mono e) |>.isClosed
 have w:∀ t (p:E),p∈Kᶜ -> aZ c t p=p:=by
  intro t p hp
  by_cases a:p∈c.φ.source
  · have F:c.φ p∉Kbox:=fun hm=>hp ⟨c.φ p,hm,c.φ.left_inv a⟩
    have Z:b (c.φ p)=0:=by
     by_cases h1:(c.φ p).1∈closedBall (0:Fin n->J) 2
     · have h2:(c.φ p).2∉closedBall (0:Fin k->J) (3*c.δ/4) :=fun h2=>F ⟨h1,h2⟩;have : i (c.φ p).2=0:=i.zero_of_le_dist (le_of_lt (not_le.mp h2));simp[b,this]
     · have : l (c.φ p).1=0:=l.zero_of_le_dist (le_of_lt (not_le.mp h1));simp[b,this]
    have : aZ c t p =
     c.φ.symm ((c.φ p).1,(1-b (c.φ p))•(c.φ p).2+b (c.φ p)•t):=by
     classical simp[aZ,a,b,l,i]
    rw[this,Z];simp[c.φ.left_inv a]
  · classical simp[aZ,a]
 have z:∀{t:Fin k->J} {p:E},p∈c.φ.source ->t∈ball 0 (c.δ/2) ->π (aZ c t p) =
   u.symm (u d+((1-b (c.φ p))•(c.φ p).2+b (c.φ p)•t)):=by
  intro t p hp ht
  have : aZ c t p =
   c.φ.symm ((c.φ p).1,(1-b (c.φ p))•(c.φ p).2+b (c.φ p)•t):=by
   classical simp[aZ,hp,b,l,i]
  rw[this,c.proj _ (m ht hp)]
 have j:∀{t:Fin k->J},t∈ball 0 (c.δ/2) ->
  ∀{p:E},p∈c.φ.source->π p=u.symm (u d+t)->(c.φ p).2=t:=by
  intro t ht p hp A;have R:c.φ p∈c.φ.target:=c.φ.map_source hp;have v:(c.φ p).2∈ball 0 c.δ:=(c.target_eq▸R).2
  have heq:u.symm (u d+(c.φ p).2)=u.symm (u d+t):=by
   rw[←c.proj _ R,c.φ.left_inv hp,A]
  exact j3 (C (c.gr _ v) (c.gr _ (r ht)) heq)
 obtain⟨N,G⟩:=cN c
 refine⟨?_,?_,?_,?_,?_⟩
 · intro t ht p
   by_cases a:p∈c.φ.source
   · let f:E->E:=fun x =>c.φ.symm ((c.φ x).1,(1-b (c.φ x))•(c.φ x).2+b (c.φ x)•t)
     have O:ContDiff Q ∞ (fun q:(fC n)×(fC k) =>(q.1,(1-b q)•q.2+b q•t)) :=contDiff_fst.prodMk
       (((contDiff_const.sub o).smul jr).add (o.smul iX))
     have hf:ContMDiffOn (zR (n+k)) (zR (n+k)) ∞ f c.φ.source :=G.comp (O.contMDiff.comp_contMDiffOn N) fun x hx=>m ht hx
     have heq:∀ x∈c.φ.source,aZ c t x=f x:=fun x hx=>by
      classical simp[aZ,hx,f,b,l,i]
     exact(hf.congr heq).contMDiffAt (c.φ.open_source.mem_nhds a)
   · have D:p∈Kᶜ :=fun⟨q,hq,hqp⟩=>a (hqp▸c.φ.map_target (e hq))
     exact(contMDiffOn_id.congr (fun x hx=>w t x hx)).contMDiffAt
      (s.isOpen_compl.mem_nhds D)
 · rintro ⟨t,p⟩ ⟨ht,_⟩
   refine lr ?_
   by_cases a:p∈c.φ.source
   · let W:Set ((fC k)×E):=ball 0 (c.δ/2)×ˢc.φ.source;have U:IsOpen W:=isOpen_ball.prod c.φ.open_source;let g:(fC k)×E->(fC n)×(fC k):=fun xp =>((c.φ xp.2).1,(1-b (c.φ xp.2))•(c.φ xp.2).2+b (c.φ xp.2)•xp.1);have y:ContinuousOn (fun xp:(fC k)×E=>c.φ xp.2) W :=c.φ.continuousOn.comp continuousOn_snd fun _ h=>h.2
     have X:ContinuousOn g W:=(continuous_fst.comp_continuousOn y).prodMk
      (((continuousOn_const.sub (o.continuous.comp_continuousOn y)).smul
       (continuous_snd.comp_continuousOn y)).add
       ((o.continuous.comp_continuousOn y).smul continuousOn_fst))
     have T:ContinuousOn (c.φ.symm∘g) W :=c.φ.continuousOn_invFun.comp X fun _ h=>m h.1 h.2
     have heq:∀ xp∈W,aZ c xp.1 xp.2=c.φ.symm (g xp):=fun xp h=>by
      classical simp[aZ,h.2,g,b,l,i]
     exact(T.congr heq).continuousAt (U.mem_nhds ⟨ht,a⟩)
   · have D:p∈Kᶜ :=fun⟨q,hq,hqp⟩=>a (hqp▸c.φ.map_target (e hq));have U:IsOpen (ball (0:Fin k->J) (c.δ/2)×ˢKᶜ) :=isOpen_ball.prod s.isOpen_compl
     exact(continuousOn_snd.congr fun xp h=>w xp.1 xp.2 h.2).continuousAt
      (U.mem_nhds ⟨ht,D⟩)
 · intro P p S
   by_cases a:p∈c.φ.source
   · have M:(0:Fin k->J)∈ball 0 (c.δ/2) :=jE (j4 c.hδ)
     have V:π p=u.symm (u d+0):=by
      rw[kq,S,u.left_inv P]
     have v:=j M a V
     have : aZ c 0 p =
      c.φ.symm ((c.φ p).1,(1-b (c.φ p))•(c.φ p).2+b (c.φ p)•0):=by
      classical simp[aZ,a,b,l,i]
     rw[this,v,ku,ku,kq,←v,Prod.mk.eta];exact c.φ.left_inv a
   · classical simp[aZ,a]
 · intro t ht p A
   by_cases a:p∈c.φ.source
   · have v:=j ht a A;rw[z a ht,v,←add_smul,kr,ju]
   · classical simp[aZ,a,A]
 · intro t ht p a hy hs
   have Y:b (c.φ p)=1:=by
    have h1:l (c.φ p).1=1:=l.one_of_mem_closedBall (by simpa using hy)
    have h2:i (c.φ p).2=1:=i.one_of_mem_closedBall (by simpa using hs)
    simp[b,h1,h2]
   rw[z a ht,Y];simp
def aw{n k:ℕ}
 {E:Type} [iP E] [T2Space E] [iY (Fin (n+k)->J) E]
 {B:Type} [iP B] {π:E->B}
 {b:OpenPartialHomeomorph B (fC k)} {a:B} :
 List (ac n k π b a)->(fC k)->E->E
 | [],_,p=>p
 | c :: l,t,p=>aw l t (aZ c t p)
lemma dl{n k:ℕ}
 {X:Type} [iP X] [CompactSpace X] [iY (fC n) X]
 [jJ (zC n) ∞ X]
 {E:Type} [iP E] [T2Space E] [iY (Fin (n+k)->J) E]
 [jJ (zC (n+k)) ∞ E]
 {B:Type} [iP B] [iY (fC k) B]
 [jJ (zC k) ∞ B]
 {π:E->B} {b:B} {d:X->E} (m:IsDeformation n k π b d) :
 let j:=chartAt (fC k) b
 ∃(P:Q) (F:(fC k)->X->E),0<P ∧
  (∀ t∈ball (0:Fin k->J) P,j b+t∈j.target) ∧
  (∀ t∈ball (0:Fin k->J) P,ContMDiff (zR n) (zR (n+k)) ∞ (F t)) ∧
  (∀ t∈ball (0:Fin k->J) P,∀ x:X,π (F t x)=j.symm (j b+t)) ∧
  (∀ x:X,F 0 x=d x) ∧
  ContinuousOn (fun tx:(fC k)×X=>F tx.1 tx.2)
   (ball 0 P×ˢSet.univ):=by
 intro j
 have g:∀ x:X,π (d x)=b:=fun x=>by
  have : d x∈π ⁻¹' {b}:=m.2.2.2.2.2.2▸⟨x,rfl⟩;exact this
 have e6:∀ x:X,∃ c:ac n k π j b,d x∈c.φ.source/\c.φ (d x)=(0,0) :=fun x=>bl m.1 m.2.2.1 (g x);let cx:X->ac n k π j b:=fun x=>Classical.choose (e6 x);let Ux:X->Set X:=fun x =>d ⁻¹' ((cx x).φ.symm '' (ball 0 1×ˢball 0 ((cx x).δ/2)))
 have K:∀ x,IsOpen (Ux x):=fun x=>by
  refine((cx x).φ.symm.isOpen_image_of_subset_source (isOpen_ball.prod iv) ?_).preimage
   m.2.2.2.1.continuous
  change _⊆(cx x).φ.target;rw[(cx x).target_eq]
  exact prod_mono (ic (by norm_num:(1:Q)<=3))
   (ic (by linarith [(cx x).hδ]))
 have b2:∀ x,x∈Ux x:=fun x=>by
  obtain⟨hs,h0⟩:=Classical.choose_spec (e6 x)
  exact⟨(0,0),⟨jE i9,jE (j4 (cx x).hδ)⟩,by rw[←h0,(cx x).φ.left_inv hs]⟩
 obtain⟨S,cE⟩:=isCompact_univ.elim_finite_subcover Ux K
  fun x _=>mem_iUnion.mpr ⟨x,b2 x⟩
 let L:List (ac n k π j b):=S.toList.map cx
 obtain⟨G,e5,N⟩:=Metric.isOpen_iff.mp j.open_target (j b)
  (j.map_source (mem_chart_source _ _))
 let a:Q:=L.foldr (fun c acc=>min (c.δ/2) acc) G
 have e:0<a:=by
  have : ∀ l:List (ac n k π j b),
   0<l.foldr (fun c acc=>min (c.δ/2) acc) G:=by
   intro l;induction l with
   | nil=>exact e5
   | cons c l ih=>exact j5 (j4 c.hδ) ih
  exact this L
 have o:a<=G:=by
  have : ∀ l:List (ac n k π j b),
   l.foldr (fun c acc=>min (c.δ/2) acc) G<=G:=by
   intro l;induction l with
   | nil=>exact le_rfl
   | cons c l ih=>exact(iw _ _).trans ih
  exact this L
 have u:∀ c∈L,a<=c.δ/2:=by
  have : ∀(l:List (ac n k π j b)) c,c∈l ->
   l.foldr (fun c acc=>min (c.δ/2) acc) G<=c.δ/2:=by
   intro l;induction l with
   | nil=>intro _ h;cases h
   | cons c' l ih =>
     intro c hc;rcases List.mem_cons.mp hc with rfl | hm
     · exact i6 _ _
     · exact(iw _ _).trans (ih c hm)
  exact this L
 have a0:Set.InjOn j.symm j.target:=j.symm.injOn
 have s:∀(l:List (ac n k π j b)),(∀ c∈l,a<=c.δ/2) ->(∀ t∈ball (0:Fin k->J) a,ContMDiff (zR (n+k)) (zR (n+k)) ∞
    (aw l t)) ∧
  ContinuousOn (fun tp:(fC k)×E=>aw l tp.1 tp.2)
   (ball 0 a×ˢSet.univ) ∧
  (∀ p:E,π p=b->aw l 0 p=p) ∧
  (∀ t∈ball (0:Fin k->J) a,∀ p:E,π p=j.symm (j b+t)->π (aw l t p)=j.symm (j b+t)) ∧
  (∀ c∈l,∀ p:E,π p=b->p∈c.φ.source ->‖(c.φ p).1‖<1->‖(c.φ p).2‖<c.δ/2 ->∀ᶠ tp:(fC k)×E in 𝓝 (0,p),π (aw l tp.1 tp.2)=j.symm (j b+tp.1)):=by
  intro l;induction l with
  | nil =>
    intro _
    refine⟨fun _ _=>contMDiff_id,continuousOn_snd,fun _ _=>rfl,fun _ _ _ h=>h,fun _ h=>by cases h⟩
  | cons c l ih =>
    intro e0;have ct:a<=c.δ/2:=e0 c (List.mem_cons_self ..)
    obtain⟨cP,v,cB,a2,aI⟩:=eU c a0
    have b0:=cB (mem_chart_source (fC k) b)
    obtain⟨c0,R,d2,w,cs⟩ :=ih fun c' dm=>e0 c' (List.mem_cons_of_mem c dm)
    have z:ball (0:Fin k->J) a⊆ball 0 (c.δ/2) :=ic ct
    refine⟨fun t ht=>(c0 t ht).comp (cP t (z ht)),?_,
     fun p hp=>by dsimp[aw];rw[b0 p hp];exact d2 p hp,
     fun t ht p hp=>w t ht _ (a2 t (z ht) p hp),?_⟩
    · change ContinuousOn ((fun tp:(fC k)×E=>aw l tp.1 tp.2) ∘
       fun tp:(fC k)×E=>(tp.1,aZ c tp.1 tp.2)) _
      exact R.comp (continuousOn_fst.prodMk (v.mono
       (prod_mono z Subset.rfl))) fun tp eL=>⟨eL.1,mem_univ _⟩
    · intro c' dm p ev e2 hy hs;dsimp only[aw];rcases List.mem_cons.mp dm with rfl | hmem
      · have dz:IsOpen
         {q:E | q∈c'.φ.source/\‖(c'.φ q).1‖<1/\‖(c'.φ q).2‖<c'.δ/2}:=by
         rw[isOpen_iff_mem_nhds];rintro q ⟨hqs,h1,h2⟩
         filter_upwards[c'.φ.open_source.mem_nhds hqs,(c'.φ.continuousAt hqs).eventually
           (((isOpen_lt (continuous_norm.comp jy) ix).inter
            (isOpen_lt (continuous_norm.comp kZ) ix)).mem_nhds
            ⟨h1,h2⟩)] with q' h1' h2' using⟨h1',h2'.1,h2'.2⟩
        filter_upwards[(isOpen_ball.prod dz).mem_nhds
         ⟨jE e,e2,hy,hs⟩] with⟨t,q⟩ ⟨ht,hqs,h1,h2⟩
        exact w t ht _ (aI t (z ht) q hqs h1.le h2.le)
      · have bp:ContinuousAt (fun tp:(fC k)×E =>(tp.1,aZ c tp.1 tp.2)) (0,p) :=continuousAt_fst.prodMk ((v.continuousAt
          ((isOpen_ball.prod jR).mem_nhds
           ⟨jE (j4 c.hδ),mem_univ p⟩)))
        have e4:(0,aZ c 0 p)=((0:Fin k->J),p):=by
         rw[b0 p ev]
        exact bp.eventually (e4.symm▸cs c' hmem p ev e2 hy hs)
 obtain⟨c2,U,d3,_,dw⟩:=s L u
 let F:(fC k)->X->E:=fun t x=>aw L t (d x)
 have Z:ContinuousOn (fun tx:(fC k)×X=>F tx.1 tx.2)
  (ball 0 a×ˢSet.univ) :=
  U.comp (continuousOn_fst.prodMk
   (m.2.2.2.1.continuous.comp kZ).continuousOn)
   fun tx g2=>⟨g2.1,mem_univ _⟩
 have eK:∀ x:X,∃(r:Q) (V:Set X),0<r/\r<=a/\IsOpen V/\x∈V ∧
  ∀ t∈ball (0:Fin k->J) r,∀ x'∈V,π (F t x')=j.symm (j b+t):=by
  intro x
  obtain⟨f,bt,eE⟩:=mem_iUnion₂.mp (cE (mem_univ x))
  have gs:cx f∈L:=List.mem_map.mpr ⟨f,Finset.mem_toList.mpr bt,rfl⟩
  obtain⟨q,⟨d0,d1⟩,hqj⟩:=eE
  have e3:q∈(cx f).φ.target:=by
   rw[(cx f).target_eq]
   exact⟨ic (by norm_num) d0,
    ic (by linarith [(cx f).hδ]) d1⟩
  have e8:d x∈(cx f).φ.source:=hqj▸(cx f).φ.map_target e3;have e1:(cx f).φ (d x)=q:=by rw[←hqj,(cx f).φ.right_inv e3]
  have O:ContinuousAt (fun tx:(fC k)×X=>(tx.1,d tx.2)) (0,x) :=continuousAt_fst.prodMk (m.2.2.2.1.continuous.continuousAt.comp continuousAt_snd)
  have eM:=O.eventually (dw (cx f) gs (d x) (g x) e8
   (by rw[e1];simpa[mem_ball,dist_zero_right] using d0)
   (by rw[e1];simpa[mem_ball,dist_zero_right] using d1))
  obtain⟨A,B,hA,e9,hB,eY,g4⟩:=mem_nhds_prod_iff'.mp eM
  obtain⟨b1,ch,eF⟩:=Metric.isOpen_iff.mp hA 0 e9
  exact⟨min b1 a,B,j5 ch e,iw _ _,hB,eY,fun t ht x' g3=>by
    have eQ:t∈ball (0:Fin k->J) b1:=by
     simp only[iq] at ht ⊢; exact i4 ht (i6 _ _)
    have g1:(t,x')∈A×ˢB:=⟨eF eQ,g3⟩;exact g4 g1⟩
 choose rx Vx a1 e7 C bI M using eK
 obtain⟨T,c1⟩:=isCompact_univ.elim_finite_subcover Vx C
  fun x _=>mem_iUnion.mpr ⟨x,bI x⟩
 let δF':Q:=T.toList.foldr (fun x acc=>min (rx x) acc) a
 have D:0<δF':=by
  have : ∀ l:List X,0<l.foldr (fun x acc=>min (rx x) acc) a:=by
   intro l;induction l with
   | nil=>exact e
   | cons x l ih=>exact j5 (a1 x) ih
  exact this T.toList
 have i:δF'<=a:=by
  have : ∀ l:List X,l.foldr (fun x acc=>min (rx x) acc) a<=a:=by
   intro l;induction l with
   | nil=>exact le_rfl
   | cons x l ih=>exact(iw _ _).trans ih
  exact this T.toList
 have H:∀ x∈T,δF'<=rx x:=by
  have : ∀(l:List X) x,x∈l->l.foldr (fun y acc=>min (rx y) acc) a<=rx x:=by
   intro l;induction l with
   | nil=>intro _ h;cases h
   | cons y l ih =>
     intro x hx;rcases List.mem_cons.mp hx with rfl | hm
     · exact i6 _ _
     · exact(iw _ _).trans (ih x hm)
  exact fun x hx=>this T.toList x (Finset.mem_toList.mpr hx)
 have Y:ContMDiff (zR n) (zR (n+k)) ∞ d :=ap m.2.2.2.1
 refine⟨δF',F,D,fun t ht=>N (by
   simp only[iq,i0,lg];exact i4 (by simpa[dist_zero_right] using ht) (i.trans o)),
  fun t ht=>(c2 t (ic i ht)).comp Y,
  fun t ht x => ?_,
  fun x=>d3 (d x) (g x),
  Z.mono (prod_mono (ic i) Subset.rfl)⟩
 obtain⟨y,g5,g0⟩:=mem_iUnion₂.mp (c1 (mem_univ x))
 exact M y t (ic (H y g5) ht) x g0
lemma eV{n k:ℕ}
 {E:Type} [iP E] [iY (Fin (n+k)->J) E]
 [jJ (zC (n+k)) ∞ E]
 {B:Type} {π:E->B} {b:B}
 {F:Type} [iP F] [iY (fC n) F]
 [jJ (zC n) ∞ F]
 {j:F->E} (hf:IsComplexFiber n k π b j) (e3:F) :
 ∃ inv:E->F,(∀ p:E,π p=b->j (inv p)=p) ∧
  (∀ y:F,inv (j y)=y) ∧
  (∀ p:E,π p=b->∃(W:Set E) (R:E->F),IsOpen W/\p∈W ∧
   ContMDiffOn (zC (n+k)) (zC n) ∞ R W ∧
   ∀ q∈W,π q=b->inv q=R q):=by
 obtain⟨x,X,c0,N⟩:=hf
 let inv:E->F:=fun p =>open Classical in
  if hp:p∈range j then Classical.choose hp else e3
 have i:∀ p:E,π p=b->j (inv p)=p:=fun p hp=>by
  have hr:p∈range j:=N.symm▸hp;simp only[inv,dif_pos hr];exact Classical.choose_spec hr
 have dw:∀ y:F,inv (j y)=y:=fun y =>X.injective (i (j y) (by
   have : j y∈π ⁻¹' {b}:=N▸⟨y,rfl⟩;exact this))
 refine⟨inv,i,dw,fun p hp => ?_⟩
 set y:=inv p;have c1:j y=p:=i p hp;let d:=chartAt (fC n) y;let f:=chartAt (Fin (n+k)->J) p;have l:ContMDiffOn (zC n) (zC n) ∞ d.symm d.target :=contMDiffOn_symm_of_mem_maximalAtlas (ib (chart_mem_atlas _ _));have cs:ContMDiffOn (zC (n+k)) (zC (n+k)) ∞ f f.source :=contMDiffOn_of_mem_maximalAtlas (ib (chart_mem_atlas _ _));let s:Set (fC n):=d.target∩(j∘d.symm) ⁻¹' f.source;have e:IsOpen s :=(x.comp_contMDiffOn l).continuousOn.isOpen_inter_preimage d.open_target f.open_source;let a:Fin n->J:=d y;have c:a∈s:=⟨d.map_source (mem_chart_source _ _),by change j (d.symm a)∈f.source;rw[d.left_inv (mem_chart_source _ y),c1];exact mem_chart_source _ p⟩
 let jloc:(fC n)->(Fin (n+k)->J):=f∘j∘d.symm
 have Z:ContDiffOn J ∞ jloc s :=((cs.comp ((x.comp_contMDiffOn l).mono jI)
   je).contDiffOn)
 have w:ContDiffAt J ∞ jloc a :=((cs.comp ((x.comp_contMDiffOn l).mono jI)
   je).contDiffOn).contDiffAt (e.mem_nhds c)
 let L:(fC n) →L[J] (Fin (n+k)->J):=fderiv J jloc a
 have S:Function.Injective L:=by
  intro o r hv;have ev:L (o-r)=0:=by rw[map_sub,hv,k7]
  have m:il (zC n) (zC n) d.symm a :=(l.mdifferentiableOn (by simp)).mdifferentiableAt (d.open_target.mem_nhds c.1)
  have hy':d.symm a=y:=d.left_inv (mem_chart_source _ y);have b0:il (zC n) (zC (n+k)) j (d.symm a) :=(x.mdifferentiable (by simp)) _
  have T:il (zC (n+k)) (zC (n+k)) f
   (j (d.symm a)) :=
   (cs.mdifferentiableOn (by simp)).mdifferentiableAt
    (f.open_source.mem_nhds (by rw[hy',c1];exact mem_chart_source _ p))
  have cP:(L:(fC n) →L[J] _) =
   (mfderiv (zC (n+k)) (zC (n+k)) f (j (d.symm a))).comp
    ((mfderiv (zC n) (zC (n+k)) j (d.symm a)).comp
     (mfderiv (zC n) (zC n) d.symm a)):=by
   change fderiv J jloc a=_
   exact((az (w.differentiableAt (by simp))).symm).trans <|
    (i2 a T (b0.comp a m)).trans
     (iZ _ (i2 a b0 m))
  have h1:mfderiv (zC (n+k)) (zC (n+k)) f (j (d.symm a))
   (mfderiv (zC n) (zC (n+k)) j (d.symm a)
    (mfderiv (zC n) (zC n) d.symm a (o-r)))=0:=by
   have h0:L (o-r)=0:=ev;rw[cP] at h0;exact h0
  have aI:il (zC (n+k)) (zC (n+k)) f.symm
   (f (j (d.symm a))) :=
   ((contMDiffOn_symm_of_mem_maximalAtlas (n:=∞) (ib
    (chart_mem_atlas _ p))).mdifferentiableOn (by simp)).mdifferentiableAt
    (f.open_target.mem_nhds (f.map_source c.2))
  have d1:f.symm∘f =ᶠ[𝓝 (j (d.symm a))] id :=iT (f.open_source.mem_nhds c.2) fun q hq=>f.left_inv hq
  have h2:mfderiv (zC n) (zC (n+k)) j (d.symm a)
   (mfderiv (zC n) (zC n) d.symm a (o-r))=0:=by
   have:=iZ (mfderiv (zC (n+k)) (zC (n+k)) f.symm
    (f (j (d.symm a)))) h1
   rw[lS,←jQ,←i2 _ aI T,d1.mfderiv_eq,mfderiv_id] at this;exact this
  have h3:mfderiv (zC n) (zC n) d.symm a (o-r)=0 :=c0 _ (h2.trans (lS _).symm)
  have c2:il (zC n) (zC n) d (d.symm a) :=((contMDiffOn_of_mem_maximalAtlas (n:=∞) (ib
    (chart_mem_atlas _ y))).mdifferentiableOn (by simp)).mdifferentiableAt
    (d.open_source.mem_nhds (d.map_target c.1))
  have d2:d∘d.symm =ᶠ[𝓝 a] id :=iT (d.open_target.mem_nhds c.1) fun z hz=>d.right_inv hz;have h4:=iZ (mfderiv (zC n) (zC n) d (d.symm a)) h3
  have h4':((mfderiv (zC n) (zC n) d (d.symm a)).comp
   (mfderiv (zC n) (zC n) d.symm a)) (o-r)=0 :=
   h4.trans (lS _)
  rw[←i2 _ c2 m,d2.mfderiv_eq,mfderiv_id] at h4';exact sub_eq_zero.mp h4'
 let Rsub:Submodule J (Fin (n+k)->J):=LinearMap.range L.toLinearMap
 obtain⟨Qsub,e2⟩:=Submodule.exists_isCompl Rsub
 have cx:Module.finrank J Qsub=k:=by
  have h1:=Submodule.finrank_add_eq_of_isCompl e2
  have h2:Module.finrank J Rsub=n:=by
   rw[LinearMap.finrank_range_of_inj S,kE]
  rw[h2,kE] at h1;omega
 let eQ:(fC k) ≃ₗ[J] Qsub :=LinearEquiv.ofFinrankEq (fC k) Qsub (by rw[cx,kE])
 let K:(fC k) →L[J] (Fin (n+k)->J) :=(Qsub.subtype.comp eQ.toLinearMap).toContinuousLinearMap;let M:((fC n)×(fC k)) →L[J] (Fin (n+k)->J) :=L.comp (ContinuousLinearMap.fst J _ _)+K.comp (ContinuousLinearMap.snd J _ _)
 have V:Function.Injective M.toLinearMap:=LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr <| by
  rintro ⟨u,v⟩ huv
  change L u+K v=0 at huv
  have cE:L u∈Rsub ⊓ Qsub:=⟨⟨u,rfl⟩,by
   have : L u = -(eQ v:Fin (n+k)->J):=eq_neg_of_add_eq_zero_left huv;rw[this];exact Qsub.neg_mem (eQ v).2⟩
  rw[e2.inf_eq_bot,Submodule.mem_bot] at cE;have e0:u=0:=S (cE.trans L.map_zero.symm);rw[e0,lS,lF] at huv;have e4:v=0:=eQ.injective (Subtype.ext (huv.trans (iZ Subtype.val eQ.map_zero.symm)));exact kH e0 e4
 have e1:Module.finrank J ((fC n)×(fC k)) =
  Module.finrank J (Fin (n+k)->J):=by
  simp[Module.finrank_prod]
 let eM:((fC n)×(fC k)) ≃L[J] (Fin (n+k)->J) :=(lJ M.toLinearMap
   ⟨V,(kA e1).mp V⟩).toContinuousLinearEquiv
 let Φ:(fC n)×(fC k)->Fin (n+k)->J:=fun q=>jloc q.1+K q.2
 have ch:ContDiffOn J ∞ Φ (s×ˢSet.univ) :=(Z.comp contDiff_fst.contDiffOn fun q hq=>hq.1).add
   (K.contDiff.comp jr).contDiffOn
 have ct:HasFDerivAt Φ (eM:_ →L[J] _) (a,0) :=((w.differentiableAt (by simp)).hasFDerivAt.comp (a,0)
   (ContinuousLinearMap.fst J _ _).hasFDerivAt).add
   (K.hasFDerivAt.comp (a,0) (ContinuousLinearMap.snd J _ _).hasFDerivAt)
 obtain⟨Y,g,O,_,bt⟩:=b9 (e.prod jR) (show(a,(0:Fin k->J))∈s×ˢSet.univ from⟨c,trivial⟩) ch eM ct
 have b2:Y (a,0)=f p:=by
  rw[O _ g];simp[Φ,jloc,a,d.left_inv (mem_chart_source _ y),c1]
 let a1:Set (fC n):=s∩(fun u=>(u,(0:Fin k->J))) ⁻¹' Y.source;have D:IsOpen a1:=e.inter (Y.open_source.preimage (by fun_prop))
 have C:a∈a1:=⟨c,g⟩;let V_F:Set F:=d.symm '' a1
 have a0:IsOpen V_F:=d.symm.isOpen_image_of_subset_source D
  (inter_subset_left.trans jI)
 have dm:y∈V_F:=⟨a,C,d.left_inv (mem_chart_source _ y)⟩
 obtain⟨G,H,t⟩:=isOpen_induced_iff.mp (X.isOpen_iff.mp a0)
 let U:Set E:=f.source∩f ⁻¹' (Y.target∩Y.symm ⁻¹' (d.target×ˢSet.univ))
 have A:IsOpen U:=f.continuousOn.isOpen_inter_preimage f.open_source
  (Y.symm.continuousOn.isOpen_inter_preimage Y.open_target (d.open_target.prod jR))
 have bI:p∈U:=⟨mem_chart_source _ p,b2▸Y.map_source g,by
  change Y.symm (f p)∈d.target×ˢSet.univ;rw[←b2,Y.left_inv g];exact⟨c.1,mem_univ _⟩⟩
 have bp:p∈G:=by
  have : y∈j ⁻¹' G:=t.symm▸dm;simpa[c1] using this
 let R:E->F:=fun q=>d.symm (Y.symm (f q)).1
 have dz:ContMDiffOn (zC (n+k)) (zC n) ∞ R (G∩U) :=l.comp (contDiff_fst.contMDiff.comp_contMDiffOn (bt.contMDiffOn.comp
   (cs.mono fun _ h=>h.2.1) fun _ h=>h.2.2.1)) fun _ h=>h.2.2.2.1
 refine⟨G∩U,R,H.inter A,⟨bp,bI⟩,dz,fun q hq d3 => ?_⟩
 have cB:j (inv q)=q:=i q d3;have a2:inv q∈V_F:=t▸(show j (inv q)∈G by rw[cB];exact hq.1)
 obtain⟨u,P,b1⟩:=a2
 have d0:Y (u,0)=f q:=by
  rw[O _ P.2];simp[Φ,jloc,b1,cB]
 simp only[R,←d0,Y.left_inv P.2,b1]
lemma ar{n k:ℕ} {M:Type*} [iP M]
 {EM:Type*} [jX EM] [NormedSpace Q EM] [iY EM M]
 {E:Type} [iP E] [iY (Fin (n+k)->J) E]
 {B:Type} {π:E->B} {b:B}
 {F:Type} [iP F] [iY (fC n) F]
 {inv:E->F}
 (c:∀ p:E,π p=b->∃(W:Set E) (R:E->F),IsOpen W/\p∈W ∧
  ContMDiffOn (zC (n+k)) (zC n) ∞ R W ∧
  ∀ q∈W,π q=b->inv q=R q)
 {g:M->E} {S:Set M} (o:IsOpen S)
 (hg:ContMDiffOn 𝓘(Q,EM) (zR (n+k)) ∞ g S)
 (a:∀ x∈S,π (g x)=b) :
 ContMDiffOn 𝓘(Q,EM) (zR n) ∞ (inv∘g) S:=by
 intro x hx
 obtain⟨W,R,l,d,m,e⟩:=c (g x) (a x hx)
 have i:ContMDiffOn (zR (n+k)) (zR n) ∞ R W:=fun q hq=>by
  have h:=m.contMDiffAt (l.mem_nhds hq);rw[k3] at h
  exact(contMDiffAt_iff.mpr ⟨h.1,h.2.restrict_scalars Q⟩).contMDiffWithinAt
 let S':Set M:=S∩g ⁻¹' W;have hS':IsOpen S':=hg.continuousOn.isOpen_inter_preimage o l;have j:ContMDiffOn 𝓘(Q,EM) (zR n) ∞ (R∘g) S' :=i.comp (hg.mono jI) je
 exact((j.congr fun r f=>e _ f.2 (a r f.1)).contMDiffAt
  (hS'.mem_nhds ⟨hx,d⟩)).contMDiffWithinAt
lemma bs{n k:ℕ}
 {E:Type} [iP E] [iY (Fin (n+k)->J) E]
 {B:Type} {π:E->B} {b:B}
 {F:Type} [iP F] [iY (fC n) F]
 {inv:E->F}
 (d:∀ p:E,π p=b->∃(W:Set E) (R:E->F),IsOpen W/\p∈W ∧
  ContMDiffOn (zC (n+k)) (zC n) ∞ R W ∧
  ∀ q∈W,π q=b->inv q=R q)
 {g:J->E} {S:Set J} (j:IsOpen S)
 (hg:ContMDiffOn iC (zC (n+k)) ∞ g S)
 (a:∀ z∈S,π (g z)=b) :
 ContMDiffOn iC (zC n) ∞ (inv∘g) S:=by
 intro z hz
 obtain⟨W,R,l,f,i,c⟩:=d (g z) (a z hz)
 let S':Set J:=S∩g ⁻¹' W;have hS':IsOpen S':=hg.continuousOn.isOpen_inter_preimage j l
 exact(((i.comp (hg.mono jI) je).congr
  fun h e=>c _ e.2 (a h e.1)).contMDiffAt
  (hS'.mem_nhds ⟨hz,f⟩)).contMDiffWithinAt
def a5(n k:ℕ)
 {E:Type} [iP E] [iY (Fin (n+k)->J) E]
 {B:Type} (π:E->B) (b:B) (c:aO (n+k) E):Prop :=
 (∀ z∈ball (0:J) (9/8),π (c.g0 z)=b) ∧
 (∀ a∈ball (0:J) (9/8),π (c.gInf a)=b) ∧
 (∀ z:J,8/9<‖z‖->‖z‖<9/8->c.gInf z⁻¹=c.g0 z)
def a4{n k:ℕ}
 {E:Type} [iP E] [iY (Fin (n+k)->J) E]
 {B:Type} {π:E->B} {b:B}
 {F:Type} [iP F] [iY (fC n) F]
 (inv:E->F)
 (d:∀ p:E,π p=b->∃(W:Set E) (R:E->F),IsOpen W/\p∈W ∧
  ContMDiffOn (zC (n+k)) (zC n) ∞ R W ∧
  ∀ q∈W,π q=b->inv q=R q)
 (c:aO (n+k) E)
 (e:∀ z∈ball (0:J) (9/8),π (c.g0 z)=b)
 (a:∀ f∈ball (0:J) (9/8),π (c.gInf f)=b) :
 aO n F where
 g0:=inv∘c.g0
 gInf:=inv∘c.gInf
 gx:=ar d iv c.gx e
 gl:=ar d iv c.gl a
 glue z hz:=iZ inv (c.glue z hz)
lemma bJ{c:Q} (hc:0<c) {F:Set J} (e:IsClosed F) :
 IsClosed {w:J | c<=‖w‖/\w⁻¹∈F}:=by
 rw[←isSeqClosed_iff_isClosed];intro s w hs a
 have b:c<=‖w‖:=ge_of_tendsto (continuous_norm.continuousAt.tendsto.comp a)
  (Filter.Eventually.of_forall fun n=>(hs n).1)
 have d:w≠0:=fun h=>by simp[h] at b;linarith
 exact⟨b,e.mem_of_tendsto (a.inv₀ d) (Filter.Eventually.of_forall fun n=>(hs n).2)⟩
open scoped Classical in
def ad{n k:ℕ}
 {E:Type} [iP E] [iY (Fin (n+k)->J) E]
 {B:Type} [iP B] {π:E->B}
 {e:OpenPartialHomeomorph B (fC k)} {d:B}
 (c:ac n k π e d) (t:Fin k->J) (s:Q) (a b:E):E :=
 if s=0 then a
 else if a∈c.φ.source/\b∈c.φ.source then
  c.φ.symm ((1-s)•(c.φ a).1+s•(c.φ b).1,t)
 else a
lemma df{n k:ℕ}
 {X:Type} [iP X] [iY (fC n) X]
 {E:Type} [iP E] [T2Space E] [iY (Fin (n+k)->J) E]
 [jJ (zC (n+k)) ∞ E]
 {B:Type} [iP B] [iY (fC k) B]
 [jJ (zC k) ∞ B]
 {π:E->B} {A:B} {b0:X->E} (eM:IsDeformation n k π A b0)
 (γ:aO n X)
 (hK:∀ z:J,8/9<‖z‖->‖z‖<9/8->γ.gInf z⁻¹=γ.g0 z) :
 let eB:=chartAt (fC k) A
 ∃(mY:Q) (eK Y:Set (J×E)),0<mY/\IsOpen eK/\IsOpen Y ∧
  (∀ z∈ball (0:J) (9/8),(z,b0 (γ.g0 z))∈eK) ∧
  (∀ g∈ball (0:J) (9/8),(g,b0 (γ.gInf g))∈Y) ∧
  ∀ t∈ball (0:Fin k->J) mY,let bt:=eB.symm (eB A+t)
   ∀(gI f:aO (n+k) E)
    (hq:a5 n k π bt gI) (H:a5 n k π bt f),
    (∀ z∈closedBall (0:J) (17/16),(z,gI.g0 z)∈eK/\(z,f.g0 z)∈eK) ->
    (∀ g∈closedBall (0:J) (17/16),(g,gI.gInf g)∈Y/\(g,f.gInf g)∈Y) ->
    ∀(Xt:Type) [iP Xt] [iY (fC n) Xt]
     [jJ (zC n) ∞ Xt]
     (inv:E->Xt)
     (S:∀ p:E,π p=bt->∃(W:Set E) (R:E->Xt),IsOpen W/\p∈W ∧
      ContMDiffOn (zC (n+k)) (zC n) ∞ R W ∧
      ∀ q∈W,π q=bt->inv q=R q)
     {η:∀ y:Xt,TangentSpace (zC n) y [⋀^Fin 2]→L[Q] Q},
     aV n η ->
     ab n η (a4 inv S gI hq.1 hq.2.1) =
      ab n η (a4 inv S f H.1 H.2.1):=by
 intro eB;have : jJ (zR (n+k)) ∞ E:=aH (n+k) E
 have T:∀ x:X,π (b0 x)=A:=fun x=>by
  have : b0 x∈π ⁻¹' {A}:=eM.2.2.2.2.2.2▸⟨x,rfl⟩;exact this
 have b2:Set.InjOn eB.symm eB.target:=eB.symm.injOn;let cE:J->E:=b0∘γ.g0;let d3:J->E:=b0∘γ.gInf;have l4:ContinuousOn cE (ball 0 (9/8)) :=eM.2.2.2.1.continuous.comp_continuousOn γ.gx.continuousOn;have hS:ContinuousOn d3 (ball 0 (9/8)) :=eM.2.2.2.1.continuous.comp_continuousOn γ.gl.continuousOn
 have mQ:∀(j:Bool) (e:J),∃(c:ac n k π eB A) (r:Q),(e∈closedBall (0:J) 1->0<r/\r<=1/32 ∧
    ∀ z∈closedBall e (2*r),(if j then d3 z else cE z)∈c.φ.source ∧
      ‖(c.φ (if j then d3 z else cE z)).1‖<1):=by
  intro j e
  by_cases P:e∈closedBall (0:J) 1
  swap
  · obtain⟨c0,_,_⟩:=bl eM.1 eM.2.2.1
     (show π (cE 0)=A from T _)
    exact⟨c0,1,fun h=>absurd h P⟩
  have hG:e∈ball (0:J) (9/8) :=ii (by norm_num) P
  let gE:=if j then d3 else cE
  have nB:ContinuousAt gE e:=by
   cases j
   · exact l4.continuousAt (isOpen_ball.mem_nhds hG)
   · exact hS.continuousAt (isOpen_ball.mem_nhds hG)
  have od:π (gE e)=A:=by cases j<;>exact T _
  obtain⟨c,hs,h0⟩:=bl eM.1 eM.2.2.1 od
  have hW:{q:E | q∈c.φ.source/\‖(c.φ q).1‖<1} ∈ 𝓝 (gE e):=by
   filter_upwards[c.φ.open_source.mem_nhds hs,(c.φ.continuousAt hs).eventually
     ((isOpen_lt (continuous_norm.comp jy) ix).mem_nhds
      (show ‖(c.φ (gE e)).1‖<(1:Q) by simp[h0]))] with q h1 h2 using⟨h1,h2⟩
  obtain⟨ε,nK,nI⟩:=Metric.mem_nhds_iff.mp (nB.preimage_mem_nhds hW)
  let r:Q:=min (ε/3) (1/32);have hr:0<r:=j5 (by positivity) (by norm_num)
  have g4:closedBall e (2*r)⊆ball e ε :=ii (by have : r<=ε/3:=i6 _ _;linarith)
  refine⟨c,r,fun _=>⟨hr,iw _ _,?_⟩⟩
  cases j<;>exact fun z hz=>nI (g4 hz)
 choose cP rP hg using mQ
 have dw:∀ b z,z∈closedBall (0:J) 1->0<rP b z:=fun b z h=>(hg b z h).1;have l7:∀ b z,z∈closedBall (0:J) 1->rP b z<=1/32:=fun b z h=>(hg b z h).2.1;have m2:=fun b z h=>(hg b z h).2.2;let nv:={z:J // z∈closedBall (0:J) 1}
 obtain⟨T0,mo⟩:=(io (0:J) 1).elim_finite_subcover
  (fun z:nv=>ball z.1 (rP false z.1)) (fun _=>iv)
  fun z hz=>mem_iUnion.mpr ⟨⟨z,hz⟩,jE (dw false z hz)⟩
 obtain⟨TI,mw⟩:=(io (0:J) 1).elim_finite_subcover
  (fun z:nv=>ball z.1 (rP true z.1)) (fun _=>iv)
  fun z hz=>mem_iUnion.mpr ⟨⟨z,hz⟩,jE (dw true z hz)⟩
 let Lall:List (Bool×J×ac n k π eB A×Q) :=(T0.toList.map fun z=>(false,z.1,cP false z.1,rP false z.1)) ++(TI.toList.map fun z=>(true,z.1,cP true z.1,rP true z.1))
 have ev:∀ item∈Lall,item.2.1∈closedBall (0:J) 1/\0< item.2.2.2/\item.2.2.2<=1/32 ∧
  (if item.1 then ∀ z∈closedBall item.2.1 (2*item.2.2.2),
   d3 z∈item.2.2.1.φ.source/\‖(item.2.2.1.φ (d3 z)).1‖<1
   else ∀ z∈closedBall item.2.1 (2*item.2.2.2),
    cE z∈item.2.2.1.φ.source/\‖(item.2.2.1.φ (cE z)).1‖<1):=by
  intro item G;rcases List.mem_append.mp G with h0 | hI
  · obtain⟨z,_,rfl⟩:=List.mem_map.mp h0
    exact⟨z.2,dw false z.1 z.2,l7 false z.1 z.2,m2 false z.1 z.2⟩
  · obtain⟨z,_,rfl⟩:=List.mem_map.mp hI
    exact⟨z.2,dw true z.1 z.2,l7 true z.1 z.2,m2 true z.1 z.2⟩
 have v:∀(c:ac n k π eB A) {t:Fin k->J} {s:Q} {i o:E},t∈ball 0 c.δ->s∈Ioo (-(1/8:Q)) (9/8) ->i∈c.φ.source->o∈c.φ.source ->‖(c.φ i).1‖<1->‖(c.φ o).1‖<1 ->π i=eB.symm (eB A+t) ->((1-s)•(c.φ i).1+s•(c.φ o).1,t)∈c.φ.target ∧
  ad c t s i o=c.φ.symm ((1-s)•(c.φ i).1+s•(c.φ o).1,t) ∧
  π (ad c t s i o)=eB.symm (eB A+t):=by
  intro c t s i o ht hs h1 h2 oQ pe hB
  have nG:‖(1-s)•(c.φ i).1+s•(c.φ o).1‖<3:=by
   calc
    ‖(1-s)•(c.φ i).1+s•(c.φ o).1‖
    ≤ |1-s| * ‖(c.φ i).1‖ + |s| * ‖(c.φ o).1‖:=by
       refine(jM _ _).trans ?_;simp[norm_smul]
    _ <= |1-s| * 1 + |s| * 1:=jx (iS oQ.le (abs_nonneg _))
       (iS pe.le (abs_nonneg _))
    _<3:=by
       rw[jj,jj];rcases lt_or_ge s 0 with h1 | h1
       · rw[abs_of_neg h1,kk (by linarith)];linarith [hs.1]
       · rcases le_or_gt s 1 with h2 | h2
         · rw[lD h1,lD (by linarith)];linarith
         · rw[lD h1,abs_of_neg (by linarith)];linarith [hs.2]
  have nm:((1-s)•(c.φ i).1+s•(c.φ o).1,t)∈c.φ.target:=by
   rw[c.target_eq];exact⟨by simpa[mem_ball,dist_zero_right] using nG,ht⟩
  have heq:ad c t s i o=c.φ.symm ((1-s)•(c.φ i).1+s•(c.φ o).1,t):=by
   by_cases mE:s=0
   · have ow:(c.φ i).2=t:=by
      have G:=c.φ.map_source h1
      have he:eB.symm (eB A+(c.φ i).2)=eB.symm (eB A+t):=by
       rw[←c.proj _ G,c.φ.left_inv h1,hB]
      exact j3 (b2 (c.gr _ (c.target_eq▸G).2) (c.gr _ ht) he)
     classical simp[ad,mE,←ow,c.φ.left_inv h1]
   · have hh:i∈c.φ.source/\o∈c.φ.source:=⟨h1,h2⟩;simp only[ad,if_neg mE,if_pos hh]
  exact⟨nm,heq,by rw[heq,c.proj _ nm]⟩
 let O:Bool->J->Q->(J->Q)×(J->Q):=fun j e r =>if hr:0<r then
   let b:ContDiffBump e:=⟨r,2*r,hr,by linarith⟩
   let Z:J->Q:=fun w=>if w=0 then 0 else b w⁻¹
   if j then(Z,b) else(b,Z)
  else(0,0)
 have d1:∀(j:Bool) (e:J) (r:Q),e∈closedBall (0:J) 1->0<r->r<=1/32 ->let bp:=O j e r
  ContDiff Q ∞ bp.1/\ContDiff Q ∞ bp.2 ∧
  (∀ z,0<=bp.1 z/\bp.1 z<=1)/\(∀ g,0<=bp.2 g/\bp.2 g<=1) ∧
  (∀ z:J,z≠0->bp.2 z⁻¹=bp.1 z) ∧
  (if j then
   (∀ g∈ball e r,bp.2 g=1) ∧
   (∀ g,bp.2 g≠0->g∈ball e (2*r)) ∧
   (∀ z,bp.1 z≠0->z⁻¹∈ball e (2*r)/\8/9<‖z‖)
   else
    (∀ z∈ball e r,bp.1 z=1) ∧
    (∀ z,bp.1 z≠0->z∈ball e (2*r)) ∧
    (∀ g,bp.2 g≠0->g⁻¹∈ball e (2*r)/\8/9<‖g‖)):=by
  intro j e r P hr eY bp;let b:ContDiffBump e:=⟨r,2*r,hr,by linarith⟩
  let Z:J->Q:=fun w=>if w=0 then 0 else b w⁻¹
  have dz:∀ u:J,b u≠0->u∈ball e (2*r):=fun u hu=>by
   by_contra ox;exact hu (b.zero_of_le_dist (not_lt.mp ox))
  have m9:∀ u:J,b u≠0->‖u‖<17/16:=fun u hu=>by
   have h1:‖u-e‖<2*r:=by simpa[mem_ball,dist_eq_norm] using dz u hu
   have h2:‖e‖<=1:=by simpa using P
   calc
    ‖u‖=‖(u-e)+e‖:=by congr 1;ring
    _<=‖u-e‖+‖e‖:=jM _ _
    _<17/16:=by linarith
  have e3:∀ w:J,‖w‖<16/17->Z w=0:=fun w hw=>by
   by_cases ct:w=0
   · simp[Z,ct]
   · simp only[Z,if_neg ct]
     by_contra a2
     have h1:=m9 w⁻¹ a2;rw[jO] at h1;have oJ:0<‖w‖:=norm_pos_iff.mpr ct
     have:=(inv_lt_iff_one_lt_mul₀ oJ).mp h1
     linarith
  have hb:ContDiff Q ∞ Z:=by
   rw[km];intro w
   by_cases ct:w=0
   · have m1:Z =ᶠ[𝓝 w] 0:=iT
      (ct▸jF 0 (by norm_num:(0:Q)<16/17))
      fun u hu=>e3 u (by simpa[mem_ball,dist_zero_right,ct] using hu)
     exact contDiffAt_const.congr_of_eventuallyEq m1
   · have pb:ContDiffAt Q ∞ (fun u:J=>b u⁻¹) w :=b.contDiff.contDiffAt.comp w ((contDiffAt_inv J ct).restrict_scalars Q)
     exact pb.congr_of_eventuallyEq
      (iT (isOpen_ne.mem_nhds ct) fun u hu=>if_neg hu)
  have e0:∀ w:J,Z w≠0->w⁻¹∈ball e (2*r)/\8/9<‖w‖:=by
   intro w a2;have nM:16/17<=‖w‖:=not_lt.mp fun hZ=>a2 (e3 w hZ);have ct:w≠0:=fun h=>by simp[h] at nM;linarith
   simp only[Z,if_neg ct] at a2
   exact⟨dz w⁻¹ a2,by linarith⟩
  have mM:∀ u,0<=b u/\b u<=1:=fun _=>⟨b.nonneg,b.le_one⟩
  have ha:∀ w,0<=Z w/\Z w<=1:=fun w=>by
   by_cases hw:w=0<;>simp[Z,hw,b.nonneg,b.le_one]
  cases j<;>simp only[bp,O,dif_pos hr,ir,↓reduceIte]
  · exact⟨b.contDiff,hb,mM,ha,
     fun z hz=>by show(if z⁻¹=0 then 0 else b (z⁻¹)⁻¹)=b z;simp[hz],
     fun z hz=>b.one_of_mem_closedBall (iO hz),
     dz,e0⟩
  · exact⟨hb,b.contDiff,ha,mM,
     fun z hz=>by simp[hz],
     fun g F=>b.one_of_mem_closedBall (iO F),
     dz,e0⟩
 let gs:(Bool×J×ac n k π eB A×Q)->(fC k)->Q ->(J->E)->(J->E)->(J->E):=fun item t τ K M =>let bp:=O item.1 item.2.1 item.2.2.2
  fun z=>ad item.2.2.1 t (τ*bp.1 z) (K z) (M z)
 let cx:(Bool×J×ac n k π eB A×Q)->(fC k)->Q ->(J->E)->(J->E)->(J->E):=fun item t τ K M =>let bp:=O item.1 item.2.1 item.2.2.2
  fun g=>ad item.2.2.1 t (τ*bp.2 g) (K g) (M g)
 let C:(Bool×J×ac n k π eB A×Q)->Bool->Set (J×E) :=fun item aI =>if item.1=aI then
    {zq | zq.1∈closedBall item.2.1 (2*item.2.2.2) ->zq.2∈item.2.2.1.φ.source/\‖(item.2.2.1.φ zq.2).1‖<1}
   else Set.univ
 have eL:∀ item aI,IsOpen (C item aI):=fun item aI=>by
  by_cases h:item.1=aI
  · simp only[C,if_pos h];let W:Set E:={q | q∈item.2.2.1.φ.source/\‖(item.2.2.1.φ q).1‖<1}
    have hW:IsOpen W:=by
     rw[isOpen_iff_mem_nhds];rintro q ⟨hs,hn⟩
     filter_upwards[item.2.2.1.φ.open_source.mem_nhds hs,(item.2.2.1.φ.continuousAt hs).eventually
       ((isOpen_lt (continuous_norm.comp jy) ix).mem_nhds hn)]
      with q' h1 h2 using⟨h1,h2⟩
    have heq:{zq:J×E | zq.1∈closedBall item.2.1 (2*item.2.2.2)->zq.2∈W} =
     ((closedBall item.2.1 (2*item.2.2.2))ᶜ ×ˢ Set.univ)∪(Set.univ×ˢW):=by
     ext ⟨z,q⟩;simp[or_iff_not_imp_left]
    change IsOpen {zq:J×E | zq.1∈closedBall item.2.1 (2*item.2.2.2)->zq.2∈W}
    rw[heq];exact(isClosed_closedBall.isOpen_compl.prod jR).union
     (isOpen_univ.prod hW)
  · simp[C,h]
 have hN:∀ item∈Lall,∀(V0 VInf:Set (J×E)),IsOpen V0->IsOpen VInf ->(∀ z∈ball (0:J) (9/8),(z,cE z)∈V0) ->(∀ g∈ball (0:J) (9/8),(g,d3 g)∈VInf) ->∃(δ:Q) (U0 UInf:Set (J×E)),0<δ/\δ<=item.2.2.1.δ ∧
   IsOpen U0/\IsOpen UInf ∧
   U0⊆V0∩C item false/\UInf⊆VInf∩C item true ∧
   (∀ z∈ball (0:J) (9/8),(z,cE z)∈U0) ∧
   (∀ g∈ball (0:J) (9/8),(g,d3 g)∈UInf) ∧
   (∀ t∈ball (0:Fin k->J) δ,∀ z∈closedBall (0:J) (17/16),∀ i o:E,π i=eB.symm (eB A+t) ->(z,i)∈U0->(z,o)∈U0 ->(z,ad item.2.2.1 t ((O item.1 item.2.1 item.2.2.2).1 z) i o)∈V0) ∧
   (∀ t∈ball (0:Fin k->J) δ,∀ g∈closedBall (0:J) (17/16),∀ i o:E,π i=eB.symm (eB A+t) ->(g,i)∈UInf->(g,o)∈UInf ->(g,ad item.2.2.1 t ((O item.1 item.2.1 item.2.2.2).2 g) i o)∈VInf):=by
  rintro ⟨j,e,c,r⟩ G V0 VInf ni hVInf mg me
  obtain⟨P,hr,eY,g5⟩:=ev _ G
  obtain⟨e8,e7,cs,ch,mc,N⟩ :=d1 j e r P hr eY
  set bp:=O j e r;let K17:Set J:=closedBall 0 (17/16)
  have h3:∀(aI:Bool) (V:Set (J×E)) (gE:J->E) (χ:J->Q) (Ksupp:Set J),IsOpen V->(∀ z∈ball (0:J) (9/8),(z,gE z)∈V) ->ContinuousOn gE (ball 0 (9/8))->(∀ z,π (gE z)=A) ->Continuous χ->(∀ z,0<=χ z/\χ z<=1) ->IsClosed Ksupp->(∀ u,χ u≠0->u∈Ksupp) ->(∀ z∈Ksupp∩K17,gE z∈c.φ.source/\‖(c.φ (gE z)).1‖<1) ->(j=aI->∀ z∈closedBall e (2*r),gE z∈c.φ.source/\‖(c.φ (gE z)).1‖<1) ->∃(δ:Q) (U:Set (J×E)),0<δ/\δ<=c.δ/\IsOpen U ∧
     U⊆V∩C (j,e,c,r) aI ∧
     (∀ z∈ball (0:J) (9/8),(z,gE z)∈U) ∧
     (∀ t∈ball (0:Fin k->J) δ,∀ z∈K17,∀ i o:E,π i=eB.symm (eB A+t)->(z,i)∈U->(z,o)∈U ->(z,ad c t (χ z) i o)∈V):=by
   intro aI V gE χ Ksupp hV oi op nE oz bI na nd nk ng;let V':Set (J×E):=V∩C (j,e,c,r) aI;have hV':IsOpen V':=hV.inter (eL _ aI)
   have hgV':∀ z∈ball (0:J) (9/8),(z,gE z)∈V':=fun z hz=>by
    refine⟨oi z hz,?_⟩
    by_cases jt:j=aI
    · simp only[C,jt,↓reduceIte];exact fun hm=>ng jt z hm
    · simp only[C,jt,↓reduceIte];trivial
   have n9:∀ z∈K17,∃(g2:Q) (Az:Set J) (Wz:Set E),0<g2/\g2<=c.δ/\IsOpen Az/\z∈Az/\IsOpen Wz/\gE z∈Wz ∧
    ∀ t∈ball (0:Fin k->J) g2,∀ z'∈Az,∀ i o:E,π i=eB.symm (eB A+t)->i∈Wz->o∈Wz ->(z',ad c t (χ z') i o)∈V:=by
    intro z hz;have hi:z∈ball (0:J) (9/8) :=ii (by norm_num) hz
    obtain⟨nu,nq,mx,ma,mz,l5,mU⟩ :=mem_nhds_prod_iff'.mp (hV'.mem_nhds (hgV' z hi))
    by_cases hR:gE z∈c.φ.source/\‖(c.φ (gE z)).1‖<1
    · let Wsrc:Set E:={q | q∈c.φ.source/\‖(c.φ q).1‖<1}
      have d2:IsOpen Wsrc:=by
       rw[isOpen_iff_mem_nhds];rintro q ⟨hs,hn⟩
       filter_upwards[c.φ.open_source.mem_nhds hs,(c.φ.continuousAt hs).eventually
         ((isOpen_lt (continuous_norm.comp jy) ix).mem_nhds hn)]
        with q' h1 h2 using⟨h1,h2⟩
      let mI:(fC k)×J×E×E->J×E:=fun x =>(x.2.1,c.φ.symm ((1 - χ x.2.1)•(c.φ x.2.2.1).1+χ x.2.1•(c.φ x.2.2.2).1,x.1))
      have o2:π (gE z)=eB.symm (eB A+0):=by
       rw[nE z,kq,eB.left_inv (mem_chart_source _ A)]
      have oe:(c.φ (gE z)).2=0:=by
       have G:=c.φ.map_source hR.1
       have he:eB.symm (eB A+(c.φ (gE z)).2)=eB.symm (eB A+0):=by
        rw[←c.proj _ G,c.φ.left_inv hR.1,o2]
       exact j3 (b2 (c.gr _ (c.target_eq▸G).2)
        (c.gr 0 (jE c.hδ)) he)
      have mC:mI (0,z,gE z,gE z)=(z,gE z):=by
       simp only[mI,←add_smul,kr,ju];rw[←oe,c.φ.left_inv hR.1]
      let g1:Set ((fC k)×J×E×E) :=ball 0 c.δ×ˢ(Set.univ×ˢ(Wsrc×ˢWsrc));have hA:IsOpen g1 :=isOpen_ball.prod (isOpen_univ.prod (d2.prod d2))
      have m6:ContinuousOn mI g1:=by
       have o9:ContinuousOn (fun x:(fC k)×J×E×E=>(c.φ x.2.2.1).1) g1 :=continuous_fst.comp_continuousOn
         (c.φ.continuousOn.comp
          (continuous_fst.comp (continuous_snd.comp kZ)).continuousOn
          fun _ h=>h.2.2.1.1)
       have oA:ContinuousOn (fun x:(fC k)×J×E×E=>(c.φ x.2.2.2).1) g1 :=continuous_fst.comp_continuousOn
         (c.φ.continuousOn.comp
          (continuous_snd.comp (continuous_snd.comp kZ)).continuousOn
          fun _ h=>h.2.2.2.1)
       have nx:ContinuousOn (fun x:(fC k)×J×E×E=>χ x.2.1) g1 :=(oz.comp (continuous_fst.comp kZ)).continuousOn;have mq:ContinuousOn (fun x:(fC k)×J×E×E =>((1 - χ x.2.1)•(c.φ x.2.2.1).1+χ x.2.1•(c.φ x.2.2.2).1,x.1)) g1 :=(((continuousOn_const.sub nx).smul o9).add (nx.smul oA)).prodMk continuousOn_fst
       refine(continuous_fst.comp kZ).continuousOn.prodMk
        (c.φ.continuousOn_invFun.comp mq fun x hx => ?_)
       rw[c.target_eq];refine⟨?_,hx.1⟩
       simp only[iq,iQ]
       calc
        ‖(1 - χ x.2.1)•(c.φ x.2.2.1).1+χ x.2.1•(c.φ x.2.2.2).1‖
        ≤ (1 - χ x.2.1)*‖(c.φ x.2.2.1).1‖+χ x.2.1*‖(c.φ x.2.2.2).1‖:=by
           refine(jM _ _).trans ?_
           rw[j2,j2,kK (by linarith [(bI x.2.1).2]),
            kK (bI x.2.1).1]
        _<=(1 - χ x.2.1)*1+χ x.2.1*1:=jx
           (iS hx.2.2.1.2.le (by linarith [(bI x.2.1).2]))
           (iS hx.2.2.2.2.le (bI x.2.1).1)
        _<3:=by linarith
      have nD:((0:Fin k->J),z,gE z,gE z)∈g1 :=⟨jE c.hδ,mem_univ z,hR,hR⟩
      have m1:=(m6.continuousAt (hA.mem_nhds nD)).preimage_mem_nhds
       (hV.mem_nhds (mC.symm▸oi z hi))
      obtain⟨Bt,Brest,oH,oj,nl,nR,n5⟩:=mem_nhds_prod_iff'.mp m1
      obtain⟨mH,mV,nL⟩:=Metric.isOpen_iff.mp oH 0 oj
      obtain⟨o1,Bqq,nN,nj,o4,pa,ny⟩:=mem_nhds_prod_iff'.mp
       (nl.mem_nhds nR)
      obtain⟨ol,o0,nP,nf,n2,mR,n7⟩:=mem_nhds_prod_iff'.mp
       (o4.mem_nhds pa)
      refine⟨min mH c.δ,nu∩o1,nq∩Wsrc∩(ol∩o0),j5 mV c.hδ,iw _ _,mx.inter nN,⟨ma,nj⟩,(mz.inter d2).inter (nP.inter n2),⟨⟨l5,hR⟩,nf,mR⟩,fun t ht z' d0 i o hB c2 eF => ?_⟩
      obtain⟨_,heq,_⟩:=v c (ic (iw _ _) ht)
       ⟨i4 (by norm_num) (bI z').1,jT (bI z').2 (by norm_num)⟩
       c2.1.2.1 eF.1.2.1 c2.1.2.2 eF.1.2.2 hB
      rw[heq]
      have oS:t∈ball (0:Fin k->J) mH:=by
       simp only[iq] at ht ⊢; exact i4 ht (i6 _ _)
      have oX:(t,z',i,o)∈Bt×ˢBrest :=⟨nL oS,ny ⟨d0.2,n7 ⟨c2.2.1,eF.2.2⟩⟩⟩;exact n5 oX
    · have oB:z∈Ksuppᶜ :=fun h=>hR (nk z ⟨h,hz⟩)
      refine⟨c.δ,nu∩Ksuppᶜ,nq,c.hδ,le_rfl,mx.inter na.isOpen_compl,⟨ma,oB⟩,mz,l5,fun _ _ z' d0 i _ _ c2 _ => ?_⟩
      have oF:χ z'=0:=by by_contra a2;exact d0.2 (nd z' a2)
      classical simp only[ad,oF,↓reduceIte]
      exact(mU ⟨d0.1,c2⟩).1
   choose g2 Az Wz oh om pf ok os o6 mN using n9
   have ob:∀ z:{z:J // z∈K17},∃ rz>0,
    closedBall z.1 rz⊆Az z.1 z.2∩(ball 0 (9/8)∩gE ⁻¹' Wz z.1 z.2):=fun⟨z,hz⟩=>by
    have ho:IsOpen (Az z hz∩(ball 0 (9/8)∩gE ⁻¹' Wz z hz)) :=(pf z hz).inter (op.isOpen_inter_preimage iv (os z hz))
    obtain⟨ε,nK,g4⟩:=Metric.isOpen_iff.mp ho z
     ⟨ok z hz,ii (by norm_num) hz,o6 z hz⟩
    exact⟨ε/2,j4 nK,(ii (ln nK)).trans g4⟩
   choose rz mn h4 using ob
   obtain⟨Tz,mD⟩:=(io (0:J) (17/16)).elim_finite_subcover
    (fun z:{z:J // z∈K17}=>ball z.1 (rz z)) (fun _=>iv)
    fun z hz=>mem_iUnion.mpr ⟨⟨z,hz⟩,jE (mn ⟨z,hz⟩)⟩
   let U:Set (J×E):=V' ∩ ⋂ z∈Tz,((closedBall z.1 (rz z))ᶜ ×ˢ Set.univ)∪(Set.univ×ˢWz z.1 z.2)
   have m5:IsOpen U:=hV'.inter (isOpen_biInter_finset fun z _ =>(isClosed_closedBall.isOpen_compl.prod jR).union
     (isOpen_univ.prod (os z.1 z.2)))
   let K17s:={z:J // z∈K17};let δ:Q:=Tz.toList.foldr (fun z:K17s=>fun acc=>min (g2 z.1 z.2) acc) c.δ
   have m0:0<δ:=by
    have : ∀ l:List K17s,0<l.foldr (fun z acc=>min (g2 z.1 z.2) acc) c.δ:=by
     intro l;induction l with
     | nil=>exact c.hδ
     | cons z l ih=>exact j5 (oh z.1 z.2) ih
    exact this _
   have mS:δ<=c.δ:=by
    have : ∀ l:List K17s,l.foldr (fun z acc=>min (g2 z.1 z.2) acc) c.δ<=c.δ:=by
     intro l;induction l with
     | nil=>exact le_rfl
     | cons _ l ih=>exact(iw _ _).trans ih
    exact this _
   have n6:∀ z∈Tz,δ<=g2 z.1 z.2:=by
    have : ∀(l:List K17s) z,z∈l ->
     l.foldr (fun u acc=>min (g2 u.1 u.2) acc) c.δ<=g2 z.1 z.2:=by
     intro l;induction l with
     | nil=>intro _ h;cases h
     | cons u l ih =>
       intro z hz;rcases List.mem_cons.mp hz with rfl | hm
       · exact i6 _ _
       · exact(iw _ _).trans (ih z hm)
    exact fun z hz=>this _ z (Finset.mem_toList.mpr hz)
   refine⟨δ,U,m0,mS,m5,jI,?_,?_⟩
   · intro z' d0
     refine⟨hgV' z' d0,mem_iInter₂.mpr fun z _ => ?_⟩
     by_cases hm:z'∈closedBall z.1 (rz z)
     · exact Or.inr ⟨mem_univ z',(h4 z hm).2.2⟩
     · exact Or.inl ⟨hm,mem_univ _⟩
   · intro t ht z' d0 i o hB c2 eF
     obtain⟨z,nJ,nz⟩:=mem_iUnion₂.mp (mD d0)
     have nS:z'∈closedBall z.1 (rz z):=iO nz;have oN:i∈Wz z.1 z.2:=(mem_iInter₂.mp c2.2 z nJ).resolve_left (fun h=>h.1 nS) |>.2;have oT:o∈Wz z.1 z.2:=(mem_iInter₂.mp eF.2 z nJ).resolve_left (fun h=>h.1 nS) |>.2
     exact mN z.1 z.2 t (ic (n6 z nJ) ht) z'
      (h4 z nS).1 i o hB oN oT
  let Kinv:Set J:={w | 16/17<=‖w‖/\w⁻¹∈closedBall e (2*r)};have a0:IsClosed Kinv :=bJ (by norm_num) jZ
  have eQ:∀ w∈Kinv∩K17,8/9<‖w‖/\‖w‖<9/8:=fun w ⟨⟨h1,_⟩,h2⟩=>by
   have h2':‖w‖<=17/16:=by simpa[K17] using h2
   exact⟨by linarith,by linarith⟩
  cases j
  · obtain⟨_,mB,mJ⟩:=N
    obtain⟨iI,U0,iN,eE,ml,cB,hL,h5⟩ :=h3 false V0 cE bp.1 (closedBall e (2*r)) ni mg l4
      (fun z=>T _) e8.continuous cs jZ
      (fun u hu=>iO (mB u hu))
      (fun z hz=>g5 z hz.1) (fun _=>g5)
    obtain⟨n0,UI,mA,mL,m7,c1,hM,h7⟩ :=h3 true VInf d3 bp.2 Kinv hVInf me hS
      (fun g=>T _) e7.continuous ch a0
      (fun w hw=>by
       have ⟨h1,my⟩:=mJ w hw
       refine⟨?_,iO h1⟩
       by_contra hZ;push Not at hZ
       have ct:w≠0:=fun h=>by rw[h,jP] at my;linarith
       have h1':‖w⁻¹-e‖<2*r:=by simpa[mem_ball,dist_eq_norm] using h1
       have h2':‖e‖<=1:=by simpa using P
       have hF:‖w⁻¹‖<17/16:=by
        calc
         ‖w⁻¹‖=‖(w⁻¹-e)+e‖:=by congr 1;ring
         _<=‖w⁻¹-e‖+‖e‖:=jM _ _
         _<17/16:=by linarith
       rw[jO] at hF
       have:=(inv_lt_iff_one_lt_mul₀ (norm_pos_iff.mpr ct)).mp hF;linarith)
      (fun w hw=>by
       obtain⟨mi,oq⟩:=eQ w hw
       have heq:d3 w=cE w⁻¹:=by
        change b0 (γ.gInf w)=b0 (γ.g0 w⁻¹)
        have h:=hK w⁻¹
         (by rw[jO,lt_inv_comm₀ (by norm_num) (by linarith)];norm_num;linarith)
         (by rw[jO,inv_lt_comm₀ (by linarith) (by norm_num)];norm_num;linarith)
        rw[inv_inv] at h;rw[h]
       rw[heq];exact g5 w⁻¹ hw.1.2) (fun h=>by cases h)
    exact⟨min iI n0,U0,UI,j5 iN mA,(i6 _ _).trans eE,ml,m7,cB,c1,hL,hM,fun t ht=>h5 t (ic (i6 _ _) ht),fun t ht=>h7 t (ic (iw _ _) ht)⟩
  · obtain⟨_,mB,mJ⟩:=N
    obtain⟨n0,UI,mA,mL,m7,c1,hM,h7⟩ :=h3 true VInf d3 bp.2 (closedBall e (2*r)) hVInf me hS
      (fun g=>T _) e7.continuous ch jZ
      (fun u hu=>iO (mB u hu))
      (fun g F=>g5 g F.1) (fun _=>g5)
    obtain⟨iI,U0,iN,eE,ml,cB,hL,h5⟩ :=h3 false V0 cE bp.1 Kinv ni mg l4
      (fun z=>T _) e8.continuous cs a0
      (fun w hw=>by
       have ⟨h1,my⟩:=mJ w hw
       refine⟨?_,iO h1⟩
       by_contra hZ;push Not at hZ
       have ct:w≠0:=fun h=>by rw[h,jP] at my;linarith
       have h1':‖w⁻¹-e‖<2*r:=by simpa[mem_ball,dist_eq_norm] using h1
       have h2':‖e‖<=1:=by simpa using P
       have hF:‖w⁻¹‖<17/16:=by
        calc
         ‖w⁻¹‖=‖(w⁻¹-e)+e‖:=by congr 1;ring
         _<=‖w⁻¹-e‖+‖e‖:=jM _ _
         _<17/16:=by linarith
       rw[jO] at hF
       have:=(inv_lt_iff_one_lt_mul₀ (norm_pos_iff.mpr ct)).mp hF;linarith)
      (fun w hw=>by
       obtain⟨mi,oq⟩:=eQ w hw
       have heq:cE w=d3 w⁻¹:=by
        change b0 (γ.g0 w)=b0 (γ.gInf w⁻¹);rw[hK w mi oq]
       rw[heq];exact g5 w⁻¹ hw.1.2) (fun h=>by cases h)
    exact⟨min iI n0,U0,UI,j5 iN mA,(i6 _ _).trans eE,ml,m7,cB,c1,hL,hM,fun t ht=>h5 t (ic (i6 _ _) ht),fun t ht=>h7 t (ic (iw _ _) ht)⟩
 have hT:∀ item∈Lall,∀{t:Fin k->J},t∈ball 0 item.2.2.1.δ ->let bt:=eB.symm (eB A+t)
  ∀(d f:aO (n+k) E)
   (hd:a5 n k π bt d) (H:a5 n k π bt f),
   (∀ z∈closedBall (0:J) (17/16),(z,d.g0 z)∈C item false/\(z,f.g0 z)∈C item false) ->
   (∀ g∈closedBall (0:J) (17/16),(g,d.gInf g)∈C item true/\(g,f.gInf g)∈C item true) ->
   ∃(d':aO (n+k) E) (e4:a5 n k π bt d'),(∀ z,d'.g0 z=gs item t 1 d.g0 f.g0 z) ∧
    (∀ g,d'.gInf g=cx item t 1 d.gInf f.gInf g) ∧
    (∀ z∈closedBall (0:J) (17/16),d.g0 z=f.g0 z->d'.g0 z=f.g0 z) ∧
    (∀ g∈closedBall (0:J) (17/16),d.gInf g=f.gInf g->d'.gInf g=f.gInf g) ∧
    (if item.1 then ∀ g∈ball item.2.1 item.2.2.2,d'.gInf g=f.gInf g
     else ∀ z∈ball item.2.1 item.2.2.2,d'.g0 z=f.g0 z) ∧
    ∀(Xt:Type) [iP Xt] [iY (fC n) Xt]
     [jJ (zC n) ∞ Xt] (inv:E->Xt)
     (S:∀ p:E,π p=bt->∃(W:Set E) (R:E->Xt),IsOpen W/\p∈W ∧
      ContMDiffOn (zC (n+k)) (zC n) ∞ R W ∧
      ∀ q∈W,π q=bt->inv q=R q)
     {η:∀ y:Xt,TangentSpace (zC n) y [⋀^Fin 2]→L[Q] Q},
     aV n η ->
     ab n η (a4 inv S d' e4.1 e4.2.1) =
      ab n η (a4 inv S d hd.1 hd.2.1):=by
  rintro ⟨j,e,c,r⟩ G t ht bt d f hd H hok0 hokI
  obtain⟨P,hr,eY,_⟩:=ev _ G
  obtain⟨e8,e7,cs,ch,mc,N⟩ :=d1 j e r P hr eY
  obtain⟨ns,n4⟩:=cN c
  set bp:=O j e r;let H0:Q×J->E:=fun p=>ad c t (p.1*bp.1 p.2) (d.g0 p.2) (f.g0 p.2);let HI:Q×J->E:=fun p=>ad c t (p.1*bp.2 p.2) (d.gInf p.2) (f.gInf p.2);let np:Set (Q×J):=Ioo (-(1/8:Q)) (1+1/8)×ˢball 0 (9/8)
  have hy:∀{τ mj:Q},τ∈Ioo (-(1/8:Q)) (1+1/8) ->
   0<=mj->mj<=1->τ*mj∈Ioo (-(1/8:Q)) (9/8):=fun{τ mj} hτ h0 h1=>by
   refine⟨?_,?_⟩
   · rcases le_total 0 τ with h | h
     · have : 0<=τ*mj:=jH h h0;linarith
     · nlinarith [hτ.1]
   · rcases le_total 0 τ with h | h
     · nlinarith [hτ.2]
     · have : τ*mj<=0:=mul_nonpos_of_nonpos_of_nonneg h h0;linarith
  have m:∀ u∈closedBall e (2*r),u∈closedBall (0:J) (17/16) :=fun u hu=>by
    have h1:‖u-e‖<=2*r:=by simpa[mem_closedBall,dist_eq_norm] using hu
    have h2:‖e‖<=1:=by simpa using P
    simp only[jK,iQ]
    calc
     ‖u‖=‖(u-e)+e‖:=by congr 1;ring
     _<=‖u-e‖+‖e‖:=jM _ _
     _<=17/16:=by linarith
  have mf:∀ z∈ball (0:J) (9/8),bp.1 z≠0 ->(d.g0 z∈c.φ.source/\‖(c.φ (d.g0 z)).1‖<1) ∧
   (f.g0 z∈c.φ.source/\‖(c.φ (f.g0 z)).1‖<1):=by
   intro z hz a2
   cases j
   · have hm:z∈closedBall e (2*r):=iO (N.2.1 z a2);have hk:=m z hm
     exact⟨(hok0 z hk).1 hm,(hok0 z hk).2 hm⟩
   · obtain⟨n1,mi⟩:=N.2.2 z a2
     have hm:=iO n1;have hk:=m z⁻¹ hm;have d0:‖z‖<9/8:=by simpa using hz
     rw[←hd.2.2 z mi d0,←H.2.2 z mi d0]
     exact⟨(hokI z⁻¹ hk).1 hm,(hokI z⁻¹ hk).2 hm⟩
  have l9:∀ g∈ball (0:J) (9/8),bp.2 g≠0 ->(d.gInf g∈c.φ.source/\‖(c.φ (d.gInf g)).1‖<1) ∧
   (f.gInf g∈c.φ.source/\‖(c.φ (f.gInf g)).1‖<1):=by
   intro g F a2
   cases j
   · obtain⟨n1,mi⟩:=N.2.2 g a2
     have hm:=iO n1;have hk:=m g⁻¹ hm;have hζ':‖g‖<9/8:=by simpa using F
     have mv:8/9<‖g⁻¹‖:=by
      rw[jO,lt_inv_comm₀ (by norm_num) (by linarith)];norm_num;linarith
     have mG:‖g⁻¹‖<9/8:=by
      rw[jO,inv_lt_comm₀ (by linarith) (by norm_num)];norm_num;linarith
     have nU:=hd.2.2 g⁻¹ mv mG;rw[inv_inv] at nU;have ou:=H.2.2 g⁻¹ mv mG;rw[inv_inv] at ou;rw[nU,ou];exact⟨(hok0 g⁻¹ hk).1 hm,(hok0 g⁻¹ hk).2 hm⟩
   · have hm:=iO (N.2.1 g a2);have hk:=m g hm
     exact⟨(hokI g hk).1 hm,(hokI g hk).2 hm⟩
  have m4:∀(χ:J->Q) (K M:J->E) (Kcl:Set J),ContDiff Q ∞ χ->(∀ z,0<=χ z/\χ z<=1) ->ContMDiffOn iR (zR (n+k)) ∞ K (ball 0 (9/8)) ->ContMDiffOn iR (zR (n+k)) ∞ M (ball 0 (9/8)) ->(∀ z∈ball (0:J) (9/8),π (K z)=bt) ->IsClosed Kcl->(∀ u,χ u≠0->u∈Kcl) ->(∀ z∈Kcl∩ball 0 (9/8),(K z∈c.φ.source/\‖(c.φ (K z)).1‖<1) ∧
    (M z∈c.φ.source/\‖(c.φ (M z)).1‖<1)) ->
   ContMDiffOn 𝓘(Q,Q×J) (zR (n+k)) ∞
    (fun p:Q×J=>ad c t (p.1*χ p.2) (K p.2) (M p.2)) np ∧
   (∀ p∈np,π (ad c t (p.1*χ p.2) (K p.2) (M p.2))=bt):=by
   intro χ K M Kcl oU hc hQ mt e5 o7 nw mr
   refine⟨?_,fun⟨τ,z⟩ ⟨hτ,hz⟩ => ?_⟩
   · rintro ⟨τ,z⟩ ⟨hτ,hz⟩
     by_cases nA:z∈Kcl
     · let Wsrc:Set E:={q | q∈c.φ.source/\‖(c.φ q).1‖<1}
       have d2:IsOpen Wsrc:=by
        rw[isOpen_iff_mem_nhds];rintro q ⟨hs,hn⟩
        filter_upwards[c.φ.open_source.mem_nhds hs,(c.φ.continuousAt hs).eventually
          ((isOpen_lt (continuous_norm.comp jy) ix).mem_nhds hn)]
         with q' h1 h2 using⟨h1,h2⟩
       let Uz:Set J:=(ball 0 (9/8)∩K ⁻¹' Wsrc) ∩
        (ball 0 (9/8)∩M ⁻¹' Wsrc)
       have oK:IsOpen Uz :=(hQ.continuousOn.isOpen_inter_preimage iv d2).inter
         (mt.continuousOn.isOpen_inter_preimage iv d2)
       have ot:z∈Uz:=⟨⟨hz,(mr z ⟨nA,hz⟩).1⟩,⟨hz,(mr z ⟨nA,hz⟩).2⟩⟩;let D:Set (Q×J):=Ioo (-(1/8:Q)) (1+1/8)×ˢUz;have hD:IsOpen D:=isOpen_Ioo.prod oK;have mF:ContDiff Q ∞ (fun p:Q×J=>p.1*χ p.2) :=contDiff_fst.mul (oU.comp jr)
       have oP:ContMDiffOn 𝓘(Q,Q×J) (zR n) ∞
        (fun p:Q×J=>(c.φ (K p.2)).1) D :=
        contDiff_fst.contMDiff.comp_contMDiffOn (ns.comp
         (hQ.comp contDiff_snd.contMDiff.contMDiffOn fun _ h=>h.2.1.1) fun _ h=>h.2.1.2.1)
       have pd:ContMDiffOn 𝓘(Q,Q×J) (zR n) ∞
        (fun p:Q×J=>(c.φ (M p.2)).1) D :=
        contDiff_fst.contMDiff.comp_contMDiffOn (ns.comp
         (mt.comp contDiff_snd.contMDiff.contMDiffOn fun _ h=>h.2.2.1) fun _ h=>h.2.2.2.1)
       have mq:ContMDiffOn 𝓘(Q,Q×J) 𝓘(Q,(fC n)×(fC k)) ∞
        (fun p:Q×J=>((1-p.1*χ p.2)•(c.φ (K p.2)).1 +(p.1*χ p.2)•(c.φ (M p.2)).1,t)) D :=
        ((((contMDiffOn_const (c:=(1:Q))).sub mF.contMDiff.contMDiffOn).smul oP).add
         (mF.contMDiff.contMDiffOn.smul pd)).prodMk_space contMDiffOn_const
       have nT:ContMDiffOn 𝓘(Q,Q×J) (zR (n+k)) ∞ _ D :=n4.comp mq fun p hp =>(v c ht (hy hp.1 (hc p.2).1 (hc p.2).2)
          hp.2.1.2.1 hp.2.2.2.1 hp.2.1.2.2 hp.2.2.2.2 (e5 p.2 hp.2.1.1)).1
       have heq:∀ p∈D,ad c t (p.1*χ p.2) (K p.2) (M p.2) =
        c.φ.symm ((1-p.1*χ p.2)•(c.φ (K p.2)).1 +(p.1*χ p.2)•(c.φ (M p.2)).1,t):=fun p hp =>
        (v c ht (hy hp.1 (hc p.2).1 (hc p.2).2)
         hp.2.1.2.1 hp.2.2.2.1 hp.2.1.2.2 hp.2.2.2.2 (e5 p.2 hp.2.1.1)).2.1
       exact((nT.congr heq).contMDiffAt (hD.mem_nhds ⟨hτ,ot⟩)).contMDiffWithinAt
     · let D:Set (Q×J) :=Ioo (-(1/8:Q)) (1+1/8)×ˢ(ball 0 (9/8)∩Kclᶜ);have hD:IsOpen D:=isOpen_Ioo.prod (isOpen_ball.inter o7.isOpen_compl)
       have nT:ContMDiffOn 𝓘(Q,Q×J) (zR (n+k)) ∞
        (fun p:Q×J=>K p.2) D :=
        hQ.comp contDiff_snd.contMDiff.contMDiffOn fun _ h=>h.2.1
       have heq:∀ p∈D,ad c t (p.1*χ p.2) (K p.2) (M p.2)=K p.2:=fun p hp=>by
        have h0:χ p.2=0:=by by_contra a2;exact hp.2.2 (nw p.2 a2)
        classical simp[ad,h0]
       exact((nT.congr heq).contMDiffAt (hD.mem_nhds ⟨hτ,hz,nA⟩)).contMDiffWithinAt
   · by_cases h0:χ z=0
     · classical simp[ad,h0,e5 z hz]
     · obtain⟨h1,h2⟩:=mr z ⟨nw z h0,hz⟩
       exact(v c ht (hy hτ (hc z).1 (hc z).2)
        h1.1 h2.1 h1.2 h2.2 (e5 z hz)).2.2
  let Kinv:Set J:={w | 16/17<=‖w‖/\w⁻¹∈closedBall e (2*r)};have a0:IsClosed Kinv :=bJ (by norm_num) jZ
  have hU:∃ K0 KI:Set J,IsClosed K0/\IsClosed KI ∧
   (∀ z,bp.1 z≠0->z∈K0)/\(∀ g,bp.2 g≠0->g∈KI) ∧
   (∀ z∈K0∩ball 0 (9/8),(d.g0 z∈c.φ.source/\‖(c.φ (d.g0 z)).1‖<1) ∧
    (f.g0 z∈c.φ.source/\‖(c.φ (f.g0 z)).1‖<1)) ∧
   (∀ g∈KI∩ball 0 (9/8),(d.gInf g∈c.φ.source/\‖(c.φ (d.gInf g)).1‖<1) ∧
    (f.gInf g∈c.φ.source/\‖(c.φ (f.gInf g)).1‖<1)):=by
   have hf:∀ w:J,8/9<‖w‖->w⁻¹∈ball e (2*r)->w∈Kinv:=fun w my h1=>by
    refine⟨?_,iO h1⟩
    by_contra hZ;push Not at hZ
    have h1':‖w⁻¹-e‖<2*r:=by simpa[mem_ball,dist_eq_norm] using h1
    have h2':‖e‖<=1:=by simpa using P
    have ct:w≠0:=fun h=>by rw[h,jP] at my;linarith
    have hF:‖w⁻¹‖<17/16:=by
     calc
      ‖w⁻¹‖=‖(w⁻¹-e)+e‖:=by congr 1;ring
      _<=‖w⁻¹-e‖+‖e‖:=jM _ _
      _<17/16:=by linarith
    rw[jO] at hF
    have:=(inv_lt_iff_one_lt_mul₀ (norm_pos_iff.mpr ct)).mp hF;linarith
   cases j
   · refine⟨closedBall e (2*r),Kinv,jZ,a0,fun z hz=>iO (N.2.1 z hz),fun g F=>hf g (N.2.2 g F).2 (N.2.2 g F).1,fun z ⟨hm,_⟩=>⟨(hok0 z (m z hm)).1 hm,(hok0 z (m z hm)).2 hm⟩,fun g ⟨⟨nM,hm⟩,F⟩ => ?_⟩
     have hζ':‖g‖<9/8:=by simpa using F
     have mv:8/9<‖g⁻¹‖:=by
      rw[jO,lt_inv_comm₀ (by norm_num) (by linarith)];norm_num;linarith
     have mG:‖g⁻¹‖<9/8:=by
      rw[jO,inv_lt_comm₀ (by linarith) (by norm_num)];norm_num;linarith
     have e1:=hd.2.2 g⁻¹ mv mG;rw[inv_inv] at e1;have e2:=H.2.2 g⁻¹ mv mG;rw[inv_inv] at e2;rw[e1,e2];exact⟨(hok0 g⁻¹ (m g⁻¹ hm)).1 hm,(hok0 g⁻¹ (m g⁻¹ hm)).2 hm⟩
   · refine⟨Kinv,closedBall e (2*r),a0,jZ,fun z hz=>hf z (N.2.2 z hz).2 (N.2.2 z hz).1,fun g F=>iO (N.2.1 g F),fun z ⟨⟨nM,hm⟩,hz⟩ => ?_,fun g ⟨hm,_⟩=>⟨(hokI g (m g hm)).1 hm,(hokI g (m g hm)).2 hm⟩⟩
     have d0:‖z‖<9/8:=by simpa using hz
     rw[←hd.2.2 z (by linarith) d0,←H.2.2 z (by linarith) d0]
     exact⟨(hokI z⁻¹ (m z⁻¹ hm)).1 hm,(hokI z⁻¹ (m z⁻¹ hm)).2 hm⟩
  obtain⟨K0,KI,oV,pc,ov,oE,mX,nc⟩:=hU
  obtain⟨md,l8⟩:=m4 bp.1 d.g0 f.g0 K0 e8 cs d.gx f.gx
   hd.1 oV ov mX
  obtain⟨mb,l6⟩:=m4 bp.2 d.gInf f.gInf KI e7 ch d.gl f.gl
   hd.2.1 pc oE nc
  have hj:∀ τ:Q,∀ z:J,8/9<‖z‖->‖z‖<9/8->HI (τ,z⁻¹)=H0 (τ,z):=by
   intro τ z h1 h2;have oL:z≠0:=fun h=>by simp[h] at h1;linarith
   simp only[HI,H0,mc z oL,hd.2.2 z h1 h2,H.2.2 z h1 h2]
  have e6:(1:Q)∈Ioo (-(1/8:Q)) (1+1/8):=by constructor<;>norm_num
  have oG:(0:Q)∈Ioo (-(1/8:Q)) (1+1/8):=by constructor<;>norm_num
  let d':aO (n+k) E :={
    g0:=fun z=>H0 (1,z)
    gInf:=fun g=>HI (1,g)
    gx:=md.comp (contDiff_const.prodMk jS).contMDiff.contMDiffOn
     fun z hz=>⟨e6,hz⟩
    gl:=mb.comp (contDiff_const.prodMk jS).contMDiff.contMDiffOn
     fun g F=>⟨e6,F⟩
    glue:=fun z hz=>hj 1 z (by linarith) (by linarith)}
  have e4:a5 n k π bt d' :=⟨fun z hz=>l8 (1,z) ⟨e6,hz⟩,fun g F=>l6 (1,g) ⟨e6,F⟩,fun z h1 h2=>hj 1 z h1 h2⟩
  have mK:∀ s:Q,s∈Ioo (-(1/8:Q)) (9/8)->∀ q:E,
   π q=bt->(s≠0->q∈c.φ.source/\‖(c.φ q).1‖<1)->ad c t s q q=q:=by
   intro s hs q nr o5
   by_cases mE:s=0
   · classical simp[ad,mE]
   · obtain⟨h1,h2⟩:=o5 mE
     rw[(v c ht hs h1 h1 h2 h2 nr).2.1,←add_smul,kr,ju];have G:=c.φ.map_source h1
     have mm:(c.φ q).2=t:=j3 (b2
      (c.gr _ (c.target_eq▸G).2) (c.gr _ ht)
      (by rw[←c.proj _ G,c.φ.left_inv h1,nr]))
     rw[←mm,c.φ.left_inv h1]
  refine⟨d',e4,fun _=>rfl,fun _=>rfl,?_,?_,?_,?_⟩
  · intro z hz heq;have hi:z∈ball (0:J) (9/8):=ii (by norm_num) hz
    change ad c t (1*bp.1 z) (d.g0 z) (f.g0 z)=f.g0 z;rw[jm,heq]
    exact mK (bp.1 z) ⟨by linarith [(cs z).1],by linarith [(cs z).2]⟩ _
     (H.1 z hi) fun a2=>(mf z hi a2).2
  · intro g F heq;have g8:g∈ball (0:J) (9/8):=ii (by norm_num) F
    change ad c t (1*bp.2 g) (d.gInf g) (f.gInf g)=f.gInf g;rw[jm,heq]
    exact mK (bp.2 g) ⟨by linarith [(ch g).1],by linarith [(ch g).2]⟩ _
     (H.2.1 g g8) fun a2=>(l9 g g8 a2).2
  · cases j
    · intro z hz;have ms:bp.1 z=1:=N.1 z hz
      have hi:z∈ball (0:J) (9/8):=ii (by norm_num)
       (m z (iO (ic (by linarith) hz)))
      obtain⟨h1,h2⟩:=mf z hi (by simp[ms])
      change ad c t (1*bp.1 z) (d.g0 z) (f.g0 z)=f.g0 z
      rw[jm,ms,(v c ht (by constructor<;>norm_num)
       h1.1 h2.1 h1.2 h2.2 (hd.1 z hi)).2.1]
      simp only[k7,kl,ju,lF];have G:=c.φ.map_source h2.1
      have mm:(c.φ (f.g0 z)).2=t:=j3 (b2
       (c.gr _ (c.target_eq▸G).2) (c.gr _ ht)
       (by rw[←c.proj _ G,c.φ.left_inv h2.1,H.1 z hi]))
      rw[←mm,c.φ.left_inv h2.1]
    · intro g F;have ms:bp.2 g=1:=N.1 g F
      have g8:g∈ball (0:J) (9/8):=ii (by norm_num)
       (m g (iO (ic (by linarith) F)))
      obtain⟨h1,h2⟩:=l9 g g8 (by simp[ms])
      change ad c t (1*bp.2 g) (d.gInf g) (f.gInf g)=f.gInf g
      rw[jm,ms,(v c ht (by constructor<;>norm_num)
       h1.1 h2.1 h1.2 h2.2 (hd.2.1 g g8)).2.1]
      simp only[k7,kl,ju,lF];have G:=c.φ.map_source h2.1
      have mm:(c.φ (f.gInf g)).2=t:=j3 (b2
       (c.gr _ (c.target_eq▸G).2) (c.gr _ ht)
       (by rw[←c.proj _ G,c.φ.left_inv h2.1,H.2.1 g g8]))
      rw[←mm,c.φ.left_inv h2.1]
  · intro Xt _ _ _ inv S η mh
    exact cO mh (a4 inv S d hd.1 hd.2.1)
     (a4 inv S d' e4.1 e4.2.1) (by norm_num:(0:Q)<1/8)
     (ar S (isOpen_Ioo.prod iv) md l8)
     (ar S (isOpen_Ioo.prod iv) mb l6)
     (fun s _ z hz=>iZ inv (hj s z (by linarith) (by linarith)))
     ⟨fun z _=>by classical simp[ad,a4],
      fun g _=>by classical simp[ad,a4]⟩
     ⟨fun _ _=>rfl,fun _ _=>rfl⟩
 have mP:∀ l:List (Bool×J×ac n k π eB A×Q),(∀ item∈l,item∈Lall) ->∃(δ:Q) (eK Y:Set (J×E)),0<δ/\IsOpen eK/\IsOpen Y ∧
   (∀ z∈ball (0:J) (9/8),(z,cE z)∈eK) ∧
   (∀ g∈ball (0:J) (9/8),(g,d3 g)∈Y) ∧
   ∀ t∈ball (0:Fin k->J) δ,let bt:=eB.symm (eB A+t)
    ∀(d f:aO (n+k) E)
     (hd:a5 n k π bt d) (H:a5 n k π bt f),
     (∀ z∈closedBall (0:J) (17/16),(z,d.g0 z)∈eK/\(z,f.g0 z)∈eK) ->
     (∀ g∈closedBall (0:J) (17/16),(g,d.gInf g)∈Y/\(g,f.gInf g)∈Y) ->
     ∃(d':aO (n+k) E) (e4:a5 n k π bt d'),(∀ z∈closedBall (0:J) (17/16),d.g0 z=f.g0 z->d'.g0 z=f.g0 z) ∧
      (∀ g∈closedBall (0:J) (17/16),d.gInf g=f.gInf g->d'.gInf g=f.gInf g) ∧
      (∀ item∈l,if item.1 then ∀ g∈ball item.2.1 item.2.2.2,d'.gInf g=f.gInf g
       else ∀ z∈ball item.2.1 item.2.2.2,d'.g0 z=f.g0 z) ∧
      ∀(Xt:Type) [iP Xt] [iY (fC n) Xt]
       [jJ (zC n) ∞ Xt] (inv:E->Xt)
       (S:∀ p:E,π p=bt->∃(W:Set E) (R:E->Xt),IsOpen W/\p∈W ∧
        ContMDiffOn (zC (n+k)) (zC n) ∞ R W ∧
        ∀ q∈W,π q=bt->inv q=R q)
       {η:∀ y:Xt,TangentSpace (zC n) y [⋀^Fin 2]→L[Q] Q},
       aV n η ->
       ab n η (a4 inv S d' e4.1 e4.2.1) =
        ab n η (a4 inv S d hd.1 hd.2.1):=by
  intro l;induction l with
  | nil =>
    intro _
    exact⟨1,Set.univ,Set.univ,i9,jR,jR,fun _ _=>trivial,fun _ _=>trivial,fun _ _ d _ hd _ _ _ =>⟨d,hd,fun _ _ h=>h,fun _ _ h=>h,fun _ h=>False.elim (List.not_mem_nil h),fun _ _ _ _ _ _ _ _=>rfl⟩⟩
  | cons item l ih =>
    intro hl;have hP:item∈Lall:=hl item (List.mem_cons_self ..)
    obtain⟨nZ,V0,VI,og,ni,oM,mg,me,nh⟩ :=ih fun it nO=>hl it (List.mem_cons_of_mem item nO)
    obtain⟨nV,U0,UI,oc,m8,ml,m7,cB,c1,hL,hM,h5,h7⟩ :=hN item hP V0 VI ni oM mg me
    refine⟨min nV nZ,U0,UI,j5 oc og,ml,m7,hL,hM,fun t ht d f hd H h0 hI => ?_⟩
    have nC:t∈ball 0 nV:=ic (i6 _ _) ht;have oY:t∈ball 0 nZ:=ic (iw _ _) ht
    obtain⟨dm,oI,nX,oD,oO,oR,e9,n8⟩ :=hT item hP (ic m8 nC) d f hd H
      (fun z hz=>⟨(cB (h0 z hz).1).2,(cB (h0 z hz).2).2⟩)
      (fun g F=>⟨(c1 (hI g F).1).2,(c1 (hI g F).2).2⟩)
    have mZ:∀ z∈closedBall (0:J) (17/16),
     (z,dm.g0 z)∈V0/\(z,f.g0 z)∈V0:=fun z hz=>by
     refine⟨?_,(cB (h0 z hz).2).1⟩
     rw[nX z];dsimp only[gs];rw[jm];exact h5 t nC z hz (d.g0 z) (f.g0 z)
      (hd.1 z (ii (by norm_num) hz)) (h0 z hz).1 (h0 z hz).2
    have mT:∀ g∈closedBall (0:J) (17/16),
     (g,dm.gInf g)∈VI/\(g,f.gInf g)∈VI:=fun g F=>by
     refine⟨?_,(c1 (hI g F).2).1⟩
     rw[oD g];dsimp only[cx];rw[jm];exact h7 t nC g F (d.gInf g) (f.gInf g)
      (hd.2.1 g (ii (by norm_num) F)) (hI g F).1 (hI g F).2
    obtain⟨d',e4,nn,nt,nH,nQ⟩:=nh t oY dm f oI H mZ mT
    refine⟨d',e4,fun z hz h=>nn z hz (oO z hz h),fun g F h=>nt g F (oR g F h),fun it nO => ?_,fun Xt _ _ _ inv S η mh=>(nQ Xt inv S mh).trans (n8 Xt inv S mh)⟩
    rcases List.mem_cons.mp nO with heq_it | G
    · have mO:it=item:=heq_it;rw[mO]
      obtain⟨P,_,eY,_⟩:=ev item hP
      have g4:ball item.2.1 item.2.2.2⊆closedBall 0 (17/16):=fun u hu=>by
       have h1:‖u-item.2.1‖< item.2.2.2:=by simpa[mem_ball,dist_eq_norm] using hu
       have h2:‖item.2.1‖<=1:=by simpa using P
       simp only[jK,iQ]
       calc
        ‖u‖=‖(u-item.2.1)+item.2.1‖:=by congr 1;ring
        _<=‖u-item.2.1‖+‖item.2.1‖:=jM _ _
        _<=17/16:=by linarith
      cases hside_eq:item.1
      · simp only[hside_eq] at e9 ⊢;exact fun z hz=>nn z (g4 hz) (e9 z hz)
      · simp only[hside_eq] at e9 ⊢;exact fun g F=>nt g (g4 F) (e9 g F)
    · exact nH it G
 obtain⟨mY,eK,Y,nY,oa,oC,n3,nF,oy⟩:=mP Lall fun _ h=>h
 refine⟨mY,eK,Y,nY,oa,oC,n3,nF,fun t ht gI f hq H h0 hI Xt _ _ _ inv S η mh => ?_⟩
 have : jJ (zR n) ∞ Xt:=aH n Xt
 obtain⟨d',e4,_,_,e9,m3⟩:=oy t ht gI f hq H h0 hI
 rw[←m3 Xt inv S mh]
 have oo:∀ z∈closedBall (0:J) 1,d'.g0 z=f.g0 z:=fun z hz=>by
  obtain⟨e,nb,nz⟩:=mem_iUnion₂.mp (mo hz)
  have G:(false,e.1,cP false e.1,rP false e.1)∈Lall :=List.mem_append_left _ (List.mem_map.mpr
    ⟨e,Finset.mem_toList.mpr (nb),rfl⟩)
  exact e9 _ G z nz
 have o3:∀ g∈closedBall (0:J) 1,d'.gInf g=f.gInf g:=fun g F=>by
  obtain⟨hv,mu,o8⟩:=mem_iUnion₂.mp (mw F)
  have G:(true,hv.1,cP true hv.1,rP true hv.1)∈Lall :=List.mem_append_right _ (List.mem_map.mpr
    ⟨hv,Finset.mem_toList.mpr (mu),rfl⟩)
  exact e9 _ G g o8
 have g3:∀(K M:J->Xt),(∀ z∈ball (0:J) 1,K z=M z) ->bA n η K 1=bA n η M 1:=fun K M heq =>setIntegral_congr_fun (aE 0 1) fun p (hp:‖aC p-0‖<1)=>by
   have hz:aC p∈ball (0:J) 1:=by simpa[mem_ball,dist_zero_right] using hp
   have m1:K =ᶠ[𝓝 (aC p)] M:=iT (isOpen_ball.mem_nhds hz) heq;simp only[aF];rw[m1.mfderiv_eq]
   have oZ:∀(x1 x2:Xt) (a1 b1:Fin n->J),x1=x2->(η x1) ![a1,b1]=(η x2) ![a1,b1]:=by
    rintro x _ a b rfl;rfl
   exact oZ _ _ _ _ (heq _ hz)
 exact congrArg₂ (· + ·)
  (g3 _ _ fun z hz=>iZ inv (oo z (iO hz)))
  (g3 _ _ fun g F=>iZ inv (o3 g (iO F)))
end FiberProjectionAndLift
section KodairaStability
lemma ck{α:Type*} (S:Finset α) {b:Q} (hb:0<b) {f:α->Q}
 (hf:∀ a∈S,0<f a):0<S.fold min b f:=by
 classical
 induction S using jk with
 | empty=>simpa using hb
 | @insert a s _ ih =>
   simp only[kD]
   exact j5 (hf a (Finset.mem_insert_self a s))
    (ih fun x hx=>hf x (Finset.mem_insert_of_mem hx))
lemma cy{α:Type*} (S:Finset α) (b:Q) (f:α->Q) :
 S.fold min b f<=b:=by
 classical
 induction S using jk with
 | empty=>simp
 | @insert a s _ ih=>simp only[kD];exact(iw _ _).trans ih
lemma b4{α:Type*} (S:Finset α) (b:Q) (f:α->Q) {a:α}
 (ha:a∈S):S.fold min b f<=f a:=by
 classical
 induction S using jk with
 | empty=>exact absurd ha (Finset.notMem_empty a)
 | @insert c s _ ih =>
   simp only[kD];rcases Finset.mem_insert.mp ha with rfl | hm
   · exact i6 _ _
   · exact(iw _ _).trans (ih hm)
lemma cU{α:Type*} (S:Finset α) (b:Q) (f:α->Q) :
 b<=S.fold max b f:=by
 classical
 induction S using jk with
 | empty=>simp
 | @insert a s _ ih=>simp only[kD];exact ih.trans (i5 _ _)
lemma cb{α:Type*} (S:Finset α) (b:Q) (f:α->Q) {a:α}
 (ha:a∈S):f a<=S.fold max b f:=by
 classical
 induction S using jk with
 | empty=>exact absurd ha (Finset.notMem_empty a)
 | @insert c s _ ih =>
   simp only[kD];rcases Finset.mem_insert.mp ha with rfl | hm
   · exact i7 _ _
   · exact(ih hm).trans (i5 _ _)
lemma fQ{α:Type*} (S:Finset α) {b c:Q} (hb:b<=c) {f:α->Q}
 (hf:∀ a∈S,f a<=c):S.fold max b f<=c:=by
 classical
 induction S using jk with
 | empty=>simpa using hb
 | @insert a s _ ih =>
   simp only[kD]
   exact ll (hf a (Finset.mem_insert_self a s))
    (ih fun x hx=>hf x (Finset.mem_insert_of_mem hx))
lemma cL{K:Set J} (d:IsCompact K) {r:J->Q}
 (hr:∀ z,0<r z):∃ S:Finset J,(∀ s∈S,s∈K) ∧
  ∀ z∈K,∃ s∈S,z∈ball s (r s):=by
 classical
 obtain⟨Sf,b⟩:=d.elim_finite_subcover
  (fun z:{z:J // z∈K}=>ball z.1 (r z.1)) (fun _=>iv)
  fun z hz=>mem_iUnion.mpr ⟨⟨z,hz⟩,jE (hr z)⟩
 refine⟨Sf.image Subtype.val,?_,?_⟩
 · intro s hs;obtain⟨a,_,rfl⟩:=Finset.mem_image.mp hs;exact a.2
 · intro z hz;obtain⟨a,ha,c⟩:=mem_iUnion₂.mp (b hz)
   exact⟨a.1,Finset.mem_image_of_mem Subtype.val ha,c⟩
abbrev V3:=J×(fC 2)
def dx(R:Q) (h:J->J) (a:J):J := -a^3*cQ R h a
lemma fJ(R:Q) (h:J->J) {z:J} (hz:z≠0) :
 dx R h z⁻¹ = -(z^2)⁻¹*aq 0 R h z:=by
 simp only[dx,ez R h hz];field_simp [hz]
lemma fN{R M:Q} (d:1<=R) (e:0<=M) {h:J->J}
 (b:∀ w∈ball 0 R,‖h w‖<=M) {a:J} (c:‖a‖<=1) :
 ‖dx R h a‖<=6*R^2*M:=by
 simp only[dx,neg_mul,kU,jL,k0];have h1:‖a‖^3<=1:=pow_le_one₀ (iV a) c
 calc
  ‖a‖^3*‖cQ R h a‖<=1*(6*R^2*M) :=mul_le_mul h1 (ec d e b a) (iV _) ik
  _=6*R^2*M:=jm _
lemma ea{R:Q} (l:2<=R) {h:J->J}
 (f:ContDiff Q 1 h) (g:∀ w:J,w∉ball 0 (R-1)->h w=0) (a:J) :
 ∃ L:J →L[Q] J,HasFDerivAt (dx R h) L a ∧
  L 1+I*L I =
   if a=0 then 0 else 2*(a^2*((iz J a)^2)⁻¹*h a⁻¹):=by
 obtain⟨b,c,e⟩:=dX l f g a
 have hp:HasFDerivAt (fun w:J => -w^3)
  ((fderiv J (fun w:J => -w^3) a).restrictScalars Q) a :=
  ((differentiableAt_id.pow 3).neg.hasFDerivAt).restrictScalars Q
 have i:=hp.mul c
 refine⟨_,i,?_⟩
 have k:fderiv J (fun w:J => -w^3) a I=I*fderiv J (fun w:J => -w^3) a 1:=by
  simp[smul_eq_mul]
 have d:(fderiv J (fun w:J => -w^3) a 1)*cQ R h a+(-a^3)*b 1 +I*((fderiv J (fun w:J => -w^3) a I)*cQ R h a+(-a^3)*b I) =
  (-a^3)*(b 1+I*b I):=by
  rw[k];have j:I*I = -1:=Complex.I_mul_I
  linear_combination (fderiv J (fun w:J => -w^3) a 1*cQ R h a)*j
 change(-a^3)*b 1+cQ R h a*fderiv J (fun w:J => -w^3) a 1 +I*((-a^3)*b I+cQ R h a*fderiv J (fun w:J => -w^3) a I)=_
 have hcalc':(-a^3)*b 1+cQ R h a*fderiv J (fun w:J => -w^3) a 1 +I*((-a^3)*b I+cQ R h a*fderiv J (fun w:J => -w^3) a I) =
  (-a^3)*(b 1+I*b I):=by rw[←d];ring
 rw[hcalc',e]
 split_ifs with h0
 · simp[h0]
 · have : -a^3*(-a⁻¹)=a^2:=by field_simp [h0]
   linear_combination 2*((iz J a)^2)⁻¹*h a⁻¹*this
def bk(L:J →L[Q] V3):V3:=(2:J)⁻¹•(L 1+I•L I)
def ay(L:J →L[Q] Q):J :=(2:J)⁻¹*((L 1:J)+I*(L I:J))
lemma fv(b a:J →L[Q] V3):bk (b+a)=bk b+bk a:=by
 simp only[bk,add_apply,kg];abel
lemma f0(b a:J →L[Q] V3):bk (b-a)=bk b-bk a:=by
 simp only[bk,sub_apply,kg,kf];abel
lemma fy(L:J →L[Q] V3):bk (-L) = -bk L:=by
 simp only[bk,neg_apply,kg,lz];abel
lemma fz{b:Type*} (s:Finset b) (L:b->J →L[Q] V3) :
 bk (∑ i∈s,L i)=∑ i∈s,bk (L i):=by
 classical
 induction s using jk with
 | empty=>simp[bk]
 | @insert a s ha ih=>rw[kC ha,fv,ih,kC ha]
lemma fx{b:Type*} (s:Finset b) (L:b->J →L[Q] Q) :
 ay (∑ i∈s,L i)=∑ i∈s,ay (L i):=by
 classical
 induction s using jk with
 | empty=>simp[ay]
 | @insert a s ha ih =>
   rw[kC ha,kC ha,←ih];simp only[ay,add_apply,ofReal_add];ring
lemma cw{f:J->V3} {z:J} {L:J →L[Q] V3}
 (hf:HasFDerivAt f L z) (h0:bk L=0):ij J f z:=by
 have a:L 1+I•L I=0:=by
  have:=iZ ((2:J) • ·) h0
  simpa[bk,smul_smul] using this
 have h1:ij J (fun w=>(f w).1) z :=bg
   ((ContinuousLinearMap.fst Q J (fC 2)).hasFDerivAt.comp z hf)
   (by simpa using iZ Prod.fst a)
 have h2:ij J (fun w=>(f w).2) z :=differentiableAt_pi.mpr fun i =>bg
    (((ContinuousLinearMap.proj (R:=Q) i).comp
     (ContinuousLinearMap.snd Q J (fC 2))).hasFDerivAt.comp z hf)
    (by simpa using iZ (fun q:V3=>q.2 i) a)
 exact h1.prodMk h2
lemma dV{f:J->V3} {z:J} (hf:ij J f z) :
 ∃ L:J →L[Q] V3,HasFDerivAt f L z/\bk L=0:=by
 refine⟨(fderiv J f z).restrictScalars Q,hf.hasFDerivAt.restrictScalars Q,?_⟩
 have a:fderiv J f z I=I•fderiv J f z 1:=by
  simp
 simp only[bk,kX,a,kB,Complex.I_mul_I,neg_one_smul,add_neg_cancel,ku]
lemma fU{T:J->V3 →L[J] V3} {f:J->V3} {z:J}
 {Lf:J →L[Q] V3} (i:ij J T z) (hf:HasFDerivAt f Lf z) :
 ∃ L:J →L[Q] V3,HasFDerivAt (fun w=>T w (f w)) L z/\bk L=T z (bk Lf):=by
 let B:(V3 →L[J] V3) →L[Q] V3 →L[Q] V3 :=kF
   {
    toFun:=fun A=>A.restrictScalars Q
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl} 1 fun A=>by
   rw[jm];exact i3 _ (iV A) fun v=>A.le_opNorm v
 have h:IsBoundedBilinearMap Q (fun p:(V3 →L[J] V3)×V3=>p.1 p.2) :=B.isBoundedBilinearMap;have e:HasFDerivAt T ((fderiv J T z).restrictScalars Q) z :=i.hasFDerivAt.restrictScalars Q;have c:=(h.hasFDerivAt (T z,f z)).comp z (e.prodMk hf)
 refine⟨_,c,?_⟩
 have g:fderiv J T z I=I•fderiv J T z 1:=by
  simp
 have b:∀ w:J,((h.deriv (T z,f z)).comp (((fderiv J T z).restrictScalars Q).prod Lf)) w =
  T z (Lf w)+(fderiv J T z w) (f z):=fun _=>rfl
 unfold bk
 rw[b 1,b I,g,smul_apply,kg (I:J),show I•(T z) (Lf I)=T z (I•Lf I) from((T z).map_smul I (Lf I)).symm]
 have a:(fderiv J T z 1) (f z)+I•(I•(fderiv J T z 1) (f z))=0:=by
  rw[kB,Complex.I_mul_I,neg_one_smul,add_neg_cancel]
 have d:T z (Lf 1)+(fderiv J T z 1) (f z) +
  (T z (I•Lf I)+I•(I•(fderiv J T z 1) (f z)))=T z (Lf 1+I•Lf I):=by
  have h0:=iZ (T z (Lf 1+I•Lf I) + ·) a;rw[kq] at h0
  calc
   T z (Lf 1)+(fderiv J T z 1) (f z)+(T z (I•Lf I)+I•(I•(fderiv J T z 1) (f z)))
   = T z (Lf 1+I•Lf I)+((fderiv J T z 1) (f z)+I•(I•(fderiv J T z 1) (f z))):=by rw[lM];abel
   _=T z (Lf 1+I•Lf I):=h0
 change(2:J)⁻¹•(T z (Lf 1)+(fderiv J T z 1) (f z) +(T z (I•Lf I)+I•(I•(fderiv J T z 1) (f z))))=_
 rw[d,lG]
lemma dK{b:J->Q} {f:J->V3} {z:J}
 {c:J →L[Q] Q} {Lf:J →L[Q] V3} (e:HasFDerivAt b c z) (hf:HasFDerivAt f Lf z) :
 ∃ L:J →L[Q] V3,HasFDerivAt (fun w=>(b w:J)•f w) L z ∧
  bk L=ay c•f z+(b z:J)•bk Lf:=by
 have a:=e.smul hf;have d:(fun w=>(b w:J)•f w)=fun w=>b w•f w :=funext fun w=>by ext<;>simp[Complex.real_smul]
 rw[d]
 refine⟨_,a,?_⟩
 simp only[bk,ay,add_apply,ContinuousLinearMap.smulRight_apply,smul_apply,kg];ext
 · simp[Complex.real_smul];ring
 · simp[Complex.real_smul];ring
lemma dQ{f:J->V3} {z:J} (hz:z≠0) {Lf:J →L[Q] V3}
 (hf:HasFDerivAt f Lf z⁻¹) :
 ∃ L:J →L[Q] V3,HasFDerivAt (fun w=>f w⁻¹) L z ∧
  bk L=(-((iz J z)^2)⁻¹)•bk Lf:=by
 have k:HasDerivAt (fun w:J=>w⁻¹) (-(z^2)⁻¹) z:=by
  simpa using kL hz
 refine⟨_,hf.comp z (k.hasFDerivAt.restrictScalars Q),?_⟩
 let c:J := -(z^2)⁻¹;have l:∀ w:J,Lf ((ContinuousLinearMap.id J J).smulRight c w)=Lf (c*w) :=fun w=>by simp[mul_comm]
 have g:∀ u:J,Lf u=u.re•Lf 1+u.im•Lf I:=fun u=>by
  conv_lhs=>rw[←j1 u]
  have h1:((u.re:J)+(u.im:J)*I)=u.re•(1:J)+u.im•I:=by
   simp[Complex.real_smul]
  rw[h1,lM,lG,lG]
 have i:Lf c+I•Lf (c*I)=(iz J c)•(Lf 1+I•Lf I):=by
  rw[g c,g (c*I)];have q:(c*I).re = -c.im:=by simp
  have n:(c*I).im=c.re:=by simp
  have h:iz J c=(c.re:J)-(c.im:J)*I:=by
   apply lB<;>simp
  rw[q,n,h]
  have e:∀ a b:V3,(c.re:J)•a+(c.im:J)•b+I•((-(c.im:J))•a+(c.re:J)•b) =
   (iz J c)•(a+I•b):=fun a b=>by
   have m:(c.re:J)-(c.im:J)*I=iz J c:=by apply lB<;>simp
   have o:(c.im:J)+(c.re:J)*I=(iz J c)*I:=by apply lB<;>simp
   calc
    (c.re:J)•a+(c.im:J)•b+I•((-(c.im:J))•a+(c.re:J)•b)
    = ((c.re:J)-(c.im:J)*I)•a+((c.im:J)+(c.re:J)*I)•b:=by
       simp only[kg,add_smul,neg_smul,lz,kB,jp I,sub_eq_add_neg];abel
    _=(iz J c)•(a+I•b):=by rw[m,o,kg,kB]
  have j:=e (Lf 1) (Lf I);have p:iz J c=(c.re:J)-(c.im:J)*I:=by apply lB<;>simp
  have s:∀(r:Q) (v:V3),(r:J)•v=r•v:=fun r v =>kH Complex.real_smul (funext fun _=>Complex.real_smul);rw[p] at j;simpa only[s,neg_smul] using j
 have d:iz J c = -((iz J z)^2)⁻¹:=by
  simp[c]
 simp only[bk,jQ,kX]
 change(2:J)⁻¹•(Lf ((1:J)•c)+I•Lf (I•c))=_
 simp only[smul_eq_mul,jm,show I*c=c*I from jp _ _,i,d];rw[smul_comm]
def aD(a b:Bool) (z:J):J:=if a=b then z else z⁻¹
def aJ(a b:Bool) (z:J) (v:V3):V3 :=if a=b then v else(-(z^2)⁻¹*v.1,z•v.2)
def an(a b:Bool) (z:J) (v:V3):V3 :=if a=b then v else(-((iz J z)^2))•(-(z^2)⁻¹*v.1,z•v.2)
lemma cJ(s:Bool) (z:J):aD s s z=z:=by simp[aD]
lemma cS(s:Bool) (z:J) (v:V3):aJ s s z v=v:=by simp[aJ]
lemma bm(s:Bool) (z:J) (v:V3):an s s z v=v:=by simp[an]
lemma cA(a b:Bool) {z:J} (hz:a≠b->z≠0) (h:a≠b) :
 aD a b z≠0:=by
 simp[aD,h,hz h]
lemma a6(b c a:Bool) (z:J) :
 aD c a (aD b c z)=aD b a z:=by
 cases b<;>cases c<;>cases a<;>simp[aD]
lemma cz(a b:Bool) (z:J) (u v:V3) :
 aJ a b z (u+v)=aJ a b z u+aJ a b z v:=by
 unfold aJ;split_ifs
 · rfl
 · ext<;>simp[mul_add]
lemma bw(a b:Bool) (z:J) (u v:V3) :
 aJ a b z (u-v)=aJ a b z u-aJ a b z v:=by
 unfold aJ;split_ifs
 · rfl
 · ext<;>simp[mul_sub]
lemma f4(a b:Bool) (z:J) (u:V3) :
 aJ a b z (-u) = -aJ a b z u:=by
 unfold aJ;split_ifs<;>(ext<;>simp)
lemma da(a b:Bool) (z c:J) (u:V3) :
 aJ a b z (c•u)=c•aJ a b z u:=by
 unfold aJ;split_ifs
 · rfl
 · ext
   · dsimp;ring
   · dsimp;simp[mul_left_comm]
lemma eR(a b:Bool) (z:J):aJ a b z 0=0:=by
 unfold aJ;split_ifs<;>simp
lemma fP{d:Type*} (b c:Bool) (z:J) (S:Finset d) (f:d->V3) :
 aJ b c z (∑ i∈S,f i)=∑ i∈S,aJ b c z (f i):=by
 classical
 induction S using jk with
 | empty=>simp[eR]
 | @insert a S ha ih=>rw[kC ha,cz,ih,kC ha]
lemma co(b a c:Bool) {z:J}
 (hz:b≠a\/a≠c->z≠0) (v:V3) :
 aJ a c (aD b a z) (aJ b a z v)=aJ b c z v:=by
 cases b<;>cases a<;>cases c<;>simp only[aJ,aD,↓reduceIte,ir,jV]
 · have h0:z≠0:=hz (Or.inl jY);ext i
   · dsimp;field_simp [h0]
   · dsimp;rw[inv_mul_cancel_left₀ h0]
 · have h0:z≠0:=hz (Or.inl Bool.false_ne_true.symm);ext i
   · dsimp;field_simp [h0]
   · dsimp;rw[inv_mul_cancel_left₀ h0]
lemma fp(a b:Bool) (z:J) (u v:V3) :
 an a b z (u+v)=an a b z u+an a b z v:=by
 unfold an;split_ifs
 · rfl
 · rw[show(-(z^2)⁻¹*(u+v).1,z•(u+v).2) =
    (-(z^2)⁻¹*u.1,z•u.2)+(-(z^2)⁻¹*v.1,z•v.2) by
     ext<;>simp[mul_add],kg]
lemma d7(a b:Bool) (z:J) (u v:V3) :
 an a b z (u-v)=an a b z u-an a b z v:=by
 unfold an;split_ifs
 · rfl
 · rw[show(-(z^2)⁻¹*(u-v).1,z•(u-v).2) =
    (-(z^2)⁻¹*u.1,z•u.2)-(-(z^2)⁻¹*v.1,z•v.2) by
     ext<;>simp[mul_sub],kf]
lemma f3(a b:Bool) (z:J) (u:V3) :
 an a b z (-u) = -an a b z u:=by
 unfold an;split_ifs
 · rfl
 · rw[show(-(z^2)⁻¹*(-u).1,z•(-u).2) = -(-(z^2)⁻¹*u.1,z•u.2) by
    ext<;>simp,lz]
lemma cj(a b:Bool) (z c:J) (u:V3) :
 an a b z (c•u)=c•an a b z u:=by
 unfold an;split_ifs
 · rfl
 · ext i<;>dsimp<;>ring
lemma ci(a b:Bool) (z:J):an a b z 0=0:=by
 unfold an;split_ifs<;>simp
lemma d9{d:Type*} (b c:Bool) (z:J) (S:Finset d) (f:d->V3) :
 an b c z (∑ i∈S,f i)=∑ i∈S,an b c z (f i):=by
 classical
 induction S using jk with
 | empty=>simp[ci]
 | @insert a S ha ih=>rw[kC ha,fp,ih,kC ha]
lemma au{a b:Bool} (h:a≠b) (z:J) (v:V3) :
 an a b z v=(-((iz J z)^2))•aJ a b z v:=by
 simp[an,aJ,h]
lemma dJ(b a c:Bool) {z:J}
 (hz:b≠a\/a≠c->z≠0) (v:V3) :
 an a c (aD b a z) (an b a z v)=an b c z v:=by
 cases b<;>cases a<;>cases c<;>simp only[aD,↓reduceIte,ir,jV,bm]
 · have h0:z≠0:=hz (Or.inl jY);have d:iz J z≠0:=(map_ne_zero _).mpr h0;rw[au jY,au Bool.false_ne_true.symm,da]
   have:=co false true false (z:=z) (fun _=>h0) v
   simp only[aD,ir,↓reduceIte,cS] at this;rw[this,smul_comm,kB]
   have h1:(-((iz J z)^2))*(-((iz J z⁻¹)^2))=1:=by
    simp only[map_inv₀];field_simp [d]
   rw[h1,ju]
 · have h0:z≠0:=hz (Or.inl Bool.false_ne_true.symm);have d:iz J z≠0:=(map_ne_zero _).mpr h0;rw[au Bool.false_ne_true.symm,au jY,da]
   have:=co true false true (z:=z) (fun _=>h0) v
   simp only[aD,jV,↓reduceIte,cS] at this;rw[this,smul_comm,kB]
   have h1:(-((iz J z)^2))*(-((iz J z⁻¹)^2))=1:=by
    simp only[map_inv₀];field_simp [d]
   rw[h1,ju]
def cg(a b:Bool) (z:J):V3 →L[J] V3 :=
 if a=b then ContinuousLinearMap.id J V3
 else((-(z^2)⁻¹)•ContinuousLinearMap.fst J J (fC 2)).prod
  (z•ContinuousLinearMap.snd J J (fC 2))
lemma b3(a b:Bool) (z:J) (v:V3) :
 cg a b z v=aJ a b z v:=by
 unfold cg aJ;split_ifs<;>rfl
lemma b5(a b:Bool) (m:ℕ∞) :
 ContDiffOn J m (cg a b) ({0}ᶜ):=by
 unfold cg;split_ifs
 · exact jN
 · have h1:ContDiffOn J m (fun z:J=>(-(z^2)⁻¹) •
    ContinuousLinearMap.fst J J (fC 2)) ({0}ᶜ) :=
    (((contDiffOn_id.pow 2).inv fun z (hz:z≠0)=>j9 2 hz).neg).smul
     jN
   have h2:ContDiffOn J m (fun z:J=>z •
    ContinuousLinearMap.snd J J (fC 2)) ({0}ᶜ) :=
    contDiffOn_id.smul jN
   have heq:(fun z:J=>((-(z^2)⁻¹)•ContinuousLinearMap.fst J J (fC 2)).prod
    (z•ContinuousLinearMap.snd J J (fC 2))) =
    fun z:J=>(-(z^2)⁻¹)•((ContinuousLinearMap.fst J J (fC 2)).prod 0) +z•((0:V3 →L[J] J).prod (ContinuousLinearMap.snd J J (fC 2))):=by
    ext z v<;>simp
   rw[heq]
   exact((((contDiffOn_id.pow 2).inv fun z (hz:z≠0)=>j9 2 hz).neg).smul
    jN).add (contDiffOn_id.smul jN)
lemma be(d c:Bool) {z:J} {a b:Q} (ha:0<a) (hb:1<=b)
 (h1:d≠c->a<=‖z‖) (h2:d≠c->‖z‖<=b) (v:V3) :
 ‖aJ d c z v‖<=max (a^2)⁻¹ b*‖v‖:=by
 have e:1<=max (a^2)⁻¹ b:=jl hb (i5 _ _)
 unfold aJ;split_ifs with hs
 · exact le_mul_of_one_le_left (iV v) e
 · refine ll ?_ ?_
   · simp only[neg_mul,kU,jL,jO,k0]
     exact mul_le_mul ((inv_anti₀ (sq_pos_of_pos ha)
      (pow_le_pow_left₀ ha.le (h1 hs) 2)).trans (i7 _ _))
      (i7 _ _) (iV _) (by positivity)
   · rw[j2]
     exact mul_le_mul ((h2 hs).trans (i5 _ _))
      (i5 _ _) (iV _) (by positivity)
lemma b8(d c:Bool) {z:J} {a b:Q} (ha:0<a) (hb:1<=b)
 (h1:d≠c->a<=‖z‖) (h2:d≠c->‖z‖<=b) (v:V3) :
 ‖an d c z v‖<=b^2*max (a^2)⁻¹ b*‖v‖:=by
 have e:1<=b^2:=by nlinarith
 have f:1<=b^2*max (a^2)⁻¹ b :=one_le_mul_of_one_le_of_one_le e (jl hb (i5 _ _))
 by_cases hs:d=c
 · rw[hs,bm];exact le_mul_of_one_le_left (iV v) f
 · rw[au hs,j2,kU,k0,RCLike.norm_conj,ji]
   exact mul_le_mul (pow_le_pow_left₀ (iV z) (h2 hs) 2)
    (be d c ha hb h1 h2 v) (iV _) (by positivity)
def bE(c:J) (r:Q) (h:J->V3) (z:J):V3 :=(aq c r (fun w=>(h w).1) z,fun i=>aq c r (fun w=>(h w).2 i) z)
lemma dE(c z:J) {r M:Q} (hr:0<r) (b:0<=M) {h:J->V3}
 (a:∀ w∈ball c r,‖h w‖<=M):‖bE c r h z‖<=3*r*M :=
 ll (dN c z hr b fun w hw=>(i7 _ _).trans (a w hw))
  ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
   dN c z hr b fun w hw =>((norm_le_pi_norm _ i).trans (i5 _ _)).trans (a w hw))
lemma dR(c:J) {r M:Q} (hr:0<r) (d:0<=M) {h:J->V3}
 (a:ContinuousOn h (ball c r)) (b:∀ w∈ball c r,‖h w‖<=M) :
 Continuous (bE c r h) :=
 (db c hr d (continuous_fst.comp_continuousOn a)
  fun w hw=>(i7 _ _).trans (b w hw)).prodMk
  (continuous_pi fun i=>db c hr d
   ((jb i).comp_continuousOn (continuous_snd.comp_continuousOn a))
   fun w hw=>((norm_le_pi_norm _ i).trans (i5 _ _)).trans (b w hw))
lemma dF(c:J) {r M:Q} (hr:0<r) (n:0<=M) {h:J->V3}
 (f:ContDiffOn Q 1 h (ball c r)) (g:∀ w∈ball c r,‖h w‖<=M)
 {a:J} (e:a∈ball c r) :
 ∃ L:J →L[Q] V3,HasFDerivAt (bE c r h) L a/\bk L=h a:=by
 obtain⟨b,m,k⟩:=dT c hr n (contDiff_fst.comp_contDiffOn f)
  (fun w hw=>(i7 _ _).trans (g w hw)) e
 have h2:∀ i:Fin 2,∃ Li:J →L[Q] J,HasFDerivAt (aq c r (fun w=>(h w).2 i)) Li a/\Li 1+I*Li I=2*(h a).2 i :=fun i=>dT c hr n
   ((ie Q J i).comp_contDiffOn (contDiff_snd.comp_contDiffOn f))
   (fun w hw=>((norm_le_pi_norm _ i).trans (i5 _ _)).trans (g w hw)) e
 choose d l j using h2
 refine⟨b.prod (ContinuousLinearMap.pi d),m.prodMk (hasFDerivAt_pi.mpr l),?_⟩
 ext i
 · change(2:J)⁻¹*(b 1+I*b I)=(h a).1;rw[k];simp
 · change(2:J)⁻¹*(d i 1+I*d i I)=(h a).2 i;rw[j i];simp
lemma eP(c:J) {r M:Q} (hr:0<r) (_hM:0<=M) {d e:J->V3}
 (g:ContinuousOn d (ball c r)) (j:∀ w∈ball c r,‖d w‖<=M)
 (h:ContinuousOn e (ball c r)) (f:∀ w∈ball c r,‖e w‖<=M) (z:J) :
 bE c r d z-bE c r e z=bE c r (fun w=>d w-e w) z:=by
 have k:∀(a b:J->J),ContinuousOn a (ball c r) ->(∀ w∈ball c r,‖a w‖<=M)->ContinuousOn b (ball c r) ->(∀ w∈ball c r,‖b w‖<=M) ->
  aq c r a z-aq c r b z=aq c r (fun w=>a w-b w) z:=by
  intro a b o n l m;simp only[aq,←mul_sub,sub_div]
  rw[integral_sub (a9 c z hr o n)
   (a9 c z hr l m)]
 ext i
 · exact k _ _ (continuous_fst.comp_continuousOn g)
    (fun w hw=>(i7 _ _).trans (j w hw))
    (continuous_fst.comp_continuousOn h)
    (fun w hw=>(i7 _ _).trans (f w hw))
 · exact k _ _ ((jb i).comp_continuousOn (continuous_snd.comp_continuousOn g))
    (fun w hw=>((norm_le_pi_norm _ i).trans (i5 _ _)).trans (j w hw))
    ((jb i).comp_continuousOn (continuous_snd.comp_continuousOn h))
    (fun w hw=>((norm_le_pi_norm _ i).trans (i5 _ _)).trans (f w hw))
def bD(s:Bool) (R:Q) (g:J->V3) (z:J):V3 :=
 if s then(dx R (fun w=>(g w).1) z,fun i=>cQ R (fun w=>(g w).2 i) z)
 else bE 0 R g z
lemma c6(a b:Bool) (R:Q) (g:J->V3) {z:J}
 (hz:a≠b->z≠0) :
 bD b R g (aD a b z)=aJ a b z (bD a R g z):=by
 cases a<;>cases b<;>simp only[aD,aJ,bD,bE,↓reduceIte,ir,jV]
 · have h0:=hz jY;ext i
   · exact fJ R _ h0
   · exact ez R _ h0
 · have h0:=hz Bool.false_ne_true.symm;ext i
   · dsimp;have:=fJ R (fun w=>(g w).1) (jv h0)
     rw[inv_inv] at this;rw[this];field_simp [h0]
   · dsimp;have:=ez R (fun w=>(g w).2 i) (jv h0)
     rw[inv_inv] at this;rw[this,mul_inv_cancel_left₀ h0]
lemma fL(s:Bool) {R M:Q} (c:1<=R) (b:0<=M) {g:J->V3}
 (a:∀ w∈ball 0 R,‖g w‖<=M) {z:J} (hz:s=true->‖z‖<=1) :
 ‖bD s R g z‖<=6*R^2*M:=by
 cases s
 · refine(dE 0 z (by linarith) b a).trans ?_
   have : 3*R<=6*R^2:=by nlinarith
   exact iU this b
 · refine ll (fN c b (fun w hw=>(i7 _ _).trans (a w hw))
    (hz rfl)) ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
     ec c b
      (fun w hw=>((norm_le_pi_norm _ i).trans (i5 _ _)).trans (a w hw)) z)
lemma dH(s:Bool) {R M:Q} (l:2<=R) (m:0<=M) {g:J->V3}
 (c:ContDiff Q 1 g) (f:∀ w:J,w∉ball 0 (R-1)->g w=0)
 (k:∀ w∈ball 0 R,‖g w‖<=M) {z:J} (hz:s=false->z∈ball 0 R) :
 ∃ L:J →L[Q] V3,HasFDerivAt (bD s R g) L z ∧
  bk L=if s=true/\z=0 then 0
   else an false s (aD s false z) (g (aD s false z)):=by
 cases s
 · obtain⟨L,n,hd⟩:=dF 0 (by linarith) m c.contDiffOn k (hz rfl)
   exact⟨L,n,by simpa[aD,an] using hd⟩
 · obtain⟨b,j,e⟩:=ea l (contDiff_fst.comp c)
    (fun w hw=>by simp[f w hw]) z
   have h2:∀ i:Fin 2,∃ Li:J →L[Q] J,HasFDerivAt (cQ R (fun w=>(g w).2 i)) Li z ∧
    Li 1+I*Li I=if z=0 then 0
     else 2*(-z⁻¹*((iz J z)^2)⁻¹*(g z⁻¹).2 i) :=
    fun i=>dX l ((ie Q J i).comp (contDiff_snd.comp c))
     (fun w hw=>by simp[f w hw]) z
   choose a h d using h2
   refine⟨b.prod (ContinuousLinearMap.pi a),j.prodMk (hasFDerivAt_pi.mpr h),?_⟩
   by_cases h0:z=0
   · ext i
     · rw[if_pos ⟨rfl,h0⟩];change(2:J)⁻¹*(b 1+I*b I)=0;simp[e,h0]
     · rw[if_pos ⟨rfl,h0⟩];change(2:J)⁻¹*(a i 1+I*a i I)=0;simp[d i,h0]
   · simp only[true_and,h0,↓reduceIte,aD,jV,an,ir,map_inv₀];ext i
     · change(2:J)⁻¹*(b 1+I*b I)=_;rw[e,if_neg h0];dsimp;field_simp [h0]
     · change(2:J)⁻¹*(a i 1+I*a i I)=_;rw[d i,if_neg h0];dsimp;ring
lemma ei(s:Bool) {R M:Q} (e:2<=R) (d:0<=M) {g:J->V3}
 (a:ContDiff Q 1 g) (c:∀ w:J,w∉ball 0 (R-1)->g w=0)
 (b:∀ w∈ball 0 R,‖g w‖<=M):Continuous (bD s R g):=by
 cases s
 · exact dR 0 (by linarith) d a.continuous.continuousOn b
 · rw[continuous_iff_continuousAt];intro z
   obtain⟨L,f,_⟩:=dH true e d a c b (fun h=>Bool.noConfusion h)
   exact f.continuousAt
lemma fl(s:Bool) {R M:Q} (n:1<=R) (m:0<=M) {b a:J->V3}
 (d:ContinuousOn b (ball 0 R)) (e:∀ w∈ball 0 R,‖b w‖<=M)
 (f:ContinuousOn a (ball 0 R)) (c:∀ w∈ball 0 R,‖a w‖<=M) (z:J) :
 bD s R b z-bD s R a z=bD s R (fun w=>b w-a w) z:=by
 have j:0<R:=by linarith
 cases s
 · exact eP 0 j m d e f c z
 · by_cases h0:z=0
   · subst h0;ext i
     · simp[bD,dx]
     · simp only[Prod.snd_sub,Pi.sub_apply,bD,↓reduceIte,cQ,←mul_sub]
       have hi:∀(g:J->V3),ContinuousOn g (ball 0 R) ->(∀ w∈ball 0 R,‖g w‖<=M) ->IntegrableOn (fun p=>(g (aC p)).2 i) (aL 0 R):=fun g l k =>Integrable.mono'
         (integrableOn_const (am 0 R).ne)
         (((jb i).comp_continuousOn (continuous_snd.comp_continuousOn l)).comp
          aQ.continuousOn (fun _ hp=>ae hp)
          |>.aestronglyMeasurable (aE 0 R))
         (iT (ae_restrict_mem (aE 0 R)) fun p hp =>((norm_le_pi_norm _ i).trans (i5 _ _)).trans (k _ (ae hp)))
       rw[integral_sub (hi b d e) (hi a f c)]
   · have h:=eP 0 j m d e f c z⁻¹;have h1:=c6 false true R b (z:=z⁻¹) (fun _=>jv h0);have h2:=c6 false true R a (z:=z⁻¹) (fun _=>jv h0)
     have h3:=c6 false true R (fun w=>b w-a w) (z:=z⁻¹)
      (fun _=>jv h0)
     simp only[aD,ir,↓reduceIte,inv_inv] at h1 h2 h3;rw[h1,h2,h3,←bw];exact iZ (aJ false true z⁻¹) h
structure av(X:Type) [iP X]
 [iY (fC 3) X] (γ:aO 3 X):Prop where
 gc:∃ ι0 ιInf:V3->X,ContMDiff 𝓘(J,V3) (zC 3) ∞ ι0 ∧
  ContMDiff 𝓘(J,V3) (zC 3) ∞ ιInf ∧
  (∀ q:V3,Function.Injective (mfderiv 𝓘(J,V3) (zC 3) ι0 q)) ∧
  (∀ q:V3,Function.Injective (mfderiv 𝓘(J,V3) (zC 3) ιInf q)) ∧
  (∀ z:J,ι0 (z,0)=γ.g0 z) ∧
  (∀ ζ:J,ιInf (ζ,0)=γ.gInf ζ) ∧
  (∀(z:J) (a:Fin 2->J),z≠0->ιInf (z⁻¹,z•a)=ι0 (z,a))
lemma eo{X:Type} [iP X] [iY (fC 3) X]
 {a:aO 3 X} (h:av X a) :
 ∀ z:J,z≠0->a.gInf z⁻¹=a.g0 z:=by
 obtain⟨d,c,_,_,_,_,h0,e,b⟩:=h.gc
 intro z hz;rw[←h0,←e,←b z 0 hz,ku]
lemma ef:av aU bc:=by
 refine⟨⟨fun q=>aA.f5 4 ![q.2 0,q.1,q.2 1],fun q=>aA.f5 5 ![q.2 0,q.2 1,q.1],?_,?_,?_,?_,fun z=>by simp[bc],fun o=>by simp[bc],fun z a hz => ?_⟩⟩
 · have m:ContDiff J ∞ (fun q:V3=>(![q.2 0,q.1,q.2 1]:Fin 3->J)):=by
    rw[kJ];intro i;fin_cases i
    · exact(ie J J (0:Fin 2)).comp jr
    · exact j7
    · exact(ie J J (1:Fin 2)).comp jr
   exact(aA.f8 4).comp m.contMDiff
 · have m:ContDiff J ∞ (fun q:V3=>(![q.2 0,q.2 1,q.1]:Fin 3->J)):=by
    rw[kJ];intro i;fin_cases i
    · exact(ie J J (0:Fin 2)).comp jr
    · exact(ie J J (1:Fin 2)).comp jr
    · exact j7
   exact(aA.f8 5).comp m.contMDiff
 · intro q b d hv;let L:V3 →L[J] (fC 3) :=ContinuousLinearMap.pi ![((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd J _ _)),ContinuousLinearMap.fst J _ _,(ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.snd J _ _)];let f:V3->aU:=fun p=>aA.f5 4 (L p);have j:(fun p:V3=>aA.f5 4 ![p.2 0,p.1,p.2 1])=f :=funext fun p=>iZ (aA.f5 4) (by ext k;fin_cases k<;>rfl)
   rw[j] at hv;have h:aA.chart 4∘f=L :=funext fun p=>aA.gC 4 (L p);have c:il 𝓘(J,V3) (zC 3) f q :=((aA.f8 4).comp L.contDiff.contMDiff).mdifferentiable (by simp) q
   have e:il (zC 3) (zC 3)
    (aA.chart 4) (f q) :=
    ((contMDiffOn_of_mem_maximalAtlas (n:=∞)
     (ib (I:=(zC 3)) (show aA.chart 4∈atlas _ aU from⟨4,rfl⟩))).mdifferentiableOn (by simp)).mdifferentiableAt
     ((aA.chart 4).open_source.mem_nhds ⟨L q,rfl⟩)
   have hd:mfderiv 𝓘(J,V3) (zC 3) (aA.chart 4∘f) q=L:=by
    rw[h];exact(az L.differentiableAt).trans L.fderiv
   have heq:L b=L d:=by
    have h1:=iZ (fun M=>M b) (hd.symm.trans (i2 q e c));have h2:=iZ (fun M=>M d) (hd.symm.trans (i2 q e c))
    exact h1.trans ((show(mfderiv (zC 3) (zC 3) (aA.chart 4) (f q))
     (mfderiv 𝓘(J,V3) (zC 3) f q b) =
     (mfderiv (zC 3) (zC 3) (aA.chart 4) (f q))
     (mfderiv 𝓘(J,V3) (zC 3) f q d) from
      iZ (mfderiv (zC 3) (zC 3) (aA.chart 4) (f q))
       (by exact hv:mfderiv 𝓘(J,V3) (zC 3) f q b=mfderiv 𝓘(J,V3) (zC 3) f q d)).trans h2.symm)
   refine kH (congrFun heq 1) (funext fun i => ?_)
   fin_cases i;exact congrFun heq 0;exact congrFun heq 2
 · intro q b d hv;let L:V3 →L[J] (fC 3) :=ContinuousLinearMap.pi ![((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd J _ _)),(ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.snd J _ _),ContinuousLinearMap.fst J _ _];let g:V3->aU:=fun p=>aA.f5 5 (L p);have l:(fun p:V3=>aA.f5 5 ![p.2 0,p.2 1,p.1])=g :=funext fun p=>iZ (aA.f5 5) (by ext k;fin_cases k<;>rfl)
   rw[l] at hv;have h:aA.chart 5∘g=L :=funext fun p=>aA.gC 5 (L p);have c:il 𝓘(J,V3) (zC 3) g q :=((aA.f8 5).comp L.contDiff.contMDiff).mdifferentiable (by simp) q
   have e:il (zC 3) (zC 3)
    (aA.chart 5) (g q) :=
    ((contMDiffOn_of_mem_maximalAtlas (n:=∞)
     (ib (I:=(zC 3)) (show aA.chart 5∈atlas _ aU from⟨5,rfl⟩))).mdifferentiableOn (by simp)).mdifferentiableAt
     ((aA.chart 5).open_source.mem_nhds ⟨L q,rfl⟩)
   have hd:mfderiv 𝓘(J,V3) (zC 3) (aA.chart 5∘g) q=L:=by
    rw[h];exact(az L.differentiableAt).trans L.fderiv
   have heq:L b=L d:=by
    have h1:=iZ (fun M=>M b) (hd.symm.trans (i2 q e c));have h2:=iZ (fun M=>M d) (hd.symm.trans (i2 q e c))
    exact h1.trans ((show(mfderiv (zC 3) (zC 3) (aA.chart 5) (g q))
     (mfderiv 𝓘(J,V3) (zC 3) g q b) =
     (mfderiv (zC 3) (zC 3) (aA.chart 5) (g q))
     (mfderiv 𝓘(J,V3) (zC 3) g q d) from
      iZ (mfderiv (zC 3) (zC 3) (aA.chart 5) (g q))
       (by exact hv:mfderiv 𝓘(J,V3) (zC 3) g q b=mfderiv 𝓘(J,V3) (zC 3) g q d)).trans h2.symm)
   refine kH (congrFun heq 2) (funext fun i => ?_)
   fin_cases i;exact congrFun heq 0;exact congrFun heq 1
 · dsimp only;rw[c5 (a 0) z (a 1) hz];congr 1;ext k;fin_cases k<;>simp[mul_comm]
lemma dZ{s:aO 3 aU}
 (h:av aU s) :
 av aU
  (s.comp ai (ap bh)):=by
 obtain⟨i,d,l,m,p,o,h0,u,r⟩:=h.gc
 have c:∀ x:aU,
  Function.Injective (mfderiv (zC 3) (zC 3) ai x):=by
  intro x e f hv;have g:∀ y,il (zC 3) (zC 3) ai y :=bh.mdifferentiable (by simp)
  have k:(ai∘ai)∘ai=id:=funext dg
  have j:il (zC 3) (zC 3)
   (ai∘ai) (ai x):=(g _).comp _ (g _)
  have hc:=(i2 x j (g x)).symm.trans (by rw[k];exact mfderiv_id)
  have h1:=iZ (fun M=>M e) hc;have h2:=iZ (fun M=>M f) hc
  exact h1.symm.trans ((iZ (mfderiv (zC 3) (zC 3)
   (ai∘ai) (ai x)) hv).trans h2)
 have b:∀(n:V3->aU),ContMDiff 𝓘(J,V3) (zC 3) ∞ n ->(∀ q,Function.Injective (mfderiv 𝓘(J,V3) (zC 3) n q)) ->
  ∀ q,Function.Injective (mfderiv 𝓘(J,V3) (zC 3) (ai∘n) q):=by
  intro n hs hi q e f hv
  rw[i2 q (bh.mdifferentiable (by simp) _)
   (hs.mdifferentiable (by simp) q)] at hv
  exact hi q (c _ hv)
 exact⟨⟨ai∘i,ai∘d,bh.comp l,bh.comp m,b i l p,b d m o,fun z=>iZ ai (h0 z),fun t=>iZ ai (u t),fun z a hz=>iZ ai (r z a hz)⟩⟩
lemma ee:av aU dt :=dZ ef
lemma fa:av aU ex :=dZ ee
structure bK(k:ℕ)
 {X:Type} [iP X] [iY (fC 3) X]
 {E:Type} [iP E] [iY (fC (3+k)) E]
 {B:Type} [iP B] (π:E->B) (eB:OpenPartialHomeomorph B (fC k))
 (b₀:B) (j₀:X->E) (ι:V3->X) (z₀:J) where
 r0:Q
 iH:Q
 iI:Q
 iL:0<r0
 iM:0< iH
 iN:0< iI
 U:Set E
 hU:IsOpen U
 fwd:E->V3×(fC k)
 inv:V3×(fC k)->E
 gj:ContMDiffOn (zC (3+k)) 𝓘(J,V3×(fC k)) ∞ fwd U
 gi:ContMDiffOn 𝓘(J,V3×(fC k)) (zC (3+k)) ∞ inv
  ((ball z₀ (2*r0)×ˢball 0 (2*iH))×ˢball 0 iI)
 inv_mem:∀ q∈(ball z₀ (2*r0)×ˢball 0 (2*iH))×ˢball 0 iI,inv q∈U
 gy:∀ q∈(ball z₀ (2*r0)×ˢball 0 (2*iH))×ˢball 0 iI,fwd (inv q)=q
 gz:∀ p∈U,fwd p∈(ball z₀ (2*r0)×ˢball 0 (2*iH))×ˢball 0 iI ∧
   inv (fwd p)=p
 proj:∀ q∈(ball z₀ (2*r0)×ˢball 0 (2*iH))×ˢball 0 iI,π (inv q)=eB.symm (eB b₀+q.2)
 gr:∀ t∈ball (0:Fin k->J) iI,eB b₀+t∈eB.target
 central:∀ q∈ball z₀ (2*r0)×ˢball 0 (2*iH),inv (q,0)=j₀ (ι q)
lemma cF{k:ℕ}
 {X:Type} [iP X] [iY (fC 3) X]
 [jJ (zC 3) ∞ X]
 {E:Type} [iP E] [iY (fC (3+k)) E]
 [jJ (zC (3+k)) ∞ E]
 {B:Type} [iP B] [iY (fC k) B]
 [jJ (zC k) ∞ B]
 {π:E->B} {f:B} {d:X->E} (v:IsDeformation 3 k π f d)
 {g:V3->X} (e6:ContMDiff 𝓘(J,V3) (zC 3) ∞ g)
 (b0:∀ q:V3,Function.Injective (mfderiv 𝓘(J,V3) (zC 3) g q))
 (F:J) (Y:Q) (ev:0<Y) :
 Nonempty (bK k π (chartAt (fC k) f) f d g F) ∧
  ∃ C:bK k π (chartAt (fC k) f) f d g F,C.r0<=Y:=by
 suffices h:∃ C:bK k π (chartAt (fC k) f) f d g F,C.r0<=Y by
  exact⟨let ⟨C,_⟩:=h;⟨C⟩,h⟩
 let eB:=chartAt (fC k) f;have u:∀ x:X,π (d x)=f:=fun x=>show d x∈π ⁻¹' {f} from v.2.2.2.2.2.2▸⟨x,rfl⟩;let b:V3:=(F,0)
 obtain⟨c,m,cP⟩:=bl v.1 v.2.2.1 (u (g b))
 let W:Set V3:=(d∘g) ⁻¹' c.φ.source;have d1:ContMDiff 𝓘(J,V3) (zC (3+k)) ∞ (d∘g):=v.2.2.2.1.comp e6;have i:IsOpen W:=c.φ.open_source.preimage d1.continuous;have j:b∈W:=m
 have r:∀ q∈W,(c.φ (d (g q))).2=0:=by
  intro q hq;have n:c.φ (d (g q))∈c.φ.target:=c.φ.map_source hq;have e7:=c.proj _ n;rw[c.φ.left_inv (show d (g q)∈c.φ.source from hq),u] at e7;have ht:(c.φ (d (g q))).2∈ball (0:Fin k->J) c.δ:=(c.target_eq▸n).2;have eE:eB f+(c.φ (d (g q))).2∈eB.target:=c.gr _ ht
  have:=iZ eB e7
  rw[eB.right_inv eE] at this;exact j3 (this.symm.trans (kq _).symm)
 let κ:V3->Fin 3->J:=fun q=>(c.φ (d (g q))).1;have l:ContDiffOn J ∞ (c.φ∘d∘g) W :=(c.smooth.comp d1.contMDiffOn fun _ h=>h).contDiffOn;have cE:ContDiffOn J ∞ κ W :=contDiff_fst.comp_contDiffOn l;have N:ContDiffAt J ∞ κ b :=(contDiff_fst.comp_contDiffOn l).contDiffAt (i.mem_nhds j)
 have Z:Function.Injective (fderiv J κ b):=by
  intro e3 e5 hv;have dm:ij J (c.φ∘d∘g) b :=(l.contDiffAt (i.mem_nhds j)).differentiableAt (by simp)
  have eF:(c.φ∘d∘g) =ᶠ[𝓝 b] fun q=>(κ q,(0:Fin k->J)) :=iT (i.mem_nhds j) fun q hq =>kH rfl (r q hq)
  have ch:HasFDerivAt (fun q=>(κ q,(0:Fin k->J)))
   ((fderiv J κ b).prod (0:V3 →L[J] (fC k))) b :=
   (N.differentiableAt (by simp)).hasFDerivAt.prodMk (i1 _ _)
  have dz:fderiv J (c.φ∘d∘g) b =
   (fderiv J κ b).prod (0:V3 →L[J] (fC k)) :=
   (ch.congr_of_eventuallyEq eF).fderiv
  have d0:fderiv J (c.φ∘d∘g) b e3=fderiv J (c.φ∘d∘g) b e5:=by
   rw[dz];exact kH hv rfl
  have P:il (zC (3+k)) 𝓘(J,(fC 3)×(fC k))
   c.φ (d (g b)) :=
   (c.smooth.mdifferentiableOn (by simp)).mdifferentiableAt (c.φ.open_source.mem_nhds m)
  have cs:il 𝓘(J,(fC 3)×(fC k)) (zC (3+k))
   c.φ.symm (c.φ (d (g b))) :=
   (c.smooth_symm.mdifferentiableOn (by simp)).mdifferentiableAt
    (c.φ.open_target.mem_nhds (c.φ.map_source m))
  have b2:il (zC 3) (zC (3+k)) d (g b) :=v.2.2.2.1.mdifferentiable (by simp) _
  have a0:il 𝓘(J,V3) (zC 3) g b :=e6.mdifferentiable (by simp) _
  have e4:fderiv J (c.φ∘d∘g) b =
   (mfderiv (zC (3+k)) 𝓘(J,(fC 3)×(fC k)) c.φ (d (g b))).comp
    ((mfderiv (zC 3) (zC (3+k)) d (g b)).comp
     (mfderiv 𝓘(J,V3) (zC 3) g b)) :=
   (az dm).symm.trans ((i2 b P (b2.comp b a0)).trans
    (iZ _ (i2 b b2 a0)))
  rw[e4] at d0;have e0:c.φ.symm∘c.φ =ᶠ[𝓝 (d (g b))] id :=iT (c.φ.open_source.mem_nhds m) fun p hp=>c.φ.left_inv hp
  have cx:∀ S R,mfderiv (zC (3+k)) 𝓘(J,(fC 3)×(fC k)) c.φ (d (g b)) S =
   mfderiv (zC (3+k)) 𝓘(J,(fC 3)×(fC k)) c.φ (d (g b)) R ->
   S=R:=by
   intro S R hu
   have hc:=(i2 (d (g b)) cs P).symm.trans
    (e0.mfderiv_eq.trans mfderiv_id)
   exact(iZ (fun M=>M S) hc).symm.trans
    ((iZ (mfderiv 𝓘(J,(fC 3)×(fC k)) (zC (3+k))
     c.φ.symm (c.φ (d (g b)))) hu).trans (iZ (fun M=>M R) hc))
  exact b0 b (v.2.2.2.2.2.1 (g b) (cx _ _ d0))
 have e8:Module.finrank J V3=Module.finrank J (fC 3):=by
  simp[V3,Module.finrank_prod]
 let eL:V3 ≃L[J] (fC 3) :=(lJ (fderiv J κ b).toLinearMap
   ⟨Z,(kA e8).mp Z⟩
   ).toContinuousLinearEquiv
 obtain⟨s,t,O,cB,c2⟩ :=b9 i j cE eL (N.differentiableAt (by simp)).hasFDerivAt
 have dw:s b=0:=by rw[O b t];exact iZ Prod.fst cP
 let ct:Set V3:=W∩(s.source∩s ⁻¹' ball (0:Fin 3->J) 3);have G:IsOpen ct :=i.inter (s.continuousOn.isOpen_inter_preimage s.open_source iv);have w:b∈ct:=⟨j,t,show s b∈ball 0 3 by rw[dw];exact jE (by norm_num)⟩
 obtain⟨H,e9,A⟩:=Metric.isOpen_iff.mp G b w
 let r0:Q:=min (H/3) Y;let iH:Q:=H/3;have iL:0<r0:=j5 (by positivity) ev
 have iM:0< iH:=by positivity
 let D:Set V3:=ball F (2*r0)×ˢball (0:Fin 2->J) (2*iH);have bI:IsOpen D:=isOpen_ball.prod iv
 have e:D⊆ct:=by
  rintro ⟨z,a⟩ ⟨hz,ha⟩
  refine A ?_
  rw[iq,kP];have eK:r0<=H/3:=i6 _ _;exact max_lt (i4 hz (by linarith)) (i4 ha (by simp[iH];linarith))
 let V:Set (fC 3):=s '' D
 have b1:IsOpen V:=s.isOpen_image_of_subset_source bI
  fun _ hq=>(e hq).2.1
 have y:V⊆s.target:=fun _ ⟨q,hq,he⟩=>he▸s.map_source (e hq).2.1;have e1:V⊆ball (0:Fin 3->J) 3 :=fun _ ⟨q,hq,he⟩=>he▸(e hq).2.2;let U:Set E:=c.φ.source∩c.φ ⁻¹' (V×ˢball (0:Fin k->J) c.δ);have bt:IsOpen U :=c.φ.continuousOn.isOpen_inter_preimage c.φ.open_source (b1.prod iv);let fwd:E->V3×(fC k):=fun p=>(s.symm (c.φ p).1,(c.φ p).2);let inv:V3×(fC k)->E:=fun o=>c.φ.symm (s o.1,o.2)
 have c0:ContMDiffOn (zC (3+k)) 𝓘(J,V3×(fC k)) ∞ fwd U:=by
  have h1:ContMDiffOn (zC (3+k)) 𝓘(J,V3) ∞
   (fun p=>s.symm (c.φ p).1) U :=
   c2.contMDiffOn.comp (contDiff_fst.contMDiff.comp_contMDiffOn
    (c.smooth.mono jI)) fun _ hp=>y hp.2.1
  have h2:ContMDiffOn (zC (3+k)) (zC k) ∞
   (fun p=>(c.φ p).2) U :=
   contDiff_snd.contMDiff.comp_contMDiffOn (c.smooth.mono jI)
  intro p hp
  exact((h1 p hp).prodMk_space (h2 p hp))
 have c1:ContMDiffOn 𝓘(J,V3×(fC k)) (zC (3+k)) ∞ inv
  (D×ˢball 0 c.δ):=by
  have K:ContDiffOn J ∞ (fun o:V3×(fC k)=>(s o.1,o.2))
   (D×ˢball 0 c.δ) :=
   (cB.comp contDiff_fst.contDiffOn fun _ h=>(e h.1).2.1).prodMk
    contDiff_snd.contDiffOn
  exact c.smooth_symm.comp K.contMDiffOn fun _ h =>c.target_eq.symm▸⟨(e h.1).2.2,h.2⟩
 have a2:∀ o∈D×ˢball (0:Fin k->J) c.δ,inv o∈U:=by
  intro o n;have T:(s o.1,o.2)∈c.φ.target:=c.target_eq.symm▸⟨(e n.1).2.2,n.2⟩
  refine⟨c.φ.map_target T,?_⟩
  change c.φ (c.φ.symm (s o.1,o.2))∈V×ˢball 0 c.δ;rw[c.φ.right_inv T];exact⟨⟨o.1,n.1,rfl⟩,n.2⟩
 have a1:∀ o∈D×ˢball (0:Fin k->J) c.δ,fwd (inv o)=o:=by
  intro o n;have T:(s o.1,o.2)∈c.φ.target:=c.target_eq.symm▸⟨(e n.1).2.2,n.2⟩;dsimp only[fwd,inv];rw[c.φ.right_inv T,s.left_inv (e n.1).2.1]
 have aI:∀ p∈U,fwd p∈D×ˢball 0 c.δ/\inv (fwd p)=p:=by
  intro p hp;rcases hp.2.1 with⟨q,hqD,hθq⟩
  have d2:s.symm (c.φ p).1=q:=by rw[←hθq];exact s.left_inv (e hqD).2.1
  refine⟨⟨show s.symm (c.φ p).1∈D from d2.symm▸hqD,hp.2.2⟩,?_⟩
  dsimp only[inv,fwd];rw[d2,hθq,Prod.mk.eta,c.φ.left_inv hp.1]
 have d3:∀ o∈D×ˢball (0:Fin k->J) c.δ,π (inv o)=eB.symm (eB f+o.2):=fun o n =>c.proj (s o.1,o.2) (c.target_eq.symm▸⟨(e n.1).2.2,n.2⟩)
 have bp:∀ q∈D,inv (q,0)=d (g q):=by
  intro q hq;have e2:=e hq;dsimp only[inv];rw[O q e2.2.1];have K:(κ q,(0:Fin k->J))=c.φ (d (g q)) :=kH rfl (r q e2.1).symm;rw[K];exact c.φ.left_inv e2.1
 exact⟨⟨r0,iH,c.δ,iL,iM,c.hδ,U,bt,fwd,inv,c0,c1,a2,a1,aI,d3,c.gr,bp⟩,iw _ _⟩
lemma fm{z s:J} (hz:z≠0) (a:z+s≠0) :
 (z+s)⁻¹=z⁻¹+(-(z^2)⁻¹*s)+s^2/(z^2*(z+s)):=by
 field_simp [hz,a];ring
lemma fj{f:Q} (w:0<f) {z:J} (hz:f/2<=‖z‖)
 {a b:V3} (q:‖a‖<=min (f/4) 1) (o:‖b‖<=min (f/4) 1) :
 ‖((a.1^2/(z^2*(z+a.1)),a.1•a.2):V3) -
  (b.1^2/(z^2*(z+b.1)),b.1•b.2)‖ ≤
  max 2 (96/f^3)*max ‖a‖ ‖b‖*‖a-b‖:=by
 set m:=max ‖a‖ ‖b‖;have c:0<=m:=jl (iV a) (i7 _ _);have x:m<=f/4:=ll ((q).trans (i6 _ _)) ((o).trans (i6 _ _));have p:‖a.1‖<=m:=(i7 _ _).trans (i7 _ _);have n:‖b.1‖<=m:=(i7 _ _).trans (i5 _ _);have l:‖a.2‖<=m:=(i5 _ _).trans (i7 _ _);have d:0<‖z‖:=i4 (by positivity) hz
 have y:z≠0:=norm_ne_zero_iff.mp d.ne'
 have e:f/4<=‖z+a.1‖:=by
  have:=norm_sub_norm_le z (-a.1)
  simp only[sub_neg_eq_add,kU] at this;linarith
 have g:f/4<=‖z+b.1‖:=by
  have:=norm_sub_norm_le z (-b.1)
  simp only[sub_neg_eq_add,kU] at this;linarith
 have j:z+a.1≠0:=norm_ne_zero_iff.mp (i4 (by positivity) e).ne'
 have i:z+b.1≠0:=norm_ne_zero_iff.mp (i4 (by positivity) g).ne'
 refine ll ?_ ?_
 · change ‖a.1^2/(z^2*(z+a.1))-b.1^2/(z^2*(z+b.1))‖<=_
   have r:a.1^2/(z^2*(z+a.1))-b.1^2/(z^2*(z+b.1)) =
    (((a.1+b.1)*z+a.1*b.1)*(a.1-b.1)) /
     (z^2*(z+a.1)*(z+b.1)):=by
    field_simp [y,j,i];ring
   rw[r,k1,jL,jL,jL,k0]
   have t:‖(a.1+b.1)*z+a.1*b.1‖<=3*m*‖z‖:=by
    have h1:‖(a.1+b.1)*z‖<=2*m*‖z‖:=by
     rw[jL];exact iU
      ((jM _ _).trans (by linarith)) d.le
    have h2:‖a.1*b.1‖<=m*‖z‖:=by
     rw[jL];exact mul_le_mul p (by linarith) (iV _) c
    exact(jM _ _).trans (by linarith)
   have h:0<‖z‖*(f^3/32):=by positivity
   have s:‖z‖*(f^3/32)<=‖z‖^2*‖z+a.1‖*‖z+b.1‖:=by
    have u:f/2*(f/4)<=‖z‖*‖z+a.1‖ :=mul_le_mul hz e (by positivity) d.le
    have v:f/2*(f/4)*(f/4)<=‖z‖*‖z+a.1‖*‖z+b.1‖ :=mul_le_mul u g (by positivity) (by positivity)
    calc
     ‖z‖*(f^3/32)=‖z‖*(f/2*(f/4)*(f/4)):=by ring
     _<=‖z‖*(‖z‖*‖z+a.1‖*‖z+b.1‖):=iS v d.le
     _=‖z‖^2*‖z+a.1‖*‖z+b.1‖:=by ring
   calc
    ‖(a.1+b.1)*z+a.1*b.1‖*‖a.1-b.1‖ /
     (‖z‖^2*‖z+a.1‖*‖z+b.1‖)
    ≤ (3*m*‖z‖)*‖a-b‖/(‖z‖*(f^3/32)):=by
       refine div_le_div₀ (by positivity)
        (mul_le_mul t (i7 _ _) (iV _) (by positivity)) h s
    _=(96/f^3)*m*‖a-b‖:=by field_simp [d.ne',w.ne'];ring
    _<=max 2 (96/f^3)*m*‖a-b‖ :=iU
        (iU (i5 _ _) c) (iV _)
 · change ‖a.1•a.2-b.1•b.2‖<=_
   have k:a.1•a.2-b.1•b.2 =
    (a.1-b.1)•a.2+b.1•(a.2-b.2):=by
    simp[sub_smul,smul_sub]
   rw[k]
   calc
    ‖(a.1-b.1)•a.2+b.1•(a.2-b.2)‖
    ≤ ‖a.1-b.1‖*‖a.2‖+‖b.1‖*‖a.2-b.2‖:=by
       simpa only[j2] using jM ((a.1-b.1)•a.2) (b.1•(a.2-b.2))
    _<=‖a-b‖*m+m*‖a-b‖ :=jx (mul_le_mul (i7 _ _) l (iV _) (iV _))
        (mul_le_mul n (i5 _ _) (iV _) c)
    _=2*m*‖a-b‖:=by ring
    _<=max 2 (96/f^3)*m*‖a-b‖ :=iU
        (iU (i7 _ _) c) (iV _)
lemma fB{k:ℕ} {l:V3×(fC k)->V3} {K:Set J}
 (hK:IsCompact K) {W:Set (V3×(fC k))} (B:IsOpen W)
 (aI:∀ z∈K,(((z,(0:Fin 2->J)):V3),(0:Fin k->J))∈W)
 (x:ContDiffOn J ∞ l W) (G:∀ q:V3,(q,0)∈W->l (q,0)=0) :
 ∃(e M:Q),0<e/\0<=M ∧
  (∀ z∈K,∀ q∈closedBall ((z,(0:Fin 2->J)):V3) e,∀ t∈closedBall (0:Fin k->J) e,(q,t)∈W/\‖l (q,t)‖<=M*‖t‖) ∧
  (∀ z∈K,∀ H∈closedBall ((z,(0:Fin 2->J)):V3) e,∀ F∈closedBall ((z,(0:Fin 2->J)):V3) e,∀ t∈closedBall (0:Fin k->J) e,‖l (H,t)-l (F,t)‖<=M*‖t‖*‖H-F‖):=by
 let D1:V3×(fC k)->(V3×(fC k)) →L[J] V3:=fderiv J l;have n:ContDiffOn J ∞ D1 W:=x.fderiv_of_isOpen B (m:=∞) (by norm_cast)
 let Dq:V3×(fC k)->V3 →L[J] V3:=fun j=>fderiv J (fun q=>l (q,j.2)) j.1
 have P:∀ j∈W,Dq j=(D1 j).comp (ContinuousLinearMap.inl J V3 (fC k)):=by
  intro j A;have hd:=(x.differentiableOn (by simp)).differentiableAt (B.mem_nhds A) |>.hasFDerivAt
  exact(hd.comp j.1 ((k8 j.1).prodMk (i1 j.2 j.1))).fderiv
 have g:ContDiffOn J ∞ Dq W:=by
  let pL:((V3×(fC k)) →L[J] V3) →L[J] (V3 →L[J] V3) :=kF
    {
     toFun:=fun L=>L.comp (ContinuousLinearMap.inl J V3 (fC k))
     map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl} 1 fun L=>by
    rw[jm];refine i3 _ (iV L) fun v => ?_
    refine(L.le_opNorm (v,(0:Fin k->J))).trans_eq ?_;have hn:‖(v,(0:Fin k->J))‖=‖v‖:=by change max ‖v‖ ‖(0:Fin k->J)‖=‖v‖;rw[jP];exact max_eq_left (iV v)
    rw[hn]
  exact(pL.contDiff.comp_contDiffOn n).congr fun j A=>P j A
 have o:∀ q:V3,(q,0)∈W->Dq (q,0)=0:=by
  intro q hq
  have b0:(fun p:V3=>l (p,0)) =ᶠ[𝓝 q] fun _=>0 :=iT
    ((B.preimage (continuous_id.prodMk ix)).mem_nhds hq) fun p hp=>G p hp
  exact((i1 (0:V3) q).congr_of_eventuallyEq b0).fderiv
 let D2:V3×(fC k)->(V3×(fC k)) →L[J] (V3 →L[J] V3):=fderiv J Dq;have bt:ContinuousOn D2 W :=(g.fderiv_of_isOpen B (m:=∞) (by norm_cast)).continuousOn
 have a2:∀ z:J,∃ r>(0:Q),z∈K ->∀ q∈closedBall ((z,(0:Fin 2->J)):V3) (2*r),
  ∀ t∈closedBall (0:Fin k->J) (2*r),(q,t)∈W:=by
  intro z
  by_cases hz:z∈K
  · obtain⟨ε,bI,hb⟩:=Metric.isOpen_iff.mp B _ (aI z hz)
    refine⟨ε/3,by positivity,fun _ q hq t ht=>hb ?_⟩
    rw[iq,kP];exact max_lt (jT hq (by linarith)) (jT ht (by linarith))
  · exact⟨1,i9,fun h=>absurd h hz⟩
 choose rz a1 N using a2
 obtain⟨Sf,Y⟩:=hK.elim_finite_subcover
  (fun z:{z:J // z∈K}=>ball z.1 (rz z.1)) (fun _=>iv)
  fun z hz=>mem_iUnion.mpr ⟨⟨z,hz⟩,jE (a1 z)⟩
 let e:Q:=Sf.fold min 1 (fun s=>rz s.1);have i:0<e:=ck Sf i9 fun s _=>a1 s.1;have O:∀ s∈Sf,e<=rz s.1:=fun s hs=>b4 Sf 1 (fun s=>rz s.1) hs;let Kbig:Set (V3×(fC k)) :=⋃ s∈Sf,closedBall ((s.1,(0:Fin 2->J)):V3) (2*rz s.1) ×ˢclosedBall (0:Fin k->J) (2*rz s.1);have d:IsCompact Kbig :=Sf.finite_toSet.isCompact_biUnion fun _ _=>(io _ _).prod (io _ _)
 have a:Kbig⊆W:=by
  intro j A;simp only[Kbig,mem_iUnion,kY] at A;rcases A with⟨s,_,hq,ht⟩;exact N s.1 s.2 j.1 hq j.2 ht
 have b:∀ z∈K,∀ q∈closedBall ((z,(0:Fin 2->J)):V3) e,
  ∀ t∈closedBall (0:Fin k->J) e,(q,t)∈Kbig:=by
  intro z hz q hq t ht
  obtain⟨E,bp,b1⟩:=mem_iUnion₂.mp (Y hz)
  let s:J:=E.1;have b2:e<=rz s:=O E bp
  refine mem_iUnion₂.mpr ⟨E,bp,?_,?_⟩
  · rw[jK] at hq ⊢
    have hd:dist ((z,(0:Fin 2->J)):V3) (s,0)<rz s:=by
     simpa[Prod.dist_eq,(a1 s).le] using mem_ball.mp b1
    exact(dist_triangle q (z,0) (s,0)).trans (by linarith)
  · exact js (by linarith) ht
 obtain⟨U,X⟩:=d.exists_bound_of_continuousOn (n.continuousOn.mono a)
 obtain⟨T,Z⟩:=d.exists_bound_of_continuousOn
  ((g.fderiv_of_isOpen B (m:=∞) (by norm_cast)).continuousOn.norm.mono a)
 let M:Q:=max 0 (max U T);have hM:0<=M:=i7 _ _;have y:U<=M:=(i7 _ _).trans (i5 _ _);have u:T<=M:=(i5 _ _).trans (i5 _ _)
 have R:∀ z∈K,∀ q∈closedBall ((z,(0:Fin 2->J)):V3) e,
  ∀ t∈closedBall (0:Fin k->J) e,(q,t)∈W/\‖l (q,t)‖<=M*‖t‖:=by
  intro z hz q hq t ht;have c:∀ s∈closedBall (0:Fin k->J) e,(q,s)∈Kbig :=fun s hs=>b z hz q hq s hs
  refine⟨a (c t ht),?_⟩
  have h0:(0:Fin k->J)∈closedBall 0 e:=k5 i.le
  have D:=(convex_closedBall (0:Fin k->J) e).norm_image_sub_le_of_norm_fderiv_le
   (𝕜 :=Q) (f:=fun s:Fin k->J=>l (q,s)) (C:=M)
   (fun s hs=>(((x.differentiableOn (by simp)).differentiableAt
    (B.mem_nhds (a (c s hs)))).restrictScalars Q).comp s
    ((kT q).prodMk differentiableAt_id))
   (fun s hs=>by
    have hd:=(((x.differentiableOn (by simp)).differentiableAt
     (B.mem_nhds (a (c s hs)))).hasFDerivAt.comp s
     ((i1 q s).prodMk (k8 s))).restrictScalars Q
    rw[show fderiv Q (fun w=>l (q,w)) s=fderiv Q (l∘Prod.mk q) s from rfl,hd.fderiv]
    refine i3 _ hM fun v => ?_
    calc
     ‖D1 (q,s) (0,v)‖<=‖D1 (q,s)‖*‖((0:V3),v)‖:=(D1 (q,s)).le_opNorm _
     _<=M*‖v‖:=by
        rw[Prod.norm_def,jP,max_eq_right (iV v)]
        exact iU
         ((X _ (c s hs)).trans y) (iV v))
   h0 ht
  simpa[G q (a (c 0 h0))] using D
 have S:∀ z∈K,∀ q∈closedBall ((z,(0:Fin 2->J)):V3) e,
  ∀ t∈closedBall (0:Fin k->J) e,‖Dq (q,t)‖<=M*‖t‖:=by
  intro z hz q hq t ht;have c:∀ s∈closedBall (0:Fin k->J) e,(q,s)∈Kbig :=fun s hs=>b z hz q hq s hs;have h0:(0:Fin k->J)∈closedBall 0 e:=k5 i.le
  have D:=(convex_closedBall (0:Fin k->J) e).norm_image_sub_le_of_norm_fderiv_le
   (𝕜 :=Q) (f:=fun s:Fin k->J=>Dq (q,s)) (C:=M)
   (fun s hs=>(((g.differentiableOn (by simp)).differentiableAt
    (B.mem_nhds (a (c s hs)))).restrictScalars Q).comp s
    ((kT q).prodMk differentiableAt_id))
   (fun s hs=>by
    have hd:=(((g.differentiableOn (by simp)).differentiableAt
     (B.mem_nhds (a (c s hs)))).hasFDerivAt.comp s
     ((i1 q s).prodMk (k8 s))).restrictScalars Q
    rw[show fderiv Q (fun w=>Dq (q,w)) s=fderiv Q (Dq∘Prod.mk q) s from rfl,hd.fderiv]
    refine i3 _ hM fun v => ?_
    calc
     ‖D2 (q,s) (0,v)‖<=‖D2 (q,s)‖*‖((0:V3),v)‖:=(D2 (q,s)).le_opNorm _
     _<=M*‖v‖:=by
        rw[Prod.norm_def,jP,max_eq_right (iV v)]
        exact iU
         (((le_abs_self _).trans (by simpa only[Real.norm_eq_abs] using Z _ (c s hs))).trans u) (iV v))
   h0 ht
  simpa[o q (a (c 0 h0))] using D
 refine⟨e,M,i,hM,R,?_⟩
 intro z hz H V F a0 t ht
 have D:=(convex_closedBall ((z,(0:Fin 2->J)):V3) e).norm_image_sub_le_of_norm_fderiv_le
  (𝕜 :=Q) (f:=fun q:V3=>l (q,t)) (C:=M*‖t‖)
  (fun q hq=>(((x.differentiableOn (by simp)).differentiableAt
   (B.mem_nhds (a (b z hz q hq t ht)))).comp q
   (differentiableAt_id.prodMk (kT t))).restrictScalars Q)
  (fun q hq=>by
   have hd:ij J (fun p:V3=>l (p,t)) q :=((x.differentiableOn (by simp)).differentiableAt
     (B.mem_nhds (a (b z hz q hq t ht)))).comp q
     (differentiableAt_id.prodMk (kT t))
   rw[(hd.hasFDerivAt.restrictScalars Q).fderiv]
   refine i3 _ (by positivity) fun v => ?_
   exact((Dq (q,t)).le_opNorm v).trans
    (iU (S z hz q hq t ht) (iV v)))
  a0 V
 exact D
def fH{N:ℕ} (a:Fin N->Bool) (hY:Fin N->Bool->J->Q)
 (G:Fin N->Fin N->J->V3) (α:Fin N) (z:J):V3 :=
 - ∑ b:Fin N,(hY b (a α) z:J) •
  aJ (a b) (a α) (aD (a α) (a b) z) (G α b z)
def ce{N:ℕ} (a:Fin N->Bool) (hY:Fin N->Bool->J->Q)
 (G:Fin N->Fin N->J->V3) (α:Fin N) (z:J):V3 :=
 - ∑ b:Fin N,ay (fderiv Q (hY b (a α)) z) •
  aJ (a b) (a α) (aD (a α) (a b) z) (G α b z)
def cm{N:ℕ} (a:Fin N->Bool) (hY:Fin N->Bool->J->Q)
 (dw:Fin N->J->V3) (z:J):V3 :=
 ∑ b:Fin N,(hY b false z:J) •
  an (a b) false (aD false (a b) z) (dw b (aD false (a b) z))
def eD{N:ℕ} (a:Fin N->Bool) (hY:Fin N->Bool->J->Q)
 (dw:Fin N->J->V3) (α:Fin N) (z:J):V3 :=
 dw α z-if a α=true/\z=0 then 0
  else an false (a α) (aD (a α) false z)
   (cm a hY dw (aD (a α) false z))
def dD{N:ℕ} (a:Fin N->Bool) (pt:Fin N->J) (r1:Fin N->Q)
 (R:Q) (hY:Fin N->Bool->J->Q) (G:Fin N->Fin N->J->V3) (α:Fin N) (z:J):V3 :=
 fH a hY G α z-bE (pt α) (r1 α) (eD a hY (ce a hY G) α) z -
  bD (a α) R (cm a hY (ce a hY G)) z
lemma eA{k:ℕ}
 {X:Type} [iP X] [iY (fC 3) X]
 {E:Type} [iP E] [iY (fC (3+k)) E]
 {B:Type} [iP B] {π:E->B}
 {eB:OpenPartialHomeomorph B (fC k)} {K:B} {r:X->E} {ι:V3->X} {a:J}
 (C:bK k π eB K r ι a) {r1 iI:Q} (iN:0< iI)
 (q:∀ z∈closedBall a r1,∀(u:V3) (t:Fin k->J),‖u‖<=iI->‖t‖<=iI ->(((z+u.1,u.2):V3),t) ∈
   (ball a (2*C.r0)×ˢball 0 (2*C.iH))×ˢball 0 C.iI)
 {j:Set J} (P:IsCompact j) (l:j⊆closedBall a r1)
 {f:J->J} (x:ContinuousOn f j) {M:Set (J×E)} (a1:IsOpen M)
 (h0:∀ z∈j,(f z,C.inv ((z,0),0))∈M) :
 ∃ d>(0:Q),∀ z∈j,∀(u:V3) (t:Fin k->J),‖u‖<=d->‖t‖<=d ->(f z,C.inv ((z+u.1,u.2),t))∈M:=by
 have V:∀ z:J,∃ d>(0:Q),z∈j->∀ w∈j,w∈ball z d ->
  ∀(u:V3) (t:Fin k->J),‖u‖<=d->‖t‖<=d->(f w,C.inv ((w+u.1,u.2),t))∈M:=by
  intro z;by_cases hz:z∈j
  · have R:=q z (l hz) (0:V3) (0:Fin k->J) (by simpa using iN.le) (by simpa using iN.le)
    have D:((z,(0:Fin 2->J)):V3)∈ball a (2*C.r0)×ˢball 0 (2*C.iH):=by simpa using R.1
    have o:(0:Fin k->J)∈ball 0 C.iI:=jE C.iN
    have g:ContinuousAt C.inv ((z,0),0) :=C.gi.continuousOn.continuousAt
      (((isOpen_ball.prod iv).prod iv).mem_nhds
       ⟨D,o⟩)
    obtain⟨U1,U2,a0,m,N,F,v⟩:=mem_nhds_prod_iff'.mp (a1.mem_nhds (h0 z hz))
    obtain⟨p,i,Z⟩:=Metric.mem_nhdsWithin_iff.mp ((x z hz) (a0.mem_nhds m))
    obtain⟨b,a2,T⟩:=Metric.mem_nhds_iff.mp (g.preimage_mem_nhds (N.mem_nhds F))
    let d:Q:=min iI (min (p/2) (b/3))
    refine⟨d,j5 iN (j5 (j4 i) (by positivity)),
     fun _ w U H u t hu ht=>v ⟨?_,T ?_⟩⟩
    · have Y:d<p:=jT ((iw _ _).trans (i6 _ _)) (ln i);exact Z ⟨mem_ball.mpr (i4 (mem_ball.mp H) Y.le),U⟩
    · have c:d<=b/3:=(iw _ _).trans (iw _ _);have hwz':‖w-z‖<b/3:=i4 (by simpa[dist_eq_norm] using H) c
      have aI:‖u.1‖<=b/3:=((i7 _ _).trans hu).trans c;have S:‖u.2‖<=b/3:=((i5 _ _).trans hu).trans c;have ht':‖t‖<b:=jT (ht.trans c) (by linarith)
      rw[iq,kP,max_lt_iff]
      refine⟨?_,by simpa[dist_zero_right] using ht'⟩
      rw[kP,max_lt_iff]
      refine⟨?_,by simpa[dist_zero_right] using jT S (by linarith)⟩
      rw[i0,show w+u.1-z=(w-z)+u.1 by ring]
      exact jT (jM _ _) (by linarith)
  · exact⟨1,i9,fun h=>absurd h hz⟩
 choose dz G e using V
 obtain⟨Sf,A,y⟩:=cL P G
 refine⟨Sf.fold min iI dz,ck Sf iN fun s _=>G s,fun w hw u t hu ht => ?_⟩
 obtain⟨s,L,O⟩:=y w hw
 have n:=b4 Sf iI dz L;exact e s (A s L) w hw O u t (hu.trans n) (ht.trans n)
def f1:(V3 →L[J] V3) →L[Q] (V3 →L[Q] V3) :=kF
  {toFun:=fun A=>A.restrictScalars Q,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
  1 fun A=>by
   rw[jm];exact i3 _ (iV A) fun v=>A.le_opNorm v
lemma bo(c d:Bool) {a:J} (b:a≠0) :
 ContDiffAt Q 1 (fun z:J=>(cg c d z⁻¹).restrictScalars Q) a:=by
 have hi:ContDiffAt Q 1 (fun z:J=>z⁻¹) a :=(((lk:ContDiffAt J ∞ id a).inv b).restrict_scalars Q).of_le (by norm_cast)
 have ht:ContDiffAt Q 1 (cg c d) a⁻¹ :=(((b5 c d ⊤).contDiffAt
   (isOpen_compl_singleton.mem_nhds (jv b))).restrict_scalars Q).of_le (by norm_cast)
 exact f1.contDiff.contDiffAt.comp a (ht.comp a hi)
structure dy where
 m:ℕ
 ρ:Q
 hO:0<ρ
 hX:ρ<=1/4
 side:Fin (m+2)->Bool
 pt:Fin (m+2)->J
 r3:Fin (m+2)->Q
 r1:Fin (m+2)->Q
 gg:∀ α,r3 α<r1 α
 g6:∀ α,0<r1 α
 gk:∀ α:Fin (m+2),side α=if α.1=0 then true else false
 iB:pt ⟨0,by omega⟩=0
 h9:r1 ⟨0,by omega⟩=3*ρ
 iA:r3 ⟨0,by omega⟩=2*ρ
 gh:∀ α,side α=true->α=⟨0,by omega⟩
 gY:∀ α,side α=false->∀ z∈closedBall (pt α) (r3 α),‖z‖<=(9/8)/ρ
 R:Q
 h6:R=2/ρ+2
 h8:10<=R
 gZ:∀ α,side α=false->∀ z∈closedBall (pt α) (r1 α),z∈ball 0 (R-1)
 hY:Fin (m+2)->Bool->J->Q
 gm:∀ α s,ContDiff Q ∞ (hY α s)
 gn:∀ α s z,0<=hY α s z
 g9:∀ s z,∑ α:Fin (m+2),hY α s z=1
 gq:∀ α s₁ s₂ (z:J),(s₁≠s₂->z≠0)->hY α s₂ (aD s₁ s₂ z)=hY α s₁ z
 gw:∀ α s z,hY α s z≠0->(s≠side α->z≠0)/\aD s (side α) z∈ball (pt α) (r3 α)
 ga:∀ α s,side α≠s->∀ ζ∈ball (0:J) ((3/4)*ρ),hY α s ζ=0
 gb:∀ s z,∑ α:Fin (m+2),ay (fderiv Q (hY α s) z)=0
 iJ:Q
 g7:1<=iJ
 iK:∀ α γ,∀ z∈closedBall (pt α) (r1 α),‖ay (fderiv Q (hY γ (side α)) z)‖<=iJ
 K:Fin (m+2)->Fin (m+2)->Set J
 hC:∀ α β,K α β={z∈closedBall (pt α) (r1 α) |
  (side α≠side β->z≠0)/\aD (side α) (side β) z∈closedBall (pt β) (r1 β)}
 hE:∀ α β,∀ z∈K α β,side α≠side β->ρ/2<=‖z‖/\‖z‖<=2/ρ
 hH:∀ α β,∀ z∈K α β,aD (side α) (side β) z∈K β α
 hJ:Q
 gd:1<=hJ
 gf:∀ α,r1 α<=hJ
lemma dk(P:dy) :
 ∀(dw:Fin (P.m+2)->J->V3) (B0:Q),0<=B0 ->(∀ a,ContDiffOn Q 1 (dw a) (ball (P.pt a) (P.r1 a))) ->(∀ a,∀ z∈ball (P.pt a) (P.r1 a),‖dw a z‖<=B0) ->
  (∀ ζ∈ball (0:J) ((3/4)*P.ρ),dw ⟨0,by omega⟩ ζ=0) ->
  ContDiff Q 1 ((cm P.side P.hY) dw) ∧
  (∀ z,z∉ball (0:J) (P.R-1)->(cm P.side P.hY) dw z=0) ∧
  (∀ z,‖(cm P.side P.hY) dw z‖<=((2/P.ρ)^2*(max ((P.ρ/2)^2)⁻¹ (2/P.ρ)))*B0) ∧
  (∀ α,ContDiffOn Q 1 ((eD P.side P.hY) dw α) (ball (P.pt α) (P.r1 α))) ∧
  (∀ α,∀ z∈ball (P.pt α) (P.r1 α),‖(eD P.side P.hY) dw α z‖<=(1+((2/P.ρ)^2*(max ((P.ρ/2)^2)⁻¹ (2/P.ρ)))^2)*B0):=by
 rcases P with⟨m,ρ,hO,hX,side,pt,r3,r1,gg,g6,gk,iB,h9,iA,gh,gY,R,h6,h8,gZ,hY,gm,gn,g9,gq,gw,ga,gb,iJ,g7,iK,K,hC,hE,hH,hJ,gd,gf⟩
 let N:ℕ:=m+2;let o:Q:=ρ/2;let p:Q:=2/ρ;have k:0<o:=j4 hO;have j:1<=p:=by dsimp[p];rw[one_le_div hO];linarith
 let M_M:Q:=max (o^2)⁻¹ p;let M_N:Q:=p^2*M_M;have G:1<=M_M:=j.trans (i5 _ _);have u:1<=M_N:=one_le_mul_of_one_le_of_one_le (by nlinarith) G
 have b2:∀ α a (z:J),z∈K α a->∀ v:V3,‖aJ (side α) (side a) z v‖<=M_M*‖v‖:=fun α a z hz v =>be _ _ k j (fun h=>(hE α a z hz h).1) (fun h=>(hE α a z hz h).2) v;have ch:∀ α a (z:J),z∈K α a->∀ v:V3,‖an (side α) (side a) z v‖<=M_N*‖v‖:=fun α a z hz v =>b8 _ _ k j (fun h=>(hE α a z hz h).1) (fun h=>(hE α a z hz h).2) v
 have T:∀ α γ z,z∈closedBall (pt α) (r1 α)->hY γ (side α) z≠0->z∈K α γ :=fun α γ z hz b0=>by rw[hC];exact⟨hz,(gw γ (side α) z b0).1,
   iO (ic (gg γ).le (gw γ (side α) z b0).2)⟩
 let K_dw:Q:=(N:Q)*iJ*M_M;let K_op:Q:=M_M+(3*hJ*(1+M_N^2)+6*R^2*M_N)*K_dw+1;let dz:=fH side hY;let cE:=ce side hY;let l:=cm side hY;let aI:=eD side hY;let cP:=dD side pt r1 R hY;intro dw B0 bt r C B
 have E:∀ a,ContDiff Q 1 (fun z=>(hY a false z:J) •
  an (side a) false (aD false (side a) z) (dw a (aD false (side a) z))):=by
  intro a;rw[km];intro b
  by_cases hz:(false≠side a->b≠0) ∧
   aD false (side a) b∈ball (pt a) (r1 a)
  · have U:ContDiffAt Q 1 (fun z=>(hY a false z:J)) b :=
     ofRealCLM.contDiff.contDiffAt.comp b ((gm a false).of_le (by norm_cast)).contDiffAt
    by_cases e:side a=false
    · simp only[aD,an,e,↓reduceIte] at hz ⊢;exact U.smul ((r a).contDiffAt (isOpen_ball.mem_nhds hz.2))
    · have d:side a=true:=by simpa using e
      have f:b≠0:=hz.1 (by simp[d])
      have g:ContDiffAt Q 1 (fun z:J=>z⁻¹) b :=(((lk:ContDiffAt J ∞ id b).inv f).restrict_scalars Q).of_le (by norm_cast)
      have n:ContDiffAt Q 1 (fun z:J => -((iz J z⁻¹)^2)) b :=((conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp b g).pow 2).neg
      have V:ContDiffAt Q 1 (fun z=>dw a z⁻¹) b :=((r a).contDiffAt (isOpen_ball.mem_nhds
        (by simpa[aD,d] using hz.2))).comp b g
      have Y:=U.smul (n.smul ((bo true false f).clm_apply V))
      exact Y.congr_of_eventuallyEq
       (iT (isOpen_compl_singleton.mem_nhds f) fun z (_:z≠0)=>by
        dsimp;simp only[d,ir,↓reduceIte,aD,au Bool.false_ne_true.symm,b3,neg_smul])
  · have c1:b∉closure {x | hY a false x≠0}:=fun D=>hz (by
     by_cases e:side a=false
     · have S:b∈closedBall (pt a) (r3 a) :=closure_minimal (fun x hx=>iO
         (by simpa[aD,e] using(gw a false x hx).2)) jZ D
       exact⟨fun h=>absurd e.symm h,by simpa[aD,e] using ii (gg a) S⟩
     · have d:side a=true:=by simpa using e
       have i:=gh a d
       have S:(2*ρ)⁻¹<=‖b‖/\b⁻¹∈closedBall (pt a) (r3 a) :=closure_minimal (fun x hx=>by
         have h1:=(gw a false x hx).1 (by simp[d])
         have h2:x⁻¹∈ball (pt a) (r3 a):=by simpa[aD,d] using(gw a false x hx).2
         have c2:‖x⁻¹‖<2*ρ:=by rwa[i,iq,iB,iA,iQ] at h2
         exact⟨by rw[inv_le_comm₀ (by positivity) (norm_pos_iff.mpr h1)];simpa using c2.le,
          iO h2⟩)
         (bJ (by positivity) jZ) D
       have f:b≠0:=fun h=>by
        rw[h,jP] at S;linarith [inv_pos.mpr (by positivity:(0:Q)<2*ρ)]
       exact⟨fun _=>f,by simpa[aD,d] using ii (gg a) S.2⟩)
    exact(kG (c:=(0:V3))).congr_of_eventuallyEq
     (iT (isClosed_closure.isOpen_compl.mem_nhds c1) fun z H=>by
      have h0:hY a false z=0:=by_contra fun h=>H (subset_closure h)
      simp[h0])
 have A:ContDiff Q 1 (l dw):=ContDiff.sum fun a _=>E a
 have s:∀ z,z∉ball (0:J) (R-1)->l dw z=0:=by
  intro z hz;refine j6 fun a _ => ?_
  by_cases t:hY a false z=0
  · simp[t]
  · obtain⟨h1,h2⟩:=gw a false z t
    by_cases e:side a=false
    · exact absurd (gZ a e z (iO (ic (gg a).le
       (by simpa[aD,e] using h2)))) hz
    · have d:side a=true:=by simpa using e
      have i:=gh a d;rw[i];have f:z≠0:=h1 (by simp[d])
      have H:R-1<=‖z‖:=by simpa[mem_ball,dist_zero_right] using hz
      have cs:z⁻¹∈ball (0:J) ((3/4)*ρ):=by
       rw[iq,iQ,jO];rw[inv_lt_comm₀ (norm_pos_iff.mpr f) (by positivity)]
       refine i4 ?_ H
       rw[h6];have dm:(((3/4)*ρ)⁻¹:Q)<2/ρ:=by
        rw[show((3/4)*ρ)⁻¹=(4/3)/ρ by field_simp]
        exact lI (by norm_num) hO
       have d1:2/ρ+2<=max (2/ρ+2) (Finset.univ.fold max 0 (fun α:Fin N=>‖pt α‖+r1 α+2)) :=i7 _ _;linarith
      have a1:dw ⟨0,by omega⟩ z⁻¹=0:=B z⁻¹ cs
      simp only[aD,gk,↓reduceIte,ir,a1,ci,ku]
 have w:∀ z,‖l dw z‖<=M_N*B0:=by
  intro z
  have X:∀ a:Fin N,‖(hY a false z:J)•an (side a) false (aD false (side a) z) (dw a (aD false (side a) z))‖<=hY a false z*(M_N*B0):=by
   intro a
   by_cases t:hY a false z=0
   · simp only[t,ofReal_zero,kl,jP,ly,le_refl]
   · rw[j2,norm_real,kK (gn a false z)]
     refine iS ?_ (gn a false z)
     obtain⟨h1,h2⟩:=gw a false z t
     have y:‖dw a (aD false (side a) z)‖<=B0 :=C a _ (ic (gg a).le h2)
     by_cases e:side a=false
     · simp only[aD,an,e,↓reduceIte] at y ⊢;exact y.trans (le_mul_of_one_le_left bt u)
     · have d:side a=true:=by simpa using e
       have i:=gh a d;have f:z≠0:=h1 (by simp[d])
       have ct:‖z⁻¹‖<2*ρ:=by
        have : z⁻¹∈ball (pt a) (r3 a):=by simpa[aD,d] using h2
        rwa[i,iq,iB,iA,iQ] at this
       by_cases O:‖z⁻¹‖<(3/4)*ρ
       · have h0:dw a z⁻¹=0:=by
          rw[i];exact B z⁻¹ (by rwa[iq,iQ])
         simp[aD,d,h0,ci];positivity
       · push Not at O;have ha:o<=‖z⁻¹‖:=by dsimp[o];linarith
         have hb:‖z⁻¹‖<=p:=by
          refine ct.le.trans ?_;dsimp[p]
          rw[le_div_iff₀ hO];nlinarith [hX]
         simpa[aD,d] using
          (b8 true false k j (fun _=>ha) (fun _=>hb) _).trans
           (iS y (by positivity))
  exact((k2 _ _).trans (kv fun a _=>X a)).trans (by rw[←ko,g9,jm])
 have a0:∀ α,ContDiffOn Q 1 (aI dw α) (ball (pt α) (r1 α)):=by
  intro α;refine(r α).sub fun b c0=>lx ?_
  by_cases M:side α=false
  · simpa[M,aD,an] using A.contDiffAt
  · have q:side α=true:=by simpa using M
    by_cases f:b=0
    · subst f;have cB:(0:Q)<(R-1)⁻¹:=inv_pos.mpr (by linarith [h8])
      exact(kG (c:=(0:V3))).congr_of_eventuallyEq
       (iT (jF (0:J) cB) fun z hz=>by
        by_cases L:z=0
        · simp[q,L]
        · have bI:z⁻¹∉ball (0:J) (R-1):=by
           rw[iq,iQ,jO,not_lt];rw[le_inv_comm₀ (by linarith [h8]) (norm_pos_iff.mpr L)]
           exact(by simpa[mem_ball,dist_zero_right] using hz:‖z‖<(R-1)⁻¹).le
          have bp:cm side hY dw z⁻¹=0:=s z⁻¹ bI
          dsimp;simp only[q,L,and_false,↓reduceIte,aD,jV];rw[bp,ci])
    · have g:ContDiffAt Q 1 (fun z:J=>z⁻¹) b :=
       (((lk:ContDiffAt J ∞ id b).inv f).restrict_scalars Q).of_le (by norm_cast)
      have n:ContDiffAt Q 1 (fun z:J => -((iz J z⁻¹)^2)) b :=((conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp b g).pow 2).neg;have h1:=bo false true f;have Y:=n.smul (h1.clm_apply (A.contDiffAt.comp b g))
      exact Y.congr_of_eventuallyEq
       (iT (isOpen_compl_singleton.mem_nhds f)
        fun z (hz:z≠0)=>by
         dsimp;simp only[q,hz,and_false,↓reduceIte,aD,jV,au jY,b3];rfl)
 have a2:∀ α,∀ z∈ball (pt α) (r1 α),‖aI dw α z‖<=(1+M_N^2)*B0:=by
  intro α z hz
  refine(lT _ _).trans ?_
  suffices h2:‖if side α=true/\z=0 then(0:V3)
   else an false (side α) (aD (side α) false z)
    (l dw (aD (side α) false z))‖<=M_N^2*B0 by
   have h1:=C α z hz;linarith
  split_ifs with h0
  · simp only[jP];positivity
  · by_cases M:side α=false
    · simp only[M,aD,an,↓reduceIte]
      exact(w z).trans (iU (by nlinarith [u]) bt)
    · have q:side α=true:=by simpa using M
      have f:z≠0:=fun h=>h0 ⟨q,h⟩;have b1:=gh α q;subst b1;simp only[aD,gk,jV,↓reduceIte]
      by_cases F:2/ρ<=‖z⁻¹‖
      · have Z:l dw z⁻¹=0:=by
         refine j6 fun a _ => ?_
         by_cases t:hY a false z⁻¹=0
         · simp[t]
         · obtain⟨_,D⟩:=gw a false z⁻¹ t
           by_cases e:side a=false
           · have d0:=gY a e z⁻¹
              (iO (by simpa[aD,e] using D))
             linarith [lI (show(9/8:Q)<2 by norm_num) hO]
           · have i:=gh a (by cases hb:side a;exact absurd hb e;rfl)
             rw[i]
             have L:z∈ball (0:J) ((3/4)*ρ):=by
              rw[iq,iQ]
              rw[jO,le_inv_comm₀ (by positivity) (norm_pos_iff.mpr f),
               inv_div] at F
              linarith
             have a1:dw ⟨0,by omega⟩ z=0:=B z L
             simp only[aD,gk,↓reduceIte,ir,inv_inv,a1,ci,ku]
        rw[Z,ci,jP];positivity
      · push Not at F
        have cx:o<=‖z⁻¹‖:=by
         have H:‖z‖<3*ρ:=by rw[iq,iB,h9,iQ] at hz;exact hz
         rw[jO,le_inv_comm₀ k (norm_pos_iff.mpr f)]
         refine H.le.trans ?_
         simp only[o];rw[inv_div,le_div_iff₀ hO];nlinarith [hO,hX]
        calc
         ‖an false true z⁻¹ (l dw z⁻¹)‖
         ≤ M_N*‖l dw z⁻¹‖ :=b8 false true k j (fun _=>cx) (fun _=>F.le) _
         _<=M_N*(M_N*B0):=iS (w z⁻¹) (by positivity)
         _=M_N^2*B0:=by ring
 exact⟨A,s,w,a0,a2⟩
lemma ed(P:dy) :
 ∀(G:Fin (P.m+2)->Fin (P.m+2)->J->V3) (E:Q),0<=E ->(∀ α,G α α=fun _=>0) ->(∀ α a,∀ z∈P.K α a,‖G α a z‖<=E) ->(∀ α a,∀ z∈ball (P.pt α) (P.r1 α),z∈P.K α a->ij J (G α a) z) ->(∀ α,ContDiffOn Q 1 (ce P.side P.hY G α) (ball (P.pt α) (P.r1 α))) ∧
  (∀ α,∀ z∈ball (P.pt α) (P.r1 α),‖ce P.side P.hY G α z‖<=(((P.m+2:ℕ):Q)*P.iJ*max ((P.ρ/2)^2)⁻¹ (2/P.ρ))*E) ∧
  (∀ L∈ball (0:J) ((3/4)*P.ρ),ce P.side P.hY G ⟨0,by omega⟩ L=0):=by
 rcases P with⟨m,ρ,hO,hX,side,pt,r3,r1,gg,g6,gk,iB,h9,iA,gh,gY,R,h6,h8,gZ,hY,gm,gn,g9,gq,gw,ga,gb,iJ,g7,iK,K,hC,hE,hH,hJ,gd,gf⟩
 let N:ℕ:=m+2;let D:Q:=ρ/2;let u:Q:=2/ρ;have F:0<D:=j4 hO;have k:1<=u:=by dsimp[u];rw[one_le_div hO];linarith
 let M_M:Q:=max (D^2)⁻¹ u;have X:1<=M_M:=k.trans (i5 _ _);have r:∀ α T (z:J),z∈K α T->∀ v:V3,‖aJ (side α) (side T) z v‖<=M_M*‖v‖:=fun α T z hz v =>be _ _ F k (fun h=>(hE α T z hz h).1) (fun h=>(hE α T z hz h).2) v;let K_dw:Q:=(N:Q)*iJ*M_M;let g:=ce side hY;intro G E b0 s O o
 have x:∀ α,ContDiffOn Q 1 (g G α) (ball (pt α) (r1 α)):=by
  intro α;refine(k9 fun a _ => ?_).neg
  intro d H;refine lx ?_
  have C:ContDiff Q 1 (fun z=>ay (fderiv Q (hY a (side α)) z)):=by
   have hf:ContDiff Q 1 (fderiv Q (hY a (side α))) :=((gm a (side α)).fderiv_right (m:=∞) (by norm_cast)).of_le (by norm_cast)
   unfold ay
   exact contDiff_const.mul ((ofRealCLM.contDiff.comp (hf.clm_apply iX)).add
    (contDiff_const.mul (ofRealCLM.contDiff.comp (hf.clm_apply iX))))
  by_cases hz:(side α≠side a->d≠0) ∧
   aD (side α) (side a) d∈closedBall (pt a) (r3 a)
  · have y:∀ᶠ z in 𝓝 d,ij J (G α a) z:=by
     have ho:{z∈ball (pt α) (r1 α) | (side α≠side a->z≠0) ∧
      aD (side α) (side a) z∈ball (pt a) (r1 a)} ∈ 𝓝 d:=by
      refine inter_mem (isOpen_ball.mem_nhds H) ?_
      by_cases hs:side α=side a
      · have a2:d∈closedBall (pt a) (r3 a):=by simpa[aD,hs] using hz.2
        simp only[hs,ne_eq,not_true_eq_false,IsEmpty.forall_iff,true_and,aD,↓reduceIte];exact isOpen_ball.mem_nhds (ii (gg a) a2)
      · have e:d≠0:=hz.1 hs
        filter_upwards[isOpen_compl_singleton.mem_nhds e,(continuousAt_inv₀ e).preimage_mem_nhds (isOpen_ball.mem_nhds
          (ii (gg a)
           (by simpa[aD,hs] using hz.2)))] with z h1 h2
        exact⟨fun _=>h1,by simpa[aD,hs] using h2⟩
     filter_upwards[ho] with z ⟨h1,h2,h3⟩
     have B:z∈K α a:=by rw[hC];exact⟨iO h1,h2,iO h3⟩
     exact o α a z h1 B
    obtain⟨U0,f,b,q⟩:=_root_.mem_nhds_iff.mp y
    have Y:ContDiffAt Q 1 (G α a) d :=(((show DifferentiableOn J (G α a) U0 from fun w hw =>(f hw).differentiableWithinAt).contDiffOn b (n:=1)).contDiffAt
      (b.mem_nhds q)).restrict_scalars Q
    refine C.contDiffAt.smul ?_
    by_cases hs:side α=side a
    · simpa[aJ,hs.symm] using Y
    · have e:d≠0:=hz.1 hs;have h1:=bo (side a) (side α) e
      exact(h1.clm_apply Y).congr_of_eventuallyEq
       (iT (isOpen_compl_singleton.mem_nhds e) fun z (_:z≠0)=>by
        dsimp;simp only[aD,hs,↓reduceIte,b3])
  · have l:∀ᶠ z in 𝓝 d,hY a (side α) z=0:=by
     by_cases hs:side α=side a
     · filter_upwards[isClosed_closedBall.isOpen_compl.mem_nhds
        (by simpa[hs,aD] using hz)] with z hnz
       by_contra i;exact hnz (iO
        (by simpa[hs,aD] using(gw a (side α) z i).2))
     · by_cases e:d=0
       · subst e
         filter_upwards[jF 0 (by positivity:0<(3/4)*ρ)] with z aI
         simp[ga a (side α) (Ne.symm hs) z aI]
       · filter_upwards[isOpen_compl_singleton.mem_nhds e,(continuousAt_inv₀ e).preimage_mem_nhds
           (isClosed_closedBall.isOpen_compl.mem_nhds
            (by simpa[hs,e,aD] using hz))] with z _ h2
         by_contra i;exact h2 (iO
          (by simpa[hs,aD] using(gw a (side α) z i).2))
    have a0:∀ᶠ z in 𝓝 d,ay (fderiv Q (hY a (side α)) z)=0:=by
     obtain⟨U0,f,b,q⟩:=_root_.mem_nhds_iff.mp l
     filter_upwards[b.mem_nhds q] with z bp
     have : fderiv Q (hY a (side α)) z=0 :=((i1 (0:Q) z).congr_of_eventuallyEq
       (iT (b.mem_nhds bp) fun w hw=>f hw)).fderiv
     simp[this,ay]
    exact(kG (c:=(0:V3))).congr_of_eventuallyEq
     (a0.mono fun z h0=>by simp[h0])
 have A:∀ α,∀ z∈ball (pt α) (r1 α),‖g G α z‖<=K_dw*E:=by
  intro α z hz;dsimp only[g,ce];rw[kU];have V:=iO hz
  calc
   ‖∑ a:Fin N,ay (fderiv Q (hY a (side α)) z) •
    aJ (side a) (side α) (aD (side α) (side a) z) (G α a z)‖
   ≤ ∑ bt:Fin N,iJ*(M_M*E):=by
      refine(k2 _ _).trans (kv fun a _ => ?_)
      by_cases hd:ay (fderiv Q (hY a (side α)) z)=0
      · simp only[hd,kl,jP];positivity
      · have B:z∈K α a:=by
         rw[hC];refine⟨V,?_,?_⟩
         · by_contra j;push Not at j
           rcases j with⟨hs,rfl⟩
           have t:∀ᶠ w in 𝓝 (0:J),hY a (side α) w=0 :=iT (jF 0 (by positivity:0<(3/4)*ρ))
             fun w hw=>ga a (side α) (Ne.symm hs) w hw
           have S:fderiv Q (hY a (side α)) 0=0 :=((i1 (0:Q) 0).congr_of_eventuallyEq t).fderiv;exact hd (by simp[S,ay])
         · by_contra j
           have p:aD (side α) (side a) z∉closedBall (pt a) (r3 a) :=fun h=>j (js (gg a).le h)
           have t:∀ᶠ w in 𝓝 z,hY a (side α) w=0:=by
            by_cases hs:side α=side a
            · filter_upwards[isClosed_closedBall.isOpen_compl.mem_nhds
               (by simpa[hs,aD] using p)] with w hw
              by_contra i;exact hw (iO
               (by simpa[hs,aD] using(gw a (side α) w i).2))
            · have e:z≠0:=by
               rintro rfl
               have l:∀ᶠ w in 𝓝 (0:J),hY a (side α) w=0 :=iT (jF 0 (by positivity:0<(3/4)*ρ))
                 fun w hw=>ga a (side α) (Ne.symm hs) w hw
               exact hd (by
                simp[((hasFDerivAt_const (0:Q) 0).congr_of_eventuallyEq
                l).fderiv,ay])
              filter_upwards[(continuousAt_inv₀ e).preimage_mem_nhds
               (isClosed_closedBall.isOpen_compl.mem_nhds
                (by simpa[hs,aD] using p))] with w hw
              by_contra i;exact hw (iO
               (by simpa[hs,aD] using(gw a (side α) w i).2))
           exact hd (by
            simp[((hasFDerivAt_const (0:Q) z).congr_of_eventuallyEq
            t).fderiv,ay])
        rw[j2]
        exact mul_le_mul (iK α a z V)
         ((r a α _ (hH α a z B) _).trans
          (iS (O α a z B) (by positivity)))
         (iV _) (by positivity)
   _=K_dw*E:=by simp[K_dw,Finset.sum_const,mul_assoc]
 have M:∀ L∈ball (0:J) ((3/4)*ρ),g G ⟨0,by omega⟩ L=0:=by
  intro L a1;simp only[g,ce,neg_eq_zero]
  refine j6 fun a _ => ?_
  by_cases Z:a.1=0
  · have : a=⟨0,by omega⟩:=kp Z
    rw[this];simp[s,eR]
  · have t:∀ᶠ w in 𝓝 L,hY a true w=0 :=
     iT (isOpen_ball.mem_nhds a1) (ga a true (by rw[gk,if_neg Z];exact jY))
    have S:fderiv Q (hY a true) L=0 :=((i1 (0:Q) L).congr_of_eventuallyEq t).fderiv;simp[gk,S,ay]
 have U:0<=K_dw*E:=by positivity
 exact⟨x,A,M⟩
lemma fZ(P:dy) :
 ∀(G:Fin (P.m+2)->Fin (P.m+2)->J->V3) (f:Q),0<=f ->(∀ α,G α α=fun _=>0) ->(∀ α a,ContinuousOn (G α a) (P.K α a)) ->(∀ α a,∀ z∈P.K α a,‖G α a z‖<=f) ->(∀ α a,∀ z∈ball (P.pt α) (P.r1 α),z∈P.K α a ->ij J (G α a) z) ->(∀ α,ContinuousOn ((dD P.side P.pt P.r1 P.R P.hY) G α) (closedBall (P.pt α) (P.r1 α))) ∧
  (∀ α,DifferentiableOn J ((dD P.side P.pt P.r1 P.R P.hY) G α) (ball (P.pt α) (P.r1 α))) ∧
  (∀ α,∀ z∈closedBall (P.pt α) (P.r1 α),‖(dD P.side P.pt P.r1 P.R P.hY) G α z‖<=((max ((P.ρ/2)^2)⁻¹ (2/P.ρ))+(3*P.hJ*(1+((2/P.ρ)^2*(max ((P.ρ/2)^2)⁻¹ (2/P.ρ)))^2)+6*P.R^2*((2/P.ρ)^2*(max ((P.ρ/2)^2)⁻¹ (2/P.ρ))))*(((P.m+2:ℕ):Q)*P.iJ*(max ((P.ρ/2)^2)⁻¹ (2/P.ρ)))+1)*f):=by
 have r:=ed P;have t:=dk P;rcases P with⟨m,ρ,hO,hX,side,pt,r3,r1,gg,g6,gk,iB,h9,iA,gh,gY,R,h6,h8,gZ,hY,gm,gn,g9,gq,gw,ga,gb,iJ,g7,iK,K,hC,hE,hH,hJ,gd,gf⟩
 let N:ℕ:=m+2;let a1:Q:=ρ/2;let u:Q:=2/ρ;have X:0<a1:=j4 hO;have q:1<=u:=by dsimp[u];rw[one_le_div hO];linarith
 let M_M:Q:=max (a1^2)⁻¹ u;let M_N:Q:=u^2*M_M;have O:1<=M_M:=q.trans (i5 _ _);have e0:1<=M_N:=one_le_mul_of_one_le_of_one_le (by nlinarith) O
 have F:∀ α A (z:J),z∈K α A->∀ v:V3,‖aJ (side α) (side A) z v‖<=M_M*‖v‖:=fun α A z hz v =>be _ _ X q (fun h=>(hE α A z hz h).1) (fun h=>(hE α A z hz h).2) v;have ev:∀ α A (z:J),z∈K α A->∀ v:V3,‖an (side α) (side A) z v‖<=M_N*‖v‖:=fun α A z hz v =>b8 _ _ X q (fun h=>(hE α A z hz h).1) (fun h=>(hE α A z hz h).2) v
 have o:∀ α a z,z∈closedBall (pt α) (r1 α)->hY a (side α) z≠0->z∈K α a :=fun α a z hz i=>by rw[hC];exact⟨hz,(gw a (side α) z i).1,
   iO (ic (gg a).le (gw a (side α) z i).2)⟩
 let K_dw:Q:=(N:Q)*iJ*M_M;let K_op:Q:=M_M+(3*hJ*(1+M_N^2)+6*R^2*M_N)*K_dw+1;let Y:=fH side hY;let e:=ce side hY;let aI:=cm side hY;let cB:=eD side hY;let c1:=dD side pt r1 R hY;intro G f cE H C U l
 have S:∀ α a,ContinuousOn (fun z=>(hY a (side α) z:J) •
   aJ (side a) (side α) (aD (side α) (side a) z) (G α a z))
   (closedBall (pt α) (r1 α)):=by
  intro α a b j
  by_cases hz:(side α≠side a->b≠0) ∧
   aD (side α) (side a) b∈closedBall (pt a) (r3 a)
  · have x:b∈K α a:=(hC α a).symm ▸
     ⟨j,hz.1,js (gg a).le hz.2⟩
    have cP:ContinuousWithinAt (fun z=>(hY a (side α) z:J))
     (closedBall (pt α) (r1 α)) b :=
     (continuous_ofReal.comp (gm a (side α)).continuous).continuousWithinAt
    have b1:∀ᶠ z in 𝓝[closedBall (pt α) (r1 α)] b,z∈K α a:=by
     have ho:{z:J | (side α≠side a->z≠0) ∧
      aD (side α) (side a) z∈ball (pt a) (r1 a)} ∈ 𝓝 b:=by
      by_cases hs:side α=side a
      · simp only[hs,ne_eq,not_true_eq_false,IsEmpty.forall_iff,true_and,aD,↓reduceIte];have eB:b∈closedBall (pt a) (r3 a):=by simpa[aD,hs] using hz.2
        exact isOpen_ball.mem_nhds (ii (gg a) eB)
      · have c:b≠0:=hz.1 hs
        filter_upwards[isOpen_compl_singleton.mem_nhds c,(continuousAt_inv₀ c).preimage_mem_nhds
          (isOpen_ball.mem_nhds
           (ii (gg a)
            (by simpa[aD,hs] using hz.2)))] with z h1 h2
        exact⟨fun _=>h1,by simpa[aD,hs] using h2⟩
     filter_upwards[self_mem_nhdsWithin,nhdsWithin_le_nhds ho] with z h1 h2
     rw[hC];exact⟨h1,h2.1,iO h2.2⟩
    have ch:ContinuousWithinAt (G α a) (closedBall (pt α) (r1 α)) b :=((C α a b x).mono_of_mem_nhdsWithin b1)
    refine cP.smul ?_
    by_cases hs:side α=side a
    · simpa[aJ,hs.symm] using ch
    · have c:b≠0:=hz.1 hs
      have e4:ContinuousAt (fun z:J=>cg (side a) (side α) z⁻¹) b :=((b5 (side a) (side α) 1).continuousOn.continuousAt
        (isOpen_compl_singleton.mem_nhds (jv c))).comp (continuousAt_inv₀ c)
      simpa[aD,hs,b3] using e4.continuousWithinAt.clm_apply ch
  · have g:∀ᶠ z in 𝓝 b,hY a (side α) z=0:=by
     have ho:IsOpen {z:J | ¬((side α≠side a->z≠0) ∧
      aD (side α) (side a) z∈closedBall (pt a) (r3 a))}:=by
      refine(?_:IsClosed _).isOpen_compl
      by_cases hs:side α=side a
      · simp only[hs,ne_eq,not_true_eq_false,IsEmpty.forall_iff,true_and,aD,↓reduceIte];exact jZ
      · refine isClosed_iff_clusterPt.mpr fun z eL => ?_
        have e9:∀ w,(side α≠side a->w≠0) ∧
         aD (side α) (side a) w∈closedBall (pt a) (r3 a) ->
         (8/9)*ρ<=‖w‖:=by
         intro w ⟨hw0,hwm⟩;have ct:=norm_pos_iff.mpr (hw0 hs)
         by_cases c2:side a=false
         · have T:=gY a c2 w⁻¹ (by simpa[aD,hs] using hwm)
           rw[jO,inv_le_comm₀ ct (by positivity)] at T
           calc
            (8/9)*ρ=1/((9/8)/ρ):=by field_simp [hO.ne']
            _<=‖w‖:=by simpa[one_div] using T
         · have cx:=gh a (by simpa using c2)
           have T:‖w⁻¹‖<=2*ρ:=by
            have h1:w⁻¹∈closedBall (pt a) (r3 a):=by simpa[aD,hs] using hwm
            rwa[cx,jK,iB,iA,iQ] at h1
           rw[jO,inv_le_comm₀ ct (by positivity)] at T
           refine jl ?_ T
           rw[le_inv_comm₀ (by positivity) (by positivity),←lL,le_div_iff₀ (by positivity)];nlinarith [hO,hX]
        have hcl':IsClosed {w:J | (8/9)*ρ<=‖w‖/\w⁻¹∈closedBall (pt a) (r3 a)} :=bJ (by positivity) jZ
        have d1:(8/9)*ρ<=‖z‖/\z⁻¹∈closedBall (pt a) (r3 a) :=isClosed_iff_clusterPt.mp hcl' z (eL.mono (principal_mono.mpr fun w hw =>⟨e9 w hw,by simpa[aD,hs] using hw.2⟩))
        have c:z≠0:=fun h=>by rw[h,jP] at d1;linarith
        exact⟨fun _=>c,by simpa[aD,hs] using d1.2⟩
     filter_upwards[ho.mem_nhds hz] with z bt
     by_contra i
     exact bt ⟨(gw a (side α) z i).1,iO (gw a (side α) z i).2⟩
    exact((ki:ContinuousWithinAt (fun _:J=>(0:V3)) _ _)).congr_of_eventuallyEq
     (nhdsWithin_le_nhds (g.mono fun z (h0:hY a (side α) z=0)=>by dsimp;simp only[h0,kl]))
     (by have h0:hY a (side α) b=0:=g.self_of_nhds;dsimp;simp only[h0,kl])
 have E:∀ α,ContinuousOn (Y G α) (closedBall (pt α) (r1 α)) :=fun α=>(continuousOn_finsetSum Finset.univ fun a _=>S α a).neg
 have D:∀ α,∀ z∈ball (pt α) (r1 α),
  ∃ L:J →L[Q] V3,HasFDerivAt (Y G α) L z/\bk L=e G α z:=by
  intro α b j
  have b0:∀ a:Fin N,∃ L:J →L[Q] V3,HasFDerivAt (fun z=>(hY a (side α) z:J) •
    aJ (side a) (side α) (aD (side α) (side a) z) (G α a z)) L b ∧
   bk L=ay (fderiv Q (hY a (side α)) b) •
    aJ (side a) (side α) (aD (side α) (side a) b) (G α a b):=by
   intro a
   by_cases hz:(side α≠side a->b≠0) ∧
    aD (side α) (side a) b∈closedBall (pt a) (r3 a)
   · have x:b∈K α a:=(hC α a).symm ▸
      ⟨iO j,hz.1,js (gg a).le hz.2⟩
     have cs:ij J (G α a) b:=l α a b j x
     have d0:ij J (fun z =>
      aJ (side a) (side α) (aD (side α) (side a) z) (G α a z)) b:=by
      by_cases hs:side α=side a
      · simpa[aJ,hs.symm] using cs
      · have c:b≠0:=hz.1 hs
        have eK:ij J (fun z:J=>cg (side a) (side α) z⁻¹) b :=(((b5 (side a) (side α) 1).differentiableOn
          one_ne_zero).differentiableAt
          (isOpen_compl_singleton.mem_nhds (jv c))).comp b
          (differentiableAt_inv c)
        simpa[aD,hs,b3] using eK.clm_apply cs
     obtain⟨Lf,e6,e8⟩:=dV d0
     obtain⟨L,hL,hd⟩:=dK
      (((gm a (side α)).differentiable (by simp) b).hasFDerivAt) e6
     rw[e8,ku,kq] at hd
     exact⟨L,hL,hd⟩
   · have a2:∀ᶠ z in 𝓝 b,hY a (side α) z=0:=by
      by_cases hs:side α=side a
      · have g:b∉closedBall (pt a) (r3 a):=by simpa[hs,aD] using hz
        filter_upwards[isClosed_closedBall.isOpen_compl.mem_nhds g] with z bt
        by_contra i
        exact bt (iO
         (by simpa[hs,aD] using(gw a (side α) z i).2))
      · by_cases c:b=0
        · subst c
          filter_upwards[jF 0 (by positivity:0<(3/4)*ρ)] with z e3
          simp[ga a (side α) (Ne.symm hs) z e3]
        · have g:b⁻¹∉closedBall (pt a) (r3 a):=by
           simpa[hs,c,aD] using hz
          filter_upwards[isOpen_compl_singleton.mem_nhds c,(continuousAt_inv₀ c).preimage_mem_nhds
            (isClosed_closedBall.isOpen_compl.mem_nhds g)] with z h1 h2
          by_contra i
          exact h2 (iO
           (by simpa[hs,aD] using(gw a (side α) z i).2))
     have bp:fderiv Q (hY a (side α)) b=0 :=((i1 (0:Q) b).congr_of_eventuallyEq a2).fderiv
     exact⟨0,(i1 (0:V3) b).congr_of_eventuallyEq
      (a2.mono fun z h0=>by simp[h0]),by simp[bp,ay,bk]⟩
  choose dw d3 dz using b0
  have V:HasFDerivAt (fun z=>∑ a:Fin N,(hY a (side α) z:J)•aJ (side a) (side α) (aD (side α) (side a) z) (G α a z)) (∑ a:Fin N,dw a) b :=HasFDerivAt.fun_sum fun a _=>d3 a
  exact⟨- ∑ a,dw a,V.neg,by dsimp only[e,ce];rw[fy,fz];congr 1;exact iu rfl fun a _=>dz a⟩
 have y:0<=K_dw*f:=by positivity
 obtain⟨Z,a0,b2⟩:=r G f cE H U l
 obtain⟨B,n,p,M,s⟩ :=t (e G) (K_dw*f) y Z a0 b2
 have k:0<=M_N*(K_dw*f):=by positivity
 have d:0<=(1+M_N^2)*(K_dw*f):=by positivity
 refine⟨?_,?_,?_⟩
 · intro α
   refine((E α).sub (dR (pt α) (g6 α) d
    (M α).continuousOn (s α)).continuousOn).sub
    (ei (side α) (by linarith) k B n
     (fun w _=>p w)).continuousOn
 · intro α z hz
   refine lQ ?_
   obtain⟨Lw,eE,eF⟩:=D α z hz
   obtain⟨Lb,eM,e5⟩:=dF (pt α) (g6 α) d
    (M α) (s α) hz
   obtain⟨Lg,e2,e7⟩:=dH (side α) (by linarith) k
    B n (fun w _=>p w)
    (fun hs=>ic (by linarith)
     (gZ α hs z (iO hz)))
   refine cw ((eE.sub eM).sub e2) ?_
   simp only[f0,eF,e5,e7,eD];abel
 · intro α z hz
   have e1:‖Y G α z‖<=M_M*f:=by
    dsimp only[Y,fH];rw[kU]
    calc
     ‖∑ a:Fin N,(hY a (side α) z:J) •
      aJ (side a) (side α) (aD (side α) (side a) z) (G α a z)‖
     ≤ ∑ a:Fin N,hY a (side α) z*(M_M*f):=by
        refine(k2 _ _).trans (kv fun a _ => ?_)
        by_cases dm:hY a (side α) z=0
        · simp[dm]
        · have x:=o α a z hz dm;rw[j2,ia (gn a (side α) z)]
          exact iS
           ((F a α _ (hH α a z x) _).trans
            (iS (U α a z x) (by positivity)))
           (gn a (side α) z)
     _=M_M*f:=by rw[←ko,g9,jm]
   have bI:‖bE (pt α) (r1 α) (cB (e G) α) z‖ ≤
    3*hJ*(1+M_N^2)*(K_dw*f):=by
    refine(dE (pt α) z (g6 α) d (s α)).trans ?_
    have:=gf α
    calc
     3*r1 α*((1+M_N^2)*(K_dw*f))
     ≤ 3*hJ*((1+M_N^2)*(K_dw*f)) :=iU (by linarith) d
     _=3*hJ*(1+M_N^2)*(K_dw*f):=by ring
   have c0:‖bD (side α) R (aI (e G)) z‖ ≤
    6*R^2*M_N*(K_dw*f):=by
    refine(fL (side α) (by linarith) k (fun w _=>p w)
     (fun hs=>by
      have d2:=gh α hs;subst d2;have : ‖z‖<=3*ρ:=by simpa only[jK,iB,h9,iQ] using hz
      linarith [hX])).trans (by ring_nf;exact le_rfl)
   calc
    ‖c1 G α z‖<=‖Y G α z‖+‖bE (pt α) (r1 α) (cB (e G) α) z‖ +‖bD (side α) R (aI (e G)) z‖ :=(lT _ _).trans (jx (lT _ _) le_rfl)
    _<=M_M*f+3*hJ*(1+M_N^2)*(K_dw*f) +6*R^2*M_N*(K_dw*f):=jx (jx e1 bI) c0
    _<=K_op*f:=by simp only[K_op];nlinarith [cE]
lemma fn(P:dy) :
 ∀(b d:Fin (P.m+2)->Fin (P.m+2)->J->V3) (A:Q),0<=A ->(∀ α,b α α=fun _=>0)->(∀ α,d α α=fun _=>0) ->(∀ α g,ContinuousOn (b α g) (P.K α g))->(∀ α g,ContinuousOn (d α g) (P.K α g)) ->(∀ α g,∀ z∈P.K α g,‖b α g z‖<=A)->(∀ α g,∀ z∈P.K α g,‖d α g z‖<=A) ->(∀ α g,∀ z∈ball (P.pt α) (P.r1 α),z∈P.K α g->ij J (b α g) z) ->(∀ α g,∀ z∈ball (P.pt α) (P.r1 α),z∈P.K α g->ij J (d α g) z) ->∀ α,∀ z∈closedBall (P.pt α) (P.r1 α),(dD P.side P.pt P.r1 P.R P.hY) b α z-(dD P.side P.pt P.r1 P.R P.hY) d α z=(dD P.side P.pt P.r1 P.R P.hY) (fun f g w=>b f g w-d f g w) α z:=by
 have o:=ed P;have n:=dk P;rcases P with⟨m,ρ,hO,hX,side,pt,r3,r1,gg,g6,gk,iB,h9,iA,gh,gY,R,h6,h8,gZ,hY,gm,gn,g9,gq,gw,ga,gb,iJ,g7,iK,K,hC,hE,hH,hJ,gd,gf⟩
 let N:ℕ:=m+2;let D:Q:=ρ/2;let t:Q:=2/ρ;have u:0<D:=j4 hO;have k:1<=t:=by dsimp[t];rw[one_le_div hO];linarith
 let M_M:Q:=max (D^2)⁻¹ t;let M_N:Q:=t^2*M_M;have y:1<=M_M:=k.trans (i5 _ _);have b0:1<=M_N:=one_le_mul_of_one_le_of_one_le (by nlinarith) y
 have a1:∀ α f (z:J),z∈K α f->∀ v:V3,‖aJ (side α) (side f) z v‖<=M_M*‖v‖:=fun α f z hz v =>be _ _ u k (fun h=>(hE α f z hz h).1) (fun h=>(hE α f z hz h).2) v;have a2:∀ α f (z:J),z∈K α f->∀ v:V3,‖an (side α) (side f) z v‖<=M_N*‖v‖:=fun α f z hz v =>b8 _ _ u k (fun h=>(hE α f z hz h).1) (fun h=>(hE α f z hz h).2) v
 have B:∀ α g z,z∈closedBall (pt α) (r1 α)->hY g (side α) z≠0->z∈K α g :=fun α g z hz a0=>by rw[hC];exact⟨hz,(gw g (side α) z a0).1,
   iO (ic (gg g).le (gw g (side α) z a0).2)⟩
 let K_dw:Q:=(N:Q)*iJ*M_M;let K_op:Q:=M_M+(3*hJ*(1+M_N^2)+6*R^2*M_N)*K_dw+1;let l:=fH side hY;let e:=ce side hY;let i:=cm side hY;let j:=eD side hY;let ch:=dD side pt r1 R hY;intro b d A b1 F H b2 bI L O T S α z _
 have E:l b α z-l d α z=l (fun f g w=>b f g w-d f g w) α z:=by
  dsimp only[l,fH];rw[neg_sub_neg,←jg,←jd]
  refine iu rfl fun g _ => ?_;rw[←neg_sub,←kf,bw]
 have p:∀ f w,e b f w-e d f w =
  e (fun a c x=>b a c x-d a c x) f w:=fun f w=>by
  dsimp only[e,ce];rw[neg_sub_neg,←jg,←jd]
  refine iu rfl fun g _ => ?_;rw[←neg_sub,←kf,bw]
 have s:∀ w,i (e b) w-i (e d) w =
  i (e (fun a c x=>b a c x-d a c x)) w:=fun w=>by
  simp only[i,cm,←jg,←kf,←d7,p]
 have M:∀ w,j (e b) α w-j (e d) α w =
  j (e (fun a c x=>b a c x-d a c x)) α w:=fun w=>by
  simp only[j,eD,sub_sub_sub_comm,p];congr 1
  split_ifs
  · simp
  · rw[←d7,s]
 have C:∀(G:Fin N->Fin N->J->V3),(∀ f,G f f=fun _=>0) ->(∀ f g,∀ w∈K f g,‖G f g w‖<=A) ->(∀ f g,∀ w∈ball (pt f) (r1 f),w∈K f g->ij J (G f g) w) ->ContDiff Q 1 (i (e G))/\(∀ w,‖i (e G) w‖<=M_N*(K_dw*A)) ∧
  (∀ f,ContDiffOn Q 1 (j (e G) f) (ball (pt f) (r1 f))) ∧
  (∀ f,∀ w∈ball (pt f) (r1 f),‖j (e G) f w‖<=(1+M_N^2)*(K_dw*A)) :=
  fun G hd hb hh=>by
   obtain⟨h1,h2,h3⟩:=o G A b1 hd hb hh
   obtain⟨g1,_,g3,g4,g5⟩:=n (e G) (K_dw*A) (by positivity) h1 h2 h3
   exact⟨g1,g3,g4,g5⟩
 obtain⟨bp,U,Y,Z⟩:=C b F L T
 obtain⟨V,aI,X,bt⟩:=C d H O S
 have r:=eP (pt α) (g6 α) (by positivity)
  (Y α).continuousOn (Z α) (X α).continuousOn (bt α) z
 have q:=fl (side α) (by linarith:1<=R) (by positivity)
  bp.continuous.continuousOn (fun w _=>U w)
  V.continuous.continuousOn (fun w _=>aI w) z
 simp_rw [M] at r;simp_rw [s] at q
 change l b α z-bE (pt α) (r1 α) (j (e b) α) z-bD (side α) R (i (e b)) z -
  (l d α z-bE (pt α) (r1 α) (j (e d) α) z-bD (side α) R (i (e d)) z) =
  l (fun f g w=>b f g w-d f g w) α z -
  bE (pt α) (r1 α) (j (e (fun f g w=>b f g w-d f g w)) α) z -
  bD (side α) R (i (e (fun f g w=>b f g w-d f g w))) z
 rw[←E,←r,←q];abel
lemma fF(P:dy)
 (G:Fin (P.m+2)->Fin (P.m+2)->J->V3) (BG:Q) (_hBG:0<=BG)
 (hv:∀ α,G α α=fun _=>0)
 (ht:∀ α a,ContinuousOn (G α a) (P.K α a))
 (hS:∀ α a,∀ z∈P.K α a,‖G α a z‖<=BG)
 (hn:∀ α a,∀ z∈ball (P.pt α) (P.r1 α),z∈P.K α a->ij J (G α a) z)
 (t:Fin (P.m+2)->J->V3)
 (hi:∀ α,ContinuousOn (t α) (closedBall (P.pt α) (P.r1 α)))
 (hh:∀ α,DifferentiableOn J (t α) (ball (P.pt α) (P.r1 α)))
 (b1:∀ α,∀ z∈closedBall (P.pt α) (P.r1 α),t α z=dD P.side P.pt P.r1 P.R P.hY G α z)
 (C_def S nt F:Q) (ha:0<=C_def) (e0:0<S) (eE:0<=nt) (hA:nt<=S)
 (eQ:((max ((P.ρ/2)^2)⁻¹ (2/P.ρ))*C_def +(1+max ((P.ρ/2)^2)⁻¹ (2/P.ρ)) *(3*P.hJ*(((P.m+2:ℕ):Q)*P.iJ*(max ((P.ρ/2)^2)⁻¹ (2/P.ρ))*C_def))+1) *(2*S)<=1/2)
 (MEp:Fin (P.m+2)->Fin (P.m+2)->Q)
 (gI:∀ α a,0<=MEp α a)
 (cE:∀ α a,0<MEp α a->∃ z∈P.K α a,MEp α a=‖t a (aD (P.side α) (P.side a) z)-aJ (P.side α) (P.side a) z (t α z)-G α a z‖)
 (d0:F=Finset.univ.fold max 0 (fun p:Fin (P.m+2)×Fin (P.m+2)=>MEp p.1 p.2))
 (q:0<=F)
 (he:∀ α a,∀ z∈P.K α a,‖t a (aD (P.side α) (P.side a) z)-aJ (P.side α) (P.side a) z (t α z)-G α a z‖<=F)
 (d2:∀ α,∀ z∈closedBall (P.pt α) (P.r1 α),t α (aD (P.side α) (P.side α) z)-aJ (P.side α) (P.side α) z (t α z)-G α α z=0)
 (h5:∀ α a,ContinuousOn (fun z =>t a (aD (P.side α) (P.side a) z)-aJ (P.side α) (P.side a) z (t α z)-G α a z) (P.K α a))
 (O:∀ α a d z,z∈P.K α a->z∈P.K α d ->‖(t d (aD (P.side a) (P.side d) (aD (P.side α) (P.side a) z)) -
   aJ (P.side a) (P.side d) (aD (P.side α) (P.side a) z) (t a (aD (P.side α) (P.side a) z)) -
   G a d (aD (P.side α) (P.side a) z)) -
   (t d (aD (P.side α) (P.side d) z)-aJ (P.side α) (P.side d) z (t α z)-G α d z) +
   aJ (P.side a) (P.side d) (aD (P.side α) (P.side a) z)
    (t a (aD (P.side α) (P.side a) z)-aJ (P.side α) (P.side a) z (t α z)-G α a z)‖ ≤
  C_def*(S+nt)*F) :
 ∀ α a,∀ z∈P.K α a,t a (aD (P.side α) (P.side a) z)-aJ (P.side α) (P.side a) z (t α z)-G α a z=0:=by
 have hg:=dk P;rcases P with⟨m,ρ,hO,hX,side,pt,r3,r1,gg,g6,gk,iB,h9,iA,gh,gY,R,h6,h8,gZ,hY,gm,gn,g9,gq,gw,ga,gb,iJ,g7,iK,K,hC,hE,hH,hJ,gd,gf⟩
 let N:ℕ:=m+2;let g1:Q:=ρ/2;let c0:Q:=2/ρ;have hb:0<g1:=j4 hO;have e3:1<=c0:=by dsimp[c0];rw[one_le_div hO];linarith
 let M_M:Q:=max (g1^2)⁻¹ c0;let M_N:Q:=c0^2*M_M;have e4:1<=M_M:=e3.trans (i5 _ _);have h7:1<=M_N:=one_le_mul_of_one_le_of_one_le (by nlinarith) e4
 have X:∀ α a (z:J),z∈K α a->∀ v:V3,‖aJ (side α) (side a) z v‖<=M_M*‖v‖:=fun α a z hz v =>be _ _ hb e3 (fun h=>(hE α a z hz h).1) (fun h=>(hE α a z hz h).2) v
 have o:∀ α d z,z∈closedBall (pt α) (r1 α)->hY d (side α) z≠0->z∈K α d :=fun α d z hz eB=>by rw[hC];exact⟨hz,(gw d (side α) z eB).1,
   iO (ic (gg d).le (gw d (side α) z eB).2)⟩
 let eL:=fH side hY;let j:=ce side hY;let n:=cm side hY;let u:=eD side hY;let it:=dD side pt r1 R hY;let C_E:Q:=M_M*C_def+(1+M_M)*(3*hJ*((N:Q)*iJ*M_M*C_def))+1;let e:Fin N->Fin N->J->V3:=fun α a z =>t a (aD (side α) (side a) z)-aJ (side α) (side a) z (t α z)-G α a z
 have i:∀{α a z},z∈K α a->z∈closedBall (pt α) (r1 α) ∧
  (side α≠side a->z≠0)/\aD (side α) (side a) z∈closedBall (pt a) (r1 a) :=
  fun{α a z} hz=>by rwa[hC] at hz
 let E:Fin N->J->V3:=fun α z =>∑ d:Fin N,(hY d (side α) z:J) •
   aJ (side d) (side α) (aD (side α) (side d) z) (e α d z)
 let hF:Fin N->J->V3:=fun α z =>∑ d:Fin N,(hY d (side α) z:J) •
   aJ (side d) (side α) (aD (side α) (side d) z)
    (t d (aD (side α) (side d) z))
 let r:Fin N->J->V3:=fun α z =>∑ d:Fin N,ay (fderiv Q (hY d (side α)) z) •
   aJ (side d) (side α) (aD (side α) (side d) z) (e α d z)
 let B:Fin N->J->V3:=fun α z =>∑ d:Fin N,ay (fderiv Q (hY d (side α)) z) •
   aJ (side d) (side α) (aD (side α) (side d) z)
    (t d (aD (side α) (side d) z))
 have bt:∀ l k (z:J),(l≠k->z≠0)->∀ v:V3,
  aJ k l (aD l k z) (aJ l k z v)=v:=by
  intro l k z hz v
  by_cases hs:l=k
  · simp[hs,cS]
  · simpa[cS] using co l k l (fun _=>hz hs) v
 have a1:∀ α,∀ z∈closedBall (pt α) (r1 α),
  eL (G) α z=t α z+E α z-hF α z:=by
  intro α z hz
  have g8:t α z=∑ d:Fin N,(hY d (side α) z:J)•t α z:=by
   rw[←kj];norm_cast;rw[g9,ju]
  simp only[eL,fH,E,hF]
  conv_rhs=>rw[g8]
  simp only[←jh,←jg,←jd]
  refine iu rfl fun d _ => ?_
  by_cases s:hY d (side α) z=0
  · simp[s]
  · have hG:=o α d z hz s;simp only[←kg,←kf,←lz];congr 1
    simp only[e,bw,bt (side α) (side d) z (i hG).2.1];abel
 have Z:∀ α,∀ z∈ball (pt α) (r1 α),
  j (G) α z=r α z-B α z:=by
  intro α z hz
  have g4:(0:V3)=∑ d:Fin N,ay (fderiv Q (hY d (side α)) z)•t α z:=by
   rw[←kj,gb,kl]
  simp only[j,ce,r,B];rw[←kq (r α z-B α z)];simp only[r,B]
  conv_rhs=>rw[g4]
  simp only[←jg,←jh,←jd]
  refine iu rfl fun d _ => ?_
  by_cases hd:ay (fderiv Q (hY d (side α)) z)=0
  · simp[hd]
  · have U:side α≠side d->z≠0:=by
     intro hs hr;subst hr
     have y:∀ᶠ w in 𝓝 (0:J),hY d (side α) w=0 :=iT (jF 0 (by positivity:0<(3/4)*ρ))
       fun w hw=>ga d (side α) (Ne.symm hs) w hw
     exact hd (by
      simp[((hasFDerivAt_const (0:Q) 0).congr_of_eventuallyEq y).fderiv,
      ay])
    simp only[←kf,←kg,←lz];congr 1
    simp only[e,bw,bt (side α) (side d) z U];abel
 have C:∀ l k T (z:J),(l≠k->z≠0)->(l≠T->z≠0)->∀ v:V3,aJ l k z (aJ T l (aD l T z) v) =
   aJ T k (aD k T (aD l k z)) v:=by
  intro l k T z hk _ v
  cases l<;>cases k<;>cases T <;>
   simp only[aD,aJ,↓reduceIte,ir,jV,inv_inv]
  · have hz:=hk jY;refine kH (by dsimp;field_simp [hz]) (by dsimp;rw[kB,mul_inv_cancel₀ hz,ju])
  · have hz:=hk Bool.false_ne_true.symm;refine kH (by dsimp;field_simp [hz]) (by dsimp;rw[kB,mul_inv_cancel₀ hz,ju])
 have cs:∀ α a,∀ z∈K α a,
  hF a (aD (side α) (side a) z)=aJ (side α) (side a) z (hF α z):=by
  intro α a z hz;simp only[hF,fP];refine iu rfl fun d _ => ?_
  rw[gq d (side α) (side a) z (i hz).2.1,da]
  by_cases s:hY d (side α) z=0
  · simp[s]
  · have H:=o α d z (i hz).1 s;congr 1;rw[a6]
    symm;simpa[a6] using
     C (side α) (side a) (side d) z (i hz).2.1 (i H).2.1 (t d (aD (side α) (side d) z))
 have bI:∀(f:J->Q) {z:J},z≠0->ij Q f z⁻¹ ->ay (fderiv Q (fun w=>f w⁻¹) z) =
   -((iz J z)^2)⁻¹*ay (fderiv Q f z⁻¹):=by
  intro f z hz hf;let g:J->V3:=fun w=>((f w:J),0)
  have hM:HasFDerivAt g
   (((ofRealCLM.comp (fderiv Q f z⁻¹)).prod 0)) z⁻¹ :=
   (ofRealCLM.hasFDerivAt.comp z⁻¹ hf.hasFDerivAt).prodMk (i1 0 _)
  obtain⟨L,hL,hd⟩:=dQ hz hM
  have l7:(fun w=>(g w⁻¹).1)=fun w=>(f w⁻¹:J):=rfl
  have hN:fderiv Q (fun w=>(f w⁻¹:J)) z =
   (ContinuousLinearMap.fst Q J (fC 2)).comp L :=
   (((ContinuousLinearMap.fst Q J (fC 2)).hasFDerivAt.comp z hL)).fderiv
  have hR:fderiv Q (fun w=>(f w⁻¹:J)) z =
   ofRealCLM.comp (fderiv Q (fun w=>f w⁻¹) z) :=
   (ofRealCLM.hasFDerivAt.comp z
    (hf.comp z ((kL hz).differentiableAt.restrictScalars Q)).hasFDerivAt).fderiv
  have g2:=hR.symm.trans hN;have h1:=iZ (fun M=>M (1:J)) g2;have hI:=iZ (fun M=>M I) g2;have bp:=iZ Prod.fst hd;simp only[bk,ay,jQ] at h1 hI bp ⊢
  change(2:J)⁻¹*((L 1).1+I*(L I).1) =
   -((iz J z)^2)⁻¹*((2:J)⁻¹*((fderiv Q f z⁻¹ 1:J)+I*(fderiv Q f z⁻¹ I:J)))
   at bp
  have h1':(L 1).1=(fderiv Q (fun w=>f w⁻¹) z 1:J):=h1.symm;have hI':(L I).1=(fderiv Q (fun w=>f w⁻¹) z I:J):=hI.symm;rw[h1',hI'] at bp;exact bp
 have Y:∀ d l k (z:J),(l≠k->z≠0) ->ay (fderiv Q (hY d k) (aD l k z)) =
   (if l=k then 1 else -((iz J z)^2))*ay (fderiv Q (hY d l) z):=by
  intro d l k z hz
  by_cases hs:l=k
  · simp[hs,aD]
  · have U:z≠0:=hz hs
    have heq:∀ᶠ w in 𝓝 z,hY d l w=hY d k w⁻¹ :=iT (isOpen_compl_singleton.mem_nhds U) fun w hw=>by
      simpa[aD,hs] using(gq d l k w (fun _=>hw)).symm
    have hf:fderiv Q (hY d l) z=fderiv Q (fun w=>hY d k w⁻¹) z :=Filter.EventuallyEq.fderiv_eq heq;rw[hf,bI (hY d k) U ((gm d k).differentiable (by simp) z⁻¹)]
    have hP:(iz J z)≠0:=(map_ne_zero (iz J)).mpr U;simp only[aD,hs,↓reduceIte];field_simp [hP]
 have b0:∀ α a,∀ z∈ball (pt α) (r1 α),(side α≠side a->z≠0) ->aD (side α) (side a) z∈ball (pt a) (r1 a) ->
  B a (aD (side α) (side a) z)=an (side α) (side a) z (B α z):=by
  intro α a z l4 eY ih;simp only[B,d9];refine iu rfl fun d _ => ?_
  rw[Y d (side α) (side a) z eY,cj]
  by_cases hd:ay (fderiv Q (hY d (side α)) z)=0
  · simp[hd]
  · have aI:side α≠side d->z≠0:=by
     intro hs hr;subst hr
     have y:∀ᶠ w in 𝓝 (0:J),hY d (side α) w=0 :=iT (jF 0 (by positivity:0<(3/4)*ρ))
       fun w hw=>ga d (side α) (Ne.symm hs) w hw
     exact hd (by
      simp[((hasFDerivAt_const (0:Q) 0).congr_of_eventuallyEq y).fderiv,
      ay])
    rw[a6]
    by_cases hs:side α=side a
    · simp[hs,aD,an]
    · simp only[hs,↓reduceIte,au hs];rw[←mul_smul,jp (-((iz J z)^2))]
      refine iZ (fun v=>(ay (fderiv Q (hY d (side α)) z) * -((iz J z)^2))•v) ?_
      simpa only[a6] using
       (C (side α) (side a) (side d) z eY aI (t d (aD (side α) (side d) z))).symm
 have c2:∀ α,∀ z∈ball (pt α) (r1 α),
  u (j (G)) α z=u r α z:=by
  intro α z hz
  have D:B α z=if side α=true/\z=0 then 0
   else an false (side α) (aD (side α) false z)
    (n B (aD (side α) false z)):=by
   by_cases h0:side α=true/\z=0
   · rcases h0 with⟨V,rfl⟩
     have e8:=gh α V;subst e8;simp only[gk,↓reduceIte,true_and,↓reduceIte,B]
     refine j6 fun d _ => ?_
     by_cases a2:d.1=0
     · have dz:d=⟨0,by omega⟩:=kp a2;rw[dz]
       have g3:=gb true 0
       have hc:∀ a:Fin N,a≠⟨0,by omega⟩->ay (fderiv Q (hY a true) 0)=0:=by
        intro a a0
        have y:=iT
         (jF (0:J) (by positivity:0<(3/4)*ρ))
         (ga a true (by rw[gk,if_neg (fun h=>a0 (kp h))];exact jY))
        simp[((hasFDerivAt_const (0:Q) 0).congr_of_eventuallyEq y).fderiv,ay]
       rw[Finset.sum_eq_single ⟨0,by omega⟩ (fun a _ a0=>hc a a0) (by simp)] at g3
       rw[g3,kl]
     · have y:=iT
        (jF (0:J) (by positivity:0<(3/4)*ρ))
        (ga d true (by rw[gk,if_neg a2];exact jY))
       simp[((hasFDerivAt_const (0:Q) 0).congr_of_eventuallyEq y).fderiv,ay]
   · simp only[h0,↓reduceIte,n,cm,d9]
     have U:side α≠false->z≠0:=by
      intro h1 hr;exact h0 ⟨by simpa using h1,hr⟩
     have h1:B α z=∑ a:Fin N,(hY a (side α) z:J)•B α z:=by
      rw[←kj];norm_cast;rw[g9,ju]
     conv_lhs=>rw[h1]
     refine iu rfl fun a _ => ?_
     rw[gq a (side α) false z U,cj]
     by_cases s:hY a (side α) z=0
     · simp[s]
     · obtain⟨ch,gE⟩:=gw a (side α) z s
       congr 1;rw[a6,b0 α a z hz ch
        (ic (gg a).le gE)]
       by_cases e5:side α=false
       · simp only[e5,cJ,bm]
         by_cases g0:side a=false
         · simp[g0,bm]
         · have gs:side a=true:=by simpa using g0
           simpa[gs,aD,bm] using
            (dJ false true false (fun _=>ch (by simp[e5,gs])) (B α z)).symm
       · have V:side α=true:=by simpa using e5
         have A:z≠0:=U (by simp[V])
         cases a0:side a
         · simpa[V,a0,aD,bm] using
            (dJ true false true (fun _=>A) (B α z)).symm
         · simpa[V,a0,aD,bm] using
            (dJ true false true (fun _=>A) (B α z)).symm
  dsimp only[u,eD];change j G α z-(if side α=true/\z=0 then 0 else an false (side α) (aD (side α) false z) (n (j G) (aD (side α) false z)))=r α z-(if side α=true/\z=0 then 0 else an false (side α) (aD (side α) false z) (n r (aD (side α) false z)));rw[Z α z hz]
  by_cases h0:side α=true/\z=0
  · simp only[h0] at D ⊢; rw[D];simp
  · simp only[h0,↓reduceIte] at D ⊢
    have eM:n (j (G)) (aD (side α) false z) =
     n r (aD (side α) false z)-n B (aD (side α) false z):=by
     simp only[n,cm,←jg];refine iu rfl fun a _ => ?_
     by_cases s:hY a false (aD (side α) false z)=0
     · simp[s]
     · obtain⟨_,hm⟩:=gw a false _ s
       rw[Z a _ (ic (gg a).le hm),d7,kf]
    rw[eM,d7];conv_lhs=>rw[D]
    abel
 have cP:∀ α,∀ z∈ball (pt α) (r1 α),
  ‖u r α z‖<=(N:Q)*iJ*M_M*C_def*(S+nt)*F:=by
  intro α z hz
  by_cases h0:side α=true/\z=0
  · rcases h0 with⟨V,rfl⟩
    have e8:=gh α V;subst e8
    have hq:r ⟨0,by omega⟩ 0=0:=by
     simp only[r];refine j6 fun d _ => ?_
     by_cases a2:d.1=0
     · have dz:d=⟨0,by omega⟩:=kp a2;rw[dz]
       have hZ:e ⟨0,by omega⟩ ⟨0,by omega⟩ 0=0:=d2 ⟨0,by omega⟩ 0 (iO hz)
       rw[hZ,eR,ku]
     · have y:∀ᶠ w in 𝓝 (0:J),hY d (side ⟨0,by omega⟩) w=0 :=
        iT (jF (0:J) (by positivity:0<(3/4)*ρ))
         fun w hw=>by rw[gk,if_pos (rfl:(0:ℕ)=0)];exact ga d true (by rw[gk,if_neg a2];exact jY) w hw
       have hU:fderiv Q (hY d (side ⟨0,by omega⟩)) 0=0 :=
        ((i1 (0:Q) 0).congr_of_eventuallyEq y).fderiv
       rw[hU];simp[ay]
    simp only[u,eD,gk,true_and,↓reduceIte,hq,ja,jP];positivity
  · have U:side α≠false->z≠0:=fun h hr=>h0 ⟨by simpa using h,hr⟩
    have ho:u r α z=∑ a:Fin N,(hY a (side α) z:J) •
     (r α z-an (side a) (side α) (aD (side α) (side a) z)
      (r a (aD (side α) (side a) z))):=by
     simp only[u,eD,h0,↓reduceIte,cm,d9]
     have h1:r α z=∑ a:Fin N,(hY a (side α) z:J)•r α z:=by
      rw[←kj];norm_cast;rw[g9,ju]
     conv_lhs=>rw[h1]
     rw[←jg];refine iu rfl fun a _ => ?_
     rw[gq a (side α) false z U,cj,←kf]
     by_cases s:hY a (side α) z=0
     · simp[s]
     · obtain⟨ch,_⟩:=gw a (side α) z s
       congr 2;rw[a6];set v:=r a (aD (side α) (side a) z)
       cases hα:side α<;>cases a0:side a <;>
        simp only[aD,↓reduceIte,ir,jV,bm]
       · have A:z≠0:=U (by simp[hα])
         simpa[aD,bm] using dJ true false true (fun _=>A) v
    rw[ho];set B1:Q:=(N:Q)*iJ*M_M*C_def*(S+nt)*F
    calc
     ‖∑ a:Fin N,(hY a (side α) z:J) •
      (r α z-an (side a) (side α) (aD (side α) (side a) z)
       (r a (aD (side α) (side a) z)))‖
     ≤ ∑ a:Fin N,hY a (side α) z*B1:=by
        refine(k2 _ _).trans (kv fun a _ => ?_)
        by_cases s:hY a (side α) z=0
        · simp[s]
        · rw[j2,ia (gn a (side α) z)]
          refine iS ?_ (gn a (side α) z)
          have ct:z∈K α a:=o α a z (iO hz) s
          have b2:∑ d:Fin N,ay (fderiv Q (hY d (side α)) z) •
           aJ (side a) (side α) (aD (side α) (side a) z) (e α a z)=0:=by
           rw[←kj,gb,kl]
          have cB:r α z-an (side a) (side α) (aD (side α) (side a) z)
           (r a (aD (side α) (side a) z)) =
           - ∑ d:Fin N,ay (fderiv Q (hY d (side α)) z) •
            aJ (side d) (side α) (aD (side α) (side d) z)
             (e a d (aD (side α) (side a) z)-e α d z +aJ (side a) (side d) (aD (side α) (side a) z) (e α a z)):=by
           rw[←ja (r α z-_),←b2];simp only[r,d9,←jg,←jd]
           refine iu rfl fun d _ => ?_
           rw[Y d (side α) (side a) z (i ct).2.1,cj]
           by_cases hd:ay (fderiv Q (hY d (side α)) z)=0
           · simp[hd]
           · have aI:side α≠side d->z≠0:=by
              intro hs hr;subst hr
              have y:∀ᶠ w in 𝓝 (0:J),hY d (side α) w=0 :=iT (jF 0 (by positivity:0<(3/4)*ρ))
                fun w hw=>ga d (side α) (Ne.symm hs) w hw
              exact hd (by
               simp[((hasFDerivAt_const (0:Q) 0).congr_of_eventuallyEq
               y).fderiv,ay])
             have hu:an (side a) (side α) (aD (side α) (side a) z)
              ((if side α=side a then(1:J) else -((iz J z)^2)) •
               aJ (side d) (side a) (aD (side a) (side d)
                (aD (side α) (side a) z))
                (e a d (aD (side α) (side a) z))) =
              aJ (side d) (side α) (aD (side α) (side d) z)
               (e a d (aD (side α) (side a) z)):=by
              by_cases hs:side α=side a
              · simp[hs,aD,bm]
              · have A:z≠0:=(i ct).2.1 hs;have hV:(iz J z)^2≠0:=j9 2 ((map_ne_zero _).mpr A);simp only[hs,↓reduceIte,cj,aD];rw[au (Ne.symm hs),kB,map_inv₀,inv_pow]
                have h1:(-((iz J z)^2))*(-(((iz J z)^2)⁻¹))=1:=by
                 rw[neg_mul_neg,mul_inv_cancel₀ hV]
                rw[h1,ju];set v:=e a d z⁻¹
                cases hα:side α<;>cases a0:side a<;>(try exact absurd (hα.trans a0.symm) hs) <;>
                 cases a2:side d <;>
                 simp only[aJ,↓reduceIte,ir,jV,inv_inv]
                · exact kH (by dsimp;field_simp [A]) (by dsimp;rw[kB,inv_mul_cancel₀ A,ju])
                · exact kH (by dsimp;field_simp [A]) (by dsimp;rw[kB,inv_mul_cancel₀ A,ju])
             have hy:aJ (side d) (side α) (aD (side α) (side d) z)
              (aJ (side a) (side d) (aD (side α) (side a) z) (e α a z)) =
              aJ (side a) (side α) (aD (side α) (side a) z) (e α a z):=by
              set v:=e α a z
              cases hα:side α<;>cases a0:side a<;>cases a2:side d <;>
               simp only[aD,aJ,↓reduceIte,ir,jV]
              · have A:=aI (by simp[hα,a2])
                exact kH (by dsimp;field_simp [A]) (by dsimp;rw[kB,inv_mul_cancel₀ A,ju])
              · have A:=aI (by simp[hα,a2])
                exact kH (by dsimp;field_simp [A]) (by dsimp;rw[kB,inv_mul_cancel₀ A,ju])
             rw[jp _ (ay _),mul_smul,←cj,hu,cz,bw,hy];dsimp only[e];simp only[bw,kg,kf];abel
          rw[cB,kU]
          calc
           ‖∑ d:Fin N,ay (fderiv Q (hY d (side α)) z) •
            aJ (side d) (side α) (aD (side α) (side d) z)
             (e a d (aD (side α) (side a) z)-e α d z +aJ (side a) (side d) (aD (side α) (side a) z) (e α a z))‖
           ≤ ∑ l5:Fin N,iJ*(M_M*(C_def*(S+nt)*F)):=by
              refine(k2 _ _).trans (kv fun d _ => ?_)
              by_cases hd:ay (fderiv Q (hY d (side α)) z)=0
              · simp only[hd,kl,jP];positivity
              · have dw:z∈K α d:=by
                 rw[hC];refine⟨iO hz,fun hs hr => ?_,?_⟩
                 · subst hr
                   have y:=iT
                    (jF (0:J) (by positivity:0<(3/4)*ρ))
                    fun w hw=>ga d (side α) (Ne.symm hs) w hw
                   exact hd (by
                    simp[((hasFDerivAt_const (0:Q) 0).congr_of_eventuallyEq
                    y).fderiv,ay])
                 · by_contra h3
                   have d3:aD (side α) (side d) z ∉
                    closedBall (pt d) (r3 d) :=
                    fun h=>h3 (js (gg d).le h)
                   by_cases hs:side α=side d
                   · have y:=isClosed_closedBall.isOpen_compl.mem_nhds
                      (by simpa[hs,aD] using d3)
                     exact hd (by
                      simp[((hasFDerivAt_const (0:Q) z).congr_of_eventuallyEq
                      (eventually_of_mem y fun w hw=>(by_contra fun h =>hw (ball_subset_closedBall
                        (by simpa[hs,aD] using(gw d (side α) w h).2))))
                      ).fderiv,ay])
                   · have A:z≠0:=fun hr=>by
                      subst hr
                      have y:=iT
                       (jF (0:J) (by positivity:0<(3/4)*ρ))
                       fun w hw=>ga d (side α) (Ne.symm hs) w hw
                      exact hd (by
                       simp[((hasFDerivAt_const (0:Q) 0).congr_of_eventuallyEq
                       y).fderiv,ay])
                     have y:=(continuousAt_inv₀ A).preimage_mem_nhds
                      (isClosed_closedBall.isOpen_compl.mem_nhds
                       (by simpa[hs,aD] using d3))
                     exact hd (by
                      simp[((hasFDerivAt_const (0:Q) z).congr_of_eventuallyEq
                      (eventually_of_mem y fun w hw=>(by_contra fun h =>hw (ball_subset_closedBall
                        (by simpa[hs,aD] using(gw d (side α) w h).2))))
                      ).fderiv,ay])
                rw[j2]
                exact mul_le_mul (iK α d z (iO hz))
                 ((X d α _ (hH α d z dw) _).trans
                  (iS (O α a d z ct dw)
                   (by positivity)))
                 (iV _) (by positivity)
           _=B1:=by simp only[B1,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
              nsmul_eq_mul];ring
     _=B1:=by rw[←ko,g9,jm]
 have e6:∀ α a,∀ z∈K α a,‖e α a z‖<=(1/2)*F:=by
  intro α a z hz;set z':=aD (side α) (side a) z
  have d1:E α z=hF α z+bE (pt α) (r1 α) (u (j (G)) α) z +
   bD (side α) R (n (j (G))) z:=by
   have hf:=b1 α z (i hz).1;change t α z=eL G α z-bE (pt α) (r1 α) (u (j G) α) z-bD (side α) R (n (j G)) z at hf;rw[a1 α z (i hz).1] at hf;set Bv:=hF α z+bE (pt α) (r1 α) (u (j G) α) z+bD (side α) R (n (j G)) z;have h0:t α z-(t α z+E α z-hF α z-bE (pt α) (r1 α) (u (j G) α) z-bD (side α) R (n (j G)) z)=0:=sub_eq_zero.mpr hf
   calc
    E α z=Bv-(t α z-(t α z+E α z-hF α z-bE (pt α) (r1 α) (u (j G) α) z-bD (side α) R (n (j G)) z)):=by dsimp only[Bv];abel
    _=Bv:=by rw[h0,ja]
  have e2:E a z'=hF a z'+bE (pt a) (r1 a) (u (j (G)) a) z' +
   bD (side a) R (n (j (G))) z':=by
   have hf:=b1 a z' (i hz).2.2;change t a z'=eL G a z'-bE (pt a) (r1 a) (u (j G) a) z'-bD (side a) R (n (j G)) z' at hf;rw[a1 a z' (i hz).2.2] at hf;set Bv:=hF a z'+bE (pt a) (r1 a) (u (j G) a) z'+bD (side a) R (n (j G)) z';have h0:t a z'-(t a z'+E a z'-hF a z'-bE (pt a) (r1 a) (u (j G) a) z'-bD (side a) R (n (j G)) z')=0:=sub_eq_zero.mpr hf
   calc
    E a z'=Bv-(t a z'-(t a z'+E a z'-hF a z'-bE (pt a) (r1 a) (u (j G) a) z'-bD (side a) R (n (j G)) z')):=by dsimp only[Bv];abel
    _=Bv:=by rw[h0,ja]
  have ev:E a z'-aJ (side α) (side a) z (E α z) =
   bE (pt a) (r1 a) (u (j (G)) a) z' -
    aJ (side α) (side a) z (bE (pt α) (r1 α) (u (j (G)) α) z):=by
   rw[d1,e2,cz,cz,cs α a z hz,c6 (side α) (side a) R _ (i hz).2.1];abel
  have eK:e α a z+(E a z'-aJ (side α) (side a) z (E α z)) =
   ∑ d:Fin N,(hY d (side α) z:J) •
    aJ (side d) (side a) (aD (side a) (side d) z')
     (e a d z'-e α d z+aJ (side a) (side d) z' (e α a z)):=by
   have h1:e α a z=∑ d:Fin N,(hY d (side α) z:J)•e α a z:=by
    rw[←kj];norm_cast;rw[g9,ju]
   conv_lhs=>rw[h1]
   simp only[E,fP,←jg,←jh]
   refine iu rfl fun d _ => ?_
   rw[gq d (side α) (side a) z (i hz).2.1,da]
   by_cases s:hY d (side α) z=0
   · simp[s]
   · have H:=o α d z (i hz).1 s
     have e9:side a≠side d->z'≠0:=fun h=>by
      by_cases h1:side α=side a
      · simpa[z',aD,h1] using(i H).2.1 (h1.trans_ne h)
      · exact cA _ _ (i hz).2.1 h1
     have hB:=C (side α) (side a) (side d) z (i hz).2.1 (i H).2.1 (e α d z);have hD:=bt (side a) (side d) z' e9 (e α a z);rw[hB,cz,bw,hD];have hT:e a d z'=t d (aD (side a) (side d) z')-aJ (side a) (side d) z' (t a z')-G a d z':=rfl;rw[hT];dsimp only[z'] at *; simp only[bw,kg,kf];abel
  have cx:∀ ν w,‖bE (pt ν) (r1 ν) (u (j (G)) ν) w‖ ≤
   3*hJ*((N:Q)*iJ*M_M*C_def)*(S+nt)*F:=by
   intro ν w;have h4:0<=(N:Q)*iJ*M_M*C_def*(S+nt)*F:=by positivity
   refine(dE (pt ν) w (g6 ν) h4
    fun x hx=>by rw[c2 ν x hx];exact cP ν x hx).trans ?_
   have:=gf ν
   calc
    3*r1 ν*((N:Q)*iJ*M_M*C_def*(S+nt)*F)
    ≤ 3*hJ*((N:Q)*iJ*M_M*C_def*(S+nt)*F) :=iU (by linarith) h4
    _=3*hJ*((N:Q)*iJ*M_M*C_def)*(S+nt)*F:=by ring
  have e1:‖E a z'-aJ (side α) (side a) z (E α z)‖ ≤
   (1+M_M)*(3*hJ*((N:Q)*iJ*M_M*C_def))*(S+nt)*F:=by
   rw[ev]
   refine(lT _ _).trans ?_
   have h1:=cx a z'
   have h2:=(X α a z hz _).trans
    (iS (cx α z) (by positivity))
   linarith
  have e7:‖e α a z+(E a z'-aJ (side α) (side a) z (E α z))‖ ≤
   M_M*C_def*(S+nt)*F:=by
   rw[eK]
   calc
    ‖∑ d:Fin N,(hY d (side α) z:J) •
     aJ (side d) (side a) (aD (side a) (side d) z')
      (e a d z'-e α d z+aJ (side a) (side d) z' (e α a z))‖
    ≤ ∑ d:Fin N,hY d (side α) z*(M_M*C_def*(S+nt)*F):=by
       refine(k2 _ _).trans (kv fun d _ => ?_)
       by_cases s:hY d (side α) z=0
       · simp[s]
       · have H:=o α d z (i hz).1 s
         have g5:z'∈K a d:=(hC a d).symm▸(show z'∈_ from⟨(i hz).2.2,fun h=>by
          by_cases h1:side α=side a
          · simpa[z',aD,h1] using(i H).2.1 (h1.trans_ne h)
          · exact cA _ _ (i hz).2.1 h1,by rw[a6];exact(i H).2.2⟩)
         rw[j2,ia (gn d (side α) z)]
         refine iS ?_ (gn d (side α) z)
         calc
          ‖aJ (side d) (side a) (aD (side a) (side d) z') _‖
          ≤ M_M*(C_def*(S+nt)*F) :=(X d a _ (hH a d z' g5) _).trans
              (iS (O α a d z hz H) (by positivity))
          _=M_M*C_def*(S+nt)*F:=by ring
    _=M_M*C_def*(S+nt)*F:=by rw[←ko,g9,jm]
  have hj:‖e α a z‖<=C_E*(2*S)*F:=by
   have hl:‖e α a z‖ ≤
    ‖e α a z+(E a z'-aJ (side α) (side a) z (E α z))‖ +
    ‖E a z'-aJ (side α) (side a) z (E α z)‖:=by
    calc
     ‖e α a z‖=‖(e α a z+(E a z'-aJ (side α) (side a) z (E α z))) -
      (E a z'-aJ (side α) (side a) z (E α z))‖:=by congr 1;abel
     _<=_:=lT _ _
   have hK:S+nt<=2*S:=by linarith
   have hQ:C_E*(S+nt)<=C_E*(2*S) :=iS hK (by positivity)
   calc
    ‖e α a z‖<=(C_E*(S+nt))*F:=by
     simp only[C_E];nlinarith [hl,e7,e1,q,e0,eE]
    _<=C_E*(2*S)*F:=iU hQ q
  exact hj.trans (iU eQ q)
 have c1:F=0:=by
  by_contra eB
  have jt:0<F:=lX q (Ne.symm eB)
  have l6:F<=(1/2)*F:=by
   conv_lhs=>rw[d0]
   refine fQ (α:=Fin N×Fin N) Finset.univ (b:=0) (c:=(1/2)*F)
    (jH (by norm_num:(0:Q)<=1/2) q) (f:=fun p=>MEp p.1 p.2) fun p _ => ?_
   by_cases hp:0<MEp p.1 p.2
   · obtain⟨z,hz,heq⟩:=cE p.1 p.2 hp
     exact heq.trans_le (e6 p.1 p.2 z hz)
   · linarith [gI p.1 p.2]
  linarith
 have dm:∀ α a,∀ z∈K α a,e α a z=0:=fun α a z hz =>norm_le_zero_iff.mp (c1▸he α a z hz);exact dm
lemma eu(P:dy)
 (eK:∀ α a,IsCompact (P.K α a))
 (Rt:Fin (P.m+2)->Fin (P.m+2)->J->V3->V3)
 (c g s H:Q)
 (i:1<=c) (k:0<s) (q:s<=g) (Y:g<=1/2)
 (y:0<=H) (B:H<=s)
 (d1:(max ((P.ρ/2)^2)⁻¹ (2/P.ρ)+2*c+1)*s<=g)
 (e4:(max ((P.ρ/2)^2)⁻¹ (2/P.ρ) +(3*P.hJ*(1+((2/P.ρ)^2*max ((P.ρ/2)^2)⁻¹ (2/P.ρ))^2) +6*P.R^2*((2/P.ρ)^2*max ((P.ρ/2)^2)⁻¹ (2/P.ρ))) *(((P.m+2:ℕ):Q)*P.iJ*max ((P.ρ/2)^2)⁻¹ (2/P.ρ))+1)*(c*(2*s))<=1/2)
 (c0:(max ((P.ρ/2)^2)⁻¹ (2/P.ρ) +(3*P.hJ*(1+((2/P.ρ)^2*max ((P.ρ/2)^2)⁻¹ (2/P.ρ))^2) +6*P.R^2*((2/P.ρ)^2*max ((P.ρ/2)^2)⁻¹ (2/P.ρ))) *(((P.m+2:ℕ):Q)*P.iJ*max ((P.ρ/2)^2)⁻¹ (2/P.ρ))+1)*(c*H)<=s/2)
 (g0:(max ((P.ρ/2)^2)⁻¹ (2/P.ρ)*(c*(max ((P.ρ/2)^2)⁻¹ (2/P.ρ)+2*c+2)) +(1+max ((P.ρ/2)^2)⁻¹ (2/P.ρ)) *(3*P.hJ*(((P.m+2:ℕ):Q)*P.iJ*max ((P.ρ/2)^2)⁻¹ (2/P.ρ) *(c*(max ((P.ρ/2)^2)⁻¹ (2/P.ρ)+2*c+2))))+1)*(2*s)<=1/2)
 (X:∀ α z u,Rt α α z u=0)
 (cE:∀ α j (ua:J->V3),ContinuousOn ua (closedBall (P.pt α) (P.r1 α)) ->(∀ z∈closedBall (P.pt α) (P.r1 α),‖ua z‖<=g) ->ContinuousOn (fun z=>Rt α j z (ua z)) (P.K α j))
 (dm:∀ α a {ua:J->V3} {z:J},z∈P.K α a->‖ua z‖<=g ->ContDiffAt J ∞ ua z->ContDiffAt J ∞ (fun w=>Rt α a w (ua w)) z)
 (S:∀ α a z (uv:V3),z∈P.K α a->‖uv‖<=g ->‖Rt α a z uv‖<=c*(H+(‖uv‖+H)*‖uv‖))
 (cB:∀ α a z,z∈P.K α a->‖Rt α a z 0‖<=c*H)
 (Z:∀ α a z (e f:V3),z∈P.K α a->‖e‖<=g->‖f‖<=g ->‖Rt α a z e-Rt α a z f‖<=c*(max ‖e‖ ‖f‖+H)*‖e-f‖)
 (d0:∀ α a j z (uv:V3),z∈P.K α a->z∈P.K α j->‖uv‖<=g ->‖aJ (P.side α) (P.side a) z uv+Rt α a z uv‖<=g ->Rt α j z uv=aJ (P.side a) (P.side j) (aD (P.side α) (P.side a) z) (Rt α a z uv) +Rt a j (aD (P.side α) (P.side a) z) (aJ (P.side α) (P.side a) z uv+Rt α a z uv)) :
 ∃ A:Fin (P.m+2)->J->V3,(∀ α,∀ z∈closedBall (P.pt α) (P.r1 α),‖A α z‖<=s) ∧
  (∀ α,DifferentiableOn J (A α) (ball (P.pt α) (P.r1 α))) ∧
  (∀ α a,∀ z∈P.K α a,A a (aD (P.side α) (P.side a) z)-aJ (P.side α) (P.side a) z (A α z) -
    Rt α a z (A α z)=0):=by
 classical
 have x:=fZ P;have e0:=fn P;have b0:=fF P;rcases P with⟨m,ρ,hO,hX,side,pt,r3,r1,gg,g6,gk,iB,h9,iA,gh,gY,R,h6,h8,gZ,hY,gm,gn,g9,gq,gw,ga,gb,iJ,g7,iK,K,hC,hE,hH,hJ,gd,gf⟩
 let N:ℕ:=m+2;let g8:Q:=ρ/2;let cx:Q:=2/ρ;have hi:0<g8:=j4 hO;have e1:1<=cx:=by dsimp[cx];rw[one_le_div hO];linarith
 let M_M:Q:=max (g8^2)⁻¹ cx;let M_N:Q:=cx^2*M_M;have a0:1<=M_M:=e1.trans (i5 _ _);have d3:∀ α a (z:J),z∈K α a->∀ v:V3,‖aJ (side α) (side a) z v‖<=M_M*‖v‖:=fun α a z hz v =>be _ _ hi e1 (fun h=>(hE α a z hz h).1) (fun h=>(hE α a z hz h).2) v;let V:=dD side pt r1 R hY;let K_dw:Q:=(N:Q)*iJ*M_M;let K_op:Q:=M_M+(3*hJ*(1+M_N^2)+6*R^2*M_N)*K_dw+1;let C_def:Q:=c*(M_M+2*c+2);have O:0<=C_def:=jH (jl ik i) (by linarith)
 have b:∀{α a z},z∈K α a->z∈closedBall (pt α) (r1 α) ∧
  (side α≠side a->z≠0)/\aD (side α) (side a) z∈closedBall (pt a) (r1 a) :=
  fun{α a z} hz=>by rwa[hC] at hz
 let Dbar:Fin N->Type:=fun α=>closedBall (pt α) (r1 α);let Xsp:Type:=∀ α:Fin N,C(Dbar α,V3);let d:Xsp->Fin N->J->V3:=fun u α z =>if hz:z∈closedBall (pt α) (r1 α) then u α ⟨z,hz⟩ else 0
 let Sset:Set Xsp :={u:Xsp | ‖u‖<=s/\∀ α,DifferentiableOn J (d u α) (ball (pt α) (r1 α))}
 have b1:IsClosed Sset:=by
  refine(isClosed_le continuous_norm ix).inter ?_
  have : {u:Xsp | ∀ α,DifferentiableOn J (d u α) (ball (pt α) (r1 α))} =
   ⋂ α:Fin N,{u:Xsp | DifferentiableOn J (d u α) (ball (pt α) (r1 α))}:=by
   ext u;simp
  have h7:{u:Xsp | ∀ α:Fin N,DifferentiableOn J (d u α) (ball (pt α) (r1 α))} =
   ⋂ α:Fin N,{u:Xsp | DifferentiableOn J (d u α) (ball (pt α) (r1 α))}:=by ext;simp
  change IsClosed {u:Xsp | ∀ α:Fin N,DifferentiableOn J (d u α) (ball (pt α) (r1 α))};rw[h7];refine isClosed_iInter fun α => ?_
  have hG:IsSeqClosed {u:Xsp | DifferentiableOn J (d u α) (ball (pt α) (r1 α))}:=fun un u g3 hr=>by
   have hk:TendstoUniformlyOn (fun n=>d (un n) α) (d u α)
    atTop (ball (pt α) (r1 α)):=by
    rw[tendstoUniformlyOn_iff];intro ε hK
    filter_upwards[Metric.tendsto_nhds.mp hr ε hK] with n hn z hz
    have eM:z∈closedBall (pt α) (r1 α):=iO hz;simp only[d,eM,↓reduceDIte,i0]
    calc
     ‖u α ⟨z,eM⟩-un n α ⟨z,eM⟩‖<=‖u α - un n α‖ :=ContinuousMap.norm_coe_le_norm (u α - un n α) ⟨z,eM⟩
     _<=‖u-un n‖:=norm_le_pi_norm (u-un n) α
     _<ε:=by rwa[dist_comm,i0] at hn
   exact hk.tendstoLocallyUniformlyOn.differentiableOn
    (Filter.Eventually.of_forall fun n=>g3 n) iv
  exact hG.isClosed
 have F:(0:Xsp)∈Sset:=⟨by simp[k.le],fun α=>by
  have : Set.EqOn (d 0 α) (fun _=>0) (ball (pt α) (r1 α)):=fun z hz=>by
   simp only[d,iO hz,↓reduceDIte];rfl
  exact(differentiableOn_const 0).congr this⟩
 have o:∀(u:Xsp) α,∀ z∈closedBall (pt α) (r1 α),‖d u α z‖<=‖u‖ :=fun u α z hz=>by
   dsimp only[d];rw[dif_pos hz]
   exact(ContinuousMap.norm_coe_le_norm (u α) ⟨z,hz⟩).trans (norm_le_pi_norm u α)
 have r:∀(u:Xsp) α,ContinuousOn (d u α) (closedBall (pt α) (r1 α)) :=fun u α=>by
   rw[continuousOn_iff_continuous_domRestrict]
   have : (closedBall (pt α) (r1 α)).domRestrict (d u α)=u α:=by
    funext ⟨z,hz⟩;change d u α z=u α ⟨z,hz⟩;dsimp only[d];rw[dif_pos hz]
   rw[this];exact(u α).continuous
 let Gof:Xsp->Fin N->Fin N->J->V3:=fun u α j z=>Rt α j z (d u α z)
 have t:∀ u∈Sset,(∀ α,Gof u α α=fun _=>0) ∧
  (∀ α j,ContinuousOn (Gof u α j) (K α j)) ∧
  (∀ α j,∀ z∈K α j,‖Gof u α j z‖<=c*(H+2*s^2)) ∧
  (∀ α j,∀ z∈ball (pt α) (r1 α),z∈K α j->ij J (Gof u α j) z):=by
  intro u ⟨huδ,huhol⟩;have g3:∀ α,∀ z∈closedBall (pt α) (r1 α),‖d u α z‖<=g :=fun α z hz=>((o u α z hz).trans huδ).trans q
  refine⟨fun α=>funext fun z=>X α z _,?_,?_,?_⟩
  · exact fun α j=>cE α j (d u α) (r u α) (g3 α)
  · intro α j z hz;have hv:‖d u α z‖<=s:=(o u α z (b hz).1).trans huδ
    refine(S α j z _ hz (hv.trans q)).trans ?_
    refine iS ?_ (by positivity)
    have : (‖d u α z‖+H)*‖d u α z‖<=(2*s)*s :=mul_le_mul (by linarith) hv (iV _) (by positivity)
    nlinarith
  · intro α j z hz hl;have eY:ContDiffAt J ∞ (d u α) z :=((huhol α).contDiffOn iv).contDiffAt (isOpen_ball.mem_nhds hz)
    exact(dm α j hl (g3 α z (b hl).1) eY).differentiableAt (by simp)
 let Tmap:Xsp->Xsp:=fun u =>if hu:u∈Sset then fun α =>
   ⟨(closedBall (pt α) (r1 α)).domRestrict (V (Gof u) α),continuousOn_iff_continuous_domRestrict.mp
     (let ⟨h1,h2,h3,h4⟩:=t u hu
      (x (Gof u) _ (jH (jl ik i) (kw y (jH (by norm_num) (lf s)))) h1 h2 h3 h4).1 α)⟩
  else 0
 have ch:∀ u∈Sset,∀ α,∀ z∈closedBall (pt α) (r1 α),
  d (Tmap u) α z=V (Gof u) α z:=fun u hu α z hz=>by
  dsimp only[d,Tmap];rw[dif_pos hz,dif_pos hu];rfl
 have ct:∀ e∈Sset,∀ f∈Sset,dist (Tmap e) (Tmap f)<=(1/2:Q)*dist e f:=by
  intro e L f T;rw[i0,i0]
  refine(pi_norm_le_iff_of_nonneg (by positivity)).mpr fun α =>
   (ContinuousMap.norm_le _ (by positivity)).mpr fun⟨z,hz⟩ => ?_
  obtain⟨dz,e5,hj,eE⟩:=t e L
  obtain⟨e8,ev,he,eB⟩:=t f T
  have ho:(Tmap e α - Tmap f α) ⟨z,hz⟩=V (Gof e) α z-V (Gof f) α z:=by
   dsimp only[Tmap];rw[dif_pos L,dif_pos T];rfl
  change ‖(Tmap e α) ⟨z,hz⟩-(Tmap f α) ⟨z,hz⟩‖<=_;rw[show(Tmap e α) ⟨z,hz⟩-(Tmap f α) ⟨z,hz⟩=(Tmap e α - Tmap f α) ⟨z,hz⟩ from rfl,ho,e0 (Gof e) (Gof f) _ (by positivity) dz e8 e5 ev hj he eE eB α z hz]
  have c1:∀ a j,∀ w∈K a j,
   ‖Gof e a j w-Gof f a j w‖<=c*(2*s)*‖e-f‖:=by
   intro a j w hw;have hp:‖d e a w‖<=s:=(o e a w (b hw).1).trans L.1;have h5:‖d f a w‖<=s:=(o f a w (b hw).1).trans T.1
   have g1:‖d e a w-d f a w‖<=‖e-f‖:=by
    simp only[d,(b hw).1,↓reduceDIte]
    exact(ContinuousMap.norm_coe_le_norm (e a-f a) ⟨w,(b hw).1⟩).trans
     (norm_le_pi_norm (e-f) a)
   refine(Z a j w _ _ hw (hp.trans q) (h5.trans q)).trans ?_
   calc
    c*(max ‖d e a w‖ ‖d f a w‖+H)*‖d e a w-d f a w‖
    ≤ c*(s+s)*‖e-f‖ :=mul_le_mul (iS
        (jx (ll hp h5) B) (by positivity))
        g1 (iV _) (by positivity)
    _=c*(2*s)*‖e-f‖:=by ring
  have hf:=(x (fun a j w=>Gof e a j w-Gof f a j w)
   (c*(2*s)*‖e-f‖) (by positivity)
   (fun a=>funext fun w=>by simp[dz,e8])
   (fun a j=>(e5 a j).sub (ev a j)) c1
   (fun a j w hw hx=>(eE a j w hw hx).sub (eB a j w hw hx))).2.2 α z hz
  calc
   ‖V (fun a j w=>Gof e a j w-Gof f a j w) α z‖
   ≤ K_op*(c*(2*s)*‖e-f‖):=hf
   _=(K_op*c*(2*s))*‖e-f‖:=by ring
   _<=(1/2)*‖e-f‖:=iU (by rw[ji];exact e4) (iV _)
 have e2:‖Tmap 0‖<=s/2:=by
  refine(pi_norm_le_iff_of_nonneg (by positivity)).mpr fun α =>
   (ContinuousMap.norm_le _ (by positivity)).mpr fun⟨z,hz⟩ => ?_
  obtain⟨hF,hM,_,hI⟩:=t 0 F
  have hN:∀ a j,∀ w∈K a j,‖Gof 0 a j w‖<=c*H:=fun a j w hw=>by
   have hD:d 0 a w=0:=by dsimp only[d];rw[dif_pos (b hw).1];rfl
   simpa only[Gof,hD] using cB a j w hw
  have hf:=(x (Gof 0) (c*H) (jH (jl ik i) (y)) hF hM hN hI).2.2 α z hz;simpa[Tmap,F] using hf.trans c0
 have bt:Set.MapsTo Tmap Sset Sset:=by
  intro u hu
  refine⟨?_,fun α => ?_⟩
  · have h1:=ct u hu 0 F;rw[i0,iQ] at h1
    calc
     ‖Tmap u‖<=‖Tmap u-Tmap 0‖+‖Tmap 0‖:=by simpa using jM (Tmap u-Tmap 0) (Tmap 0)
     _<=(1/2)*‖u‖+s/2:=jx h1 e2
     _<=s:=by linarith [hu.1]
  · obtain⟨h1,h2,h3,h4⟩:=t u hu
    exact((x (Gof u) _ (jH (jl ik i) (kw y (jH (by norm_num) (lf s)))) h1 h2 h3 h4).2.1 α).congr
     fun z hz=>ch u hu α z (iO hz)
 have eQ:ContractingWith (1/2:NNReal) (bt.restrict Tmap Sset Sset):=by
  refine⟨by norm_num,lipschitzWith_iff_dist_le_mul.mpr fun⟨e,L⟩ ⟨f,T⟩ => ?_⟩
  exact ct e L f T
 obtain⟨u,e7,hd,_⟩ :=ContractingWith.exists_fixedPoint' b1.isComplete bt eQ F
   (edist_ne_top 0 (Tmap 0))
 let A:Fin N->J->V3:=d u;have E:∀ α,∀ z∈closedBall (pt α) (r1 α),‖A α z‖<=s :=fun α z hz=>(o u α z hz).trans e7.1;have U:∀ α,DifferentiableOn J (A α) (ball (pt α) (r1 α)):=e7.2;have e6:∀ α,∀ z∈closedBall (pt α) (r1 α),A α z=V (Gof u) α z :=fun α z hz=>by conv_lhs=>change d u α z;rw[←hd];exact ch u e7 α z hz
 let l:Fin N->Fin N->J->V3:=fun α a z =>A a (aD (side α) (side a) z)-aJ (side α) (side a) z (A α z)-Gof u α a z
 have d2:∀ α,∀ z∈closedBall (pt α) (r1 α),l α α z=0:=by
  intro α z _;simp[l,cJ,cS,Gof,X]
 have a2:∀ α a,ContinuousOn (l α a) (K α a):=by
  intro α a;refine((?_:ContinuousOn _ (K α a)).sub ?_).sub ((t u e7).2.1 α a)
  · intro z hz
    by_cases hs:side α=side a
    · simpa[aD,hs] using(r u a z (by simpa[aD,hs] using(b hz).2.2)).mono fun _ h=>by simpa[aD,hs] using(b h).2.2
    · simpa only[comp_def,aD,hs,↓reduceIte] using
       (r u a z⁻¹ (by simpa[aD,hs] using(b hz).2.2)).comp
        (continuousAt_inv₀ ((b hz).2.1 hs)).continuousWithinAt
        fun _ (h:_∈K α a)=>by simpa[aD,hs] using(b h).2.2
  · intro z hz;have eY:=(r u α z (b hz).1).mono fun _ (h:_∈K α a)=>(b h).1
    by_cases hs:side α=side a
    · simpa[aJ,hs] using eY
    · simpa[b3] using
       (((b5 (side α) (side a) 1).continuousOn.continuousAt
        (isOpen_compl_singleton.mem_nhds ((b hz).2.1 hs))).continuousWithinAt).clm_apply eY
 have c2:∀ α a,∃ M:Q,0<=M/\(∀ z∈K α a,‖l α a z‖<=M) ∧
  (0<M->∃ z∈K α a,M=‖l α a z‖):=by
  intro α a
  by_cases gE:(K α a).Nonempty
  · obtain⟨g5,ha,h0⟩:=(eK α a).exists_isMaxOn gE (a2 α a).norm
    exact⟨‖l α a g5‖,iV _,fun z hz=>h0 hz,fun _=>⟨g5,ha,rfl⟩⟩
  · rw[not_nonempty_iff_eq_empty] at gE
    exact⟨0,le_rfl,fun _ h=>by simp[gE] at h,fun h=>absurd h (lt_irrefl 0)⟩
 choose MEp hg e3 cP using c2
 let ME:Q:=Finset.univ.fold max 0 (fun p:Fin N×Fin N=>MEp p.1 p.2);have aI:0<=ME:=cU _ _ _;have e9:∀ α a,∀ z∈K α a,‖l α a z‖<=ME:=fun α a z hz =>(e3 α a z hz).trans (cb Finset.univ 0 (fun p:Fin N×Fin N=>MEp p.1 p.2) (jA (α,a)))
 have bp:∀ α a j z,z∈K α a->z∈K α j ->‖l a j (aD (side α) (side a) z)-l α j z +aJ (side a) (side j) (aD (side α) (side a) z) (l α a z)‖ ≤
  C_def*(s+H)*ME:=by
  intro α a j z D bI;set z':=aD (side α) (side a) z
  have gI:z'∈K a j:=by
   rw[hC];refine⟨(b D).2.2,fun h => ?_,by rw[a6];exact(b bI).2.2⟩
   by_cases h1:side α=side a
   · simpa[z',aD,h1] using(b bI).2.1 (h1.trans_ne h)
   · exact cA _ _ (b D).2.1 h1
  let u':V3:=aJ (side α) (side a) z (A α z)+Gof u α a z;have gs:u'=A a z'-l α a z:=by dsimp only[u',l,Gof,z'];abel
  have G:‖A α z‖<=s:=E α z (b D).1;have cs:‖A a z'‖<=s:=E a z' (b D).2.2
  have hy:‖Gof u α a z‖<=2*c*s:=by
   have hb:=S α a z (A α z) D (G.trans q)
   refine hb.trans ?_
   have hR:s<=1/2:=by
    exact q.trans Y
   have hq:(‖A α z‖+H)*‖A α z‖<=s :=calc
     (‖A α z‖+H)*‖A α z‖<=(2*s)*s :=mul_le_mul (by linarith [B]) G (iV _) (by linarith [k])
     _<=(2*(1/2))*s:=iU (by linarith) k.le
     _=s:=by ring
   calc
    c*(H+(‖A α z‖+H)*‖A α z‖)<=c*(2*s) :=iS (by linarith [B]) (jl ik i)
    _=2*c*s:=by ring
  have eF:‖u'‖<=(M_M+2*c)*s:=by
   calc
    ‖u'‖<=M_M*‖A α z‖+2*c*s :=(jM _ _).trans (jx (d3 α a z D _) hy)
    _<=M_M*s+2*c*s:=add_le_add_left (iS G (jl ik a0)) _
    _=(M_M+2*c)*s:=by ring
  have a1:‖u'‖<=g:=eF.trans (by linarith [d1,k])
  have hh:aJ (side a) (side j) z' (aJ (side α) (side a) z (A α z))=aJ (side α) (side j) z (A α z) :=co (side α) (side a) (side j) (fun h=>by
    rcases h with h1 | h2; · exact(b D).2.1 h1
    by_cases h1:side α=side a; · exact(b bI).2.1 (h1.trans_ne h2)
    exact(b D).2.1 h1) (A α z)
  have b2:Rt α j z (A α z) =
   aJ (side a) (side j) z' (Rt α a z (A α z))+Rt a j z' u' :=
   d0 α a j z (A α z) D bI (G.trans q) a1
  have ht:l a j z'-l α j z+aJ (side a) (side j) z' (l α a z) =
   Rt a j z' u'-Rt a j z' (A a z'):=by
   simp only[l,Gof,a6,z'] at b2 ⊢;rw[b2,bw,bw,hh];abel
  rw[ht]
  refine(Z a j z' u' (A a z') gI a1 (cs.trans q)).trans ?_
  have g2:u'-A a z' = -l α a z:=by rw[gs];abel
  rw[g2,kU]
  have eL:c*(max ‖u'‖ ‖A a z'‖+H)<=C_def*(s+H):=by
   have g4:0<=c:=jl ik i;have hP:1<=M_M+2*c+1:=by linarith [a0,i]
   have hm:max ‖u'‖ ‖A a z'‖<=(M_M+2*c+1)*s :=ll (eF.trans (iU (by linarith) k.le))
     (cs.trans (by simpa only[jm] using iU hP k.le))
   have hc:max ‖u'‖ ‖A a z'‖+H<=(M_M+2*c+2)*(s+H):=by
    have h1:(M_M+2*c+1)*s+H<=(M_M+2*c+2)*s+(M_M+2*c+2)*H :=jx (iU (by linarith) k.le)
      (by simpa only[jm] using iU (by linarith:1<=M_M+2*c+2) y)
    linarith
   simpa only[C_def,ji] using iS hc g4
  exact mul_le_mul eL (e9 α a z D) (iV _) (jH O (kw k.le y))
 have dw:∀ α a,∀ z∈K α a,l α a z=0:=by
  obtain⟨hB,hA,hQ,hL⟩:=t u e7
  exact b0 (Gof u) _ (jH (jl ik i) (kw y (jH (by norm_num) (lf s)))) hB hA hQ hL
   A (r u) U e6
   C_def s H ME O k (y) B g0
   MEp hg cP rfl aI e9 d2 a2 bp
 exact⟨A,E,U,dw⟩
lemma fV(m:ℕ) (l:Q) (hO:0<l) (hX:l<=1/4)
 (d:Fin (m+2)->Bool) (pt:Fin (m+2)->J) (v r3 r1:Fin (m+2)->Q)
 (gk:∀ α,d α=if α.1=0 then true else false)
 (iB:pt ⟨0,by omega⟩=0)
 (G:v ⟨0,by omega⟩=(3/2)*l)
 (iA:r3 ⟨0,by omega⟩=2*l)
 (x:∀ α,0<v α) (r:∀ α,v α<r3 α)
 (gY:∀ α,d α=false->∀ z∈closedBall (pt α) (r3 α),‖z‖<=(9/8)/l)
 (k:∀ z∈closedBall (0:J) (1/l),∃ α:Fin (m+2),d α=false/\z∈ball (pt α) (v α)) :
 ∃(hY:Fin (m+2)->Bool->J->Q) (iJ:Q),(∀ α s,ContDiff Q ∞ (hY α s)) ∧
  (∀ α s z,0<=hY α s z) ∧
  (∀ s z,∑ α:Fin (m+2),hY α s z=1) ∧
  (∀ α j i z,(j≠i->z≠0)->hY α i (aD j i z)=hY α j z) ∧
  (∀ α s z,hY α s z≠0 ->(s≠d α->z≠0)/\aD s (d α) z∈ball (pt α) (r3 α)) ∧
  (∀ α s,d α≠s->∀ D∈ball (0:J) ((3/4)*l),hY α s D=0) ∧
  (∀ s z,∑ α:Fin (m+2),ay (fderiv Q (hY α s) z)=0) ∧
  1<=iJ ∧
  (∀ α y,∀ z∈closedBall (pt α) (r1 α),‖ay (fderiv Q (hY y (d α)) z)‖<=iJ):=by
 let N:ℕ:=m+2;let bump:∀ α:Fin N,ContDiffBump (pt α) :=fun α=>⟨v α,r3 α,x α,r α⟩;let a:Fin N->Bool->J->Q:=fun α s z =>if d α=s then bump α z else if z=0 then 0 else bump α z⁻¹
 have b:∀(α:Fin N) (s:Bool),d α≠s ->
  ∀ z∈ball (0:J) ((3/4)*l),a α s z=0:=by
  intro α s E z hz;simp only[a,E,↓reduceIte]
  split_ifs with h0
  · rfl
  · rw[iq,iQ] at hz;have S:0<‖z‖:=norm_pos_iff.mpr h0
    refine(bump α).zero_of_le_dist ?_
    by_cases K:α.1=0
    · have Y:α=⟨0,by omega⟩:=kp K;rw[Y]
      have hr3_0':(bump ⟨0,by omega⟩).rOut=2*l:=iA
      rw[hr3_0',iB,iQ,jO,le_inv_comm₀ (by positivity) S]
      have : (3/4)*l<=(2*l)⁻¹:=by
       rw[←lL,le_div_iff₀ (by positivity)];nlinarith [hX]
      linarith
    · have F:d α=false:=by rw[gk];exact if_neg K
      by_contra R;push Not at R
      have t:z⁻¹∈closedBall (pt α) (r3 α):=mem_closedBall.mpr R.le;have T:=gY α F z⁻¹ t;rw[jO,inv_le_comm₀ S (by positivity),div_div] at T
      have : (8/9)*l<=‖z‖:=by
       have h1:1/((9/8)/l)=(8/9)*l:=by field_simp [hO.ne']
       have h2:1/((9/8)/l)<=‖z‖:=by simpa[div_div] using T
       linarith
      linarith
 have g:∀ α s,ContDiff Q ∞ (a α s):=by
  intro α s
  by_cases hs:d α=s
  · simp only[a,hs,↓reduceIte];exact(bump α).contDiff
  · rw[km];intro z
    by_cases hz:z=0
    · subst hz
      exact(kG (c:=(0:Q))).congr_of_eventuallyEq
       (iT (jF 0 (by positivity))
        fun w hw=>b α s hs w hw)
    · have X:ContDiffAt Q ∞ (fun w:J=>bump α w⁻¹) z :=(bump α).contDiff.contDiffAt.comp z
        (((lk:ContDiffAt J ∞ id z).inv hz).restrict_scalars Q)
      exact X.congr_of_eventuallyEq
       (iT (isOpen_compl_singleton.mem_nhds hz)
        fun w (hw:w≠0)=>by simp[a,hs,hw])
 have e:∀ α s z,0<=a α s z:=fun α s z=>by
  dsimp only[a];split_ifs<;>simp[(bump α).nonneg]
 have f:∀ s z,1<=∑ α:Fin N,a α s z:=by
  intro s z
  have Z:∃ α:Fin N,1<=a α s z:=by
   cases s
   · by_cases hz:‖z‖<=1/l
     · obtain⟨α,F,t⟩:=k z (by simpa[dist_zero_right] using hz)
       refine⟨α,?_⟩;simp only[a,F,↓reduceIte]
       exact((bump α).one_of_mem_closedBall (iO t)).ge
     · push Not at hz;have q:z≠0:=fun h=>by rw[h,jP] at hz;linarith [ld i9 hO]
       refine⟨⟨0,by omega⟩,?_⟩
       simp only[a,gk,↓reduceIte,jV,q]
       refine((bump ⟨0,by omega⟩).one_of_mem_closedBall ?_).ge
       have hr0':(bump ⟨0,by omega⟩).rIn=(3/2)*l:=G
       rw[jK,hr0',iB,iQ,jO]
       have V:‖z‖⁻¹<=l:=by
        rw[inv_le_comm₀ (norm_pos_iff.mpr q) hO];simpa[one_div] using hz.le
       linarith
   · by_cases hz:‖z‖<=l
     · refine⟨⟨0,by omega⟩,?_⟩
       simp only[a,gk,↓reduceIte]
       refine((bump ⟨0,by omega⟩).one_of_mem_closedBall ?_).ge
       have U:pt ⟨0,by omega⟩=0/\(bump ⟨0,by omega⟩).rIn=(3/2)*l:=⟨iB,G⟩
       rw[jK,U.2,U.1,iQ];linarith
     · push Not at hz;have q:z≠0:=fun h=>by rw[h,jP] at hz;linarith
       have V:z⁻¹∈closedBall (0:J) (1/l):=by
        rw[jK,iQ,jO,lL];exact inv_anti₀ hO hz.le
       obtain⟨α,F,t⟩:=k z⁻¹ V
       refine⟨α,?_⟩;simp only[a,F,ir,↓reduceIte,q]
       exact((bump α).one_of_mem_closedBall (iO t)).ge
  obtain⟨P,H⟩:=Z
  exact H.trans (Finset.single_le_sum (fun α _=>e α s z) (jA P))
 let hY:Fin N->Bool->J->Q:=fun α s z=>a α s z/∑ O:Fin N,a O s z
 have gm:∀ α s,ContDiff Q ∞ (hY α s):=fun α s =>(g α s).div (ContDiff.sum fun O _=>g O s)
   fun z=>(i4 i9 (f s z)).ne'
 have gn:∀ α s z,0<=hY α s z:=fun α s z =>div_nonneg (e α s z) (jl ik (f s z))
 have g9:∀ s z,∑ α:Fin N,hY α s z=1:=fun s z=>by
  simp only[hY,←Finset.sum_div];exact div_self (i4 i9 (f s z)).ne'
 have gq:∀ α j i (z:J),(j≠i->z≠0) ->
  hY α i (aD j i z)=hY α j z:=by
  intro α j i z hz
  have hb:∀ O,a O i (aD j i z)=a O j z:=fun O=>by
   cases j<;>cases i<;>cases hβ:d O <;>
    simp[a,aD,hβ,hz]
  simp only[hY,hb]
 have gw:∀ α s z,hY α s z≠0 ->
  (s≠d α->z≠0)/\aD s (d α) z∈ball (pt α) (r3 α):=by
  intro α s z E;have hb:a α s z≠0:=fun h=>E (by simp[hY,h])
  have o:0<a α s z:=lX (e α s z) hb.symm
  by_cases hs:d α=s
  · subst hs;simp only[a,↓reduceIte] at o
    exact⟨fun h=>absurd rfl h,by rw[cJ];have h1:z∈support (bump α):=o.ne';rwa[(bump α).support_eq] at h1⟩
  · simp only[a,hs,↓reduceIte] at o
    by_cases q:z=0
    · simp[q] at o
    · simp only[q,↓reduceIte] at o
      exact⟨fun _=>q,by
       rw[aD,if_neg (Ne.symm hs)];have h1:z⁻¹∈support (bump α):=o.ne';rwa[(bump α).support_eq] at h1⟩
 have A:∀ α s,d α≠s->∀ D∈ball (0:J) ((3/4)*l),hY α s D=0 :=fun α s E D B=>by simp[hY,b α s E D B]
 have ga:∀ α:Fin N,α.1≠0 ->
  ∀ D∈ball (0:J) ((3/4)*l),hY α true D=0:=fun α h0 D B=>by
  simp only[hY,b α true (by rw[gk,if_neg h0];exact jY) D B,zero_div]
 have gb:∀ s z,∑ α:Fin N,ay (fderiv Q (hY α s) z)=0:=by
  intro s z;rw[←fx]
  have L:HasFDerivAt (fun w=>∑ α:Fin N,hY α s w)
   (∑ α:Fin N,fderiv Q (hY α s) z) z :=
   HasFDerivAt.fun_sum fun α (_:α∈Finset.univ)=>((gm α s).differentiable (by simp) z).hasFDerivAt
  have heq:(fun w=>∑ α:Fin N,hY α s w)=fun _=>(1:Q):=funext (g9 s);rw[heq] at L;rw[L.unique (i1 (1:Q) z)];simp[ay]
 have C:∀ α y:Fin N,∃ M:Q,∀ z∈closedBall (pt α) (r1 α),
  ‖ay (fderiv Q (hY y (d α)) z)‖<=M:=fun α y=>by
  have hc:Continuous (fun z=>ay (fderiv Q (hY y (d α)) z)):=by
   have hf:Continuous (fderiv Q (hY y (d α))) :=((gm y (d α)).fderiv_right (m:=∞) (by norm_cast)).continuous
   unfold ay
   exact continuous_const.mul ((continuous_ofReal.comp (hf.clm_apply ix)).add
    (continuous_const.mul (continuous_ofReal.comp (hf.clm_apply ix))))
  exact(io (pt α) (r1 α)).exists_bound_of_continuousOn hc.continuousOn
 choose n u using C
 let iJ:Q:=Finset.univ.fold max 1 (fun p:Fin N×Fin N=>n p.1 p.2);have g7:1<=iJ:=cU _ _ _;have iK:∀ α y,∀ z∈closedBall (pt α) (r1 α),‖ay (fderiv Q (hY y (d α)) z)‖<=iJ:=fun α y z hz =>(u α y z hz).trans (cb Finset.univ 1 (fun p:Fin N×Fin N=>n p.1 p.2) (jA (α,y)))
 exact⟨hY,iJ,gm,gn,g9,gq,gw,
  fun α s hs D B=>by dsimp only[hY];rw[b α s hs D B,zero_div],
  gb,g7,iK⟩
def fE{N:ℕ} {E:Type*} (b:Fin N->Bool) (pt:Fin N->J)
 (r1:Fin N->Q) (a:Fin N->J->E) (c:Fin N) (z:J):E :=
 by
  classical
  exact if h:∃ α:Fin N,b α=false/\z∈ball (pt α) (r1 α)
   then a (Classical.choose h) z else a c z⁻¹
lemma eT{k m:ℕ}
 {E:Type} [iP E] [iY (fC (3+k)) E]
 [jJ (zC (3+k)) ∞ E]
 {B:Type} (π:E->B) (bt:B) (ch C:Set (J×E))
 (V:Q) (hO:0<V) (hX:V<=1/4)
 (a:Fin (m+2)->Bool) (pt:Fin (m+2)->J) (d0 r3 r1:Fin (m+2)->Q)
 (gk:∀ α,a α=if α.1=0 then true else false)
 (iB:pt ⟨0,by omega⟩=0) (b2:pt ⟨1,by omega⟩=0)
 (h9:r1 ⟨0,by omega⟩=3*V) (g6:∀ α,0<r1 α)
 (j:∀ α,d0 α<r3 α) (gg:∀ α,r3 α<r1 α)
 (gh:∀ α,a α=true->α=⟨0,by omega⟩)
 (g:∀ z∈closedBall (0:J) (1/V),∃ α:Fin (m+2),a α=false/\z∈ball (pt α) (d0 α))
 (d:Fin (m+2)->J->E)
 (t:∀ α,∀ z∈closedBall (pt α) (r1 α),π (d α z)=bt)
 (o:∀ α,ContMDiffOn iC (zC (3+k)) ∞ (d α) (ball (pt α) (r1 α)))
 (M:∀ α O (z:J),z∈closedBall (pt α) (r1 α)->(a α≠a O->z≠0) ->aD (a α) (a O) z∈closedBall (pt O) (r1 O) ->d O (aD (a α) (a O) z)=d α z)
 (s1:J->J) (q:E->J)
 (A:DifferentiableOn J s1 (ball 0 (r1 ⟨1,by omega⟩)))
 (aI:∀ z∈closedBall (0:J) (r1 ⟨1,by omega⟩/2),‖s1 z‖<=r1 ⟨1,by omega⟩/4)
 (P:∀ z∈ball (0:J) (r1 ⟨1,by omega⟩),q (d ⟨1,by omega⟩ z)=z+s1 z)
 (cx:il (zC (3+k)) iC q (d ⟨1,by omega⟩ 0))
 (d1:∀ α,a α=false->∀ z∈closedBall (pt α) (r1 α),‖z‖<=17/16->(z,d α z)∈ch)
 (Y:∀ l∈closedBall (pt ⟨0,by omega⟩) (r1 ⟨0,by omega⟩),(l,d ⟨0,by omega⟩ l)∈C)
 (U:∀ α,a α=false->∀ z∈closedBall (pt α) (r1 α),16/17<=‖z‖->(z⁻¹,d α z)∈C) :
 ∃ ct:aO (3+k) E,a5 3 k π bt ct ∧
  ContMDiffOn iC (zC (3+k)) ∞ ct.g0 (ball 0 (9/8)) ∧
  ContMDiffOn iC (zC (3+k)) ∞ ct.gInf (ball 0 (9/8)) ∧
  mfderiv iC (zC (3+k)) ct.g0 0 (1:J)≠0 ∧
  (∀ z∈closedBall (0:J) (17/16),(z,ct.g0 z)∈ch) ∧
  (∀ l∈closedBall (0:J) (17/16),(l,ct.gInf l)∈C):=by
 let N:ℕ:=m+2
 obtain⟨D,y⟩:∃ f:J->E,f=fE a pt r1 d ⟨0,by omega⟩:=⟨_,rfl⟩
 have b:∀ α:Fin N,∀ z:J,(false≠a α->z≠0) ->aD false (a α) z∈ball (pt α) (r1 α) ->
  D z=d α (aD false (a α) z):=by
  intro α z F p
  classical
  by_cases Z:∃ O:Fin N,a O=false/\z∈ball (pt O) (r1 O)
  · obtain⟨a0,dm⟩:=Classical.choose_spec Z
    set O:=Classical.choose Z;rw[y];dsimp only[fE];rw[dif_pos Z];have c2:z∈closedBall (pt O) (r1 O)/\(a O≠a α->z≠0)/\aD (a O) (a α) z∈closedBall (pt α) (r1 α):=⟨iO dm,fun h=>F (a0▸h),iO (by simpa[a0] using p)⟩
    have e0:aD (a O) (a α) z=aD false (a α) z:=by rw[a0]
    exact(e0▸M O α z c2.1 c2.2.1 c2.2.2).symm
  · rw[y];dsimp only[fE];rw[dif_neg Z]
    by_cases c0:a α=false
    · exact absurd ⟨α,c0,by simpa[aD,c0] using p⟩ Z
    · have d2:a α=true:=Bool.eq_true_of_not_eq_false c0;rw[gh α d2];simp only[aD,gk,↓reduceIte,ir]
 have n:ContMDiff iC (zC (3+k)) ∞ D:=by
  intro z
  by_cases hz:‖z‖<=1/V
  · obtain⟨α,i,p⟩:=g z (by simpa[dist_zero_right] using hz)
    have K:z∈ball (pt α) (r1 α) :=ic ((j α).trans (gg α)).le p
    exact(((o α).contMDiffAt (isOpen_ball.mem_nhds K)).congr_of_eventuallyEq
     (iT (isOpen_ball.mem_nhds K) fun w hw=>by
      have h1:=b α w (fun h=>absurd i.symm h) (by rwa[aD,if_pos i.symm])
      rwa[aD,if_pos i.symm] at h1))
  · push Not at hz;have F:z≠0:=fun h=>by rw[h,jP] at hz;linarith [ld i9 hO]
    have b1:z⁻¹∈ball (pt ⟨0,by omega⟩) (r1 ⟨0,by omega⟩):=by
     rw[iq,iB,h9,iQ,jO]
     have : ‖z‖⁻¹<V:=by
      rw[inv_lt_comm₀ (norm_pos_iff.mpr F) hO];simpa[one_div] using hz
     linarith
    have x:ContMDiffAt iC iC ∞ Inv.inv z :=((contDiffOn_id.inv fun _ (h:_≠(0:J))=>h).contMDiffOn).contMDiffAt
      (isOpen_compl_singleton.mem_nhds F)
    have cB:{w:J | w≠0/\w⁻¹∈ball (pt ⟨0,by omega⟩) (r1 ⟨0,by omega⟩)} ∈ 𝓝 z :=
     inter_mem (isOpen_compl_singleton.mem_nhds F)
      ((continuousAt_inv₀ F).preimage_mem_nhds (isOpen_ball.mem_nhds b1))
    exact(((o ⟨0,by omega⟩).contMDiffAt (isOpen_ball.mem_nhds b1)).comp z
     x).congr_of_eventuallyEq (iT cB fun w ⟨hw0,hwi⟩=>by
      have L:aD false (a ⟨0,by omega⟩) w=w⁻¹:=by simp[aD,gk]
      rw[b ⟨0,by omega⟩ w (fun _=>hw0) (by rwa[L]),L];rfl)
 let c:J->E:=fun l=>by
  classical exact(if l∈ball (pt ⟨0,by omega⟩) (r1 ⟨0,by omega⟩) then
   d ⟨0,by omega⟩ l else D l⁻¹)
 have e:∀ z:J,z≠0->c z⁻¹=D z:=by
  intro z hz;classical dsimp only[c];split_ifs with h
  · have L:aD false (a ⟨0,by omega⟩) z=z⁻¹:=by simp[aD,gk]
    exact(L▸b ⟨0,by omega⟩ z (fun _=>hz) (by rwa[L])).symm
  · rw[inv_inv]
 have r:ContMDiff iC (zC (3+k)) ∞ c:=by
  intro l
  by_cases T:l∈ball (pt ⟨0,by omega⟩) (r1 ⟨0,by omega⟩)
  · exact((o ⟨0,by omega⟩).contMDiffAt
     (isOpen_ball.mem_nhds T)).congr_of_eventuallyEq
     (iT (isOpen_ball.mem_nhds T) fun w hw=>by
      dsimp only[c];rw[if_pos hw])
  · have H:l≠0:=fun h=>T (by rw[h,iB];exact jE (g6 ⟨0,by omega⟩))
    have x:ContMDiffAt iC iC ∞ Inv.inv l :=((contDiffOn_id.inv fun _ (h:_≠(0:J))=>h).contMDiffOn).contMDiffAt
      (isOpen_compl_singleton.mem_nhds H)
    exact((n.contMDiffAt).comp l x).congr_of_eventuallyEq
     (iT (isOpen_compl_singleton.mem_nhds H) fun w (hw:w≠0)=>by
      simpa[inv_inv] using e w⁻¹ (jv hw))
 have : jJ (zR (3+k)) ∞ E:=aH (3+k) E
 let ct:aO (3+k) E :={
   g0:=D
   gInf:=c
   gx:=bz iv n.contMDiffOn
   gl:=bz iv r.contMDiffOn
   glue:=fun z hz=>e z (fun h=>by simp[h] at hz)}
 have G:∀ z:J,π (D z)=bt:=by
  intro z;by_cases hz:‖z‖<=1/V
  · obtain⟨α,i,p⟩:=g z (by simpa[dist_zero_right] using hz)
    have K:=ic ((j α).trans (gg α)).le p;have s:aD false (a α) z=z:=if_pos i.symm;rw[b α z (fun h=>absurd i.symm h) (by rwa[s]),s]
    exact t α z (iO K)
  · push Not at hz;have F:z≠0:=fun h=>by rw[h,jP] at hz;linarith [ld i9 hO]
    have b1:z⁻¹∈ball (pt ⟨0,by omega⟩) (r1 ⟨0,by omega⟩):=by
     rw[iq,iB,h9,iQ,jO]
     have : ‖z‖⁻¹<V:=by
      rw[inv_lt_comm₀ (norm_pos_iff.mpr F) hO];simpa[one_div] using hz
     linarith
    have L:aD false (a ⟨0,by omega⟩) z=z⁻¹:=by simp[aD,gk]
    rw[b ⟨0,by omega⟩ z (fun _=>F) (by rwa[L]),L]
    exact t ⟨0,by omega⟩ z⁻¹ (iO b1)
 have R:∀ l:J,π (c l)=bt:=by
  intro l;by_cases h0:l=0
  · rw[h0]
    have bI:(0:J)∈ball (pt ⟨0,by omega⟩) (r1 ⟨0,by omega⟩):=by
     rw[iB];exact jE (g6 ⟨0,by omega⟩)
    have : c 0=d ⟨0,by omega⟩ 0:=by dsimp only[c];rw[if_pos bI]
    rw[this];exact t ⟨0,by omega⟩ 0 (iO bI)
  · rw[←inv_inv l,e l⁻¹ (jv h0)];exact G _
 have c1:mfderiv iC (zC (3+k)) ct.g0 0 (1:J)≠0:=by
  let u:Fin N:=⟨1,by omega⟩
  let r11:Q:=r1 u;have v:0<r11:=g6 u;have S:a u=false:=by rw[gk];exact if_neg Nat.one_ne_zero
  have e4:‖deriv s1 0‖<=1/2:=by
   have e3:=(A.mono (closure_ball_subset_closedBall.trans
    (ii (ln v)))).diffContOnCl.deriv_eq_smul_circleIntegral
    (j4 v)
   have h1:2*rP*‖deriv s1 0‖ ≤
    2*rP*(r11/2)*((1/(r11/2)^2)*(r11/4)):=by
    have h2:‖(2*↑rP*Complex.I:J)•deriv s1 0‖=2*rP*‖deriv s1 0‖:=by
     simp[abs_of_pos pi_pos,mul_assoc]
    rw[←h2,←e3]
    refine circleIntegral.norm_integral_le_of_norm_le_const (j4 v).le fun z hz => ?_
    have a2:‖z‖=r11/2:=by simpa[dist_zero_right] using hz
    rw[ja,j2,k1,l0,k0,a2];exact iS (aI z (sphere_subset_closedBall hz)) (by positivity)
   have h3:2*rP*(r11/2)*((1/(r11/2)^2)*(r11/4)) =
    2*rP*(1/2):=by field_simp [v.ne'];ring
   exact le_of_mul_le_mul_left (h1.trans_eq h3) (by positivity)
  have e2:q∘ct.g0 =ᶠ[𝓝 (0:J)] fun z=>z+s1 z:=by
   filter_upwards[jF (0:J) v] with z hz
   have hz':z∈ball (pt u) (r1 u):=by rwa[b2]
   have s:aD false (a u) z=z:=if_pos S.symm
   have hg:ct.g0 z=d u z:=by
    change D z=_;rw[b u z (fun h=>absurd S.symm h) (by rwa[s]),s]
   dsimp only[comp_apply];rw[hg];exact P z hz
  have X:HasDerivAt (q∘ct.g0) (1+deriv s1 0) 0 :=((i8 (0:J)).add (A.differentiableAt (jF 0 v)).hasDerivAt).congr_of_eventuallyEq e2
  have e1:1+deriv s1 0≠0:=fun h=>by
   have h1:‖deriv s1 0‖=1:=by rw[eq_neg_of_add_eq_zero_right h,kU,l0]
   linarith
  have cE:ct.g0 0=d u 0:=by
   have hz':(0:J)∈ball (pt u) (r1 u):=by rw[b2];exact jE v
   have s:aD false (a u) 0=0:=if_pos S.symm;change D 0=_;rw[b u 0 (fun h=>absurd S.symm h) (by rwa[s]),s]
  intro h0
  have d3 : @Eq J (mfderiv iC iC (q∘ct.g0) 0 (1:J)) (1+deriv s1 0):=by
   rw[X.hasFDerivAt.hasMFDerivAt.mfderiv];exact ju J (1+deriv s1 0)
  have dw:il iC (zC (3+k)) ct.g0 0 :=(n 0).mdifferentiableAt (by simp)
  have dz : @Eq J (mfderiv iC iC (q∘ct.g0) 0 (1:J))
   (mfderiv (zC (3+k)) iC q (ct.g0 0)
    (mfderiv iC (zC (3+k)) ct.g0 0 (1:J))):=by
   rw[i2 (0:J) (by rwa[cE]) dw];rfl
  rw[dz,h0,lS] at d3;exact e1 d3.symm
 refine⟨ct,⟨fun z _=>G z,fun l _=>R l,
  fun z h1 _=>e z fun h=>by rw[h,jP] at h1;linarith⟩,
  n.contMDiffOn,r.contMDiffOn,c1,?_,?_⟩
 · intro z hz;have a2:‖z‖<=17/16:=by simpa[dist_zero_right] using hz
   have ev:‖z‖<=1/V:=a2.trans (by rw[le_div_iff₀ hO];linarith [hX])
   obtain⟨α,i,p⟩:=g z (by simpa[dist_zero_right] using ev)
   have K:=ic ((j α).trans (gg α)).le p;have cs:=iO K
   change(z,D z)∈ch
   have s:aD false (a α) z=z:=if_pos i.symm;rw[b α z (fun h=>absurd i.symm h) (by rwa[s]),s]
   exact
    d1 α i z cs a2
 · intro l T
   change(l,c l)∈C
   by_cases h0:l∈ball (pt ⟨0,by omega⟩) (r1 ⟨0,by omega⟩)
   · have : c l=d ⟨0,by omega⟩ l:=by dsimp only[c];rw[if_pos h0]
     rw[this];exact Y l (iO h0)
   · have cP:‖l‖<=17/16:=by simpa[dist_zero_right] using T
     have bp:3*V<=‖l‖:=by rw[iq,iB,h9,iQ,not_lt] at h0;exact h0
     have H:l≠0:=fun h=>by rw[h,jP] at bp;linarith
     have a1:16/17<=‖l⁻¹‖:=by
      rw[jO,le_inv_comm₀ (by norm_num) (norm_pos_iff.mpr H)]
      simpa using cP
     have b0:‖l⁻¹‖<=1/V:=by
      rw[jO,lL,inv_le_inv₀ (norm_pos_iff.mpr H) hO];linarith
     obtain⟨α,i,p⟩:=g l⁻¹ (by simpa[dist_zero_right] using b0)
     have K:=ic ((j α).trans (gg α)).le p;have cs:=iO K
     have hg:c l=d α l⁻¹:=by
      dsimp only[c];rw[if_neg h0];have s:aD false (a α) l⁻¹=l⁻¹:=if_pos i.symm;rw[b α l⁻¹ (fun h=>absurd i.symm h) (by rwa[s]),s]
     rw[hg]
     have:=U α i l⁻¹ cs a1
     rwa[inv_inv] at this
lemma eX{k m:ℕ}
 {E:Type} [iP E] [iY (fC (3+k)) E]
 (r b:Set (J×E)) (F:IsOpen r) (q:IsOpen b)
 (f:Fin (m+2)->Bool) (pt:Fin (m+2)->J) (r1:Fin (m+2)->Q)
 (c:Q) (i:0<c)
 (e:Fin (m+2)->V3×(fC k)->E)
 (g:∀(α:Fin (m+2)) (G:Set J) (y:J->J) (O:Set (J×E)),IsCompact G->G⊆closedBall (pt α) (r1 α)->ContinuousOn y G->IsOpen O ->(∀ z∈G,(y z,e α ((z,0),0))∈O) ->∃ d>(0:Q),∀ z∈G,∀(u:V3) (t:Fin k->J),‖u‖<=d->‖t‖<=d ->(y z,e α ((z+u.1,u.2),t))∈O)
 (v:∀ α,f α=false->∀ z∈closedBall (pt α) (r1 α),z∈closedBall (0:J) (17/16)->(z,e α ((z,0),0))∈r)
 (l:∀ w∈closedBall (pt ⟨0,by omega⟩) (r1 ⟨0,by omega⟩),
  (w,e ⟨0,by omega⟩ ((w,0),0))∈b)
 (n:∀ α,f α=false->∀ z∈closedBall (pt α) (r1 α),(16/17:Q)<=‖z‖->(z⁻¹,e α ((z,0),0))∈b) :
 ∃ a:Q,0<a/\a<=c ∧
  (∀ α:Fin (m+2),f α=false->∀ z∈closedBall (pt α) (r1 α),‖z‖<=17/16->∀(u:V3) (t:Fin k->J),‖u‖<=a->‖t‖<=a ->(z,e α ((z+u.1,u.2),t))∈r) ∧
  (∀ w∈closedBall (pt ⟨0,by omega⟩) (r1 ⟨0,by omega⟩),
   ∀(u:V3) (t:Fin k->J),‖u‖<=a->‖t‖<=a ->
   (w,e ⟨0,by omega⟩ ((w+u.1,u.2),t))∈b) ∧
  (∀ α:Fin (m+2),f α=false->∀ z∈closedBall (pt α) (r1 α),16/17<=‖z‖->∀(u:V3) (t:Fin k->J),‖u‖<=a->‖t‖<=a ->(z⁻¹,e α ((z+u.1,u.2),t))∈b):=by
 have M:∀ α:Fin (m+2),∃ d>(0:Q),f α=false ->∀ z∈closedBall (pt α) (r1 α),‖z‖<=17/16 ->∀(u:V3) (t:Fin k->J),‖u‖<=d->‖t‖<=d ->
  (z,e α ((z+u.1,u.2),t))∈r:=fun α=>by
  by_cases hs:f α=false
  · obtain⟨d,hd,x⟩:=g α
     (closedBall (pt α) (r1 α)∩closedBall 0 (17/16)) id r
     ((io _ _).inter (io _ _)) jI
     lv F (fun z hz=>v α hs z hz.1 hz.2)
    exact⟨d,hd,fun _ z p o=>x z ⟨p,by simpa[dist_zero_right] using o⟩⟩
  · exact⟨1,i9,fun h=>absurd h hs⟩
 obtain⟨d2,N,A⟩:=g ⟨0,by omega⟩
  (closedBall (pt ⟨0,by omega⟩) (r1 ⟨0,by omega⟩)) id b
  (io _ _) Subset.rfl lv q l
 have R:∀ α:Fin (m+2),∃ d>(0:Q),f α=false ->∀ z∈closedBall (pt α) (r1 α),16/17<=‖z‖ ->∀(u:V3) (t:Fin k->J),‖u‖<=d->‖t‖<=d ->
  (z⁻¹,e α ((z+u.1,u.2),t))∈b:=fun α=>by
  by_cases hs:f α=false
  · obtain⟨d,hd,x⟩:=g α
     (closedBall (pt α) (r1 α)∩{z | 16/17<=‖z‖}) Inv.inv b
     ((io _ _).of_isClosed_subset
      (isClosed_closedBall.inter (isClosed_le ix continuous_norm))
      jI) jI
     (continuousOn_inv₀.mono fun z hz (h0:z=0)=>by
      have K:(16/17:Q)<=‖z‖:=hz.2;rw[h0,jP] at K;linarith)
     q (fun z hz=>n α hs z hz.1 hz.2)
    exact⟨d,hd,fun _ z p o=>x z ⟨p,o⟩⟩
  · exact⟨1,i9,fun h=>absurd h hs⟩
 choose d1 P B using M
 choose d3 L C using R
 let a:Q:=Finset.univ.fold min (min c d2) (fun α:Fin (m+2)=>min (d1 α) (d3 α));have D:0<a:=ck _ (j5 i N) fun α _=>j5 (P α) (L α);have s:a<=min c d2:=cy _ _ _;have j:∀ α,a<=min (d1 α) (d3 α) :=fun α=>b4 Finset.univ (min c d2) (fun α=>min (d1 α) (d3 α)) (jA α)
 exact⟨a,D,s.trans (i6 _ _),fun α hs z p o u t hu ht=>B α hs z p o u t
   (hu.trans ((j α).trans (i6 _ _))) (ht.trans ((j α).trans (i6 _ _))),
  fun w H u t hu ht=>A w H u t
   (hu.trans (s.trans (iw _ _))) (ht.trans (s.trans (iw _ _))),
  fun α hs z p o u t hu ht=>C α hs z p o u t
   (hu.trans ((j α).trans (iw _ _))) (ht.trans ((j α).trans (iw _ _)))⟩
lemma eN(c a e M_M b K_op C_E:Q)
 (h:0<c) (i:c<=a) (f:0<a)
 (m:0<e) (l:1<=M_M) (j:1<=b)
 (k:0<K_op) (g:0<C_E) :
 ∃ v:Q,0<v/\v<=c/\v<=a/\v<=e/4 ∧
  (M_M+2*b+1)*v<=a/\K_op*b*(2*v)<=1/2 ∧
  C_E*(2*v)<=1/2:=by
 have _:0<=M_M:=zero_le_one.trans l
 let d:Q:=min (min (c/2) (e/4))
  (min (a/(2*(M_M+2*b+1))) (min (1/(4*(K_op*b))) (1/(4*C_E))))
 have r:0<M_M+2*b+1:=by linarith
 have o:0<K_op*b:=lc k (i4 i9 j);have n:d<=min (c/2) (e/4):=i6 _ _;have q:d<=min (a/(2*(M_M+2*b+1))) (min (1/(4*(K_op*b))) (1/(4*C_E))):=iw _ _;have p:d<=min (1/(4*(K_op*b))) (1/(4*C_E)):=q.trans (iw _ _);have h1:d<=c:=(n.trans (i6 _ _)).trans (by linarith)
 refine⟨d,j5 (j5 (j4 h) (by positivity))
  (j5 (ld f (by positivity))
   (j5 (ld i9 (by positivity)) (ld i9 (by positivity)))),
  h1,h1.trans i,n.trans (iw _ _),?_,?_,?_⟩
 · calc
    (M_M+2*b+1)*d<=(M_M+2*b+1)*(a/(2*(M_M+2*b+1))) :=iS (q.trans (i6 _ _)) r.le
    _=a/2:=by field_simp [r.ne']
    _<=a:=by linarith
 · calc
    K_op*b*(2*d)<=K_op*b*(2*(1/(4*(K_op*b)))) :=iS (iS (p.trans (i6 _ _)) zero_le_two) o.le
    _=1/2:=by field_simp [o.ne'];ring
 · calc
    C_E*(2*d)<=C_E*(2*(1/(4*C_E))) :=iS (iS (p.trans (iw _ _)) zero_le_two) g.le
    _=1/2:=by field_simp [g.ne'];ring
lemma em{k:ℕ}
 {X:Type} [iP X] [iY (fC 3) X]
 [jJ (zC 3) ∞ X]
 {E:Type} [iP E] [T2Space E] [iY (fC (3+k)) E]
 [jJ (zC (3+k)) ∞ E]
 {B:Type} [iP B] [iY (fC k) B]
 [jJ (zC k) ∞ B]
 {π:E->B} {d0:B} {e1:X->E} (mx:IsDeformation 3 k π d0 e1)
 (γ:aO 3 X) (nu:av X γ)
 {mh b2:Set (J×E)} (n0:IsOpen mh) (mR:IsOpen b2)
 (ny:∀ z∈ball (0:J) (9/8),(z,e1 (γ.g0 z))∈mh)
 (mb:∀ ζ∈ball (0:J) (9/8),(ζ,e1 (γ.gInf ζ))∈b2) :
 let eB:=chartAt (fC k) d0
 ∃ mu:Q,0<mu/\∀ t∈ball (0:Fin k->J) mu,let bt:=eB.symm (eB d0+t)
  ∃ c:aO (3+k) E,a5 3 k π bt c ∧
   ContMDiffOn iC (zC (3+k)) ∞ c.g0 (ball 0 (9/8)) ∧
   ContMDiffOn iC (zC (3+k)) ∞ c.gInf (ball 0 (9/8)) ∧
   mfderiv iC (zC (3+k)) c.g0 0 (1:J)≠0 ∧
   (∀ z∈closedBall (0:J) (17/16),(z,c.g0 z)∈mh) ∧
   (∀ ζ∈closedBall (0:J) (17/16),(ζ,c.gInf ζ)∈b2):=by
 intro eB
 obtain⟨n8,nk,nf,mT,g2,hI,ma,mm,g3⟩:=nu.gc
 let cP:Bool->V3->X:=fun s=>if s then nk else n8
 have h7:∀(hx hv:Bool) (w:J) (a:Fin 2->J),(hx≠hv->w≠0) ->
  cP hv (if hx=hv then(w,a) else(w⁻¹,w•a))=cP hx (w,a):=by
  intro hx hv w a hw
  cases hx<;>cases hv<;>simp only[cP,↓reduceIte,ir,jV]
  · exact g3 w a (hw jY)
  · have nC:=hw Bool.false_ne_true.symm
    have:=g3 w⁻¹ (w•a) (jv nC)
    rw[inv_inv,inv_smul_smul₀ nC] at this;exact this.symm
 obtain⟨e7,mi⟩:=(cF mx mT hI 0 1 i9).2
 let A:Q:=e7.r0/4;have hO:0<A:=by simp only[A];linarith [e7.iL]
 have hX:A<=1/4:=by simp only[A];linarith [mi]
 have dz:0<1/(4*A):=by positivity
 obtain⟨CZero,hS⟩ :=(cF mx nf g2 0 (1/(4*A)) dz).2
 have my:∀ z:J,∃ C:bK k π eB d0 e1 n8 z,C.r0<=1/(4*A) :=fun z=>(cF mx nf g2 z (1/(4*A)) dz).2
 choose Cz mS using my
 obtain⟨mU,l5,nq⟩:=cL
  (io (0:J) (1/A)) (fun z=>by have:=(Cz z).iL;positivity:∀ z,0<(Cz z).r0/4)
 let a0:List J:=mU.toList;let m:ℕ:=a0.length;let N:ℕ:=m+2;let b:Fin N->Bool:=fun α=>if α.1=0 then true else false
 let pt:Fin N->J:=fun α =>
  if h0:α.1=0 then 0
  else if h1:α.1=1 then 0
  else a0.get ⟨α.1-2,by omega⟩
 have l8:∀ α:Fin N,b α=false->‖pt α‖<=1/A:=by
  intro α hs
  by_cases h0:α.1=0
  · rw[show b α=true from if_pos h0] at hs;cases hs
  · by_cases h1:α.1=1
    · rw[show pt α=0 from by dsimp only[pt];rw[dif_neg h0,dif_pos h1],jP];positivity
    · simp only[pt,h0,h1,↓reduceDIte]
      have b0:a0.get ⟨α.1-2,by omega⟩∈mU :=
       Finset.mem_toList.mp (List.get_mem a0 _)
      simpa[mem_closedBall,dist_zero_right] using
       l5 _ b0
 let ch:∀ α:Fin N,bK k π eB d0 e1 (cP (b α)) (pt α):=fun α =>if h0:α.1=0 then
   by simpa only[b,pt,h0,↓reduceIte,↓reduceDIte,cP] using e7
  else if h1:α.1=1 then
   by
   have n4:b α=false:=if_neg h0;have mC:pt α=0:=by dsimp only[pt];rw[dif_neg h0,dif_pos h1]
   exact mC.symm▸n4.symm▸CZero
  else by
   have jt:b α=false:=if_neg h0;have mC:pt α=a0.get ⟨α.1-2,by omega⟩:=by dsimp only[pt];rw[dif_neg h0,dif_neg h1]
   simpa only[jt,mC,cP,ir,↓reduceIte] using
    Cz (a0.get ⟨α.1-2,by omega⟩)
 have S:∀ α:Fin N,0<(ch α).r0:=fun α=>(ch α).iL;have m3:(ch ⟨0,by omega⟩).r0=e7.r0:=rfl
 have c1:∀ α:Fin N,b α=false->(ch α).r0<=1/(4*A):=by
  intro α hs
  by_cases h0:α.1=0
  · rw[show b α=true from if_pos h0] at hs;cases hs
  · by_cases h1:α.1=1
    · have : (ch α).r0=CZero.r0:=by
       dsimp only[ch];rw[dif_neg h0,dif_pos h1]
       have eY:∀(s:Bool) (p:J) (hs:s=false) (hp:p=0),
        (hp.symm▸hs.symm▸CZero:bK k π eB d0 e1 (cP s) p).r0=CZero.r0:=by
        rintro _ _ rfl rfl;rfl
       exact eY (b α) (pt α) (if_neg h0) (by dsimp only[pt];rw[dif_neg h0,dif_pos h1])
      exact this▸hS
    · have eY:∀(s:Bool) (p z:J) (hs:s=false) (hp:p=z),
       (by
        simpa only[hs,hp,cP,ir,↓reduceIte] using Cz z :
        bK k π eB d0 e1 (cP s) p).r0=(Cz z).r0:=by
       rintro _ _ _ rfl rfl;rfl
      have : (ch α).r0=(Cz (a0.get ⟨α.1-2,by omega⟩)).r0:=by
       dsimp only[ch];rw[dif_neg h0,dif_neg h1];exact eY (b α) (pt α) _ (if_neg h0) (by dsimp only[pt];rw[dif_neg h0,dif_neg h1])
      exact this▸mS _
 let hl:Fin N->Q:=fun α=>if α.1=0 then(3/2)*A else(ch α).r0/4
 let r3:Fin N->Q:=fun α=>if α.1=0 then 2*A else(ch α).r0/2
 let r1:Fin N->Q:=fun α=>if α.1=0 then 3*A else(3/4)*(ch α).r0
 have gs:∀ α,0<hl α:=fun α=>by
  dsimp only[hl];split_ifs<;>linarith [hO,S α]
 have bI:∀ α,hl α<r3 α:=fun α=>by
  dsimp only[hl,r3];split_ifs<;>linarith [hO,S α]
 have gg:∀ α,r3 α<r1 α:=fun α=>by
  dsimp only[r3,r1];split_ifs<;>linarith [hO,S α]
 have g6:∀ α,0<r1 α:=fun α=>lt_trans (gs α) (lt_trans (bI α) (gg α))
 have e0:∀ α,r1 α+(ch α).r0/4<=(ch α).r0:=fun α=>by
  dsimp only[r1];split_ifs with h0
  · have : α=⟨0,by omega⟩:=kp h0
    rw[this,m3];simp only[A];linarith [e7.iL]
  · linarith [S α]
 have O:∀ α,b α=false->∀ z∈closedBall (pt α) (r1 α),
  ‖z‖<=(19/16)/A:=by
  intro α hs z hz;have h0:α.1≠0:=fun h=>by rw[show b α=true from if_pos h] at hs;cases hs
  have hr:r1 α<=(3/16)/A:=by
   simp only[r1,h0,↓reduceIte]
   have:=c1 α hs
   calc
    (3/4)*(ch α).r0<=(3/4)*(1/(4*A)):=by nlinarith
    _=(3/16)/A:=by ring
  have hd:‖z-pt α‖<=r1 α:=by simpa[mem_closedBall,dist_eq_norm] using hz
  have hp:=l8 α hs
  calc
   ‖z‖<=‖z-pt α‖+‖pt α‖:=norm_le_insert' z (pt α) |> fun _=>by
    simpa using jM (z-pt α) (pt α)
   _<=(3/16)/A+1/A:=jx (hd.trans hr) hp
   _=(19/16)/A:=by ring
 have gY:∀ α,b α=false->∀ z∈closedBall (pt α) (r3 α),
  ‖z‖<=(9/8)/A:=by
  intro α hs z hz;have h0:α.1≠0:=fun h=>by rw[show b α=true from if_pos h] at hs;cases hs
  have hr:r3 α<=(1/8)/A:=by
   simp only[r3,h0,↓reduceIte]
   have:=c1 α hs
   calc
    (ch α).r0/2<=(1/(4*A))/2:=by linarith
    _=(1/8)/A:=by ring
  have hd:‖z-pt α‖<=r3 α:=by simpa[mem_closedBall,dist_eq_norm] using hz
  have hp:=l8 α hs
  calc
   ‖z‖<=‖z-pt α‖+‖pt α‖:=by simpa using jM (z-pt α) (pt α)
   _<=(1/8)/A+1/A:=jx (hd.trans hr) hp
   _=(9/8)/A:=by ring
 have e2:∀ z∈closedBall (0:J) (1/A),
  ∃ α:Fin N,b α=false/\z∈ball (pt α) (hl α):=by
  intro z hz
  obtain⟨w,nQ,oo⟩:=nq z hz
  have nU:w∈a0:=Finset.mem_toList.mpr nQ
  obtain⟨nx,mY⟩:=List.mem_iff_get.mp nU
  let α:Fin N:=⟨nx.1+2,by have:=nx.2;simp only[N,m] at this ⊢; omega⟩
  have h0:α.1≠0:=by simp[α]
  have h1:α.1≠1:=by simp[α]
  refine⟨α,if_neg h0,?_⟩
  have ns:pt α=w:=by simp[pt,α,←mY]
  have nD:hl α=(Cz w).r0/4:=by
   simp only[hl,h0,↓reduceIte]
   have eY:∀(s:Bool) (p z:J) (hs:s=false) (hp:p=z),(by
     simpa only[hs,hp,cP,ir,↓reduceIte] using Cz z :
     bK k π eB d0 e1 (cP s) p).r0=(Cz z).r0:=by
    rintro _ _ _ rfl rfl;rfl
   have h0':α.1≠0:=by simp[α]
   have h1':α.1≠1:=by simp[α]
   have : (ch α).r0=(Cz w).r0:=by
    have h:=show(ch α).r0=(Cz (a0.get ⟨α.1-2,by omega⟩)).r0 by
     dsimp only[ch];rw[dif_neg h0',dif_neg h1'];exact eY (b α) (pt α) _ (if_neg h0') (by dsimp only[pt];rw[dif_neg h0',dif_neg h1'])
    have nN:a0.get ⟨α.1-2,by omega⟩=w:=by
     rw[←mY];exact iZ a0.get (kp (by dsimp[α];omega))
    rwa[nN] at h
   rw[this]
  rwa[ns,nD]
 let R:Q:=2/A+2
 have h8:10<=R:=by
  have : 8<=2/A:=by rw[le_div_iff₀ hO];linarith
  simp only[R];linarith
 have gZ:∀ α,b α=false->∀ z∈closedBall (pt α) (r1 α),
  z∈ball (0:J) (R-1):=by
  intro α hs z hz;rw[iq,iQ];have h1:=O α hs z hz
  have h2:(19/16)/A<2/A:=by
   exact lI (by norm_num) hO
  simp only[R];linarith
 have gh:∀ α:Fin N,b α=true->α=⟨0,by omega⟩:=by
  intro α hs;by_cases h0:α.1=0
  · exact kp h0
  · rw[show b α=false from if_neg h0] at hs;cases hs
 obtain⟨hY,iJ,gm,gn,g9,gq,gw,e5,gb,g7,iK⟩ :=fV m A hO hX b pt hl r3 r1 (fun _=>rfl) rfl (if_pos (rfl:(0:ℕ)=0))
   (if_pos (rfl:(0:ℕ)=0)) gs bI gY e2
 let K:Fin N->Fin N->Set J:=fun α e =>{z∈closedBall (pt α) (r1 α) |
   (b α≠b e->z≠0) ∧
   aD (b α) (b e) z∈closedBall (pt e) (r1 e)}
 have hE:∀ α e,∀ z∈K α e,b α≠b e->A/2<=‖z‖/\‖z‖<=2/A:=by
  intro α e z ⟨mo,hzne,hg⟩ e6;have d2:z≠0:=hzne e6;have mJ:0<‖z‖:=norm_pos_iff.mpr d2
  by_cases jt:b α=true
  · have og:b e=false:=by cases hb:b e;rfl;exact absurd (jt.trans hb.symm) e6
    have nH:=gh α jt;subst nH;have nt:‖z‖<=3*A:=by simpa[pt,r1,dist_zero_right] using mo
    have gE:‖z⁻¹‖<=(19/16)/A :=O e og z⁻¹ (by rw[aD,if_neg e6] at hg;exact hg)
    have mG:‖z⁻¹‖<=2/A:=gE.trans (l3 (by norm_num) hO.le)
    rw[jO,inv_le_comm₀ mJ (by positivity)] at mG
    have nn:A/2<=‖z‖:=by rwa[inv_div] at mG
    refine⟨nn,nt.trans ?_⟩
    have : 3*A<=2/A:=by rw[le_div_iff₀ hO];nlinarith [hX]
    exact this
  · have g5:b α=false:=by simpa using jt
    have n5:b e=true:=by cases hb:b e;exact absurd (g5.trans hb.symm) e6;rfl
    have nz:=gh e n5;subst nz
    have nt:‖z‖<=2/A:=(O α g5 z mo).trans
     (l3 (by norm_num) hO.le)
    have gE:‖z⁻¹‖<=3*A:=by
     rw[aD,if_neg e6] at hg;have nB:pt ⟨0,by omega⟩=0/\r1 ⟨0,by omega⟩=3*A:=⟨rfl,if_pos (rfl:(0:ℕ)=0)⟩
     rw[nB.1,nB.2,jK,iQ] at hg;linarith
    rw[jO,inv_le_comm₀ mJ (by positivity)] at gE
    refine⟨jl ?_ gE,nt⟩
    rw[←lL,le_div_iff₀ (by positivity:(0:Q)<3*A)];nlinarith [hX]
 have hM:∀ α e,IsCompact (K α e):=by
  intro α e
  refine(io (pt α) (r1 α)).of_isClosed_subset ?_ fun _ h=>h.1
  by_cases hs:b α=b e
  · have : K α e=closedBall (pt α) (r1 α)∩closedBall (pt e) (r1 e):=by
     ext z;simp[K,aD,hs]
    rw[this];exact isClosed_closedBall.inter jZ
  · have : K α e=(closedBall (pt α) (r1 α)∩{z | A/2<=‖z‖}) ∩
     (fun z:J=>z⁻¹) ⁻¹' closedBall (pt e) (r1 e):=by
     ext z;constructor
     · intro hz;exact⟨⟨hz.1,(hE α e z hz hs).1⟩,by simpa[aD,hs] using hz.2.2⟩
     · rintro ⟨⟨h1,nn⟩,h2⟩
       have d2:z≠0:=fun h=>by simp[h] at nn;linarith
       exact⟨h1,fun _=>d2,by simpa[aD,hs] using h2⟩
    rw[this]
    have n3:(closedBall (pt α) (r1 α)∩{z:J | A/2<=‖z‖}) ∩
     (fun z:J=>z⁻¹) ⁻¹' closedBall (pt e) (r1 e) =
     closedBall (pt α) (r1 α)∩{z:J | A/2<=‖z‖/\z⁻¹∈closedBall (pt e) (r1 e)}:=by
     ext z;simp[and_assoc]
    rw[n3];exact isClosed_closedBall.inter
     (bJ (j4 hO) jZ)
 have hH:∀ α e,∀ z∈K α e,aD (b α) (b e) z∈K e α:=by
  intro α e z ⟨h1,e6,h2⟩
  refine⟨h2,fun h=>cA _ _ e6 h.symm,?_⟩
  rwa[a6,cJ]
 let hf:∀ α,Set (V3×(fC k)):=fun α =>(ball (pt α) (2*(ch α).r0)×ˢball 0 (2*(ch α).iH)) ×ˢball 0 (ch α).iI;have hj:∀ α,IsOpen (hf α):=fun α =>(isOpen_ball.prod iv).prod iv;let Wtr:Fin N->Fin N->Set (V3×(fC k)):=fun α e =>hf α∩(ch α).inv ⁻¹' (ch e).U;have cE:∀ α e,IsOpen (Wtr α e):=fun α e =>(ch α).gi.continuousOn.isOpen_inter_preimage (hj α) (ch e).hU;let ψ:Fin N->Fin N->V3×(fC k)->V3:=fun α e qt =>((ch e).fwd ((ch α).inv qt)).1;let dm:Fin N->Fin N->V3->V3:=fun α e q =>if b α=b e then q else(q.1⁻¹,q.1•q.2)
 have hK:∀ α e,ContDiffOn J ∞ (ψ α e) (Wtr α e):=fun α e =>contDiff_fst.comp_contDiffOn
   (((ch e).gj.comp ((ch α).gi.mono jI)
    je).contDiffOn)
 have L:∀ α,∀ z∈closedBall (pt α) (r1 α),
  (((z,(0:Fin 2->J)):V3),(0:Fin k->J))∈hf α:=by
  intro α z hz;have nX:r1 α<2*(ch α).r0:=by have:=e0 α;linarith [S α]
  exact⟨⟨jT hz nX,jE (by linarith [(ch α).iM])⟩,
   jE (ch α).iN⟩
 have hk:∀ α e (q:V3),(q,0)∈Wtr α e->(b α≠b e->q.1≠0) ->dm α e q∈ball (pt e) (2*(ch e).r0)×ˢball 0 (2*(ch e).iH) ->
  ψ α e (q,0)=dm α e q:=by
  intro α e q hq nV nb;dsimp only[ψ];rw[(ch α).central q hq.1.1,←h7 (b α) (b e) q.1 q.2 nV, ←(ch e).central (dm α e q) nb,(ch e).gy (dm α e q,0) ⟨nb,jE (ch e).iN⟩]
 have eF:∀ α e,∀ z∈K α e,
  (((z,(0:Fin 2->J)):V3),(0:Fin k->J))∈Wtr α e:=by
  intro α e z hz;have mV:=L α z hz.1;have na:=L e _ hz.2.2
  refine⟨mV,?_⟩
  change(ch α).inv ((z,0),0)∈(ch e).U
  rw[(ch α).central (z,0) mV.1,←h7 (b α) (b e) z 0 hz.2.1]
  have heq:(if b α=b e then((z,(0:Fin 2->J)):V3) else(z⁻¹,z•0)) =
   (aD (b α) (b e) z,0):=by
   unfold aD;split_ifs<;>simp
  rw[heq,←(ch e).central _ na.1]
  exact(ch e).inv_mem _ na
 let Wtr':Fin N->Fin N->Set (V3×(fC k)):=fun α e =>{qt∈Wtr α e | (qt.1,(0:Fin k->J))∈Wtr α e ∧
   (b α≠b e->qt.1.1≠0) ∧
   dm α e qt.1∈ball (pt e) (2*(ch e).r0)×ˢball 0 (2*(ch e).iH)}
 have cx:∀ α e,IsOpen (Wtr' α e):=by
  intro α e;have n2:IsOpen {qt:V3×(fC k) | (qt.1,(0:Fin k->J))∈Wtr α e} :=(cE α e).preimage (continuous_fst.prodMk ix)
  by_cases hs:b α=b e
  · have : Wtr' α e=(Wtr α e∩{qt | (qt.1,0)∈Wtr α e}) ∩
     Prod.fst ⁻¹' (ball (pt e) (2*(ch e).r0)×ˢball 0 (2*(ch e).iH)):=by
     ext qt;simp[Wtr',dm,hs];tauto
    rw[this];exact((cE α e).inter n2).inter
     ((isOpen_ball.prod iv).preimage jy)
  · have oa:IsOpen {qt:V3×(fC k) | qt.1.1≠0 ∧
     ((qt.1.1⁻¹,qt.1.1•qt.1.2):V3) ∈
      ball (pt e) (2*(ch e).r0)×ˢball 0 (2*(ch e).iH)}:=by
     have hc:ContinuousOn (fun qt:V3×(fC k)=>((qt.1.1⁻¹,qt.1.1•qt.1.2):V3))
      {qt | qt.1.1≠0} :=
      ((continuous_fst.comp jy).continuousOn.inv₀ fun _ h=>h).prodMk
       ((continuous_fst.comp jy).continuousOn.smul
        (continuous_snd.comp jy).continuousOn)
     exact hc.isOpen_inter_preimage
      (isOpen_compl_singleton.preimage (continuous_fst.comp jy))
      (isOpen_ball.prod iv)
    have : Wtr' α e=(Wtr α e∩{qt | (qt.1,0)∈Wtr α e}) ∩
     {qt | qt.1.1≠0/\((qt.1.1⁻¹,qt.1.1•qt.1.2):V3) ∈
      ball (pt e) (2*(ch e).r0)×ˢball 0 (2*(ch e).iH)}:=by
     ext qt;simp[Wtr',dm,hs];tauto
    rw[this];exact((cE α e).inter n2).inter oa
 have hK_in_Wtr':∀ α e,∀ z∈K α e,
  (((z,(0:Fin 2->J)):V3),(0:Fin k->J))∈Wtr' α e:=by
  intro α e z hz
  refine⟨eF α e z hz,eF α e z hz,hz.2.1,?_⟩
  have : dm α e (z,0)=(aD (b α) (b e) z,0):=by
   unfold dm aD;split_ifs<;>simp
  rw[this];exact(L e _ hz.2.2).1
 let eK:Fin N->Fin N->V3×(fC k)->V3:=fun α e qt=>ψ α e qt-dm α e qt.1
 have d3:∀ α e,ContDiffOn J ∞ (eK α e) (Wtr' α e):=by
  intro α e
  refine((hK α e).mono fun _ h=>h.1).sub ?_
  unfold dm;split_ifs with e6
  · exact contDiff_fst.contDiffOn
  ·
   have h1:ContDiffOn J ∞ (fun qt:V3×(fC k)=>qt.1.1) (Wtr' α e) :=(contDiff_fst.comp j7).contDiffOn;have h2:ContDiffOn J ∞ (fun qt:V3×(fC k)=>qt.1.2) (Wtr' α e) :=(contDiff_snd.comp j7).contDiffOn
   exact(h1.inv fun _ h=>h.2.2.1 e6).prodMk (h1.smul h2)
 have hm:∀ α e (q:V3),(q,0)∈Wtr' α e->eK α e (q,0)=0:=fun α e q hq =>sub_eq_zero.mpr (hk α e q hq.1 hq.2.2.1 hq.2.2.2);have m1:=fun α e =>fB (hM α e) (cx α e) (hK_in_Wtr' α e) (d3 α e) (hm α e)
 choose eQ M_tr l9 m9 l7 m7 using m1
 let bp:Fin N->Fin N->J->V3->V3:=fun α e z u =>if b α=b e then 0 else(u.1^2/(z^2*(z+u.1)),u.1•u.2)
 let n:Fin N->Fin N->(fC k)->J->V3->V3:=fun α e t z u =>if α=e then 0 else bp α e z u+eK α e ((z+u.1,u.2),t)
 have F:∀ α t z u,n α α t z u=0:=fun α t z u=>if_pos rfl
 obtain⟨g,o,G,H,T⟩ :
  ∃ d:Q,0<d/\d<=min (A/4) 1/\(∀ α e,d<=eQ α e) ∧
   (∀ α,d<=(ch α).r0/4/\d<=(ch α).iH/\d<=(ch α).iI/2):=by
  let g:Q:=Finset.univ.fold min (min (A/4) 1)
   (fun p:Fin N×Fin N=>min (eQ p.1 p.2)
    (min ((ch p.1).r0/4) (min (ch p.1).iH ((ch p.1).iI/2))))
  have o:0<g :=(fun h:_/\_=>ck _ h.1 h.2) ⟨j5 (by positivity) i9,fun p _ =>
    j5 (l9 p.1 p.2) (j5 (by linarith [S p.1])
     (j5 (ch p.1).iM (j4 (ch p.1).iN)))⟩
  have G:g<=min (A/4) 1:=cy _ _ _;have H:∀ α e,g<=eQ α e:=fun α e =>(b4 Finset.univ (min (A/4) 1) (fun p:Fin N×Fin N=>min (eQ p.1 p.2) (min ((ch p.1).r0/4) (min (ch p.1).iH ((ch p.1).iI/2)))) (jA (α,e))).trans (i6 _ _)
  have T:∀ α,g<=(ch α).r0/4/\g<=(ch α).iH/\g<=(ch α).iI/2 :=fun α=>by
    have h:=(b4 Finset.univ (min (A/4) 1) (fun p:Fin N×Fin N=>min (eQ p.1 p.2) (min ((ch p.1).r0/4) (min (ch p.1).iH ((ch p.1).iI/2)))) (jA (α,α))).trans
     (iw _ _)
    exact⟨h.trans (i6 _ _),(h.trans (iw _ _)).trans (i6 _ _),(h.trans (iw _ _)).trans (iw _ _)⟩
  exact⟨g,o,G,H,T⟩
 obtain⟨eL,g8,mf⟩:∃ M:Q,0<=M/\∀ α e,M_tr α e<=M :=⟨_,cU _ _ _,fun α e=>cb Finset.univ 0 (fun p:Fin N×Fin N=>M_tr p.1 p.2) (jA (α,e))⟩
 let x:Q:=eL+max 2 (96/A^3)+1
 have a2:1<=x:=by
  have:=g8
  have : 0<=max 2 (96/A^3):=jl (by norm_num) (i7 _ _)
  simp only[x];linarith
 have g4:∀ α e,M_tr α e<=eL:=fun α e =>mf α e
 have V:∀(z:J) (u:V3) (r:Q),‖u‖<=r ->
  ((z+u.1,u.2):V3)∈closedBall (z,0) r:=fun z u r hu=>by
  simpa[mem_closedBall,Prod.dist_eq,dist_eq_norm] using
   hu
 have D:∀ α e (t:Fin k->J) (z:J) (u:V3),z∈K α e->‖u‖<=g->‖t‖<=g ->(((z+u.1,u.2):V3),t)∈Wtr' α e ∧
  ψ α e ((z+u.1,u.2),t) =
   (aD (b α) (b e) z,0)+aJ (b α) (b e) z u+n α e t z u:=by
  intro α e t z u hz hu ht;have hA:=H α e
  have b0:=(l7 α e z hz _ (V z u _ (hu.trans hA)) t
   (by simpa[dist_zero_right] using ht.trans hA)).1
  refine⟨b0,?_⟩
  by_cases aI:α=e
  · subst aI;have gE:=(ch α).gy ((z+u.1,u.2),t) b0.1.1;simp only[ψ,gE,cJ,cS,F,kq];ext<;>simp
  · simp only[n,aI,↓reduceIte,eK]
    suffices h0:dm α e (z+u.1,u.2) =
     (aD (b α) (b e) z,0)+aJ (b α) (b e) z u+bp α e z u by
     rw[h0];abel
    by_cases hs:b α=b e
    · simp only[dm,bp,aD,aJ,hs,↓reduceIte,kq];ext<;>simp
    · simp only[dm,bp,aD,aJ,hs,↓reduceIte];have d2:z≠0:=hz.2.1 hs;have ms:z+u.1≠0:=b0.2.2.1 hs;ext i
      · dsimp;exact fm d2 ms
      · dsimp;simp[add_mul]
 have ev:∀ α e (t:Fin k->J) (z:J),z∈K α e->‖t‖<=g ->
  ‖n α e t z 0‖<=x*‖t‖:=by
  intro α e t z hz ht
  by_cases aI:α=e
  · subst aI;simp only[F,jP];positivity
  · have nG:bp α e z 0=0:=by unfold bp;split_ifs<;>simp
    simp only[n,aI,↓reduceIte,nG,lF];have hA:=H α e
    have nZ:=(l7 α e z hz _ (V z 0 _ (by simp[(l9 α e).le])) t
     (by simpa[dist_zero_right] using ht.trans hA)).2
    exact nZ.trans (iU
     ((g4 α e).trans (by simp only[x];linarith [i7 (2:Q) (96/A^3)]))
     (iV t))
 have e8:∀ α e (t:Fin k->J) (z:J) (j l:V3),z∈K α e->‖j‖<=g->‖l‖<=g->‖t‖<=g ->
  ‖n α e t z j-n α e t z l‖<=x*(max ‖j‖ ‖l‖+‖t‖)*‖j-l‖:=by
  intro α e t z j l hz mt mB ht
  by_cases aI:α=e
  · subst aI;simp only[F,k7,jP];positivity
  · simp only[n,aI,↓reduceIte,add_sub_add_comm]
    have hQ:‖bp α e z j-bp α e z l‖ ≤
     max 2 (96/A^3)*max ‖j‖ ‖l‖*‖j-l‖:=by
     unfold bp;split_ifs with hs
     · simp only[k7,jP];positivity
     · exact fj hO (hE α e z hz hs).1
        (mt.trans G) (mB.trans G)
    have hA:=H α e
    have hD:=m7 α e z hz _ (V z j _ (mt.trans hA))
     _ (V z l _ (mB.trans hA)) t
     (by simpa[dist_zero_right] using ht.trans hA)
    have mL:‖((z+j.1,j.2):V3)-(z+l.1,l.2)‖=‖j-l‖:=by
     simp[Prod.norm_def]
    rw[mL] at hD
    have hD':‖eK α e ((z+j.1,j.2),t)-eK α e ((z+l.1,l.2),t)‖ ≤
     eL*‖t‖*‖j-l‖ :=
     hD.trans (iU
      (iU (g4 α e) (iV t)) (iV _))
    have ol:0<=max ‖j‖ ‖l‖:=(iV j).trans (i7 _ _);have om:0<=eL:=g8;have nG:0<=max 2 (96/A^3):=jl (by norm_num) (i7 _ _)
    refine(jM _ _).trans ((jx hQ hD').trans ?_)
    have : max 2 (96/A^3)*max ‖j‖ ‖l‖+eL*‖t‖ ≤
     x*(max ‖j‖ ‖l‖+‖t‖):=by
     simp only[x];nlinarith [iV t]
    calc
     max 2 (96/A^3)*max ‖j‖ ‖l‖*‖j-l‖+eL*‖t‖*‖j-l‖
     = (max 2 (96/A^3)*max ‖j‖ ‖l‖+eL*‖t‖)*‖j-l‖:=by ring
     _<=x*(max ‖j‖ ‖l‖+‖t‖)*‖j-l‖ :=iU this (iV _)
 have ha:∀ α e (t:Fin k->J) (z:J) (u:V3),z∈K α e->‖u‖<=g->‖t‖<=g ->
  ‖n α e t z u‖<=x*(‖t‖+(‖u‖+‖t‖)*‖u‖):=by
  intro α e t z u hz hu ht;have h1:=ev α e t z hz ht;have h2:=e8 α e t z u 0 hz hu (by simp[o.le]) ht
  simp only[jP,max_eq_left (iV u),ja] at h2
  calc
   ‖n α e t z u‖=‖n α e t z 0+(n α e t z u-n α e t z 0)‖:=by
    congr 1;abel
   _<=x*‖t‖+x*(‖u‖+‖t‖)*‖u‖:=(jM _ _).trans (jx h1 h2)
   _=x*(‖t‖+(‖u‖+‖t‖)*‖u‖):=by ring
 have hF:∀ α e (t:Fin k->J) {u:J->V3} {z:J},z∈K α e->‖u z‖<=g->‖t‖<=g ->
  ContDiffAt J ∞ u z->ContDiffAt J ∞ (fun w=>n α e t w (u w)) z:=by
  intro α e t u z hz hu ht e3
  by_cases aI:α=e
  · subst aI;simp only[F];exact kG
  · have b0:=(D α e t z (u z) hz hu ht).1;simp only[n,aI,↓reduceIte]
    have hQ:ContDiffAt J ∞ (fun w=>bp α e w (u w)) z:=by
     unfold bp;split_ifs with hs
     · exact kG
     · have d2:z≠0:=hz.2.1 hs;have ms:z+(u z).1≠0:=b0.2.2.1 hs;have hh:=contDiff_fst.contDiffAt.comp z e3;have mO:=contDiff_snd.contDiffAt.comp z e3
       exact((hh.pow 2).mul (((contDiffAt_id.pow 2).mul
        (contDiffAt_id.add hh)).inv (lU (j9 2 d2) ms))).prodMk
        (hh.smul mO)
    have hN:ContDiffAt J ∞ (fun w=>(((w+(u w).1,(u w).2):V3),t)) z :=((contDiffAt_id.add (contDiff_fst.contDiffAt.comp z e3)).prodMk
      (contDiff_snd.contDiffAt.comp z e3)).prodMk kG
    exact hQ.add (((d3 α e).contDiffAt ((cx α e).mem_nhds b0)).comp z hN)
 have hR:∃ a1:Q,0<a1/\a1<=g ∧
  (∀ α:Fin N,b α=false->∀ z∈closedBall (pt α) (r1 α),‖z‖<=17/16->∀(u:V3) (t:Fin k->J),‖u‖<=a1->‖t‖<=a1 ->(z,(ch α).inv ((z+u.1,u.2),t))∈mh) ∧
  (∀ ζ∈closedBall (pt ⟨0,by omega⟩) (r1 ⟨0,by omega⟩),
   ∀(u:V3) (t:Fin k->J),‖u‖<=a1->‖t‖<=a1 ->
   (ζ,(ch ⟨0,by omega⟩).inv ((ζ+u.1,u.2),t))∈b2) ∧
  (∀ α:Fin N,b α=false->∀ z∈closedBall (pt α) (r1 α),16/17<=‖z‖->∀(u:V3) (t:Fin k->J),‖u‖<=a1->‖t‖<=a1 ->(z⁻¹,(ch α).inv ((z+u.1,u.2),t))∈b2):=by
  have m2:∀(α:Fin N) (Kc:Set J) (ni:J->J) (Ω:Set (J×E)),IsCompact Kc->Kc⊆closedBall (pt α) (r1 α)->ContinuousOn ni Kc->IsOpen Ω ->(∀ z∈Kc,(ni z,(ch α).inv ((z,0),0))∈Ω) ->∃ d>(0:Q),∀ z∈Kc,∀(u:V3) (t:Fin k->J),‖u‖<=d->‖t‖<=d ->(ni z,(ch α).inv ((z+u.1,u.2),t))∈Ω :=fun α _ _ _ oh nO nR ob h0=>eA (ch α) o
    (fun z hz u t hu ht=>by
     have hd:=T α;have hh:‖u.1‖<=g:=(i7 _ _).trans hu;have mO:‖u.2‖<=g:=(i5 _ _).trans hu
     refine⟨⟨?_,?_⟩,mem_ball.mpr (by rw[iQ];linarith [hd.2.2,(ch α).iN])⟩
     · have oj:r1 α<=(3/4)*(ch α).r0:=by
        by_cases h0:α.1=0
        · have jt:α=⟨0,by omega⟩:=kp h0
          have n6:r1 α=3*A:=if_pos h0;have nv:(ch α).r0=e7.r0:=by rw[jt];exact m3
          rw[n6,nv];simp only[A];linarith [e7.iL]
        · exact(show r1 α=(3/4)*(ch α).r0 from if_neg h0).le
       have nY:‖z-pt α‖<=r1 α:=by simpa[mem_closedBall,dist_eq_norm] using hz
       rw[iq,i0,show z+u.1-pt α=(z-pt α)+u.1 by ring]
       have h1:=hd.1;have h2:=S α;exact jT (jM _ _) (by linarith)
     · rw[iq,iQ];linarith [hd.2.1,(ch α).iM])
    oh nO nR ob h0
  exact eX mh b2 n0 mR b pt r1 g o
   (fun α=>(ch α).inv) m2
   (fun α hs z mo hg=>by
    rw[(ch α).central (z,0) (L α z mo).1];simp only[cP,hs,ir,↓reduceIte,ma];exact ny z (ii (by norm_num) hg))
   (fun ζ n9=>by
    have oc:=(ch ⟨0,by omega⟩).central (ζ,0) (L ⟨0,by omega⟩ ζ n9).1
    change(ζ,(ch ⟨0,by omega⟩).inv ((ζ,0),0))∈b2;rw[oc]
    simp only[cP,b,↓reduceIte,mm];have ok:‖ζ‖<=3*A:=by simpa[pt,r1,dist_zero_right] using n9
    exact mb ζ (by rw[iq,iQ];linarith [hX]))
   (fun α hs z mo hg=>by
    have d2:z≠0:=fun h0=>by rw[h0,jP] at hg;linarith
    rw[(ch α).central (z,0) (L α z mo).1];simp only[cP,hs,ir,↓reduceIte,ma,←eo nu z d2]
    exact mb z⁻¹ (by
     rw[iq,iQ,jO];exact jT (inv_anti₀ (by norm_num) hg) (by norm_num)))
 obtain⟨a1,h4,hZ,m8,hy,h5⟩:=hR
 let mX:Q:=A/2;let md:Q:=2/A;have mA:0<mX:=by positivity
 have hV:1<=md:=by
  simp only[md];rw[one_le_div hO];linarith [hX]
 let M_M:Q:=max (mX^2)⁻¹ md;let M_N:Q:=md^2*M_M;have cs:1<=M_M:=hV.trans (i5 _ _);have hB:1<=M_N:=one_le_mul_of_one_le_of_one_le (by nlinarith) cs
 have n7:∀ α e (z:J),z∈K α e->∀ v:V3,‖aJ (b α) (b e) z v‖<=M_M*‖v‖:=fun α e z hz v =>be _ _ mA hV (fun h=>(hE α e z hz h).1)
   (fun h=>(hE α e z hz h).2) v
 have nJ:∀ α e (z:J),z∈K α e->∀ v:V3,‖an (b α) (b e) z v‖<=M_N*‖v‖:=fun α e z hz v =>b8 _ _ mA hV (fun h=>(hE α e z hz h).1)
   (fun h=>(hE α e z hz h).2) v
 have nd:∀ α γ z,z∈closedBall (pt α) (r1 α) ->hY γ (b α) z≠0->z∈K α γ:=fun α γ z hz e6 =>let ⟨d2,b0⟩:=gw γ (b α) z e6
  ⟨hz,d2,iO (ic (gg γ).le b0)⟩
 obtain⟨hJ,gd,gf⟩:∃ rm:Q,1<=rm/\∀ α,r1 α<=rm :=⟨_,cU _ _ _,fun α=>cb Finset.univ 1 r1 (jA α)⟩
 let K_dw:Q:=(N:Q)*iJ*M_M;let K_op:Q:=M_M+(3*hJ*(1+M_N^2)+6*R^2*M_N)*K_dw+1
 have ml:1<=K_op:=by
  have h1:0<=K_dw:=jH (jH (Nat.cast_nonneg N) (jl ik g7)) (jl ik cs);have h2:0<=3*hJ*(1+M_N^2)+6*R^2*M_N:=kw (jH (jH (by norm_num) (jl ik gd)) (kw ik (lf M_N))) (jH (jH (by norm_num) (lf R)) (jl ik hB))
  have h3:0<=M_M:=jl ik cs;exact lO (kw h3 (jH h2 h1))
 let nT:dy:=⟨m,A,hO,hX,b,pt,r3,r1,gg,g6,fun _=>rfl,rfl,if_pos (rfl:(0:ℕ)=0),if_pos (rfl:(0:ℕ)=0),gh,gY,R,rfl,h8,gZ,hY,gm,gn,g9,gq,gw,e5,gb,iJ,g7,iK,K,fun _ _=>rfl,hE,hH,hJ,gd,gf⟩;let C_def:Q:=x*(M_M+2*x+2);let C_E:Q:=M_M*C_def+(1+M_M)*(3*hJ*((N:Q)*iJ*M_M*C_def))+1;have hG:0<=M_M:=jl ik cs;have nF:0<=M_N:=jl ik hB;have mI:0<=iJ:=jl ik g7;have mH:0<=hJ:=jl ik gd;have cB:0<K_op:=i4 i9 ml;have eM:0<=C_def:=jH (jl ik a2) (by linarith)
 have mn:1<=C_E:=lO (kw (jH hG eM)
  (jH (by linarith) (jH (jH (by norm_num) mH)
   (jH (jH (jH (Nat.cast_nonneg N) mI) hG) eM))))
 have mj:0<C_E:=i4 i9 mn;let mc:Q:=r1 ⟨1,lY m⟩;have hi:0<mc:=g6 ⟨1,lY m⟩
 obtain⟨δ,e9,e4,d1,mE,mz,m4,mP⟩ :=eN a1 g mc M_M x K_op C_E h4 hZ o hi cs a2 cB mj
 obtain⟨mu,mg,mQ,mK⟩ :
  ∃ v:Q,0<v/\v<=δ/\v<=δ/(2*K_op*x) :=
  ⟨min δ (δ/(2*K_op*x)),j5 e9 (ld e9 (lc (lc zero_lt_two cB) (i4 i9 a2))),i6 _ _,iw _ _⟩
 refine⟨mu,mg,?_⟩
 intro t ht;have mv:‖t‖<mu:=by simpa[mem_ball,dist_zero_right] using ht
 have it:‖t‖<=δ:=mv.le.trans mQ;have P:‖t‖<=g:=it.trans d1;have ih:‖t‖<=a1:=it.trans e4
 have me:K_op*(x*‖t‖)<=δ/2:=by
  have h:‖t‖<=δ/(2*K_op*x):=mv.le.trans mK;have hp:0<K_op*x:=lc cB (i4 i9 a2)
  calc
   K_op*(x*‖t‖)<=K_op*x*(δ/(2*K_op*x)):=by
    rw[←ji];exact iS h hp.le
   _=δ/2:=by field_simp [hp.ne']
 obtain⟨uF,Y,g1,mq⟩ :=eu nT hM (fun α e=>n α e t) x g δ ‖t‖
   a2 e9 d1 (by linarith [G.trans (i6 _ _),hX]) (iV t) it mz (by rw[←ji];exact m4) me mP
   (fun α z uv=>F α t z uv)
   (fun α γ ua n1 nI c0 he=>by
    by_cases m5:α=γ
    · subst m5;simp only[F];exact ki
    · simp only[n,m5,↓reduceIte];have b0:=(D α γ t c0 (ua c0) he (nI c0 he.1) P).1;have e3:ContinuousWithinAt (ua) (K α γ) c0 :=(n1 c0 he.1).mono fun _ h=>h.1
      have nL:ContinuousWithinAt (fun z=>bp α γ z (ua z)) (K α γ) c0:=by
       unfold bp;split_ifs with hs
       · exact ki
       · have hh:=continuous_fst.continuousAt.comp_continuousWithinAt e3;have mO:=continuous_snd.continuousAt.comp_continuousWithinAt e3
         exact((hh.pow 2).div
          ((continuousWithinAt_id.pow 2).mul (continuousWithinAt_id.add hh))
          (lU (j9 2 (he.2.1 hs)) (b0.2.2.1 hs))).prodMk (hh.smul mO)
      have nP:ContinuousWithinAt (fun z=>(((z+(ua z).1,(ua z).2):V3),t))
       (K α γ) c0 :=
       ((continuousWithinAt_id.add (continuous_fst.continuousAt.comp_continuousWithinAt e3)
        ).prodMk (continuous_snd.continuousAt.comp_continuousWithinAt e3)).prodMk
        ki
      have nA:ContinuousAt (eK α γ) (((c0+(ua c0).1,(ua c0).2):V3),t) :=(d3 α γ).continuousOn.continuousAt ((cx α γ).mem_nhds b0);exact nL.add (ContinuousAt.comp_continuousWithinAt (f:=fun z:J=>(((z+(ua z).1,(ua z).2):V3),t)) nA nP))
   (fun α e {ua z} hP hb hc=>hF α e t hP hb P hc)
   (fun α e z uv hP hb=>ha α e t z uv hP hb P)
   (fun α e z hP=>ev α e t z hP P)
   (fun α e z j l hP nr nj=>e8 α e t z j l hP nr nj P)
   (fun α e γ z uv l6 mw nE m6=>by
    set z':=aD (b α) (b e) z
    have nh:z'∈K e γ:=⟨l6.2.2,fun h=>by
     by_cases h1:b α=b e
     · simpa[z',aD,h1] using mw.2.1 (h1.trans_ne h)
     · exact cA _ _ l6.2.1 h1,by rw[a6];exact mw.2.2⟩
    let u':V3:=aJ (b α) (b e) z uv+n α e t z uv;have b1:=D α e t z (uv) l6 nE P;have l4:=D α γ t z (uv) mw nE P;have hT:=D e γ t z' u' nh m6 P
    have mN:(ch e).inv ((z'+u'.1,u'.2),t) =
     (ch α).inv ((z+(uv).1,(uv).2),t):=by
     set p:=(ch α).inv ((z+(uv).1,(uv).2),t);have nS:p∈(ch e).U:=b1.1.1.2
     obtain⟨ct,dw⟩:=(ch e).gz p nS
     have mF:((ch e).fwd p).1=(z'+u'.1,u'.2):=by
      change ψ α e _=_;rw[b1.2];ext<;>simp[z',u',add_assoc]
     have m0:((ch e).fwd p).2=t:=by
      have od:=(ch α).proj _ b1.1.1.1;have mD:=(ch e).proj ((ch e).fwd p) ct;rw[dw] at mD;have heq:=iZ eB (mD.symm.trans od);rw[eB.right_inv ((ch e).gr _ ct.2),eB.right_inv ((ch α).gr _ b1.1.1.1.2)] at heq;exact j3 heq
     rw[←mF,←m0,Prod.mk.eta,dw]
    have eE:ψ α γ ((z+(uv).1,(uv).2),t)=ψ e γ ((z'+u'.1,u'.2),t):=by
     dsimp only[ψ];rw[mN]
    rw[l4.2,hT.2] at eE
    have m9:aJ (b e) (b γ) z' (aJ (b α) (b e) z (uv)) =
     aJ (b α) (b γ) z (uv):=by
     by_cases h1:b α=b e
     · simp only[z',h1,cJ,cS]
     · exact co _ _ _ (fun _=>l6.2.1 h1) _
    have mM:n α γ t z uv=aJ (b e) (b γ) z' (n α e t z uv) +
     n e γ t z' u':=by
     simp only[u',cz,m9,a6,z'] at eE
     have : (aD (b α) (b γ) z,(0:Fin 2->J)) +aJ (b α) (b γ) z (uv)+n α γ t z (uv) =
      (aD (b α) (b γ) z,0)+aJ (b α) (b γ) z (uv) +(aJ (b e) (b γ) (aD (b α) (b e) z) (n α e t z uv) +n e γ t (aD (b α) (b e) z) u'):=by
      rw[eE];abel
     exact j3 this
    exact mM)
 let bt:B:=eB.symm (eB d0+t);let c2:Fin N->J->E:=fun α z=>(ch α).inv ((z+(uF α z).1,(uF α z).2),t)
 have Z:∀ α,∀ z∈closedBall (pt α) (r1 α),
  (((z+(uF α z).1,(uF α z).2):V3),t)∈hf α:=by
  intro α z hz;have nK:‖uF α z‖<=g:=(Y α z hz).trans d1
  obtain⟨h1,h2,h3⟩:=T α
  refine⟨⟨?_,?_⟩,?_⟩
  · rw[iq,i0];have nY:‖z-pt α‖<=r1 α:=by simpa[mem_closedBall,dist_eq_norm] using hz
    have hh:‖(uF α z).1‖<=(ch α).r0/4:=((i7 _ _).trans nK).trans h1
    calc
     ‖z+(uF α z).1-pt α‖=‖(z-pt α)+(uF α z).1‖:=by congr 1;ring
     _<=‖z-pt α‖+‖(uF α z).1‖:=jM _ _
     _<2*(ch α).r0:=by linarith [e0 α,S α]
  · rw[iq,iQ];exact jT (((i5 _ _).trans nK).trans h2) (by linarith [(ch α).iM])
  · rw[iq,iQ];exact jT (P.trans h3) (by linarith [(ch α).iN])
 have gI:∀ α,∀ z∈closedBall (pt α) (r1 α),π (c2 α z)=bt :=fun α z hz=>(ch α).proj _ (Z α z hz)
 have ho:∀ α,
  ContMDiffOn iC (zC (3+k)) ∞ (c2 α) (ball (pt α) (r1 α)):=by
  intro α;have e3:ContDiffOn J ∞ (uF α) (ball (pt α) (r1 α)) :=(g1 α).contDiffOn iv
  have hN:ContDiffOn J ∞
   (fun z=>(((z+(uF α z).1,(uF α z).2):V3),t)) (ball (pt α) (r1 α)) :=
   ((contDiffOn_id.add (contDiff_fst.comp_contDiffOn e3)).prodMk
    (contDiff_snd.comp_contDiffOn e3)).prodMk jN
  exact(ch α).gi.comp hN.contMDiffOn
   fun z hz=>Z α z (iO hz)
 have hL:∀ α e,∀ z∈K α e,c2 e (aD (b α) (b e) z)=c2 α z:=by
  intro α e z hz;have nc:=D α e t z (uF α z) hz ((Y α z hz.1).trans d1) P;have oe:=sub_eq_zero.mp (mq α e z hz)
  have nw:aJ (b α) (b e) z (uF α z)+n α e t z (uF α z) =
   uF e (aD (b α) (b e) z):=by
   have : uF e (aD (b α) (b e) z) -
    aJ (b α) (b e) z (uF α z)=n α e t z (uF α z):=oe
   rw[←this];abel
  have mF:((ch e).fwd (c2 α z)).1 =
   (aD (b α) (b e) z+(uF e (aD (b α) (b e) z)).1,(uF e (aD (b α) (b e) z)).2):=by
   change ψ α e _=_;rw[nc.2,add_assoc,nw];apply kH<;>simp
  obtain⟨ct,dw⟩:=(ch e).gz (c2 α z) nc.1.1.2
  have m0:((ch e).fwd (c2 α z)).2=t:=by
   have mD:=(ch e).proj _ ct;rw[dw] at mD;have heq:=iZ eB (mD.symm.trans (gI α z hz.1));rw[eB.right_inv ((ch e).gr _ ct.2),eB.right_inv ((ch α).gr _ (Z α z hz.1).2)] at heq;exact j3 heq
  exact(iZ (ch e).inv (kH mF m0)).symm.trans dw
 let y:Fin N:=⟨1,lY m⟩;have hn:pt y=0:=rfl
 have ng:DifferentiableOn J (fun z=>(uF y z).1) (ball 0 (r1 y)):=by
  have hc:ContDiffOn J ∞ (fun z=>(uF y z).1) (ball (pt y) (r1 y)) :=contDiff_fst.comp_contDiffOn ((g1 y).contDiffOn iv);rw[hn] at hc;exact hc.differentiableOn (by simp)
 have np:∀ z∈closedBall (0:J) (r1 y/2),‖(uF y z).1‖<=r1 y/4:=by
  intro z hz
  have hz':z∈closedBall (pt y) (r1 y):=by
   rw[hn];exact js (half_le_self (g6 y).le) hz
  exact((i7 _ _).trans (Y y z hz')).trans mE
 have nm:∀ z∈ball (0:J) (r1 y),((ch y).fwd (c2 y z)).1.1=z+(uF y z).1:=by
  intro z hz
  have hz':z∈closedBall (pt y) (r1 y):=by
   rw[hn];exact iO hz
  exact iZ (fun p:V3×(fC k)=>p.1.1) ((ch y).gy _ (Z y z hz'))
 have nl:il (zC (3+k)) iC
  (fun p=>((ch y).fwd p).1.1) (c2 y 0):=by
  have d2:(0:J)∈closedBall (pt y) (r1 y):=by
   rw[hn];exact k5 (g6 y).le
  have oi:ContMDiffOn (zC (3+k)) iC ∞
   (fun p=>((ch y).fwd p).1.1) (ch y).U :=
   ((contDiff_fst.comp j7).contMDiff).comp_contMDiffOn (ch y).gj
  exact(oi.contMDiffAt ((ch y).hU.mem_nhds ((ch y).inv_mem _ (Z y 0 d2)))).mdifferentiableAt (by simp)
 exact eT π bt mh b2 A hO hX b pt hl r3 r1
  (fun _=>rfl) rfl hn
  (if_pos (rfl:(0:ℕ)=0)) g6 bI gg gh e2
  c2 gI ho (fun α e z h1 h2 h3=>hL α e z ⟨h1,h2,h3⟩)
  (fun z=>(uF y z).1) (fun p=>((ch y).fwd p).1.1)
  ng np nm nl
  (fun α g5 z mr mJ=>m8 α g5 z mr mJ (uF α z) t ((Y α z mr).trans e4) ih)
  (fun ζ mZ=>hy ζ mZ _ t ((Y _ ζ mZ).trans e4) ih)
  (fun α g5 z mr nM=>h5 α g5 z mr nM (uF α z) t ((Y α z mr).trans e4) ih)
lemma bR{k:ℕ}
 {X:Type} [iP X] [CompactSpace X] [iY (fC 3) X]
 [jJ (zC 3) ∞ X]
 {E:Type} [iP E] [T2Space E] [iY (fC (3+k)) E]
 [jJ (zC (3+k)) ∞ E]
 {B:Type} [iP B] [iY (fC k) B]
 [jJ (zC k) ∞ B]
 {π:E->B} {e:B} {U:X->E} (ch:IsDeformation 3 k π e U)
 {b:Q} {F:(fC k)->X->E} (P:0<b)
 (Y:∀ t∈ball (0:Fin k->J) b,ContMDiff (zR 3) (zR (3+k)) ∞ (F t))
 (v:∀ t∈ball (0:Fin k->J) b,∀ x:X,π (F t x)=(chartAt (fC k) e).symm (chartAt (fC k) e e+t))
 (d1:∀ x:X,F 0 x=U x)
 (V:ContinuousOn (fun tx:(fC k)×X=>F tx.1 tx.2)
  (ball 0 b×ˢSet.univ))
 (N:aO 3 X) (dw:av X N) :
 ∃ f:Q,0<f/\f<=b/\∀ t∈ball (0:Fin k->J) f,let bt:=(chartAt (fC k) e).symm (chartAt (fC k) e e+t)
  ∀(Xt:Type) [iP Xt] [iY (fC 3) Xt]
   [jJ (zC 3) ∞ Xt]
   (jt:Xt->E) (_hjt:IsComplexFiber 3 k π bt jt)
   (inv:E->Xt)
   (_hright:∀ p:E,π p=bt->jt (inv p)=p)
   (_hloc:∀ p:E,π p=bt->∃(W:Set E) (R:E->Xt),IsOpen W/\p∈W ∧
    ContMDiffOn (zC (3+k)) (zC 3) ∞ R W ∧
    ∀ q∈W,π q=bt->inv q=R q)
   (a1:∀ y:Xt,TangentSpace (zC 3) y [⋀^Fin 2]→L[Q] Q),
   IsKahlerForm 3 a1 ->
   0<ab 3 (a7 3 3 (inv∘F t) a1) N:=by
 have : jJ (zR 3) ∞ X:=aH 3 X;have : jJ (zR (3+k)) ∞ E:=aH (3+k) E;have m:∀ z:J,8/9<‖z‖->‖z‖<9/8->N.gInf z⁻¹=N.g0 z :=fun z h1 _=>eo dw z fun h=>by rw[h,jP] at h1;linarith
 obtain⟨d3,eL,c0,d0,bI,G,b2,H,e5⟩ :=df ch N m
 obtain⟨ev,e8,e1⟩:=em ch N dw bI G b2 H
 have D:∀(g:J->X) (Ω:Set (J×E)),ContinuousOn g (ball 0 (9/8))->IsOpen Ω ->(∀ z∈ball (0:J) (9/8),(z,U (g z))∈Ω) ->∃ d:Q,0<d/\d<=b/\∀ t∈ball (0:Fin k->J) d,
   ∀ z∈closedBall (0:J) (17/16),(z,F t (g z))∈Ω:=by
  intro g Ω gE g3 c1
  have bp:ContinuousOn (fun tz:(fC k)×J=>(tz.2,F tz.1 (g tz.2)))
   (ball 0 b×ˢball 0 (9/8)) :=
   continuousOn_snd.prodMk (V.comp
    (continuousOn_fst.prodMk (gE.comp continuousOn_snd fun _ h=>h.2))
    fun _ h=>⟨h.1,mem_univ _⟩)
  have eY:∀ z:J,∃ d>(0:Q),z∈closedBall (0:J) (17/16)->d<=b ∧
   ∀ t∈ball (0:Fin k->J) d,∀ w∈ball z d,w∈closedBall (0:J) (17/16)->(w,F t (g w))∈Ω:=by
   intro z
   by_cases hz:z∈closedBall (0:J) (17/16)
   · have e0:z∈ball (0:J) (9/8) :=
      ii (by norm_num) hz
     have g5:ContinuousAt (fun tz:(fC k)×J=>(tz.2,F tz.1 (g tz.2))) (0,z) :=bp.continuousAt ((isOpen_ball.prod iv).mem_nhds
       ⟨jE P,e0⟩)
     have e9:((0:Fin k->J),z)∈(fun tz:(fC k)×J=>(tz.2,F tz.1 (g tz.2))) ⁻¹' Ω:=by
      change(z,F 0 (g z))∈Ω;rw[d1];exact c1 z e0
     obtain⟨ε,g2,hb⟩:=Metric.mem_nhds_iff.mp (g5.preimage_mem_nhds (g3.mem_nhds e9))
     refine⟨min b ε,j5 P g2,fun _=>⟨i6 _ _,fun t ht w hw _ =>by
       have eQ:(t,w)∈ball ((0:Fin k->J),z) ε:=by
        simp only[iq,kP] at ht hw ⊢;exact max_lt (i4 ht (iw _ _)) (i4 hw (iw _ _))
       exact hb eQ⟩⟩
   · exact⟨1,i9,fun h=>absurd h hz⟩
  choose dz d2 aI using eY
  obtain⟨S,eK,cE⟩:=cL (io (0:J) (17/16)) d2
  refine⟨S.fold min b dz,ck S P fun s _=>d2 s,cy S b dz,fun t ht z hz => ?_⟩
  obtain⟨s,e7,g4⟩:=cE z hz
  have eM:=b4 S b dz e7
  exact(aI s (eK s e7)).2 t (mem_ball.mpr (i4 (mem_ball.mp ht) eM)) z g4 hz
 obtain⟨cs,c2,O,g8⟩:=D N.g0 eL N.gx.continuousOn bI b2
 obtain⟨ct,cx,_,eB⟩:=D N.gInf c0 N.gl.continuousOn G H
 let f:Q:=min (min cs ct) (min d3 ev);have o:0<f:=j5 (j5 c2 cx) (j5 d0 e8);have n:f<=b:=((i6 _ _).trans (i6 _ _)).trans O
 refine⟨f,o,n,?_⟩
 intro t ht bt Xt _ _ _ jt eF inv b0 i a1 b1;have : jJ (zR 3) ∞ Xt:=aH 3 Xt;have Z:t∈ball (0:Fin k->J) b:=ic n ht;have e4:t∈ball (0:Fin k->J) cs :=ic ((i6 _ _).trans (i6 _ _)) ht;have e2:t∈ball (0:Fin k->J) ct :=ic ((i6 _ _).trans (iw _ _)) ht;have gs:t∈ball (0:Fin k->J) d3 :=ic ((iw _ _).trans (i6 _ _)) ht;have eE:t∈ball (0:Fin k->J) ev :=ic ((iw _ _).trans (iw _ _)) ht
 obtain⟨l,c,K,M,u,A,r⟩:=e1 t eE
 let T:aO (3+k) E:=N.comp (F t) (Y t Z);have C:a5 3 k π bt T :=⟨fun z _=>v t Z _,fun ζ _=>v t Z _,fun z h1 h2=>iZ (F t) (m z h1 h2)⟩
 have j:ContMDiff (zR 3) (zR 3) ∞ (inv∘F t):=by
  rw[←contMDiffOn_univ]
  exact ar i jR (Y t Z).contMDiffOn
   fun x _=>v t Z x
 have dm:=bG j a1 N;have cB:N.comp (inv∘F t) j=a4 inv i T C.1 C.2.1:=rfl
 have e6:=e5 t gs T l C c
  (fun z hz=>⟨g8 t e4 z hz,A z hz⟩)
  (fun ζ e3=>⟨eB t e2 ζ e3,r ζ e3⟩)
  Xt inv i (bQ b1)
 rw[dm,cB,e6];let a:aO 3 Xt:=a4 inv i l c.1 c.2.1;have a0:ContMDiffOn iC (zC 3) ∞ a.g0 (ball 0 (9/8)) :=bs i iv K c.1;have cP:ContMDiffOn iC (zC 3) ∞ a.gInf (ball 0 (9/8)) :=bs i iv M c.2.1
 have a2:mfderiv iC (zC 3) a.g0 0 (1:J)≠0:=by
  intro h0
  have g1:jt∘a.g0 =ᶠ[𝓝 (0:J)] l.g0 :=iT (jF 0 (by norm_num))
    fun z hz=>b0 (l.g0 z) (c.1 z hz)
  have hc:=(i2 (0:J) (eF.1.mdifferentiable (by simp) _)
   ((a0.mdifferentiableOn (by simp)).mdifferentiableAt
    (jF 0 (by norm_num)))).symm.trans g1.mfderiv_eq
  have hv:=iZ (fun L=>L (1:J)) hc
  change mfderiv (zC 3) (zC (3+k)) jt (a.g0 0)
   (mfderiv iC (zC 3) a.g0 0 (1:J)) =
   mfderiv iC (zC (3+k)) l.g0 0 (1:J) at hv
  rw[h0,lS] at hv;exact u hv.symm
 exact d4 b1 a a0 cP a2
end KodairaStability
end
end Mo422823
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422823.main) := by
 intro hmain
 obtain⟨k,E,B,tE,hT2E,_,cE,hME,tB,_,_,_,cB,hMB,π,b₀,j₀,hdef,hkah⟩ :=hmain 3 Mo422823.aU Mo422823.de
 obtain⟨δF,F,hδF,hF_base,hF_sm,hF_π,hF_0,hF_cont⟩ :=Mo422823.dl hdef
 obtain⟨δ1,hδ1,hδ1F,hpos1⟩:=Mo422823.bR hdef hδF
  hF_sm hF_π hF_0 hF_cont Mo422823.bc Mo422823.ef
 obtain⟨δ2,hδ2,_,hpos2⟩:=Mo422823.bR hdef hδF
  hF_sm hF_π hF_0 hF_cont Mo422823.dt Mo422823.ee
 obtain⟨δ3,hδ3,_,hpos3⟩:=Mo422823.bR hdef hδF
  hF_sm hF_π hF_0 hF_cont Mo422823.ex Mo422823.fa
 let eB:=chartAt (Fin k->ℂ) b₀;let δ:ℝ:=min δ1 (min δ2 δ3);have hδ:0<δ:=lt_min hδ1 (lt_min hδ2 hδ3);have hδ_le_F:δ<=δF:=(min_le_left _ _).trans hδ1F;let V:Set (Fin k->ℂ):=eB.target∩ball (eB b₀) δ;have hV_open:IsOpen V:=eB.open_target.inter isOpen_ball;let U:Set B:=eB.symm '' V;have hU_open:IsOpen U:=eB.symm.isOpen_image_of_subset_source hV_open inter_subset_left;have hb₀_U:b₀∈U:=⟨eB b₀,⟨eB.map_source (mem_chart_source _ b₀),mem_ball_self hδ⟩,eB.left_inv (mem_chart_source _ b₀)⟩
 obtain⟨bt,hbtU,Xt,tXt,_,_,_,cXt,hMXt,jt,hjt,ωt,hωt⟩ :=hkah U (hU_open.mem_nhds hb₀_U)
 rcases hbtU with⟨w,⟨hw_tgt,hw_ball⟩,rfl⟩
 let t:Fin k->ℂ:=w-eB b₀
 have ht_δ:t∈ball (0:Fin k->ℂ) δ:=by
  simpa[t,mem_ball,dist_eq_norm] using hw_ball
 have hbw:eB b₀+t=w:=add_sub_cancel (eB b₀) w;have htF:t∈ball (0:Fin k->ℂ) δF:=ball_subset_ball hδ_le_F ht_δ;have ht1:t∈ball (0:Fin k->ℂ) δ1:=ball_subset_ball (min_le_left _ _) ht_δ;have ht2:t∈ball (0:Fin k->ℂ) δ2 :=ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) ht_δ;have ht3:t∈ball (0:Fin k->ℂ) δ3 :=ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) ht_δ
 have hjt':OMA.S_mo_422823.IsComplexFiber 3 k π (eB.symm (eB b₀+t)) jt:=by
  rwa[hbw]
 have hy₀_mem:F t (Mo422823.bc.g0 0)∈range jt:=by
  rw[hjt'.2.2.2];exact hF_π t htF _
 obtain⟨y₀,_⟩:=hy₀_mem
 obtain⟨inv,hright,_,hloc⟩:=Mo422823.eV hjt' y₀
 have : IsManifold 𝓘(ℝ,Fin 3->ℂ) ∞ Mo422823.aU :=Mo422823.aH 3 Mo422823.aU;have : IsManifold 𝓘(ℝ,Fin (3+k)->ℂ) ∞ E :=Mo422823.aH (3+k) E;have : IsManifold 𝓘(ℝ,Fin 3->ℂ) ∞ Xt:=Mo422823.aH 3 Xt
 have hinvF_sm:ContMDiff 𝓘(ℝ,Fin 3->ℂ) 𝓘(ℝ,Fin 3->ℂ) ∞ (inv∘F t):=by
  rw[←contMDiffOn_univ]
  exact Mo422823.ar hloc isOpen_univ (hF_sm t htF).contMDiffOn
   fun x _=>hF_π t htF x
 have hη_closed:Mo422823.aV 3
  (Mo422823.a7 3 3 (inv∘F t) ωt) :=
  Mo422823.bZ hinvF_sm (Mo422823.bQ hωt)
 have h1:=hpos1 t ht1 Xt jt hjt' inv hright hloc ωt hωt;have h2:=hpos2 t ht2 Xt jt hjt' inv hright hloc ωt hωt;have h3:=hpos3 t ht3 Xt jt hjt' inv hright hloc ωt hωt;have hsum:=Mo422823.cu hη_closed;linarith
