import OMAStatements.S_mo_144456
open MeasureTheory Topology Filter Set Function
open scoped ENNReal ComplexOrder InnerProductSpace Pointwise
namespace OMA.P_mo_144456
open OMA.S_mo_144456
noncomputable section
abbrev RR:=ℝ
abbrev KK:=ℂ
abbrev Rd (d:ℕ):=Fin d->RR
abbrev Ix (d m:ℕ):=Fin d->Fin (2^m)
abbrev Hmp (d:ℕ) {Ω:Type} [MeasurableSpace Ω] [AddAction (Rd d) Ω] (μ:Measure Ω):=∀ t:Rd d,MeasurePreserving (t+ᵥ·) μ μ
abbrev CPH (d:ℕ) {Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω):=CrossedProductHilbert d μ
abbrev GH (d:ℕ) {Ω:Type} [MeasurableSpace Ω] [AddAction (Rd d) Ω] (μ:Measure Ω) (Ξ:Set Ω) (r:RR):=GroupoidHilbert d μ Ξ r
abbrev TG (d:ℕ) {Ω:Type} [AddAction (Rd d) Ω] (Ξ:Set Ω):=TransversalGroupoid d Ξ
abbrev gM (d:ℕ) {Ω:Type} [MeasurableSpace Ω] [AddAction (Rd d) Ω] (μ:Measure Ω) (Ξ:Set Ω) (r:RR):=groupoidMeasure d μ Ξ r
abbrev tM (d:ℕ) {Ω:Type} [MeasurableSpace Ω] [AddAction (Rd d) Ω] (μ:Measure Ω) (Ξ:Set Ω) (r:RR):=transverseMeasure d μ Ξ r
abbrev gVN (d:ℕ) {Ω:Type} [MeasurableSpace Ω] [AddAction (Rd d) Ω] (μ:Measure Ω) (Ξ:Set Ω) (r:RR):=groupoidVNAlgebra d μ Ξ r
abbrev cpVN (d:ℕ) {Ω:Type} [MeasurableSpace Ω] [AddAction (Rd d) Ω] (μ:Measure Ω):=crossedProductVNAlgebra d μ
abbrev fB (d:ℕ) {Ω:Type} [AddAction (Rd d) Ω] (Ξ:Set Ω) (r:RR):=flowBox d Ξ r
abbrev fBR (d:ℕ) {Ω:Type} [AddAction (Rd d) Ω] (Ξ:Set Ω) (r:RR):=flowBoxRetract d Ξ r
abbrev gG (d:ℕ) {Ω:Type} [MeasurableSpace Ω] [AddAction (Rd d) Ω] (μ:Measure Ω) (Ξ:Set Ω) (r:RR):=groupoidGens d μ Ξ r
abbrev cpG (d:ℕ) {Ω:Type} [MeasurableSpace Ω] [AddAction (Rd d) Ω] (μ:Measure Ω):=crossedProductGens d μ
abbrev FBG (d:ℕ) {Ω:Type} [AddAction (Rd d) Ω] (Ξ:Set Ω) (r:RR):=FlowBoxGroupoid d Ξ r
abbrev IOE {α β:Type*} [TopologicalSpace α] [TopologicalSpace β] (f:α->β):=IsOpenEmbedding f
abbrev ISP {A:Type*} [Mul A] [Star A] (p:A):=IsStarProjection p
abbrev MSt {α:Type*} [MeasurableSpace α] (s:Set α):=MeasurableSet s
abbrev MBl {α β:Type*} [MeasurableSpace α] [MeasurableSpace β] (f:α->β):=Measurable f
abbrev MP {α β:Type*} [MeasurableSpace α] [MeasurableSpace β] (f:α->β) (μa:Measure α) (μb:Measure β):=MeasurePreserving f μa μb
abbrev MEm {α β:Type*} [MeasurableSpace α] [MeasurableSpace β] (f:α->β):=MeasurableEmbedding f
abbrev VNA (H:Type*) [NormedAddCommGroup H] [InnerProductSpace KK H] [CompleteSpace H]:=VonNeumannAlgebra H
alias cSA:=ContinuousLinearMap.star_eq_adjoint
alias cAR:=ContinuousLinearMap.adjoint_inner_right
alias cAL:=ContinuousLinearMap.adjoint_inner_left
alias cAC:=ContinuousLinearMap.adjoint_comp
alias cAA:=ContinuousLinearMap.adjoint_adjoint
alias cEA:=ContinuousLinearMap.eq_adjoint_iff
alias cCO:=ContinuousLinearMap.comp_assoc
alias cEx0:=ContinuousLinearMap.ext
alias cMA:=ContinuousLinearMap.mul_apply
alias cOA:=ContinuousLinearMap.one_apply
alias cZA:=ContinuousLinearMap.zero_apply
alias cSm:=ContinuousLinearMap.smul_apply
alias cSb:=ContinuousLinearMap.sub_apply
alias cAd2:=ContinuousLinearMap.add_apply
alias iom:=Set.indicator_of_mem
alias ion:=Set.indicator_of_notMem
alias mSb:=measurable_subtype_coe
alias meS:=MeasurableEmbedding.subtype_coe
alias mRs:=Measure.restrict_apply
alias mSm:=Measure.smul_apply
alias mCm:=Measure.comap_apply
alias mMp:=Measure.map_apply
alias aSM:=Lp.aestronglyMeasurable
alias cTL:=MemLp.coeFn_toLp
alias sEt:=Subtype.ext
alias sVI:=Subtype.val_injective
alias sRC:=Subtype.range_coe
alias fEF:=Filter.Eventually.of_forall
alias sAC:=sub_add_cancel
alias nNN:=norm_nonneg
alias sNN:=sq_nonneg
alias zLO:=zero_le_one
alias mAs:=mul_assoc
alias zMl:=zero_mul
alias mZr:=mul_zero
alias oMl:=one_mul
alias mOn:=mul_one
alias vVd:=vadd_vadd
alias aVd:=add_vadd
alias nVV:=neg_vadd_vadd
alias cAg:=congr_arg
alias iCA:=integral_congr_ae
alias mMN:=measure_mono_null
alias fSS:=Finset.sum_eq_single
alias fSC:=Finset.sum_congr
alias fMU:=Finset.mem_univ
alias fSZ:=Finset.sum_eq_zero
alias tSS:=tsum_eq_single
alias mSO:=Set.mem_setOf_eq
alias mII:=Set.mem_inter_iff
alias mPI:=Set.mem_preimage
alias mPr:=Set.mem_prod
alias mIm:=Set.mem_image
alias mIU:=Set.mem_iUnion
alias mUv:=Set.mem_univ
alias mPi:=Set.mem_pi
alias mIc:=Set.mem_Ico
alias mIo:=Set.mem_Ioo
alias mIc2:=Set.mem_Icc
alias dLf:=Set.disjoint_left
alias mBl:=Metric.mem_ball
alias mBS:=Metric.mem_ball_self
alias mCB:=Metric.mem_closedBall
alias dZR:=dist_zero_right
alias dEN:=dist_eq_norm
alias pAA:=Pi.add_apply
alias pSA:=Pi.smul_apply
alias sEM:=smul_eq_mul
alias mCs:=measurable_const
alias mFs:=measurable_fst
alias mSn:=measurable_snd
alias mId:=measurable_id
alias msU:=MeasurableSet.univ
alias msI:=MeasurableSet.iUnion
alias lpA:=Lp.coeFn_add
alias lpS:=Lp.coeFn_smul
alias lpZ:=Lp.coeFn_zero
alias lpB:=Lp.coeFn_sub
alias lpM:=Lp.memLp
alias aeR:=ae_restrict_of_ae
alias aeI:=ae_restrict_iff'
alias aeA:=ae_all_iff
alias cVA:=continuous_vadd
alias cCV:=continuous_const_vadd
alias cSt:=continuous_star
alias iOB:=Metric.isOpen_ball
alias mPR:=Measure.prod_restrict
alias mPA:=Measure.prod_apply
alias mPS:=Measure.prod_apply_symm
alias lCM:=LinearMap.coe_mk
alias aCM:=AddHom.coe_mk
alias sMl:=star_mul
alias sMl2:=star_mul'
alias mMm:=mul_mem
alias sMm:=sum_mem
alias tNH:=tendsto_nhds_unique
alias tCN:=tendsto_const_nhds
alias nML:=norm_mul
alias mPw:=mul_pow
alias pLE:=pow_le_pow_left₀
alias mLR:=mul_le_mul_of_nonneg_right
alias mLL:=mul_le_mul_of_nonneg_left
alias cEx:=Complex.ext
alias pEx:=Prod.ext
alias mIn:=Measure.restrict_le_self
alias aRM:=ae_restrict_mem
alias aRF:=ae_restrict_of_forall_mem
alias iAC:=integral_add_compl
alias iIU:=integral_iUnion
alias mI0:=measure_iUnion_null
alias nSL:=norm_sub_le
alias nAL:=norm_add_le
alias mSB:=measurableSet_le
alias mEF:=measurableSet_eq_fun
alias iMp:=integral_map
alias iIn:=integral_indicator
alias lIn:=lintegral_indicator
alias lMp:=lintegral_map
alias lCg:=lintegral_congr
alias nS0:=norm_zero
alias nS1:=norm_one
alias rNN:=Real.norm_of_nonneg
alias zP2:=zero_pow
alias tN2:=two_ne_zero
alias iMO:=integral_mono
alias iMA:=integral_mono_ae
alias iCM:=integral_const_mul
alias pNC:=pi_norm_le_iff_of_nonneg
alias nSN:=norm_sub_rev
alias nNg:=norm_neg
alias sNZ:=sub_self
alias nN2:=neg_neg
alias sNA:=sub_neg_eq_add
alias aSC:=add_sub_cancel_right
alias mRU:=Measure.restrict_prod_eq_prod_univ
alias eIS:=exists_measurable_superset_of_null
alias mGL:=MeasurableSpace.generateFrom_le
alias mMG:=MeasurableSpace.measurableSet_generateFrom
alias vNC:=VonNeumannAlgebra.mem_commutant_iff
alias eTC:=tendsto_integral_of_dominated_convergence
alias mAR:=measure_preimage_add_right
alias mLT:=measure_lt_top
alias mNT:=measure_ne_top
alias sR1:=starRingEnd_apply
alias sSt:=star_star
alias iND:=L2.inner_def
alias iSK:=inner_self_eq_norm_sq_to_K
alias iSA:=inner_add_left
alias iAR:=inner_add_right
alias iSL:=inner_smul_left
alias iSR:=inner_smul_right
alias iSY:=inner_conj_symm
alias rIA:=RCLike.inner_apply
alias mPr2:=Measurable.prodMk
alias sMC:=StarSubalgebra.mem_centralizer_iff
alias sSS:=Submodule.subset_span
alias cCR:=Complex.conj_ofReal
alias fMS:=Finset.mul_sum
alias aAM:=Algebra.algebraMap_eq_smul_one
alias sPM:=Submodule.starProjection_apply_mem
alias sLM:=SetLike.mem_coe
alias mEF2:=Set.mem_empty_iff_false
alias cNZ:=Complex.ofReal_ne_zero
alias fSC2:=Finset.sum_cons
alias sPE:=Submodule.starProjection_eq_self_iff
alias rNA:=Real.norm_eq_abs
alias dPr:=Set.disjoint_prod
alias mPP:=Measure.prod_prod
alias fSM:=Finset.sum_mul
alias mRU2:=Measure.restrict_apply_univ
alias rIA2:=RingHom.id_apply
alias lpE:=Lp.ext
alias mTA:=Metric.tendsto_atTop
alias mNN:=mul_nonneg
alias aIF:=ae_iff
alias iSB:=inner_sub_right
alias fCU:=Finset.card_univ
alias lAS:=le_antisymm
alias sAN:=sub_eq_add_neg
alias eIM:=ENNReal.inv_mul_cancel
alias eMT:=ENNReal.mul_lt_top
alias vNV:=vadd_neg_vadd
alias sMO:=Submodule.mem_orthogonal
alias eTP:=ENNReal.toReal_pos
alias mUP:=MeasurableSet.univ_pi
alias eOT:=ENNReal.ofReal_lt_top
section Stage1
variable {d:ℕ} {O:Type}
 [TopologicalSpace O] [T2Space O] [SecondCountableTopology O]
 [MeasurableSpace O] [BorelSpace O]
 [AddAction (Rd d) O] [ContinuousVAdd (Rd d) O]
 (l:Measure O) [IsProbabilityMeasure l]
 (I:Set O) (r:RR)
lemma P2 {r:RR} (hr:0 < r):Metric.ball (0:Rd d) r=pi univ (fun _:Fin d=>Ioo (-r) r):=by
 ext u;simp only[mBl,dZR,mem_univ_pi,mIo];rw[pi_norm_lt_iff hr];simp[rNA,abs_lt]
lemma Q47 {r:RR} (hr:0 < r):volume (Metric.ball (0:Rd d) r)=(ENNReal.ofReal (2*r))^d:=by
 rw[P2 hr,volume_pi_pi];simp[Real.volume_Ioo,sNA,two_mul]
lemma T6 {r:RR} (hr:0 < r):0 < volume (Metric.ball (0:Rd d) r):=by
 rw[Q47 hr];exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by linarith)) d
lemma F2 {r:RR} (hr:0 < r):volume (Metric.ball (0:Rd d) r)≠0:=(T6 hr).ne'
lemma G2 {r:RR} (hr:0 < r):volume (Metric.ball (0:Rd d) r) < ⊤:=by
 rw[Q47 hr];exact ENNReal.pow_lt_top eOT
lemma X9 {r:RR} (hr:0 < r):volume (Metric.ball (0:Rd d) r)≠⊤:=(G2 hr).ne
lemma Q11 (hd:0 < d) {r:RR} (hr:0 < r) (q:Measure (Rd d)) [IsFiniteMeasure q] (hsupp:q (Metric.ball (0:Rd d) r)ᶜ=0) (h51:∀ (S:Set (Rd d)) (v:Rd d),MSt S->S⊆Metric.ball (0:Rd d) r → (fun x=>v+x) '' S⊆Metric.ball (0:Rd d) r →
 q ((fun x=>v+x) '' S)=q S) :
 q=((volume (Metric.ball (0:Rd d) r))⁻¹*q (Metric.ball (0:Rd d) r))•volume.restrict (Metric.ball (0:Rd d) r):=by
 set U:Set (Rd d):=Metric.ball (0:Rd d) r;set c:ℝ≥0∞:=(volume U)⁻¹*q U;have h795:c < ⊤:=eMT (ENNReal.inv_lt_top.mpr (T6 hr)) (mLT q U);have h85:IsOpen U:=iOB;have h236:MSt U:=h85.measurableSet
 have h652:∀ (i:Fin d) (a:RR),q {u∈U | u i=a}=0:=by
  intro i a
  by_cases ha:a∈Ioo (-r) r
  . set g:RR:=min (a+r) (r - a) / 2
    have hδ:0 < g:=by
     have h1:0 < a+r:=by linarith [ha.1]
     have h2:0 < r - a:=by linarith [ha.2]
     positivity
    set S0:Set (Rd d):={u∈U | u i=a};have h139:MSt S0:=h236.inter (mEF (measurable_pi_apply i) mCs);have h532:S0⊆U:=fun _ hu=>hu.1;let v:ℕ->(Rd d):=fun n=>Function.update 0 i (g / (n+1:RR));have h611:∀ n:ℕ,0 < g / (n+1:RR):=fun n=>by positivity
    have h748:∀ n:ℕ,g / (n+1:RR)<=g:=fun n =>
     div_le_self hδ.le (by norm_cast;omega)
    have hsub:∀ n:ℕ,(fun x=>v n+x) '' S0⊆U:=by
     rintro n _ ⟨x,hx,rfl⟩;have hxU:x∈pi univ (fun _:Fin d=>Ioo (-r) r):=(P2 hr) ▸ hx.1;change v n+x∈Metric.ball (0:Rd d) r;rw[P2 hr];intro j _
     by_cases hj:j=i
     . subst hj
       simp only[pAA,v,Function.update_self,hx.2,mIo];have hle:=h748 n;have u3:=h611 n
       have hd1:g<=(r - a) / 2:=by
        dsimp[g];exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
       constructor <;> linarith [ha.1,ha.2]
     . simp only[pAA,v,Function.update_of_ne hj,Pi.zero_apply,zero_add]
       exact hxU j (mUv j)
    have j0:Pairwise (Disjoint on fun n:ℕ=>(fun x=>v n+x) '' S0):=by
     intro m n hmn;rw[Function.onFun,dLf];rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,heq⟩;have hi:=congr_fun heq i;simp only[pAA,v,Function.update_self,hx.2,hy.2,add_right_inj] at hi
     have:(m+1:RR)=(n+1:RR):=by
      have hm:(m+1:RR)≠0:=by positivity
      have hn:(n+1:RR)≠0:=by positivity
      have hδne:g≠0:=hδ.ne'
      field_simp[hm,hn] at hi
      nlinarith
     exact hmn (by exact_mod_cast add_right_cancel this)
    have h398:∀ n:ℕ,MSt ((fun x=>v n+x) '' S0):=fun n =>
     (measurableEmbedding_addLeft (v n)).measurableSet_image.mpr h139
    have h790:∀ n:ℕ,q ((fun x=>v n+x) '' S0)=q S0:=fun n =>
     h51 S0 (v n) h139 h532 (hsub n)
    have s8:∑' n:ℕ,q S0<=q U:=by
     calc ∑' n:ℕ,q S0
         = ∑' n:ℕ,q ((fun x=>v n+x) '' S0):=by simp_rw[h790]
       _=q (⋃ n:ℕ,(fun x=>v n+x) '' S0):=(measure_iUnion j0 h398).symm
       _<=q U:=measure_mono (Set.iUnion_subset hsub)
    by_contra hne
    have u3:0 < q S0:=pos_iff_ne_zero.mpr hne;have h297:∑' _:ℕ,q S0=⊤:=ENNReal.tsum_const_eq_top_of_ne_zero hne;rw[h297] at s8;exact not_le_of_gt (mLT q U) s8
  . have hempty:{u∈U | u i=a}=∅:=by
     ext u;simp only[Set.mem_ofPred_eq,mEF2,iff_false,not_and];intro hu heq;have hu':u∈pi univ (fun _:Fin d=>Ioo (-r) r):=(P2 hr) ▸ hu;exact ha (heq ▸ hu' i (mUv i))
    rw[hempty,measure_empty]
 let Q:(m:ℕ)->(Ix d m)->Set (Rd d):=fun m k =>
  pi univ fun i =>
   Ioo (-r+(k i:RR)*(2*r / (2^m:RR))) (-r+((k i:RR)+1)*(2*r / (2^m:RR)))
 have y3:∀ m k,IsOpen (Q m k):=fun m k =>
  isOpen_set_pi finite_univ (fun _ _=>isOpen_Ioo)
 have h60:∀ m k,Q m k⊆U:=by
  intro m k u hu;change u∈Metric.ball (0:Rd d) r;rw[P2 hr];intro i _;have hki:=hu i (mUv i);dsimp only at hki;have hstep:0 < 2*r / (2^m:RR):=by positivity
  have h0:(0:RR)<=(k i:RR):=Nat.cast_nonneg _;have h1:(k i:RR)+1<=(2^m:RR):=by exact_mod_cast (k i).isLt
  have hmul1:((k i:RR)+1)*(2*r / (2^m:RR))<=2*r:=by
   rw[mul_div_assoc',div_le_iff₀ (by positivity:(0:RR) < 2^m)];nlinarith
  exact ⟨by nlinarith [hki.1],by linarith [hki.2]⟩
 have h90:∀ m,Pairwise (Disjoint on Q m):=by
  intro m k₁ k₂ hne;rw[Function.onFun,dLf];intro u hu₁ hu₂;apply hne;ext i;have h1:=hu₁ i (mUv i);have h2:=hu₂ i (mUv i);have hstep:0 < 2*r / (2^m:RR):=by positivity
  by_contra hki
  rcases lt_or_gt_of_ne hki with hlt | hgt
  . have:((k₁ i:ℕ)+1:RR)<=(k₂ i:ℕ):=by exact_mod_cast hlt
    nlinarith [h1.2,h2.1]
  . have:((k₂ i:ℕ)+1:RR)<=(k₁ i:ℕ):=by exact_mod_cast hgt
    nlinarith [h2.2,h1.1]
 have h572:∀ m k,q (Q m k)=q (Q m 0):=by
  intro m k;let v:Rd d:=fun i=>(k i:RR)*(2*r / (2^m:RR))
  have him:(fun x=>v+x) '' Q m 0=Q m k:=by
   ext u;simp only[mIm,Q,mem_univ_pi,mIo]
   constructor
   . rintro ⟨x,hx,rfl⟩ i
     have:=hx i;simp only[pAA,Pi.zero_apply,v,Fin.val_zero,Nat.cast_zero,zMl,add_zero,zero_add,oMl] at this ⊢;constructor <;> linarith
   . intro hu
     refine ⟨u - v,fun i=>?_,add_sub_cancel v u⟩;have:=hu i;simp only[Pi.sub_apply,Pi.zero_apply,v,Fin.val_zero,Nat.cast_zero,zMl,add_zero,zero_add,oMl] at this ⊢;constructor <;> linarith
  rw[<- him];exact h51 (Q m 0) v (y3 m 0).measurableSet (h60 m 0) (him ▸ h60 m k)
 have h140:∀ m,q (U \ ⋃ k,Q m k)=0:=by
  intro m
  let bad:Set (Rd d) :=
   ⋃ (i:Fin d) (j:Fin (2^m+1)),{u∈U | u i=-r+(j:RR)*(2*r / (2^m:RR))}
  have hsub:U \ ⋃ k,Q m k⊆bad:=by
   intro u ⟨huU,huQ⟩;have h584:u∈pi univ (fun _:Fin d=>Ioo (-r) r):=(P2 hr) ▸ huU
   by_contra hnot
   apply huQ;rw[mIU];have hstep:0 < 2*r / (2^m:RR):=by positivity
   have hex:∀ i:Fin d,∃ k:Fin (2^m),-r+(k:RR)*(2*r / (2^m:RR)) < u i ∧
    u i < -r+((k:RR)+1)*(2*r / (2^m:RR)):=by
    intro i;have hui:=h584 i (mUv i);set t:RR:=(u i+r) / (2*r / (2^m:RR));have ht0:0 < t:=div_pos (by linarith [hui.1]) hstep
    have ht1:t < (2^m:RR):=by
     rw[div_lt_iff₀ hstep];have:(2^m:RR)*(2*r / (2^m:RR))=2*r:=by field_simp
     linarith [hui.2]
    let k0:ℕ:=Nat.floor t
    have h182:k0 < 2^m:=by
     exact_mod_cast (Nat.floor_le ht0.le).trans_lt ht1
    refine ⟨⟨k0,h182⟩,?_,?_⟩
    . have hle:(k0:RR)<=t:=Nat.floor_le ht0.le
      have hne:u i≠-r+(k0:RR)*(2*r / (2^m:RR)):=by
       intro heq;apply hnot;refine mIU.mpr ⟨i,mIU.mpr ⟨⟨k0,by omega⟩,?_⟩⟩
       exact ⟨huU,heq⟩
      have n0:-r+(k0:RR)*(2*r / (2^m:RR))<=u i:=by
       have:=(le_div_iff₀ hstep).mp hle;linarith
      exact lt_of_le_of_ne n0 hne.symm
    . have hlt:t < (k0:RR)+1:=Nat.lt_floor_add_one t
      have:=(div_lt_iff₀ hstep).mp hlt;linarith
   choose k hk using hex
   exact ⟨k,fun i _=>hk i⟩
  refine mMN hsub ?_
  refine mI0 fun i=>mI0 fun j=>h652 i _
 have h158:∀ m k,q (Q m k)=c*volume (Q m k):=by
  intro m k
  have h379:((2^m:ℝ≥0∞)^d)*q (Q m 0)=q U:=by
   have y9:Fintype.card (Ix d m)=(2^m)^d:=by simp
   have h1:q (⋃ j,Q m j)=∑ j:Ix d m,q (Q m j):=(measure_iUnion (h90 m) (fun j=>(y3 m j).measurableSet)).trans (tsum_fintype _)
   have h2:q (⋃ j,Q m j)=q U:=by
    have hle:(⋃ j,Q m j)⊆U:=Set.iUnion_subset (h60 m);have g5:=measure_sdiff hle (msI fun j=>(y3 m j).measurableSet).nullMeasurableSet (mNT q _);have h0:=h140 m;rw[g5] at h0;have n0:q (⋃ j,Q m j)<=q U:=measure_mono hle;exact lAS n0 (tsub_eq_zero_iff_le.mp h0)
   rw[<- h2,h1];simp_rw[h572 m,Finset.sum_const,fCU,y9,nsmul_eq_mul]
   norm_cast
  have h610:volume (Q m k)=(ENNReal.ofReal (2*r / (2^m:RR)))^d:=by
   simp only[Q,volume_pi_pi]
   have hstep:∀ i:Fin d,volume (Ioo (-r+(k i:RR)*(2*r / (2^m:RR))) (-r+((k i:RR)+1)*(2*r / (2^m:RR))))=ENNReal.ofReal (2*r / (2^m:RR)):=by
    intro i;rw[Real.volume_Ioo];congr 1;ring
   simp[hstep]
  have h371:((2^m:ℝ≥0∞)^d)*volume (Q m k)=volume U:=by
   rw[h610,Q47 hr,<- mPw];congr 1;have u3:(0:RR) < (2^m:RR):=by positivity
   rw[show (2^m:ℝ≥0∞)=ENNReal.ofReal (2^m:RR) by norm_cast,<- ENNReal.ofReal_mul u3.le,mul_div_cancel₀ _ u3.ne']
  have h277:((2^m:ℝ≥0∞)^d)≠0:=by positivity
  have h154:((2^m:ℝ≥0∞)^d)≠⊤:=by finiteness
  rw[h572 m k]
  have m9:((2^m:ℝ≥0∞)^d)*q (Q m 0)=((2^m:ℝ≥0∞)^d)*(c*volume (Q m k)):=by
   rw[show ((2^m:ℝ≥0∞)^d)*q (Q m 0)=q U by exact_mod_cast h379]
   rw[<- mAs,mul_comm ((2^m:ℝ≥0∞)^d) c,mAs,h371];dsimp[c];rw[mul_comm (volume U)⁻¹,mAs,eIM (F2 hr) (X9 hr),mOn]
  exact (ENNReal.mul_right_inj h277 h154).mp m9
 set ν_target:Measure (Rd d):=c•volume.restrict U
 haveI:IsFiniteMeasure ν_target:=by
  constructor
  simp only[ν_target,mSm,sEM,mRU2];exact eMT h795 (G2 hr)
 have h155:∀ (m:ℕ) (a b:Fin d->ℕ),(∀ i,a i < b i/\b i<=2^m) →
  let B:Set (Rd d):=pi univ fun i =>
   Ioo (-r+(a i:RR)*(2*r / (2^m:RR))) (-r+(b i:RR)*(2*r / (2^m:RR)))
  q B=ν_target B:=by
  intro m a b hab B;have h91:IsOpen B:=isOpen_set_pi finite_univ (fun _ _=>isOpen_Ioo)
  have h62:B⊆U:=by
   intro u hu;change u∈Metric.ball (0:Rd d) r;rw[P2 hr];intro i _;have hi:=hu i (mUv i);have hstep:0 < 2*r / (2^m:RR):=by positivity
   have hb:(b i:RR)<=(2^m:RR):=by exact_mod_cast (hab i).2
   have hbm:(b i:RR)*(2*r / (2^m:RR))<=2*r:=by
    rw[mul_div_assoc',div_le_iff₀ (by positivity:(0:RR) < 2^m)];nlinarith
   exact ⟨by nlinarith [hi.1,(Nat.cast_nonneg (a i):(0:RR)<=a i)],by linarith [hi.2]⟩
  let S:Finset (Ix d m) :=
   Finset.univ.filter fun k=>∀ i,a i<=(k i:ℕ)/\(k i:ℕ) < b i
  have h57:(⋃ k∈S,Q m k)⊆B:=by
   intro u hu;simp only[mIU,S,Finset.mem_filter,fMU,true_and] at hu;rcases hu with ⟨k,hk,huk⟩;intro i _;have hki:=huk i (mUv i);have hstep:0 < 2*r / (2^m:RR):=by positivity
   have ha1:(a i:RR)<=(k i:RR):=by exact_mod_cast (hk i).1
   have hb1:(k i:RR)+1<=(b i:RR):=by exact_mod_cast (hk i).2
   exact ⟨by nlinarith [hki.1],by nlinarith [hki.2]⟩
  have h35:B \ (⋃ k∈S,Q m k)⊆U \ ⋃ k,Q m k:=by
   intro u ⟨huB,h750⟩;refine ⟨h62 huB,?_⟩;intro h556;rw[mIU] at h556;rcases h556 with ⟨k,huk⟩;apply h750;simp only[mIU,S,Finset.mem_filter,fMU,true_and];refine ⟨k,fun i=>?_,huk⟩;have hbi:=huB i (mUv i);have hki:=huk i (mUv i);have hstep:0 < 2*r / (2^m:RR):=by positivity
   constructor
   . have h1:(a i:RR) < (k i:RR)+1:=by nlinarith [hbi.1,hki.2]
     have h2:a i < (k i:ℕ)+1:=by exact_mod_cast h1
     omega
   . have h1:(k i:RR) < (b i:RR):=by nlinarith [hki.1,hbi.2]
     exact_mod_cast h1
  have h252:volume (B \ (⋃ k∈S,Q m k))=0:=by
   have h381:U \ ⋃ k,Q m k ⊆
    ⋃ (i:Fin d) (j:Fin (2^m+1)),
     {u:Rd d | u i=-r+(j:RR)*(2*r / (2^m:RR))}:=by
    intro u ⟨huU,huQ⟩;have h584:u∈pi univ (fun _:Fin d=>Ioo (-r) r):=(P2 hr) ▸ huU
    by_contra hnot
    apply huQ;rw[mIU];have hstep:0 < 2*r / (2^m:RR):=by positivity
    have hex:∀ i:Fin d,∃ k:Fin (2^m),-r+(k:RR)*(2*r / (2^m:RR)) < u i ∧
     u i < -r+((k:RR)+1)*(2*r / (2^m:RR)):=by
     intro i;have hui:=h584 i (mUv i);set t:RR:=(u i+r) / (2*r / (2^m:RR));have ht0:0 < t:=div_pos (by linarith [hui.1]) hstep
     have ht1:t < (2^m:RR):=by
      rw[div_lt_iff₀ hstep];have:(2^m:RR)*(2*r / (2^m:RR))=2*r:=by field_simp
      linarith [hui.2]
     let k0:ℕ:=Nat.floor t;have h182:k0 < 2^m:=by exact_mod_cast (Nat.floor_le ht0.le).trans_lt ht1
     refine ⟨⟨k0,h182⟩,?_,?_⟩
     . have hle:(k0:RR)<=t:=Nat.floor_le ht0.le
       have hne:u i≠-r+(k0:RR)*(2*r / (2^m:RR)):=by
        intro heq;apply hnot;exact mIU.mpr ⟨i,mIU.mpr ⟨⟨k0,by omega⟩,heq⟩⟩
       have n0:-r+(k0:RR)*(2*r / (2^m:RR))<=u i:=by
        have:=(le_div_iff₀ hstep).mp hle;linarith
       exact lt_of_le_of_ne n0 hne.symm
     . have hlt:t < (k0:RR)+1:=Nat.lt_floor_add_one t
       have:=(div_lt_iff₀ hstep).mp hlt;linarith
    choose k hk using hex
    exact ⟨k,fun i _=>hk i⟩
   refine mMN (h35.trans h381) ?_
   refine mI0 fun i=>mI0 fun j=>?_
   have heq:{u:Rd d | u i=-r+(j:RR)*(2*r / (2^m:RR))}=pi univ (Function.update (fun _:Fin d=>(univ:Set RR)) i ({-r+(j:RR)*(2*r / (2^m:RR))}:Set RR)):=by
    ext u;simp only[Set.mem_ofPred_eq,mem_univ_pi]
    constructor
    . intro hu k
      by_cases hk:k=i
      . subst hk;simp[hu]
      . simp[hk]
    . intro hu
      have:=hu i;simpa using this
   rw[heq,volume_pi_pi];exact Finset.prod_eq_zero (fMU i) (by simp)
  have h259:q (B \ (⋃ k∈S,Q m k))=0:=mMN h35 (h140 m);have h73:MSt (⋃ k∈S,Q m k):=MeasurableSet.biUnion S.countable_toSet fun k _=>(y3 m k).measurableSet
  have h625:q B=q (⋃ k∈S,Q m k):=by
   have h1:=measure_diff h57 h73.nullMeasurableSet (mNT q _);rw[h259] at h1;exact lAS (tsub_eq_zero_iff_le.mp h1.symm) (measure_mono h57)
  have h768:ν_target B=ν_target (⋃ k∈S,Q m k):=by
   have h392:ν_target (B \ (⋃ k∈S,Q m k))=0:=by
    simp only[ν_target,mSm,sEM];rw[mRs (h91.measurableSet.diff h73)];have:volume ((B \ ⋃ k∈S,Q m k)∩U)=0:=mMN inter_subset_left h252;simp[this]
   have h1:=measure_diff h57 h73.nullMeasurableSet (mNT ν_target _);rw[h392] at h1;exact lAS (tsub_eq_zero_iff_le.mp h1.symm) (measure_mono h57)
  rw[h625,h768,measure_biUnion_finset (fun k₁ _ k₂ _ hne=>h90 m hne) (fun k _=>(y3 m k).measurableSet),measure_biUnion_finset (fun k₁ _ k₂ _ hne=>h90 m hne) (fun k _=>(y3 m k).measurableSet)]
  refine fSC rfl fun k _=>?_
  rw[h158 m k];simp only[ν_target,mSm,sEM,mRs (y3 m k).measurableSet,Set.inter_eq_left.mpr (h60 m k)]
 have h418:∀ (a b:Rd d),q (pi univ fun i=>Ioo (a i) (b i))=ν_target (pi univ fun i=>Ioo (a i) (b i)):=by
  intro a b;set B:=pi univ fun i=>Ioo (a i) (b i)
  have h201:q B=q (B∩U):=by
   have h91:IsOpen B:=isOpen_set_pi finite_univ fun _ _=>isOpen_Ioo;have h:=measure_sdiff (μ:=q) (s₁:=B) (s₂:=B∩U) inter_subset_left (h91.inter h85).measurableSet.nullMeasurableSet (mNT q _);have h0:q (B \ (B∩U))=0:=mMN (fun x hx=>fun hxU=>hx.2 ⟨hx.1,hxU⟩) hsupp;rw[h0] at h;exact lAS (tsub_eq_zero_iff_le.mp h.symm) (measure_mono inter_subset_left)
  have h265:ν_target B=ν_target (B∩U):=by
   simp only[ν_target,mSm,sEM];rw[mRs (isOpen_set_pi finite_univ fun _ _=>isOpen_Ioo).measurableSet,mRs ((isOpen_set_pi finite_univ fun _ _=>isOpen_Ioo).inter h85).measurableSet,Set.inter_assoc,Set.inter_self]
  rw[h201,h265];set a':Rd d:=fun i=>max (a i) (-r);set b':Rd d:=fun i=>min (b i) r
  have hBU:B∩U=pi univ fun i=>Ioo (a' i) (b' i):=by
   ext u;have h326:U=pi univ (fun _:Fin d=>Ioo (-r) r):=P2 hr;simp only[B,h326,mII,mem_univ_pi,mIo,a',b',max_lt_iff,lt_min_iff]
   constructor
   . rintro ⟨h1,h2⟩ i;exact ⟨⟨(h1 i).1,(h2 i).1⟩,⟨(h1 i).2,(h2 i).2⟩⟩
   . intro h;exact ⟨fun i=>⟨(h i).1.1,(h i).2.1⟩,fun i=>⟨(h i).1.2,(h i).2.2⟩⟩
  rw[hBU]
  by_cases hne:∀ i,a' i < b' i
  ·
   have ha':∀ i,-r<=a' i:=fun i=>le_max_right _ _;have hb':∀ i,b' i<=r:=fun i=>min_le_right _ _;let step:ℕ->RR:=fun m=>2*r / (2^m:RR);let ka:ℕ->Fin d->ℕ:=fun m i=>Nat.floor ((a' i+r) / step m)+1;let kb:ℕ->Fin d->ℕ:=fun m i=>Nat.ceil ((b' i+r) / step m) - 1
   have h657:∃ m0:ℕ,∀ i:Fin d,4*step m0 < b' i - a' i:=by
    have u3:∀ i:Fin d,0 < b' i - a' i:=fun i=>sub_pos.mpr (hne i);have hfin:(Finset.univ:Finset (Fin d)).Nonempty:=⟨⟨0,hd⟩,fMU _⟩;set w:=Finset.univ.inf' hfin (fun i=>b' i - a' i);have hε:0 < w:=(Finset.lt_inf'_iff hfin).mpr fun i _=>u3 i;obtain ⟨m0,hm0⟩:=exists_pow_lt_of_lt_one (div_pos hε (by positivity:(0:RR) < 8*r)) (by norm_num:(1 / 2:RR) < 1);refine ⟨m0,fun i=>?_⟩;have hiε:w<=b' i - a' i:=Finset.inf'_le _ (fMU i)
    have h871:4*step m0 < w:=by
     dsimp[step];rw[one_div,inv_pow] at hm0;rw[lt_div_iff₀ (by positivity:(0:RR) < 8*r)] at hm0;have h439:(0:RR) < (2:RR)^m0:=by positivity
     rw[inv_mul_eq_div,div_lt_iff₀ h439] at hm0;rw[mul_div_assoc',div_lt_iff₀ h439];linarith
    exact h871.trans_le hiε
   rcases h657 with ⟨m0,hm0⟩
   let box:ℕ->Set (Rd d):=fun n =>
    pi univ fun i =>
     Ioo (-r+(ka (m0+n) i:RR)*step (m0+n)) (-r+(kb (m0+n) i:RR)*step (m0+n))
   have q7:∀ m,0 < step m:=fun m=>by dsimp[step];positivity
   have h11:∀ m,step (m+1)=step m / 2:=fun m=>by
    dsimp[step];rw[pow_succ];ring
   have x2:∀ n,step (m0+n)<=step m0:=by
    intro n;induction n with
    | zero=>simp
    | succ n ih =>
     rw[<- Nat.add_assoc,h11];linarith [q7 (m0+n)]
   have h647:∀ m i,a' i < -r+(ka m i:RR)*step m:=by
    intro m i
    have hlt:(a' i+r) / step m < (ka m i:RR):=by
     dsimp[ka];push_cast;exact Nat.lt_floor_add_one _
    have:=(div_lt_iff₀ (q7 m)).mp hlt;linarith
   have h348:∀ m i,-r+(ka m i:RR)*step m<=a' i+step m:=by
    intro m i;have h0:0<=(a' i+r) / step m:=div_nonneg (by linarith [ha' i]) (q7 m).le;have hle:(Nat.floor ((a' i+r) / step m):RR)<=(a' i+r) / step m:=Nat.floor_le h0;have:=(le_div_iff₀ (q7 m)).mp hle;dsimp[ka];push_cast;linarith
   have h180:∀ n i,-r+(kb (m0+n) i:RR)*step (m0+n) < b' i:=by
    intro n i
    have h796:1 < (b' i+r) / step (m0+n):=by
     rw[one_lt_div (q7 _)];have h1:=hm0 i;have h2:=x2 n;have h3:=ha' i;have h4:=q7 (m0+n);linarith
    have g0:1<=Nat.ceil ((b' i+r) / step (m0+n)):=Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
    have hlt:(kb (m0+n) i:RR) < (b' i+r) / step (m0+n):=by
     dsimp[kb];rw[Nat.cast_sub g0,Nat.cast_one,sub_lt_iff_lt_add];have h1:=Nat.ceil_lt_add_one (by linarith:0<=(b' i+r) / step (m0+n));exact h1
    have:=(lt_div_iff₀ (q7 _)).mp hlt;linarith
   have h347:∀ n i,b' i - step (m0+n)<=-r+(kb (m0+n) i:RR)*step (m0+n):=by
    intro n i
    have h796:1 < (b' i+r) / step (m0+n):=by
     rw[one_lt_div (q7 _)];have h1:=hm0 i;have h2:=x2 n;have h3:=ha' i;have h4:=q7 (m0+n);linarith
    have g0:1<=Nat.ceil ((b' i+r) / step (m0+n)):=Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne';have hge:(b' i+r) / step (m0+n)<=(Nat.ceil ((b' i+r) / step (m0+n)):RR):=Nat.le_ceil _;have:=(div_le_iff₀ (q7 _)).mp hge;dsimp[kb];rw[Nat.cast_sub g0,Nat.cast_one];linarith
   have h874:∀ n i,ka (m0+n) i < kb (m0+n) i/\kb (m0+n) i<=2^(m0+n):=by
    intro n i
    constructor
    . have h1:=h348 (m0+n) i
      have h2:=h347 n i;have h3:=hm0 i;have h4:=x2 n
      have hlt:(ka (m0+n) i:RR)*step (m0+n) < (kb (m0+n) i:RR)*step (m0+n):=by
       linarith [q7 (m0+n)]
      exact_mod_cast lt_of_mul_lt_mul_right hlt (q7 _).le
    . have hlt:=h180 n i
      have h1:(kb (m0+n) i:RR)*step (m0+n) < 2*r:=by linarith [hb' i]
      have h2:(2^(m0+n):RR)*step (m0+n)=2*r:=by
       dsimp[step];field_simp
      have h3:(kb (m0+n) i:RR) < (2^(m0+n):RR):=lt_of_mul_lt_mul_right (h2.symm ▸ h1) (q7 _).le;exact le_of_lt (by exact_mod_cast h3)
   have h111:Monotone box:=by
    refine monotone_nat_of_le_succ fun n u hu=>?_
    intro i _;have hi:=hu i (mUv i)
    have e1:step (m0+(n+1))=step (m0+n) / 2:=by
     rw[<- Nat.add_assoc,h11]
    have hka_le':(ka (m0+(n+1)) i:RR)*step (m0+(n+1)) ≤ (ka (m0+n) i:RR)*step (m0+n):=by
     rw[e1]
     have h2:(ka (m0+(n+1)) i:RR)<=2*(ka (m0+n) i:RR):=by
      dsimp[ka];push_cast;have h0:0<=(a' i+r) / step (m0+n):=div_nonneg (by linarith [ha' i]) (q7 _).le;have hfl:(Nat.floor ((a' i+r) / step (m0+(n+1))):RR) <
       2*(Nat.floor ((a' i+r) / step (m0+n))+1:RR):=by
       calc (Nat.floor ((a' i+r) / step (m0+(n+1))):RR)
           <= (a' i+r) / step (m0+(n+1)):=Nat.floor_le (div_nonneg (by linarith [ha' i]) (q7 _).le)
         _=2*((a' i+r) / step (m0+n)):=by rw[e1];ring
         _ < 2*(Nat.floor ((a' i+r) / step (m0+n))+1:RR):=by
             nlinarith [Nat.lt_floor_add_one ((a' i+r) / step (m0+n))]
      have h878:Nat.floor ((a' i+r) / step (m0+(n+1))) <
       2*(Nat.floor ((a' i+r) / step (m0+n))+1):=by exact_mod_cast hfl
      have:Nat.floor ((a' i+r) / step (m0+(n+1)))+1 ≤
       2*(Nat.floor ((a' i+r) / step (m0+n))+1):=h878
      exact_mod_cast this
     nlinarith [q7 (m0+n)]
    have hkb_ge':(kb (m0+n) i:RR)*step (m0+n) ≤ (kb (m0+(n+1)) i:RR)*step (m0+(n+1)):=by
     rw[e1]
     have h2:2*(kb (m0+n) i:RR)<=(kb (m0+(n+1)) i:RR):=by
      have h416:2*(kb (m0+n) i:RR) < (b' i+r) / step (m0+(n+1)):=by
       rw[e1,div_div_eq_mul_div,mul_comm (b' i+r) 2,mul_div_assoc];have hlt:=h180 n i;have:(kb (m0+n) i:RR) < (b' i+r) / step (m0+n):=(lt_div_iff₀ (q7 _)).mpr (by linarith);linarith
      have hnat:2*kb (m0+n) i < Nat.ceil ((b' i+r) / step (m0+(n+1))):=by
       have:(2*kb (m0+n) i:RR) < (Nat.ceil ((b' i+r) / step (m0+(n+1))):RR):=lt_of_lt_of_le (by exact_mod_cast h416) (Nat.le_ceil _)
       exact_mod_cast this
      have h491:2*kb (m0+n) i<=kb (m0+(n+1)) i:=by
       change 2*kb (m0+n) i<=Nat.ceil ((b' i+r) / step (m0+(n+1))) - 1;omega
      exact_mod_cast h491
     nlinarith [q7 (m0+n)]
    exact ⟨by linarith [hi.1],by linarith [hi.2]⟩
   have h612:(⋃ n,box n)=pi univ fun i=>Ioo (a' i) (b' i):=by
    ext u;simp only[mIU,box,mem_univ_pi,mIo]
    constructor
    . rintro ⟨n,hu⟩ i
      exact ⟨(h647 (m0+n) i).trans (hu i).1,(hu i).2.trans (h180 n i)⟩
    . intro hu
      have hfin:(Finset.univ:Finset (Fin d)).Nonempty:=⟨⟨0,hd⟩,fMU _⟩;set f:=Finset.univ.inf' hfin (fun i=>min (u i - a' i) (b' i - u i))
      have hη:0 < f:=(Finset.lt_inf'_iff hfin).mpr fun i _ =>
       lt_min (sub_pos.mpr (hu i).1) (sub_pos.mpr (hu i).2)
      obtain ⟨n,hn⟩:=exists_pow_lt_of_lt_one (div_pos hη (by positivity:(0:RR) < step m0)) (by norm_num:(1 / 2:RR) < 1)
      have hstep_n:step (m0+n) < f:=by
       have h439:step (m0+n)=step m0*(1 / 2)^n:=by
        dsimp[step];rw[pow_add,one_div,inv_pow];ring
       rw[h439];rwa[lt_div_iff₀ (q7 m0),mul_comm] at hn
      refine ⟨n,fun i=>?_⟩;have hiη:f<=min (u i - a' i) (b' i - u i):=Finset.inf'_le _ (fMU i);have h1:=h348 (m0+n) i;have h2:=h347 n i
      exact ⟨by linarith [le_trans hiη (min_le_left _ _)],
       by linarith [le_trans hiη (min_le_right _ _)]⟩
   rw[<- h612,h111.measure_iUnion,h111.measure_iUnion];congr 1;ext n;exact h155 (m0+n) (ka (m0+n)) (kb (m0+n)) (h874 n)
  . push Not at hne
    rcases hne with ⟨i,hi⟩
    have hempty:(pi univ fun j=>Ioo (a' j) (b' j))=∅:=by
     ext u;simp only[mem_univ_pi,mIo,mEF2,iff_false,not_forall];exact ⟨i,fun h=>by linarith⟩
    rw[hempty,measure_empty,measure_empty]
 let C:Set (Set (Rd d)) :=
  {s | ∃ a b:Rd d,s=pi univ fun i=>Ioo (a i) (b i)}
 have hpi:IsPiSystem C:=by
  rintro _ ⟨a1,b₁,rfl⟩ _ ⟨a₂,b₂,rfl⟩ _;refine ⟨fun i=>max (a1 i) (a₂ i),fun i=>min (b₁ i) (b₂ i),?_⟩;ext u;simp only[mII,mem_univ_pi,mIo,max_lt_iff,lt_min_iff]
  constructor
  . rintro ⟨h1,h2⟩ i;exact ⟨⟨(h1 i).1,(h2 i).1⟩,⟨(h1 i).2,(h2 i).2⟩⟩
  . intro h;exact ⟨fun i=>⟨(h i).1.1,(h i).2.1⟩,fun i=>⟨(h i).1.2,(h i).2.2⟩⟩
 have h98:(inferInstance:MeasurableSpace (Rd d))=MeasurableSpace.generateFrom C:=by
  refine lAS ?_ ?_
  . rw[BorelSpace.measurable_eq (α:=Rd d)]
    refine mGL fun s hs=>?_
    let Qboxes:Set (Set (Rd d)) :=
     {t | ∃ (a b:Fin d->ℚ),t=(pi univ fun i=>Ioo (a i:RR) (b i:RR))/\t⊆s}
    have h429:Qboxes.Countable:=by
     have hsub:Qboxes⊆range (fun p:(Fin d->ℚ)×(Fin d->ℚ) =>
      pi univ fun i=>Ioo (p.1 i:RR) (p.2 i:RR)):=by
      rintro t ⟨a,b,rfl,_⟩;exact ⟨(a,b),rfl⟩
     exact (Set.countable_range _).mono hsub
    have h755:s=⋃ t∈Qboxes,t:=by
     ext u;constructor
     . intro hu
       obtain ⟨w,hε,u7⟩:=Metric.isOpen_iff.mp (show IsOpen s from hs) u hu;have hex:∀ i:Fin d,∃ a b:ℚ,(a:RR) < u i/\u i < (b:RR) ∧
        u i - w < (a:RR)/\(b:RR) < u i+w:=by
        intro i;obtain ⟨a,ha1,ha2⟩:=exists_rat_btwn (by linarith:u i - w < u i);obtain ⟨b,hb1,hb2⟩:=exists_rat_btwn (by linarith:u i < u i+w);exact ⟨a,b,ha2,hb1,ha1,hb2⟩
       choose a b hab using hex
       refine Set.mem_iUnion₂.mpr ⟨pi univ fun i=>Ioo (a i:RR) (b i:RR),⟨a,b,rfl,fun v hv=>u7 ?_⟩,fun i _=>⟨(hab i).1,(hab i).2.1⟩⟩;rw[mBl,dEN,pi_norm_lt_iff hε];intro i;have hvi:=hv i (mUv i);rw[Pi.sub_apply,rNA,abs_lt];exact ⟨by linarith [(hab i).2.2.1,hvi.1],by linarith [(hab i).2.2.2,hvi.2]⟩
     . rintro hu
       rcases Set.mem_iUnion₂.mp hu with ⟨t,⟨_,_,_,hts⟩,hut⟩;exact hts hut
    rw[h755]
    refine MeasurableSet.biUnion h429 fun t ht=>?_
    rcases ht with ⟨a,b,rfl,_⟩;exact mMG ⟨fun i=>(a i:RR),fun i=>(b i:RR),rfl⟩
  . refine mGL ?_
    rintro _ ⟨a,b,rfl⟩;exact (isOpen_set_pi finite_univ fun _ _=>isOpen_Ioo).measurableSet
 refine MeasureTheory.ext_of_generate_finite C h98 hpi ?_ ?_
 . rintro _ ⟨a,b,rfl⟩;exact h418 a b
 . have h258:q univ=q U:=by
    have h:=measure_sdiff (subset_univ U) h236.nullMeasurableSet (mNT q _);rw[<- Set.compl_eq_univ_diff,hsupp] at h;exact lAS (tsub_eq_zero_iff_le.mp h.symm) (measure_mono (subset_univ U))
   rw[h258];simp only[ν_target,mSm,sEM,mRU2,c];rw[mul_comm (volume U)⁻¹,mAs,eIM (F2 hr) (X9 hr),mOn]
lemma B4 (hd:0 < d) (hr:0 < r) (hmp:Hmp d l) (hF:IOE (fB d I r)):l.comap (fB d I r)=(tM d l I r).prod (volume.comap (Subtype.val:Metric.ball (0:Rd d) r->Rd d)):=by
 set U:=Metric.ball (0:Rd d) r;set c:=tM d l I r;set lamU:Measure U:=volume.comap (Subtype.val:U->Rd d);have s2:MEm (fB d I r):=hF.measurableEmbedding;have u8:MEm (Subtype.val:U->Rd d):=meS iOB.measurableSet
 haveI:IsFiniteMeasure (l.comap (fB d I r)):=by
  constructor
  rw[mCm _ s2.injective s2.measurableSet_image' _ msU];exact mLT l _
 haveI:IsFiniteMeasure c:=by
  constructor
  simp only[c,transverseMeasure,mSm,sEM,mMp mFs msU,Set.preimage_univ];exact eMT (ENNReal.inv_lt_top.mpr (T6 hr)) (mLT _ _)
 haveI:IsFiniteMeasure lamU:=by
  constructor
  rw[mCm _ u8.injective u8.measurableSet_image' _ msU];simpa[image_univ,sRC] using G2 hr
 symm
 refine Measure.prod_eq fun A B hA hB=>?_
 let e:Measure (Rd d) :=
  (((l.comap (fB d I r)).restrict (A×ˢuniv)).map Prod.snd).map (Subtype.val:U->Rd d)
 haveI:IsFiniteMeasure e:=by
  constructor
  rw[mMp mSb msU,Set.preimage_univ,mMp mSn msU,Set.preimage_univ,mRs msU];exact mLT _ _
 have z0:∀ S:Set (Rd d),MSt S →
  e S=l (fB d I r '' (A×ˢ((Subtype.val:U->Rd d)⁻¹'S))):=by
  intro S hS;rw[mMp mSb hS,mMp mSn (mSb hS),mRs (mSn (mSb hS)),mCm _ s2.injective s2.measurableSet_image' _ ((mSn (mSb hS)).inter (hA.prod msU))];congr 1;congr 1;ext p;simp[mPr,and_comm]
 have hsupp:e Uᶜ=0:=by
  rw[z0 _ iOB.measurableSet.compl]
  have b4:((Subtype.val:U->Rd d)⁻¹'Uᶜ)=∅:=by
   ext u;simp[U]
  rw[b4,Set.prod_empty,Set.image_empty,measure_empty]
 have h51:∀ (S:Set (Rd d)) (v:Rd d),MSt S->S⊆U->(fun x=>v+x) '' S⊆U →
  e ((fun x=>v+x) '' S)=e S:=by
  intro S v hS hSU hvU;have h373:MSt ((fun x=>v+x) '' S):=(measurableEmbedding_addLeft v).measurableSet_image.mpr hS;rw[z0 _ h373,z0 _ hS]
  have him:fB d I r '' (A×ˢ((Subtype.val:U->Rd d)⁻¹'((fun x=>v+x) '' S)))=((-v)+ᵥ·)⁻¹'(fB d I r '' (A×ˢ((Subtype.val:U->Rd d)⁻¹'S))):=by
   ext b;simp only[mIm,mPr,mPI,flowBox,Prod.exists,Subtype.exists]
   constructor
   . rintro ⟨a,hξ,u,huU,⟨hξA,⟨s,hsS,rfl⟩⟩,rfl⟩
     exact ⟨a,hξ,s,hSU hsS,⟨hξA,hsS⟩,by rw[<- aVd,neg_add_cancel_left]⟩
   . rintro ⟨a,hξ,s,hsU,⟨hξA,hsS⟩,heq⟩
     refine ⟨a,hξ,v+s,hvU ⟨s,hsS,rfl⟩,⟨hξA,⟨s,hsS,rfl⟩⟩,?_⟩;rw[aVd,heq,vNV]
  rw[him,(hmp (-v)).measure_preimage (s2.measurableSet_image.mpr (hA.prod (mSb hS))).nullMeasurableSet]
 have h734:=Q11 hd hr e hsupp h51
 have hρU:e U=(l.comap (fB d I r)) (A×ˢuniv):=by
  rw[z0 _ iOB.measurableSet,mCm _ s2.injective s2.measurableSet_image' _ (hA.prod msU)];congr 1;congr 1;ext p;simp[U,p.2.2]
 have hνA:c A=(volume U)⁻¹*e U:=by
  simp only[c,transverseMeasure,mSm,sEM,mMp mFs hA,hρU];congr 1;congr 1;ext p;simp
 have h362:MSt ((Subtype.val:U->Rd d) '' B):=u8.measurableSet_image.mpr hB
 have hρB:e ((Subtype.val:U->Rd d) '' B)=(l.comap (fB d I r)) (A×ˢB):=by
  rw[z0 _ h362,mCm _ s2.injective s2.measurableSet_image' _ (hA.prod hB)];congr 1;ext p;simp[mPr,Subtype.coe_injective.preimage_image]
 rw[<- hρB,h734];simp only[mSm,sEM,mRs h362]
 have hsub:(Subtype.val:U->Rd d) '' B⊆U:=by
  rintro _ ⟨u,_,rfl⟩;exact u.2
 rw[Set.inter_eq_left.mpr hsub,<- hνA];congr 1;rw[mCm _ u8.injective u8.measurableSet_image' _ hB]
lemma R6 (hr:0 < r) (hmp:Hmp d l) (h8:∀ a:O,∃ t:Rd d,t+ᵥa∈I) (hF:IOE (fB d I r)):0 < tM d l I r univ:=by
 set V:=range (fB d I r);have y1:IsOpen V:=hF.isOpen_range
 have h55:(⋃ q:Fin d->ℚ,(fun i=>(q i:RR))+ᵥV)=univ:=by
  ext a;simp only[mIU,mUv,iff_true];obtain ⟨t,ht⟩:=h8 a
  have hex:∀ i:Fin d,∃ q:ℚ,|(-t i) - (q:RR)| < r:=fun i=>by
   obtain ⟨q,hq1,hq2⟩:=exists_rat_btwn (by linarith:(-t i) - r < (-t i));exact ⟨q,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  choose q hq using hex
  refine ⟨q,?_⟩;rw[Set.mem_vadd_set];refine ⟨(fun i=>-t i - (q i:RR))+ᵥ(t+ᵥa),?_,?_⟩
  . refine ⟨(⟨t+ᵥa,ht⟩,⟨fun i=>-t i - (q i:RR),?_⟩),rfl⟩
    rw[P2 hr];intro i _;exact abs_lt.mp (hq i)
  . rw[<- aVd,<- aVd]
    have:(fun i=>(q i:RR))+(fun i=>-t i - (q i:RR))+t=0:=by
     ext i;simp
    rw[this,zero_vadd]
 have h678:0 < l V:=by
  by_contra h0
  have hV0:l V=0:=nonpos_iff_eq_zero.mp (not_lt.mp h0)
  have hall:l univ=0:=by
   rw[<- h55]
   refine mI0 fun q=>?_
   have heq:(fun i=>(q i:RR))+ᵥV=((-(fun i=>(q i:RR)))+ᵥ·)⁻¹'V:=by
    ext a;simp only[Set.mem_vadd_set,mPI];exact ⟨fun ⟨y,hy,h⟩=>by simpa[<- h] using hy,fun h=>⟨_,h,by simp⟩⟩
   rw[heq,(hmp _).measure_preimage y1.measurableSet.nullMeasurableSet,hV0]
  exact one_ne_zero (measure_univ.symm.trans hall)
 simp only[transverseMeasure,mSm,sEM,mMp mFs msU,Set.preimage_univ];rw[mCm _ hF.injective hF.measurableEmbedding.measurableSet_image' _
  msU,image_univ]
 exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (X9 hr)) h678.ne'
lemma J8 (hr:0 < r) (hF:IOE (fB d I r)):tM d l I r univ < ⊤:=by
 simp only[transverseMeasure,mSm,sEM,mMp mFs msU,Set.preimage_univ];rw[mCm _ hF.injective hF.measurableEmbedding.measurableSet_image' _
  msU]
 exact eMT (ENNReal.inv_lt_top.mpr (T6 hr)) (mLT l _)
lemma Q51 (hd:0 < d) (hr:0 < r) (hfree:∀ (t:Rd d) (b:O),t+ᵥb=b->t=0) (hmp:Hmp d l) (hF:IOE (fB d I r)) (a:I):tM d l I r {a}=0:=by
 set U:=Metric.ball (0:Rd d) r;have s2:=hF.measurableEmbedding;have g3:=B4 l I r hd hr hmp hF;have y2:MSt ({a}×ˢ(univ:Set U)):=(measurableSet_singleton a).prod msU
 have h269:l (fB d I r '' ({a}×ˢ(univ:Set U)))=tM d l I r {a}*volume U:=by
  have u8:MEm (Subtype.val:U->Rd d):=meS iOB.measurableSet
  have:IsFiniteMeasure (volume.comap (Subtype.val:U->Rd d)):=by
   constructor
   rw[mCm _ u8.injective u8.measurableSet_image' _ msU];simpa[image_univ,sRC] using G2 hr
  have h1:=mCm (fB d I r) s2.injective s2.measurableSet_image'
   l y2
  rw[<- h1,g3,mPP];congr 1;rw[mCm _ u8.injective u8.measurableSet_image' _ msU,image_univ,sRC]
 let e0:Rd d:=Function.update 0 ⟨0,hd⟩ (2*r);let S:ℕ->Set O:=fun n=>(n•e0)+ᵥ(fB d I r '' ({a}×ˢ(univ:Set U)))
 have h284:∀ n,MSt (S n):=fun n=>by
  have:S n=((-(n•e0))+ᵥ·)⁻¹'(fB d I r '' ({a}×ˢ(univ:Set U))):=by
   ext b;simp only[S,Set.mem_vadd_set,mPI];exact ⟨fun ⟨y,hy,h⟩=>by simpa[<- h] using hy,fun h=>⟨_,h,by simp⟩⟩
  rw[this];exact (cCV _).measurable (s2.measurableSet_image.mpr y2)
 have h88:Pairwise (Disjoint on S):=by
  intro m n hmn;rw[Function.onFun,dLf];rintro _ ⟨_,⟨⟨xi1,u₁⟩,⟨hξ₁,_⟩,rfl⟩,rfl⟩ ⟨_,⟨⟨xi2,u₂⟩,⟨hξ₂,_⟩,rfl⟩,heq⟩;simp only[Set.mem_singleton_iff] at hξ₁ hξ₂;rw[hξ₁,hξ₂] at heq;simp only[flowBox] at heq;rw[<- aVd,<- aVd] at heq
  have g5:((m•e0+u₁.1) - (n•e0+u₂.1))+ᵥa.1=a.1:=by
   rw[sAN,add_comm,aVd,<- heq,nVV]
  have h0:=hfree _ _ g5;have hi:=congr_fun h0 ⟨0,hd⟩;simp only[Pi.sub_apply,pAA,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,Pi.zero_apply,e0,Function.update_self] at hi
  have hu1:|u₁.1 ⟨0,hd⟩| < r:=by
   have h1:u₁.1∈pi univ (fun _:Fin d=>Ioo (-r) r):=by
    simpa only [P2 hr] using u₁.2
   exact abs_lt.mpr (h1 ⟨0,hd⟩ (mUv _))
  have hu2:|u₂.1 ⟨0,hd⟩| < r:=by
   have h2:u₂.1∈pi univ (fun _:Fin d=>Ioo (-r) r):=by
    simpa only [P2 hr] using u₂.2
   exact abs_lt.mpr (h2 ⟨0,hd⟩ (mUv _))
  have h891:|(m:RR) - (n:RR)| * (2*r) < 2*r:=by
   have h1:((m:RR) - (n:RR))*(2*r)=u₂.1 ⟨0,hd⟩ - u₁.1 ⟨0,hd⟩:=by linarith
   have h2:|((m:RR) - (n:RR))*(2*r)|=|(m:RR) - (n:RR)| * (2*r):=by
    rw[abs_mul,abs_of_pos (by positivity:(0:RR) < 2*r)]
   rw[<- h2,h1];linarith [abs_sub (u₂.1 ⟨0,hd⟩) (u₁.1 ⟨0,hd⟩)]
  have hlt1:|(m:RR) - (n:RR)| < 1:=by nlinarith
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  . have:(m:RR)+1<=(n:RR):=by exact_mod_cast hlt
    have:(n:RR) - (m:RR)<=|(m:RR) - (n:RR)|:=by
     rw[abs_sub_comm];exact le_abs_self _
    linarith
  . have:(n:RR)+1<=(m:RR):=by exact_mod_cast hgt
    have:(m:RR) - (n:RR)<=|(m:RR) - (n:RR)|:=le_abs_self _;linarith
 have h806:∀ n,l (S n)=tM d l I r {a}*volume U:=by
  intro n
  have:S n=((-(n•e0))+ᵥ·)⁻¹'(fB d I r '' ({a}×ˢ(univ:Set U))):=by
   ext b;simp only[S,Set.mem_vadd_set,mPI];exact ⟨fun ⟨y,hy,h⟩=>by simpa[<- h] using hy,fun h=>⟨_,h,by simp⟩⟩
  rw[this,(hmp _).measure_preimage (s2.measurableSet_image.mpr y2).nullMeasurableSet,h269]
 have s8:∑' _:ℕ,(tM d l I r {a}*volume U)<=l univ:=by
  calc ∑' _:ℕ,(tM d l I r {a}*volume U)
      = ∑' n:ℕ,l (S n):=by simp_rw[h806]
    _=l (⋃ n:ℕ,S n):=(measure_iUnion h88 h284).symm
    _<=l univ:=measure_mono (subset_univ _)
 have h634:tM d l I r {a}*volume U=0:=by
  by_contra hne
  rw[ENNReal.tsum_const_eq_top_of_ne_zero hne,measure_univ] at s8;exact ENNReal.top_ne_one (top_unique s8).symm
 rcases mul_eq_zero.mp h634 with h0 | h746
 . exact h0
 . exact absurd h746 (F2 hr)
lemma Q74 (hd:0 < d) (hr:0 < r) (hfree:∀ (t:Rd d) (a:O),t+ᵥa=a->t=0) (hmp:Hmp d l) (hF:IOE (fB d I r))
 {A:Set I} (hA:MSt A) (h706:0 < tM d l I r A) :
 ∃ B:Set I,MSt B/\B⊆A ∧
  0 < tM d l I r B/\0 < tM d l I r (A \ B):=by
 set b:=tM d l I r;obtain ⟨B_top,h435,_,w3⟩:=TopologicalSpace.exists_countable_basis I
 by_contra hno
 push Not at hno
 have h19:∀ W∈B_top,b (A∩W)=0\/b (A \ W)=0:=by
  intro W hW;have h523:MSt W:=(w3.isOpen hW).measurableSet
  by_cases h1:0 < b (A∩W)
  . right
    have h2:=hno (A∩W) (hA.inter h523) inter_subset_left h1;have g5:A \ (A∩W)=A \ W:=by ext x;simp
    rw[g5] at h2;exact nonpos_iff_eq_zero.mp h2
  . left;exact nonpos_iff_eq_zero.mp (not_lt.mp h1)
 let Z:Set (Set I):={W∈B_top | b (A∩W)=0};have h423:Z.Countable:=h435.mono (fun _ h=>h.1);set S:Set I:=A \ ⋃ W∈Z,W
 have hAZ:b (A∩⋃ W∈Z,W)=0:=by
  rw[Set.inter_iUnion₂];exact measure_biUnion_null_iff h423 |>.mpr fun W hW=>hW.2
 have h58:0 < b S:=by
  have hsub:A⊆S∪(A∩⋃ W∈Z,W):=by
   intro x hx;by_cases h:x∈⋃ W∈Z,W
   . exact Or.inr ⟨hx,h⟩
   . exact Or.inl ⟨hx,h⟩
  have hle:b A<=b S+b (A∩⋃ W∈Z,W):=(measure_mono hsub).trans (measure_union_le _ _);rw[hAZ,add_zero] at hle;exact h706.trans_le hle
 have h328:S.Nonempty:=by
  by_contra hempty
  rw[Set.not_nonempty_iff_eq_empty.mp hempty,measure_empty] at h58;exact lt_irrefl 0 h58
 rcases h328 with ⟨x,hxS⟩
 have h684:S⊆{x}:=by
  intro y hyS
  by_contra hyx
  obtain ⟨U1,U2,hU1,hU₂,h839,h836,j0⟩:=t2_separation (Ne.symm hyx);obtain ⟨W₁,h724,h837,h675⟩:=w3.mem_nhds_iff.mp (hU1.mem_nhds h839);obtain ⟨W₂,h892,h835,h674⟩:=w3.mem_nhds_iff.mp (hU₂.mem_nhds h836)
  have h522:b (A∩W₁)≠0:=by
   intro h0;exact hxS.2 (Set.mem_biUnion ⟨h724,h0⟩ h837)
  have h521:b (A∩W₂)≠0:=by
   intro h0;exact hyS.2 (Set.mem_biUnion ⟨h892,h0⟩ h835)
  have h424:b (A \ W₁)=0:=(h19 W₁ h724).resolve_left h522
  have h256:A∩W₂⊆A \ W₁:=by
   intro z ⟨hzA,h832⟩;refine ⟨hzA,fun h833=>?_⟩;exact dLf.mp j0 (h675 h833) (h674 h832)
  exact h521 (mMN h256 h424)
 have h530:b S=0:=mMN h684 (Q51 l I r hd hr hfree hmp hF x);rw[h530] at h58;exact lt_irrefl 0 h58
lemma Q10 (hd:0 < d) (hr:0 < r) (hfree:∀ (t:Rd d) (a:O),t+ᵥa=a->t=0) (hmp:Hmp d l) (h8:∀ a:O,∃ t:Rd d,t+ᵥa∈I) (hF:IOE (fB d I r)):∀ n:ℕ,∃ E:Fin n->Set I,(∀ i,MSt (E i)) ∧
 Pairwise (Disjoint on E) ∧
 (∀ i,0 < tM d l I r (E i)):=by
 intro n
 induction n with
 | zero=>exact ⟨Fin.elim0,fun i=>i.elim0,fun i=>i.elim0,fun i=>i.elim0⟩
 | succ n ih =>
  cases n with
  | zero =>
   refine ⟨fun _=>univ,fun _=>msU,?_,fun _=>R6 l I r hr hmp h8 hF⟩;intro i j hij;exact absurd (Fin.ext (by omega)) hij
  | succ m =>
   obtain ⟨E,p8,u1,h61⟩:=ih;obtain ⟨B,h240,h62,h703,h159⟩:=Q74 l I r hd hr hfree hmp hF (p8 0) (h61 0)
   let E':Fin (m+2)->Set I:=fun i =>
    if h:i.val=0 then B
    else if h1:i.val=1 then E 0 \ B
    else E ⟨i.val - 1,by omega⟩
   refine ⟨E',?_,?_,?_⟩
   . intro i;dsimp[E'];split_ifs
     . exact h240
     . exact (p8 0).diff h240
     . exact p8 _
   . intro i j hij
     rw[Function.onFun];dsimp[E']
     split_ifs with hi0 hj0 hi1 hj1 hj0' hj1'
     . exact absurd (Fin.ext (by omega)) hij
     . exact dLf.mpr fun _ hx h=>h.2 hx
     . exact (u1 (show (0:Fin (m+1))≠⟨j.val - 1,by omega⟩ by
        intro h;have:=cAg Fin.val h;simp at this;omega)).mono_left h62
     . exact dLf.mpr fun _ h hx=>h.2 hx
     . exact absurd (Fin.ext (by omega)) hij
     . exact (u1 (show (0:Fin (m+1))≠⟨j.val - 1,by omega⟩ by
        intro h;have:=cAg Fin.val h;simp at this;omega)).mono_left Set.diff_subset
     . exact (u1 (show ⟨i.val - 1,by omega⟩≠(0:Fin (m+1)) by
        intro h;have:=cAg Fin.val h;simp at this;omega)).mono_right h62
     . exact (u1 (show ⟨i.val - 1,by omega⟩≠(0:Fin (m+1)) by
        intro h;have:=cAg Fin.val h;simp at this;omega)).mono_right Set.diff_subset
     . exact u1 (by intro h;apply hij;apply Fin.ext;have:=cAg Fin.val h;simp at this;omega)
   . intro i;dsimp[E'];split_ifs
     . exact h703
     . exact h159
     . exact h61 _
end Stage1
section Stage2
variable {d:ℕ} {O:Type}
 [TopologicalSpace O] [T2Space O] [SecondCountableTopology O]
 [MeasurableSpace O] [BorelSpace O]
 [AddAction (Rd d) O] [ContinuousVAdd (Rd d) O]
 (l:Measure O) [IsProbabilityMeasure l]
 (I:Set O) (r:RR)
lemma Q36 (l:Measure O) [IsProbabilityMeasure l] (h8:∀ a:O,∃ t:Rd d,t+ᵥa∈I):Nonempty I:=by
 have hΩ:Nonempty O:=by
  by_contra h
  rw[not_nonempty_iff] at h;have hempty:(univ:Set O)=∅:=Set.univ_eq_empty_iff.mpr h;have h1:l univ=1:=measure_univ;rw[hempty,measure_empty] at h1;exact zero_ne_one h1
 obtain ⟨a⟩:=hΩ;obtain ⟨t,ht⟩:=h8 a;exact ⟨⟨t+ᵥa,ht⟩⟩
def Q7 (d:ℕ) {O:Type} [AddAction (Rd d) O] (I:Set O) (r:RR) (hr:0 < r) (xi0:I) (a:O):I×Metric.ball (0:Rd d) r:=open Classical in if h:a∈range (fB d I r) then Classical.choose h
 else (xi0,⟨0,mBS hr⟩)
lemma Y2 (hr:0 < r) (xi0:I) (hF:IOE (fB d I r)) (p:I×Metric.ball (0:Rd d) r):Q7 d I r hr xi0 (fB d I r p)=p:=by
 have q2:fB d I r p∈range (fB d I r):=⟨p,rfl⟩
 classical
 simp only[Q7,dif_pos q2];exact hF.injective (Classical.choose_spec q2)
lemma J5 (hr:0 < r) (xi0:I) {a:O} (hω:a∈range (fB d I r)):fB d I r (Q7 d I r hr xi0 a)=a:=by
 classical
 simp only[Q7,dif_pos hω];exact Classical.choose_spec hω
lemma K3 (hr:0 < r) (xi0:I) (hF:IOE (fB d I r)):MBl (Q7 d I r hr xi0):=by
 classical
 have y1:IsOpen (range (fB d I r)):=hF.isOpen_range;let e:=hF.toHomeomorph;have h267:MBl (fun a:range (fB d I r)=>e.symm a):=e.symm.continuous.measurable;have heq:Q7 d I r hr xi0=fun a=>if h:a∈range (fB d I r) then e.symm ⟨a,h⟩
  else (xi0,⟨0,mBS hr⟩):=by
  funext a;simp only[Q7]
  split_ifs with h
  . have h1:fB d I r (Classical.choose h)=a:=Classical.choose_spec h
    have h2:fB d I r (e.symm ⟨a,h⟩)=a:=cAg Subtype.val (e.apply_symm_apply ⟨a,h⟩);exact hF.injective (h1.trans h2.symm)
  . rfl
 rw[heq];intro S hS
 have b4:(fun a=>if h:a∈range (fB d I r) then e.symm ⟨a,h⟩
  else (xi0,⟨0,mBS hr⟩))⁻¹'S =
  (Subtype.val '' (e.symm⁻¹'S)) ∪
  (if (xi0,⟨0,mBS hr⟩)∈S then (range (fB d I r))ᶜ else ∅):=by
  ext a;simp only[mPI,Set.mem_union,mIm,Set.mem_compl_iff]
  by_cases h:a∈range (fB d I r)
  . rw[dif_pos h]
    constructor
    . intro hS';exact Or.inl ⟨⟨a,h⟩,hS',rfl⟩
    . rintro (⟨⟨ω',h'⟩,hS',rfl⟩ | b6)
      . exact hS'
      . split_ifs at b6
        . exact absurd h b6
        . exact False.elim b6
  . rw[dif_neg h]
    constructor
    . intro hS';right;rw[if_pos hS'];exact h
    . rintro (⟨⟨ω',h'⟩,_,rfl⟩ | h2)
      . exact absurd h' h
      . split_ifs at h2 with hm
        . exact hm
        . exact False.elim h2
 rw[b4]
 refine MeasurableSet.union ?_ ?_
 . exact (meS y1.measurableSet).measurableSet_image.mpr (h267 hS)
 . split_ifs
   . exact y1.measurableSet.compl
   . exact MeasurableSet.empty
def Q2 (d:ℕ) {O:Type} [AddAction (Rd d) O] (I:Set O) (r:RR) (q:Rd d):Set I :=
 {a:I | q+ᵥa.1∈fB d I r '' (univ×ˢ{u:Metric.ball (0:Rd d) r | u.1∈Metric.ball (0:Rd d) (r / 2)})}
def Q4 (d:ℕ) {O:Type} [AddAction (Rd d) O] (I:Set O) (r:RR) (hr:0 < r) (xi0:I) (q:Rd d) (a:I):I:=(Q7 d I r hr xi0 (q+ᵥa.1)).1
def Q3 (d:ℕ) {O:Type} [AddAction (Rd d) O] (I:Set O) (r:RR) (hr:0 < r) (xi0:I) (q:Rd d) (a:I):Rd d:=q - (Q7 d I r hr xi0 (q+ᵥa.1)).2.1
lemma Z9 (hF:IOE (fB d I r)) (q:Rd d):IsOpen (Q2 d I r q):=by
 have h255:IsOpen ({u:Metric.ball (0:Rd d) r |
  u.1∈Metric.ball (0:Rd d) (r / 2)}) :=
  iOB.preimage continuous_subtype_val
 have h407:IsOpen (fB d I r '' (univ×ˢ{u:Metric.ball (0:Rd d) r |
  u.1∈Metric.ball (0:Rd d) (r / 2)})) :=
  hF.isOpenMap _ (isOpen_univ.prod h255)
 exact h407.preimage ((cCV q).comp continuous_subtype_val)
lemma W3 (hr:0 < r) (xi0:I) (hF:IOE (fB d I r)) (q:Rd d):MBl (Q4 d I r hr xi0 q):=mFs.comp ((K3 I r hr xi0 hF).comp ((cCV q).measurable.comp mSb))
lemma W8 (hr:0 < r) (xi0:I) (hF:IOE (fB d I r)) (q:Rd d):MBl (Q3 d I r hr xi0 q):=mCs.sub (mSb.comp (mSn.comp ((K3 I r hr xi0 hF).comp ((cCV q).measurable.comp mSb))))
lemma Z6 (hr:0 < r) (xi0:I) (hF:IOE (fB d I r))
 {q:Rd d} {a:I} (hξ:a∈Q2 d I r q) :
 q+ᵥa.1∈range (fB d I r) ∧
 (Q7 d I r hr xi0 (q+ᵥa.1)).2.1∈Metric.ball (0:Rd d) (r / 2) ∧
 Q3 d I r hr xi0 q a+ᵥa.1=(Q4 d I r hr xi0 q a).1 ∧
 Q4 d I r hr xi0 q a∈Q2 d I r (-q) ∧
 Q4 d I r hr xi0 (-q) (Q4 d I r hr xi0 q a)=a ∧
 Q3 d I r hr xi0 (-q) (Q4 d I r hr xi0 q a)=-Q3 d I r hr xi0 q a:=by
 rcases hξ with ⟨⟨b,u⟩,⟨_,hu⟩,heq⟩;have q2:q+ᵥa.1∈range (fB d I r):=⟨(b,u),heq⟩
 have j4:Q7 d I r hr xi0 (q+ᵥa.1)=(b,u):=by
  rw[<- heq,Y2 I r hr xi0 hF]
 have h162:Q4 d I r hr xi0 q a=b:=by
  simp only[Q4,j4]
 have g2:Q3 d I r hr xi0 q a=q - u.1:=by
  simp only[Q3,j4]
 have y7:u.1+ᵥb.1=q+ᵥa.1:=heq
 have h298:(q - u.1)+ᵥa.1=b.1:=by
  rw[sAN,add_comm,aVd,<- y7,nVV]
 have c6:-u.1∈Metric.ball (0:Rd d) r:=by
  have hu2:‖u.1‖ < r:=by rw[<- dZR,<- mBl];exact u.2
  rw[mBl,dZR,nNg];exact hu2
 have h149:-u.1∈Metric.ball (0:Rd d) (r / 2):=by
  have hu2:‖u.1‖ < r / 2:=by rw[<- dZR,<- mBl];exact hu
  rw[mBl,dZR,nNg];exact hu2
 have h228:fB d I r (a,⟨-u.1,c6⟩)=(-q)+ᵥb.1:=by
  simp only[flowBox]
  calc (-u.1)+ᵥa.1
      = (-u.1)+ᵥ((-q)+ᵥ(q+ᵥa.1)):=by rw[nVV]
    _=(-u.1)+ᵥ((-q)+ᵥ(u.1+ᵥb.1)):=by rw[<- y7]
    _=((-u.1)+(-q)+u.1)+ᵥb.1:=by rw[vVd,vVd,add_assoc]
    _=(-q)+ᵥb.1:=by congr 1;abel
 have h133:Q7 d I r hr xi0 ((-q)+ᵥb.1)=(a,⟨-u.1,c6⟩):=by
  rw[<- h228,Y2 I r hr xi0 hF]
 refine ⟨q2,?_,?_,?_,?_,?_⟩
 . simpa[j4] using hu
 . rw[g2,h162,h298]
 . rw[h162];exact ⟨(a,⟨-u.1,c6⟩),⟨mUv _,h149⟩,h228⟩
 . rw[h162];simp only[Q4,h133]
 . rw[h162,g2];simp only[Q3,h133];abel
lemma F5 (hr:0 < r) (xi0:I) (hF:IOE (fB d I r))
 {q t:Rd d} {ξ:I} (ht:t+ᵥξ.1∈I)
 (h318:‖t - q‖ < r / 2) :
 ξ∈Q2 d I r q ∧
 Q3 d I r hr xi0 q ξ=t ∧
 (Q4 d I r hr xi0 q ξ).1=t+ᵥξ.1:=by
 have h456:q - t∈Metric.ball (0:Rd d) (r / 2):=by
  rw[mBl,dZR,nSN];exact h318
 have h583:q - t∈Metric.ball (0:Rd d) r:=by
  rw[mBl,dZR,nSN];linarith
 have heq:fB d I r (⟨t+ᵥξ.1,ht⟩,⟨q - t,h583⟩)=q+ᵥξ.1:=by
  simp only[flowBox,vVd,sAC]
 have hdom:ξ∈Q2 d I r q:=⟨(⟨t+ᵥξ.1,ht⟩,⟨q - t,h583⟩),⟨mUv _,h456⟩,heq⟩
 have j4:Q7 d I r hr xi0 (q+ᵥξ.1)=(⟨t+ᵥξ.1,ht⟩,⟨q - t,h583⟩):=by
  rw[<- heq,Y2 I r hr xi0 hF]
 refine ⟨hdom,?_,?_⟩
 . simp only[Q3,j4];abel
 . simp only[Q4,j4]
def Z1 (d:ℕ) {O:Type} [AddAction (Rd d) O] (I:Set O):TG d I->TG d I:=fun o=>⟨(-o.1.1,⟨o.1.1+ᵥo.1.2.1,o.2⟩),by rw[nVV];exact o.1.2.2⟩
lemma V3:Function.Involutive (Z1 d I):=by
 intro ⟨⟨t,⟨a,hξ⟩⟩,ht⟩;apply sEt;apply pEx
 . simp[Z1]
 . apply sEt;simp[Z1]
lemma D7:MBl (Z1 d I):=by
 refine Measurable.subtype_mk ?_
 refine mPr2 (measurable_neg.comp (mFs.comp mSb)) ?_
 refine Measurable.subtype_mk ?_
 exact cVA.measurable.comp ((mFs.comp mSb).prodMk (mSb.comp (mSn.comp mSb)))
lemma X3 (hr:0 < r) (xi0:I) (hF:IOE (fB d I r)):MBl (fBR d I r):=by
 have h183:=K3 I r hr xi0 hF
 have heq:fBR d I r=fun p =>
  ⟨(p.1.1+(Q7 d I r hr xi0 p.1.2).2.1 - (Q7 d I r hr xi0 (p.1.1+ᵥp.1.2)).2.1,(Q7 d I r hr xi0 p.1.2).1),by
   set p₁:=Q7 d I r hr xi0 p.1.2;set p₂:=Q7 d I r hr xi0 (p.1.1+ᵥp.1.2);have h1:p₁.2.1+ᵥp₁.1.1=p.1.2:=J5 I r hr xi0 p.2.1;have h2:p₂.2.1+ᵥp₂.1.1=p.1.1+ᵥp.1.2:=J5 I r hr xi0 p.2.2
   have h3:(p.1.1+p₁.2.1 - p₂.2.1)+ᵥp₁.1.1=p₂.1.1:=by
    rw[sAN,add_comm (p.1.1+p₁.2.1),aVd,aVd,h1,<- h2,nVV]
   rw[h3];exact p₂.1.2⟩:=by
  funext p;apply sEt;apply pEx
  . classical simp only[flowBoxRetract,Q7,dif_pos p.2.1,dif_pos p.2.2]
  . classical simp only[flowBoxRetract,Q7,dif_pos p.2.1]
 rw[heq];refine Measurable.subtype_mk (mPr2 ?_ ?_)
 . exact ((mFs.comp mSb).add (mSb.comp (mSn.comp (h183.comp (mSn.comp mSb))))).sub (mSb.comp (mSn.comp (h183.comp (cVA.measurable.comp mSb))))
 . exact mFs.comp (h183.comp (mSn.comp mSb))
lemma W6 (hr:0 < r) (xi0:I) (hmp:Hmp d l) (hF:IOE (fB d I r)):MP (Z1 d I) (gM d l I r) (gM d l I r):=by
 let invAll:(Rd d)×O->(Rd d)×O:=fun p=>(-p.1,p.1+ᵥp.2);have u2:MBl invAll:=(measurable_neg.comp mFs).prodMk (cVA.measurable.comp (mFs.prodMk mSn))
 have h207:MP invAll (volume.prod l) (volume.prod l):=by
  refine ⟨u2,?_⟩
  symm
  refine Measure.prod_eq fun A B hA hB=>?_
  rw[mMp u2 (hA.prod hB),mPA (u2 (hA.prod hB))]
  have hfib:∀ t:Rd d,l (Prod.mk t⁻¹'(invAll⁻¹'(A×ˢB)))=indicator ((-·)⁻¹'A) (fun _=>l B) t:=by
   intro t
   by_cases ht:t∈(-·)⁻¹'A
   . rw[iom ht]
     have b4:Prod.mk t⁻¹'(invAll⁻¹'(A×ˢB))=(t+ᵥ·)⁻¹'B:=by
      ext a;simp[invAll,mPI.mp ht]
     rw[b4,(hmp t).measure_preimage hB.nullMeasurableSet]
   . rw[ion ht]
     have b4:Prod.mk t⁻¹'(invAll⁻¹'(A×ˢB))=∅:=by
      ext a;simp[invAll,show -t∉A from ht]
     rw[b4,measure_empty]
  simp_rw[hfib];rw[lIn (measurable_neg hA),lintegral_const,mRU2,(Measure.measurePreserving_neg (volume:Measure (Rd d))).measure_preimage
   hA.nullMeasurableSet,mul_comm]
 let invV:FBG d I r->FBG d I r :=
  fun p=>⟨invAll p.1,⟨p.2.2,by simpa[invAll] using p.2.1⟩⟩
 have x7:IsOpen {p:(Rd d)×O |
  p.2∈range (fB d I r)/\p.1+ᵥp.2∈range (fB d I r)} :=
  (hF.isOpen_range.preimage continuous_snd).inter (hF.isOpen_range.preimage cVA)
 have w8:MEm (Subtype.val:FBG d I r->(Rd d)×O):=meS x7.measurableSet;have y4:MBl invV:=(u2.comp mSb).subtype_mk
 have h403:MP invV ((volume.prod l).comap (Subtype.val:FBG d I r->(Rd d)×O)) ((volume.prod l).comap (Subtype.val:FBG d I r->(Rd d)×O)):=by
  refine ⟨y4,?_⟩;ext S hS;rw[mMp y4 hS,mCm _ w8.injective w8.measurableSet_image' _ (y4 hS),mCm _ w8.injective w8.measurableSet_image' _ hS]
  have him:(Subtype.val:FBG d I r->_) '' (invV⁻¹'S)=invAll⁻¹'((Subtype.val:FBG d I r->_) '' S):=by
   ext p;simp only[mIm,mPI,Subtype.exists]
   constructor
   . rintro ⟨q,hq,hqS,rfl⟩
     exact ⟨invAll q,⟨hq.2,by simpa[invAll] using hq.1⟩,hqS,rfl⟩
   . rintro ⟨q,hq,hqS,heq⟩
     have h401:invAll (invAll p)=p:=by ext <;> simp[invAll]
     have h311:invAll q=p:=by rw[heq,h401]
     have h638:p.2∈range (fB d I r)/\p.1+ᵥp.2∈range (fB d I r):=by
      rw[<- h311];exact ⟨hq.2,by simpa[invAll] using hq.1⟩
     refine ⟨p,h638,?_,rfl⟩
     convert hqS using 1
     apply sEt;exact heq.symm
  rw[him,h207.measure_preimage (w8.measurableSet_image.mpr hS).nullMeasurableSet]
 have h152:fBR d I r∘invV=Z1 d I∘fBR d I r:=by
  funext p;have h391:(Classical.choose p.2.1).2.1+ᵥ(Classical.choose p.2.1).1.1=p.1.2:=Classical.choose_spec p.2.1;have h390:(Classical.choose p.2.2).2.1+ᵥ(Classical.choose p.2.2).1.1=p.1.1+ᵥp.1.2:=Classical.choose_spec p.2.2
  have hq2:(-p.1.1)+ᵥ(p.1.1+ᵥp.1.2)∈range (fB d I r):=by
   simpa using p.2.1
  have h883:Classical.choose hq2=Classical.choose p.2.1:=by
   apply hF.injective;have h1:fB d I r (Classical.choose hq2)=(-p.1.1)+ᵥ(p.1.1+ᵥp.1.2):=Classical.choose_spec hq2;rw[h1,nVV];exact (Classical.choose_spec p.2.1).symm
  apply sEt;apply pEx
  . simp only[Function.comp_apply,flowBoxRetract,Z1,invV,invAll]
    rw[h883];abel
  . apply sEt
    simp only[Function.comp_apply,flowBoxRetract,Z1,invV,invAll];set p₁:=Classical.choose p.2.1;set p₂:=Classical.choose p.2.2
    calc p₂.1.1
        = (-p₂.2.1)+ᵥ(p₂.2.1+ᵥp₂.1.1):=(nVV _ _).symm
      _=(-p₂.2.1)+ᵥ(p.1.1+ᵥp.1.2):=by rw[h390]
      _=(-p₂.2.1)+ᵥ(p.1.1+ᵥ(p₁.2.1+ᵥp₁.1.1)):=by rw[<- h391]
      _=(p.1.1+p₁.2.1 - p₂.2.1)+ᵥp₁.1.1:=by
          rw[vVd,vVd];congr 1;abel
 have j1:=X3 I r hr xi0 hF;refine ⟨D7 I,?_⟩;simp only[groupoidMeasure];rw[Measure.map_smul,Measure.map_map (D7 I) j1,<- h152,<- Measure.map_map j1 y4,h403.map_eq]
lemma J9 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)) (q:Rd d) {E:Set (TG d I)} (p8:MSt E) (h194:∀ o∈E,o.1.2∈Q2 d I r q ∧
 o.1.1=Q3 d I r hr xi0 q o.1.2) :
 gM d l I r E=tM d l I r
  {a:I | ∃ h:a∈Q2 d I r q,⟨(Q3 d I r hr xi0 q a,a),by
   rw[(Z6 I r hr xi0 hF h).2.2.1]
   exact (Q4 d I r hr xi0 q a).2⟩∈E}:=by
 set U:=Metric.ball (0:Rd d) r;set c:=tM d l I r;set lamU:Measure U:=volume.comap (Subtype.val:U->Rd d)
 set A:Set I:={a:I | ∃ h:a∈Q2 d I r q,⟨(Q3 d I r hr xi0 q a,a),by
  rw[(Z6 I r hr xi0 hF h).2.2.1]
  exact (Q4 d I r hr xi0 q a).2⟩∈E}
 have u8:MEm (Subtype.val:U->Rd d):=meS iOB.measurableSet;have s2:=hF.measurableEmbedding;have g3:=B4 l I r hd hr hmp hF
 have:IsFiniteMeasure lamU:=by
  constructor
  rw[mCm _ u8.injective u8.measurableSet_image' _ msU];simpa[image_univ,sRC] using G2 hr
 have:IsFiniteMeasure c:=⟨J8 l I r hr hF⟩
 have x7:IsOpen {p:(Rd d)×O |
  p.2∈range (fB d I r)/\p.1+ᵥp.2∈range (fB d I r)} :=
  (hF.isOpen_range.preimage continuous_snd).inter (hF.isOpen_range.preimage cVA)
 have w8:MEm (Subtype.val:FBG d I r->(Rd d)×O):=meS x7.measurableSet;have j1:=X3 I r hr xi0 hF
 have d8:MSt A:=by
  have h1:A=Q2 d I r q∩((fun a:I=>((Q3 d I r hr xi0 q a,a):(Rd d)×I))⁻¹'((Subtype.val:TG d I->(Rd d)×I) '' E)):=by
   ext a;simp only[A,Set.mem_ofPred_eq,mII,mPI,mIm]
   constructor
   . rintro ⟨hdom,q2⟩
     exact ⟨hdom,⟨_,q2,rfl⟩⟩
   . rintro ⟨hdom,⟨o,hγE,h579⟩⟩
     refine ⟨hdom,?_⟩
     convert hγE using 1
     exact sEt h579.symm
  rw[h1];have u0:MSt {p:(Rd d)×I | p.1+ᵥp.2.1∈I}:=(cVA.measurable.comp (mFs.prodMk (mSb.comp mSn)))
   h6.measurableSet
  have h818:MSt ((Subtype.val:TG d I->(Rd d)×I) '' E):=(meS u0).measurableSet_image.mpr p8;exact (Z9 I r hF q).measurableSet.inter (((W8 I r hr xi0 hF q).prodMk mId) h818)
 simp only[groupoidMeasure,mSm,sEM,mMp j1 p8,mCm _ w8.injective w8.measurableSet_image' _ (j1 p8)];set S:Set ((Rd d)×O):=(Subtype.val:FBG d I r->(Rd d)×O) '' (fBR d I r⁻¹'E);have y2:MSt S:=w8.measurableSet_image.mpr (j1 p8);rw[mPS y2]
 have h655:∀ b:O,volume ((fun t:Rd d=>(t,b))⁻¹'S)=indicator (fB d I r '' (A×ˢ(univ:Set U))) (fun _=>volume U) b:=by
  intro b
  by_cases hω:b∈fB d I r '' (A×ˢ(univ:Set U))
  . rw[iom hω]
    rcases hω with ⟨⟨a,u₁⟩,⟨hξA,_⟩,rfl⟩;rcases hξA with ⟨h735,hγE⟩;set t₀:=Q3 d I r hr xi0 q a;have hsp:=Z6 I r hr xi0 hF h735
    have h160:(fun t:Rd d=>(t,fB d I r (a,u₁)))⁻¹'S=(fun t=>(u₁.1 - t₀)+t)⁻¹'U:=by
     ext t;simp only[mPI,S,mIm,Subtype.exists]
     constructor
     . rintro ⟨⟨t',ω'⟩,b2,h105,heq⟩
       cases heq
       have h1:Classical.choose b2.1=(a,u₁):=hF.injective (Classical.choose_spec b2.1);set p₂:=Classical.choose b2.2
       have h626:(fBR d I r ⟨(t,fB d I r (a,u₁)),b2⟩).1=(t+u₁.1 - p₂.2.1,a):=by
        simp only[flowBoxRetract,h1];rfl
       have h173:=(h194 _ h105).2;rw[h626] at h173;dsimp only at h173
       have h2:(u₁.1 - t₀)+t=p₂.2.1:=by
        have:t+u₁.1 - p₂.2.1=t₀:=h173
        calc (u₁.1 - t₀)+t=(u₁.1 - (t+u₁.1 - p₂.2.1))+t:=by rw[this]
          _=p₂.2.1:=by abel
       rw[h2];exact p₂.2.2
     . intro h712
       set u₂:Rd d:=(u₁.1 - t₀)+t;have h114:fB d I r (a,u₁)∈range (fB d I r):=⟨(a,u₁),rfl⟩
       have h113:t+ᵥfB d I r (a,u₁)∈range (fB d I r):=by
        refine ⟨(Q4 d I r hr xi0 q a,⟨u₂,h712⟩),?_⟩;simp only[flowBox,u₂];rw[<- hsp.2.2.1,vVd,vVd];congr 1;abel
       refine ⟨(t,fB d I r (a,u₁)),⟨h114,h113⟩,?_,rfl⟩;have h1:Classical.choose h114=(a,u₁):=hF.injective (Classical.choose_spec h114)
       have h2:Classical.choose h113=(Q4 d I r hr xi0 q a,⟨u₂,h712⟩):=by
        apply hF.injective;rw[Classical.choose_spec h113];simp only[flowBox,u₂];rw[<- hsp.2.2.1,vVd,vVd];congr 1;abel
       convert hγE using 1
       apply sEt;apply pEx
       . simp only[flowBoxRetract,h1,h2,u₂];abel
       . simp only[flowBoxRetract,h1]
    rw[h160,measure_preimage_add]
  . rw[ion hω]
    have hempty:(fun t:Rd d=>(t,b))⁻¹'S=∅:=by
     ext t;simp only[mPI,S,mIm,Subtype.exists,mEF2,iff_false];rintro ⟨⟨t',ω'⟩,b2,h105,heq⟩
     cases heq
     set p₁:=Classical.choose b2.1;have hp₁:fB d I r p₁=b:=Classical.choose_spec b2.1;have h344:(fBR d I r ⟨(t,b),b2⟩).1.2=p₁.1:=rfl;have hdom:=(h194 _ h105).1;have g2:=(h194 _ h105).2;rw[h344] at hdom g2;apply hω;refine ⟨p₁,⟨⟨hdom,?_⟩,mUv _⟩,hp₁⟩
     convert h105 using 1
     apply sEt;apply pEx
     . exact g2.symm
     . exact h344.symm
    rw[hempty,measure_empty]
 rw[lCg h655,lIn (s2.measurableSet_image.mpr (d8.prod msU)),lintegral_const,mRU2];rw[<- mCm _ s2.injective s2.measurableSet_image' _ (d8.prod msU),g3,mPP]
 have h206:lamU univ=volume U:=by
  rw[mCm _ u8.injective u8.measurableSet_image' _ msU,image_univ,sRC]
 rw[h206];have h372:=F2 (d:=d) hr;have h197:=X9 (d:=d) hr
 calc ((volume U)^2)⁻¹*(volume U*(c A*volume U))
     = ((volume U)^2)⁻¹*((volume U)^2*c A):=by ring
   _=(((volume U)^2)⁻¹*(volume U)^2)*c A:=by rw[mAs]
   _=1*c A:=by rw[eIM (pow_ne_zero 2 h372) (ENNReal.pow_ne_top h197)]
   _=c A:=oMl _
def Z2 (d:ℕ):ℕ->(Rd d):=fun n =>
 match n with
 | 0=>0
 | k+1=>fun i=>((Classical.choose (exists_surjective_nat (Fin d->ℚ)) k i:ℚ):RR)
lemma Q16 (d:ℕ) (t:Rd d) {a:RR} (hε:0 < a):∃ n:ℕ,‖t - Z2 d n‖ < a:=by
 have hex:∀ i:Fin d,∃ q:ℚ,|t i - (q:RR)| < a:=fun i=>by
  obtain ⟨q,hq1,hq2⟩:=exists_rat_btwn (by linarith:t i - a < t i);exact ⟨q,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
 choose q hq using hex
 obtain ⟨k,hk⟩:=Classical.choose_spec (exists_surjective_nat (Fin d->ℚ)) q;refine ⟨k+1,?_⟩;rw[pi_norm_lt_iff hε];intro i;simp only[Z2,hk,Pi.sub_apply,rNA];exact hq i
def S2 (d:ℕ) {O:Type} [AddAction (Rd d) O] (I:Set O) (r:RR) (hr:0 < r) (xi0:I) (n:ℕ):Set I :=
 {a∈Q2 d I r (Z2 d n) |
  ∀ m < n,a∈Q2 d I r (Z2 d m) →
   Q3 d I r hr xi0 (Z2 d m) a≠Q3 d I r hr xi0 (Z2 d n) a}
def W0 (d:ℕ) {O:Type} [AddAction (Rd d) O] (I:Set O) (r:RR) (hr:0 < r) (xi0:I) (n:ℕ):Set (TG d I) :=
 {o:TG d I |
  o.1.2∈S2 d I r hr xi0 n/\o.1.1=Q3 d I r hr xi0 (Z2 d n) o.1.2}
lemma R8 (hr:0 < r) (xi0:I) (hF:IOE (fB d I r)) (n:ℕ):MSt (S2 d I r hr xi0 n):=by
 have heq:S2 d I r hr xi0 n=Q2 d I r (Z2 d n)∩⋂ (m:Fin n),((Q2 d I r (Z2 d m.1))ᶜ ∪
  {a:I | Q3 d I r hr xi0 (Z2 d m.1) a ≠
   Q3 d I r hr xi0 (Z2 d n) a}):=by
  ext a;simp only[S2,Set.mem_ofPred_eq,mII,Set.mem_iInter,Set.mem_union,Set.mem_compl_iff]
  constructor
  . rintro ⟨hdom,hall⟩
    refine ⟨hdom,fun m=>?_⟩
    by_cases hm:a∈Q2 d I r (Z2 d m.1)
    . exact Or.inr (hall m.1 m.2 hm)
    . exact Or.inl hm
  . rintro ⟨hdom,hall⟩
    refine ⟨hdom,fun m hm h314=>?_⟩;rcases hall ⟨m,hm⟩ with hnot | hne
    . exact absurd h314 hnot
    . exact hne
 rw[heq];refine (Z9 I r hF _).measurableSet.inter (MeasurableSet.iInter fun m=>?_)
 refine (Z9 I r hF _).measurableSet.compl.union ?_
 exact (mEF (W8 I r hr xi0 hF _) (W8 I r hr xi0 hF _)).compl
lemma X4 (hr:0 < r) (xi0:I) (hF:IOE (fB d I r)) (n:ℕ):MSt (W0 d I r hr xi0 n):=by
 refine ((R8 I r hr xi0 hF n).preimage (mSn.comp mSb)).inter ?_
 exact mEF (mFs.comp mSb) ((W8 I r hr xi0 hF _).comp (mSn.comp mSb))
lemma L5 (hr:0 < r) (xi0:I):Pairwise (Disjoint on W0 d I r hr xi0):=by
 intro m n hmn;rw[Function.onFun,dLf];intro o hm hn;rcases lt_or_gt_of_ne hmn with hlt | hgt
 . exact hn.1.2 m hlt hm.1.1 (hm.2.symm.trans hn.2)
 . exact hm.1.2 n hgt hn.1.1 (hn.2.symm.trans hm.2)
lemma P1 (hr:0 < r) (xi0:I) (hF:IOE (fB d I r)):(⋃ n:ℕ,W0 d I r hr xi0 n)=univ:=by
 ext o;simp only[mIU,mUv,iff_true];have hex:∃ n:ℕ,o.1.2∈Q2 d I r (Z2 d n) ∧
  o.1.1=Q3 d I r hr xi0 (Z2 d n) o.1.2:=by
  obtain ⟨n,hn⟩:=Q16 d o.1.1 (half_pos hr);have hsp:=F5 I r hr xi0 hF o.2 hn;exact ⟨n,hsp.1,hsp.2.1.symm⟩
 classical
 let n:=Nat.find hex;have hn:=Nat.find_spec hex;refine ⟨n,⟨hn.1,fun m hm h314 heq=>?_⟩,hn.2⟩;exact Nat.find_min hex hm ⟨h314,hn.2.trans heq.symm⟩
lemma S3 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)):SigmaFinite (gM d l I r):=by
 refine ⟨⟨⟨W0 d I r hr xi0,fun _=>mUv _,fun n=>?_,P1 I r hr xi0 hF⟩⟩⟩;rw[J9 l I r hd hr xi0 hmp h6 hF (Z2 d n) (X4 I r hr xi0 hF n) (fun o hγ=>⟨hγ.1.1,hγ.2⟩)];exact (measure_mono (subset_univ _)).trans_lt (J8 l I r hr hF)
end Stage2
section Stage3Generic
lemma V7 {a:Type*} [MeasurableSpace a] {c:Measure a} (g:a->KK) (q3:MBl g) (C:RR) (hC:0<=C) (q5:∀ x,‖g x‖<=C) (b:Lp KK 2 c):MemLp (fun x=>g x*b x) 2 c:=⟨q3.aestronglyMeasurable.mul (aSM b),by
 refine lt_of_le_of_lt (eLpNorm_mono_ae (g:=fun x=>C*‖b x‖) (fEF fun x=>?_)) ?_
 . rw[nML,rNN (mNN hC (nNN _))]
   exact mLR (q5 x) (nNN _)
 . have:(fun x=>C*‖b x‖)=C•(fun x=>‖b x‖):=rfl
   rw[this,eLpNorm_const_smul,eLpNorm_norm,Real.enorm_eq_ofReal hC];exact eMT eOT (Lp.eLpNorm_lt_top b)⟩
def Q29 {a:Type*} [MeasurableSpace a] {e:Measure a} (g:a->KK) (q3:MBl g) (C:RR) (hC:0<=C) (q5:∀ x,‖g x‖<=C):Lp KK 2 e →L[KK] Lp KK 2 e:=LinearMap.mkContinuous
 { toFun:=fun b =>
     (V7 g q3 C hC q5 b).toLp (fun x=>g x*b x)
   map_add':=fun ψ₁ ψ₂=>by
     apply lpE;filter_upwards[cTL (V7 g q3 C hC q5 (ψ₁+ψ₂)),cTL (V7 g q3 C hC q5 ψ₁),cTL (V7 g q3 C hC q5 ψ₂),lpA ψ₁ ψ₂,lpA ((V7 g q3 C hC q5 ψ₁).toLp _) ((V7 g q3 C hC q5 ψ₂).toLp _)]
       with x h1 h2 h3 h4 h5
     simp only[pAA] at h4 h5;rw[h1,h5,h2,h3,h4,mul_add]
   map_smul':=fun c b=>by
     apply lpE;filter_upwards[cTL (V7 g q3 C hC q5 (c•b)),cTL (V7 g q3 C hC q5 b),lpS c b,lpS c ((V7 g q3 C hC q5 b).toLp _)]
       with x h1 h2 h3 h4
     simp only[pSA,sEM,rIA2] at h3 h4 ⊢
     rw[h1,h4,h2,h3];ring }
 C
 (fun b=>by
  simp only[lCM,aCM];rw[Lp.norm_def,Lp.norm_def]
  have hle:eLpNorm (fun x=>g x*b x) 2 e<=ENNReal.ofReal C*eLpNorm b 2 e:=by
   calc eLpNorm (fun x=>g x*b x) 2 e
       <= eLpNorm (fun x=>C*‖b x‖) 2 e:=by
         refine eLpNorm_mono_ae (fEF fun x=>?_);rw[nML,rNN (mNN hC (nNN _))];exact mLR (q5 x) (nNN _)
     _=ENNReal.ofReal C*eLpNorm (fun x=>‖b x‖) 2 e:=by
         have:(fun x=>C*‖b x‖)=C•(fun x=>‖b x‖):=rfl;rw[this,eLpNorm_const_smul,Real.enorm_eq_ofReal hC]
     _=ENNReal.ofReal C*eLpNorm b 2 e:=by rw[eLpNorm_norm]
  have h882:eLpNorm ((V7 g q3 C hC q5 b).toLp (fun x=>g x*b x)) 2 e=eLpNorm (fun x=>g x*b x) 2 e:=eLpNorm_congr_ae (cTL _);rw[h882]
  calc (eLpNorm (fun x=>g x*b x) 2 e).toReal
      <= (ENNReal.ofReal C*eLpNorm b 2 e).toReal:=ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top b)) hle
    _=C*(eLpNorm b 2 e).toReal:=by
        rw[ENNReal.toReal_mul,ENNReal.toReal_ofReal hC])
lemma J1 {a:Type*} [MeasurableSpace a] {ν:Measure a} (g:a->KK) (q3:MBl g) (C:RR) (hC:0<=C) (q5:∀ x,‖g x‖<=C) (b:Lp KK 2 ν):(Q29 g q3 C hC q5 b:a->KK) =ᵐ[ν] fun x=>g x*b x:=cTL (V7 g q3 C hC q5 b)
lemma Q59 {b:Type*} [MeasurableSpace b] {c:Measure b} (g:b->KK) (q3:MBl g) (C:RR) (hC:0<=C) (q5:∀ x,‖g x‖<=C):star (Q29 g q3 C hC q5:Lp KK 2 c →L[KK] Lp KK 2 c)=Q29 (fun x=>star (g x)) (cSt.measurable.comp q3) C hC (fun x=>by simpa using q5 x):=by
 symm
 rw[cSA,cEA];intro x y;rw[iND,iND]
 refine iCA ?_
 filter_upwards[J1 _ _ _ _ _ x,J1 g q3 C hC q5 y] with a ha hb;rw[ha,hb];simp only[rIA,sR1,sMl2,sSt];ring
lemma P4 {a:Type*} [MeasurableSpace a] {c:Measure a} (b:Lp KK 2 c):MemLp (fun x=>star (b x)) 2 c:=⟨cSt.comp_aestronglyMeasurable (aSM b),by
 have h1:eLpNorm (fun x=>star (b x)) 2 c=eLpNorm (fun x=>‖star (b x)‖) 2 c:=(eLpNorm_norm _).symm;rw[h1];simp_rw[norm_star];rw[eLpNorm_norm];exact Lp.eLpNorm_lt_top b⟩
def Z14 {a:Type*} [MeasurableSpace a] (e:Measure a):Lp KK 2 e →ₗᵢ⋆[KK] Lp KK 2 e where
 toFun b:=(P4 b).toLp (fun x=>star (b x))
 map_add' ψ₁ ψ₂:=by
  apply lpE;filter_upwards[cTL (P4 (ψ₁+ψ₂)),cTL (P4 ψ₁),cTL (P4 ψ₂),lpA ψ₁ ψ₂,lpA ((P4 ψ₁).toLp _) ((P4 ψ₂).toLp _)]
   with x h1 h2 h3 h4 h5
  simp only[pAA] at h4 h5;rw[h1,h5,h2,h3,h4,star_add]
 map_smul' c b:=by
  apply lpE;filter_upwards[cTL (P4 (c•b)),cTL (P4 b),lpS c b,lpS (starRingEnd KK c) ((P4 b).toLp _)]
   with x h1 h2 h3 h4
  simp only[pSA,sEM,sR1] at h3 h4 ⊢;rw[h1,h4,h2,h3,sMl2,mul_comm]
 norm_map' b:=by
  change ‖(P4 b).toLp (fun x=>star (b x))‖=‖b‖;rw[Lp.norm_def,Lp.norm_def];congr 1;rw[eLpNorm_congr_ae (cTL (P4 b))];have:eLpNorm (fun x=>star (b x)) 2 e=eLpNorm (fun x=>‖star (b x)‖) 2 e:=(eLpNorm_norm _).symm;rw[this];simp_rw[norm_star];exact eLpNorm_norm _
lemma Z13 {a:Type*} [MeasurableSpace a] (c:Measure a) (b:Lp KK 2 c):(Z14 c b:a->KK) =ᵐ[c] fun x=>star (b x):=cTL (P4 b)
lemma Q49 {H:Type*} [NormedAddCommGroup H] [InnerProductSpace KK H]
 [CompleteSpace H]
 (A0:StarSubalgebra KK (H →L[KK] H))
 (e:H)
 (J:H →ₗᵢ⋆[KK] H)
 (z2:∀ x,J (J x)=x)
 (hJ_ξ:J e=e)
 (d7:∀ x y,⟪J x,J y⟫_KK=⟪y,x⟫_KK)
 (h15:Submodule.topologicalClosure (Submodule.span KK {v:H | ∃ a∈A0,v=a e})=⊤)
 (z5:∀ a∈A0,(star a) e=J (a e))
 (R:(H →L[KK] H)->(H →L[KK] H))
 (h59:∀ T x,R T x=J ((star T) (J x)))
 (h238:∀ a∈A0,∀ b∈A0,a*R b=R b*a) :
 let R₀:Set (H →L[KK] H):=R '' (A0:Set (H →L[KK] H))
 Set.centralizer R₀=Set.centralizer (Set.centralizer (A0:Set (H →L[KK] H))) ∧
 (∀ T∈Set.centralizer R₀,(star T) e=J (T e)) ∧
 (∀ T∈Set.centralizer R₀,T e=0->T=0) ∧
 (∀ S∈Set.centralizer R₀,∀ T∈Set.centralizer R₀,⟪e,(S*T) e⟫_KK=⟪e,(T*S) e⟫_KK):=by
 intro R₀
 have h239:∀ x y,⟪x,J y⟫_KK=⟪y,J x⟫_KK:=fun x y=>by
  calc ⟪x,J y⟫_KK=⟪J (J y),J x⟫_KK:=(d7 (J y) x).symm
    _=⟪y,J x⟫_KK:=by rw[z2]
 have h89:∀ T,star (R T)=R (star T):=by
  intro T;change ContinuousLinearMap.adjoint (R T)=R (star T)
  symm
  rw[cEA];intro x y;rw[h59,h59,sSt]
  calc ⟪J (T (J x)),y⟫_KK=⟪J (T (J x)),J (J y)⟫_KK:=by rw[z2]
    _=⟪J y,T (J x)⟫_KK:=d7 (T (J x)) (J y)
    _=⟪(star T) (J y),J x⟫_KK:=by
        rw[cSA,cAL]
    _=⟪J (J ((star T) (J y))),J x⟫_KK:=by rw[z2]
    _=⟪x,J ((star T) (J y))⟫_KK:=d7 (J ((star T) (J y))) x
 have h245:∀ a∈A0,R a e=a e:=fun a ha=>by
  rw[h59,hJ_ξ,z5 a ha,z2]
 have f9:∀ u v:H,(∀ a∈A0,⟪a e,u⟫_KK=⟪a e,v⟫_KK)->u=v:=by
  intro u v h
  have b1:u - v∈(Submodule.span KK {w:H | ∃ a∈A0,w=a e})ᗮ:=by
   rw[sMO];intro w hw;refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
   . rintro _ ⟨a,ha,rfl⟩
     rw[iSB,h a ha,sNZ]
   . simp
   . intro x y _ _ hx hy;rw[iSA,hx,hy,add_zero]
   . intro c x _ hx;rw[iSL,hx,mZr]
  have hcl:(Submodule.span KK {w:H | ∃ a∈A0,w=a e})ᗮ=⊥:=by
   have h1:(Submodule.span KK {w:H | ∃ a∈A0,w=a e})ᗮᗮ=(Submodule.span KK {w:H | ∃ a∈A0,w=a e}).topologicalClosure:=Submodule.orthogonal_orthogonal_eq_closure (K:=_);rw[<- Submodule.triorthogonal_eq_orthogonal,h1,h15,Submodule.top_orthogonal_eq_bot]
  rw[hcl,Submodule.mem_bot] at b1;exact sub_eq_zero.mp b1
 have e7:∀ P Q:H →L[KK] H,(∀ a∈A0,P (a e)=Q (a e))->P=Q:=by
  intro P Q h
  have h46:Submodule.span KK {w:H | ∃ a∈A0,w=a e}<=LinearMap.ker (P - Q).toLinearMap:=by
   rw[Submodule.span_le];rintro _ ⟨a,ha,rfl⟩;change (P - Q) (a e)=0;simp[h a ha]
  have hcl:(Submodule.span KK {w:H | ∃ a∈A0,w=a e}).topologicalClosure ≤
   LinearMap.ker (P - Q).toLinearMap :=
   fun w hw=>closure_minimal (fun y hy=>h46 hy) (P - Q).isClosed_ker hw
  rw[h15,top_le_iff] at hcl;ext x;have hx:x∈LinearMap.ker (P - Q).toLinearMap:=hcl ▸ Submodule.mem_top;simpa[LinearMap.mem_ker,sub_eq_zero] using hx
 have h290:∀ S∈Set.centralizer (A0:Set (H →L[KK] H)),star S∈Set.centralizer (A0:Set (H →L[KK] H)):=by
  intro S hS a ha;have h:=cAg star (hS (star a) (star_mem ha));simpa only [sMl,sSt] using h.symm
 have h286:∀ T∈Set.centralizer R₀,star T∈Set.centralizer R₀:=by
  intro T hT x hx;rcases hx with ⟨a,ha,rfl⟩;have h:=cAg star (hT (R (star a)) ⟨star a,star_mem ha,rfl⟩);simp only[sMl,<- h89,sSt] at h;exact h.symm
 have hS_J:∀ S∈Set.centralizer (A0:Set (H →L[KK] H)),(star S) e=J (S e):=by
  intro S hS
  refine f9 _ _ fun a ha=>?_
  calc ⟪a e,(star S) e⟫_KK
      = ⟪S (a e),e⟫_KK:=by
          rw[cSA,cAR]
    _=⟪a (S e),e⟫_KK:=by
          congr 1;have:=cAg (fun F:H →L[KK] H=>F e) (hS a ha);simpa[cMA] using this.symm
    _=⟪S e,(star a) e⟫_KK:=by
          rw[cSA,<- cAR]
    _=⟪S e,J (a e)⟫_KK:=by rw[z5 a ha]
    _=⟪a e,J (S e)⟫_KK:=h239 (S e) (a e)
 have h441:∀ T∈Set.centralizer R₀,(star T) e=J (T e):=by
  intro T hT
  refine f9 _ _ fun a ha=>?_
  calc ⟪a e,(star T) e⟫_KK
      = ⟪T (a e),e⟫_KK:=by
          rw[cSA,cAR]
    _=⟪T (R a e),e⟫_KK:=by rw[h245 a ha]
    _=⟪R a (T e),e⟫_KK:=by
          congr 1;have:=cAg (fun F:H →L[KK] H=>F e) (hT (R a) ⟨a,ha,rfl⟩);simpa[cMA] using this.symm
    _=⟪T e,(star (R a)) e⟫_KK:=by
          rw[cSA,<- cAR]
    _=⟪T e,(star a) e⟫_KK:=by rw[h89,h245 (star a) (star_mem ha)]
    _=⟪T e,J (a e)⟫_KK:=by rw[z5 a ha]
    _=⟪a e,J (T e)⟫_KK:=h239 (T e) (a e)
 have h804:∀ T∈Set.centralizer R₀,∀ S∈Set.centralizer (A0:Set (H →L[KK] H)),T (S e)=S (T e):=by
  intro T hT S hS
  refine f9 _ _ fun b hb=>?_
  have h680:=h286 T hT;have h682:=h290 S hS
  calc ⟪b e,T (S e)⟫_KK
      = ⟪(star T) (b e),S e⟫_KK:=by
          rw[cSA,cAL]
    _=⟪(star T) (R b e),S e⟫_KK:=by rw[h245 b hb]
    _=⟪R b ((star T) e),S e⟫_KK:=by
          congr 1;have:=cAg (fun F:H →L[KK] H=>F e) (h680 (R b) ⟨b,hb,rfl⟩);simpa[cMA] using this.symm
    _=⟪(star T) e,(star (R b)) (S e)⟫_KK:=by
          rw[<- cAR,<- cSA]
    _=⟪J (T e),J (b (J (S e)))⟫_KK:=by
          rw[h441 T hT,h89,h59,sSt]
    _=⟪b (J (S e)),T e⟫_KK:=d7 (T e) (b (J (S e)))
    _=⟪b ((star S) e),T e⟫_KK:=by rw[<- hS_J S hS]
    _=⟪(star S) (b e),T e⟫_KK:=by
          congr 1;have:=cAg (fun F:H →L[KK] H=>F e) (h682 b hb);simpa[cMA] using this
    _=⟪b e,S (T e)⟫_KK:=by
          rw[cSA,cAL]
 have h413:Set.centralizer R₀=Set.centralizer (Set.centralizer (A0:Set (H →L[KK] H))):=by
  apply Set.Subset.antisymm
  . intro T hT S hS
    refine e7 (S*T) (T*S) fun a ha=>?_
    have h686:R a∈Set.centralizer (A0:Set (H →L[KK] H)):=fun b hb=>h238 b hb a ha
    have h531:S*R a∈Set.centralizer (A0:Set (H →L[KK] H)):=fun b hb=>by
     calc b*(S*R a)=(b*S)*R a:=(mAs _ _ _).symm
       _=(S*b)*R a:=by rw[hS b hb]
       _=S*(b*R a):=mAs _ _ _
       _=S*(R a*b):=by rw[h686 b hb]
       _=(S*R a)*b:=(mAs _ _ _).symm
    simp only[cMA]
    calc S (T (a e))
        = S (T (R a e)):=by rw[h245 a ha]
      _=S (R a (T e)):=by
          congr 1;have:=cAg (fun F:H →L[KK] H=>F e) (hT (R a) ⟨a,ha,rfl⟩);simpa[cMA] using this.symm
      _=(S*R a) (T e):=rfl
      _=T ((S*R a) e):=(h804 T hT (S*R a) h531).symm
      _=T (S (R a e)):=rfl
      _=T (S (a e)):=by rw[h245 a ha]
  . intro T hT x hx
    rcases hx with ⟨a,ha,rfl⟩;exact hT (R a) (fun b hb=>h238 b hb a ha)
 have h850:∀ T∈Set.centralizer R₀,T e=0->T=0:=by
  intro T hT hT0
  refine e7 T 0 fun a ha=>?_
  simp only[cZA]
  calc T (a e)=T (R a e):=by rw[h245 a ha]
    _=R a (T e):=by
        have:=cAg (fun F:H →L[KK] H=>F e) (hT (R a) ⟨a,ha,rfl⟩);simpa[cMA] using this.symm
    _=R a 0:=by rw[hT0]
    _=0:=map_zero _
 have htr:∀ S∈Set.centralizer R₀,∀ T∈Set.centralizer R₀,⟪e,(S*T) e⟫_KK=⟪e,(T*S) e⟫_KK:=by
  intro S hS T hT;simp only[cMA]
  calc ⟪e,S (T e)⟫_KK
      = ⟪(star S) e,T e⟫_KK:=by
          rw[cSA,cAL]
    _=⟪J (S e),T e⟫_KK:=by rw[h441 S hS]
    _=⟪J (T e),S e⟫_KK:=by
          calc ⟪J (S e),T e⟫_KK=⟪J (S e),J (J (T e))⟫_KK:=by rw[z2]
            _=⟪J (T e),S e⟫_KK:=d7 (S e) (J (T e))
    _=⟪(star T) e,S e⟫_KK:=by rw[<- h441 T hT]
    _=⟪e,T (S e)⟫_KK:=by
          rw[cSA,cAL]
 exact ⟨h413,h441,h850,htr⟩
end Stage3Generic
section StageOA
open scoped NNReal
lemma Z11 {H:Type*} [NormedAddCommGroup H] [InnerProductSpace KK H] [CompleteSpace H] (M:VNA H) {a:H →L[KK] H} (ha:a∈M):a⁺∈M:=by
 rw[<- sLM,<- M.centralizer_centralizer];intro y hy;change y*cfcₙ (·⁺:RR->RR) a=cfcₙ (·⁺:RR->RR) a*y;exact (Commute.cfcₙ_real (hy a ha) (·⁺:RR->RR)).symm
lemma Z16 {H:Type*} [NormedAddCommGroup H] [InnerProductSpace KK H] [CompleteSpace H] (M:VNA H) {a:H →L[KK] H} (ha:a∈M):CFC.sqrt a∈M:=by
 rw[<- sLM,<- M.centralizer_centralizer];intro y hy;exact (Commute.cfcₙ_nnreal (hy a ha) NNReal.sqrt).symm
lemma L7 {H:Type*} [NormedAddCommGroup H]
 [InnerProductSpace KK H] [CompleteSpace H] (K:Submodule KK H) [K.HasOrthogonalProjection] :
 ISP K.starProjection :=
 ⟨K.isIdempotentElem_starProjection,isSelfAdjoint_starProjection K⟩
lemma N5 {H:Type*} [NormedAddCommGroup H]
 [InnerProductSpace KK H] [CompleteSpace H] {p:H →L[KK] H} (hp:ISP p) :
 ‖p‖<=1:=by
 rw[ContinuousLinearMap.opNorm_le_iff zLO];intro v;rw[oMl]
 have hsq:‖p v‖^2<=‖v‖^2:=by
  have b1:⟪p v,v - p v⟫_KK=0:=by
   rw[iSB]
   have h1:⟪p v,p v⟫_KK=⟪p v,v⟫_KK:=by
    rw[<- cAL,<- cSA,hp.2.star_eq];congr 1;exact cAg (fun F:H →L[KK] H=>F v) hp.1.eq
   rw[h1,sNZ]
  have hadd:=norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (p v) (v - p v) b1;simp only[add_sub_cancel] at hadd;linarith [sNN ‖v - p v‖]
 nlinarith [nNN (p v),nNN v]
lemma Q18 {H:Type*} [NormedAddCommGroup H]
 [InnerProductSpace KK H] [CompleteSpace H]
 (M:VNA H) {T:H →L[KK] H} (hT:T∈M) :
 (LinearMap.range T.toLinearMap).topologicalClosure.starProjection∈M:=by
 set K:=(LinearMap.range T.toLinearMap).topologicalClosure;have y6:ISP K.starProjection:=L7 K;rw[VonNeumannAlgebra.IsStarProjection.mem_iff y6 M];intro y hy;rw[Submodule.range_starProjection,Module.End.mem_invtSubmodule];intro v hv
 have h117:MapsTo y (LinearMap.range T.toLinearMap:Set H) (LinearMap.range T.toLinearMap:Set H):=by
  rintro _ ⟨x,rfl⟩;refine ⟨y x,?_⟩;have u6:T*y=y*T:=(vNC.mp hy) T hT;exact cAg (fun F:H →L[KK] H=>F x) u6
 exact h117.closure y.continuous hv
lemma Q25 {H:Type*} [NormedAddCommGroup H]
 [InnerProductSpace KK H] [CompleteSpace H]
 (M:VNA H) {p:H →L[KK] H} (hpM:p∈M) (q1:ISP p)
 (u5:p≠0)
 (hmin:∀ q∈M,ISP q->q≠0->q≠p->q*p≠q)
 {a:H →L[KK] H} (haM:a∈M) (h800:IsSelfAdjoint a) (hap:p*a*p=a) :
 ∃ lam:RR,a=(lam:KK)•p:=by
 have k1:p*p=p:=q1.1;have y8:star p=p:=q1.2
 have hpa:p*a=a:=by
  calc p*a=p*(p*a*p):=by rw[hap]
    _=(p*p)*a*p:=by simp[mAs]
    _=a:=by rw[k1,hap]
 have h890:a*p=a:=by
  calc a*p=(p*a*p)*p:=by rw[hap]
    _=p*a*(p*p):=by simp[mAs]
    _=a:=by rw[k1,hap]
 have h409:∃ v:H,p v=v/\‖v‖=1:=by
  have:∃ w:H,p w≠0:=by
   by_contra hall;push Not at hall;exact u5 (cEx0 hall)
  rcases this with ⟨w,hpw⟩;refine ⟨(‖p w‖:KK)⁻¹•p w,?_,?_⟩
  . rw[map_smul];congr 1;exact cAg (fun F:H →L[KK] H=>F w) k1
  . rw[norm_smul,norm_inv,Complex.norm_real,rNN (nNN _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hpw)]
 let S:Set RR:={t:RR | ∃ v:H,p v=v/\‖v‖=1/\t=(⟪v,a v⟫_KK).re}
 have h328:S.Nonempty:=by
  rcases h409 with ⟨v,hpv,hv1⟩;exact ⟨_,v,hpv,hv1,rfl⟩
 have h192:BddBelow S:=by
  refine ⟨-‖a‖,?_⟩;rintro _ ⟨v,_,hv1,rfl⟩
  have h1:|(⟪v,a v⟫_KK).re|<=‖a‖:=by
   calc |(⟪v,a v⟫_KK).re|<=‖⟪v,a v⟫_KK‖:=Complex.abs_re_le_norm _
     _<=‖v‖*‖a v‖:=norm_inner_le_norm _ _
     _<=‖v‖*(‖a‖*‖v‖):=mLL (a.le_opNorm v) (nNN _)
     _=‖a‖:=by rw[hv1];ring
  exact neg_le_of_abs_le h1
 set lam:RR:=sInf S;set c:H →L[KK] H:=a - (lam:KK)•p;have hcM:c∈M:=M.sub_mem haM (M.toStarSubalgebra.smul_mem hpM _)
 have h568:IsSelfAdjoint c:=by
  rw[IsSelfAdjoint,star_sub,h800.star_eq,star_smul,y8,Complex.star_def,cCR]
 have hpc:p*c=c:=by simp[c,mul_sub,hpa,k1]
 have hcp:c*p=c:=by simp[c,sub_mul,h890,k1]
 have h278:∀ w:H,0<=(⟪w,c w⟫_KK).re:=by
  intro w
  have h176:⟪w,c w⟫_KK=⟪p w,c (p w)⟫_KK:=by
   have h1:c w=p (c (p w)):=by
    have:p*c*p=c:=by rw[hpc,hcp]
    exact (cAg (fun F:H →L[KK] H=>F w) this).symm
   rw[h1,<- cAL,<- cSA,y8]
  rw[h176]
  by_cases h242:p w=0
  . simp[h242]
  . set v:=(‖p w‖:KK)⁻¹•p w
    have hv1:‖v‖=1:=by
     rw[norm_smul,norm_inv,Complex.norm_real,rNN (nNN _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h242)]
    have hpv:p v=v:=by
     rw[map_smul];congr 1;exact cAg (fun F:H →L[KK] H=>F w) k1
    have x5:p w=(‖p w‖:KK)•v:=by
     simp only[v,smul_smul];rw[mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h242)),one_smul]
    have hin:(⟪p w,c (p w)⟫_KK).re=‖p w‖^2*(⟪v,c v⟫_KK).re:=by
     conv_lhs=>rw[x5]
     rw[map_smul,iSL,iSR,cCR,<- mAs,<- sq,<- Complex.ofReal_pow,Complex.re_ofReal_mul]
    rw[hin]
    refine mNN (sNN _) ?_
    have hle:lam<=(⟪v,a v⟫_KK).re:=csInf_le h192 ⟨v,hpv,hv1,rfl⟩;have hvv:⟪v,v⟫_KK=1:=by rw[iSK,hv1];simp
    have hcv:(⟪v,c v⟫_KK).re=(⟪v,a v⟫_KK).re - lam:=by
     simp only[c,cSb,cSm,hpv,iSB,iSR,hvv,mOn,Complex.sub_re,Complex.ofReal_re]
    linarith
 suffices hc0:c=0 by exact ⟨lam,sub_eq_zero.mp hc0⟩
 by_contra hc_ne
 have h356:(c:H →ₗ[KK] H).IsSymmetric:=ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h568
 have h656:∃ v₂:H,p v₂=v₂/\‖v₂‖=1/\0 < (⟪v₂,c v₂⟫_KK).re:=by
  have h486:∃ w:H,0 < (⟪w,c w⟫_KK).re:=by
   by_contra hall;push Not at hall
   have j9:∀ w:H,⟪c w,w⟫_KK=0:=by
    intro w;have h590:(⟪w,c w⟫_KK).re=0:=lAS (hall w) (h278 w)
    have h319:starRingEnd KK ⟪c w,w⟫_KK=⟪c w,w⟫_KK:=by
     rw[iSY];exact (h356 w w).symm
    have h440:(⟪c w,w⟫_KK).im=0:=Complex.conj_eq_iff_im.mp h319;rw[<- iSY] at h590;simp only[Complex.conj_re] at h590;exact cEx h590 h440
   exact hc_ne (cEx0 fun w=>by
    have:=h356.inner_map_self_eq_zero.mp j9
    exact cAg (fun F:H →ₗ[KK] H=>F w) this)
  rcases h486 with ⟨w,hw⟩
  have h176:(⟪w,c w⟫_KK).re=(⟪p w,c (p w)⟫_KK).re:=by
   have h1:c w=p (c (p w)):=by
    have:p*c*p=c:=by rw[hpc,hcp]
    exact (cAg (fun F:H →L[KK] H=>F w) this).symm
   congr 1;rw[h1,<- cAL,<- cSA,y8]
  rw[h176] at hw;have h242:p w≠0:=by intro h0;simp[h0] at hw
  set v₂:=(‖p w‖:KK)⁻¹•p w
  have h580:‖v₂‖=1:=by
   rw[norm_smul,norm_inv,Complex.norm_real,rNN (nNN _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h242)]
  have h592:p v₂=v₂:=by
   rw[map_smul];congr 1;exact cAg (fun F:H →L[KK] H=>F w) k1
  have x5:p w=(‖p w‖:KK)•v₂:=by
   simp only[v₂,smul_smul];rw[mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h242)),one_smul]
  have hin:(⟪p w,c (p w)⟫_KK).re=‖p w‖^2*(⟪v₂,c v₂⟫_KK).re:=by
   conv_lhs=>rw[x5]
   rw[map_smul,iSL,iSR,cCR,<- mAs,<- sq,<- Complex.ofReal_pow,Complex.re_ofReal_mul]
  rw[hin] at hw;exact ⟨v₂,h592,h580,pos_of_mul_pos_right hw (sNN _)⟩
 rcases h656 with ⟨v₂,h592,h580,h453⟩;set e:RR:=(⟪v₂,c v₂⟫_KK).re / 2;obtain ⟨t₁,⟨v₁,h716,h710,rfl⟩,ht₁⟩:=Real.lt_sInf_add_pos h328 (half_pos h453)
 have hv₁_lt:(⟪v₁,c v₁⟫_KK).re < e:=by
  have h582:⟪v₁,v₁⟫_KK=1:=by rw[iSK,h710];simp
  have hcv1:(⟪v₁,c v₁⟫_KK).re=(⟪v₁,a v₁⟫_KK).re - lam:=by
   simp only[c,cSb,cSm,h716,iSB,iSR,h582,mOn,Complex.sub_re,Complex.ofReal_re]
  dsimp only[e,lam] at *;linarith
 set b:H →L[KK] H:=c - (e:KK)•p;have hbM:b∈M:=M.sub_mem hcM (M.toStarSubalgebra.smul_mem hpM _)
 have h322:IsSelfAdjoint b:=by
  rw[IsSelfAdjoint,star_sub,h568.star_eq,star_smul,y8,Complex.star_def,cCR]
 have hpb:p*b=b:=by simp[b,mul_sub,hpc,k1]
 have hbp:b*p=b:=by simp[b,sub_mul,hcp,k1]
 have h512:b⁺∈M:=Z11 M hbM;have h56:b⁺ - b⁻=b:=CFC.posPart_sub_negPart b h322;have h233:b⁺*b⁻=0:=CFC.posPart_mul_negPart b;have h138:Commute p b:=by rw[Commute,SemiconjBy,hpb,hbp]
 have h227:p*b⁺=b⁺:=by
  have h37:Commute p b⁺:=(h138.symm.cfcₙ_real (·⁺:RR->RR)).symm;have h275:Commute p b⁻:=(h138.symm.cfcₙ_real (·⁻:RR->RR)).symm
  have h20:0<=p*b⁺:=by
   have h1:p*b⁺=star p*b⁺*p:=by
    rw[y8,mAs,<- h37.eq,<- mAs,k1]
   rw[h1];exact star_left_conjugate_nonneg (CFC.posPart_nonneg b) p
  have h21:0<=p*b⁻:=by
   have h1:p*b⁻=star p*b⁻*p:=by
    rw[y8,mAs,<- h275.eq,<- mAs,k1]
   rw[h1];exact star_left_conjugate_nonneg (CFC.negPart_nonneg b) p
  have h754:b=p*b⁺ - p*b⁻:=by rw[<- mul_sub,h56,hpb]
  have h639:(p*b⁺)*(p*b⁻)=0:=by
   calc (p*b⁺)*(p*b⁻)=p*(b⁺*p)*b⁻:=by simp[mAs]
     _=p*(p*b⁺)*b⁻:=by rw[h37.eq]
     _=(p*p)*(b⁺*b⁻):=by simp[mAs]
     _=0:=by rw[h233,mZr]
  exact (CFC.posPart_negPart_unique h754 h639 h20 h21).1.symm
 have h479:p*b⁻=b⁻:=by
  have:p*b⁺ - p*b⁻=b⁺ - b⁻:=by rw[<- mul_sub,h56,hpb]
  rw[h227] at this;exact sub_right_inj.mp this
 have v5:∀ (x:H →L[KK] H),0<=x->∀ v:H,0<=(⟪v,x v⟫_KK).re:=by
  intro x hx v;have h743:x.IsPositive:=by rwa[ContinuousLinearMap.le_def,sub_zero] at hx
  exact h743.re_inner_nonneg_right v
 have h280:b⁺≠0:=by
  intro h0
  have h323:b=-b⁻:=by
   calc b=b⁺ - b⁻:=h56.symm
     _=0 - b⁻:=by rw[h0]
     _=-b⁻:=zero_sub _
  have hle0:(⟪v₂,b v₂⟫_KK).re<=0:=by
   rw[h323,ContinuousLinearMap.neg_apply,inner_neg_right,Complex.neg_re];linarith [v5 b⁻ (CFC.negPart_nonneg b) v₂]
  have h840:⟪v₂,v₂⟫_KK=1:=by rw[iSK,h580];simp
  have hgt0:0 < (⟪v₂,b v₂⟫_KK).re:=by
   have h884:(⟪v₂,b v₂⟫_KK).re=(⟪v₂,c v₂⟫_KK).re - e:=by
    simp only[b,cSb,cSm,h592,iSB,iSR,h840,mOn,Complex.sub_re,Complex.ofReal_re]
   rw[h884];dsimp[e];linarith
  linarith
 have h281:b⁻≠0:=by
  intro h0
  have h323:b=b⁺:=by
   calc b=b⁺ - b⁻:=h56.symm
     _=b⁺ - 0:=by rw[h0]
     _=b⁺:=sub_zero _
  have hge0:0<=(⟪v₁,b v₁⟫_KK).re:=by
   rw[h323];exact v5 b⁺ (CFC.posPart_nonneg b) v₁
  have h582:⟪v₁,v₁⟫_KK=1:=by rw[iSK,h710];simp
  have hlt0:(⟪v₁,b v₁⟫_KK).re < 0:=by
   have h885:(⟪v₁,b v₁⟫_KK).re=(⟪v₁,c v₁⟫_KK).re - e:=by
    simp only[b,cSb,cSm,h716,iSB,iSR,h582,mOn,Complex.sub_re,Complex.ofReal_re]
   rw[h885];linarith
  linarith
 set K:=(LinearMap.range b⁺.toLinearMap).topologicalClosure;set q:=K.starProjection;have hqM:q∈M:=Q18 M h512;have q9:ISP q:=L7 K
 have h817:K<=LinearMap.range p.toLinearMap:=by
  have h758:LinearMap.range b⁺.toLinearMap<=LinearMap.range p.toLinearMap:=by
   rintro _ ⟨w,rfl⟩;exact ⟨b⁺ w,cAg (fun F:H →L[KK] H=>F w) h227⟩
  have h264:IsClosed (LinearMap.range p.toLinearMap:Set H):=by
   have:(LinearMap.range p.toLinearMap:Set H)=(LinearMap.ker (1 - p).toLinearMap:Set H):=by
    ext w;simp only[sLM,LinearMap.mem_range,LinearMap.mem_ker,ContinuousLinearMap.coe_coe,cSb,cOA,sub_eq_zero];exact ⟨fun ⟨u,hu⟩=>by rw[<- hu];exact (cAg (fun F:H →L[KK] H=>F u) k1).symm,fun h=>⟨w,h.symm⟩⟩
   rw[this];exact (1 - p).isClosed_ker
  exact fun w hw=>closure_minimal (fun y hy=>h758 hy) h264 hw
 have hqp:q*p=q:=by
  have hpq:p*q=q:=by
   ext w;rcases h817 (sPM K w) with ⟨u,hu⟩;change p (q w)=q w;rw[<- hu];exact cAg (fun F:H →L[KK] H=>F u) k1
  have h:=cAg star hpq;simpa only [sMl,y8,q9.2.star_eq] using h
 have h631:q≠0:=by
  intro h0;apply h280;ext w;have h164:q (b⁺ w)=b⁺ w:=Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _ ⟨w,rfl⟩);rw[h0,cZA] at h164;exact h164.symm
 have h630:q≠p:=by
  intro heq;have h279:IsSelfAdjoint b⁺:=(CFC.posPart_nonneg b).isSelfAdjoint
  have h225:q*b⁻=0:=by
   ext w
   have h481:b⁻ w∈Kᗮ:=by
    have d6:(LinearMap.range b⁺.toLinearMap)ᗮ=Kᗮ:=by
     have:=Submodule.orthogonal_orthogonal_eq_closure (K:=LinearMap.range b⁺.toLinearMap);rw[<- Submodule.triorthogonal_eq_orthogonal (K:=LinearMap.range b⁺.toLinearMap)];exact cAg Submodule.orthogonal this
    rw[<- d6,sMO];rintro _ ⟨u,rfl⟩;change ⟪b⁺ u,b⁻ w⟫_KK=0;rw[<- cAR,<- cSA,h279.star_eq];have h0:b⁺ (b⁻ w)=0:=cAg (fun F:H →L[KK] H=>F w) h233;simp[h0]
   exact (Submodule.starProjection_apply_eq_zero_iff K).mpr h481
  rw[heq,h479] at h225;exact h281 h225
 exact hmin q hqM q9 h631 h630 hqp
lemma Q41 {H:Type*} [NormedAddCommGroup H]
 [InnerProductSpace KK H] [CompleteSpace H]
 (M:VNA H) {p:H →L[KK] H} (hpM:p∈M) (q1:ISP p)
 (u5:p≠0)
 (hmin:∀ q∈M,ISP q->q≠0->q≠p->q*p≠q)
 {x:H →L[KK] H} (hxM:x∈M) :
 ∃ c:KK,p*x*p=c•p:=by
 have k1:p*p=p:=q1.1;have y8:star p=p:=q1.2;set y:=p*x*p;have hyM:y∈M:=M.mul_mem (M.mul_mem hpM hxM) hpM;have h124:star y∈M:=M.star_mem' hyM
 have h591:p*y*p=y:=by
  simp only[y,mAs,k1];rw[<- mAs p p,k1]
 set a1:H →L[KK] H:=((2:KK)⁻¹)•(y+star y);set a₂:H →L[KK] H:=((-Complex.I / 2:KK))•(y - star y);have h889:a1∈M:=M.toStarSubalgebra.smul_mem (M.add_mem hyM h124) _;have h888:a₂∈M:=M.toStarSubalgebra.smul_mem (M.sub_mem hyM h124) _
 have h128:p*star y*p=star y:=by
  have:=cAg star h591;simpa only [sMl,y8,mAs] using this
 have h665:IsSelfAdjoint a1:=by
  rw[IsSelfAdjoint,star_smul,star_add,sSt,add_comm];congr 1;simp[Complex.star_def]
 have h664:IsSelfAdjoint a₂:=by
  rw[IsSelfAdjoint,star_smul,star_sub,sSt]
  have hsc:star (-Complex.I / 2:KK)=Complex.I / 2:=by
   simp[Complex.star_def,div_eq_mul_inv]
  rw[hsc,<- neg_sub y (star y),smul_neg,<- neg_smul];dsimp only[a₂];rw[neg_div]
 have h766:p*a1*p=a1:=by simp[a1,mul_add,add_mul,h591,h128]
 have h765:p*a₂*p=a₂:=by simp[a₂,mul_sub,sub_mul,h591,h128]
 obtain ⟨lam1,h783⟩:=Q25 M hpM q1 u5 hmin h889 h665 h766;obtain ⟨lam2,h782⟩:=Q25 M hpM q1 u5 hmin h888 h664 h765;refine ⟨(lam1:KK)+Complex.I*(lam2:KK),?_⟩
 have h742:y=a1+Complex.I•a₂:=by
  ext w;simp only[a1,a₂,cAd2,cSm,cSb]
  have hI2:Complex.I*(-Complex.I / 2)=(2:KK)⁻¹:=by
   rw[mul_div,mul_neg,Complex.I_mul_I,nN2,one_div]
  rw[smul_smul,hI2]
  module
 rw[h742,h783,h782,smul_smul,<- add_smul]
lemma Q53 {H:Type*} [NormedAddCommGroup H]
 [InnerProductSpace KK H] [CompleteSpace H]
 (M:VNA H) (g9:IsFactor M)
 {p:H →L[KK] H} (hpM:p∈M) (q1:ISP p) (u5:p≠0)
 (hmin:∀ q∈M,ISP q->q≠0->q≠p->q*p≠q)
 {r:H →L[KK] H} (hrM:r∈M) (h69:ISP r) (h757:r≠0) :
 ∃ v∈M,star v*v=p/\r*v=v:=by
 have k1:p*p=p:=q1.1;have y8:star p=p:=q1.2;set K:=(Submodule.span KK {w:H | ∃ x∈M,∃ u:H,w=x (p u)}).topologicalClosure;set z:=K.starProjection;have h66:ISP z:=L7 K
 have hzM:z∈M:=by
  rw[VonNeumannAlgebra.IsStarProjection.mem_iff h66 M];intro y hy;rw[Submodule.range_starProjection,Module.End.mem_invtSubmodule];intro v hv
  have h117:MapsTo y (Submodule.span KK {w:H | ∃ x∈M,∃ u:H,w=x (p u)}:Set H) (Submodule.span KK {w:H | ∃ x∈M,∃ u:H,w=x (p u)}:Set H):=by
   intro v hv;refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
   . rintro _ ⟨x,hxM,u,rfl⟩
     refine sSS ⟨x,hxM,y u,?_⟩;have h1:y (x (p u))=x (y (p u)):=(cAg (fun F:H →L[KK] H=>F (p u)) ((vNC.mp hy) x hxM)).symm;have h2:y (p u)=p (y u):=(cAg (fun F:H →L[KK] H=>F u) ((vNC.mp hy) p hpM)).symm;rw[h1,h2]
   . simp
   . intro u₁ u₂ _ _ h1 h2;rw[map_add];exact Submodule.add_mem _ h1 h2
   . intro c u _ h1;rw[map_smul];exact Submodule.smul_mem _ c h1
  exact h117.closure y.continuous hv
 have h67:∀ y∈M,z*y=y*z:=by
  intro y hyM
  have j4:∀ s∈M,∀ w∈K,s w∈K:=by
   intro s hsM w hwK
   have h117:MapsTo s (Submodule.span KK {w:H | ∃ x∈M,∃ u:H,w=x (p u)}:Set H) (Submodule.span KK {w:H | ∃ x∈M,∃ u:H,w=x (p u)}:Set H):=by
    intro v hv;refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    . rintro _ ⟨x,hxM,u,rfl⟩
      exact sSS ⟨s*x,M.mul_mem hsM hxM,u,rfl⟩
    . simp
    . intro u₁ u₂ _ _ h1 h2;rw[map_add];exact Submodule.add_mem _ h1 h2
    . intro c u _ h1;rw[map_smul];exact Submodule.smul_mem _ c h1
   exact h117.closure s.continuous hwK
  have hzy:z*y*z=y*z:=by
   ext w;exact Submodule.starProjection_eq_self_iff.mpr (j4 y hyM (z w) (sPM K w))
  have h831:z*star y*z=star y*z:=by
   ext w;exact Submodule.starProjection_eq_self_iff.mpr (j4 (star y) (M.star_mem' hyM) (z w) (sPM K w))
  have h741:z*y*z=z*y:=by
   have:=cAg star h831;simpa only [sMl,h66.2.star_eq,sSt,mAs] using this
  exact h741.symm.trans hzy
 obtain ⟨cz,hcz⟩:=g9 z hzM h67
 have hz1:z=1:=by
  have h608:z≠0:=by
   intro h0;apply u5;ext u;have q2:p u∈K:=Submodule.le_topologicalClosure _ (sSS ⟨1,M.one_mem,u,by simp⟩)
   have h164:z (p u)=p u:=Submodule.starProjection_eq_self_iff.mpr q2;rw[h0,cZA] at h164;exact h164.symm
  have hsq:(cz*cz)•(1:H →L[KK] H)=cz•(1:H →L[KK] H):=by
   have:=h66.1.eq;rw[hcz,smul_mul_smul_comm,mOn] at this;exact this
  have h659:cz≠0:=by intro h0;rw[h0,zero_smul] at hcz;exact h608 hcz
  have h824:(1:H →L[KK] H)≠0:=by
   intro h0;exact u5 (by rw[<- oMl p,h0,zMl])
  have h881:cz=1:=by
   have hsub:(cz*cz - cz)•(1:H →L[KK] H)=0:=by rw[sub_smul,hsq,sNZ]
   rcases smul_eq_zero.mp hsub with h0 | h1
   . exact mul_right_cancel₀ h659 (by linear_combination h0)
   . exact absurd h1 h824
  rw[hcz,h881,one_smul]
 have h692:K=⊤:=by
  ext w;simp only[Submodule.mem_top,iff_true];rw[<- sPE];change z w=w;rw[hz1];rfl
 have h789:∃ x∈M,r*x*p≠0:=by
  by_contra hall;push Not at hall;apply h757
  have h46:Submodule.span KK {w:H | ∃ x∈M,∃ u:H,w=x (p u)} ≤
   LinearMap.ker r.toLinearMap:=by
   rw[Submodule.span_le];rintro _ ⟨x,hxM,u,rfl⟩;exact cAg (fun F:H →L[KK] H=>F u) (hall x hxM)
  have hcl:K<=LinearMap.ker r.toLinearMap:=fun w hw=>closure_minimal (fun y hy=>h46 hy) r.isClosed_ker hw;rw[h692,top_le_iff] at hcl;ext w;have:w∈LinearMap.ker r.toLinearMap:=hcl ▸ Submodule.mem_top;exact this
 rcases h789 with ⟨x,hxM,h472⟩;set a:=r*x*p;have haM:a∈M:=M.mul_mem (M.mul_mem hrM hxM) hpM
 have hpa:p*(star a*a)*p=star a*a:=by
  simp only[a,sMl,y8,mAs,k1];rw[<- mAs p p,k1]
 obtain ⟨c,hc⟩:=Q41 M hpM q1 u5 hmin (M.mul_mem (M.star_mem' haM) haM);rw[hpa] at hc
 have h667:star a*a≠0:=by
  intro h0;apply h472;ext w
  have:⟪a w,a w⟫_KK=0:=by
   rw[<- cAR,<- cSA];change ⟪w,(star a*a) w⟫_KK=0;rw[h0];simp
  exact inner_self_eq_zero.mp this
 have j8:0 < c.re/\c.im=0:=by
  have h118:∃ u:H,p u≠0:=by
   by_contra hall;push Not at hall;exact u5 (cEx0 hall)
  rcases h118 with ⟨u,hpu⟩
  have w7:⟪p u,(star a*a) (p u)⟫_KK=c*⟪p u,p u⟫_KK:=by
   rw[hc,cSm,iSR];congr 2;exact cAg (fun F:H →L[KK] H=>F u) k1
  have h163:⟪p u,(star a*a) (p u)⟫_KK=((‖a (p u)‖^2:RR):KK):=by
   rw[cMA,cSA,cAR,iSK,Complex.ofReal_pow];rfl
  have h387:⟪p u,p u⟫_KK=((‖p u‖^2:RR):KK):=by
   rw[iSK,Complex.ofReal_pow];rfl
  have h477:(‖p u‖^2:RR)≠0:=pow_ne_zero 2 (norm_ne_zero_iff.mpr hpu)
  have h569:c=(((‖a (p u)‖^2 / ‖p u‖^2:RR)):KK):=by
   rw[h163,h387] at w7;have hne:((‖p u‖^2:RR):KK)≠0:=Complex.ofReal_ne_zero.mpr h477
   calc c=(c*((‖p u‖^2:RR):KK))*((‖p u‖^2:RR):KK)⁻¹:=by
         rw[mul_inv_cancel_right₀ hne]
     _=((‖a (p u)‖^2:RR):KK)*((‖p u‖^2:RR):KK)⁻¹:=by rw[<- w7]
     _=(((‖a (p u)‖^2 / ‖p u‖^2:RR)):KK):=by push_cast;rw[div_eq_mul_inv]
  have h662:c≠0:=by intro h0;rw[h0,zero_smul] at hc;exact h667 hc
  have h628:0<=c.re:=by rw[h569,Complex.ofReal_re];positivity
  have h440:c.im=0:=by rw[h569,Complex.ofReal_im]
  have h175:c.re≠0:=by intro h0;exact h662 (cEx h0 h440)
  exact ⟨lt_of_le_of_ne h628 h175.symm,h440⟩
 set s:RR:=Real.sqrt c.re;refine ⟨((s⁻¹:RR):KK)•a,M.toStarSubalgebra.smul_mem haM _,?_,?_⟩
 . rw[star_smul,smul_mul_smul_comm,Complex.star_def,cCR,hc,smul_smul]
   have h1:((s⁻¹:RR):KK)*((s⁻¹:RR):KK)*c=1:=by
    have m6:c=(c.re:KK):=cEx rfl j8.2;rw[m6];norm_cast;rw[<- mul_inv,<- sq,Real.sq_sqrt j8.1.le,inv_mul_cancel₀ j8.1.ne']
   rw[h1,one_smul]
 . rw[mul_smul_comm];congr 1;simp only[a,<- mAs,h69.1.eq]
lemma L6 {H:Type*} [NormedAddCommGroup H]
 [InnerProductSpace KK H] [CompleteSpace H]
 {p u:H →L[KK] H} (q1:ISP p) (hu:star u*u=p) :
 u*p=u:=by
 have j9:star (u - u*p)*(u - u*p)=0:=by
  simp only[star_sub,sMl,q1.2.star_eq,sub_mul,mul_sub,mAs,hu,q1.1.eq];rw[<- mAs (star u) u,hu,<- mAs p p,q1.1.eq,q1.1.eq];abel
 have h658:u - u*p=0:=by
  ext w
  have:⟪(u - u*p) w,(u - u*p) w⟫_KK=0:=by
   rw[<- cAR,<- cSA];change ⟪w,(star (u - u*p)*(u - u*p)) w⟫_KK=0;rw[j9];simp
  exact inner_self_eq_zero.mp this
 exact (sub_eq_zero.mp h658).symm
lemma Q76 {H:Type*} [NormedAddCommGroup H]
 [InnerProductSpace KK H] [CompleteSpace H]
 (M:VNA H) (g9:IsFactor M)
 (a:M.toStarSubalgebra →ₗ[KK] KK)
 (e9:a 1=1)
 (c1:∀ x:M.toStarSubalgebra,0<=(a (star x*x)).re/\(a (star x*x)).im=0)
 (p2:∀ x:M.toStarSubalgebra,a (star x*x)=0->x=0)
 (b0:∀ x y:M.toStarSubalgebra,a (x*y)=a (y*x))
 {p:H →L[KK] H} (hpM:p∈M) (q1:ISP p) (u5:p≠0)
 (hmin:∀ q∈M,ISP q->q≠0->q≠p->q*p≠q) :
 ∃ (k:ℕ) (v:Fin k->H →L[KK] H),(∀ i,v i∈M)/\(∀ i,star (v i)*v i=p)/\(∑ i:Fin k,v i*star (v i)=1):=by
 set tp:RR:=(a ⟨p,hpM⟩).re
 have h459:0 < tp:=by
  have h560:star (⟨p,hpM⟩:M.toStarSubalgebra)*⟨p,hpM⟩=⟨p,hpM⟩:=sEt (by simpa[q1.2.star_eq] using q1.1.eq);have u3:=c1 ⟨p,hpM⟩;rw[h560] at u3
  have hne:a ⟨p,hpM⟩≠0:=by
   intro h0;have h1:(⟨p,hpM⟩:M.toStarSubalgebra)=0:=p2 ⟨p,hpM⟩ (by rw[h560,h0]);exact u5 (cAg Subtype.val h1)
  have h175:(a ⟨p,hpM⟩).re≠0:=fun h0=>hne (cEx h0 u3.2);exact lt_of_le_of_ne u3.1 h175.symm
 suffices hstep:∀ (rem:ℕ) (k:ℕ) (v:Fin k->H →L[KK] H),(∀ i,v i∈M) → (∀ i,star (v i)*v i=p) → (∀ i j,i≠j->(v i*star (v i))*(v j*star (v j))=0) → (k:RR)*tp<=1 → (1 - (k:RR)*tp) < (rem:RR)*tp →
  ∃ (m:ℕ) (w:Fin m->H →L[KK] H),(∀ i,w i∈M)/\(∀ i,star (w i)*w i=p)/\(∑ i:Fin m,w i*star (w i)=1) by
  obtain ⟨N,hN⟩:=exists_nat_gt (1 / tp)
  have hN':1 - (0:ℕ)*tp < (N:RR)*tp:=by
   simp only[Nat.cast_zero,zMl,sub_zero];exact (div_lt_iff₀ h459).mp hN
  exact hstep N 0 Fin.elim0 (fun i=>i.elim0) (fun i=>i.elim0) (fun i=>i.elim0) (by norm_num) hN'
 intro rem
 induction rem with
 | zero =>
  intro k v _ _ _ hle hlt;simp only[Nat.cast_zero,zMl] at hlt;linarith
 | succ rem ih =>
  intro k v hvM f0 d1 hle hlt;set s:H →L[KK] H:=∑ i:Fin k,v i*star (v i);have hsM:s∈M:=M.sum_mem fun i _=>M.mul_mem (hvM i) (M.star_mem' (hvM i))
  have h125:∀ i,ISP (v i*star (v i)):=fun i=>by
   refine ⟨?_,by change star (v i*star (v i))=v i*star (v i);simp[sMl]⟩
   change (v i*star (v i))*(v i*star (v i))=v i*star (v i)
   calc (v i*star (v i))*(v i*star (v i))
       = v i*(star (v i)*v i)*star (v i):=by simp[mAs]
     _=(v i*p)*star (v i):=by rw[f0 i]
     _=v i*star (v i):=by rw[L6 q1 (f0 i)]
  have d3:ISP s:=by
   refine ⟨?_,by change star s=s;simp[s,star_sum,sMl]⟩
   change s*s=s;simp only[s,fSM,fMS]
   refine fSC rfl fun i _=>?_
   rw[fSS i]
   . exact (h125 i).1.eq
   . intro j _ hji;exact d1 j i hji
   . intro hi;exact absurd (fMU i) hi
  set r:=(1:H →L[KK] H) - s
  by_cases hr0:r=0
  . exact ⟨k,v,hvM,f0,(sub_eq_zero.mp hr0).symm⟩
  . have hrM:r∈M:=M.sub_mem M.one_mem hsM
    have h69:ISP r:=by
     refine ⟨?_,by change star r=r;simp[r,d3.2.star_eq]⟩
     change r*r=r;simp only[r,sub_mul,mul_sub,oMl,mOn,d3.1.eq];abel
    obtain ⟨u,huM,h172,hru⟩:=Q53 M g9 hpM q1 u5 hmin hrM h69 hr0;let v':Fin (k+1)->H →L[KK] H:=Fin.snoc v u
    have h45:∀ i,v' i∈M:=fun i =>
     Fin.lastCases (by simpa[v'] using huM) (fun j=>by simpa[v'] using hvM j) i
    have h221:∀ i,star (v' i)*v' i=p:=fun i =>
     Fin.lastCases (by simpa[v'] using h172) (fun j=>by simpa[v'] using f0 j) i
    have hsu:s*u=0:=by
     have:(1 - s)*u=u:=hru;rw[sub_mul,oMl] at this;exact sub_eq_self.mp this
    have h555:∀ i:Fin k,(v i*star (v i))*(u*star u)=0:=by
     intro i
     have h1:(v i*star (v i))*s=v i*star (v i):=by
      simp only[s,fMS];rw[fSS i]
      . exact (h125 i).1.eq
      . intro j _ hji;exact d1 i j hji.symm
      . intro hi;exact absurd (fMU i) hi
     calc (v i*star (v i))*(u*star u)
         = ((v i*star (v i))*s)*(u*star u):=by rw[h1]
       _=(v i*star (v i))*((s*u)*star u):=by simp[mAs]
       _=0:=by rw[hsu,zMl,mZr]
    have h374:∀ i j:Fin (k+1),i≠j → (v' i*star (v' i))*(v' j*star (v' j))=0:=by
     intro i j hij
     revert hij
     refine Fin.lastCases ?_ (fun i'=>?_) i
     . refine Fin.lastCases (fun h=>absurd rfl h) (fun j' _=>?_) j
       simp only[v',Fin.snoc_last,Fin.snoc_castSucc];have:=cAg star (h555 j');simpa only [sMl,sSt,star_zero] using this
     . refine Fin.lastCases (fun _=>?_) (fun j' h=>?_) j
       . simp only[v',Fin.snoc_castSucc,Fin.snoc_last];exact h555 i'
       . simp only[v',Fin.snoc_castSucc]
         exact d1 i' j' (fun h'=>h (cAg Fin.castSucc h'))
    have n0:((k+1:ℕ):RR)*tp<=1:=by
     set s':H →L[KK] H:=∑ i:Fin (k+1),v' i*star (v' i);have h241:s'∈M:=M.sum_mem fun i _=>M.mul_mem (h45 i) (M.star_mem' (h45 i))
     have h623:s'=s+u*star u:=by
      simp only[s',Fin.sum_univ_castSucc,v',Fin.snoc_castSucc,Fin.snoc_last];rfl
     have h43:ISP (1 - s'):=by
      have h127:ISP s':=by
       rw[h623];have h714:s*(u*star u)=0:=by rw[<- mAs,hsu,zMl]
       have h843:(u*star u)*s=0:=by
        have:=cAg star h714;simpa only [sMl,d3.2.star_eq,sSt,star_zero] using this
       have h455:ISP (u*star u):=by
        refine ⟨?_,by change star (u*star u)=u*star u;simp[sMl]⟩
        change (u*star u)*(u*star u)=u*star u
        calc (u*star u)*(u*star u)=u*(star u*u)*star u:=by simp[mAs]
          _=(u*p)*star u:=by rw[h172]
          _=u*star u:=by rw[L6 q1 h172]
       refine ⟨?_,by change star (s+u*star u)=s+u*star u;simp[d3.2.star_eq,sMl]⟩
       change (s+u*star u)*(s+u*star u)=s+u*star u;rw[add_mul,mul_add,mul_add,d3.1.eq,h455.1.eq,h714,h843,add_zero,zero_add]
      refine ⟨?_,by change star (1 - s')=1 - s';simp[h127.2.star_eq]⟩
      change (1 - s')*(1 - s')=1 - s';simp only[sub_mul,mul_sub,oMl,mOn,h127.1.eq];abel
     have h602:0<=(a (1 - ⟨s',h241⟩)).re:=by
      have hsq:star (1 - ⟨s',h241⟩:M.toStarSubalgebra)*(1 - ⟨s',h241⟩)=1 - ⟨s',h241⟩:=by
       apply sEt;change star ((1:H →L[KK] H) - s')*(1 - s')=1 - s';rw[h43.2.star_eq];exact h43.1.eq
      rw[<- hsq];exact (c1 _).1
     have h733:(a ⟨s',h241⟩).re=((k+1:ℕ):RR)*tp:=by
      have h378:(⟨s',h241⟩:M.toStarSubalgebra)=∑ i:Fin (k+1),(⟨v' i,h45 i⟩:M.toStarSubalgebra)*star ⟨v' i,h45 i⟩:=by
       apply sEt;simp[s']
      rw[h378,map_sum,Complex.re_sum]
      have h102:∀ i:Fin (k+1),(a ((⟨v' i,h45 i⟩:M.toStarSubalgebra)*star ⟨v' i,h45 i⟩)).re=tp:=by
       intro i;rw[b0];have:star (⟨v' i,h45 i⟩:M.toStarSubalgebra)*⟨v' i,h45 i⟩=⟨p,hpM⟩:=sEt (h221 i);rw[this]
      simp_rw[h102,Finset.sum_const,fCU,Fintype.card_fin,nsmul_eq_mul]
     rw[map_sub,e9,Complex.sub_re,Complex.one_re,h733] at h602;linarith
    have h872:1 - ((k+1:ℕ):RR)*tp < (rem:RR)*tp:=by push_cast at hlt ⊢;linarith
    exact ih (k+1) v' h45 h221 h374 n0 h872
lemma T1 {H:Type*} [NormedAddCommGroup H]
 [InnerProductSpace KK H] [CompleteSpace H]
 (M:VNA H)
 (g9:IsFactor M)
 (a:M.toStarSubalgebra →ₗ[KK] KK)
 (e9:a 1=1)
 (c1:∀ x:M.toStarSubalgebra,0<=(a (star x*x)).re/\(a (star x*x)).im=0)
 (p2:∀ x:M.toStarSubalgebra,a (star x*x)=0->x=0)
 (b0:∀ x y:M.toStarSubalgebra,a (x*y)=a (y*x))
 (h297:∀ n:ℕ,∃ e:Fin n->M.toStarSubalgebra,LinearIndependent KK e) :
 ∀ p∈M,ISP p->p≠0 →
  ∃ q∈M,ISP q/\q≠0/\q≠p/\q*p=q:=by
 intro p hpM q1 u5
 by_contra hmin
 push Not at hmin
 obtain ⟨k,v,hvM,f0,h170⟩:=Q76 M g9 a e9 c1 p2 b0 hpM q1 u5 hmin;obtain ⟨e,h410⟩:=h297 (k*k+1)
 let B:Fin k×Fin k->M.toStarSubalgebra :=
  fun ij=>⟨v ij.1*star (v ij.2),M.mul_mem (hvM ij.1) (M.star_mem' (hvM ij.2))⟩
 have h30:Submodule.span KK (range B)=⊤:=by
  rw[eq_top_iff];intro x _
  have h251:x=∑ i:Fin k,∑ j:Fin k,(⟨v i*star (v i),M.mul_mem (hvM i) (M.star_mem' (hvM i))⟩:M.toStarSubalgebra)*x*(⟨v j*star (v j),M.mul_mem (hvM j) (M.star_mem' (hvM j))⟩:M.toStarSubalgebra):=by
   apply sEt;simp only[AddSubmonoidClass.coe_finset_sum,Subalgebra.coe_mul]
   calc (x:H →L[KK] H)
       = 1*(x:H →L[KK] H)*1:=by simp
     _=(∑ i:Fin k,v i*star (v i))*(x:H →L[KK] H)*(∑ j:Fin k,v j*star (v j)):=by
         rw[h170]
     _=∑ i:Fin k,∑ j:Fin k,(v i*star (v i))*(x:H →L[KK] H)*(v j*star (v j)):=by
         simp only[fSM,fMS,mAs];exact Finset.sum_comm
  rw[h251]
  refine Submodule.sum_mem _ fun i _=>Submodule.sum_mem _ fun j _=>?_
  obtain ⟨c,hc⟩:=Q41 M hpM q1 u5 hmin (M.mul_mem (M.mul_mem (M.star_mem' (hvM i)) x.2) (hvM j));have hvp:∀ m:Fin k,v m*p=v m:=fun m=>L6 q1 (f0 m)
  have v0:(⟨v i*star (v i),M.mul_mem (hvM i) (M.star_mem' (hvM i))⟩:M.toStarSubalgebra)*x*(⟨v j*star (v j),M.mul_mem (hvM j) (M.star_mem' (hvM j))⟩:M.toStarSubalgebra)=c•B (i,j):=by
   apply sEt;simp only[B,Subalgebra.coe_mul,SetLike.val_smul]
   calc (v i*star (v i))*(x:H →L[KK] H)*(v j*star (v j))
       = (v i*p)*(star (v i)*(x:H →L[KK] H)*v j)*(p*star (v j)):=by
           have hpv:p*star (v j)=star (v j):=by
             have:=cAg star (hvp j);simpa[sMl,q1.2.star_eq] using this
           rw[hvp i,hpv];simp[mAs]
     _=v i*(p*(star (v i)*(x:H →L[KK] H)*v j)*p)*star (v j):=by
           simp[mAs]
     _=v i*(c•p)*star (v j):=by rw[hc]
     _=c•((v i*p)*star (v j)):=by simp[mul_smul_comm,smul_mul_assoc]
     _=c•(v i*star (v j)):=by rw[hvp i]
  rw[v0];exact Submodule.smul_mem _ c (sSS ⟨(i,j),rfl⟩)
 classical
 haveI:Module.Finite KK M.toStarSubalgebra:=Module.finite_def.mpr ⟨Finset.univ.image B,by simpa[Finset.coe_image,image_univ] using h30⟩
 have hrank_le:Module.finrank KK M.toStarSubalgebra<=k*k:=by
  have h619:Submodule.span KK (Finset.univ.image B:Set M.toStarSubalgebra)=⊤:=by
   simpa[Finset.coe_image,image_univ] using h30
  calc Module.finrank KK M.toStarSubalgebra
      = Module.finrank KK (Submodule.span KK (Finset.univ.image B:Set M.toStarSubalgebra)):=by
        rw[h619,finrank_top]
    _<=(Finset.univ.image B).card:=by
        simpa using finrank_span_le_card (R:=KK) (Finset.univ.image B:Set M.toStarSubalgebra)
    _<=(Finset.univ:Finset (Fin k×Fin k)).card:=Finset.card_image_le
    _=k*k:=by simp
 have hrank_ge:k*k+1<=Module.finrank KK M.toStarSubalgebra:=by
  simpa using h410.fintype_card_le_finrank
 omega
lemma Q26
 {H1 H2:Type*}
 [NormedAddCommGroup H1] [InnerProductSpace KK H1] [CompleteSpace H1]
 [NormedAddCommGroup H2] [InnerProductSpace KK H2] [CompleteSpace H2]
 (M:VNA H1) (N:VNA H2)
 (q:H2 →L[KK] H2) (hq:q∈N) (q9:ISP q)
 (q':H2 →L[KK] H2)
 (W:H1 →ₗᵢ[KK] H2)
 (hWW:W.toContinuousLinearMap.comp (ContinuousLinearMap.adjoint W.toContinuousLinearMap)=q*q')
 (j5:∀ S'∈N.commutant,((ContinuousLinearMap.adjoint W.toContinuousLinearMap).comp S').comp
  W.toContinuousLinearMap∈M.commutant)
 (A:M.toStarSubalgebra) (n:ℕ) (T':Fin n->H2 →L[KK] H2)
 (hT':∀ i,T' i∈N.commutant) (w:Fin n->H2) :
 ‖∑ i:Fin n,T' i (W.toContinuousLinearMap ((A:H1 →L[KK] H1) ((ContinuousLinearMap.adjoint W.toContinuousLinearMap) (w i))))‖ ≤
  ‖(A:H1 →L[KK] H1)‖*‖∑ i:Fin n,T' i (q' (w i))‖:=by
 set Wc:H1 →L[KK] H2:=W.toContinuousLinearMap;set Wa:H2 →L[KK] H1:=ContinuousLinearMap.adjoint Wc;set a:H1 →L[KK] H1:=A.1;have haM:a∈M:=A.2;set d_op:H1 →L[KK] H1:=((‖a‖^2:RR):KK)•(1:H1 →L[KK] H1) - star a*a
 have h273:0<=d_op:=by
  rw[ContinuousLinearMap.le_def,sub_zero]
  have h793:IsSelfAdjoint d_op:=by
   rw[IsSelfAdjoint,star_sub,star_smul,star_one,sMl,sSt,Complex.star_def,cCR]
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h793,fun x=>?_⟩;rw[ContinuousLinearMap.reApplyInnerSelf_apply];change 0<=(⟪d_op x,x⟫_KK).re;simp only[d_op,cSb,cSm,cOA,cMA,inner_sub_left,iSL,cCR,Complex.sub_re,Complex.re_ofReal_mul]
  have hxx:(⟪x,x⟫_KK).re=‖x‖^2:=by
   rw[iSK];norm_cast
  have hin:(⟪(star a) (a x),x⟫_KK).re=‖a x‖^2:=by
   rw[cSA,cAL,iSK];norm_cast
  rw[hxx,hin];have hsq:‖a x‖^2<=(‖a‖*‖x‖)^2:=pLE (nNN _) (a.le_opNorm x) 2;nlinarith
 have hdM:d_op∈M:=M.sub_mem (M.toStarSubalgebra.smul_mem M.one_mem _) (M.mul_mem (M.star_mem' haM) haM);set b:H1 →L[KK] H1:=CFC.sqrt d_op;have hbM:b∈M:=Z16 M hdM;have h322:IsSelfAdjoint b:=(CFC.sqrt_nonneg d_op).isSelfAdjoint
 have h798:star b*b=d_op:=by
  rw[h322.star_eq];exact CFC.sqrt_mul_sqrt_self d_op h273
 have h174:∀ X:H1 →L[KK] H1,((‖∑ i:Fin n,T' i (Wc (X (Wa (w i))))‖^2:RR):KK)=∑ i:Fin n,∑ j:Fin n,⟪X (Wa (w i)),((Wa.comp (star (T' i)*T' j)).comp Wc) (X (Wa (w j)))⟫_KK:=by
  intro X
  have h313:((‖∑ i:Fin n,T' i (Wc (X (Wa (w i))))‖^2:RR):KK)=⟪∑ i:Fin n,T' i (Wc (X (Wa (w i)))),∑ i:Fin n,T' i (Wc (X (Wa (w i))))⟫_KK:=by
   rw[iSK];simp
  rw[h313,sum_inner]
  refine fSC rfl fun i _=>?_
  rw[inner_sum]
  refine fSC rfl fun j _=>?_
  simp only[ContinuousLinearMap.comp_apply,cMA,cSA];rw[cAR,cAR]
 have h384:‖∑ i:Fin n,T' i (Wc (Wa (w i)))‖ ≤
  ‖∑ i:Fin n,T' i (q' (w i))‖:=by
  have h501:∑ i:Fin n,T' i (Wc (Wa (w i)))=q (∑ i:Fin n,T' i (q' (w i))):=by
   rw[map_sum]
   refine fSC rfl fun i _=>?_
   have h1:Wc (Wa (w i))=q (q' (w i)):=cAg (fun F:H2 →L[KK] H2=>F (w i)) hWW;have h2:T' i (q (q' (w i)))=q (T' i (q' (w i))):=(cAg (fun F:H2 →L[KK] H2=>F (q' (w i))) ((vNC.mp (hT' i)) q hq)).symm;rw[h1,h2]
  rw[h501];exact (q.le_opNorm _).trans (mul_le_of_le_one_left (nNN _) (N5 q9))
 have hdiff_sq:‖a‖^2*‖∑ i:Fin n,T' i (Wc (Wa (w i)))‖^2 - ‖∑ i:Fin n,T' i (Wc (a (Wa (w i))))‖^2=‖∑ i:Fin n,T' i (Wc (b (Wa (w i))))‖^2:=by
  have hC:(((‖a‖^2*‖∑ i:Fin n,T' i (Wc (Wa (w i)))‖^2 - ‖∑ i:Fin n,T' i (Wc (a (Wa (w i))))‖^2:RR)):KK)=((‖∑ i:Fin n,T' i (Wc (b (Wa (w i))))‖^2:RR):KK):=by
   rw[Complex.ofReal_sub,Complex.ofReal_mul];have h1:=h174 1;have ha:=h174 a;have hb:=h174 b;simp only[cOA] at h1;rw[h1,ha,hb,fMS,<- Finset.sum_sub_distrib]
   refine fSC rfl fun i _=>?_
   rw[fMS,<- Finset.sum_sub_distrib]
   refine fSC rfl fun j _=>?_
   set Sij:=(Wa.comp (star (T' i)*T' j)).comp Wc;have h40:Sij∈M.commutant:=j5 (star (T' i)*T' j) (N.commutant.mul_mem (N.commutant.star_mem' (hT' i)) (hT' j));set xi:=Wa (w i);set xj:=Wa (w j)
   have h461:⟪a xi,Sij (a xj)⟫_KK=⟪xi,Sij ((star a*a) xj)⟫_KK:=by
    rw[<- cAR,<- cSA];have hsa:star a*Sij=Sij*star a:=(vNC.mp h40) (star a) (M.star_mem' haM);exact cAg (⟪xi,·⟫_KK) (cAg (fun F:H1 →L[KK] H1=>F (a xj)) hsa)
   have h460:⟪b xi,Sij (b xj)⟫_KK=⟪xi,Sij ((star b*b) xj)⟫_KK:=by
    rw[<- cAR,<- cSA];have hsb:star b*Sij=Sij*star b:=(vNC.mp h40) (star b) (M.star_mem' hbM);exact cAg (⟪xi,·⟫_KK) (cAg (fun F:H1 →L[KK] H1=>F (b xj)) hsb)
   rw[h461,h460,h798];simp only[d_op,cSb,cSm,cOA,map_sub,map_smul,iSB,iSR,sEM]
  exact Complex.ofReal_injective hC
 have hle_sq:‖∑ i:Fin n,T' i (Wc (a (Wa (w i))))‖^2 ≤ (‖a‖*‖∑ i:Fin n,T' i (Wc (Wa (w i)))‖)^2:=by
  rw[mPw];linarith [sNN ‖∑ i:Fin n,T' i (Wc (b (Wa (w i))))‖]
 have h595:‖∑ i:Fin n,T' i (Wc (a (Wa (w i))))‖ ≤
  ‖a‖*‖∑ i:Fin n,T' i (Wc (Wa (w i)))‖:=by
  nlinarith [nNN (∑ i:Fin n,T' i (Wc (a (Wa (w i))))),mNN (nNN a) (nNN (∑ i:Fin n,T' i (Wc (Wa (w i)))))]
 exact h595.trans (mLL h384 (nNN a))
lemma Q89
 {H1 H2:Type*}
 [NormedAddCommGroup H1] [InnerProductSpace KK H1] [CompleteSpace H1]
 [NormedAddCommGroup H2] [InnerProductSpace KK H2] [CompleteSpace H2]
 (M:VNA H1) (N:VNA H2)
 (q:H2 →L[KK] H2) (hq:q∈N) (q9:ISP q)
 (q':H2 →L[KK] H2) (hq':q'∈N.commutant) (k8:ISP q')
 (W:H1 →ₗᵢ[KK] H2)
 (hWW:W.toContinuousLinearMap.comp (ContinuousLinearMap.adjoint W.toContinuousLinearMap)=q*q')
 (w2:Submodule.topologicalClosure (Submodule.span KK {v:H2 | ∃ T'∈N.commutant,∃ w:H2,v=T' (q' w)})=⊤)
 (j5:∀ S'∈N.commutant,((ContinuousLinearMap.adjoint W.toContinuousLinearMap).comp S').comp
  W.toContinuousLinearMap∈M.commutant) :
 ∃ a:M.toStarSubalgebra →⋆ₙₐ[KK] N.toStarSubalgebra,∀ (A:M.toStarSubalgebra) (T':H2 →L[KK] H2),T'∈N.commutant->∀ w:H2,((a A:N.toStarSubalgebra):H2 →L[KK] H2) (T' (q' w))=T' (W.toContinuousLinearMap ((A:H1 →L[KK] H1) ((ContinuousLinearMap.adjoint W.toContinuousLinearMap) w))):=by
 set Wc:H1 →L[KK] H2:=W.toContinuousLinearMap;set Wa:H2 →L[KK] H1:=ContinuousLinearMap.adjoint Wc
 have h166:Wa.comp Wc=1:=by
  ext x;apply ext_inner_left KK;intro y;rw[ContinuousLinearMap.comp_apply,cAR,cOA];exact W.inner_map_map y x
 have w4:q*q'=q'*q:=(vNC.mp hq') q hq
 have hqW:q.comp Wc=Wc:=by
  ext x
  have h1:(q*q') (Wc x)=Wc x:=by
   have:(Wc.comp Wa) (Wc x)=Wc ((Wa.comp Wc) x):=rfl;rw[<- hWW,this,h166,cOA]
  have h2:q ((q*q') (Wc x))=(q*q') (Wc x):=by
   have:q*(q*q')=q*q':=by rw[<- mAs,q9.1.eq]
   exact cAg (fun F:H2 →L[KK] H2=>F (Wc x)) this
  simpa[h1] using h2
 have h295:q'.comp Wc=Wc:=by
  ext x
  have h1:(q'*q) (Wc x)=Wc x:=by
   rw[<- w4,<- hWW];have:(Wc.comp Wa) (Wc x)=Wc ((Wa.comp Wc) x):=rfl;rw[this,h166,cOA]
  have h2:q' ((q'*q) (Wc x))=(q'*q) (Wc x):=by
   have:q'*(q'*q)=q'*q:=by rw[<- mAs,k8.1.eq]
   exact cAg (fun F:H2 →L[KK] H2=>F (Wc x)) this
  simpa[h1] using h2
 have h894:Wa.comp q=Wa:=by
  ext v;apply ext_inner_left KK;intro x;rw[ContinuousLinearMap.comp_apply,cAR,cAR,<- cAL,<- cSA,q9.2.star_eq];exact cAg (⟪·,v⟫_KK) (cAg (fun F:H1 →L[KK] H2=>F x) hqW)
 set D:Submodule KK H2:=Submodule.span KK {v:H2 | ∃ T'∈N.commutant,∃ w:H2,v=T' (q' w)}
 have e4:Dense (D:Set H2):=by
  rw[dense_iff_closure_eq];have h:=cAg (fun S:Submodule KK H2=>(S:Set H2)) w2;simpa[D] using h
 have k5:∀ v:D,∃ (n:ℕ) (T':Fin n->H2 →L[KK] H2) (_:∀ i,T' i∈N.commutant) (w:Fin n->H2),(v:H2)=∑ i:Fin n,T' i (q' (w i)):=by
  intro ⟨v,hv⟩;refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  . rintro _ ⟨T',hT',w,rfl⟩
    exact ⟨1,fun _=>T',fun _=>hT',fun _=>w,by simp⟩
  . exact ⟨0,Fin.elim0,fun i=>i.elim0,Fin.elim0,by simp⟩
  . rintro x y _ _ ⟨n₁,T₁,hT₁,w₁,hx⟩ ⟨n₂,T₂,hT2,w₂,hy⟩
    refine ⟨n₁+n₂,Fin.append T₁ T₂,fun i=>?_,Fin.append w₁ w₂,?_⟩
    . refine Fin.addCases (fun i1=>?_) (fun i2=>?_) i
      . simpa[Fin.append_left] using hT₁ i1
      . simpa[Fin.append_right] using hT2 i2
    . change x+y=_
      change x=_ at hx;change y=_ at hy;rw[hx,hy,Fin.sum_univ_add];congr 1 <;> refine fSC rfl fun i _=>?_ <;>
       simp[Fin.append_left,Fin.append_right]
  . rintro c x _ ⟨n,T₁,hT₁,w₁,hx⟩
    refine ⟨n,fun i=>c•T₁ i,fun i=>N.commutant.toStarSubalgebra.smul_mem (hT₁ i) c,w₁,?_⟩;change c•x=_;change x=_ at hx;rw[hx,Finset.smul_sum];rfl
 have j2:∀ (A:M.toStarSubalgebra)
  {n₁ n₂:ℕ} {T₁:Fin n₁->H2 →L[KK] H2} {T₂:Fin n₂->H2 →L[KK] H2}
  (hT₁:∀ i,T₁ i∈N.commutant) (hT2:∀ i,T₂ i∈N.commutant)
  {w₁:Fin n₁->H2} {w₂:Fin n₂->H2},
  (∑ i,T₁ i (q' (w₁ i)))=(∑ j,T₂ j (q' (w₂ j))) →
  (∑ i,T₁ i (Wc ((A:H1 →L[KK] H1) (Wa (w₁ i)))))=(∑ j,T₂ j (Wc ((A:H1 →L[KK] H1) (Wa (w₂ j))))):=by
  intro A n₁ n₂ T₁ T₂ hT₁ hT2 w₁ w₂ heq
  have g5:∑ k:Fin (n₁+n₂),(Fin.append T₁ (fun j=>-T₂ j) k) (q' (Fin.append w₁ w₂ k))=0:=by
   rw[Fin.sum_univ_add];have h1:(∑ i:Fin n₁,Fin.append T₁ (fun j=>-T₂ j) (Fin.castAdd n₂ i) (q' (Fin.append w₁ w₂ (Fin.castAdd n₂ i))))=∑ i,T₁ i (q' (w₁ i)):=fSC rfl fun i _=>by simp[Fin.append_left]
   have h2:(∑ j:Fin n₂,Fin.append T₁ (fun j=>-T₂ j) (Fin.natAdd n₁ j) (q' (Fin.append w₁ w₂ (Fin.natAdd n₁ j))))=-(∑ j,T₂ j (q' (w₂ j))):=by
    rw[<- Finset.sum_neg_distrib];exact fSC rfl fun j _=>by simp[Fin.append_right]
   rw[h1,h2,heq,add_neg_cancel]
  have h191:∀ k:Fin (n₁+n₂),Fin.append T₁ (fun j=>-T₂ j) k∈N.commutant:=fun k=>by
   refine Fin.addCases (fun i=>?_) (fun j=>?_) k
   . rw[Fin.append_left];exact hT₁ i
   . rw[Fin.append_right];exact N.commutant.neg_mem (hT2 j)
  have hbd:=Q26 M N q hq q9 q' W hWW j5 A (n₁+n₂) (Fin.append T₁ (fun j=>-T₂ j)) h191 (Fin.append w₁ w₂);rw[g5,nS0,mZr] at hbd;have h29:∑ k:Fin (n₁+n₂),(Fin.append T₁ (fun j=>-T₂ j) k) (Wc ((A:H1 →L[KK] H1) (Wa (Fin.append w₁ w₂ k))))=0:=norm_le_zero_iff.mp hbd;rw[Fin.sum_univ_add] at h29;have h1:(∑ i:Fin n₁,Fin.append T₁ (fun j=>-T₂ j) (Fin.castAdd n₂ i) (Wc ((A:H1 →L[KK] H1) (Wa (Fin.append w₁ w₂ (Fin.castAdd n₂ i))))))=∑ i,T₁ i (Wc ((A:H1 →L[KK] H1) (Wa (w₁ i)))):=fSC rfl fun i _=>by simp[Fin.append_left]
  have h2:(∑ j:Fin n₂,Fin.append T₁ (fun j=>-T₂ j) (Fin.natAdd n₁ j) (Wc ((A:H1 →L[KK] H1) (Wa (Fin.append w₁ w₂ (Fin.natAdd n₁ j))))))=-(∑ j,T₂ j (Wc ((A:H1 →L[KK] H1) (Wa (w₂ j))))):=by
   rw[<- Finset.sum_neg_distrib];exact fSC rfl fun j _=>by simp[Fin.append_right]
  rw[h1,h2] at h29;exact sub_eq_zero.mp (by rwa[sAN])
 let liftOnD:M.toStarSubalgebra->(D →L[KK] H2):=fun A =>
  LinearMap.mkContinuous
   { toFun:=fun v =>
       let n:=(k5 v).choose;let T':=(k5 v).choose_spec.choose;let w:=(k5 v).choose_spec.choose_spec.choose_spec.choose
       ∑ i:Fin n,T' i (Wc ((A:H1 →L[KK] H1) (Wa (w i))))
     map_add':=fun v₁ v₂=>by
       obtain ⟨n₁,T₁,hT₁,w₁,hv₁⟩:=k5 v₁;obtain ⟨n₂,T₂,hT2,w₂,hv2⟩:=k5 v₂;have h1:=j2 A (k5 v₁).choose_spec.choose_spec.choose hT₁ ((k5 v₁).choose_spec.choose_spec.choose_spec.choose_spec.symm.trans hv₁);have h2:=j2 A (k5 v₂).choose_spec.choose_spec.choose hT2 ((k5 v₂).choose_spec.choose_spec.choose_spec.choose_spec.symm.trans hv2)
       have d2:(v₁+v₂:H2)=∑ k:Fin (n₁+n₂),Fin.append T₁ T₂ k (q' (Fin.append w₁ w₂ k)):=by
         simp only[Submodule.coe_add,hv₁,hv2,Fin.sum_univ_add];congr 1 <;> refine fSC rfl fun i _=>?_ <;>
           simp[Fin.append_left,Fin.append_right]
       have h191:∀ k:Fin (n₁+n₂),Fin.append T₁ T₂ k∈N.commutant:=fun k=>by
         refine Fin.addCases (fun i=>?_) (fun j=>?_) k
         . simpa[Fin.append_left] using hT₁ i
         . simpa[Fin.append_right] using hT2 j
       have h3:=j2 A (k5 (v₁+v₂)).choose_spec.choose_spec.choose h191 ((k5 (v₁+v₂)).choose_spec.choose_spec.choose_spec.choose_spec.symm.trans d2);rw[h3,h1,h2,Fin.sum_univ_add];congr 1 <;> refine fSC rfl fun i _=>?_ <;>
         simp[Fin.append_left,Fin.append_right]
     map_smul':=fun c v=>by
       obtain ⟨n₁,T₁,hT₁,w₁,hv₁⟩:=k5 v;have h1:=j2 A (k5 v).choose_spec.choose_spec.choose hT₁ ((k5 v).choose_spec.choose_spec.choose_spec.choose_spec.symm.trans hv₁)
       have h382:(c•v:H2)=∑ i:Fin n₁,(c•T₁ i) (q' (w₁ i)):=by
         simp only[SetLike.val_smul,hv₁,Finset.smul_sum];rfl
       have h2:=j2 A (k5 (c•v)).choose_spec.choose_spec.choose (fun i=>N.commutant.toStarSubalgebra.smul_mem (hT₁ i) c) ((k5 (c•v)).choose_spec.choose_spec.choose_spec.choose_spec.symm.trans h382);simp only[rIA2]
       rw[h2,h1,Finset.smul_sum];rfl }
   ‖(A:H1 →L[KK] H1)‖
   (fun v=>by
    simp only[lCM,aCM];have hbd:=Q26 M N q hq q9 q' W hWW j5 A (k5 v).choose (k5 v).choose_spec.choose (k5 v).choose_spec.choose_spec.choose (k5 v).choose_spec.choose_spec.choose_spec.choose
    rwa[<- (k5 v).choose_spec.choose_spec.choose_spec.choose_spec] at hbd)
 have h17:∀ (A:M.toStarSubalgebra) (T':H2 →L[KK] H2) (hT':T'∈N.commutant) (w:H2),liftOnD A ⟨T' (q' w),sSS ⟨T',hT',w,rfl⟩⟩=T' (Wc ((A:H1 →L[KK] H1) (Wa w))):=by
  intro A T' hT' w;set v:D:=⟨T' (q' w),sSS ⟨T',hT',w,rfl⟩⟩;have h1:=j2 A (k5 v).choose_spec.choose_spec.choose (fun _:Fin 1=>hT') (w₂:=fun _:Fin 1=>w) ((k5 v).choose_spec.choose_spec.choose_spec.choose_spec.symm.trans (by simp[v]));simpa[liftOnD] using h1
 have h26:DenseRange D.subtypeL:=by
  change Dense (range (Subtype.val:D->H2));simpa[sRC] using e4
 have h546:IsUniformInducing D.subtypeL:=isUniformInducing_iff_uniformSpace.mpr rfl;let liftOp:M.toStarSubalgebra->(H2 →L[KK] H2):=fun A=>(liftOnD A).extend D.subtypeL
 have q6:∀ (A:M.toStarSubalgebra) (T':H2 →L[KK] H2) (hT':T'∈N.commutant) (w:H2),liftOp A (T' (q' w))=T' (Wc ((A:H1 →L[KK] H1) (Wa w))):=by
  intro A T' hT' w;have h:=ContinuousLinearMap.extend_eq (liftOnD A) h26 h546
   ⟨T' (q' w),sSS ⟨T',hT',w,rfl⟩⟩
  simpa[liftOp,h17 A T' hT' w] using h
 have v1:∀ P Q:H2 →L[KK] H2,(∀ T'∈N.commutant,∀ w:H2,P (T' (q' w))=Q (T' (q' w)))->P=Q:=by
  intro P Q h
  have h46:D<=LinearMap.ker (P - Q).toLinearMap:=by
   rw[Submodule.span_le];rintro _ ⟨T',hT',w,rfl⟩;change (P - Q) (T' (q' w))=0;simp[h T' hT' w]
  have hcl:D.topologicalClosure<=LinearMap.ker (P - Q).toLinearMap:=fun w hw=>closure_minimal (fun y hy=>h46 hy) (P - Q).isClosed_ker hw;rw[w2,top_le_iff] at hcl;ext w;have:w∈LinearMap.ker (P - Q).toLinearMap:=hcl ▸ Submodule.mem_top;simpa[LinearMap.mem_ker,sub_eq_zero] using this
 have g8:∀ A:M.toStarSubalgebra,liftOp A∈N:=by
  intro A;rw[<- sLM,<- N.centralizer_centralizer];intro S' hS'
  have h533:S'∈N.commutant:=by
   rw[<- sLM,VonNeumannAlgebra.coe_commutant];exact hS'
  refine v1 (S'*liftOp A) (liftOp A*S') fun T' hT' w=>?_
  simp only[cMA];rw[q6 A T' hT' w];have h2:=q6 A (S'*T') (N.commutant.mul_mem h533 hT') w;simpa[cMA] using h2.symm
 have h151:∀ A B:M.toStarSubalgebra,liftOp (A+B)=liftOp A+liftOp B:=by
  intro A B
  refine v1 _ _ fun T' hT' w=>?_
  rw[cAd2,q6 (A+B) T' hT' w,q6 A T' hT' w,q6 B T' hT' w];change T' (Wc ((A.1+B.1) (Wa w)))=_;rw[cAd2,map_add,map_add]
 have e6:∀ (c:KK) (A:M.toStarSubalgebra),liftOp (c•A)=c•liftOp A:=by
  intro c A
  refine v1 _ _ fun T' hT' w=>?_
  rw[cSm,q6 (c•A) T' hT' w,q6 A T' hT' w];change T' (Wc ((c•A.1) (Wa w)))=_;rw[cSm,map_smul,map_smul]
 have h150:∀ A B:M.toStarSubalgebra,liftOp (A*B)=liftOp A*liftOp B:=by
  intro A B
  refine v1 _ _ fun T' hT' w=>?_
  rw[cMA,q6 (A*B) T' hT' w,q6 B T' hT' w];have u6:liftOp A*T'=T'*liftOp A:=(vNC.mp hT') (liftOp A) (g8 A);have h661:(liftOp A) (T' (Wc ((B:H1 →L[KK] H1) (Wa w))))=T' ((liftOp A) (Wc ((B:H1 →L[KK] H1) (Wa w)))):=cAg (fun F:H2 →L[KK] H2=>F _) u6;rw[h661];congr 1;set x:=(B:H1 →L[KK] H1) (Wa w)
  have hWx:Wc x=(1:H2 →L[KK] H2) (q' (Wc x)):=by
   rw[cOA];exact (cAg (fun F:H1 →L[KK] H2=>F x) h295).symm
  rw[hWx,q6 A 1 N.commutant.one_mem (Wc x),cOA];have h895:Wa (Wc x)=x:=cAg (fun F:H1 →L[KK] H1=>F x) h166;rw[h895];rfl
 have h92:∀ A:M.toStarSubalgebra,liftOp (star A)=star (liftOp A):=by
  intro A;rw[cSA,cEA]
  have h434:∀ u∈D,∀ v∈D,⟪liftOp (star A) u,v⟫_KK=⟪u,liftOp A v⟫_KK:=by
   intro u hu v hv;refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
   . rintro _ ⟨T₁,hT₁,w₁,rfl⟩
     refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
     . rintro _ ⟨T₂,hT2,w₂,rfl⟩
       rw[q6 (star A) T₁ hT₁ w₁,q6 A T₂ hT2 w₂];change ⟪T₁ (Wc ((star A.1) (Wa w₁))),T₂ (q' w₂)⟫_KK=⟪T₁ (q' w₁),T₂ (Wc (A.1 (Wa w₂)))⟫_KK
       have h781:⟪T₁ (Wc ((star A.1) (Wa w₁))),T₂ (q' w₂)⟫_KK=⟪(star A.1) (Wa w₁),((Wa.comp (star T₁*T₂)).comp Wc) (Wa w₂)⟫_KK:=by
        have h1:((Wa.comp (star T₁*T₂)).comp Wc) (Wa w₂)=Wa ((star T₁) (T₂ (q (q' w₂)))):=by
         simp only[ContinuousLinearMap.comp_apply,cMA];rw[show Wc (Wa w₂)=q (q' w₂) from cAg (fun F:H2 →L[KK] H2=>F w₂) hWW]
        have h2:Wa ((star T₁) (T₂ (q (q' w₂))))=Wa ((star T₁) (T₂ (q' w₂))):=by
         have h190:T₂*q=q*T₂:=((vNC.mp hT2) q hq).symm;have h189:star T₁*q=q*star T₁:=((vNC.mp (N.commutant.star_mem' hT₁)) q hq).symm
         have hA1:(star T₁) (T₂ (q (q' w₂)))=q ((star T₁) (T₂ (q' w₂))):=by
          have:(star T₁*T₂)*q=q*(star T₁*T₂):=by
           rw[mAs,h190,<- mAs,h189,mAs]
          exact cAg (fun F:H2 →L[KK] H2=>F (q' w₂)) this
         rw[hA1];exact cAg (fun F:H2 →L[KK] H1=>F ((star T₁) (T₂ (q' w₂)))) h894
        rw[h1,h2];rw[cAR,cSA (A:=T₁),cAR]
       have h624:⟪T₁ (q' w₁),T₂ (Wc (A.1 (Wa w₂)))⟫_KK=⟪Wa w₁,((Wa.comp (star T₁*T₂)).comp Wc) (A.1 (Wa w₂))⟫_KK:=by
        have h2:⟪T₁ (q' w₁),T₂ (Wc (A.1 (Wa w₂)))⟫_KK=⟪q (T₁ (q' w₁)),T₂ (Wc (A.1 (Wa w₂)))⟫_KK:=by
         have h855:q*T₂=T₂*q:=(vNC.mp hT2) q hq
         have h164:q (T₂ (Wc (A.1 (Wa w₂))))=T₂ (Wc (A.1 (Wa w₂))):=by
          have h3:(q*T₂) (Wc (A.1 (Wa w₂)))=(T₂*q) (Wc (A.1 (Wa w₂))):=cAg (fun F:H2 →L[KK] H2=>F _) h855;simp only[cMA] at h3;rw[h3,show q (Wc (A.1 (Wa w₂)))=Wc (A.1 (Wa w₂)) from
           cAg (fun F:H1 →L[KK] H2=>F (A.1 (Wa w₂))) hqW]
         calc ⟪T₁ (q' w₁),T₂ (Wc (A.1 (Wa w₂)))⟫_KK
             = ⟪T₁ (q' w₁),q (T₂ (Wc (A.1 (Wa w₂))))⟫_KK:=by rw[h164]
           _=⟪q (T₁ (q' w₁)),T₂ (Wc (A.1 (Wa w₂)))⟫_KK:=by
               rw[<- cAL,<- cSA,q9.2.star_eq]
        rw[h2]
        have h3:q (T₁ (q' w₁))=T₁ (Wc (Wa w₁)):=by
         have h190:q*T₁=T₁*q:=(vNC.mp hT₁) q hq
         calc q (T₁ (q' w₁))=T₁ (q (q' w₁)):=cAg (fun F:H2 →L[KK] H2=>F (q' w₁)) h190
           _=T₁ (Wc (Wa w₁)):=by
               rw[show q (q' w₁)=Wc (Wa w₁) from (cAg (fun F:H2 →L[KK] H2=>F w₁) hWW).symm]
        rw[h3];simp only[ContinuousLinearMap.comp_apply,cMA,cSA];rw[cAR,cAR]
       rw[h781,h624];have hSij:(Wa.comp (star T₁*T₂)).comp Wc∈M.commutant:=j5 (star T₁*T₂) (N.commutant.mul_mem (N.commutant.star_mem' hT₁) hT2);rw[cSA,cAL];congr 1;exact cAg (fun F:H1 →L[KK] H1=>F (Wa w₂)) ((vNC.mp hSij) A.1 A.2)
     . simp
     . intro x y _ _ hx hy;rw[iAR,map_add,iAR,hx,hy]
     . intro c x _ hx;rw[iSR,map_smul,iSR,hx]
   . simp
   . intro x y _ _ hx hy;rw[map_add,iSA,iSA,hx,hy]
   . intro c x _ hx;rw[map_smul,iSL,iSL,hx]
  have h14:∀ {f g:H2->KK},Continuous f->Continuous g → (∀ u∈D,f u=g u)->∀ u:H2,f u=g u:=by
   intro f g hf hg heq u;have h713:closure (D:Set H2)⊆{w:H2 | f w=g w}:=closure_minimal (fun w hw=>heq w hw) (isClosed_eq hf hg);rw[e4.closure_eq] at h713;exact h713 (mUv u)
  intro x y;refine h14 (Continuous.inner (liftOp (star A)).continuous continuous_const) (Continuous.inner continuous_id continuous_const) (fun u hu=>?_) x;exact h14 (Continuous.inner continuous_const continuous_id) (Continuous.inner continuous_const (liftOp A).continuous) (fun v hv=>h434 u hu v hv) y
 refine ⟨{
  toFun:=fun A=>⟨liftOp A,g8 A⟩
  map_smul':=fun c A=>sEt (e6 c A)
  map_zero':=sEt (by have:=e6 0 0;simpa using this)
  map_add':=fun A B=>sEt (h151 A B)
  map_mul':=fun A B=>sEt (h150 A B)
  map_star':=fun A=>sEt (h92 A) },
  fun A T' hT' w=>q6 A T' hT' w⟩
lemma Q31 {H:Type*} [NormedAddCommGroup H]
 [InnerProductSpace KK H] [CompleteSpace H]
 {M:VNA H} {ι:Type*}
 {p:ι->M.toStarSubalgebra} {s:M.toStarSubalgebra}
 (q1:∀ i,ISP (p i:H →L[KK] H))
 (m4:∀ i j,i≠j->p i*p j=0)
 (s8:∀ x:H,HasSum (fun i=>(p i:H →L[KK] H) x) ((s:H →L[KK] H) x))
 (F:Finset ι) :
 ISP ((s - ∑ i∈F,p i:M.toStarSubalgebra):H →L[KK] H):=by
 have hsp:∀ i,(s:H →L[KK] H)*(p i:H →L[KK] H)=(p i:H →L[KK] H):=by
  intro i;ext x;have h2:=s8 ((p i:H →L[KK] H) x)
  have h3:HasSum (fun j:ι=>(p j:H →L[KK] H) ((p i:H →L[KK] H) x)) ((p i:H →L[KK] H) ((p i:H →L[KK] H) x)):=hasSum_single i fun j hji =>
   cAg (fun F:H →L[KK] H=>F x) (cAg Subtype.val (m4 j i hji))
  rw[cMA,h2.unique h3];exact cAg (fun F:H →L[KK] H=>F x) (q1 i).1.eq
 have h557:IsSelfAdjoint (s:H →L[KK] H):=by
  rw[IsSelfAdjoint,cSA]
  symm;rw[cEA]
  intro x y;have hA:HasSum (fun i=>⟪y,(p i:H →L[KK] H) x⟫_KK) ⟪y,(s:H →L[KK] H) x⟫_KK:=(innerSL KK y).hasSum (s8 x);have hC:HasSum (fun i=>starRingEnd KK ⟪x,(p i:H →L[KK] H) y⟫_KK) (starRingEnd KK ⟪x,(s:H →L[KK] H) y⟫_KK):=Complex.conjCLE.toContinuousLinearMap.hasSum ((innerSL KK x).hasSum (s8 y))
  have h102:∀ i,⟪y,(p i:H →L[KK] H) x⟫_KK=starRingEnd KK ⟪x,(p i:H →L[KK] H) y⟫_KK:=by
   intro i;rw[iSY,<- cAR,<- cSA,(q1 i).2.star_eq]
  simp_rw[h102] at hA;simpa[iSY] using cAg (starRingEnd KK) (hA.unique hC)
 have h471:(s:H →L[KK] H)*(s:H →L[KK] H)=(s:H →L[KK] H):=by
  ext x;have h1:=(s:H →L[KK] H).hasSum (s8 x);have h2:∀ i,(s:H →L[KK] H) ((p i:H →L[KK] H) x)=(p i:H →L[KK] H) x:=fun i=>cAg (fun F:H →L[KK] H=>F x) (hsp i);simp_rw[h2] at h1;exact h1.unique (s8 x)
 have h543:(∑ i∈F,(p i:H →L[KK] H))*(∑ i∈F,(p i:H →L[KK] H))=∑ i∈F,(p i:H →L[KK] H):=by
  simp only[fSM,fMS]
  refine fSC rfl fun i hi=>?_
  rw[fSS i]
  . exact (q1 i).1.eq
  . intro j _ hji;exact cAg Subtype.val (m4 j i hji)
  . intro hi';exact absurd hi hi'
 have h574:star (∑ i∈F,(p i:H →L[KK] H))=∑ i∈F,(p i:H →L[KK] H):=by
  rw[star_sum];exact fSC rfl fun i _=>(q1 i).2.star_eq
 have hsF:(s:H →L[KK] H)*(∑ i∈F,(p i:H →L[KK] H))=∑ i∈F,(p i:H →L[KK] H):=by
  rw[fMS];exact fSC rfl fun i _=>hsp i
 have hFs:(∑ i∈F,(p i:H →L[KK] H))*(s:H →L[KK] H)=∑ i∈F,(p i:H →L[KK] H):=by
  have:=cAg star hsF;simpa only [sMl,h557.star_eq,h574] using this
 have p9:((s - ∑ i∈F,p i:M.toStarSubalgebra):H →L[KK] H)=(s:H →L[KK] H) - ∑ i∈F,(p i:H →L[KK] H):=by
  simp[Subalgebra.coe_sub,AddSubmonoidClass.coe_finset_sum]
 rw[p9];refine ⟨?_,?_⟩
 . change ((s:H →L[KK] H) - ∑ i∈F,(p i:H →L[KK] H))*((s:H →L[KK] H) - ∑ i∈F,(p i:H →L[KK] H))=(s:H →L[KK] H) - ∑ i∈F,(p i:H →L[KK] H)
   rw[sub_mul,mul_sub,mul_sub,h471,hsF,hFs,h543];abel
 . change star ((s:H →L[KK] H) - ∑ i∈F,(p i:H →L[KK] H))=(s:H →L[KK] H) - ∑ i∈F,(p i:H →L[KK] H)
   rw[star_sub,h557.star_eq,h574]
lemma T9
 {H1 H2:Type*}
 [NormedAddCommGroup H1] [InnerProductSpace KK H1] [CompleteSpace H1]
 [NormedAddCommGroup H2] [InnerProductSpace KK H2] [CompleteSpace H2]
 (M:VNA H1) (N:VNA H2)
 (q:H2 →L[KK] H2) (hq:q∈N) (q9:ISP q)
 (q':H2 →L[KK] H2) (hq':q'∈N.commutant) (k8:ISP q')
 (W:H1 →ₗᵢ[KK] H2)
 (hWW:W.toContinuousLinearMap.comp (ContinuousLinearMap.adjoint W.toContinuousLinearMap)=q*q')
 (h226:Submodule.topologicalClosure (Submodule.span KK {v:H2 | ∃ T∈N,∃ w:H2,v=T (q w)})=⊤)
 (w2:Submodule.topologicalClosure (Submodule.span KK {v:H2 | ∃ T'∈N.commutant,∃ w:H2,v=T' (q' w)})=⊤)
 (h274:∀ T∈N,((ContinuousLinearMap.adjoint W.toContinuousLinearMap).comp (q*T*q)).comp
  W.toContinuousLinearMap∈M)
 (j5:∀ S'∈N.commutant,((ContinuousLinearMap.adjoint W.toContinuousLinearMap).comp S').comp
  W.toContinuousLinearMap∈M.commutant) :
 IsFullCorner M N:=by
 set Wc:H1 →L[KK] H2:=W.toContinuousLinearMap;set Wa:H2 →L[KK] H1:=ContinuousLinearMap.adjoint Wc
 have h166:Wa.comp Wc=1:=by
  ext x;apply ext_inner_left KK;intro y;rw[ContinuousLinearMap.comp_apply,cAR,cOA];exact W.inner_map_map y x
 have w4:q*q'=q'*q:=(vNC.mp hq') q hq
 have h295:q'.comp Wc=Wc:=by
  ext x
  have h1:(q'*q) (Wc x)=Wc x:=by
   rw[<- w4,<- hWW];have:(Wc.comp Wa) (Wc x)=Wc ((Wa.comp Wc) x):=rfl;rw[this,h166,cOA]
  have h2:q' ((q'*q) (Wc x))=(q'*q) (Wc x):=by
   have:q'*(q'*q)=q'*q:=by rw[<- mAs,k8.1.eq]
   exact cAg (fun F:H2 →L[KK] H2=>F (Wc x)) this
  simpa[h1] using h2
 have h147:∀ z∈N,(∀ y∈N,z*y=y*z)->z*q=0->z=0:=by
  intro z hzN h67 hzq;have h46:Submodule.span KK {v:H2 | ∃ T∈N,∃ w:H2,v=T (q w)} ≤
   LinearMap.ker z.toLinearMap:=by
   rw[Submodule.span_le];rintro _ ⟨T,hTN,w,rfl⟩;change z (T (q w))=0;have h1:z (T (q w))=T (z (q w)):=cAg (fun F:H2 →L[KK] H2=>F (q w)) (h67 T hTN);have h2:z (q w)=0:=cAg (fun F:H2 →L[KK] H2=>F w) hzq;rw[h1,h2,map_zero]
  have hcl:(Submodule.span KK {v:H2 | ∃ T∈N,∃ w:H2,v=T (q w)}).topologicalClosure ≤
   LinearMap.ker z.toLinearMap :=
   fun w hw=>closure_minimal (fun y hy=>h46 hy) z.isClosed_ker hw
  rw[h226,top_le_iff] at hcl;ext w;have:w∈LinearMap.ker z.toLinearMap:=hcl ▸ Submodule.mem_top;exact this
 set D:Submodule KK H2:=Submodule.span KK {v:H2 | ∃ T'∈N.commutant,∃ w:H2,v=T' (q' w)}
 have e4:Dense (D:Set H2):=by
  rw[dense_iff_closure_eq];have h:=cAg (fun S:Submodule KK H2=>(S:Set H2)) w2;simpa[D] using h
 have v1:∀ P Q:H2 →L[KK] H2,(∀ T'∈N.commutant,∀ w:H2,P (T' (q' w))=Q (T' (q' w)))->P=Q:=by
  intro P Q h
  have h46:D<=LinearMap.ker (P - Q).toLinearMap:=by
   rw[Submodule.span_le];rintro _ ⟨T',hT',w,rfl⟩;change (P - Q) (T' (q' w))=0;simp[h T' hT' w]
  have hcl:D.topologicalClosure<=LinearMap.ker (P - Q).toLinearMap:=fun w hw=>closure_minimal (fun y hy=>h46 hy) (P - Q).isClosed_ker hw;rw[w2,top_le_iff] at hcl;ext w;have:w∈LinearMap.ker (P - Q).toLinearMap:=hcl ▸ Submodule.mem_top;simpa[LinearMap.mem_ker,sub_eq_zero] using this
 obtain ⟨a,d9⟩:=Q89 M N q hq q9 q' hq' k8 W hWW w2 j5
 have h335:((a 1:N.toStarSubalgebra):H2 →L[KK] H2)=q:=by
  refine v1 _ q fun T' hT' w=>?_
  rw[d9 1 T' hT' w];change T' (Wc (Wa w))=q (T' (q' w));have h1:Wc (Wa w)=q (q' w):=cAg (fun F:H2 →L[KK] H2=>F w) hWW;have h2:T' (q (q' w))=q (T' (q' w)):=(cAg (fun F:H2 →L[KK] H2=>F (q' w)) ((vNC.mp hT') q hq)).symm;rw[h1,h2]
 have h32:∀ A:M.toStarSubalgebra,(Wa.comp ((a A:N.toStarSubalgebra):H2 →L[KK] H2)).comp Wc=A.1:=by
  intro A;ext x;simp only[ContinuousLinearMap.comp_apply]
  have hWx:Wc x=(1:H2 →L[KK] H2) (q' (Wc x)):=by
   rw[cOA];exact (cAg (fun F:H1 →L[KK] H2=>F x) h295).symm
  rw[hWx,d9 A 1 N.commutant.one_mem (Wc x),cOA];have h1:Wa (Wc x)=x:=cAg (fun F:H1 →L[KK] H1=>F x) h166;have h2:Wa (Wc (A.1 x))=A.1 x:=cAg (fun F:H1 →L[KK] H1=>F (A.1 x)) h166;rw[h1,h2]
 have h200:∀ (T:N.toStarSubalgebra) (h294:q*T.1*q=T.1),a ⟨(Wa.comp T.1).comp Wc,by have h:=h274 T.1 T.2;rwa[h294] at h⟩=T:=by
  intro T h294;apply sEt
  refine v1 _ _ fun T' hT' w=>?_
  rw[d9 _ T' hT' w];simp only[ContinuousLinearMap.comp_apply]
  have h1:Wc (Wa (T.1 (Wc (Wa w))))=T.1 (q' w):=by
   rw[show Wc (Wa w)=q (q' w) from cAg (fun F:H2 →L[KK] H2=>F w) hWW]
   have h897:T.1 (q (q' w))=q' (T.1 (q w)):=by
    have u6:T.1*q'=q'*T.1:=(vNC.mp hq') T.1 T.2
    calc T.1 (q (q' w))=T.1 (q' (q w)):=by
          congr 1;exact cAg (fun F:H2 →L[KK] H2=>F w) w4
      _=q' (T.1 (q w)):=cAg (fun F:H2 →L[KK] H2=>F (q w)) u6
   rw[show Wc (Wa (T.1 (q (q' w))))=q (q' (T.1 (q (q' w)))) from
    cAg (fun F:H2 →L[KK] H2=>F _) hWW,h897]
   have h856:q' (q' (T.1 (q w)))=q' (T.1 (q w)):=cAg (fun F:H2 →L[KK] H2=>F (T.1 (q w))) k8.1.eq;rw[h856];have h189:q'*T.1=T.1*q':=((vNC.mp hq') T.1 T.2).symm
   calc q (q' (T.1 (q w)))=q' (q (T.1 (q w))) :=
         cAg (fun F:H2 →L[KK] H2=>F (T.1 (q w))) w4
     _=q' (T.1 w):=by congr 1;exact cAg (fun F:H2 →L[KK] H2=>F w) h294
     _=T.1 (q' w):=cAg (fun F:H2 →L[KK] H2=>F w) h189
  rw[h1];exact ((cAg (fun F:H2 →L[KK] H2=>F (q' w)) ((vNC.mp hT') T.1 T.2))).symm
 refine ⟨q,hq,q9,h226,h147,a,sEt h335,?_,?_,?_⟩
 . intro A B hAB
   apply sEt;rw[<- h32 A,<- h32 B,cAg Subtype.val hAB]
 . ext T;constructor
   . rintro ⟨A,rfl⟩
     show q*((a A:N.toStarSubalgebra):H2 →L[KK] H2)*q=((a A:N.toStarSubalgebra):H2 →L[KK] H2)
     have h1:a 1*a A*a 1=a A:=by rw[<- map_mul,<- map_mul,oMl,mOn]
     have h2:=cAg Subtype.val h1;simpa[Subalgebra.coe_mul,h335] using h2
   . intro hT
     exact ⟨_,h200 T hT⟩
 . intro ι p s q1 m4 s8 w
   have h699:∀ v∈D,HasSum (fun i=>((a (p i):N.toStarSubalgebra):H2 →L[KK] H2) v) (((a s:N.toStarSubalgebra):H2 →L[KK] H2) v):=by
    intro v hv;refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    . rintro _ ⟨T',hT',u,rfl⟩
      simp_rw[d9 _ T' hT' u];exact (T'.comp Wc).hasSum (s8 (Wa u))
    . simpa using hasSum_zero
    . intro x y _ _ hx hy;simpa[map_add] using hx.add hy
    . intro c x _ hx;simpa[map_smul] using hx.const_smul c
   have h266:∀ F:Finset ι,‖((a s:N.toStarSubalgebra):H2 →L[KK] H2) - ∑ i∈F,((a (p i):N.toStarSubalgebra):H2 →L[KK] H2)‖<=1:=by
    intro F;set R:M.toStarSubalgebra:=s - ∑ i∈F,p i;have h237:ISP (R:H1 →L[KK] H1):=Q31 q1 m4 s8 F
    have h368:ISP ((a R:N.toStarSubalgebra):H2 →L[KK] H2):=by
     refine ⟨?_,?_⟩
     . change ((a R:N.toStarSubalgebra):H2 →L[KK] H2)*((a R:N.toStarSubalgebra):H2 →L[KK] H2)=((a R:N.toStarSubalgebra):H2 →L[KK] H2)
       have h1:a R*a R=a R:=by rw[<- map_mul];congr 1;exact sEt h237.1.eq
       exact cAg Subtype.val h1
     . change star ((a R:N.toStarSubalgebra):H2 →L[KK] H2)=((a R:N.toStarSubalgebra):H2 →L[KK] H2)
       have h1:star (a R)=a R:=by rw[<- map_star];congr 1;exact sEt h237.2.star_eq
       exact cAg Subtype.val h1
    have h601:((a R:N.toStarSubalgebra):H2 →L[KK] H2)=((a s:N.toStarSubalgebra):H2 →L[KK] H2) - ∑ i∈F,((a (p i):N.toStarSubalgebra):H2 →L[KK] H2):=by
     have h1:a R=a s - ∑ i∈F,a (p i):=by rw[map_sub,map_sum]
     simpa[Subalgebra.coe_sub,AddSubmonoidClass.coe_finset_sum] using cAg Subtype.val h1
    rw[<- h601];exact N5 h368
   change Tendsto (fun F:Finset ι=>∑ i∈F,((a (p i):N.toStarSubalgebra):H2 →L[KK] H2) w)
    atTop (𝓝 (((a s:N.toStarSubalgebra):H2 →L[KK] H2) w))
   rw[Metric.tendsto_nhds];intro b hε;rw[Filter.eventually_atTop];obtain ⟨v,hvw,hvD⟩:=Metric.dense_iff.mp e4 w (b / 2) (half_pos hε);rw[mBl] at hvw;have h170:=Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp (h699 v hvD) (b / 2) (half_pos hε));obtain ⟨F₀,hF0⟩:=h170;refine ⟨F₀,fun F hF=>?_⟩;have h1:dist (∑ i∈F,((a (p i):N.toStarSubalgebra):H2 →L[KK] H2) v) (((a s:N.toStarSubalgebra):H2 →L[KK] H2) v) < b / 2:=hF0 F hF;rw[dEN] at h1 hvw ⊢;set remOp:H2 →L[KK] H2:=((a s:N.toStarSubalgebra):H2 →L[KK] H2) - ∑ i∈F,((a (p i):N.toStarSubalgebra):H2 →L[KK] H2)
   have h618:(∑ i∈F,((a (p i):N.toStarSubalgebra):H2 →L[KK] H2) w) - ((a s:N.toStarSubalgebra):H2 →L[KK] H2) w=-remOp (w - v)+((∑ i∈F,((a (p i):N.toStarSubalgebra):H2 →L[KK] H2) v) - ((a s:N.toStarSubalgebra):H2 →L[KK] H2) v):=by
    simp only[remOp,cSb,ContinuousLinearMap.coe_sum',Finset.sum_apply,map_sub];abel
   rw[h618]
   calc ‖-remOp (w - v)+((∑ i∈F,((a (p i):N.toStarSubalgebra):H2 →L[KK] H2) v) -
           ((a s:N.toStarSubalgebra):H2 →L[KK] H2) v)‖
       <= ‖-remOp (w - v)‖+‖(∑ i∈F,((a (p i):N.toStarSubalgebra):H2 →L[KK] H2) v) - ((a s:N.toStarSubalgebra):H2 →L[KK] H2) v‖:=nAL _ _
     _=‖remOp (w - v)‖+‖(∑ i∈F,((a (p i):N.toStarSubalgebra):H2 →L[KK] H2) v) - ((a s:N.toStarSubalgebra):H2 →L[KK] H2) v‖:=by rw[nNg]
     _<=1*‖w - v‖+‖(∑ i∈F,((a (p i):N.toStarSubalgebra):H2 →L[KK] H2) v) - ((a s:N.toStarSubalgebra):H2 →L[KK] H2) v‖:=by
         gcongr
         exact (remOp.le_opNorm _).trans (mLR (h266 F) (nNN _))
     _=‖v - w‖+‖(∑ i∈F,((a (p i):N.toStarSubalgebra):H2 →L[KK] H2) v) - ((a s:N.toStarSubalgebra):H2 →L[KK] H2) v‖:=by rw[oMl,nSN]
     _ < b / 2+b / 2:=add_lt_add hvw h1
     _=b:=add_halves b
end StageOA
section Stage3b
variable {d:ℕ} {O:Type}
 [TopologicalSpace O] [T2Space O] [SecondCountableTopology O]
 [MeasurableSpace O] [BorelSpace O]
 [AddAction (Rd d) O] [ContinuousVAdd (Rd d) O]
 (l:Measure O) [IsProbabilityMeasure l]
 (I:Set O) (r:RR)
def Q1 (d:ℕ) {O:Type} [AddAction (Rd d) O] (I:Set O) (o:TG d I):I:=⟨o.1.1+ᵥo.1.2.1,o.2⟩
lemma Y4:MBl (Q1 d I):=Measurable.subtype_mk <| cVA.measurable.comp ((mFs.comp mSb).prodMk (mSb.comp (mSn.comp mSb)))
def K4 (d:ℕ) {O:Type} [AddAction (Rd d) O] (I:Set O):Set (TG d I) :=
 {o:TG d I | o.1.1=0}
lemma P0:MSt (K4 d I):=mEF (mFs.comp mSb) mCs
lemma L8 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)):gM d l I r (K4 d I)=tM d l I r univ:=by
 have hsub:∀ o∈K4 d I,o.1.2∈Q2 d I r 0 ∧
  o.1.1=Q3 d I r hr xi0 0 o.1.2:=by
  intro o hγ;have h0:=F5 I r hr xi0 hF (q:=0) (t:=0) (ξ:=o.1.2) (by simpa using o.1.2.2) (by simp[hr]);exact ⟨h0.1,by rw[hγ,h0.2.1]⟩
 rw[J9 l I r hd hr xi0 hmp h6 hF 0 (P0 I) hsub];congr 1;ext a;simp only[mSO,mUv,iff_true];have h0:=F5 I r hr xi0 hF (q:=0) (t:=0) (ξ:=a) (by simpa using a.2) (by simp[hr]);exact ⟨h0.1,by simp[K4,h0.2.1]⟩
def F9 (d:ℕ) {O:Type} [MeasurableSpace O]
 [AddAction (Rd d) O] (l:Measure O) (I:Set O) (r:RR):RR :=
 (Real.sqrt (tM d l I r univ).toReal)⁻¹
lemma Q22 (hr:0 < r) (hmp:Hmp d l) (h8:∀ a:O,∃ t:Rd d,t+ᵥa∈I) (hF:IOE (fB d I r)):0 < F9 d l I r:=by
 have u3:=R6 l I r hr hmp h8 hF;have hlt:=J8 l I r hr hF;exact inv_pos.mpr (Real.sqrt_pos.mpr (eTP u3.ne' hlt.ne))
def X8 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)):GH d l I r:=((F9 d l I r:KK))•indicatorConstLp 2 (P0 I)
 (by rw[L8 l I r hd hr xi0 hmp h6 hF]
     exact (J8 l I r hr hF).ne) (1:KK)
lemma J3 {a:Type*} [MeasurableSpace a] {c:Measure a} (b:Lp KK 2 c):‖b‖^2=∫ x,‖(b:a->KK) x‖^2 ∂c:=by
 have h1:((‖b‖^2:RR):KK)=⟪b,b⟫_KK:=by rw[iSK];simp
 rw[iND] at h1
 have h2:(fun x=>⟪(b:a->KK) x,(b:a->KK) x⟫_KK)=fun x=>((‖(b:a->KK) x‖^2:RR):KK):=by
  funext x;rw[iSK];simp
 rw[h2] at h1
 have h3:(∫ x,((‖(b:a->KK) x‖^2:RR):KK) ∂c)=((∫ x,‖(b:a->KK) x‖^2 ∂c:RR):KK):=by
  have:=Complex.ofRealCLM.integral_comp_comm (((lpM b).norm).integrable_sq);simpa[Complex.ofRealCLM_apply] using this
 rw[h3] at h1;exact Complex.ofReal_injective h1
lemma G9 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)):(X8 l I r hd hr xi0 hmp h6 hF:TG d I->KK) =ᵐ[gM d l I r]
 indicator (K4 d I) (fun _=>(F9 d l I r:KK)):=by
 simp only[X8]
 filter_upwards[lpS ((F9 d l I r:KK)) (indicatorConstLp 2 (P0 (d:=d) I)
  (by rw[L8 l I r hd hr xi0 hmp h6 hF];exact (J8 l I r hr hF).ne) (1:KK)),
  indicatorConstLp_coeFn (μ:=gM d l I r) (p:=2) (hs:=P0 (d:=d) I) (hμs:=by rw[L8 l I r hd hr xi0 hmp h6 hF];exact (J8 l I r hr hF).ne) (c:=(1:KK))] with o h1 h2
 simp only[pSA,sEM] at h1;rw[h1,h2]
 by_cases hγ:o∈K4 d I <;> simp[hγ]
lemma Q52 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (h8:∀ a:O,∃ t:Rd d,t+ᵥa∈I) (hF:IOE (fB d I r)):⟪X8 l I r hd hr xi0 hmp h6 hF,X8 l I r hd hr xi0 hmp h6 hF⟫_KK=1:=by
 have u3:=R6 l I r hr hmp h8 hF;have hlt:=J8 l I r hr hF;have h337:0 < (tM d l I r univ).toReal:=eTP u3.ne' hlt.ne;rw[iND];have h188:(fun o=>⟪(X8 l I r hd hr xi0 hmp h6 hF:TG d I->KK) o,(X8 l I r hd hr xi0 hmp h6 hF:TG d I->KK) o⟫_KK) =ᵐ[gM d l I r]
  indicator (K4 d I) (fun _=>(((F9 d l I r)^2:RR):KK)):=by
  filter_upwards[G9 l I r hd hr xi0 hmp h6 hF] with o hγ;rw[hγ]
  by_cases h:o∈K4 d I
  . simp only[iom h,rIA,cCR]
    push_cast;ring
  . simp[ion h]
 rw[iCA h188,iIn (P0 I),setIntegral_const,Complex.real_smul,Measure.real,L8 l I r hd hr xi0 hmp h6 hF]
 norm_cast
 simp only[F9,inv_pow,Real.sq_sqrt h337.le];exact mul_inv_cancel₀ h337.ne'
lemma K8 (hr:0 < r) (xi0:I) (hmp:Hmp d l) (hF:IOE (fB d I r)) (a:GH d l I r):MemLp (fun o=>a (Z1 d I o)) 2 (gM d l I r):=(lpM a).comp_measurePreserving (W6 l I r hr xi0 hmp hF)
def Z12 (hr:0 < r) (xi0:I) (hmp:Hmp d l) (hF:IOE (fB d I r)):GH d l I r →ₗᵢ[KK] GH d l I r where
 toFun a:=(K8 l I r hr xi0 hmp hF a).toLp (fun o=>a (Z1 d I o))
 map_add' ψ₁ ψ₂:=by
  have s3:=W6 l I r hr xi0 hmp hF;apply lpE;filter_upwards[cTL (K8 l I r hr xi0 hmp hF (ψ₁+ψ₂)),cTL (K8 l I r hr xi0 hmp hF ψ₁),cTL (K8 l I r hr xi0 hmp hF ψ₂),s3.quasiMeasurePreserving.ae_eq_comp (lpA ψ₁ ψ₂),lpA ((K8 l I r hr xi0 hmp hF ψ₁).toLp _) ((K8 l I r hr xi0 hmp hF ψ₂).toLp _)] with o h1 h2 h3 h4 h5;simp only[Function.comp_apply,pAA] at h4 h5;rw[h1,h5,h2,h3,h4]
 map_smul' c a:=by
  have s3:=W6 l I r hr xi0 hmp hF;apply lpE;filter_upwards[cTL (K8 l I r hr xi0 hmp hF (c•a)),cTL (K8 l I r hr xi0 hmp hF a),s3.quasiMeasurePreserving.ae_eq_comp (lpS c a),lpS c ((K8 l I r hr xi0 hmp hF a).toLp _)] with o h1 h2 h3 h4;simp only[Function.comp_apply,pSA,sEM,rIA2] at h3 h4 ⊢;rw[h1,h4,h2,h3]
 norm_map' a:=by
  have s3:=W6 l I r hr xi0 hmp hF;change ‖(K8 l I r hr xi0 hmp hF a).toLp _‖=‖a‖;rw[Lp.norm_def,Lp.norm_def];congr 1;rw[eLpNorm_congr_ae (cTL (K8 l I r hr xi0 hmp hF a))];exact eLpNorm_comp_measurePreserving (aSM a) s3
lemma Z15 (hr:0 < r) (xi0:I) (hmp:Hmp d l) (hF:IOE (fB d I r)) (a:GH d l I r):(Z12 l I r hr xi0 hmp hF a:TG d I->KK) =ᵐ[gM d l I r] fun o=>a (Z1 d I o):=cTL (K8 l I r hr xi0 hmp hF a)
def K5 (hr:0 < r) (xi0:I) (hmp:Hmp d l) (hF:IOE (fB d I r)):GH d l I r →ₗᵢ⋆[KK] GH d l I r:=(Z14 (gM d l I r)).comp (Z12 l I r hr xi0 hmp hF)
lemma G4 (hr:0 < r) (xi0:I) (hmp:Hmp d l) (hF:IOE (fB d I r)) (a:GH d l I r):(K5 l I r hr xi0 hmp hF a:TG d I->KK) =ᵐ[gM d l I r] fun o=>star (a (Z1 d I o)):=by
 filter_upwards[Z13 (gM d l I r) (Z12 l I r hr xi0 hmp hF a),Z15 l I r hr xi0 hmp hF a] with o h1 h2;change (Z14 _ (Z12 _ _ _ _ _ _ _ a):TG d I->KK) o=_;rw[h1,h2]
lemma M3 (hr:0 < r) (xi0:I) (hmp:Hmp d l) (hF:IOE (fB d I r)) (a:GH d l I r):K5 l I r hr xi0 hmp hF (K5 l I r hr xi0 hmp hF a)=a:=by
 have s3:=W6 l I r hr xi0 hmp hF;apply lpE;filter_upwards[G4 l I r hr xi0 hmp hF (K5 l I r hr xi0 hmp hF a),s3.quasiMeasurePreserving.ae_eq_comp (G4 l I r hr xi0 hmp hF a)] with o h1 h2;simp only[Function.comp_apply] at h2;rw[h1,h2,V3,sSt]
lemma T7 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)):K5 l I r hr xi0 hmp hF (X8 l I r hd hr xi0 hmp h6 hF)=X8 l I r hd hr xi0 hmp h6 hF:=by
 have s3:=W6 l I r hr xi0 hmp hF;apply lpE;filter_upwards[G4 l I r hr xi0 hmp hF (X8 l I r hd hr xi0 hmp h6 hF),G9 l I r hd hr xi0 hmp h6 hF,s3.quasiMeasurePreserving.ae_eq_comp (G9 l I r hd hr xi0 hmp h6 hF)]
  with o h1 h2 h3
 simp only[Function.comp_apply] at h3;rw[h1,h3,h2]
 by_cases hγ:o∈K4 d I
 . have j4:Z1 d I o∈K4 d I:=by
    change -o.1.1=0;rw[show o.1.1=0 from hγ,neg_zero]
   simp[iom hγ,iom j4]
 . have j4:Z1 d I o∉K4 d I:=by
    intro h;apply hγ;simp only[K4,Z1,mSO,neg_eq_zero] at h ⊢;exact h
   simp[ion hγ,ion j4]
lemma Q72 (hr:0 < r) (xi0:I) (hmp:Hmp d l) (hF:IOE (fB d I r)) (x y:GH d l I r):⟪K5 l I r hr xi0 hmp hF x,K5 l I r hr xi0 hmp hF y⟫_KK=⟪y,x⟫_KK:=by
 have s3:=W6 l I r hr xi0 hmp hF;rw[iND,iND]
 have h1:(fun o=>⟪(K5 l I r hr xi0 hmp hF x:TG d I->KK) o,(K5 l I r hr xi0 hmp hF y:TG d I->KK) o⟫_KK) =ᵐ[gM d l I r] fun o=>⟪(y:TG d I->KK) (Z1 d I o),(x:TG d I->KK) (Z1 d I o)⟫_KK:=by
  filter_upwards[G4 l I r hr xi0 hmp hF x,G4 l I r hr xi0 hmp hF y] with o hx hy;rw[hx,hy,rIA,rIA];simp only[sR1,sSt,mul_comm]
 rw[iCA h1];let e:=MeasurableEquiv.ofInvolutive (Z1 d I) (V3 I) (D7 I);exact s3.integral_comp e.measurableEmbedding (fun o=>⟪(y:TG d I->KK) o,(x:TG d I->KK) o⟫_KK)
def W2 (hr:0 < r) (xi0:I) (hmp:Hmp d l) (hF:IOE (fB d I r)) (T:GH d l I r →L[KK] GH d l I r):GH d l I r →L[KK] GH d l I r :=
 let J:=K5 l I r hr xi0 hmp hF
 LinearMap.mkContinuous
  { toFun:=fun x=>J ((star T) (J x))
    map_add':=fun x y=>by simp
    map_smul':=fun c x=>by
      simp only[rIA2,map_smul,map_smulₛₗ,starRingEnd_self_apply] }
  ‖star T‖
  (fun x=>by
   simp only[lCM,aCM,J.norm_map]
   exact ((star T).le_opNorm (J x)).trans (by rw[J.norm_map]))
lemma B9 (hr:0 < r) (xi0:I) (hmp:Hmp d l) (hF:IOE (fB d I r)) (T:GH d l I r →L[KK] GH d l I r) (x:GH d l I r):W2 l I r hr xi0 hmp hF T x=K5 l I r hr xi0 hmp hF ((star T) (K5 l I r hr xi0 hmp hF x)):=rfl
lemma Q79 (hr:0 < r) (xi0:I) (hmp:Hmp d l) (hF:IOE (fB d I r)) (S T:GH d l I r →L[KK] GH d l I r):W2 l I r hr xi0 hmp hF (S+T)=W2 l I r hr xi0 hmp hF S+W2 l I r hr xi0 hmp hF T:=by
 ext1 x;simp[B9,star_add]
lemma Q69 (hr:0 < r) (xi0:I) (hmp:Hmp d l) (hF:IOE (fB d I r)) (c:KK) (T:GH d l I r →L[KK] GH d l I r):W2 l I r hr xi0 hmp hF (c•T)=c•W2 l I r hr xi0 hmp hF T:=by
 ext1 x;simp only[B9,cSm,star_smul,map_smulₛₗ,sR1,sSt]
lemma Q78 (hr:0 < r) (xi0:I) (hmp:Hmp d l) (hF:IOE (fB d I r)) (S T:GH d l I r →L[KK] GH d l I r):W2 l I r hr xi0 hmp hF (S*T)=W2 l I r hr xi0 hmp hF T*W2 l I r hr xi0 hmp hF S:=by
 ext1 x
 simp only[B9,sMl,cMA,M3]
lemma Q70 (hr:0 < r) (xi0:I) (hmp:Hmp d l) (hF:IOE (fB d I r)):W2 l I r hr xi0 hmp hF 0=0:=by
 ext1 x;simp[B9]
lemma T0 (hr:0 < r) (xi0:I) (hmp:Hmp d l) (hF:IOE (fB d I r)):W2 l I r hr xi0 hmp hF 1=1:=by
 ext1 x;simp[B9,M3]
lemma Q71 (hr:0 < r) (xi0:I) (hmp:Hmp d l) (hF:IOE (fB d I r)) (T:GH d l I r →L[KK] GH d l I r):W2 l I r hr xi0 hmp hF (star T)=star (W2 l I r hr xi0 hmp hF T):=by
 change W2 l I r hr xi0 hmp hF (star T)=ContinuousLinearMap.adjoint (W2 l I r hr xi0 hmp hF T);rw[cEA];intro x y;simp only[B9,sSt]
 calc ⟪K5 l I r hr xi0 hmp hF (T (K5 l I r hr xi0 hmp hF x)),y⟫_KK
     = ⟪K5 l I r hr xi0 hmp hF (T (K5 l I r hr xi0 hmp hF x)),K5 l I r hr xi0 hmp hF (K5 l I r hr xi0 hmp hF y)⟫_KK:=by rw[M3]
   _=⟪K5 l I r hr xi0 hmp hF y,T (K5 l I r hr xi0 hmp hF x)⟫_KK:=Q72 _ _ _ _ _ _ _ _ _
   _=⟪(star T) (K5 l I r hr xi0 hmp hF y),K5 l I r hr xi0 hmp hF x⟫_KK:=by
       rw[cSA,cAL]
   _=⟪K5 l I r hr xi0 hmp hF (K5 l I r hr xi0 hmp hF ((star T) (K5 l I r hr xi0 hmp hF y))),K5 l I r hr xi0 hmp hF x⟫_KK:=by rw[M3]
   _=⟪x,K5 l I r hr xi0 hmp hF ((star T) (K5 l I r hr xi0 hmp hF y))⟫_KK:=Q72 _ _ _ _ _ _ _ _ _
lemma P6 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r))
 {P:TG d I->Prop}
 (hP:∀ᵐ o ∂(gM d l I r),P o) :
 ∀ᵐ o ∂(gM d l I r),∀ s:{s:Rd d // s+ᵥo.1.2.1∈I},P ⟨(s.1,o.1.2),s.2⟩:=by
 set nuT:=gM d l I r;set b:=tM d l I r;set Z:=toMeasurable nuT {o | ¬ P o};have h84:MSt Z:=measurableSet_toMeasurable nuT _;have h83:nuT Z=0:=by rw[measure_toMeasurable];exact ae_iff.mp hP
 have h751:{o | ¬ P o}⊆Z:=subset_toMeasurable nuT _
 let E_n:ℕ->Set I:=fun n =>
  {a:I | ∃ h:a∈Q2 d I r (Z2 d n),⟨(Q3 d I r hr xi0 (Z2 d n) a,a),by
   rw[(Z6 I r hr xi0 hF h).2.2.1]
   exact (Q4 d I r hr xi0 (Z2 d n) a).2⟩∈Z∩W0 d I r hr xi0 n}
 have h432:∀ n:ℕ,b (E_n n)=0:=fun n=>by
  have hEq:=J9 l I r hd hr xi0 hmp h6 hF (Z2 d n) (h84.inter (X4 I r hr xi0 hF n)) (fun o hγ=>⟨hγ.2.1.1,hγ.2.2⟩);rw[<- hEq];exact mMN inter_subset_left h83
 set E:=⋃ n:ℕ,E_n n;have h544:b E=0:=mI0 h432
 have h262:nuT {o:TG d I | o.1.2∈E}=0:=by
  have h719:{o:TG d I | o.1.2∈E}=⋃ n:ℕ,({o:TG d I | o.1.2∈toMeasurable b E}∩W0 d I r hr xi0 n)∩{o | o.1.2∈E}:=by
   ext o;simp only[mSO,mIU,mII]
   constructor
   . intro hγ
     have q2:o∈⋃ n,W0 d I r hr xi0 n:=by rw[P1 I r hr xi0 hF];trivial
     rcases mIU.mp q2 with ⟨n,hn⟩;exact ⟨n,⟨subset_toMeasurable b E hγ,hn⟩,hγ⟩
   . rintro ⟨_,_,hγ⟩;exact hγ
  refine mMN (t:=⋃ n:ℕ,({o:TG d I | o.1.2∈toMeasurable b E}∩W0 d I r hr xi0 n)) ?_ ?_
  . intro o hγ
    have q2:o∈⋃ n,W0 d I r hr xi0 n:=by rw[P1 I r hr xi0 hF];trivial
    rcases mIU.mp q2 with ⟨n,hn⟩;exact mIU.mpr ⟨n,subset_toMeasurable b E hγ,hn⟩
  . refine mI0 fun n=>?_
    have h72:MSt ({o:TG d I | o.1.2∈toMeasurable b E}∩W0 d I r hr xi0 n):=((measurableSet_toMeasurable b E).preimage (mSn.comp mSb)).inter (X4 I r hr xi0 hF n);rw[J9 l I r hd hr xi0 hmp h6 hF (Z2 d n) h72 (fun o hγ=>⟨hγ.2.1.1,hγ.2.2⟩)];refine mMN (t:=toMeasurable b E) ?_ (by rw[measure_toMeasurable];exact h544);rintro a ⟨_,q2⟩;exact q2.1
 rw[aIF];refine mMN (t:={o:TG d I | o.1.2∈E}) ?_ h262;intro o hγ;simp only[mSO,not_forall] at hγ ⊢;rcases hγ with ⟨s,hs⟩;set γ':TG d I:=⟨(s.1,o.1.2),s.2⟩;have h829:γ'∈Z:=h751 hs;have q2:γ'∈⋃ n,W0 d I r hr xi0 n:=by rw[P1 I r hr xi0 hF];trivial
 rcases mIU.mp q2 with ⟨n,hn⟩;refine mIU.mpr ⟨n,hn.1.1,?_⟩
 have heq:(⟨(Q3 d I r hr xi0 (Z2 d n) o.1.2,o.1.2),by
  rw[(Z6 I r hr xi0 hF hn.1.1).2.2.1]
  exact (Q4 d I r hr xi0 (Z2 d n) o.1.2).2⟩:TG d I)=γ':=by
  apply sEt;apply pEx
  . exact hn.2.symm
  . rfl
 rw[heq];exact ⟨h829,hn⟩
lemma P3 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r))
 {A B:Set (TG d I)} (hA:MSt A) (hB:MSt B)
 {c e:TG d I->TG d I}
 (hΦm:MBl c) (hΨm:MBl e)
 (hAB:∀ o∈A,c o∈B) (hBA:∀ o∈B,e o∈A)
 (hΨΦ:∀ o∈A,e (c o)=o) (hΦΨ:∀ o∈B,c (e o)=o)
 (w6:∀ o∈A,(c o).1.2=o.1.2) :
 ∀ {E:Set (TG d I)},MSt E->E⊆A →
  gM d l I r (c '' E)=gM d l I r E:=by
 intro E hE hEA;set nuT:=gM d l I r;set b:=tM d l I r
 have hΦE_eq:c '' E=B∩e⁻¹'E:=by
  ext o;simp only[mIm,mII,mPI]
  constructor
  . rintro ⟨γ',h708,rfl⟩;exact ⟨hAB γ' (hEA h708),by rwa[hΨΦ γ' (hEA h708)]⟩
  . rintro ⟨hγB,hΨE⟩;exact ⟨e o,hΨE,hΦΨ o hγB⟩
 let Enm:ℕ×ℕ->Set (TG d I):=fun nm =>
  E∩W0 d I r hr xi0 nm.1∩c⁻¹'(W0 d I r hr xi0 nm.2)
 have g1:∀ nm,MSt (Enm nm):=fun nm =>
  (hE.inter (X4 I r hr xi0 hF nm.1)).inter (hΦm (X4 I r hr xi0 hF nm.2))
 have h41:Pairwise (Disjoint on Enm):=by
  intro nm1 nm2 hne;rw[Function.onFun,dLf];intro o h1 h2
  by_cases h717:nm1.1=nm2.1
  . have h849:nm1.2≠nm2.2:=fun h=>hne (pEx h717 h)
    exact dLf.mp (L5 I r hr xi0 h849) h1.2 h2.2
  . exact dLf.mp (L5 I r hr xi0 h717) h1.1.2 h2.1.2
 have h141:E=⋃ nm:ℕ×ℕ,Enm nm:=by
  ext o;simp only[mIU,Enm,mII,mPI]
  constructor
  . intro hγ
    have h1:o∈⋃ n,W0 d I r hr xi0 n:=by rw[P1 I r hr xi0 hF];trivial
    have h2:c o∈⋃ m,W0 d I r hr xi0 m:=by rw[P1 I r hr xi0 hF];trivial
    rcases mIU.mp h1 with ⟨n,hn⟩;rcases mIU.mp h2 with ⟨m,hm⟩;exact ⟨(n,m),⟨hγ,hn⟩,hm⟩
  . rintro ⟨_,⟨hγ,_⟩,_⟩;exact hγ
 have h605:Set.InjOn c A:=fun x hx y hy hxy=>by
  rw[<- hΨΦ x hx,<- hΨΦ y hy,hxy]
 have x9:∀ nm,MSt (c '' Enm nm):=fun nm=>by
  have heq:c '' Enm nm=B∩e⁻¹'Enm nm:=by
   ext o;simp only[mIm,mII,mPI]
   constructor
   . rintro ⟨γ',hγ',rfl⟩;exact ⟨hAB γ' (hEA hγ'.1.1),by rwa[hΨΦ γ' (hEA hγ'.1.1)]⟩
   . rintro ⟨hγB,hΨ⟩;exact ⟨e o,hΨ,hΦΨ o hγB⟩
  rw[heq];exact hB.inter (hΨm (g1 nm))
 have h195:Pairwise (Disjoint on fun nm=>c '' Enm nm):=by
  intro nm1 nm2 hne;rw[Function.onFun,dLf];rintro _ ⟨γ₁,h1,rfl⟩ ⟨γ₂,h2,heq⟩;have h579:γ₁=γ₂:=h605 (hEA h1.1.1) (hEA h2.1.1) heq.symm;subst h579;exact dLf.mp (h41 hne) h1 h2
 have h246:c '' E=⋃ nm:ℕ×ℕ,c '' Enm nm:=by
  rw[<- Set.image_iUnion,<- h141]
 rw[h246,h141,measure_iUnion h195 x9,measure_iUnion h41 g1];congr 1;funext nm;have h163:=J9 l I r hd hr xi0 hmp h6 hF (Z2 d nm.2) (x9 nm) (by rintro _ ⟨o,hγ,rfl⟩;exact ⟨hγ.2.1.1,hγ.2.2⟩);have h589:=J9 l I r hd hr xi0 hmp h6 hF (Z2 d nm.1) (g1 nm) (by intro o hγ;exact ⟨hγ.1.2.1.1,hγ.1.2.2⟩);rw[h163,h589];congr 1;ext a;simp only[mSO,mIm]
 constructor
 . rintro ⟨h567,o,hγ,hΦγ⟩
   have h578:o.1.2=a:=by
    have:=cAg (fun g:TG d I=>g.1.2) hΦγ;dsimp only at this;rw[w6 o (hEA hγ.1.1)] at this;exact this
   refine ⟨h578 ▸ hγ.1.2.1.1,?_⟩
   convert hγ using 1
   apply sEt;apply pEx
   . change Q3 d I r hr xi0 (Z2 d nm.1) a=o.1.1
     rw[<- h578];exact hγ.1.2.2.symm
   . exact h578.symm
 . rintro ⟨h792,hγ⟩
   set γ₀:TG d I:=⟨(Q3 d I r hr xi0 (Z2 d nm.1) a,a),by
    rw[(Z6 I r hr xi0 hF h792).2.2.1];exact (Q4 d I r hr xi0 (Z2 d nm.1) a).2⟩
   have h310:(c γ₀).1.2=a:=w6 γ₀ (hEA hγ.1.1);have h567:a∈Q2 d I r (Z2 d nm.2):=h310 ▸ hγ.2.1.1;refine ⟨h567,γ₀,hγ,?_⟩;apply sEt;apply pEx
   . exact (hγ.2.2.trans (by rw[h310]))
   . exact h310
lemma Q23 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r))
 {A B:Set (TG d I)} (hA:MSt A) (hB:MSt B)
 {a b:TG d I->TG d I}
 (hΦm:MBl a) (hΨm:MBl b)
 (hAB:∀ o∈A,a o∈B) (hBA:∀ o∈B,b o∈A)
 (hΨΦ:∀ o∈A,b (a o)=o) (hΦΨ:∀ o∈B,a (b o)=o)
 (w6:∀ o∈A,(a o).1.2=o.1.2)
 (f:TG d I->KK) :
 ∫ o in A,f (a o) ∂(gM d l I r)=∫ o in B,f o ∂(gM d l I r):=by
 set nuT:=gM d l I r
 have h162:Measure.map a (nuT.restrict A)=nuT.restrict B:=by
  ext S hS;rw[mMp hΦm hS,mRs (hΦm hS),mRs hS]
  have him:a '' (a⁻¹'S∩A)=S∩B:=by
   ext o;simp only[mIm,mII,mPI]
   constructor
   . rintro ⟨γ',⟨hS',hA'⟩,rfl⟩;exact ⟨hS',hAB γ' hA'⟩
   . rintro ⟨hS',hB'⟩;exact ⟨b o,⟨by rwa[hΦΨ o hB'],hBA o hB'⟩,hΦΨ o hB'⟩
  rw[<- him]
  exact (P3 l I r hd hr xi0 hmp h6 hF hA hB
   hΦm hΨm hAB hBA hΨΦ hΦΨ w6 ((hΦm hS).inter hA) inter_subset_right).symm
 have h116:MEm (Subtype.val:A->TG d I):=meS hA;have h217:MEm (Subtype.val:B->TG d I):=meS hB
 let e:A ≃ᵐ B :=
  { toFun:=fun x=>⟨a x.1,hAB x.1 x.2⟩
    invFun:=fun y=>⟨b y.1,hBA y.1 y.2⟩
    left_inv:=fun x=>sEt (hΨΦ x.1 x.2)
    right_inv:=fun y=>sEt (hΦΨ y.1 y.2)
    measurable_toFun:=(hΦm.comp mSb).subtype_mk
    measurable_invFun:=(hΨm.comp mSb).subtype_mk }
 have s9:MP e (nuT.comap Subtype.val) (nuT.comap Subtype.val):=by
  refine ⟨e.measurable,?_⟩;ext S hS;rw[mMp e.measurable hS,mCm _ h116.injective h116.measurableSet_image' _ (e.measurable hS),mCm _ h217.injective h217.measurableSet_image' _ hS]
  have him:a '' (Subtype.val '' (e⁻¹'S))=Subtype.val '' S:=by
   ext o;simp only[mIm,mPI]
   constructor
   . rintro ⟨_,⟨⟨γ',hA'⟩,hS',rfl⟩,rfl⟩;exact ⟨⟨a γ',hAB γ' hA'⟩,hS',rfl⟩
   . rintro ⟨⟨γ',hB'⟩,hS',rfl⟩
     refine ⟨b γ',⟨⟨b γ',hBA γ' hB'⟩,?_,rfl⟩,hΦΨ γ' hB'⟩;change (⟨a (b γ'),hAB (b γ') (hBA γ' hB')⟩:B)∈S
     convert hS' using 1;exact sEt (hΦΨ γ' hB')
  rw[<- him]
  exact (P3 l I r hd hr xi0 hmp h6 hF hA hB
   hΦm hΨm hAB hBA hΨΦ hΦΨ w6 (h116.measurableSet_image.mpr (e.measurable hS))
   (by rintro _ ⟨x,_,rfl⟩;exact x.2)).symm
 have h1:∫ o in A,f (a o) ∂nuT=∫ x:A,f (a x.1) ∂(nuT.comap Subtype.val):=by
  have:=h116.integral_map (μ:=nuT.comap Subtype.val) (g:=fun o=>f (a o));rwa[h116.map_comap,sRC] at this
 have h2:∫ o in B,f o ∂nuT=∫ y:B,f y.1 ∂(nuT.comap Subtype.val):=by
  have:=h217.integral_map (μ:=nuT.comap Subtype.val) (g:=f);rwa[h217.map_comap,sRC] at this
 rw[h1,h2];exact s9.integral_comp e.measurableEmbedding (fun y:B=>f y.1)
def Z4 (hr:0 < r) (xi0:I) (hF:IOE (fB d I r)) (q:Rd d) (o:TG d I):TG d I:=open Classical in if h:Q1 d I o∈Q2 d I r (-q) then
 ⟨(o.1.1+Q3 d I r hr xi0 (-q) (Q1 d I o),o.1.2),by
  have hsp:=(Z6 I r hr xi0 hF h).2.2.1;rw[add_comm,aVd];change Q3 d I r hr xi0 (-q) (Q1 d I o)+ᵥ(Q1 d I o).1∈I;rw[hsp];exact (Q4 d I r hr xi0 (-q) (Q1 d I o)).2⟩
 else o
lemma W5 (hr:0 < r) (xi0:I) (hF:IOE (fB d I r)) (q:Rd d):MBl (Z4 I r hr xi0 hF q):=by
 classical
 set A:Set (TG d I):=Q1 d I⁻¹'Q2 d I r (-q);have hA:MSt A:=(Z9 I r hF (-q)).measurableSet.preimage (Y4 I)
 have h1:MBl (fun o:TG d I =>
  (o.1.1+Q3 d I r hr xi0 (-q) (Q1 d I o),o.1.2)) :=
  ((mFs.comp mSb).add ((W8 I r hr xi0 hF (-q)).comp (Y4 I))).prodMk (mSn.comp mSb)
 have heq:(fun o=>(Z4 I r hr xi0 hF q o).1)=A.piecewise (fun o=>(o.1.1+Q3 d I r hr xi0 (-q) (Q1 d I o),o.1.2)) (fun o=>o.1):=by
  funext o;simp only[Z4,Set.piecewise,A,mPI]
  split_ifs <;> rfl
 exact Measurable.subtype_mk (heq ▸ h1.piecewise hA mSb)
lemma Q93 (hr:0 < r) (xi0:I) (hF:IOE (fB d I r)) (q:Rd d) {o:TG d I} (hγ:Q1 d I o∈Q2 d I r (-q)):(Z4 I r hr xi0 hF q o).1=(o.1.1+Q3 d I r hr xi0 (-q) (Q1 d I o),o.1.2):=by
 simp only[Z4,dif_pos hγ]
lemma Y7 (hr:0 < r) (xi0:I) (hF:IOE (fB d I r)) (q:Rd d) {o:TG d I} (hγ:Q1 d I o∈Q2 d I r (-q)):(Z4 I r hr xi0 hF q o).1=(o.1.1+Q3 d I r hr xi0 (-q) (Q1 d I o),o.1.2) ∧
 Q1 d I (Z4 I r hr xi0 hF q o)=Q4 d I r hr xi0 (-q) (Q1 d I o) ∧
 Q1 d I (Z4 I r hr xi0 hF q o)∈Q2 d I r q ∧
 Z4 I r hr xi0 hF (-q) (Z4 I r hr xi0 hF q o)=o:=by
 have hsp:=Z6 I r hr xi0 hF hγ;have p9:(Z4 I r hr xi0 hF q o).1=(o.1.1+Q3 d I r hr xi0 (-q) (Q1 d I o),o.1.2):=Q93 I r hr xi0 hF q hγ
 have v6:Q1 d I (Z4 I r hr xi0 hF q o)=Q4 d I r hr xi0 (-q) (Q1 d I o):=by
  apply sEt;change (Z4 I r hr xi0 hF q o).1.1+ᵥ(Z4 I r hr xi0 hF q o).1.2.1=_;rw[p9,add_comm,aVd];exact hsp.2.2.1
 have hdom:Q1 d I (Z4 I r hr xi0 hF q o)∈Q2 d I r q:=by
  rw[v6];simpa only [nN2] using hsp.2.2.2.1
 have j4:Z4 I r hr xi0 hF (-q) (Z4 I r hr xi0 hF q o)=o:=by
  have p1:Q1 d I (Z4 I r hr xi0 hF q o)∈Q2 d I r (-(-q)):=by
   simpa only [nN2] using hdom
  have h747:=Q93 I r hr xi0 hF (-q) p1;apply sEt;rw[h747,p9,v6];apply pEx
  . dsimp only
    have ht:=hsp.2.2.2.2.2;rw[ht];abel
  . rfl
 exact ⟨p9,v6,hdom,j4⟩
lemma Q87 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)) (q:Rd d) (f:TG d I->KK):∫ o in Q1 d I⁻¹'Q2 d I r (-q),f (Z4 I r hr xi0 hF q o) ∂(gM d l I r)=∫ o in Q1 d I⁻¹'Q2 d I r q,f o ∂(gM d l I r):=by
 refine Q23 l I r hd hr xi0 hmp h6 hF ((Z9 I r hF (-q)).measurableSet.preimage (Y4 I)) ((Z9 I r hF q).measurableSet.preimage (Y4 I)) (W5 I r hr xi0 hF q) (W5 I r hr xi0 hF (-q)) (fun o hγ=>(Y7 I r hr xi0 hF q hγ).2.2.1) (fun o hγ=>by
  have hγ':Q1 d I o∈Q2 d I r (-(-q)):=by simpa using hγ
  exact (Y7 I r hr xi0 hF (-q) hγ').2.2.1)
  (fun o hγ=>(Y7 I r hr xi0 hF q hγ).2.2.2)
  (fun o hγ=>by
   have hγ':Q1 d I o∈Q2 d I r (-(-q)):=by simpa using hγ
   simpa only [nN2] using (Y7 I r hr xi0 hF (-q) hγ').2.2.2)
  (fun o hγ=>by rw[(Y7 I r hr xi0 hF q hγ).1])
  f
lemma J4 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)) (q:Rd d) (f:I->KK) (h7:MBl f) (C:RR) (hC:0<=C) (h9:∀ a,‖f a‖<=C) (b:GH d l I r):MemLp (indicator (Q1 d I⁻¹'Q2 d I r (-q)) (fun o=>f (Q4 d I r hr xi0 (-q) (Q1 d I o))*b (Z4 I r hr xi0 hF q o))) 2 (gM d l I r):=by
 set nuT:=gM d l I r;set A:=Q1 d I⁻¹'Q2 d I r (-q);set B:=Q1 d I⁻¹'Q2 d I r q;have hA:MSt A:=(Z9 I r hF (-q)).measurableSet.preimage (Y4 I);have hB:MSt B:=(Z9 I r hF q).measurableSet.preimage (Y4 I)
 have s9:MP (Z4 I r hr xi0 hF q) (nuT.restrict A) (nuT.restrict B):=by
  refine ⟨W5 I r hr xi0 hF q,?_⟩;ext S hS;rw[mMp (W5 I r hr xi0 hF q) hS,mRs ((W5 I r hr xi0 hF q) hS),mRs hS]
  have him:Z4 I r hr xi0 hF q '' (Z4 I r hr xi0 hF q⁻¹'S∩A)=S∩B:=by
   ext o;simp only[mIm,mII,mPI]
   constructor
   . rintro ⟨γ',⟨hS',hA'⟩,rfl⟩;exact ⟨hS',(Y7 I r hr xi0 hF q hA').2.2.1⟩
   . rintro ⟨hS',hB'⟩
     have h299:Q1 d I o∈Q2 d I r (-(-q)):=by
      rw[nN2];exact hB'
     have hsp:=Y7 I r hr xi0 hF (-q) h299;refine ⟨Z4 I r hr xi0 hF (-q) o,⟨?_,hsp.2.2.1⟩,by simpa only [nN2] using hsp.2.2.2⟩
     simpa only [nN2] using (by rw[show Z4 I r hr xi0 hF q (Z4 I r hr xi0 hF (-q) o)=o from by simpa only [nN2] using hsp.2.2.2];exact hS')
  rw[<- him]
  exact (P3 l I r hd hr xi0 hmp h6 hF hA hB (W5 I r hr xi0 hF q) (W5 I r hr xi0 hF (-q)) (fun o hγ=>(Y7 I r hr xi0 hF q hγ).2.2.1) (fun o hγ=>by
   have hγ':Q1 d I o∈Q2 d I r (-(-q)):=by rw[nN2];exact hγ
   exact (Y7 I r hr xi0 hF (-q) hγ').2.2.1)
   (fun o hγ=>(Y7 I r hr xi0 hF q hγ).2.2.2)
   (fun o hγ=>by
    have hγ':Q1 d I o∈Q2 d I r (-(-q)):=by rw[nN2];exact hγ
    simpa only [nN2] using (Y7 I r hr xi0 hF (-q) hγ').2.2.2)
   (fun o hγ=>by rw[(Y7 I r hr xi0 hF q hγ).1])
   (((W5 I r hr xi0 hF q) hS).inter hA) inter_subset_right).symm
 have g6:MemLp (fun o=>b (Z4 I r hr xi0 hF q o)) 2 (nuT.restrict A):=((lpM b).restrict B).comp_measurePreserving s9;have h93:MBl (fun o=>f (Q4 d I r hr xi0 (-q) (Q1 d I o))):=h7.comp ((W3 I r hr xi0 hF (-q)).comp (Y4 I))
 have h396:MemLp (fun o=>f (Q4 d I r hr xi0 (-q) (Q1 d I o))*b (Z4 I r hr xi0 hF q o)) 2 (nuT.restrict A):=⟨h93.aestronglyMeasurable.mul g6.1,by
  refine lt_of_le_of_lt (eLpNorm_mono_ae (g:=fun o=>C*‖b (Z4 I r hr xi0 hF q o)‖) (fEF fun o=>?_)) ?_
  . rw[nML,rNN (mNN hC (nNN _))]
    exact mLR (h9 _) (nNN _)
  . have:(fun o=>C*‖b (Z4 I r hr xi0 hF q o)‖)=C•(fun o=>‖b (Z4 I r hr xi0 hF q o)‖):=rfl
    rw[this,eLpNorm_const_smul,eLpNorm_norm,Real.enorm_eq_ofReal hC];exact eMT eOT g6.2⟩
 exact (memLp_indicator_iff_restrict hA).mpr h396
def V1 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)) (q:Rd d) (f:I->KK) (h7:MBl f) (C:RR) (hC:0<=C) (h9:∀ a,‖f a‖<=C):GH d l I r →L[KK] GH d l I r:=LinearMap.mkContinuous
 { toFun:=fun b =>
     (J4 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 b).toLp _
   map_add':=fun ψ₁ ψ₂=>by
     set nuT:=gM d l I r;set A:=Q1 d I⁻¹'Q2 d I r (-q);have hA:MSt A:=(Z9 I r hF (-q)).measurableSet.preimage (Y4 I)
     have s9:MP (Z4 I r hr xi0 hF q) (nuT.restrict A) (nuT.restrict (Q1 d I⁻¹'Q2 d I r q)):=by
       refine ⟨W5 I r hr xi0 hF q,?_⟩;ext S hS;rw[mMp (W5 I r hr xi0 hF q) hS,mRs ((W5 I r hr xi0 hF q) hS),mRs hS]
       have him:Z4 I r hr xi0 hF q '' (Z4 I r hr xi0 hF q⁻¹'S∩A)=S∩(Q1 d I⁻¹'Q2 d I r q):=by
         ext o;simp only[mIm,mII,mPI]
         constructor
         . rintro ⟨γ',⟨hS',hA'⟩,rfl⟩;exact ⟨hS',(Y7 I r hr xi0 hF q hA').2.2.1⟩
         . rintro ⟨hS',hB'⟩
           have h299:Q1 d I o∈Q2 d I r (-(-q)):=by simpa using hB'
           have hsp:=Y7 I r hr xi0 hF (-q) h299;refine ⟨Z4 I r hr xi0 hF (-q) o,⟨?_,hsp.2.2.1⟩,by simpa only [nN2] using hsp.2.2.2⟩
           simpa only [nN2] using (by rw[show Z4 I r hr xi0 hF q (Z4 I r hr xi0 hF (-q) o)=o from by simpa only [nN2] using hsp.2.2.2];exact hS')
       rw[<- him]
       exact (P3 l I r hd hr xi0 hmp h6 hF hA ((Z9 I r hF q).measurableSet.preimage (Y4 I)) (W5 I r hr xi0 hF q) (W5 I r hr xi0 hF (-q)) (fun o hγ=>(Y7 I r hr xi0 hF q hγ).2.2.1) (fun o hγ=>by
           have hγ':Q1 d I o∈Q2 d I r (-(-q)):=by rw[nN2];exact hγ
           exact (Y7 I r hr xi0 hF (-q) hγ').2.2.1)
         (fun o hγ=>(Y7 I r hr xi0 hF q hγ).2.2.2)
         (fun o hγ=>by
           have hγ':Q1 d I o∈Q2 d I r (-(-q)):=by rw[nN2];exact hγ
           simpa only [nN2] using (Y7 I r hr xi0 hF (-q) hγ').2.2.2)
         (fun o hγ=>by rw[(Y7 I r hr xi0 hF q hγ).1])
         (((W5 I r hr xi0 hF q) hS).inter hA) inter_subset_right).symm
     have h516:∀ᵐ o ∂nuT,o∈A → ((ψ₁+ψ₂:GH d l I r) (Z4 I r hr xi0 hF q o))=ψ₁ (Z4 I r hr xi0 hF q o)+ψ₂ (Z4 I r hr xi0 hF q o):=by
       have h1:∀ᵐ o ∂(nuT.restrict A),((ψ₁+ψ₂:GH d l I r) (Z4 I r hr xi0 hF q o))=ψ₁ (Z4 I r hr xi0 hF q o)+ψ₂ (Z4 I r hr xi0 hF q o):=s9.quasiMeasurePreserving.ae_eq_comp (aeR (lpA ψ₁ ψ₂));exact (aeI hA).mp h1
     apply lpE;filter_upwards[cTL (J4 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 (ψ₁+ψ₂)),cTL (J4 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 ψ₁),cTL (J4 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 ψ₂),lpA ((J4 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 ψ₁).toLp _) ((J4 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 ψ₂).toLp _),h516] with o h1 h2 h3 h4 hadd;simp only[pAA] at h4;rw[h1,h4,h2,h3];change indicator A _ o=indicator A _ o+indicator A _ o
     by_cases hγ:o∈A
     . simp only[iom hγ,hadd hγ,mul_add]
     . simp only[ion hγ,add_zero]
   map_smul':=fun c b=>by
     set nuT:=gM d l I r;set A:=Q1 d I⁻¹'Q2 d I r (-q);have hA:MSt A:=(Z9 I r hF (-q)).measurableSet.preimage (Y4 I)
     have h421:∀ᵐ o ∂nuT,o∈A → ((c•b:GH d l I r) (Z4 I r hr xi0 hF q o))=c*b (Z4 I r hr xi0 hF q o):=by
       filter_upwards[P6 l I r hd hr xi0 hmp h6 hF (lpS c b)] with o hγ hγA;have p9:=(Y7 I r hr xi0 hF q hγA).1
       set s:{s:Rd d // s+ᵥo.1.2.1∈I}:=⟨(Z4 I r hr xi0 hF q o).1.1,by
           rw[show o.1.2=(Z4 I r hr xi0 hF q o).1.2 from (cAg Prod.snd p9).symm];exact (Z4 I r hr xi0 hF q o).2⟩
       have heq:(⟨(s.1,o.1.2),s.2⟩:TG d I)=Z4 I r hr xi0 hF q o:=sEt (pEx rfl (cAg Prod.snd p9).symm);simpa only [heq,pSA,sEM] using hγ s
     apply lpE;filter_upwards[cTL (J4 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 (c•b)),cTL (J4 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 b),lpS c ((J4 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 b).toLp _),h421] with o h1 h2 h3 hsmul;simp only[pSA,sEM,rIA2] at h3 ⊢;rw[h1,h3,h2];change indicator A _ o=c*indicator A _ o
     by_cases hγ:o∈A
     . simp only[iom hγ,hsmul hγ];ring
     . simp only[ion hγ,mZr] }
 C
 (fun b=>by
  set nuT:=gM d l I r;set A:=Q1 d I⁻¹'Q2 d I r (-q);have hA:MSt A:=(Z9 I r hF (-q)).measurableSet.preimage (Y4 I);simp only[lCM,aCM]
  have hsq:‖(J4 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 b).toLp _‖^2 ≤ (C*‖b‖)^2:=by
   have h1:(‖(J4 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 b).toLp _‖^2:RR)=∫ o,‖indicator A (fun o=>f (Q4 d I r hr xi0 (-q) (Q1 d I o))*b (Z4 I r hr xi0 hF q o)) o‖^2 ∂nuT:=by
    rw[J3]
    refine iCA ?_
    filter_upwards[cTL (J4 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 b)] with o hγ;rw[hγ]
   have h2:(‖b‖^2:RR)=∫ o,‖b o‖^2 ∂nuT:=J3 b;have t6:Integrable (fun o=>‖b o‖^2) nuT:=((lpM b).norm).integrable_sq;have h134:Integrable (fun o=>‖indicator A (fun o=>f (Q4 d I r hr xi0 (-q) (Q1 d I o))*b (Z4 I r hr xi0 hF q o)) o‖^2) nuT:=((J4 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 b).norm).integrable_sq;have hA':MSt (Q1 d I⁻¹'Q2 d I r q):=(Z9 I r hF q).measurableSet.preimage (Y4 I)
   have s9:MP (Z4 I r hr xi0 hF q) (nuT.restrict A) (nuT.restrict (Q1 d I⁻¹'Q2 d I r q)):=by
    refine ⟨W5 I r hr xi0 hF q,?_⟩;ext S hS;rw[mMp (W5 I r hr xi0 hF q) hS,mRs ((W5 I r hr xi0 hF q) hS),mRs hS]
    have him:Z4 I r hr xi0 hF q '' (Z4 I r hr xi0 hF q⁻¹'S∩A)=S∩(Q1 d I⁻¹'Q2 d I r q):=by
     ext o;simp only[mIm,mII,mPI]
     constructor
     . rintro ⟨γ',⟨hS',hA'⟩,rfl⟩;exact ⟨hS',(Y7 I r hr xi0 hF q hA').2.2.1⟩
     . rintro ⟨hS',hB'⟩
       have h299:Q1 d I o∈Q2 d I r (-(-q)):=by rw[nN2];exact hB'
       have hsp:=Y7 I r hr xi0 hF (-q) h299;refine ⟨Z4 I r hr xi0 hF (-q) o,⟨?_,hsp.2.2.1⟩,by simpa only [nN2] using hsp.2.2.2⟩
       simpa only [nN2] using (by rw[show Z4 I r hr xi0 hF q (Z4 I r hr xi0 hF (-q) o)=o from by simpa only [nN2] using hsp.2.2.2];exact hS')
    rw[<- him]
    exact (P3 l I r hd hr xi0 hmp h6 hF hA hA' (W5 I r hr xi0 hF q) (W5 I r hr xi0 hF (-q)) (fun o hγ=>(Y7 I r hr xi0 hF q hγ).2.2.1) (fun o hγ=>by
     have hγ':Q1 d I o∈Q2 d I r (-(-q)):=by rw[nN2];exact hγ
     exact (Y7 I r hr xi0 hF (-q) hγ').2.2.1)
     (fun o hγ=>(Y7 I r hr xi0 hF q hγ).2.2.2)
     (fun o hγ=>by
      have hγ':Q1 d I o∈Q2 d I r (-(-q)):=by rw[nN2];exact hγ
      simpa only [nN2] using (Y7 I r hr xi0 hF (-q) hγ').2.2.2)
     (fun o hγ=>by rw[(Y7 I r hr xi0 hF q hγ).1])
     (((W5 I r hr xi0 hF q) hS).inter hA) inter_subset_right).symm
   have f4:∫ o in A,‖b (Z4 I r hr xi0 hF q o)‖^2 ∂nuT=∫ o in Q1 d I⁻¹'Q2 d I r q,‖b o‖^2 ∂nuT:=by
    rw[<- s9.map_eq]
    symm
    exact iMp (W5 I r hr xi0 hF q).aemeasurable
     (by rw[s9.map_eq]
         exact (((aSM b).norm.pow 2).mono_measure mIn))
   have h3:∫ o,‖indicator A (fun o=>f (Q4 d I r hr xi0 (-q) (Q1 d I o))*b (Z4 I r hr xi0 hF q o)) o‖^2 ∂nuT ≤
    C^2*∫ o in A,‖b (Z4 I r hr xi0 hF q o)‖^2 ∂nuT:=by
    have h18:(fun o=>‖indicator A (fun o=>f (Q4 d I r hr xi0 (-q) (Q1 d I o))*b (Z4 I r hr xi0 hF q o)) o‖^2)=indicator A (fun o=>‖f (Q4 d I r hr xi0 (-q) (Q1 d I o))*b (Z4 I r hr xi0 hF q o)‖^2):=by
     funext o;by_cases hγ:o∈A <;> simp[hγ]
    rw[h18,iIn hA,<- iCM]
    refine setIntegral_mono_on (by rwa[<- integrable_indicator_iff hA,<- h18]) (?_) hA fun o _=>?_
    . have:IntegrableOn (fun o=>‖b (Z4 I r hr xi0 hF q o)‖^2) A nuT:=((((lpM b).restrict _).comp_measurePreserving s9).norm).integrable_sq
      exact this.const_mul (C^2)
    . rw[nML,mPw]
      exact mLR (pLE (nNN _) (h9 _) 2) (sNN _)
   rw[h1,mPw,h2]
   calc _<=C^2*∫ o in A,‖b (Z4 I r hr xi0 hF q o)‖^2 ∂nuT:=h3
     _=C^2*∫ o in Q1 d I⁻¹'Q2 d I r q,‖b o‖^2 ∂nuT:=by rw[f4]
     _<=C^2*∫ o,‖b o‖^2 ∂nuT:=by
         refine mLL ?_ (sNN C);exact setIntegral_le_integral t6 (fEF fun _=>sNN _)
  nlinarith [nNN ((J4 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 b).toLp _),mNN hC (nNN b)])
lemma B2 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)) (q:Rd d) (f:I->KK) (h7:MBl f) (C:RR) (hC:0<=C) (h9:∀ a,‖f a‖<=C) (b:GH d l I r):(V1 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 b:TG d I->KK) =ᵐ[gM d l I r]
 indicator (Q1 d I⁻¹'Q2 d I r (-q)) (fun o=>f (Q4 d I r hr xi0 (-q) (Q1 d I o))*b (Z4 I r hr xi0 hF q o)) :=
 cTL (J4 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 b)
lemma N9 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)) (q:Rd d) (f:I->KK) (h7:MBl f) (C:RR) (hC:0<=C) (h9:∀ a,‖f a‖<=C):V1 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 ∈
 gG d l I r:=by
 classical
 set Γq:Set (TG d I) :=
  {o | o.1.2∈Q2 d I r q/\o.1.1=Q3 d I r hr xi0 q o.1.2}
 have h369:MSt Γq:=((Z9 I r hF q).measurableSet.preimage (mSn.comp mSb)).inter (mEF (mFs.comp mSb) ((W8 I r hr xi0 hF q).comp (mSn.comp mSb)));let k:TG d I->KK:=indicator Γq (fun o=>f o.1.2);refine ⟨k,(h7.comp (mSn.comp mSb)).indicator h369,⟨C,fun o=>by by_cases h:o∈Γq <;> simp[k,h,h9,hC]⟩,?_,?_,?_⟩
 . intro γ₁ γ₂ h1 h2 w6
   have hγ₁:γ₁∈Γq:=by by_contra h;exact h1 (ion h _)
   have hγ₂:γ₂∈Γq:=by by_contra h;exact h2 (ion h _)
   apply sEt;apply pEx
   . rw[hγ₁.2,hγ₂.2,w6]
   . exact w6
 . intro γ₁ γ₂ h1 h2 v6
   have hγ₁:γ₁∈Γq:=by by_contra h;exact h1 (ion h _)
   have hγ₂:γ₂∈Γq:=by by_contra h;exact h2 (ion h _)
   have h293:=Z6 I r hr xi0 hF hγ₁.1;have h292:=Z6 I r hr xi0 hF hγ₂.1
   have j3:Q4 d I r hr xi0 q γ₁.1.2=Q4 d I r hr xi0 q γ₂.1.2:=by
    apply sEt;rw[<- h293.2.2.1,<- h292.2.2.1,<- hγ₁.2,<- hγ₂.2];exact v6
   have w6:γ₁.1.2=γ₂.1.2:=by
    rw[<- h293.2.2.2.2.1,<- h292.2.2.2.2.1,j3]
   apply sEt;apply pEx
   . rw[hγ₁.2,hγ₂.2,w6]
   . exact w6
 . intro b
   filter_upwards[B2 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 b] with o hγ;rw[hγ]
   by_cases hdom:Q1 d I o∈Q2 d I r (-q)
   . rw[iom (show o∈Q1 d I⁻¹'Q2 d I r (-q) from hdom)]
     have hsp:=Y7 I r hr xi0 hF q hdom;have h99:=Z6 I r hr xi0 hF hdom
     set s₀:{s:Rd d // s+ᵥo.1.2.1∈I}:=⟨(Z4 I r hr xi0 hF q o).1.1,by
      have:=(Z4 I r hr xi0 hF q o).2;rw[hsp.1] at this ⊢;exact this⟩
     rw[tSS s₀]
     . have hη:(⟨s₀.1+ᵥo.1.2.1,s₀.2⟩:I)=Q4 d I r hr xi0 (-q) (Q1 d I o):=by
        apply sEt;change (Z4 I r hr xi0 hF q o).1.1+ᵥo.1.2.1=_;rw[show o.1.2=(Z4 I r hr xi0 hF q o).1.2 from (cAg Prod.snd hsp.1).symm];exact cAg Subtype.val hsp.2.1
       have h774:(⟨(o.1.1 - s₀.1,⟨s₀.1+ᵥo.1.2.1,s₀.2⟩),by
        rw[vVd,sAC];exact o.2⟩:TG d I)∈Γq:=by
        refine ⟨?_,?_⟩
        . change (⟨s₀.1+ᵥo.1.2.1,s₀.2⟩:I)∈Q2 d I r q
          rw[hη];simpa using h99.2.2.2.1
        . change o.1.1 - s₀.1=Q3 d I r hr xi0 q ⟨s₀.1+ᵥo.1.2.1,s₀.2⟩
          rw[hη,show s₀.1=o.1.1+Q3 d I r hr xi0 (-q) (Q1 d I o) from cAg Prod.fst hsp.1];have ht:=h99.2.2.2.2.2;simp only[nN2] at ht;rw[ht];abel
       have h291:(⟨(s₀.1,o.1.2),s₀.2⟩:TG d I)=Z4 I r hr xi0 hF q o:=sEt (pEx rfl (cAg Prod.snd hsp.1).symm);simp only[k];rw[iom h774];change f (Q4 d I r hr xi0 (-q) (Q1 d I o))*b (Z4 I r hr xi0 hF q o)=f ⟨s₀.1+ᵥo.1.2.1,s₀.2⟩*b ⟨(s₀.1,o.1.2),s₀.2⟩;rw[hη,h291]
     . intro s n4
       suffices hnot:(⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by
        rw[vVd,sAC];exact o.2⟩:TG d I)∉Γq by
        simp[k,ion hnot]
       intro q2;have z9:=Z6 I r hr xi0 hF q2.1
       have n5:Q4 d I r hr xi0 q ⟨s.1+ᵥo.1.2.1,s.2⟩=Q1 d I o:=by
        apply sEt;rw[<- z9.2.2.1,<- q2.2,vVd,sAC];rfl
       have ht':Q3 d I r hr xi0 (-q) (Q1 d I o)=-(o.1.1 - s.1):=by
        rw[<- n5,z9.2.2.2.2.2,<- q2.2]
       apply n4;apply sEt;change s.1=(Z4 I r hr xi0 hF q o).1.1;rw[show (Z4 I r hr xi0 hF q o).1.1=o.1.1+Q3 d I r hr xi0 (-q) (Q1 d I o) from cAg Prod.fst hsp.1,ht'];abel
   . rw[ion (show o∉Q1 d I⁻¹'Q2 d I r (-q) from hdom)]
     have j9:∀ s:{s:Rd d // s+ᵥo.1.2.1∈I},k ⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by rw[vVd,sAC];exact o.2⟩*b ⟨(s.1,o.1.2),s.2⟩=0:=fun s=>by
      suffices hnot:(⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by
       rw[vVd,sAC];exact o.2⟩:TG d I)∉Γq by
       simp[k,ion hnot]
      intro q2;have z9:=Z6 I r hr xi0 hF q2.1
      have n5:Q4 d I r hr xi0 q ⟨s.1+ᵥo.1.2.1,s.2⟩=Q1 d I o:=by
       apply sEt;rw[<- z9.2.2.1,<- q2.2,vVd,sAC];rfl
      exact hdom (n5 ▸ z9.2.2.2.1)
     simp[j9]
lemma R4 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)) (q:Rd d) (f:I->KK) (h7:MBl f) (C:RR) (hC:0<=C) (h9:∀ a,‖f a‖<=C):star (V1 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9)=V1 l I r hd hr xi0 hmp h6 hF (-q) (indicator (Q2 d I r (-q)) (fun b=>star (f (Q4 d I r hr xi0 (-q) b)))) ((cSt.measurable.comp (h7.comp (W3 I r hr xi0 hF (-q)))).indicator (Z9 I r hF (-q)).measurableSet)
 C hC (fun b=>by by_cases h:b∈Q2 d I r (-q) <;> simp[h,h9,hC]):=by
 symm
 rw[cSA,cEA];intro x y;set nuT:=gM d l I r;rw[iND,iND];set fStar:I->KK:=indicator (Q2 d I r (-q)) (fun b=>star (f (Q4 d I r hr xi0 (-q) b)));have s6:MBl fStar:=(cSt.measurable.comp (h7.comp (W3 I r hr xi0 hF (-q)))).indicator (Z9 I r hF (-q)).measurableSet
 have p5:∀ b,‖fStar b‖<=C:=fun b=>by
  by_cases h:b∈Q2 d I r (-q) <;> simp[fStar,h,h9,hC]
 have hL:(fun o=>⟪(V1 l I r hd hr xi0 hmp h6 hF (-q) fStar s6 C hC p5 x:TG d I->KK) o,(y:TG d I->KK) o⟫_KK) =ᵐ[nuT]
  indicator (Q1 d I⁻¹'Q2 d I r q) (fun o=>f (Q1 d I o)*star (x (Z4 I r hr xi0 hF (-q) o))*y o):=by
  filter_upwards[B2 l I r hd hr xi0 hmp h6 hF (-q) fStar s6 C hC p5 x] with o hγ;rw[hγ];simp only[nN2]
  by_cases hdom:Q1 d I o∈Q2 d I r q
  . have p1:o∈Q1 d I⁻¹'Q2 d I r q:=hdom
    rw[iom p1,iom p1];have hsp:=Z6 I r hr xi0 hF hdom;have q2:Q4 d I r hr xi0 q (Q1 d I o)∈Q2 d I r (-q):=hsp.2.2.2.1;simp only[fStar];rw[iom q2,hsp.2.2.2.2.1,rIA];simp only[sR1,sMl2,sSt];ring
  . have p1:o∉Q1 d I⁻¹'Q2 d I r q:=hdom
    simp[ion p1]
 have hR:(fun o=>⟪(x:TG d I->KK) o,(V1 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 y:TG d I->KK) o⟫_KK) =ᵐ[nuT]
  indicator (Q1 d I⁻¹'Q2 d I r (-q)) (fun o=>f (Q4 d I r hr xi0 (-q) (Q1 d I o))*star (x o)*y (Z4 I r hr xi0 hF q o)):=by
  filter_upwards[B2 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 y] with o hγ;rw[hγ]
  by_cases hdom:o∈Q1 d I⁻¹'Q2 d I r (-q)
  . rw[iom hdom,iom hdom,rIA]
    simp only[sR1];ring
  . simp[ion hdom]
 rw[iCA hL,iCA hR,iIn ((Z9 I r hF q).measurableSet.preimage (Y4 I)),iIn ((Z9 I r hF (-q)).measurableSet.preimage (Y4 I))]
 symm
 rw[<- Q87 l I r hd hr xi0 hmp h6 hF q (fun o=>f (Q1 d I o)*star (x (Z4 I r hr xi0 hF (-q) o))*y o)]
 refine setIntegral_congr_fun ((Z9 I r hF (-q)).measurableSet.preimage (Y4 I)) fun o hγ=>?_
 have hsp:=Y7 I r hr xi0 hF q hγ;rw[hsp.2.1,hsp.2.2.2]
def X1 (f:I->KK) (h7:MBl f) (C:RR) (hC:0<=C) (h9:∀ a,‖f a‖<=C):GH d l I r →L[KK] GH d l I r:=Q29 (fun o=>f (Q1 d I o)) (h7.comp (Y4 I)) C hC (fun o=>h9 _)
def X6 (f:I->KK) (h7:MBl f) (C:RR) (hC:0<=C) (h9:∀ a,‖f a‖<=C):GH d l I r →L[KK] GH d l I r:=Q29 (fun o=>f o.1.2) (h7.comp (mSn.comp mSb)) C hC (fun o=>h9 _)
lemma G6 (f:I->KK) (h7:MBl f) (C:RR) (hC:0<=C) (h9:∀ a,‖f a‖<=C):X1 l I r f h7 C hC h9∈gG d l I r:=by
 let k:TG d I->KK:=indicator (K4 d I) (fun o=>f o.1.2);refine ⟨k,(h7.comp (mSn.comp mSb)).indicator (P0 I),⟨C,fun o=>by by_cases h:o∈K4 d I <;> simp[k,h,h9,hC]⟩,?_,?_,?_⟩
 . intro γ₁ γ₂ h1 h2 w6
   have hγ₁:γ₁.1.1=0:=by by_contra h;exact h1 (ion (show γ₁∉K4 d I from h) _)
   have hγ₂:γ₂.1.1=0:=by by_contra h;exact h2 (ion (show γ₂∉K4 d I from h) _)
   exact sEt (pEx (hγ₁.trans hγ₂.symm) w6)
 . intro γ₁ γ₂ h1 h2 v6
   have hγ₁:γ₁.1.1=0:=by by_contra h;exact h1 (ion (show γ₁∉K4 d I from h) _)
   have hγ₂:γ₂.1.1=0:=by by_contra h;exact h2 (ion (show γ₂∉K4 d I from h) _)
   rw[hγ₁,hγ₂,zero_vadd,zero_vadd] at v6;exact sEt (pEx (hγ₁.trans hγ₂.symm) (sEt v6))
 . intro b
   filter_upwards[J1 (ν:=gM d l I r) (fun o=>f (Q1 d I o)) (h7.comp (Y4 I)) C hC (fun o=>h9 _) b] with o hγ;simp only[X1];rw[hγ];set s₀:{s:Rd d // s+ᵥo.1.2.1∈I}:=⟨o.1.1,o.2⟩;rw[tSS s₀]
   . have q2:(⟨(o.1.1 - s₀.1,⟨s₀.1+ᵥo.1.2.1,s₀.2⟩),by
      rw[vVd,sAC];exact o.2⟩:TG d I)∈K4 d I:=by
      simp[K4,s₀]
     simp only[k];rw[iom q2];rfl
   . intro s n4
     suffices hnot:(⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by
      rw[vVd,sAC];exact o.2⟩:TG d I)∉K4 d I by
      simp[k,ion hnot]
     intro q2;simp only[K4,mSO,sub_eq_zero] at q2;exact n4 (sEt q2.symm)
lemma Q42 (hr:0 < r) (xi0:I) (hmp:Hmp d l) (hF:IOE (fB d I r)) (f:I->KK) (h7:MBl f) (C:RR) (hC:0<=C) (h9:∀ a,‖f a‖<=C):W2 l I r hr xi0 hmp hF (X1 l I r f h7 C hC h9)=X6 l I r f h7 C hC h9:=by
 have s3:=W6 l I r hr xi0 hmp hF
 ext1 b
 apply lpE;have v3:star (X1 (d:=d) l I r f h7 C hC h9)=X1 (d:=d) l I r (fun a=>star (f a)) (cSt.measurable.comp h7) C hC (fun a=>by simpa using h9 a):=Q59 _ _ C hC _
 rw[B9,v3];filter_upwards[G4 l I r hr xi0 hmp hF _,s3.quasiMeasurePreserving.ae_eq_comp (J1 (ν:=gM d l I r) (fun o=>star (f (Q1 d I o))) ((cSt.measurable.comp h7).comp (Y4 I)) C hC (fun o=>by simpa using h9 _) (K5 l I r hr xi0 hmp hF b)),s3.quasiMeasurePreserving.ae_eq_comp (G4 l I r hr xi0 hmp hF b),J1 (ν:=gM d l I r) (fun o=>f o.1.2) (h7.comp (mSn.comp mSb)) C hC (fun o=>h9 _) b] with o h1 h2 h3 h4
 simp only[Function.comp_apply,X1,X6] at h1 h2 h3 h4 ⊢;rw[V3] at h3;rw[h1,h2,h3,h4,sMl2,sSt,sSt];congr 1;apply cAg f;apply sEt;change (-o.1.1)+ᵥ(o.1.1+ᵥo.1.2.1)=o.1.2.1;exact nVV o.1.1 o.1.2.1
lemma M0 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)) (f:I->KK) (h7:MBl f) (C:RR) (hC:0<=C) (h9:∀ a,‖f a‖<=C):X1 l I r f h7 C hC h9 (X8 l I r hd hr xi0 hmp h6 hF)=X6 l I r f h7 C hC h9 (X8 l I r hd hr xi0 hmp h6 hF):=by
 apply lpE;filter_upwards[J1 (ν:=gM d l I r) (fun o=>f (Q1 d I o)) (h7.comp (Y4 I)) C hC (fun o=>h9 _) (X8 l I r hd hr xi0 hmp h6 hF),J1 (ν:=gM d l I r) (fun o=>f o.1.2) (h7.comp (mSn.comp mSb)) C hC (fun o=>h9 _) (X8 l I r hd hr xi0 hmp h6 hF),G9 l I r hd hr xi0 hmp h6 hF] with o h1 h2 h3;simp only[X1,X6];rw[h1,h2,h3]
 by_cases hγ:o∈K4 d I
 . have v6:Q1 d I o=o.1.2:=by
    apply sEt;change o.1.1+ᵥo.1.2.1=o.1.2.1;rw[show o.1.1=0 from hγ,zero_vadd]
   rw[v6]
 . simp[ion hγ]
lemma Q54 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r))
 {T:GH d l I r →L[KK] GH d l I r}
 {k:TG d I->KK}
 (k2:∀ a:GH d l I r,(T a:TG d I->KK) =ᵐ[gM d l I r] fun o =>
  ∑' s:{s:Rd d // s+ᵥo.1.2.1∈I},k ⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by
   rw[vVd,sAC];exact o.2⟩ *
   a ⟨(s.1,o.1.2),s.2⟩) :
 (T (X8 l I r hd hr xi0 hmp h6 hF):TG d I->KK)
  =ᵐ[gM d l I r] fun o=>k o*(F9 d l I r:KK):=by
 filter_upwards[k2 (X8 l I r hd hr xi0 hmp h6 hF),P6 l I r hd hr xi0 hmp h6 hF (G9 l I r hd hr xi0 hmp h6 hF)] with o hT hfib;rw[hT];set s₀:{s:Rd d // s+ᵥo.1.2.1∈I}:=⟨0,by simpa using o.1.2.2⟩
 rw[tSS s₀]
 . rw[hfib s₀,iom (show (⟨(s₀.1,o.1.2),s₀.2⟩:TG d I)∈K4 d I from rfl)]
   congr 1;apply cAg k;apply sEt;apply pEx
   . simp[s₀]
   . apply sEt;simp[s₀]
 . intro s hs
   rw[hfib s,ion]
   . simp
   . intro q2;exact hs (sEt q2)
def X5 (hr:0 < r) (xi0:I) (hF:IOE (fB d I r)) (k:TG d I->KK) (n:ℕ):I->KK:=indicator (S2 d I r hr xi0 n) fun a =>
 open Classical in
 if h:a∈Q2 d I r (Z2 d n) then
  k ⟨(Q3 d I r hr xi0 (Z2 d n) a,a),by
   rw[(Z6 I r hr xi0 hF h).2.2.1];exact (Q4 d I r hr xi0 (Z2 d n) a).2⟩
 else 0
lemma G7 (hr:0 < r) (xi0:I) (h6:IsClosed I) (hF:IOE (fB d I r))
 {k:TG d I->KK} (q0:MBl k) (n:ℕ) :
 MBl (X5 I r hr xi0 hF k n):=by
 classical
 refine Measurable.indicator ?_ (R8 I r hr xi0 hF n);have h54:=(Z9 I r hF (Z2 d n)).measurableSet;have u0:MSt {p:(Rd d)×I | p.1+ᵥp.2.1∈I}:=(cVA.measurable.comp (mFs.prodMk (mSb.comp mSn)))
  h6.measurableSet
 let kExt:(Rd d)×I->KK:=fun p =>
  if h:p.1+ᵥp.2.1∈I then k ⟨p,h⟩ else 0
 have h495:MBl kExt:=by
  intro S hS
  have b4:kExt⁻¹'S=((Subtype.val:TG d I->(Rd d)×I) '' (k⁻¹'S))∪(if (0:KK)∈S then {p:(Rd d)×I | p.1+ᵥp.2.1∈I}ᶜ else ∅):=by
   ext p;simp only[mPI,Set.mem_union,mIm,kExt]
   by_cases h:p.1+ᵥp.2.1∈I
   . rw[dif_pos h];constructor
     . intro hs;exact Or.inl ⟨⟨p,h⟩,hs,rfl⟩
     . rintro (⟨⟨p',h'⟩,hs,rfl⟩ | b6)
       . exact hs
       . split_ifs at b6 with h0
         . exact absurd h b6
         . exact False.elim b6
   . rw[dif_neg h];constructor
     . intro hs;right;rw[if_pos hs];exact h
     . rintro (⟨⟨p',h'⟩,_,rfl⟩ | h2)
       . exact absurd h' h
       . split_ifs at h2 with hm
         . exact hm
         . exact False.elim h2
  rw[b4]
  refine MeasurableSet.union ((meS u0).measurableSet_image.mpr (q0 hS)) ?_
  split_ifs
  . exact u0.compl
  . exact MeasurableSet.empty
 have heq:(fun a:I =>
  if h:a∈Q2 d I r (Z2 d n) then
   k ⟨(Q3 d I r hr xi0 (Z2 d n) a,a),by
    rw[(Z6 I r hr xi0 hF h).2.2.1];exact (Q4 d I r hr xi0 (Z2 d n) a).2⟩
  else 0) =
  indicator (Q2 d I r (Z2 d n)) (fun a=>kExt (Q3 d I r hr xi0 (Z2 d n) a,a)):=by
  funext a;by_cases h:a∈Q2 d I r (Z2 d n)
  . simp only[iom h,dif_pos h,kExt]
    have q2:Q3 d I r hr xi0 (Z2 d n) a+ᵥa.1∈I:=by
     rw[(Z6 I r hr xi0 hF h).2.2.1];exact (Q4 d I r hr xi0 (Z2 d n) a).2
    rw[dif_pos q2]
  . simp[ion h,dif_neg h]
 rw[heq];exact (h495.comp ((W8 I r hr xi0 hF (Z2 d n)).prodMk mId)).indicator h54
lemma F6 (hr:0 < r) (xi0:I) (hF:IOE (fB d I r))
 {k:TG d I->KK} {C:RR} (hC:0<=C) (q4:∀ o,‖k o‖<=C)
 (n:ℕ) (a:I):‖X5 I r hr xi0 hF k n a‖<=C:=by
 by_cases h1:a∈S2 d I r hr xi0 n
 . simp only[X5,iom h1]
   split_ifs
   . exact q4 _
   . simp[hC]
 . simp[X5,ion h1,hC]
def Y3 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r))
 {k:TG d I->KK} (q0:MBl k)
 {C:RR} (hC:0<=C) (q4:∀ o,‖k o‖<=C) (n:ℕ) :
 GH d l I r →L[KK] GH d l I r :=
 V1 l I r hd hr xi0 hmp h6 hF (Z2 d n) (X5 I r hr xi0 hF k n) (G7 I r hr xi0 h6 hF q0 n) C hC (F6 I r hr xi0 hF hC q4 n)
lemma R3 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r))
 {T:GH d l I r →L[KK] GH d l I r}
 {k:TG d I->KK}
 (q0:MBl k) {C:RR} (hC:0<=C) (q4:∀ o,‖k o‖<=C)
 (k4:∀ γ₁ γ₂:TG d I,k γ₁≠0->k γ₂≠0 →
  γ₁.1.1+ᵥγ₁.1.2.1=γ₂.1.1+ᵥγ₂.1.2.1->γ₁=γ₂)
 (k2:∀ a:GH d l I r,(T a:TG d I->KK) =ᵐ[gM d l I r] fun o =>
  ∑' s:{s:Rd d // s+ᵥo.1.2.1∈I},k ⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by
   rw[vVd,sAC];exact o.2⟩ *
   a ⟨(s.1,o.1.2),s.2⟩)
 (x:GH d l I r) :
 ∀ᵐ o ∂(gM d l I r),(∀ n m,n≠m → (Y3 l I r hd hr xi0 hmp h6 hF q0 hC q4 n x:TG d I->KK) o≠0 → (Y3 l I r hd hr xi0 hmp h6 hF q0 hC q4 m x:TG d I->KK) o=0) ∧ (T x:TG d I->KK) o=∑' n:ℕ,(Y3 l I r hd hr xi0 hmp h6 hF q0 hC q4 n x:TG d I->KK) o:=by
 set nuT:=gM d l I r;set f_n:=X5 I r hr xi0 hF k;set T_n:=Y3 l I r hd hr xi0 hmp h6 hF q0 hC q4;have hall:∀ᵐ o ∂nuT,∀ n:ℕ,(T_n n x:TG d I->KK) o=indicator (Q1 d I⁻¹'Q2 d I r (-Z2 d n)) (fun o=>f_n n (Q4 d I r hr xi0 (-Z2 d n) (Q1 d I o))*x (Z4 I r hr xi0 hF (Z2 d n) o)) o:=aeA.mpr fun n=>B2 l I r hd hr xi0 hmp h6 hF (Z2 d n) (f_n n) (G7 I r hr xi0 h6 hF q0 n) C hC (F6 I r hr xi0 hF hC q4 n) x;filter_upwards[k2 x,hall] with o hTx hTnx
 have v0:∀ n:ℕ,(T_n n x:TG d I->KK) o=∑' s:{s:Rd d // s+ᵥo.1.2.1∈I},(indicator (W0 d I r hr xi0 n) k
  ⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by rw[vVd,sAC];exact o.2⟩) *
  x ⟨(s.1,o.1.2),s.2⟩:=by
  intro n;rw[hTnx n]
  by_cases hdom:Q1 d I o∈Q2 d I r (-Z2 d n)
  . rw[iom (show o∈Q1 d I⁻¹'Q2 d I r (-Z2 d n) from hdom)]
    have hsp:=Y7 I r hr xi0 hF (Z2 d n) hdom;have h99:=Z6 I r hr xi0 hF hdom
    set s₀:{s:Rd d // s+ᵥo.1.2.1∈I}:=⟨(Z4 I r hr xi0 hF (Z2 d n) o).1.1,by
     have:=(Z4 I r hr xi0 hF (Z2 d n) o).2;rw[hsp.1] at this ⊢;exact this⟩
    rw[tSS s₀]
    . have hη:(⟨s₀.1+ᵥo.1.2.1,s₀.2⟩:I)=Q4 d I r hr xi0 (-Z2 d n) (Q1 d I o):=by
       apply sEt;change (Z4 I r hr xi0 hF (Z2 d n) o).1.1+ᵥo.1.2.1=_;rw[show o.1.2=(Z4 I r hr xi0 hF (Z2 d n) o).1.2 from (cAg Prod.snd hsp.1).symm];exact cAg Subtype.val hsp.2.1
      have h291:(⟨(s₀.1,o.1.2),s₀.2⟩:TG d I)=Z4 I r hr xi0 hF (Z2 d n) o:=sEt (pEx rfl (cAg Prod.snd hsp.1).symm)
      have h213:o.1.1 - s₀.1=Q3 d I r hr xi0 (Z2 d n) (Q4 d I r hr xi0 (-Z2 d n) (Q1 d I o)):=by
       rw[show s₀.1=o.1.1+Q3 d I r hr xi0 (-Z2 d n) (Q1 d I o) from cAg Prod.fst hsp.1];have ht:=h99.2.2.2.2.2;simp only[nN2] at ht;rw[ht];abel
      rw[h291];congr 1
      by_cases hpd:Q4 d I r hr xi0 (-Z2 d n) (Q1 d I o)∈S2 d I r hr xi0 n
      . have h112:(⟨(o.1.1 - s₀.1,⟨s₀.1+ᵥo.1.2.1,s₀.2⟩),by
         rw[vVd,sAC];exact o.2⟩:TG d I)∈W0 d I r hr xi0 n:=by
         refine ⟨?_,?_⟩
         . change (⟨s₀.1+ᵥo.1.2.1,s₀.2⟩:I)∈S2 d I r hr xi0 n;rw[hη];exact hpd
         . change o.1.1 - s₀.1=Q3 d I r hr xi0 (Z2 d n) ⟨s₀.1+ᵥo.1.2.1,s₀.2⟩
           rw[hη];exact h213
        simp only[f_n,X5];rw[iom h112,iom hpd,dif_pos hpd.1];congr 1;exact sEt (pEx h213.symm hη.symm)
      . have h312:(⟨(o.1.1 - s₀.1,⟨s₀.1+ᵥo.1.2.1,s₀.2⟩),by
         rw[vVd,sAC];exact o.2⟩:TG d I)∉W0 d I r hr xi0 n:=by
         intro q2;have h1:(⟨s₀.1+ᵥo.1.2.1,s₀.2⟩:I)∈S2 d I r hr xi0 n:=q2.1;rw[hη] at h1;exact hpd h1
        simp only[f_n,X5];rw[ion h312,ion hpd]
    . intro s n4
      suffices hnot:(⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by
       rw[vVd,sAC];exact o.2⟩:TG d I)∉W0 d I r hr xi0 n by
       simp[ion hnot]
      intro q2;have z9:=Z6 I r hr xi0 hF q2.1.1
      have n5:Q4 d I r hr xi0 (Z2 d n) ⟨s.1+ᵥo.1.2.1,s.2⟩=Q1 d I o:=by
       apply sEt;rw[<- z9.2.2.1,<- q2.2,vVd,sAC];rfl
      have ht':Q3 d I r hr xi0 (-Z2 d n) (Q1 d I o)=-(o.1.1 - s.1):=by
       rw[<- n5,z9.2.2.2.2.2,<- q2.2]
      apply n4;apply sEt;change s.1=(Z4 I r hr xi0 hF (Z2 d n) o).1.1;rw[show (Z4 I r hr xi0 hF (Z2 d n) o).1.1=o.1.1+Q3 d I r hr xi0 (-Z2 d n) (Q1 d I o) from cAg Prod.fst hsp.1,ht'];abel
  . rw[ion (show o∉Q1 d I⁻¹'Q2 d I r (-Z2 d n) from hdom)]
    have j9:∀ s:{s:Rd d // s+ᵥo.1.2.1∈I},(indicator (W0 d I r hr xi0 n) k
     ⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by rw[vVd,sAC];exact o.2⟩) *
     x ⟨(s.1,o.1.2),s.2⟩=0:=fun s=>by
     suffices hnot:(⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by
      rw[vVd,sAC];exact o.2⟩:TG d I)∉W0 d I r hr xi0 n by
      simp[ion hnot]
     intro q2;have z9:=Z6 I r hr xi0 hF q2.1.1
     have n5:Q4 d I r hr xi0 (Z2 d n) ⟨s.1+ᵥo.1.2.1,s.2⟩=Q1 d I o:=by
      apply sEt;rw[<- z9.2.2.1,<- q2.2,vVd,sAC];rfl
     exact hdom (n5 ▸ z9.2.2.2.1)
    simp[j9]
 by_cases hex:∃ s:{s:Rd d // s+ᵥo.1.2.1∈I},k ⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by rw[vVd,sAC];exact o.2⟩≠0
 . rcases hex with ⟨s₀,hs₀⟩
   set γ₀:TG d I:=⟨(o.1.1 - s₀.1,⟨s₀.1+ᵥo.1.2.1,s₀.2⟩),by rw[vVd,sAC];exact o.2⟩
   have p0:∀ s:{s:Rd d // s+ᵥo.1.2.1∈I},s≠s₀ →
    k ⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by rw[vVd,sAC];exact o.2⟩=0:=by
    intro s hs;by_contra hne;have heq:=k4 _ γ₀ hne hs₀ (by simp[γ₀,vVd,sAC]);have h1:o.1.1 - s.1=o.1.1 - s₀.1:=cAg (fun g:TG d I=>g.1.1) heq
    exact hs (sEt (by
     have:s.1=s₀.1:=by
      have:=cAg (fun v=>o.1.1 - v) h1;simpa using this
     exact this))
   have n7:γ₀∈⋃ n,W0 d I r hr xi0 n:=by rw[P1 I r hr xi0 hF];trivial
   rcases mIU.mp n7 with ⟨n₀,hn0⟩
   have h86:∀ n:ℕ,(T_n n x:TG d I->KK) o=if n=n₀ then k γ₀*x ⟨(s₀.1,o.1.2),s₀.2⟩ else 0:=by
    intro n;rw[v0 n,tSS s₀]
    . split_ifs with hnn
      . subst hnn;rw[iom hn0]
      . rw[ion (dLf.mp (L5 I r hr xi0 (Ne.symm hnn)) hn0),zMl]
    . intro s hs
      have h0:=p0 s hs
      by_cases hm:(⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by rw[vVd,sAC];exact o.2⟩:TG d I)∈W0 d I r hr xi0 n
      . rw[iom hm,h0,zMl]
      . rw[ion hm,zMl]
   refine ⟨fun n m hnm h110=>?_,?_⟩
   . rw[h86 n] at h110
     have hnn:n=n₀:=by by_contra h;exact h110 (by simp[h])
     rw[h86 m,if_neg (hnn ▸ hnm.symm)]
   . rw[hTx,tSS s₀ (fun s hs=>by rw[p0 s hs,zMl])]
     simp_rw[h86,tsum_ite_eq];rfl
 . push Not at hex
   have h727:∀ n:ℕ,(T_n n x:TG d I->KK) o=0:=fun n=>by
    rw[v0 n]
    have j9:∀ s:{s:Rd d // s+ᵥo.1.2.1∈I},(indicator (W0 d I r hr xi0 n) k
     ⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by rw[vVd,sAC];exact o.2⟩) *
     x ⟨(s.1,o.1.2),s.2⟩=0:=fun s=>by
     by_cases hm:(⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by rw[vVd,sAC];exact o.2⟩:TG d I)∈W0 d I r hr xi0 n
     . rw[iom hm,hex s,zMl]
     . rw[ion hm,zMl]
    simp[j9]
   exact ⟨fun n m _ hn=>absurd (h727 n) hn,by rw[hTx];simp[hex,h727]⟩
lemma M4 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r))
 {k:TG d I->KK}
 (q0:MBl k) {C:RR} (hC:0<=C) (q4:∀ o,‖k o‖<=C)
 (k7:∀ γ₁ γ₂:TG d I,k γ₁≠0->k γ₂≠0->γ₁.1.2=γ₂.1.2->γ₁=γ₂)
 (x:GH d l I r) :
 ∀ᵐ o ∂(gM d l I r),(∀ n m,n≠m → ((star (Y3 l I r hd hr xi0 hmp h6 hF q0 hC q4 n)) x:TG d I->KK) o≠0 → ((star (Y3 l I r hd hr xi0 hmp h6 hF q0 hC q4 m)) x:TG d I->KK) o=0) ∧ (∑' s:{s:Rd d // s+ᵥo.1.2.1∈I},star (k (Z1 d I ⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by
  rw[vVd,sAC];exact o.2⟩)) *
  x ⟨(s.1,o.1.2),s.2⟩) =
  ∑' n:ℕ,((star (Y3 l I r hd hr xi0 hmp h6 hF q0 hC q4 n)) x:TG d I->KK) o:=by
 set nuT:=gM d l I r;set f_n:=X5 I r hr xi0 hF k;set T_n:=Y3 l I r hd hr xi0 hmp h6 hF q0 hC q4;let kStar:TG d I->KK:=fun o=>star (k (Z1 d I o))
 have hall:∀ᵐ o ∂nuT,∀ n:ℕ,((star (T_n n)) x:TG d I->KK) o=indicator (Q1 d I⁻¹'Q2 d I r (Z2 d n)) (fun o=>indicator (Q2 d I r (-Z2 d n)) (fun a=>star (f_n n (Q4 d I r hr xi0 (-Z2 d n) a))) (Q4 d I r hr xi0 (Z2 d n) (Q1 d I o))*x (Z4 I r hr xi0 hF (-Z2 d n) o)) o:=by
  refine aeA.mpr fun n=>?_
  simp only[T_n,Y3];rw[R4];filter_upwards[B2 l I r hd hr xi0 hmp h6 hF (-Z2 d n) _ _ C hC _ x] with o hγ;simpa only [nN2] using hγ
 filter_upwards[hall] with o h899
 have v0:∀ n:ℕ,((star (T_n n)) x:TG d I->KK) o=∑' s:{s:Rd d // s+ᵥo.1.2.1∈I},(indicator (Z1 d I⁻¹'W0 d I r hr xi0 n) kStar
  ⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by rw[vVd,sAC];exact o.2⟩) *
  x ⟨(s.1,o.1.2),s.2⟩:=by
  intro n;rw[h899 n]
  by_cases hdom:Q1 d I o∈Q2 d I r (Z2 d n)
  . rw[iom (show o∈Q1 d I⁻¹'Q2 d I r (Z2 d n) from hdom)]
    have p1:Q1 d I o∈Q2 d I r (-(-Z2 d n)):=by simpa using hdom
    have hsp:=Y7 I r hr xi0 hF (-Z2 d n) p1;have h99:=Z6 I r hr xi0 hF hdom
    set s₀:{s:Rd d // s+ᵥo.1.2.1∈I}:=⟨(Z4 I r hr xi0 hF (-Z2 d n) o).1.1,by
     have:=(Z4 I r hr xi0 hF (-Z2 d n) o).2;rw[hsp.1] at this ⊢;exact this⟩
    rw[tSS s₀]
    . have h291:(⟨(s₀.1,o.1.2),s₀.2⟩:TG d I)=Z4 I r hr xi0 hF (-Z2 d n) o:=sEt (pEx rfl (cAg Prod.snd hsp.1).symm)
      rw[h291];congr 1;set γ_diff:TG d I:=⟨(o.1.1 - s₀.1,⟨s₀.1+ᵥo.1.2.1,s₀.2⟩),by rw[vVd,sAC];exact o.2⟩
      have p7:Z1 d I γ_diff=⟨(Q3 d I r hr xi0 (Z2 d n) (Q1 d I o),Q1 d I o),by
       rw[h99.2.2.1];exact (Q4 d I r hr xi0 (Z2 d n) (Q1 d I o)).2⟩:=by
       apply sEt;apply pEx
       . change -(o.1.1 - s₀.1)=Q3 d I r hr xi0 (Z2 d n) (Q1 d I o)
         have hs0:s₀.1=o.1.1+Q3 d I r hr xi0 (Z2 d n) (Q1 d I o):=by
          have h1:=cAg Prod.fst hsp.1;simp only[nN2] at h1;exact h1
         rw[hs0];abel
       . apply sEt;simp[Z1,γ_diff,Q1,vVd,sAC]
      rw[iom h99.2.2.2.1,h99.2.2.2.2.1]
      by_cases hpd:Q1 d I o∈S2 d I r hr xi0 n
      . have h112:γ_diff∈Z1 d I⁻¹'W0 d I r hr xi0 n:=by
         change Z1 d I γ_diff∈W0 d I r hr xi0 n;rw[p7];exact ⟨hpd,rfl⟩
        simp only[f_n,X5,kStar];rw[iom h112,iom hpd,dif_pos hdom,p7]
      . have h312:γ_diff∉Z1 d I⁻¹'W0 d I r hr xi0 n:=by
         intro hm;change Z1 d I γ_diff∈W0 d I r hr xi0 n at hm;rw[p7] at hm;exact hpd hm.1
        simp only[f_n,X5];rw[ion h312,ion hpd,star_zero]
    . intro s n4
      suffices hnot:(⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by
       rw[vVd,sAC];exact o.2⟩:TG d I) ∉
       Z1 d I⁻¹'W0 d I r hr xi0 n by
       simp[ion hnot]
      intro q2;change Z1 d I _∈W0 d I r hr xi0 n at q2
      have ht:-(o.1.1 - s.1)=Q3 d I r hr xi0 (Z2 d n) (Q1 d I o):=by
       have h2:=q2.2;simp only[Z1] at h2
       convert h2 using 2;apply sEt;simp[Q1,vVd,sAC]
      apply n4;apply sEt;change s.1=(Z4 I r hr xi0 hF (-Z2 d n) o).1.1
      have hs0:(Z4 I r hr xi0 hF (-Z2 d n) o).1.1=o.1.1+Q3 d I r hr xi0 (Z2 d n) (Q1 d I o):=by
       have h1:=cAg Prod.fst hsp.1;simp only[nN2] at h1;exact h1
      rw[hs0,<- ht];abel
  . rw[ion (show o∉Q1 d I⁻¹'Q2 d I r (Z2 d n) from hdom)]
    have j9:∀ s:{s:Rd d // s+ᵥo.1.2.1∈I},(indicator (Z1 d I⁻¹'W0 d I r hr xi0 n) kStar
     ⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by rw[vVd,sAC];exact o.2⟩) *
     x ⟨(s.1,o.1.2),s.2⟩=0:=fun s=>by
     suffices hnot:(⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by
      rw[vVd,sAC];exact o.2⟩:TG d I) ∉
      Z1 d I⁻¹'W0 d I r hr xi0 n by
      simp[ion hnot]
     intro q2;change Z1 d I _∈W0 d I r hr xi0 n at q2
     have w6:(Z1 d I ⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by
      rw[vVd,sAC];exact o.2⟩).1.2=Q1 d I o:=by
      apply sEt;simp[Z1,Q1,vVd,sAC]
     exact hdom (w6 ▸ q2.1.1)
    simp[j9]
 by_cases hex:∃ s:{s:Rd d // s+ᵥo.1.2.1∈I},kStar ⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by rw[vVd,sAC];exact o.2⟩≠0
 . rcases hex with ⟨s₀,hs₀⟩
   set γ₀:TG d I:=⟨(o.1.1 - s₀.1,⟨s₀.1+ᵥo.1.2.1,s₀.2⟩),by rw[vVd,sAC];exact o.2⟩
   have p0:∀ s:{s:Rd d // s+ᵥo.1.2.1∈I},s≠s₀ →
    kStar ⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by rw[vVd,sAC];exact o.2⟩=0:=by
    intro s hs;by_contra hne;set γs:TG d I:=⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by rw[vVd,sAC];exact o.2⟩
    have h866:k (Z1 d I γs)≠0:=fun h=>hne (by simp[kStar,γs,h]);have h865:k (Z1 d I γ₀)≠0:=fun h=>hs₀ (by simp[kStar,h])
    have m2:(Z1 d I γs).1.2=(Z1 d I γ₀).1.2:=by
     apply sEt;simp[Z1,γs,γ₀,vVd,sAC]
    have heq:=k7 _ _ h866 h865 m2;have y7:=cAg (Z1 d I) heq;rw[V3,V3] at y7;have h1:o.1.1 - s.1=o.1.1 - s₀.1:=cAg (fun g:TG d I=>g.1.1) y7;exact hs (sEt (by have:=cAg (fun v=>o.1.1 - v) h1;simpa using this))
   have n7:Z1 d I γ₀∈⋃ n,W0 d I r hr xi0 n:=by
    rw[P1 I r hr xi0 hF];trivial
   rcases mIU.mp n7 with ⟨n₀,hn0⟩
   have h87:∀ n:ℕ,((star (T_n n)) x:TG d I->KK) o=if n=n₀ then kStar γ₀*x ⟨(s₀.1,o.1.2),s₀.2⟩ else 0:=by
    intro n;rw[v0 n,tSS s₀]
    . split_ifs with hnn
      . subst hnn
        rw[iom (show γ₀∈Z1 d I⁻¹'W0 d I r hr xi0 n from hn0)]
      . rw[ion (show γ₀∉Z1 d I⁻¹'W0 d I r hr xi0 n from
         dLf.mp (L5 I r hr xi0 (Ne.symm hnn)) hn0),zMl]
    . intro s hs
      have h0:=p0 s hs;set γs:TG d I:=⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by rw[vVd,sAC];exact o.2⟩
      by_cases hm:γs∈Z1 d I⁻¹'W0 d I r hr xi0 n
      . rw[iom hm,h0,zMl]
      . rw[ion hm,zMl]
   refine ⟨fun n m hnm h110=>?_,?_⟩
   . rw[h87 n] at h110
     have hnn:n=n₀:=by by_contra h;exact h110 (by simp[h])
     rw[h87 m,if_neg (hnn ▸ hnm.symm)]
   . change ∑' s:{s:Rd d // s+ᵥo.1.2.1∈I},kStar ⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by rw[vVd,sAC];exact o.2⟩*x ⟨(s.1,o.1.2),s.2⟩=_
     rw[tSS s₀ (fun s hs=>by rw[p0 s hs,zMl])]
     simp_rw[h87,tsum_ite_eq];rfl
 . push Not at hex
   have h728:∀ n:ℕ,((star (T_n n)) x:TG d I->KK) o=0:=fun n=>by
    rw[v0 n]
    have j9:∀ s:{s:Rd d // s+ᵥo.1.2.1∈I},(indicator (Z1 d I⁻¹'W0 d I r hr xi0 n) kStar
     ⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by rw[vVd,sAC];exact o.2⟩) *
     x ⟨(s.1,o.1.2),s.2⟩=0:=fun s=>by
     set γs:TG d I:=⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by rw[vVd,sAC];exact o.2⟩
     by_cases hm:γs∈Z1 d I⁻¹'W0 d I r hr xi0 n
     . rw[iom hm,hex s,zMl]
     . rw[ion hm,zMl]
    simp[j9]
   refine ⟨fun n m _ hn=>absurd (h728 n) hn,?_⟩;change ∑' s:{s:Rd d // s+ᵥo.1.2.1∈I},kStar ⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by rw[vVd,sAC];exact o.2⟩*x ⟨(s.1,o.1.2),s.2⟩=_
   simp[hex,h728]
lemma Q13 {a:Type*} [MeasurableSpace a] {b:Measure a} (u:ℕ->Lp KK 2 b) (N:ℕ):(∑ n∈Finset.range N,u n:Lp KK 2 b) =ᵐ[b] fun x=>∑ n∈Finset.range N,(u n:a->KK) x:=by
 induction N with
 | zero =>
  filter_upwards[lpZ KK 2 b] with x hx;simpa using hx
 | succ N ih =>
  rw[Finset.sum_range_succ];filter_upwards[lpA (∑ n∈Finset.range N,u n) (u N),ih] with x h1 h2;simp only[pAA] at h1;rw[h1,h2,Finset.sum_range_succ]
lemma Q39 {a:Type*} [MeasurableSpace a] {b:Measure a} (y:Lp KK 2 b) (u:ℕ->Lp KK 2 b) (hpt:∀ᵐ x ∂b,(∀ n m,n≠m->(u n:a->KK) x≠0->(u m:a->KK) x=0) ∧ (y:a->KK) x=∑' n:ℕ,(u n:a->KK) x):Tendsto (fun N:ℕ=>∑ n∈Finset.range N,u n) atTop (𝓝 y):=by
 rw[mTA]
 have h143:Tendsto (fun N:ℕ=>‖y - ∑ n∈Finset.range N,u n‖^2) atTop (𝓝 0):=by
  have h395:∀ N:ℕ,‖y - ∑ n∈Finset.range N,u n‖^2=∫ x,‖(y:a->KK) x - ∑ n∈Finset.range N,(u n:a->KK) x‖^2 ∂b:=by
   intro N;rw[J3]
   refine iCA ?_
   filter_upwards[lpB y (∑ n∈Finset.range N,u n),Q13 u N] with x h1 h2;simp only[Pi.sub_apply] at h1;rw[h1,h2]
  simp_rw[h395];rw[show (0:RR)=∫ _:a,(0:RR) ∂b by simp]
  refine eTC (fun x=>‖(y:a->KK) x‖^2) (fun N=>by
   have h1:AEStronglyMeasurable (fun x=>(y:a->KK) x - ∑ n∈Finset.range N,(u n:a->KK) x) b:=(aSM y).sub (Finset.aestronglyMeasurable_fun_sum _ fun n _=>aSM (u n))
   exact h1.norm.pow 2)
   ((lpM y).norm).integrable_sq
   (fun N=>by
    filter_upwards[hpt] with x ⟨j0,s8⟩;rw[rNN (sNN _)]
    by_cases hex:∃ n,(u n:a->KK) x≠0
    . rcases hex with ⟨n₀,hn0⟩
      have h0:∀ m,m≠n₀->(u m:a->KK) x=0:=fun m hm=>j0 n₀ m hm.symm hn0;rw[s8,tSS n₀ h0]
      by_cases hlt:n₀ < N
      . rw[fSS n₀ (fun m _ hm=>h0 m hm) (fun h=>absurd (Finset.mem_range.mpr hlt) h),sNZ,nS0,zP2 tN2]
        exact sNN _
      . rw[fSZ (fun m hm=>h0 m (fun h=>hlt (h ▸ Finset.mem_range.mp hm))),sub_zero]
    . push Not at hex
      simp[s8,hex])
   (by
    filter_upwards[hpt] with x ⟨j0,s8⟩
    by_cases hex:∃ n,(u n:a->KK) x≠0
    . rcases hex with ⟨n₀,hn0⟩
      have h0:∀ m,m≠n₀->(u m:a->KK) x=0:=fun m hm=>j0 n₀ m hm.symm hn0;rw[s8,tSS n₀ h0]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards[Filter.eventually_ge_atTop (n₀+1)] with N hN;rw[fSS n₀ (fun m _ hm=>h0 m hm) (fun h=>absurd (Finset.mem_range.mpr (by omega)) h),sNZ,nS0,zP2 tN2]
    . push Not at hex
      simp[s8,hex])
 intro c hε;obtain ⟨N₀,hN0⟩:=Metric.tendsto_atTop.mp h143 (c^2) (sq_pos_of_pos hε);refine ⟨N₀,fun N hN=>?_⟩;have hlt:=hN0 N hN;rw[Real.dist_eq,sub_zero,abs_of_nonneg (sNN _)] at hlt;rw[dist_comm,dEN];nlinarith [nNN (y - ∑ n∈Finset.range N,u n)]
lemma Q24 {e:Type*} [MeasurableSpace e] {f:Measure e} (w:Lp KK 2 f) (u:ℕ->Lp KK 2 f) (hw:Tendsto (fun N:ℕ=>∑ n∈Finset.range N,u n) atTop (𝓝 w)) (j0:∀ᵐ x ∂f,∀ n m,n≠m->(u n:e->KK) x≠0->(u m:e->KK) x=0):(w:e->KK) =ᵐ[f] fun x=>∑' n:ℕ,(u n:e->KK) x:=by
 have h502:∀ k:ℕ,∃ N:ℕ,k<=N/\‖w - ∑ n∈Finset.range N,u n‖ < (2:RR)⁻¹^k:=by
  intro k;obtain ⟨N₀,hN0⟩:=Metric.tendsto_atTop.mp hw ((2:RR)⁻¹^k) (by positivity);refine ⟨max k N₀,le_max_left _ _,?_⟩;have:=hN0 (max k N₀) (le_max_right _ _);rwa[dist_comm,dEN] at this
 choose subN hsubN_ge hsubN_lt using h502
 have k6:∀ k:ℕ,(w - ∑ n∈Finset.range (subN k),u n:Lp KK 2 f) =ᵐ[f] fun x=>(w:e->KK) x - ∑ n∈Finset.range (subN k),(u n:e->KK) x:=fun k=>by
  filter_upwards[lpB w (∑ n∈Finset.range (subN k),u n),Q13 u (subN k)] with x h1 h2;simp only[Pi.sub_apply] at h1;rw[h1,h2]
 have h570:∀ k:ℕ,AEMeasurable (fun x=>‖(w:e->KK) x - ∑ n∈Finset.range (subN k),(u n:e->KK) x‖ₑ^2) f:=fun k =>
  (((aSM w).sub (Finset.aestronglyMeasurable_fun_sum _ fun n _=>aSM (u n))).enorm.pow_const 2)
 have h399:(∫⁻ x,∑' k:ℕ,‖(w:e->KK) x - ∑ n∈Finset.range (subN k),(u n:e->KK) x‖ₑ^2 ∂f) < ⊤:=by
  rw[lintegral_tsum h570];have h377:∀ k:ℕ,(∫⁻ x,‖(w:e->KK) x - ∑ n∈Finset.range (subN k),(u n:e->KK) x‖ₑ^2 ∂f) ≤
   ENNReal.ofReal ((4:RR)⁻¹^k):=by
   intro k
   have h188:(∫⁻ x,‖(w:e->KK) x - ∑ n∈Finset.range (subN k),(u n:e->KK) x‖ₑ^2 ∂f)=∫⁻ x,‖(w - ∑ n∈Finset.range (subN k),u n:Lp KK 2 f) x‖ₑ^2 ∂f:=by
    refine lintegral_congr_ae ?_
    filter_upwards[k6 k] with x hx;rw[hx]
   rw[h188];have h2:=J3 (w - ∑ n∈Finset.range (subN k),u n)
   have hof:ENNReal.ofReal (‖w - ∑ n∈Finset.range (subN k),u n‖^2)=∫⁻ x,‖(w - ∑ n∈Finset.range (subN k),u n:Lp KK 2 f) x‖ₑ^2 ∂f:=by
    rw[h2,ofReal_integral_eq_lintegral_ofReal (((lpM _).norm).integrable_sq) (fEF fun _=>sNN _)];refine lintegral_congr_ae (fEF fun x=>?_);dsimp only;rw[ENNReal.ofReal_pow (nNN _),<- ofReal_norm_eq_enorm]
   rw[<- hof]
   refine ENNReal.ofReal_le_ofReal ?_
   have hsq:=pLE (nNN _) (hsubN_lt k).le 2
   calc ‖w - ∑ n∈Finset.range (subN k),u n‖^2
       <= ((2:RR)⁻¹^k)^2:=hsq
     _=(4:RR)⁻¹^k:=by rw[<- pow_mul,mul_comm,pow_mul];norm_num
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum h377) ?_
  have hs4:Summable (fun k:ℕ=>(4:RR)⁻¹^k):=summable_geometric_of_lt_one (by positivity) (by norm_num);rw[<- ENNReal.ofReal_tsum_of_nonneg (fun k=>by positivity) hs4]
  exact eOT
 have h500:∀ᵐ x ∂f,(∑' k:ℕ,‖(w:e->KK) x - ∑ n∈Finset.range (subN k),(u n:e->KK) x‖ₑ^2) < ⊤:=ae_lt_top' (AEMeasurable.ennreal_tsum h570) h399.ne;filter_upwards[j0,h500] with x hdisj_x hfin
 have hev:∃ K₀:ℕ,∀ k ≥ K₀,∑ n∈Finset.range (subN k),(u n:e->KK) x=∑' n:ℕ,(u n:e->KK) x:=by
  by_cases hex:∃ n,(u n:e->KK) x≠0
  . rcases hex with ⟨n₀,hn0⟩
    have h0:∀ m,m≠n₀->(u m:e->KK) x=0:=fun m hm=>hdisj_x n₀ m hm.symm hn0;refine ⟨n₀+1,fun k hk=>?_⟩;rw[tSS n₀ h0,fSS n₀ (fun m _ hm=>h0 m hm) (fun h=>absurd (Finset.mem_range.mpr (lt_of_lt_of_le (by omega:n₀ < k) (hsubN_ge k))) h)]
  . push Not at hex
    exact ⟨0,fun k _=>by simp[hex]⟩
 rcases hev with ⟨K₀,hK0⟩
 by_contra hne
 set c:ℝ≥0∞:=‖(w:e->KK) x - ∑' n:ℕ,(u n:e->KK) x‖ₑ^2;have j8:0 < c:=ENNReal.pow_pos (enorm_pos.mpr (sub_ne_zero.mpr hne)) 2
 have h497:(∑' k:ℕ,‖(w:e->KK) x - ∑ n∈Finset.range (subN k),(u n:e->KK) x‖ₑ^2)=⊤:=by
  have h34:(∑' _:ℕ,c)<=∑' k:ℕ,‖(w:e->KK) x - ∑ n∈Finset.range (subN k),(u n:e->KK) x‖ₑ^2:=by
   have h1:(∑' _:ℕ,c)=∑' k:ℕ,‖(w:e->KK) x - ∑ n∈Finset.range (subN (k+K₀)),(u n:e->KK) x‖ₑ^2:=by
    congr 1;funext k;rw[hK0 (k+K₀) (Nat.le_add_left K₀ k)]
   rw[h1];exact ENNReal.tsum_comp_le_tsum_of_injective (fun a b h=>Nat.add_right_cancel h) _
  rw[ENNReal.tsum_const_eq_top_of_ne_zero j8.ne'] at h34;exact top_unique h34
 exact hfin.ne h497
lemma M9 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r))
 {T:GH d l I r →L[KK] GH d l I r}
 {k:TG d I->KK}
 (q0:MBl k) {C:RR} (hC:0<=C) (q4:∀ o,‖k o‖<=C)
 (k4:∀ γ₁ γ₂:TG d I,k γ₁≠0->k γ₂≠0 →
  γ₁.1.1+ᵥγ₁.1.2.1=γ₂.1.1+ᵥγ₂.1.2.1->γ₁=γ₂)
 (k2:∀ a:GH d l I r,(T a:TG d I->KK) =ᵐ[gM d l I r] fun o =>
  ∑' s:{s:Rd d // s+ᵥo.1.2.1∈I},k ⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by
   rw[vVd,sAC];exact o.2⟩ *
   a ⟨(s.1,o.1.2),s.2⟩)
 (y:GH d l I r) :
 Tendsto (fun N:ℕ =>
  ∑ n∈Finset.range N,Y3 l I r hd hr xi0 hmp h6 hF q0 hC q4 n y)
  atTop (𝓝 (T y)) :=
 Q39 (T y) (fun n=>Y3 l I r hd hr xi0 hmp h6 hF q0 hC q4 n y) (R3 l I r hd hr xi0 hmp h6 hF q0 hC q4 k4 k2 y)
lemma R0 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r))
 {T:GH d l I r →L[KK] GH d l I r}
 {k:TG d I->KK} (q0:MBl k)
 {C:RR} (hC:0<=C) (q4:∀ o,‖k o‖<=C)
 (k7:∀ γ₁ γ₂:TG d I,k γ₁≠0->k γ₂≠0->γ₁.1.2=γ₂.1.2->γ₁=γ₂)
 (k4:∀ γ₁ γ₂:TG d I,k γ₁≠0->k γ₂≠0 →
  γ₁.1.1+ᵥγ₁.1.2.1=γ₂.1.1+ᵥγ₂.1.2.1->γ₁=γ₂)
 (k2:∀ a:GH d l I r,(T a:TG d I->KK) =ᵐ[gM d l I r] fun o =>
  ∑' s:{s:Rd d // s+ᵥo.1.2.1∈I},k ⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by
   rw[vVd,sAC];exact o.2⟩ *
   a ⟨(s.1,o.1.2),s.2⟩)
 (a:GH d l I r) :
 Tendsto (fun N:ℕ=>∑ n∈Finset.range N,(star (Y3 l I r hd hr xi0 hmp h6 hF q0 hC q4 n)) a)
  atTop (𝓝 ((star T) a)):=by
 set T_n:=Y3 l I r hd hr xi0 hmp h6 hF q0 hC q4
 have h25:=fun y =>
  R3 l I r hd hr xi0 hmp h6 hF q0 hC q4 k4 k2 y
 have s5:=M4 l I r hd hr xi0 hmp h6 hF q0 hC q4 k7 a
 have h156:=fun y =>
  M9 l I r hd hr xi0 hmp h6 hF q0 hC q4 k4 k2 y
 have h427:∀ n m:ℕ,n≠m->⟪(star (T_n n)) a,(star (T_n m)) a⟫_KK=0:=by
  intro n m hnm;rw[iND]
  refine integral_eq_zero_of_ae ?_
  filter_upwards[s5] with o ⟨j0,_⟩
  by_cases h0:((star (T_n n)) a:TG d I->KK) o=0
  . simp[h0]
  . rw[j0 n m hnm h0];simp
 have h683:∀ N:ℕ,‖∑ n∈Finset.range N,(star (T_n n)) a‖<=‖T‖*‖a‖:=by
  intro N
  have h791:∀ y:GH d l I r,‖⟪∑ n∈Finset.range N,(star (T_n n)) a,y⟫_KK‖<=‖a‖*‖T‖*‖y‖:=by
   intro y
   have heq:⟪∑ n∈Finset.range N,(star (T_n n)) a,y⟫_KK=⟪a,∑ n∈Finset.range N,T_n n y⟫_KK:=by
    rw[sum_inner,inner_sum]
    refine fSC rfl fun n _=>?_
    rw[cSA,cAL]
   rw[heq]
   have h645:‖∑ n∈Finset.range N,T_n n y‖<=‖T y‖:=by
    have hsq1:‖∑ n∈Finset.range N,T_n n y‖^2<=‖T y‖^2:=by
     rw[J3,J3]
     refine iMA (((lpM _).norm).integrable_sq) (((lpM (T y)).norm).integrable_sq) ?_
     filter_upwards[Q13 (fun n=>T_n n y) N,h25 y] with o hsum_γ ⟨j0,h527⟩;rw[hsum_γ,h527]
     by_cases hex:∃ n,(T_n n y:TG d I->KK) o≠0
     . rcases hex with ⟨n₀,hn0⟩
       have h0:∀ m,m≠n₀->(T_n m y:TG d I->KK) o=0:=fun m hm=>j0 n₀ m hm.symm hn0;rw[tSS n₀ h0]
       by_cases hlt:n₀ < N
       . rw[fSS n₀ (fun m _ hm=>h0 m hm) (fun h=>absurd (Finset.mem_range.mpr hlt) h)]
       . rw[fSZ (fun m hm=>h0 m (fun h=>hlt (h ▸ Finset.mem_range.mp hm))),nS0,zP2 tN2]
         exact sNN _
     . push Not at hex
       simp[hex]
    nlinarith [nNN (∑ n∈Finset.range N,T_n n y),nNN (T y)]
   calc ‖⟪a,∑ n∈Finset.range N,T_n n y⟫_KK‖
       <= ‖a‖*‖∑ n∈Finset.range N,T_n n y‖:=norm_inner_le_norm _ _
     _<=‖a‖*‖T y‖:=mLL h645 (nNN _)
     _<=‖a‖*(‖T‖*‖y‖):=mLL (T.le_opNorm y) (nNN _)
     _=‖a‖*‖T‖*‖y‖:=(mAs _ _ _).symm
  set v:=∑ n∈Finset.range N,(star (T_n n)) a;have hv:=h791 v;rw[iSK,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (nNN v)] at hv
  by_cases hv0:‖v‖=0
  . rw[hv0];exact mNN (nNN T) (nNN a)
  . have hvpos:0 < ‖v‖:=lt_of_le_of_ne (nNN v) (Ne.symm hv0)
    nlinarith
 have h10:∀ F:Finset ℕ,‖∑ n∈F,(star (T_n n)) a‖^2=∑ n∈F,‖(star (T_n n)) a‖^2:=by
  intro F
  have hC:((‖∑ n∈F,(star (T_n n)) a‖^2:RR):KK)=((∑ n∈F,‖(star (T_n n)) a‖^2:RR):KK):=by
   have h1:((‖∑ n∈F,(star (T_n n)) a‖^2:RR):KK)=⟪∑ n∈F,(star (T_n n)) a,∑ n∈F,(star (T_n n)) a⟫_KK:=by
    rw[iSK];simp
   rw[h1,sum_inner,Complex.ofReal_sum]
   refine fSC rfl fun n hn=>?_
   rw[inner_sum,fSS n]
   . rw[iSK];simp
   . intro m _ hmn;exact h427 n m hmn.symm
   . intro hn';exact absurd hn hn'
  exact Complex.ofReal_injective hC
 have h715:Summable (fun n:ℕ=>‖(star (T_n n)) a‖^2):=by
  refine summable_of_sum_range_le (fun n=>sNN _) (c:=(‖T‖*‖a‖)^2) fun N=>?_
  rw[<- h10];exact pLE (nNN _) (h683 N) 2
 have h78:CauchySeq (fun N:ℕ=>∑ n∈Finset.range N,(star (T_n n)) a):=by
  rw[Metric.cauchySeq_iff];intro b hε;obtain ⟨N₀,hN0⟩:=Metric.tendsto_atTop.mp (h715.hasSum.tendsto_sum_nat) (b^2) (sq_pos_of_pos hε);refine ⟨N₀,fun m hm n hn=>?_⟩
  wlog hmn:m<=n generalizing m n
  . rw[dist_comm];exact this n hn m hm (le_of_not_ge hmn)
  rw[dEN,show (∑ i∈Finset.range m,(star (T_n i)) a) - ∑ i∈Finset.range n,(star (T_n i)) a=-(∑ i∈Finset.Ico m n,(star (T_n i)) a) by
   rw[<- Finset.sum_range_add_sum_Ico _ hmn];abel,nNg]
  have hsq:‖∑ i∈Finset.Ico m n,(star (T_n i)) a‖^2 < b^2:=by
   rw[h10];have hsub:∑ i∈Finset.Ico m n,‖(star (T_n i)) a‖^2 ≤
    ∑' i,‖(star (T_n i)) a‖^2 - ∑ i∈Finset.range m,‖(star (T_n i)) a‖^2:=by
    have h595:∑ i∈Finset.range n,‖(star (T_n i)) a‖^2<=∑' i,‖(star (T_n i)) a‖^2:=h715.sum_le_tsum (Finset.range n) (fun _ _=>sNN _);rw[<- Finset.sum_range_add_sum_Ico _ hmn] at h595;linarith
   have h778:=hN0 m hm;rw[Real.dist_eq,abs_lt] at h778;linarith
  nlinarith [nNN (∑ i∈Finset.Ico m n,(star (T_n i)) a)]
 obtain ⟨w,hw⟩:=cauchySeq_tendsto_of_complete h78
 have h745:w=(star T) a:=by
  apply ext_inner_right KK;intro y
  have h1:Tendsto (fun N=>⟪∑ n∈Finset.range N,(star (T_n n)) a,y⟫_KK) atTop (𝓝 ⟪w,y⟫_KK):=by
   have h:=(Complex.conjCLE.continuous.tendsto ⟪y,w⟫_KK).comp (((innerSL KK y).continuous.tendsto w).comp hw);simpa[Function.comp_def,iSY] using h
  have h2:Tendsto (fun N=>⟪a,∑ n∈Finset.range N,T_n n y⟫_KK) atTop (𝓝 ⟪a,T y⟫_KK):=((innerSL KK a).continuous.tendsto (T y)).comp (h156 y)
  have h12:(fun N=>⟪∑ n∈Finset.range N,(star (T_n n)) a,y⟫_KK)=fun N=>⟪a,∑ n∈Finset.range N,T_n n y⟫_KK:=by
   funext N;rw[sum_inner,inner_sum]
   refine fSC rfl fun n _=>?_
   rw[cSA,cAL]
  rw[h12] at h1;rw[tNH h1 h2,cSA,cAL]
 rwa[h745] at hw
lemma M8 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r))
 {T:GH d l I r →L[KK] GH d l I r}
 {k:TG d I->KK} (q0:MBl k)
 {C:RR} (hC:0<=C) (q4:∀ o,‖k o‖<=C)
 (k7:∀ γ₁ γ₂:TG d I,k γ₁≠0->k γ₂≠0->γ₁.1.2=γ₂.1.2->γ₁=γ₂)
 (k4:∀ γ₁ γ₂:TG d I,k γ₁≠0->k γ₂≠0 →
  γ₁.1.1+ᵥγ₁.1.2.1=γ₂.1.1+ᵥγ₂.1.2.1->γ₁=γ₂)
 (k2:∀ a:GH d l I r,(T a:TG d I->KK) =ᵐ[gM d l I r] fun o =>
  ∑' s:{s:Rd d // s+ᵥo.1.2.1∈I},k ⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by
   rw[vVd,sAC];exact o.2⟩ *
   a ⟨(s.1,o.1.2),s.2⟩)
 (a:GH d l I r) :
 Tendsto (fun N:ℕ=>∑ n∈Finset.range N,W2 l I r hr xi0 hmp hF (Y3 l I r hd hr xi0 hmp h6 hF q0 hC q4 n) a)
  atTop (𝓝 (W2 l I r hr xi0 hmp hF T a)):=by
 have h1:=R0 l I r hd hr xi0 hmp h6 hF q0 hC q4 k7 k4 k2 (K5 l I r hr xi0 hmp hF a);have h2:=((K5 l I r hr xi0 hmp hF).continuous.tendsto _).comp h1;simpa only [Function.comp_def,map_sum,B9] using h2
lemma N4 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r))
 {T:GH d l I r →L[KK] GH d l I r}
 {k:TG d I->KK} (q0:MBl k)
 (C:RR) (q4:∀ o,‖k o‖<=C)
 (k7:∀ γ₁ γ₂:TG d I,k γ₁≠0->k γ₂≠0->γ₁.1.2=γ₂.1.2->γ₁=γ₂)
 (k4:∀ γ₁ γ₂:TG d I,k γ₁≠0->k γ₂≠0 →
  γ₁.1.1+ᵥγ₁.1.2.1=γ₂.1.1+ᵥγ₂.1.2.1->γ₁=γ₂)
 (k2:∀ a:GH d l I r,(T a:TG d I->KK) =ᵐ[gM d l I r] fun o =>
  ∑' s:{s:Rd d // s+ᵥo.1.2.1∈I},k ⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by
   rw[vVd,sAC];exact o.2⟩ *
   a ⟨(s.1,o.1.2),s.2⟩)
 (a:GH d l I r) :
 ((star T) a:TG d I->KK) =ᵐ[gM d l I r] fun o =>
  ∑' s:{s:Rd d // s+ᵥo.1.2.1∈I},star (k (Z1 d I ⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by
   rw[vVd,sAC];exact o.2⟩)) *
   a ⟨(s.1,o.1.2),s.2⟩:=by
 have hC:0<=C:=(nNN (k ⟨(0,xi0),by simpa using xi0.2⟩)).trans (q4 _)
 set T_n:=Y3 l I r hd hr xi0 hmp h6 hF q0 hC q4;have s5:=M4 l I r hd hr xi0 hmp h6 hF q0 hC q4 k7 a;have hw:=R0 l I r hd hr xi0 hmp h6 hF q0 hC q4 k7 k4 k2 a;have hae:=Q24 ((star T) a) (fun n=>(star (T_n n)) a) hw (s5.mono fun o h=>h.1);filter_upwards[hae,s5] with o h1 ⟨_,h2⟩;rw[h1,<- h2]
lemma R7 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r))
 {T:GH d l I r →L[KK] GH d l I r}
 (hT:T∈gG d l I r) :
 star T∈gG d l I r:=by
 rcases hT with ⟨k,q0,⟨C,q4⟩,k7,k4,k2⟩;refine ⟨fun o=>star (k (Z1 d I o)),(cSt.measurable.comp q0).comp (D7 I),⟨C,fun o=>by simpa using q4 (Z1 d I o)⟩,?_,?_,?_⟩
 . intro γ₁ γ₂ h1 h2 w6
   have h1':k (Z1 d I γ₁)≠0:=fun h=>h1 (by simp[h]);have h2':k (Z1 d I γ₂)≠0:=fun h=>h2 (by simp[h])
   have v6:(Z1 d I γ₁).1.1+ᵥ(Z1 d I γ₁).1.2.1=(Z1 d I γ₂).1.1+ᵥ(Z1 d I γ₂).1.2.1:=by
    simp only[Z1,nVV];exact cAg Subtype.val w6
   have heq:=k4 _ _ h1' h2' v6;have y7:=cAg (Z1 d I) heq;rw[V3,V3] at y7;exact y7
 . intro γ₁ γ₂ h1 h2 v6
   have h1':k (Z1 d I γ₁)≠0:=fun h=>h1 (by simp[h]);have h2':k (Z1 d I γ₂)≠0:=fun h=>h2 (by simp[h]);have w6:(Z1 d I γ₁).1.2=(Z1 d I γ₂).1.2:=sEt v6;have heq:=k7 _ _ h1' h2' w6;have y7:=cAg (Z1 d I) heq;rw[V3,V3] at y7;exact y7
 . intro a
   exact N4 l I r hd hr xi0 hmp h6 hF q0 C q4 k7 k4 k2 a
lemma Q64 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r))
 {T:GH d l I r →L[KK] GH d l I r}
 (hT:T∈gG d l I r) :
 (star T) (X8 l I r hd hr xi0 hmp h6 hF)=K5 l I r hr xi0 hmp hF (T (X8 l I r hd hr xi0 hmp h6 hF)):=by
 have v3:=R7 l I r hd hr xi0 hmp h6 hF hT;rcases hT with ⟨k,q0,⟨C,q4⟩,k7,k4,k2⟩;have s3:=W6 l I r hr xi0 hmp hF;apply lpE;filter_upwards[ N4 l I r hd hr xi0 hmp h6 hF q0 C q4 k7 k4 k2 (X8 l I r hd hr xi0 hmp h6 hF),P6 l I r hd hr xi0 hmp h6 hF (G9 l I r hd hr xi0 hmp h6 hF),G4 l I r hr xi0 hmp hF (T (X8 l I r hd hr xi0 hmp h6 hF)),s3.quasiMeasurePreserving.ae_eq_comp (Q54 l I r hd hr xi0 hmp h6 hF k2)] with o h1 h2 h3 h4;simp only[Function.comp_apply] at h4;rw[h1,h3,h4];set s₀:{s:Rd d // s+ᵥo.1.2.1∈I}:=⟨0,by simpa using o.1.2.2⟩
 rw[tSS s₀]
 . have q2:(⟨(s₀.1,o.1.2),s₀.2⟩:TG d I)∈K4 d I:=rfl
   rw[h2 s₀,iom q2,sMl2,Complex.star_def,cCR];congr 1;congr 1;congr 1;congr 1;apply sEt;apply pEx
   . simp[s₀]
   . apply sEt;simp[s₀]
 . intro s hs
   have hnot:(⟨(s.1,o.1.2),s.2⟩:TG d I)∉K4 d I:=by
    intro q2;exact hs (sEt q2)
   rw[h2 s,ion hnot,mZr]
lemma Q55 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r))
 {T:GH d l I r →L[KK] GH d l I r}
 {k:TG d I->KK}
 (q0:MBl k) (C:RR) (q4:∀ o,‖k o‖<=C)
 (k7:∀ γ₁ γ₂:TG d I,k γ₁≠0->k γ₂≠0->γ₁.1.2=γ₂.1.2->γ₁=γ₂)
 (k4:∀ γ₁ γ₂:TG d I,k γ₁≠0->k γ₂≠0 →
  γ₁.1.1+ᵥγ₁.1.2.1=γ₂.1.1+ᵥγ₂.1.2.1->γ₁=γ₂)
 (k2:∀ a:GH d l I r,(T a:TG d I->KK) =ᵐ[gM d l I r] fun o =>
  ∑' s:{s:Rd d // s+ᵥo.1.2.1∈I},k ⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by
   rw[vVd,sAC];exact o.2⟩ *
   a ⟨(s.1,o.1.2),s.2⟩)
 (a:GH d l I r) :
 (W2 l I r hr xi0 hmp hF T a:TG d I->KK) =ᵐ[gM d l I r] fun o =>
  ∑' u:{u:Rd d // u+ᵥo.1.2.1∈I},k ⟨(u.1,o.1.2),u.2⟩*a ⟨(o.1.1 - u.1,⟨u.1+ᵥo.1.2.1,u.2⟩),by
   rw[vVd,sAC];exact o.2⟩:=by
 have s3:=W6 l I r hr xi0 hmp hF;rw[B9];filter_upwards[ G4 l I r hr xi0 hmp hF ((star T) (K5 l I r hr xi0 hmp hF a)),s3.quasiMeasurePreserving.ae_eq_comp (N4 l I r hd hr xi0 hmp h6 hF q0 C q4 k7 k4 k2 (K5 l I r hr xi0 hmp hF a)),s3.quasiMeasurePreserving.ae (P6 l I r hd hr xi0 hmp h6 hF (G4 l I r hr xi0 hmp hF a))] with o h1 h2 h3;simp only[Function.comp_apply] at h2;rw[h1,h2];let e:{u:Rd d // u+ᵥo.1.2.1∈I} ≃
  {s:Rd d // s+ᵥ(Z1 d I o).1.2.1∈I} :=
  { toFun:=fun u=>⟨u.1 - o.1.1,by
      change (u.1 - o.1.1)+ᵥ(o.1.1+ᵥo.1.2.1)∈I;rw[vVd,sAC];exact u.2⟩
    invFun:=fun s=>⟨s.1+o.1.1,by
      have hs:=s.2;change s.1+ᵥ(o.1.1+ᵥo.1.2.1)∈I at hs;rwa[vVd] at hs⟩
    left_inv:=fun u=>sEt (sAC u.1 o.1.1)
    right_inv:=fun s=>sEt (aSC s.1 o.1.1) }
 rw[<- Equiv.tsum_eq e]
 have p7:∀ u:{u:Rd d // u+ᵥo.1.2.1∈I},Z1 d I ⟨((Z1 d I o).1.1 - (e u).1,⟨(e u).1+ᵥ(Z1 d I o).1.2.1,(e u).2⟩),by
  rw[vVd,sAC];exact (Z1 d I o).2⟩=⟨(u.1,o.1.2),u.2⟩:=by
  intro u;apply sEt;apply pEx
  . change -(-o.1.1 - (u.1 - o.1.1))=u.1;abel
  . apply sEt
    change (-o.1.1 - (u.1 - o.1.1))+ᵥ((u.1 - o.1.1)+ᵥ(o.1.1+ᵥo.1.2.1))=o.1.2.1;rw[vVd,vVd];have:-o.1.1 - (u.1 - o.1.1)+(u.1 - o.1.1)+o.1.1=0:=by abel
    rw[this,zero_vadd]
 by_cases hex:∃ u:{u:Rd d // u+ᵥo.1.2.1∈I},k ⟨(u.1,o.1.2),u.2⟩≠0
 . rcases hex with ⟨u₀,hu0⟩
   have p0:∀ u:{u:Rd d // u+ᵥo.1.2.1∈I},u≠u₀->k ⟨(u.1,o.1.2),u.2⟩=0:=by
    intro u hu;by_contra hne;have heq:=k7 ⟨(u.1,o.1.2),u.2⟩ ⟨(u₀.1,o.1.2),u₀.2⟩ hne hu0 rfl;exact hu (sEt (cAg (fun g:TG d I=>g.1.1) heq))
   have h402:∀ u:{u:Rd d // u+ᵥo.1.2.1∈I},Z1 d I ⟨((e u).1,(Z1 d I o).1.2),(e u).2⟩=⟨(o.1.1 - u.1,⟨u.1+ᵥo.1.2.1,u.2⟩),by rw[vVd,sAC];exact o.2⟩:=by
    intro u;apply sEt;apply pEx
    . change -(u.1 - o.1.1)=o.1.1 - u.1;abel
    . apply sEt
      change (u.1 - o.1.1)+ᵥ(o.1.1+ᵥo.1.2.1)=u.1+ᵥo.1.2.1;rw[vVd,sAC]
   rw[tSS u₀ (fun u hu=>by rw[p7 u,p0 u hu,star_zero,zMl]),tSS u₀ (fun u hu=>by rw[p0 u hu,zMl])]
   rw[p7 u₀,h3 (e u₀),h402 u₀,sMl2,sSt,sSt]
 . push Not at hex
   simp_rw[p7,hex,star_zero,zMl,tsum_zero,star_zero]
lemma F4 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r))
 {T₁ T₂:GH d l I r →L[KK] GH d l I r}
 (hT₁:T₁∈gG d l I r) (hT2:T₂∈gG d l I r) :
 T₁*W2 l I r hr xi0 hmp hF T₂=W2 l I r hr xi0 hmp hF T₂*T₁:=by
 rcases hT₁ with ⟨k₁,hk₁_meas,⟨C1,hk₁_bd⟩,hk₁_src,h494,h230⟩;rcases hT2 with ⟨k₂,h400,⟨C2,h646⟩,h229,h492,h493⟩
 refine cEx0 fun a=>lpE ?_
 have s3:=W6 l I r hr xi0 hmp hF;have hR2:=fun b=>Q55 l I r hd hr xi0 hmp h6 hF
  h400 C2 h646 h229 h492 h493 b
 have h24:∀ᵐ o ∂(gM d l I r),∀ u:{u:Rd d // u+ᵥo.1.2.1∈I},(T₁ a:TG d I->KK)
  ⟨(o.1.1 - u.1,⟨u.1+ᵥo.1.2.1,u.2⟩),by rw[vVd,sAC];exact o.2⟩ =
  ∑' w:{w:Rd d // w+ᵥ(u.1+ᵥo.1.2.1)∈I},k₁ ⟨((o.1.1 - u.1) - w.1,⟨w.1+ᵥ(u.1+ᵥo.1.2.1),w.2⟩),by
   rw[vVd,sAC,vVd,sAC];exact o.2⟩ *
   a ⟨(w.1,⟨u.1+ᵥo.1.2.1,u.2⟩),w.2⟩:=by
  have h1:=s3.quasiMeasurePreserving.ae (P6 l I r hd hr xi0 hmp h6 hF (s3.quasiMeasurePreserving.ae_eq_comp (h230 a)));filter_upwards[h1] with o hγ u
  set s:{s:Rd d // s+ᵥ(Z1 d I o).1.2.1∈I}:=⟨u.1 - o.1.1,by
   change (u.1 - o.1.1)+ᵥ(o.1.1+ᵥo.1.2.1)∈I;rw[vVd,sAC];exact u.2⟩
  have c8:=hγ s;simp only[Function.comp_apply] at c8
  have j4:Z1 d I ⟨(s.1,(Z1 d I o).1.2),s.2⟩=⟨(o.1.1 - u.1,⟨u.1+ᵥo.1.2.1,u.2⟩),by rw[vVd,sAC];exact o.2⟩:=by
   apply sEt;apply pEx
   . change -(u.1 - o.1.1)=o.1.1 - u.1;abel
   . apply sEt
     change (u.1 - o.1.1)+ᵥ(o.1.1+ᵥo.1.2.1)=u.1+ᵥo.1.2.1;rw[vVd,sAC]
  rw[j4] at c8;exact c8
 filter_upwards[ h230 (W2 l I r hr xi0 hmp hF T₂ a),P6 l I r hd hr xi0 hmp h6 hF (hR2 a),hR2 (T₁ a),h24] with o h1 h2 h3 h4;simp only[ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply];rw[h1,h3];simp_rw[h2,h4]
 by_cases h118:∃ u:{u:Rd d // u+ᵥo.1.2.1∈I},k₂ ⟨(u.1,o.1.2),u.2⟩≠0
 . rcases h118 with ⟨u₀,hu0⟩
   have h222:∀ u:{u:Rd d // u+ᵥo.1.2.1∈I},u≠u₀->k₂ ⟨(u.1,o.1.2),u.2⟩=0:=by
    intro u hu;by_contra hne;have heq:=h229 ⟨(u.1,o.1.2),u.2⟩ ⟨(u₀.1,o.1.2),u₀.2⟩ hne hu0 rfl;exact hu (sEt (cAg (fun g:TG d I=>g.1.1) heq))
   conv_rhs=>rw[tSS u₀ (fun u hu=>by rw[h222 u hu,zMl])]
   have h406:∀ s:{s:Rd d // s+ᵥo.1.2.1∈I},(∑' u:{u:Rd d // u+ᵥo.1.2.1∈I},k₂ ⟨(u.1,o.1.2),u.2⟩*a ⟨(s.1 - u.1,⟨u.1+ᵥo.1.2.1,u.2⟩),by rw[vVd,sAC];exact s.2⟩)=k₂ ⟨(u₀.1,o.1.2),u₀.2⟩*a ⟨(s.1 - u₀.1,⟨u₀.1+ᵥo.1.2.1,u₀.2⟩),by rw[vVd,sAC];exact s.2⟩:=by
    intro s;exact tSS u₀ (fun u hu=>by rw[h222 u hu,zMl])
   simp_rw[h406];let ew:{s:Rd d // s+ᵥo.1.2.1∈I} ≃
    {w:Rd d // w+ᵥ(u₀.1+ᵥo.1.2.1)∈I} :=
    { toFun:=fun s=>⟨s.1 - u₀.1,by rw[vVd,sAC];exact s.2⟩
      invFun:=fun w=>⟨w.1+u₀.1,by have hw:=w.2;rwa[vVd] at hw⟩
      left_inv:=fun s=>sEt (sAC s.1 u₀.1)
      right_inv:=fun w=>sEt (aSC w.1 u₀.1) }
   rw[<- Equiv.tsum_eq ew]
   by_cases h317:∃ s:{s:Rd d // s+ᵥo.1.2.1∈I},k₁ ⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by rw[vVd,sAC];exact o.2⟩≠0
   . rcases h317 with ⟨s₀,hs₀⟩
     have h223:∀ s:{s:Rd d // s+ᵥo.1.2.1∈I},s≠s₀ →
      k₁ ⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by rw[vVd,sAC];exact o.2⟩=0:=by
      intro s hs;by_contra hne;have heq:=h494 _ _ hne hs₀ (by simp[vVd,sAC]);have h1':o.1.1 - s.1=o.1.1 - s₀.1:=cAg (fun g:TG d I=>g.1.1) heq;exact hs (sEt (by have:=cAg (fun v=>o.1.1 - v) h1';simpa using this))
     have h76:∀ s:{s:Rd d // s+ᵥo.1.2.1∈I},(⟨((o.1.1 - u₀.1) - (ew s).1,⟨(ew s).1+ᵥ(u₀.1+ᵥo.1.2.1),(ew s).2⟩),by
      rw[vVd,sAC,vVd,sAC];exact o.2⟩ :
      TG d I) =
      ⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by rw[vVd,sAC];exact o.2⟩:=by
      intro s;apply sEt;apply pEx
      . change (o.1.1 - u₀.1) - (s.1 - u₀.1)=o.1.1 - s.1;abel
      . apply sEt;change (s.1 - u₀.1)+ᵥ(u₀.1+ᵥo.1.2.1)=s.1+ᵥo.1.2.1
        rw[vVd,sAC]
     simp_rw[h76];rw[tSS s₀ (fun s hs=>by rw[h223 s hs,zMl]),tSS s₀ (fun s hs=>by rw[h223 s hs,zMl])]
     exact mul_left_comm _ _ _
   . push Not at h317
     have h76:∀ s:{s:Rd d // s+ᵥo.1.2.1∈I},(⟨((o.1.1 - u₀.1) - (ew s).1,⟨(ew s).1+ᵥ(u₀.1+ᵥo.1.2.1),(ew s).2⟩),by
      rw[vVd,sAC,vVd,sAC];exact o.2⟩ :
      TG d I) =
      ⟨(o.1.1 - s.1,⟨s.1+ᵥo.1.2.1,s.2⟩),by rw[vVd,sAC];exact o.2⟩:=by
      intro s;apply sEt;apply pEx
      . change (o.1.1 - u₀.1) - (s.1 - u₀.1)=o.1.1 - s.1;abel
      . apply sEt;change (s.1 - u₀.1)+ᵥ(u₀.1+ᵥo.1.2.1)=s.1+ᵥo.1.2.1
        rw[vVd,sAC]
     simp_rw[h76,h317,zMl,tsum_zero,mZr]
 . push Not at h118
   simp[h118]
def Y6:StarSubalgebra KK (GH d l I r →L[KK] GH d l I r):=sInf {S:StarSubalgebra KK (GH d l I r →L[KK] GH d l I r) |
 gG d l I r⊆(S:Set _)}
lemma F3:gG d l I r⊆(Y6 (d:=d) l I r:Set _):=by
 intro g hg;rw[Y6,StarSubalgebra.coe_sInf];exact Set.mem_iInter₂.mpr fun S hS=>hS hg
lemma L3
 {S:StarSubalgebra KK (GH d l I r →L[KK] GH d l I r)}
 (hS:gG d l I r⊆(S:Set _)) :
 Y6 (d:=d) l I r<=S :=
 sInf_le hS
lemma N2 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)):∀ a∈Y6 (d:=d) l I r,∀ b∈Y6 (d:=d) l I r,a*W2 l I r hr xi0 hmp hF b=W2 l I r hr xi0 hmp hF b*a:=by
 have h1:∀ a∈Y6 (d:=d) l I r,∀ g∈gG d l I r,a*W2 l I r hr xi0 hmp hF g=W2 l I r hr xi0 hmp hF g*a:=by
  let S:StarSubalgebra KK (GH d l I r →L[KK] GH d l I r) :=
   { carrier:={a | ∀ g∈gG d l I r,a*W2 l I r hr xi0 hmp hF g=W2 l I r hr xi0 hmp hF g*a}
     mul_mem':=fun ha hb g hg=>by
       rw[mAs,hb g hg,<- mAs,ha g hg,mAs]
     one_mem':=fun _ _=>by simp
     add_mem':=fun ha hb g hg=>by rw[add_mul,mul_add,ha g hg,hb g hg]
     zero_mem':=fun _ _=>by simp
     algebraMap_mem':=fun c g _=>by
       simp[aAM]
     star_mem':=fun ha g hg=>by
       have hg':=R7 l I r hd hr xi0 hmp h6 hF hg;have h:=cAg star (ha (star g) hg');simp only[sMl,Q71,sSt] at h
       exact h.symm }
  have hle:Y6 (d:=d) l I r<=S:=L3 l I r fun g₁ hg1 g₂ hg2 =>
   F4 l I r hd hr xi0 hmp h6 hF hg1 hg2
  exact fun a ha=>hle ha
 let S':StarSubalgebra KK (GH d l I r →L[KK] GH d l I r) :=
  { carrier:={b | ∀ a∈Y6 (d:=d) l I r,a*W2 l I r hr xi0 hmp hF b=W2 l I r hr xi0 hmp hF b*a}
    mul_mem':=fun {b₁ b₂} hb₁ hb₂ a ha=>by
      change a*W2 l I r hr xi0 hmp hF (b₁*b₂)=W2 l I r hr xi0 hmp hF (b₁*b₂)*a;rw[Q78,<- mAs,hb₂ a ha,mAs,hb₁ a ha,<- mAs]
    one_mem':=fun a _=>by change a*W2 l I r hr xi0 hmp hF 1=_;simp[T0]
    add_mem':=fun {b₁ b₂} hb₁ hb₂ a ha=>by
      change a*W2 l I r hr xi0 hmp hF (b₁+b₂)=_;rw[Q79,mul_add,add_mul,hb₁ a ha,hb₂ a ha]
    zero_mem':=fun a _=>by change a*W2 l I r hr xi0 hmp hF 0=_;simp[Q70]
    algebraMap_mem':=fun c a _=>by
      change a*W2 l I r hr xi0 hmp hF (algebraMap KK _ c)=_;rw[aAM,Q69,T0];simp
    star_mem':=fun {b} hb a ha=>by
      change a*W2 l I r hr xi0 hmp hF (star b)=W2 l I r hr xi0 hmp hF (star b)*a;have h:=cAg star (hb (star a) (star_mem ha));simp only[sMl,sSt] at h;rw[Q71]
      exact h.symm }
 have n0:Y6 (d:=d) l I r<=S':=L3 l I r fun g hg a ha=>h1 a ha g hg;exact fun a ha b hb=>n0 hb a ha
lemma Q57 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)):∀ a∈Y6 (d:=d) l I r,(star a) (X8 l I r hd hr xi0 hmp h6 hF)=K5 l I r hr xi0 hmp hF (a (X8 l I r hd hr xi0 hmp h6 hF)):=by
 set e:=X8 l I r hd hr xi0 hmp h6 hF;set J:=K5 l I r hr xi0 hmp hF;set R:=W2 l I r hr xi0 hmp hF;have u6:=N2 l I r hd hr xi0 hmp h6 hF
 let T_sub:StarSubalgebra KK (GH d l I r →L[KK] GH d l I r) :=
  { carrier:={a | a∈Y6 (d:=d) l I r/\(star a) e=J (a e)}
    mul_mem':=fun {a b} ⟨h358,ha⟩ ⟨h357,hb⟩=>by
      refine ⟨mMm h358 h357,?_⟩;have hb':b e=J ((star b) e):=by rw[hb,M3]
      calc (star (a*b)) e
          = (star b*star a) e:=by rw[sMl]
        _=(star b) ((star a) e):=rfl
        _=(star b) (J (a e)):=by rw[ha]
        _=(star b) (J (a (J e))):=by rw[T7]
        _=(star b) (R (star a) e):=by
            rw[B9,sSt]
        _=((star b)*R (star a)) e:=rfl
        _=(R (star a)*(star b)) e:=by
            rw[u6 (star b) (star_mem h357) (star a) (star_mem h358)]
        _=J (a (J ((star b) e))):=by
            change R (star a) ((star b) e)=_;rw[B9,sSt]
        _=J (a (b e)):=by rw[<- hb']
        _=J ((a*b) e):=rfl
    one_mem':=⟨one_mem _,by simp[J,e,T7]⟩
    add_mem':=fun {a b} ⟨h598,ha⟩ ⟨h887,hb⟩=>by
      refine ⟨add_mem h598 h887,?_⟩;simp only[star_add,cAd2,map_add,ha,hb]
    zero_mem':=⟨zero_mem _,by simp⟩
    algebraMap_mem':=fun c=>⟨algebraMap_mem _ c,by
      simp only[aAM,star_smul,star_one,cSm,cOA,map_smulₛₗ,Complex.star_def];rw[show J e=e from T7 l I r hd hr xi0 hmp h6 hF]⟩
    star_mem':=fun {a} ⟨h598,ha⟩=>by
      refine ⟨star_mem h598,?_⟩
      rw[sSt,ha,M3] }
 have hle:Y6 (d:=d) l I r<=T_sub:=L3 l I r fun g hg =>
  ⟨F3 l I r hg,Q64 l I r hd hr xi0 hmp h6 hF hg⟩
 exact fun a ha=>(hle ha).2
lemma L0 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)) (q:Rd d) :
 let Gq:Set (TG d I) :=
  {o | o.1.2∈Q2 d I r q/\o.1.1=Q3 d I r hr xi0 q o.1.2}
 let ι:I->TG d I:=fun a =>
  open Classical in
  if h:a∈Q2 d I r q then
   ⟨(Q3 d I r hr xi0 q a,a),by
    rw[(Z6 I r hr xi0 hF h).2.2.1];exact (Q4 d I r hr xi0 q a).2⟩
  else ⟨(0,a),by simpa using a.2⟩
 MP ι ((tM d l I r).restrict (Q2 d I r q)) ((gM d l I r).restrict Gq):=by
 classical
 intro Gq ι;have h54:MSt (Q2 d I r q):=(Z9 I r hF q).measurableSet;have h121:MSt Gq:=(h54.preimage (mSn.comp mSb)).inter (mEF (mFs.comp mSb) ((W8 I r hr xi0 hF q).comp (mSn.comp mSb)))
 have h64:MBl ι:=by
  have p9:MBl (fun a:I=>(ι a).1):=by
   have h1:MBl (fun a:I =>
    if a∈Q2 d I r q then Q3 d I r hr xi0 q a else (0:Rd d)) :=
    Measurable.ite h54 (W8 I r hr xi0 hF q) mCs
   have heq:(fun a:I=>(ι a).1)=fun a =>
    (if a∈Q2 d I r q then Q3 d I r hr xi0 q a else 0,a):=by
    funext a;simp only[ι];split_ifs <;> rfl
   rw[heq];exact h1.prodMk mId
  exact p9.subtype_mk
 refine ⟨h64,?_⟩;ext S hS;rw[mMp h64 hS,mRs (h64 hS),mRs hS];have hgr:=J9 l I r hd hr xi0 hmp h6 hF q (hS.inter h121) (fun o hγ=>hγ.2);rw[hgr];congr 1;ext a;simp only[mII,mPI,mSO,ι]
 constructor
 . rintro ⟨hξS,hξD⟩
   rw[dif_pos hξD] at hξS;exact ⟨hξD,hξS,hξD,rfl⟩
 . rintro ⟨hξD,hξS,_⟩
   refine ⟨?_,hξD⟩;rw[dif_pos hξD];exact hξS
lemma Q62 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (h8:∀ f:O,∃ t:Rd d,t+ᵥf∈I) (hF:IOE (fB d I r)):Submodule.topologicalClosure (Submodule.span KK {v:GH d l I r |
 ∃ a∈Y6 l I r,v=a (X8 l I r hd hr xi0 hmp h6 hF)})=⊤:=by
 set b:=X8 l I r hd hr xi0 hmp h6 hF;set nuT:=gM d l I r;set j:=tM d l I r;set c:=F9 d l I r;set K:=Submodule.span KK {v:GH d l I r | ∃ a∈Y6 l I r,v=a b};rw[<- Submodule.orthogonal_orthogonal_eq_closure (K:=K)];rw[Submodule.eq_top_iff'];intro x;rw[sMO];intro e hψ
 suffices hψ0:e=0 by simp[hψ0]
 have h442:∀ a∈Y6 l I r,⟪a b,e⟫_KK=0:=fun a ha =>
  (sMO K e).mp hψ (a b) (sSS ⟨a,ha,rfl⟩)
 set ψ₀:TG d I->KK:=(aSM e).mk _;have h27:MBl ψ₀:=(aSM e).measurable_mk;have h48:(e:TG d I->KK) =ᵐ[nuT] ψ₀:=(aSM e).ae_eq_mk
 have h448:∀ n:ℕ,∀ᵐ o ∂(nuT.restrict (W0 d I r hr xi0 n)),ψ₀ o=0:=by
  intro n;set q:=Z2 d n;have h215:=L0 l I r hd hr xi0 hmp h6 hF q
  set Gq:Set (TG d I) :=
   {o | o.1.2∈Q2 d I r q/\o.1.1=Q3 d I r hr xi0 q o.1.2}
  set ι:I->TG d I:=fun ξ' =>
   open Classical in
   if h:ξ'∈Q2 d I r q then
    ⟨(Q3 d I r hr xi0 q ξ',ξ'),by
     rw[(Z6 I r hr xi0 hF h).2.2.1];exact (Q4 d I r hr xi0 q ξ').2⟩
   else ⟨(0,ξ'),by simpa using ξ'.2⟩
  have h616:W0 d I r hr xi0 n⊆Gq:=fun o hγ=>⟨hγ.1.1,hγ.2⟩
  suffices hGq0:∀ᵐ o ∂(nuT.restrict Gq),ψ₀ o=0 by
   exact ae_mono (Measure.restrict_mono h616 le_rfl) hGq0
  have h536:∀ M:ℕ,∫ o in Gq,(if ‖ψ₀ o‖<=(M:RR) then ‖ψ₀ o‖^2 else 0) ∂nuT=0:=by
   intro M;let fM:I->KK:=fun g=>if ‖ψ₀ (ι g)‖<=(M:RR) then ψ₀ (ι g) else 0;have h315:MBl fM:=Measurable.ite (mSB (h27.comp h215.measurable).norm mCs) (h27.comp h215.measurable) mCs
   have h185:∀ g,‖fM g‖<=(M:RR):=fun g=>by
    simp only[fM];split_ifs with h
    . exact h
    . simp
   let T:GH d l I r →L[KK] GH d l I r :=
    V1 l I r hd hr xi0 hmp h6 hF q fM h315 (M:RR) (Nat.cast_nonneg M) h185
   have h681:T∈Y6 (d:=d) l I r:=F3 l I r (N9 l I r hd hr xi0 hmp h6 hF q fM h315 (M:RR) (Nat.cast_nonneg M) h185);have h0:⟪T b,e⟫_KK=0:=h442 T h681;rw[iND] at h0;have h679:(T b:TG d I->KK) =ᵐ[nuT]
    indicator Gq (fun o=>(c:KK)*fM o.1.2):=by
    filter_upwards[ B2 l I r hd hr xi0 hmp h6 hF q fM h315 (M:RR) (Nat.cast_nonneg M) h185 b,P6 l I r hd hr xi0 hmp h6 hF (G9 l I r hd hr xi0 hmp h6 hF)] with o h1 h2;rw[h1]
    by_cases hγ:o∈Gq
    . have hsp:=Z6 I r hr xi0 hF hγ.1
      have z7:Q1 d I o=Q4 d I r hr xi0 q o.1.2:=by
       apply sEt;change o.1.1+ᵥo.1.2.1=_;rw[hγ.2,hsp.2.2.1]
      have p1:Q1 d I o∈Q2 d I r (-q):=z7 ▸ hsp.2.2.2.1;have hls:=Y7 I r hr xi0 hF q p1
      have c4:Z4 I r hr xi0 hF q o=⟨(0,o.1.2),by simpa using o.1.2.2⟩:=by
       apply sEt;rw[hls.1];apply pEx
       . rw[hγ.2,z7,hsp.2.2.2.2.2,add_neg_cancel]
       . rfl
      rw[iom (show o∈Q1 d I⁻¹'Q2 d I r (-q) from p1),iom hγ,z7,hsp.2.2.2.2.1,c4];set s0:{s:Rd d // s+ᵥo.1.2.1∈I}:=⟨0,by simpa using o.1.2.2⟩
      rw[h2 s0,iom (show (⟨(s0.1,o.1.2),s0.2⟩:TG d I)∈K4 d I from rfl),mul_comm]
    . rw[ion hγ]
      by_cases p1:Q1 d I o∈Q2 d I r (-q)
      . rw[iom (show o∈Q1 d I⁻¹'Q2 d I r (-q) from p1)]
        have hls:=Y7 I r hr xi0 hF q p1
        set s1:{s:Rd d // s+ᵥo.1.2.1∈I}:=⟨(Z4 I r hr xi0 hF q o).1.1,by
         have:=(Z4 I r hr xi0 hF q o).2;rw[hls.1] at this ⊢;exact this⟩
        have c4:Z4 I r hr xi0 hF q o=⟨(s1.1,o.1.2),s1.2⟩:=by
         apply sEt;apply pEx
         . rfl
         . rw[hls.1]
        have hne0:(⟨(s1.1,o.1.2),s1.2⟩:TG d I)∉K4 d I:=by
         intro h0d
         have hs0:o.1.1+Q3 d I r hr xi0 (-q) (Q1 d I o)=0:=by
          have h1:=cAg Prod.fst hls.1;dsimp only at h1;rw[<- h1];exact h0d
         have h321:=Z6 I r hr xi0 hF p1
         have m2:Q4 d I r hr xi0 (-q) (Q1 d I o)=o.1.2:=by
          apply sEt;rw[<- h321.2.2.1];change Q3 d I r hr xi0 (-q) (Q1 d I o)+ᵥ(o.1.1+ᵥo.1.2.1)=o.1.2.1;rw[vVd,add_comm,hs0,zero_vadd]
         have h114:o.1.2∈Q2 d I r q:=by
          rw[<- m2];simpa only [nN2] using h321.2.2.2.1
         have h113:o.1.1=Q3 d I r hr xi0 q o.1.2:=by
          have ht:=h321.2.2.2.2.2;simp only[nN2] at ht;rw[<- m2,ht];exact eq_neg_of_add_eq_zero_left hs0
         exact hγ ⟨h114,h113⟩
        rw[c4,h2 s1,ion hne0,mZr]
      . rw[ion (show o∉Q1 d I⁻¹'Q2 d I r (-q) from p1)]
   have h121:MSt Gq:=((Z9 I r hF q).measurableSet.preimage (mSn.comp mSb)).inter (mEF (mFs.comp mSb) ((W8 I r hr xi0 hF q).comp (mSn.comp mSb)))
   have h74:(∫ o,⟪(T b:TG d I->KK) o,(e:TG d I->KK) o⟫_KK ∂nuT)=(c:KK)*∫ o in Gq,(((if ‖ψ₀ o‖<=(M:RR) then ‖ψ₀ o‖^2 else 0:RR):KK)) ∂nuT:=by
    rw[<- iCM,<- iIn h121]
    refine iCA ?_
    filter_upwards[h679,h48] with o hTγ hψγ;rw[hTγ,hψγ]
    by_cases hγ:o∈Gq
    . rw[iom hγ,iom hγ]
      have hιγ:ι o.1.2=o:=by
       simp only[ι,dif_pos hγ.1];exact sEt (pEx hγ.2.symm rfl)
      simp only[fM,hιγ]
      split_ifs with hle
      . rw[rIA,map_mul,cCR]
        have h313:((‖ψ₀ o‖^2:RR):KK)=ψ₀ o*(starRingEnd KK) (ψ₀ o):=by
         rw[mul_comm,<- Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
        rw[h313];ring
      . simp
    . simp[ion hγ]
   rw[h74] at h0;have hc_ne:(c:KK)≠0:=Complex.ofReal_ne_zero.mpr (Q22 l I r hr hmp h8 hF).ne';have h0':∫ o in Gq,(((if ‖ψ₀ o‖<=(M:RR) then ‖ψ₀ o‖^2 else 0:RR):KK)) ∂nuT=0:=(mul_eq_zero.mp h0).resolve_left hc_ne
   have f6:IntegrableOn (fun o=>if ‖ψ₀ o‖<=(M:RR) then ‖ψ₀ o‖^2 else 0) Gq nuT:=by
    have t6:Integrable (fun o=>‖ψ₀ o‖^2) nuT:=(((lpM e).ae_eq h48).norm).integrable_sq;refine t6.integrableOn.mono' (Measurable.ite (mSB h27.norm mCs) (h27.norm.pow_const 2) mCs).aestronglyMeasurable (fEF fun o=>?_)
    split_ifs
    . rw[rNN (sNN _)]
    . simp
   have hof:=Complex.ofRealCLM.integral_comp_comm f6;simp only[Complex.ofRealCLM_apply] at hof;rw[hof] at h0';exact Complex.ofReal_injective h0'
  have h814:∀ M:ℕ,∀ᵐ o ∂(nuT.restrict Gq),(if ‖ψ₀ o‖<=(M:RR) then ‖ψ₀ o‖^2 else 0)=0:=fun M=>by
   have f6:IntegrableOn (fun o=>if ‖ψ₀ o‖<=(M:RR) then ‖ψ₀ o‖^2 else 0) Gq nuT:=by
    have t6:Integrable (fun o=>‖ψ₀ o‖^2) nuT:=(((lpM e).ae_eq h48).norm).integrable_sq;refine t6.integrableOn.mono' (Measurable.ite (mSB h27.norm mCs) (h27.norm.pow_const 2) mCs).aestronglyMeasurable (fEF fun o=>?_)
    split_ifs
    . rw[rNN (sNN _)]
    . simp
   exact (integral_eq_zero_iff_of_nonneg (fun o=>by split_ifs <;> [exact sNN _;exact le_rfl])
    f6).mp (h536 M)
  filter_upwards[aeA.mpr h814] with o hγ;obtain ⟨M,hM⟩:=exists_nat_ge ‖ψ₀ o‖;have h1:=hγ M;rw[if_pos hM] at h1;exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
 have h248:∀ᵐ o ∂nuT,ψ₀ o=0:=by
  rw[aIF]
  have heq:{o:TG d I | ¬ψ₀ o=0}=⋃ n:ℕ,({o:TG d I | ¬ψ₀ o=0}∩W0 d I r hr xi0 n):=by
   rw[<- inter_iUnion,P1 I r hr xi0 hF,inter_univ]
  rw[heq]
  refine mI0 fun n=>?_
  have hn:=h448 n;rw[aIF,Measure.restrict_apply'] at hn
  . exact hn
  . exact X4 I r hr xi0 hF n
 apply lpE;filter_upwards[h48,h248,lpZ KK 2 nuT] with o h1 h2 h3;rw[h1,h2,h3];rfl
lemma Q17:(gVN d l I r:Set (GH d l I r →L[KK] GH d l I r))=Set.centralizer (Set.centralizer (Y6 (d:=d) l I r:Set (GH d l I r →L[KK] GH d l I r))):=by
 have h309:gG d l I r⊆(Y6 (d:=d) l I r:Set _):=F3 l I r
 have e8:∀ S:StarSubalgebra KK (GH d l I r →L[KK] GH d l I r),(StarSubalgebra.centralizer KK (S:Set (GH d l I r →L[KK] GH d l I r)):Set (GH d l I r →L[KK] GH d l I r))=Set.centralizer (S:Set (GH d l I r →L[KK] GH d l I r)):=by
  intro S;ext x;simp only[sLM,sMC,Set.mem_centralizer_iff]
  constructor
  . intro h a ha;exact (h a ha).1
  . intro h a ha;exact ⟨h a ha,h (star a) (star_mem ha)⟩
 have h23:(StarSubalgebra.centralizer KK (gG d l I r):Set (GH d l I r →L[KK] GH d l I r))=(StarSubalgebra.centralizer KK (Y6 (d:=d) l I r:Set (GH d l I r →L[KK] GH d l I r)):Set (GH d l I r →L[KK] GH d l I r)):=by
  apply Set.Subset.antisymm
  . intro y hy
    rw[sLM,sMC] at hy ⊢
    let C_y:StarSubalgebra KK (GH d l I r →L[KK] GH d l I r) :=
     { carrier:={a | a*y=y*a/\star a*y=y*star a}
       mul_mem':=fun {a b} ⟨ha1,ha2⟩ ⟨hb1,hb2⟩ =>
         ⟨by rw[mAs,hb1,<- mAs,ha1,mAs],
          by rw[sMl,mAs,ha2,<- mAs,hb2,mAs]⟩
       one_mem':=⟨by simp,by simp⟩
       add_mem':=fun {a b} ⟨ha1,ha2⟩ ⟨hb1,hb2⟩ =>
         ⟨by rw[add_mul,mul_add,ha1,hb1],by rw[star_add,add_mul,mul_add,ha2,hb2]⟩
       zero_mem':=⟨by simp,by simp⟩
       algebraMap_mem':=fun c =>
         ⟨by simp[aAM],
          by simp[aAM]⟩
       star_mem':=fun {a} ⟨ha1,ha2⟩=>⟨ha2,by simpa using ha1⟩ }
    exact fun a ha=>(L3 l I r (S:=C_y) (fun g hg=>hy g hg)) ha
  . intro y hy
    rw[sLM,sMC] at hy ⊢;exact fun g hg=>hy g (h309 hg)
 have h511:(gVN d l I r:Set (GH d l I r →L[KK] GH d l I r))=(StarSubalgebra.centralizer KK (StarSubalgebra.centralizer KK (Y6 (d:=d) l I r:Set (GH d l I r →L[KK] GH d l I r)):Set (GH d l I r →L[KK] GH d l I r)):Set (GH d l I r →L[KK] GH d l I r)):=by
  change (StarSubalgebra.centralizer KK (StarSubalgebra.centralizer KK (gG d l I r):Set (GH d l I r →L[KK] GH d l I r)):Set (GH d l I r →L[KK] GH d l I r))=_;rw[h23]
 rw[h511,e8 (StarSubalgebra.centralizer KK (Y6 (d:=d) l I r:Set (GH d l I r →L[KK] GH d l I r))),e8 (Y6 (d:=d) l I r)]
lemma D4 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (h8:∀ a:O,∃ t:Rd d,t+ᵥa∈I) (hF:IOE (fB d I r)) :
 let R₀:Set (GH d l I r →L[KK] GH d l I r) :=
  W2 l I r hr xi0 hmp hF '' (Y6 (d:=d) l I r:Set _)
 (gVN d l I r:Set _)=Set.centralizer R₀ ∧
 (∀ T∈gVN d l I r,(star T) (X8 l I r hd hr xi0 hmp h6 hF)=K5 l I r hr xi0 hmp hF (T (X8 l I r hd hr xi0 hmp h6 hF))) ∧
 (∀ T∈gVN d l I r,T (X8 l I r hd hr xi0 hmp h6 hF)=0->T=0) ∧
 (∀ S∈gVN d l I r,∀ T∈gVN d l I r,⟪X8 l I r hd hr xi0 hmp h6 hF,(S*T) (X8 l I r hd hr xi0 hmp h6 hF)⟫_KK=⟪X8 l I r hd hr xi0 hmp h6 hF,(T*S) (X8 l I r hd hr xi0 hmp h6 hF)⟫_KK):=by
 have h:=Q49 (Y6 (d:=d) l I r) (X8 l I r hd hr xi0 hmp h6 hF) (K5 l I r hr xi0 hmp hF) (M3 l I r hr xi0 hmp hF) (T7 l I r hd hr xi0 hmp h6 hF) (Q72 l I r hr xi0 hmp hF) (Q62 l I r hd hr xi0 hmp h6 h8 hF) (Q57 l I r hd hr xi0 hmp h6 hF) (W2 l I r hr xi0 hmp hF) (fun T x=>B9 l I r hr xi0 hmp hF T x) (N2 l I r hd hr xi0 hmp h6 hF);dsimp only at h ⊢
 have h120:(gVN d l I r:Set _)=Set.centralizer (W2 l I r hr xi0 hmp hF '' (Y6 (d:=d) l I r:Set _)):=by
  rw[Q17,h.1]
 refine ⟨h120,fun T hT=>h.2.1 T (h120 ▸ hT),fun T hT=>h.2.2.1 T (h120 ▸ hT),fun S hS T hT=>h.2.2.2 S (h120 ▸ hS) T (h120 ▸ hT)⟩
lemma J6 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (h8:∀ e:O,∃ t:Rd d,t+ᵥe∈I) (hF:IOE (fB d I r)) (T:GH d l I r →L[KK] GH d l I r):T∈gVN d l I r ↔
 ∀ g∈gG d l I r,T*W2 l I r hr xi0 hmp hF g=W2 l I r hr xi0 hmp hF g*T:=by
 have hha:=D4 l I r hd hr xi0 hmp h6 h8 hF
 constructor
 . intro hT g hg
   have hT':T∈Set.centralizer (W2 l I r hr xi0 hmp hF '' (Y6 (d:=d) l I r:Set _)):=hha.1 ▸ hT;exact (hT' (W2 l I r hr xi0 hmp hF g) ⟨g,F3 l I r hg,rfl⟩).symm
 . intro u6
   have h415:∀ a∈Y6 (d:=d) l I r,W2 l I r hr xi0 hmp hF a*T=T*W2 l I r hr xi0 hmp hF a:=by
    let S:StarSubalgebra KK (GH d l I r →L[KK] GH d l I r) :=
     { carrier:={a | W2 l I r hr xi0 hmp hF a*T=T*W2 l I r hr xi0 hmp hF a ∧
         W2 l I r hr xi0 hmp hF (star a)*T=T*W2 l I r hr xi0 hmp hF (star a)}
       mul_mem':=fun {a b} ⟨ha1,ha2⟩ ⟨hb1,hb2⟩ =>
         ⟨by rw[Q78,mAs,ha1,<- mAs,hb1,mAs],
          by rw[sMl,Q78,mAs,hb2,<- mAs,ha2,mAs]⟩
       one_mem':=⟨by simp[T0],by simp[T0]⟩
       add_mem':=fun {a b} ⟨ha1,ha2⟩ ⟨hb1,hb2⟩ =>
         ⟨by rw[Q79,add_mul,mul_add,ha1,hb1],
          by rw[star_add,Q79,add_mul,mul_add,ha2,hb2]⟩
       zero_mem':=⟨by simp[Q70],by simp[Q70]⟩
       algebraMap_mem':=fun c =>
         ⟨by rw[aAM,Q69,T0];simp,
          by rw[aAM,star_smul,star_one,Q69,T0];simp⟩
       star_mem':=fun {a} ⟨ha1,ha2⟩=>⟨ha2,by simpa using ha1⟩ }
    have hle:Y6 (d:=d) l I r<=S:=L3 l I r fun g hg =>
     ⟨(u6 g hg).symm,(u6 (star g) (R7 l I r hd hr xi0 hmp h6 hF hg)).symm⟩
    exact fun a ha=>(hle ha).1
   have hT':T∈Set.centralizer (W2 l I r hr xi0 hmp hF '' (Y6 (d:=d) l I r:Set _)):=by
    rintro _ ⟨a,ha,rfl⟩;exact h415 a ha
   rw[<- sLM,hha.1];exact hT'
def Q58 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)):(gVN d l I r).toStarSubalgebra →ₗ[KK] KK where
 toFun T:=⟪X8 l I r hd hr xi0 hmp h6 hF,T.1 (X8 l I r hd hr xi0 hmp h6 hF)⟫_KK
 map_add' S T:=by simp[iAR]
 map_smul' c T:=by simp[iSR]
lemma D0 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (h8:∀ b:O,∃ t:Rd d,t+ᵥb∈I) (hF:IOE (fB d I r)):HasFaithfulNormalTracialState (gVN d l I r):=by
 have hha:=D4 l I r hd hr xi0 hmp h6 h8 hF;set a:=X8 l I r hd hr xi0 hmp h6 hF;refine ⟨Q58 l I r hd hr xi0 hmp h6 hF,?_,?_,?_,?_,?_⟩
 ·
  exact Q52 l I r hd hr xi0 hmp h6 h8 hF
 ·
  intro x
  have heq:Q58 l I r hd hr xi0 hmp h6 hF (star x*x)=((‖x.1 a‖^2:RR):KK):=by
   change ⟪a,((star x.1)*x.1) a⟫_KK=_;rw[ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,cSA,cAR,iSK];simp
  rw[heq];exact ⟨sNN _,Complex.ofReal_im _⟩
 ·
  intro x hx
  have heq:Q58 l I r hd hr xi0 hmp h6 hF (star x*x)=((‖x.1 a‖^2:RR):KK):=by
   change ⟪a,((star x.1)*x.1) a⟫_KK=_;rw[ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,cSA,cAR,iSK];simp
  rw[heq] at hx;have hx0:x.1 a=0:=norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp hx));exact sEt (hha.2.2.1 x.1 x.2 hx0)
 ·
  intro x y;exact hha.2.2.2 x.1 x.2 y.1 y.2
 ·
  intro ι p s _ _ s8;exact (innerSL KK a).hasSum (s8 a)
lemma Q44 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (h8:∀ a:O,∃ t:Rd d,t+ᵥa∈I) (hF:IOE (fB d I r)):Nontrivial (gVN d l I r):=by
 refine ⟨⟨1,0,fun h=>?_⟩⟩
 have h1:=cAg (fun T:gVN d l I r =>
  ⟪X8 l I r hd hr xi0 hmp h6 hF,T.1 (X8 l I r hd hr xi0 hmp h6 hF)⟫_KK) h
 simp only[OneMemClass.coe_one,cOA,ZeroMemClass.coe_zero,cZA,inner_zero_right,Q52 l I r hd hr xi0 hmp h6 h8 hF] at h1;exact one_ne_zero h1
lemma N7 {H:Type*}
 [NormedAddCommGroup H] [InnerProductSpace KK H] [CompleteSpace H]
 (M:VNA H)
 (a:M.toStarSubalgebra →ₗ[KK] KK)
 (p2:∀ x:M.toStarSubalgebra,a (star x*x)=0->x=0)
 (b0:∀ x y:M.toStarSubalgebra,a (x*y)=a (y*x))
 {p:H →L[KK] H} (hp:p∈M) (q1:ISP p) :
 IsFiniteProjection M p:=by
 refine ⟨hp,q1,fun v hv h305 hqp=>?_⟩;set q:=v*star v;have hq:q∈M:=mMm hv (star_mem hv);have hvp:v*p=v:=L6 q1 h305;have h214:star q=q:=by simp[q,sMl]
 have h70:q*q=q:=by
  calc q*q=v*(star v*v)*star v:=by simp[q,mAs]
    _=(v*p)*star v:=by rw[h305]
    _=v*star v:=by rw[hvp]
 have hpq:p*q=q:=by
  have h:=cAg star hqp;simp only[sMl,q1.2.star_eq,h214] at h;exact h
 let pM:M.toStarSubalgebra:=⟨p,hp⟩;let qM:M.toStarSubalgebra:=⟨q,hq⟩;let vM:M.toStarSubalgebra:=⟨v,hv⟩;let e:M.toStarSubalgebra:=pM - qM
 have h504:star e=e:=sEt (by
  change star (p - q)=p - q
  rw[star_sub,q1.2.star_eq,h214])
 have h505:e*e=e:=sEt (by
  change (p - q)*(p - q)=p - q
  rw[sub_mul,mul_sub,mul_sub,q1.1.eq,h70,hqp,hpq];abel)
 have h827:a (star e*e)=0:=by
  rw[h504,h505];have h311:pM=star vM*vM:=sEt h305.symm;have h761:qM=vM*star vM:=sEt rfl;change a (pM - qM)=0;rw[map_sub,h311,h761,b0,sNZ]
 have he0:e=0:=p2 e h827;have h859:p - q=0:=cAg Subtype.val he0;exact (sub_eq_zero.mp h859).symm
lemma Q34 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (h8:∀ a:O,∃ t:Rd d,t+ᵥa∈I) (hF:IOE (fB d I r)):∀ p∈gVN d l I r,ISP p →
 IsFiniteProjection (gVN d l I r) p:=by
 obtain ⟨b,_,_,p2,b0,_⟩:=D0 l I r hd hr xi0 hmp h6 h8 hF
 exact fun _ hp q1 =>
  N7 (gVN d l I r) b p2 b0 hp q1
lemma Q80 (hmp:Hmp d l) (hunique:∀ b:Measure O,IsProbabilityMeasure b → (∀ t:Rd d,MP (t+ᵥ·) b b)->b=l)
 {A:Set O} (hA:MSt A)
 (j4:∀ t:Rd d,(indicator A (fun _:O=>(1:RR)))∘(t+ᵥ·) =ᵐ[l]
  indicator A (fun _:O=>(1:RR))) :
 l A=0\/l A=1:=by
 by_contra h
 push Not at h
 rcases h with ⟨h364,h363⟩;have h42:l A < ⊤:=mLT l A;have hA_lt_one:l A < 1:=lt_of_le_of_ne (prob_le_one) h363;let b:Measure O:=(l A)⁻¹•l.restrict A
 have h445:IsProbabilityMeasure b:=by
  constructor
  simp only[b,mSm,sEM,mRs msU,Set.univ_inter];exact eIM h364 h42.ne
 have h736:∀ t:Rd d,MP (t+ᵥ·) b b:=fun t=>by
  refine ⟨(cCV t).measurable,?_⟩;ext S hS;rw[mMp (cCV t).measurable hS];simp only[b,mSm,sEM,mRs ((cCV t).measurable hS),mRs hS];congr 1
  have h470:(t+ᵥ·)⁻¹'A =ᵐ[l] A:=by
   filter_upwards[j4 t] with a hω;simp only[Function.comp_apply] at hω;apply propext;change a∈(t+ᵥ·)⁻¹'A↔a∈A
   by_cases h1:t+ᵥa∈A <;> by_cases h2:a∈A
   . exact iff_of_true h1 h2
   . rw[iom h1,ion h2] at hω;norm_num at hω
   . rw[ion h1,iom h2] at hω;norm_num at hω
   . exact iff_of_false h1 h2
  have h1:l ((t+ᵥ·)⁻¹'S∩A)=l ((t+ᵥ·)⁻¹'S∩(t+ᵥ·)⁻¹'A):=measure_congr (Filter.EventuallyEq.inter Filter.EventuallyEq.rfl h470.symm);rw[h1,<- Set.preimage_inter,(hmp t).measure_preimage (hS.inter hA).nullMeasurableSet]
 have h737:b=l:=hunique b h445 h736
 have h446:l A=1:=by
  have:=cAg (fun m:Measure O=>m A) h737;simp only[b,mSm,sEM,mRs hA,Set.inter_self] at this;rw[eIM h364 h42.ne] at this;exact this.symm
 exact h363 h446
lemma S4 (hmp:Hmp d l) (hunique:∀ b:Measure O,IsProbabilityMeasure b → (∀ t:Rd d,MP (t+ᵥ·) b b)->b=l)
 {f:O->RR} (h7:MBl f)
 (j4:∀ t:Rd d,(f∘(t+ᵥ·)) =ᵐ[l] f) :
 ∃ c:RR,f =ᵐ[l] fun _=>c:=by
 have h01:∀ x:RR,l {a | f a<=x}=0\/l {a | f a<=x}=1:=fun x=>by
  refine Q80 l hmp hunique (mSB h7 mCs) fun t=>?_
  filter_upwards[j4 t] with a hω;simp only[Function.comp_apply] at hω ⊢
  by_cases hx:f a<=x
  . rw[iom (show t+ᵥa∈{a | f a<=x} by change f (t+ᵥa)<=x;rw[hω];exact hx),iom (show a∈{a | f a<=x} from hx)]
  . rw[ion (show t+ᵥa∉{a | f a<=x} by change ¬f (t+ᵥa)<=x;rw[hω];exact hx),ion (show a∉{a | f a<=x} from hx)]
 let S:Set RR:={x:RR | l {a | f a<=x}=1}
 have h157:S.Nonempty:=by
  have hU:(⋃ n:ℕ,{a:O | f a<=(n:RR)})=univ:=by
   ext a;simp only[mIU,mSO,mUv,iff_true];exact exists_nat_ge (f a)
  have y5:Tendsto (fun n:ℕ=>l {a:O | f a<=(n:RR)}) atTop (𝓝 (l univ)):=by
   rw[<- hU]
   exact tendsto_measure_iUnion_atTop (fun m n hmn a (h:f a<=_) =>
    show f a<=(n:RR) from le_trans h (Nat.cast_le.mpr hmn))
  rw[measure_univ] at y5;have hev:∀ᶠ n:ℕ in atTop,(1 / 2:ℝ≥0∞) < l {a:O | f a<=(n:RR)}:=y5.eventually (Ioi_mem_nhds (by norm_num:(1 / 2:ℝ≥0∞) < 1));obtain ⟨n,hn⟩:=hev.exists;refine ⟨(n:RR),?_⟩;rcases h01 (n:RR) with h0 | h1
  . rw[h0] at hn;norm_num at hn
  . exact h1
 have h192:BddBelow S:=by
  have hI:(⋂ n:ℕ,{a:O | f a<=-(n:RR)})=∅:=by
   ext a;simp only[Set.mem_iInter,mSO,mEF2,iff_false,not_forall,not_le];obtain ⟨n,hn⟩:=exists_nat_gt (-f a);exact ⟨n,by linarith⟩
  have y5:Tendsto (fun n:ℕ=>l {a:O | f a<=-(n:RR)}) atTop (𝓝 (l ∅)):=by
   rw[<- hI]
   exact tendsto_measure_iInter_atTop (fun n=>(mSB h7 mCs).nullMeasurableSet) (fun m n hmn a (h:f a<=_) =>
    show f a<=-(m:RR) from le_trans h (neg_le_neg (Nat.cast_le.mpr hmn)))
    ⟨0,mNT l _⟩
  rw[measure_empty] at y5;have hev:∀ᶠ n:ℕ in atTop,l {a:O | f a<=-(n:RR)} < 1:=y5.eventually (Iio_mem_nhds zero_lt_one);obtain ⟨n,hn⟩:=hev.exists;refine ⟨-(n:RR),fun x hx=>?_⟩
  by_contra hlt;push Not at hlt
  have h111:l {a:O | f a<=x}<=l {a:O | f a<=-(n:RR)}:=measure_mono fun a (h:f a<=x)=>show f a<=-(n:RR) from le_trans h hlt.le;rw[hx] at h111;exact not_lt_of_ge h111 hn
 set c:=sInf S;refine ⟨c,?_⟩
 have h644:∀ k:ℕ,∀ᵐ a ∂l,f a<=c+((k:RR)+1)⁻¹:=fun k=>by
  obtain ⟨x,hxS,h303⟩:=Real.lt_sInf_add_pos h157 (by positivity:(0:RR) < ((k:RR)+1)⁻¹)
  have h1:l {a | f a<=c+((k:RR)+1)⁻¹}=1:=lAS prob_le_one (hxS ▸ measure_mono fun a (h:f a<=x) =>
   show f a<=c+((k:RR)+1)⁻¹ from le_trans h h303.le)
  rw[aIF];have h355:=measure_compl (s:={a:O | f a<=c+((k:RR)+1)⁻¹}) (mSB h7 mCs) (mNT l _);rw[measure_univ,h1,tsub_self] at h355;simpa[Set.compl_def] using h355
 have h653:∀ k:ℕ,∀ᵐ a ∂l,c - ((k:RR)+1)⁻¹ < f a:=fun k=>by
  have h108:c - ((k:RR)+1)⁻¹∉S:=fun h=>by
   have hle:=csInf_le h192 h;have u3:(0:RR) < ((k:RR)+1)⁻¹:=by positivity
   linarith
  have h0:l {a | f a<=c - ((k:RR)+1)⁻¹}=0:=(h01 _).resolve_right h108;rw[aIF]
  convert h0 using 2;ext a;simp
 filter_upwards[aeA.mpr h644,aeA.mpr h653] with a hle hgt;apply lAS
 . by_contra h;push Not at h
   obtain ⟨k,hk⟩:=exists_nat_one_div_lt (sub_pos.mpr h);have:=hle k;rw[one_div] at hk;linarith
 . by_contra h;push Not at h
   obtain ⟨k,hk⟩:=exists_nat_one_div_lt (sub_pos.mpr h);have:=hgt k;rw[one_div] at hk;linarith
lemma Q35 (hmp:Hmp d l) (hunique:∀ b:Measure O,IsProbabilityMeasure b → (∀ t:Rd d,MP (t+ᵥ·) b b)->b=l)
 {G:O->KK} (u0:MBl G)
 (j4:∀ t:Rd d,(G∘(t+ᵥ·)) =ᵐ[l] G) :
 ∃ c:KK,G =ᵐ[l] fun _=>c:=by
 obtain ⟨c_re,hre⟩:=S4 l hmp hunique (Complex.continuous_re.measurable.comp u0) (fun t=>(j4 t).mono fun a hω=>cAg Complex.re hω);obtain ⟨c_im,him⟩:=S4 l hmp hunique (Complex.continuous_im.measurable.comp u0) (fun t=>(j4 t).mono fun a hω=>cAg Complex.im hω);refine ⟨⟨c_re,c_im⟩,?_⟩;filter_upwards[hre,him] with a h1 h2;exact cEx h1 h2
lemma Q56 (hd:0 < d) (hr:0 < r) (xi0:I) (hfree:∀ (t:Rd d) (e:O),t+ᵥe=e->t=0) (hmp:Hmp d l) (hunique:∀ u:Measure O,IsProbabilityMeasure u → (∀ t:Rd d,MP (t+ᵥ·) u u)->u=l) (h6:IsClosed I) (h8:∀ e:O,∃ t:Rd d,t+ᵥe∈I) (hF:IOE (fB d I r)):IsFactor (gVN d l I r):=by
 set M:=gVN d l I r;set nuT:=gM d l I r;set u:=tM d l I r;set a:=X8 l I r hd hr xi0 hmp h6 hF;set c_norm:=F9 d l I r;have j8:0 < c_norm:=Q22 l I r hr hmp h8 hF;have hha:=D4 l I r hd hr xi0 hmp h6 h8 hF;intro z hzM h709
 have e5:∀ᵐ o ∂nuT,o∉K4 d I->(z a:TG d I->KK) o=0:=by
  have h210:∀ (f:I->KK) (v8:MBl f) (C:RR) (hC:0<=C) (h9:∀ j,‖f j‖<=C),∀ᵐ o ∂nuT,(f (Q1 d I o) - f o.1.2)*(z a:TG d I->KK) o=0:=by
   intro f v8 C hC h9;have h690:X1 l I r f v8 C hC h9∈M:=J6 l I r hd hr xi0 hmp h6 h8 hF _ |>.mpr fun g hg=>F4 l I r hd hr xi0 hmp h6 hF (G6 l I r f v8 C hC h9) hg;have h250:z*X1 l I r f v8 C hC h9=X1 l I r f v8 C hC h9*z:=h709 _ h690
   have h249:z*X6 l I r f v8 C hC h9=X6 l I r f v8 C hC h9*z:=by
    rw[<- Q42 l I r hr xi0 hmp hF f v8 C hC h9];exact (J6 l I r hd hr xi0 hmp h6 h8 hF z).mp hzM
     _ (G6 l I r f v8 C hC h9)
   have h68:X1 l I r f v8 C hC h9 (z a)=X6 l I r f v8 C hC h9 (z a):=by
    have h1:X1 l I r f v8 C hC h9 (z a)=z (X1 l I r f v8 C hC h9 a):=(cAg (fun T:GH d l I r →L[KK] GH d l I r=>T a) h250).symm;have h2:z (X6 l I r f v8 C hC h9 a)=X6 l I r f v8 C hC h9 (z a):=cAg (fun T:GH d l I r →L[KK] GH d l I r=>T a) h249;rw[h1,M0,h2]
   filter_upwards[ J1 (ν:=nuT) (fun o=>f (Q1 d I o)) (v8.comp (Y4 I)) C hC (fun o=>h9 _) (z a),J1 (ν:=nuT) (fun o=>f o.1.2) (v8.comp (mSn.comp mSb)) C hC (fun o=>h9 _) (z a)] with o h1 h2
   have h3:(X1 l I r f v8 C hC h9 (z a):TG d I->KK) o=(X6 l I r f v8 C hC h9 (z a):TG d I->KK) o:=by
    rw[h68]
   simp only[X1,X6] at h3;rw[h1,h2] at h3;rw[sub_mul,h3,sNZ]
  obtain ⟨B,h704,_,w3⟩:=TopologicalSpace.exists_countable_basis I
  haveI:Countable B:=h704.to_subtype
  have hall:∀ᵐ o ∂nuT,∀ U:B,(indicator U.1 (fun _:I=>(1:KK)) (Q1 d I o) - indicator U.1 (fun _:I=>(1:KK)) o.1.2)*(z a:TG d I->KK) o=0:=aeA.mpr fun U =>
   h210 (indicator U.1 fun _=>(1:KK)) (mCs.indicator (w3.isOpen U.2).measurableSet)
    1 zLO (fun j=>by by_cases h:j∈U.1 <;> simp[h])
  filter_upwards[hall] with o hγ hnotdiag
  have hne:Q1 d I o≠o.1.2:=fun heq=>hnotdiag (by
   have h1:o.1.1+ᵥo.1.2.1=o.1.2.1:=cAg Subtype.val heq
   exact hfree o.1.1 o.1.2.1 h1)
  obtain ⟨U,hUB,hrU,h770⟩:=w3.exists_subset_of_mem_open hne (isOpen_ne (x:=o.1.2));have c8:=hγ ⟨U,hUB⟩;have hnot:o.1.2∉U:=fun h=>h770 h rfl;rw[iom hrU,ion hnot,sub_zero,oMl] at c8;exact c8
 have p3:MP (fun j:I=>(⟨(0,j),by simpa using j.2⟩:TG d I))
  u (nuT.restrict (K4 d I)):=by
  have h0:=L0 l I r hd hr xi0 hmp h6 hF 0
  have g4:Q2 d I r 0=univ:=by
   ext j;simp only[Q2,zero_vadd,mSO,mUv,iff_true]
   exact ⟨(j,⟨0,mBS hr⟩),⟨trivial,mBS (half_pos hr)⟩,
    by change (0:Rd d)+ᵥj.1=j.1;exact zero_vadd _ _⟩
  have t2:∀ j:I,Q3 d I r hr xi0 0 j=0:=fun j =>
   (F5 I r hr xi0 hF (q:=0) (t:=0) (ξ:=j)
    (by simpa using j.2) (by rw[sub_zero,nS0];exact half_pos hr)).2.1
  have h694:{o:TG d I |
   o.1.2∈Q2 d I r 0/\o.1.1=Q3 d I r hr xi0 0 o.1.2}=K4 d I:=by
   ext o;simp[g4,t2,K4]
  have u4:(fun j:I =>
   open Classical in
   if h:j∈Q2 d I r 0 then (⟨(Q3 d I r hr xi0 0 j,j),by
    rw[(Z6 I r hr xi0 hF h).2.2.1]
    exact (Q4 d I r hr xi0 0 j).2⟩:TG d I)
   else ⟨(0,j),by simpa using j.2⟩) =
   fun j:I=>(⟨(0,j),by simpa using j.2⟩:TG d I):=by
   funext j;rw[dif_pos (g4 ▸ mUv j)];exact sEt (pEx (t2 j) rfl)
  refine ⟨?_,?_⟩
  . have hm:=h0.measurable;rwa[u4] at hm
  . have h162:=h0.map_eq;rwa[u4,h694,g4,Measure.restrict_univ] at h162
 set h₀:TG d I->KK:=(aSM (z a)).mk _;have h564:MBl h₀:=(aSM (z a)).measurable_mk;have h184:(z a:TG d I->KK) =ᵐ[nuT] h₀:=(aSM (z a)).ae_eq_mk;let g₀:I->KK:=fun j=>((c_norm:KK)⁻¹)*h₀ ⟨(0,j),by simpa using j.2⟩
 have h218:MBl g₀:=mCs.mul (h564.comp p3.measurable)
 have h271:∀ᵐ j ∂u,‖g₀ j‖<=‖z‖:=by
  have h419:∀ k:ℕ,u {j:I | ‖z‖+((k:RR)+1)⁻¹ < ‖g₀ j‖}=0:=by
   intro k;set A:Set I:={j:I | ‖z‖+((k:RR)+1)⁻¹ < ‖g₀ j‖};have b9:MSt A:=measurableSet_lt mCs h218.norm
   have h196:X6 l I r (indicator A fun _=>(1:KK)) (mCs.indicator b9) 1 zLO (fun j=>by by_cases h:j∈A <;> simp[h]) (z a)=z (X6 l I r (indicator A fun _=>(1:KK)) (mCs.indicator b9) 1 zLO (fun j=>by by_cases h:j∈A <;> simp[h]) a):=by
    have u6:z*X6 l I r (indicator A fun _=>(1:KK)) (mCs.indicator b9) 1 zLO (fun j=>by by_cases h:j∈A <;> simp[h])=X6 l I r (indicator A fun _=>(1:KK)) (mCs.indicator b9) 1 zLO (fun j=>by by_cases h:j∈A <;> simp[h])*z:=by
     rw[<- Q42 l I r hr xi0 hmp hF];exact (J6 l I r hd hr xi0 hmp h6 h8 hF z).mp hzM
      _ (G6 l I r _ _ 1 zLO _)
    exact (cAg (fun T:GH d l I r →L[KK] GH d l I r=>T a) u6).symm
   set S_A:=X6 (d:=d) l I r (indicator A fun _=>(1:KK)) (mCs.indicator b9) 1 zLO (fun j=>by by_cases h:j∈A <;> simp[h])
   have h129:‖S_A (z a)‖^2<=(‖z‖*‖S_A a‖)^2:=by
    rw[h196];exact pLE (nNN _) (z.le_opNorm _) 2
   have h163:‖S_A (z a)‖^2=∫ j in A,c_norm^2*‖g₀ j‖^2 ∂u:=by
    rw[J3]
    have h1:∫ o,‖(S_A (z a):TG d I->KK) o‖^2 ∂nuT=∫ o in K4 d I,‖indicator A (fun _=>(1:KK)) o.1.2*h₀ o‖^2 ∂nuT:=by
     rw[<- iIn (P0 I)]
     refine iCA ?_
     filter_upwards[J1 _ _ 1 zLO _ (z a),h184,e5] with o h1 h2 h3;simp only[S_A,X6] at h1 ⊢;rw[h1]
     by_cases b5:o∈K4 d I
     . rw[iom b5,h2]
     . rw[ion b5,h3 b5,mZr,nS0,zP2 tN2]
    rw[h1,<- p3.map_eq,iMp p3.measurable.aemeasurable
     (by rw[p3.map_eq]
         exact (((mCs.indicator b9).comp (mSn.comp mSb)).mul
           h564).norm.pow_const 2 |>.aestronglyMeasurable)]
    rw[<- iIn b9];refine iCA (fEF fun j=>?_)
    by_cases hη:j∈A
    . dsimp only
      rw[iom hη,iom hη,oMl];simp only[g₀,nML,norm_inv,Complex.norm_of_nonneg j8.le,mPw,inv_pow]
      field_simp[j8.ne']
    . simp[ion hη]
   have h589:‖S_A a‖^2=c_norm^2*(u A).toReal:=by
    rw[J3]
    have h1:∫ o,‖(S_A a:TG d I->KK) o‖^2 ∂nuT=∫ o in K4 d I,‖indicator A (fun _=>(1:KK)) o.1.2*(c_norm:KK)‖^2 ∂nuT:=by
     rw[<- iIn (P0 I)]
     refine iCA ?_
     filter_upwards[J1 _ _ 1 zLO _ a,G9 l I r hd hr xi0 hmp h6 hF] with o h1 h2;simp only[S_A,X6] at h1 ⊢;rw[h1,h2]
     by_cases b5:o∈K4 d I
     . rw[iom b5,iom b5]
     . rw[ion b5,ion b5,mZr,nS0,zP2 tN2]
    rw[h1,<- p3.map_eq,iMp p3.measurable.aemeasurable
     (by rw[p3.map_eq]
         exact (((mCs.indicator b9).comp (mSn.comp mSb)).mul
           mCs).norm.pow_const 2 |>.aestronglyMeasurable)]
    have h2:(fun j:I=>‖indicator A (fun _=>(1:KK)) j*(c_norm:KK)‖^2)=indicator A (fun _=>c_norm^2):=by
     funext j;by_cases hη:j∈A
     . simp[iom hη,Complex.norm_of_nonneg j8.le]
     . simp[ion hη]
    rw[h2,iIn b9,setIntegral_const,sEM,mul_comm,Measure.real_def]
   have h873:c_norm^2*(‖z‖+((k:RR)+1)⁻¹)^2*(u A).toReal ≤
    ∫ j in A,c_norm^2*‖g₀ j‖^2 ∂u:=by
    have h134:IntegrableOn (fun j=>c_norm^2*‖g₀ j‖^2) A u:=by
     have h650:Integrable (fun o=>‖h₀ o‖^2) nuT:=(((lpM (z a)).ae_eq h184).norm).integrable_sq;have h270:Integrable (fun j:I=>‖h₀ ⟨(0,j),by simpa using j.2⟩‖^2) u:=p3.integrable_comp_of_integrable h650.integrableOn
     have heq:(fun j:I=>c_norm^2*‖g₀ j‖^2)=fun j=>‖h₀ ⟨(0,j),by simpa using j.2⟩‖^2:=by
      funext j;simp only[g₀,nML,norm_inv,Complex.norm_of_nonneg j8.le,mPw,inv_pow]
      field_simp[j8.ne']
     rw[heq];exact h270.integrableOn
    have h167:u A < ⊤:=lt_of_le_of_lt (measure_mono (subset_univ A)) (J8 l I r hr hF)
    have h187:∫ _ in A,c_norm^2*(‖z‖+((k:RR)+1)⁻¹)^2 ∂u=c_norm^2*(‖z‖+((k:RR)+1)⁻¹)^2*(u A).toReal:=by
     rw[setIntegral_const,sEM,mul_comm,Measure.real_def]
    rw[<- h187]
    refine setIntegral_mono_on (integrableOn_const h167.ne) h134 b9 fun j hη=>?_
    refine mLL ?_ (sNN _);exact pLE (by positivity) (le_of_lt hη) 2
   rw[h163,mPw,h589] at h129
   have hlt_sq:‖z‖^2 < (‖z‖+((k:RR)+1)⁻¹)^2:=by
    have u3:(0:RR) < ((k:RR)+1)⁻¹:=by positivity
    nlinarith [nNN z]
   have h376:(u A).toReal=0:=by
    by_contra hne0
    have u3:0 < (u A).toReal:=lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne0);have h1:c_norm^2*(‖z‖+((k:RR)+1)⁻¹)^2*(u A).toReal ≤
     ‖z‖^2*(c_norm^2*(u A).toReal):=h873.trans h129
    have h2:0 < c_norm^2*(u A).toReal:=mul_pos (sq_pos_of_pos j8) u3;nlinarith
   have h167:u A < ⊤:=lt_of_le_of_lt (measure_mono (subset_univ A)) (J8 l I r hr hF)
   by_contra hne
   exact (eTP hne h167.ne).ne' h376
  have h484:u (⋃ k:ℕ,{j:I | ‖z‖+((k:RR)+1)⁻¹ < ‖g₀ j‖})=0:=mI0 h419;rw[aIF];refine mMN (fun j hη=>?_) h484;simp only[mSO,not_le] at hη;obtain ⟨k,hk⟩:=exists_nat_one_div_lt (sub_pos.mpr hη);rw[one_div] at hk;exact mIU.mpr ⟨k,show ‖z‖+((k:RR)+1)⁻¹ < ‖g₀ j‖ by linarith⟩
 let g:I->KK:=fun j=>if ‖g₀ j‖<=‖z‖ then g₀ j else 0;have j6:MBl g:=Measurable.ite (mSB h218.norm mCs) h218 mCs;have q5:∀ j,‖g j‖<=‖z‖:=fun j=>by simp only[g];split_ifs with h;exact h;simp
 have h787:g =ᵐ[u] g₀:=h271.mono fun j hη=>if_pos hη
 have h123:z=X1 l I r g j6 ‖z‖ (nNN z) q5:=by
  have h535:X1 l I r g j6 ‖z‖ (nNN z) q5∈M:=J6 l I r hd hr xi0 hmp h6 h8 hF _ |>.mpr fun op hop=>F4 l I r hd hr xi0 hmp h6 hF (G6 l I r g j6 ‖z‖ (nNN z) q5) hop
  have h581:((z - X1 l I r g j6 ‖z‖ (nNN z) q5:GH d l I r →L[KK] GH d l I r) a)=0:=by
   rw[cSb,sub_eq_zero];apply lpE
   have h208:∀ᵐ o ∂(nuT.restrict (K4 d I)),g o.1.2=g₀ o.1.2:=by
    rw[<- p3.map_eq];exact (ae_map_iff p3.measurable.aemeasurable (mEF (j6.comp (mSn.comp mSb)) (h218.comp (mSn.comp mSb)))).mpr h787
   have h272:∀ᵐ o ∂nuT,o∈K4 d I->g o.1.2=g₀ o.1.2:=(aeI (P0 I)).mp h208;filter_upwards[h184,e5,J1 (ν:=nuT) (fun o=>g (Q1 d I o)) (j6.comp (Y4 I)) ‖z‖ (nNN z) (fun o=>q5 _) a,G9 l I r hd hr xi0 hmp h6 hF,h272] with o hh0 hsupp hMg hξ hg_eq;simp only[X1] at hMg ⊢;rw[hMg,hξ]
   by_cases b5:o∈K4 d I
   . have v6:Q1 d I o=o.1.2:=by
      apply sEt;change o.1.1+ᵥo.1.2.1=o.1.2.1;rw[show o.1.1=0 from b5,zero_vadd]
     have hγ0:(⟨(0,o.1.2),by simpa using o.1.2.2⟩:TG d I)=o:=sEt (pEx (show (0:Rd d)=o.1.1 from b5.symm) rfl);rw[iom b5,v6,hg_eq b5,hh0];simp only[g₀,hγ0];have hc_ne:(c_norm:KK)≠0:=Complex.ofReal_ne_zero.mpr j8.ne'
     field_simp[hc_ne];rfl
   . rw[hsupp b5,ion b5,mZr]
  exact sub_eq_zero.mp (hha.2.2.1 _ (sub_mem hzM h535) h581)
 have h22:∀ n:ℕ,∀ᵐ j ∂u,j∈Q2 d I r (Z2 d n) →
  g (Q4 d I r hr xi0 (Z2 d n) j)=g j:=by
  intro n;set q:=Z2 d n;set Tn:=V1 l I r hd hr xi0 hmp h6 hF q (fun _=>(1:KK)) mCs
   1 zLO (fun _=>by simp)
  have h528:Tn∈M:=J6 l I r hd hr xi0 hmp h6 h8 hF _ |>.mpr fun op hop=>F4 l I r hd hr xi0 hmp h6 hF (N9 l I r hd hr xi0 hmp h6 hF q (fun _=>(1:KK))
   mCs 1 zLO (fun _=>by simp)) hop
  have h414:X1 l I r g j6 ‖z‖ (nNN z) q5*Tn=Tn*X1 l I r g j6 ‖z‖ (nNN z) q5:=by
   rw[<- h123];exact h709 Tn h528
  have h68:X1 l I r g j6 ‖z‖ (nNN z) q5 (Tn a)=Tn (X6 l I r g j6 ‖z‖ (nNN z) q5 a):=by
   rw[<- M0 l I r hd hr xi0 hmp h6 hF];exact cAg (fun T:GH d l I r →L[KK] GH d l I r=>T a) h414
  have h215:=L0 l I r hd hr xi0 hmp h6 hF q
  set Gq:Set (TG d I) :=
   {o | o.1.2∈Q2 d I r q/\o.1.1=Q3 d I r hr xi0 q o.1.2}
  have h514:∀ᵐ o ∂nuT,o∈Gq →
   g (Q1 d I o)*(c_norm:KK)=g o.1.2*(c_norm:KK):=by
   filter_upwards[ J1 (ν:=nuT) (fun o=>g (Q1 d I o)) (j6.comp (Y4 I)) ‖z‖ (nNN z) (fun o=>q5 _) (Tn a),B2 l I r hd hr xi0 hmp h6 hF q (fun _=>(1:KK)) mCs
    1 zLO (fun _=>by simp) a,
    B2 l I r hd hr xi0 hmp h6 hF q (fun _=>(1:KK)) mCs
     1 zLO (fun _=>by simp) (X6 l I r g j6 ‖z‖ (nNN z) q5 a),
    P6 l I r hd hr xi0 hmp h6 hF (G9 l I r hd hr xi0 hmp h6 hF),
    P6 l I r hd hr xi0 hmp h6 hF (J1 (ν:=nuT) (fun o=>g o.1.2) (j6.comp (mSn.comp mSb)) ‖z‖ (nNN z) (fun o=>q5 _) a)]
    with o hMg h898 hTnSg hξ_fib hSg_fib hγG
   have hsp:=Z6 I r hr xi0 hF hγG.1
   have z7:Q1 d I o=Q4 d I r hr xi0 q o.1.2:=by
    apply sEt;change o.1.1+ᵥo.1.2.1=_;rw[hγG.2,hsp.2.2.1]
   have p1:Q1 d I o∈Q2 d I r (-q):=z7 ▸ hsp.2.2.2.1;have hls:=Y7 I r hr xi0 hF q p1
   have c4:Z4 I r hr xi0 hF q o=⟨(0,o.1.2),by simpa using o.1.2.2⟩:=by
    apply sEt;rw[hls.1];apply pEx
    . rw[hγG.2,z7,hsp.2.2.2.2.2,add_neg_cancel]
    . rfl
   have h3:(X1 l I r g j6 ‖z‖ (nNN z) q5 (Tn a):TG d I->KK) o=(Tn (X6 l I r g j6 ‖z‖ (nNN z) q5 a):TG d I->KK) o:=by
    rw[h68]
   simp only[X1] at h3;rw[hMg,h898,hTnSg] at h3;simp only[iom (show o∈Q1 d I⁻¹'Q2 d I r (-q) from p1),oMl,c4] at h3;set s0:{s:Rd d // s+ᵥo.1.2.1∈I}:=⟨0,by simpa using o.1.2.2⟩
   have hξ0:(a:TG d I->KK) ⟨(0,o.1.2),by simpa using o.1.2.2⟩=(c_norm:KK):=by
    have:=hξ_fib s0;rw[iom (show (⟨(s0.1,o.1.2),s0.2⟩:TG d I)∈K4 d I from rfl)] at this;exact this
   have hSg0:(X6 l I r g j6 ‖z‖ (nNN z) q5 a:TG d I->KK)
    ⟨(0,o.1.2),by simpa using o.1.2.2⟩=g o.1.2*(c_norm:KK):=by
    have:=hSg_fib s0;simp only[X6] at this ⊢;rw[this,hξ0]
   rw[hξ0,hSg0] at h3;exact h3
  have h666:∀ᵐ o ∂(nuT.restrict Gq),g (Q1 d I o)=g o.1.2:=by
   have hc_ne:(c_norm:KK)≠0:=Complex.ofReal_ne_zero.mpr j8.ne';have h121:MSt Gq:=((Z9 I r hF q).measurableSet.preimage (mSn.comp mSb)).inter (mEF (mFs.comp mSb) ((W8 I r hr xi0 hF q).comp (mSn.comp mSb)));filter_upwards[(aeI h121).mpr h514] with o hγ;exact mul_right_cancel₀ hc_ne hγ
  have h515:=h215.quasiMeasurePreserving.ae h666;filter_upwards[(aeI (Z9 I r hF q).measurableSet).mp h515] with j hη hdom;have h1:=hη hdom;rw[dif_pos hdom] at h1
  have v6:Q1 d I ⟨(Q3 d I r hr xi0 q j,j),by
   rw[(Z6 I r hr xi0 hF hdom).2.2.1]
   exact (Q4 d I r hr xi0 q j).2⟩=Q4 d I r hr xi0 q j:=by
   apply sEt;exact (Z6 I r hr xi0 hF hdom).2.2.1
  rwa[v6] at h1
 set Ξ_good:Set I:=⋂ n:ℕ,{j:I | j∈Q2 d I r (Z2 d n) →
  g (Q4 d I r hr xi0 (Z2 d n) j)=g j}
 have f2:MSt Ξ_good:=by
  refine MeasurableSet.iInter fun n=>?_
  have heq:{j:I | j∈Q2 d I r (Z2 d n) →
   g (Q4 d I r hr xi0 (Z2 d n) j)=g j} =
   (Q2 d I r (Z2 d n))ᶜ ∪
   {j:I | (g∘Q4 d I r hr xi0 (Z2 d n)) j=g j}:=by
   ext j;simp[imp_iff_not_or]
  rw[heq];exact (Z9 I r hF (Z2 d n)).measurableSet.compl.union (mEF (j6.comp (W3 I r hr xi0 hF (Z2 d n))) j6)
 have h16:u Ξ_goodᶜ=0:=by
  have hae:∀ᵐ j ∂u,j∈Ξ_good:=by
   filter_upwards[aeA.mpr h22] with j hη;exact Set.mem_iInter.mpr hη
  rwa[aIF] at hae
 have b3:∀ j∈Ξ_good,∀ (s:Rd d) (hs:s+ᵥj.1∈I),g ⟨s+ᵥj.1,hs⟩=g j:=by
  intro j hη s hs;obtain ⟨n,hn⟩:=Q16 d s (half_pos hr);have c8:=F5 I r hr xi0 hF hs hn;have h648:=Set.mem_iInter.mp hη n c8.1;have heq:Q4 d I r hr xi0 (Z2 d n) j=⟨s+ᵥj.1,hs⟩:=sEt c8.2.2;rwa[heq] at h648
 set V:Set O:=range (fB d I r);have y1:IsOpen V:=hF.isOpen_range
 have h55:∀ e:O,∃ n:ℕ,Z2 d n+ᵥe∈V:=fun e=>by
  obtain ⟨t,ht⟩:=h8 e;obtain ⟨n,hn⟩:=Q16 d t hr;refine ⟨n,⟨⟨⟨t+ᵥe,ht⟩,⟨Z2 d n - t,by rw[mBl,dZR,nSN];exact hn⟩⟩,?_⟩⟩
  change (Z2 d n - t)+ᵥ(t+ᵥe)=Z2 d n+ᵥe;rw[vVd,sAC]
 classical
 let idx:O->ℕ:=fun e=>Nat.find (h55 e);let G:O->KK:=fun e=>g (Q7 d I r hr xi0 (Z2 d (idx e)+ᵥe)).1;have f7:∀ e:O,Z2 d (idx e)+ᵥe∈V:=fun e=>Nat.find_spec (h55 e)
 have u0:MBl G:=by
  have h480:∀ n:ℕ,MSt {e:O | idx e=n}:=fun n=>by
   have heq:{e:O | idx e=n}=((Z2 d n+ᵥ·)⁻¹'V) \ ⋃ m < n,((Z2 d m+ᵥ·)⁻¹'V):=by
    ext e;simp only[mSO,mem_diff,mPI,mIU,exists_prop,not_exists,not_and,idx,Nat.find_eq_iff]
   rw[heq]
   exact (y1.measurableSet.preimage (cCV _).measurable).diff (MeasurableSet.biUnion (Set.to_countable _) fun m _ =>
    y1.measurableSet.preimage (cCV _).measurable)
  intro S hS
  have b4:G⁻¹'S=⋃ n:ℕ,({e:O | idx e=n}∩(fun e=>g (Q7 d I r hr xi0 (Z2 d n+ᵥe)).1)⁻¹'S):=by
   ext e;simp only[mPI,mIU,mII,mSO,G];exact ⟨fun h=>⟨idx e,rfl,h⟩,by rintro ⟨n,rfl,h⟩;exact h⟩
  rw[b4];exact msI fun n=>(h480 n).inter (((j6.comp (mFs.comp (K3 I r hr xi0 hF))).comp (cCV (Z2 d n)).measurable) hS)
 set Z_bad:Set O:=fB d I r '' (Ξ_goodᶜ×ˢuniv)
 have z4:l Z_bad=0:=by
  have n2:MSt (Ξ_goodᶜ×ˢ(univ:Set (Metric.ball (0:Rd d) r))):=f2.compl.prod msU;have h1:l Z_bad=(l.comap (fB d I r)) (Ξ_goodᶜ×ˢuniv):=(mCm _ hF.injective (fun s hs=>hF.measurableEmbedding.measurableSet_image.mpr hs) _ n2).symm
  have:IsFiniteMeasure (volume.comap (Subtype.val:Metric.ball (0:Rd d) r->Rd d)):=by
   constructor
   rw[mCm _ sVI (fun s hs=>(meS iOB.measurableSet).measurableSet_image.mpr hs)
    _ msU,image_univ,sRC]
   exact G2 hr
  rw[h1,B4 l I r hd hr hmp hF,mPP,h16,zMl]
 have h695:∀ t:Rd d,(G∘(t+ᵥ·)) =ᵐ[l] G:=fun t=>by
  set Nt:Set O:=(⋃ n:ℕ,(Z2 d n+ᵥ·)⁻¹'Z_bad)∪(⋃ n:ℕ,((Z2 d n+t)+ᵥ·)⁻¹'Z_bad)
  have h431:l Nt=0:=by
   refine measure_union_null ?_ ?_
   . refine mI0 fun n=>?_
     rw[(hmp (Z2 d n)).measure_preimage (hF.measurableEmbedding.measurableSet_image.mpr (f2.compl.prod msU)).nullMeasurableSet];exact z4
   . refine mI0 fun n=>?_
     rw[(hmp (Z2 d n+t)).measure_preimage (hF.measurableEmbedding.measurableSet_image.mpr (f2.compl.prod msU)).nullMeasurableSet];exact z4
  have h689:∀ᵐ e ∂l,e∉Nt:=by rw[aIF];simpa using h431
  filter_upwards[h689] with e hω;simp only[Function.comp_apply,G];set p₁:=Q7 d I r hr xi0 (Z2 d (idx e)+ᵥe);set p₂:=Q7 d I r hr xi0 (Z2 d (idx (t+ᵥe))+ᵥ(t+ᵥe));have h52:p₁.2.1+ᵥp₁.1.1=Z2 d (idx e)+ᵥe:=J5 I r hr xi0 (f7 e);have h633:p₂.2.1+ᵥp₂.1.1=Z2 d (idx (t+ᵥe))+ᵥ(t+ᵥe):=J5 I r hr xi0 (f7 (t+ᵥe))
  have h385:p₁.1∈Ξ_good:=by
   by_contra h597
   apply hω;left;refine mIU.mpr ⟨idx e,?_⟩;exact ⟨p₁,⟨h597,trivial⟩,h52⟩
  have t5:((Z2 d (idx (t+ᵥe))+t - Z2 d (idx e)+p₁.2.1 - p₂.2.1))+ᵥp₁.1.1=p₂.1.1:=by
   have h1:e=(-Z2 d (idx e)+p₁.2.1)+ᵥp₁.1.1:=by
    rw[aVd,h52,nVV]
   have h2:p₂.1.1=(-p₂.2.1+Z2 d (idx (t+ᵥe))+t)+ᵥe:=by
    rw[aVd,aVd,<- h633,nVV]
   have h3:p₂.1.1=((-p₂.2.1+Z2 d (idx (t+ᵥe))+t)+(-Z2 d (idx e)+p₁.2.1))+ᵥp₁.1.1:=by
    rw[aVd,<- h1];exact h2
   rw[h3];congr 1;abel
  have hs:((Z2 d (idx (t+ᵥe))+t - Z2 d (idx e)+p₁.2.1 - p₂.2.1))+ᵥp₁.1.1∈I:=by
   rw[t5];exact p₂.1.2
  have p7:=b3 p₁.1 h385 _ hs;have h475:(⟨((Z2 d (idx (t+ᵥe))+t - Z2 d (idx e)+p₁.2.1 - p₂.2.1))+ᵥp₁.1.1,hs⟩:I)=p₂.1:=sEt t5;rwa[h475] at p7
 obtain ⟨c,hGc⟩:=Q35 l hmp hunique u0 h695
 have h408:g =ᵐ[u] fun _=>c:=by
  have hGV_ae:∀ᵐ e ∂(l.restrict V),G e=c:=aeR hGc
  have h541:∀ᵐ e ∂l,e∈V->G e=g (Q7 d I r hr xi0 e).1:=by
   have d0:∀ᵐ e ∂l,e∉Z_bad:=by rw[aIF];simpa using z4
   filter_upwards[d0] with e hnotZ hωV;set p₀:=Q7 d I r hr xi0 e;set p₁:=Q7 d I r hr xi0 (Z2 d (idx e)+ᵥe);have h345:p₀.2.1+ᵥp₀.1.1=e:=J5 I r hr xi0 hωV;have h52:p₁.2.1+ᵥp₁.1.1=Z2 d (idx e)+ᵥe:=J5 I r hr xi0 (f7 e)
   have h386:p₀.1∈Ξ_good:=by
    by_contra h597;exact hnotZ ⟨p₀,⟨h597,trivial⟩,h345⟩
   have t5:(-p₁.2.1+Z2 d (idx e)+p₀.2.1)+ᵥp₀.1.1=p₁.1.1:=by
    rw[aVd,aVd,h345,<- h52,nVV]
   have hs:(-p₁.2.1+Z2 d (idx e)+p₀.2.1)+ᵥp₀.1.1∈I:=by rw[t5];exact p₁.1.2
   have p7:=b3 p₀.1 h386 _ hs;have h476:(⟨(-p₁.2.1+Z2 d (idx e)+p₀.2.1)+ᵥp₀.1.1,hs⟩:I)=p₁.1:=sEt t5;simpa only [G,h476] using p7
  have h13:∀ᵐ p:I×Metric.ball (0:Rd d) r ∂(l.comap (fB d I r)),g p.1=c:=by
   have h276:Measure.QuasiMeasurePreserving (fB d I r) (l.comap (fB d I r)) l:=by
    refine ⟨hF.continuous.measurable,?_⟩;intro S hS;obtain ⟨S',hSS',h571,h807⟩:=eIS hS
    refine mMN hSS' ?_
    rw[mMp hF.continuous.measurable h571,mCm _ hF.injective (fun s hs=>hF.measurableEmbedding.measurableSet_image.mpr hs) _ (hF.continuous.measurable h571)];exact mMN (Set.image_preimage_subset _ _) h807
   filter_upwards[h276.ae (hGc.and h541)] with p ⟨h1,h2⟩;have h2':=h2 ⟨p,rfl⟩;rw[Y2 I r hr xi0 hF p] at h2';rw[<- h2',h1]
  have:IsFiniteMeasure (volume.comap (Subtype.val:Metric.ball (0:Rd d) r->Rd d)):=by
   constructor
   rw[mCm _ sVI (fun s hs=>(meS iOB.measurableSet).measurableSet_image.mpr hs)
    _ msU,image_univ,sRC]
   exact G2 hr
  rw[B4 l I r hd hr hmp hF] at h13;have h260:∀ᵐ j ∂u,∀ᵐ _:Metric.ball (0:Rd d) r ∂ (volume.comap (Subtype.val:Metric.ball (0:Rd d) r->Rd d)),g j=c:=(Measure.ae_prod_iff_ae_ae (p:=fun p:I×Metric.ball (0:Rd d) r=>g p.1=c) (mEF (j6.comp mFs) mCs)).mp h13
  have w1:(volume.comap (Subtype.val:Metric.ball (0:Rd d) r->Rd d)) univ≠0:=by
   rw[mCm _ sVI (fun s hs=>(meS iOB.measurableSet).measurableSet_image.mpr hs)
    _ msU,image_univ,sRC]
   exact F2 hr
  filter_upwards[h260] with j hη;have hne_empty:(univ:Set (Metric.ball (0:Rd d) r)).Nonempty:=⟨⟨0,mBS hr⟩,trivial⟩
  haveI:NeZero (volume.comap (Subtype.val:Metric.ball (0:Rd d) r->Rd d)):=⟨fun h0=>w1 (by simp[h0])⟩
  obtain ⟨_,hu⟩:=hη.exists;exact hu
 refine ⟨c,?_⟩;rw[h123]
 refine cEx0 fun b=>lpE ?_
 have h654:∀ᵐ o ∂nuT,g (Q1 d I o)=c:=by
  have s3:=W6 l I r hr xi0 hmp hF
  have h467:∀ᵐ o ∂nuT,g o.1.2=c:=by
   rw[aIF]
   have heq:{o:TG d I | ¬g o.1.2=c}=⋃ n:ℕ,({o:TG d I | ¬g o.1.2=c}∩W0 d I r hr xi0 n):=by
    rw[<- inter_iUnion,P1 I r hr xi0 hF,inter_univ]
   rw[heq]
   refine mI0 fun n=>?_
   have h72:MSt ({o:TG d I | ¬g o.1.2=c}∩W0 d I r hr xi0 n):=((mEF (j6.comp (mSn.comp mSb)) mCs).compl).inter (X4 I r hr xi0 hF n);rw[J9 l I r hd hr xi0 hmp h6 hF (Z2 d n) h72 (fun o hγ=>⟨hγ.2.1.1,hγ.2.2⟩)];refine mMN (fun j hη=>?_) (ae_iff.mp h408);rcases hη with ⟨_,q2,_⟩;exact q2
  filter_upwards[s3.quasiMeasurePreserving.ae h467] with o hγ;simpa[Z1,Q1] using hγ
 filter_upwards[ J1 (ν:=nuT) (fun o=>g (Q1 d I o)) (j6.comp (Y4 I)) ‖z‖ (nNN z) (fun o=>q5 _) b,lpS c b,h654] with o h1 h2 h3;simp only[X1,cSm,cOA,pSA,sEM] at h1 h2 ⊢;rw[h1,h2,h3]
lemma Q33 (hd:0 < d) (hr:0 < r) (xi0:I) (hfree:∀ (t:Rd d) (b:O),t+ᵥb=b->t=0) (hmp:Hmp d l) (h6:IsClosed I) (h8:∀ b:O,∃ t:Rd d,t+ᵥb∈I) (hF:IOE (fB d I r)):∀ n:ℕ,∃ e:Fin n->(gVN d l I r).toStarSubalgebra,LinearIndependent KK e:=by
 intro n;obtain ⟨E,p8,u1,h61⟩:=Q10 l I r hd hr hfree hmp h8 hF n;set a:=X8 l I r hd hr xi0 hmp h6 hF;set nuT:=gM d l I r;set f:=tM d l I r;set c_norm:=F9 d l I r;have j8:0 < c_norm:=Q22 l I r hr hmp h8 hF
 let op:Fin n->(GH d l I r →L[KK] GH d l I r):=fun i =>
  X1 l I r (indicator (E i) fun _=>(1:KK)) (mCs.indicator (p8 i)) 1 zLO (fun c=>by by_cases h:c∈E i <;> simp[h])
 have h482:∀ i,op i∈gVN d l I r:=fun i =>
  (J6 l I r hd hr xi0 hmp h6 h8 hF _).mpr fun g hg=>F4 l I r hd hr xi0 hmp h6 hF (G6 l I r _ _ 1 zLO _) hg
 refine ⟨fun i=>⟨op i,h482 i⟩,?_⟩;rw[Fintype.linearIndependent_iff];intro coeff s8 j
 have h581:(∑ i:Fin n,coeff i•op i) a=0:=by
  have:=cAg (fun T:(gVN d l I r).toStarSubalgebra=>T.1 a) s8;simpa[Finset.sum_apply,ContinuousLinearMap.coe_sum',cSm] using this
 have k6:((∑ i:Fin n,coeff i•op i) a:TG d I->KK) =ᵐ[nuT] fun o=>∑ i:Fin n,coeff i*(indicator (E i) (fun _=>(1:KK)) (Q1 d I o)*indicator (K4 d I) (fun _=>(c_norm:KK)) o):=by
  have h98:∀ F:Finset (Fin n),(∑ i∈F,coeff i•op i a:GH d l I r) =ᵐ[nuT] fun o=>∑ i∈F,coeff i*(indicator (E i) (fun _=>(1:KK)) (Q1 d I o)*indicator (K4 d I) (fun _=>(c_norm:KK)) o):=by
   intro F
   induction F using Finset.cons_induction with
   | empty =>
    filter_upwards[lpZ KK 2 nuT] with o hγ;simpa using hγ
   | cons i F hi ih =>
    rw[fSC2];have h767:(op i a:TG d I->KK) =ᵐ[nuT] fun o=>indicator (E i) (fun _=>(1:KK)) (Q1 d I o)*a o:=J1 (ν:=nuT) _ _ 1 zLO _ a;filter_upwards[lpA (coeff i•op i a) (∑ k∈F,coeff k•op k a),lpS (coeff i) (op i a),h767,G9 l I r hd hr xi0 hmp h6 hF,ih] with o h1 h2 h3 h4 h5;simp only[pAA,pSA,sEM] at h1 h2;rw[h1,h2,h3,h4,h5,fSC2]
  simpa[ContinuousLinearMap.coe_sum',Finset.sum_apply] using h98 Finset.univ
 set Dj:Set (TG d I):=K4 d I∩{o | o.1.2∈E j};have h821:MSt Dj:=(P0 I).inter ((p8 j).preimage (mSn.comp mSb))
 have h545:0 < nuT Dj:=by
  have g4:Q2 d I r 0=univ:=by
   ext c;simp only[Q2,zero_vadd,mSO,mUv,iff_true]
   exact ⟨(c,⟨0,mBS hr⟩),⟨trivial,mBS (half_pos hr)⟩,
    by simp[flowBox]⟩
  have t2:∀ c:I,Q3 d I r hr xi0 0 c=0:=fun c =>
   (F5 I r hr xi0 hF (q:=0) (t:=0)
    (by simpa using c.2) (by simp[half_pos hr])).2.1
  rw[J9 l I r hd hr xi0 hmp h6 hF 0 h821 (fun o hγ=>⟨g4 ▸ mUv _,by rw[t2];exact hγ.1⟩)]
  have heq:{c:I | ∃ h:c∈Q2 d I r 0,(⟨(Q3 d I r hr xi0 0 c,c),by
   rw[(Z6 I r hr xi0 hF h).2.2.1]
   exact (Q4 d I r hr xi0 0 c).2⟩:TG d I)∈Dj}=E j:=by
   ext c;simp[g4,t2,Dj,K4]
  rw[heq];exact h61 j
 have h142:∀ᵐ o ∂nuT,o∈Dj->coeff j*(c_norm:KK)=0:=by
  filter_upwards[k6,lpZ KK 2 nuT] with o h1 h0 hγDj
  have p9:((∑ i:Fin n,coeff i•op i) a:TG d I->KK) o=0:=by
   rw[h581,h0];rfl
  rw[h1] at p9
  have v6:Q1 d I o=o.1.2:=by
   apply sEt;change o.1.1+ᵥo.1.2.1=o.1.2.1;rw[show o.1.1=0 from hγDj.1,zero_vadd]
  rw[fSS j] at p9
  . rw[v6,iom (show o.1.2∈E j from hγDj.2),iom hγDj.1,oMl] at p9
    exact p9
  . intro i _ hij
    have hnot:o.1.2∉E i:=dLf.mp (u1 hij.symm) hγDj.2;rw[v6,ion hnot,zMl,mZr]
  . intro h;exact absurd (fMU j) h
 by_contra hcj
 have h388:coeff j*(c_norm:KK)≠0:=mul_ne_zero hcj (Complex.ofReal_ne_zero.mpr j8.ne')
 have h433:nuT Dj=0:=by
  refine mMN (fun o hγ=>?_) (ae_iff.mp h142);exact fun h=>h388 (h hγ)
 exact h545.ne' h433
theorem Q99 (hd:0 < d) (hr:0 < r) (hfree:∀ (t:Rd d) (a:O),t+ᵥa=a->t=0) (hmp:Hmp d l) (hunique:∀ b:Measure O,IsProbabilityMeasure b → (∀ t:Rd d,MP (t+ᵥ·) b b)->b=l) (h6:IsClosed I) (h8:∀ a:O,∃ t:Rd d,t+ᵥa∈I) (hF:IOE (fB d I r)):IsTypeII1Factor (gVN d l I r):=by
 obtain ⟨xi0⟩:=Q36 (d:=d) I l h8;have g9:=Q56 l I r hd hr xi0 hfree hmp hunique h6 h8 hF;have htr:=D0 l I r hd hr xi0 hmp h6 h8 hF;have hnt:=Q44 l I r hd hr xi0 hmp h6 h8 hF;have hfin:=Q34 l I r hd hr xi0 hmp h6 h8 hF;have h297:=Q33 l I r hd hr xi0 hfree hmp h6 h8 hF;rcases htr with ⟨c,e9,c1,p2,b0,h444⟩;refine ⟨g9,hnt,hfin,⟨c,e9,c1,p2,b0,h444⟩,?_⟩;exact T1 (gVN d l I r) g9 c
  e9 c1 p2 b0 h297
end Stage3b
section Stage7
variable {d:ℕ} {O:Type}
 [TopologicalSpace O] [T2Space O] [SecondCountableTopology O]
 [MeasurableSpace O] [BorelSpace O]
 [AddAction (Rd d) O] [ContinuousVAdd (Rd d) O]
 (l:Measure O) [IsProbabilityMeasure l]
 (I:Set O) (r:RR)
lemma R9 {H:Type*} [NormedAddCommGroup H] [InnerProductSpace KK H]
 [CompleteSpace H] (N:VNA H) {T_n:ℕ->H →L[KK] H} {T:H →L[KK] H}
 (q2:∀ n,T_n n∈N) (y5:∀ v:H,Tendsto (fun n=>T_n n v) atTop (𝓝 (T v))) :
 T∈N:=by
 rw[<- sLM,<- N.centralizer_centralizer];intro S hS;ext v;have h1:Tendsto (fun n=>(S*T_n n) v) atTop (𝓝 ((S*T) v)):=(S.continuous.tendsto (T v)).comp (y5 v);have h2:Tendsto (fun n=>(T_n n*S) v) atTop (𝓝 ((T*S) v)):=y5 (S v)
 have heq:(fun n=>(S*T_n n) v)=fun n=>(T_n n*S) v:=by
  funext n;exact (cAg (fun F:H →L[KK] H=>F v) (hS (T_n n) (q2 n))).symm
 rw[heq] at h1;exact tNH h1 h2
lemma Q61 {H:Type*} [NormedAddCommGroup H] [InnerProductSpace KK H]
 [CompleteSpace H] (N:VNA H) (q_n:ℕ->H →L[KK] H)
 (q2:∀ n,q_n n∈N)
 (y6:∀ n,ISP (q_n n))
 (h718:∀ n,q_n (n+1)*q_n n=q_n (n+1)) :
 ∃ q:H →L[KK] H,q∈N/\ISP q ∧
  ∀ v:H,Tendsto (fun n=>q_n n v) atTop (𝓝 (q v)):=by
 have h232:∀ {m n:ℕ},m<=n->q_n n*q_n m=q_n n:=by
  intro m n hmn
  induction n with
  | zero =>
   have hm:m=0:=Nat.le_zero.mp hmn;subst hm;exact (y6 0).1.eq
  | succ n ih =>
   rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
   . exact (y6 (n+1)).1.eq
   . calc q_n (n+1)*q_n m
      = (q_n (n+1)*q_n n)*q_n m:=by rw[h718 n]
      _=q_n (n+1)*(q_n n*q_n m):=mAs _ _ _
      _=q_n (n+1)*q_n n:=by rw[ih (Nat.lt_succ_iff.mp hlt)]
      _=q_n (n+1):=h718 n
 have h412:∀ {m n:ℕ},m<=n->q_n m*q_n n=q_n n:=by
  intro m n hmn;have:=cAg star (h232 hmn);simpa only [sMl,(y6 m).2.star_eq,(y6 n).2.star_eq] using this
 have h558:∀ {m n:ℕ},m<=n->∀ v:H,‖q_n m v - q_n n v‖^2=‖q_n m v‖^2 - ‖q_n n v‖^2:=by
  intro m n hmn v
  have b1:⟪q_n m v - q_n n v,q_n n v⟫_KK=0:=by
   rw[inner_sub_left]
   have h1:⟪q_n m v,q_n n v⟫_KK=⟪q_n n v,q_n n v⟫_KK:=by
    rw[<- cAR,<- cSA,(y6 m).2.star_eq];have h2:q_n m (q_n n v)=q_n n v:=cAg (fun F:H →L[KK] H=>F v) (h412 hmn);rw[h2];rw[<- cAR,<- cSA,(y6 n).2.star_eq];congr 1;exact (cAg (fun F:H →L[KK] H=>F v) (y6 n).1.eq).symm
   rw[h1,sNZ]
  have hadd:=norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (q_n m v - q_n n v) (q_n n v) b1;simp only[sAC] at hadd;linarith
 have h205:∀ v:H,Antitone (fun n=>‖q_n n v‖^2):=by
  intro v m n hmn;linarith [h558 hmn v,sNN ‖q_n m v - q_n n v‖]
 have h78:∀ v:H,CauchySeq (fun n=>q_n n v):=by
  intro v;have h794:Tendsto (fun n=>‖q_n n v‖^2) atTop (𝓝 (⨅ n,‖q_n n v‖^2)):=tendsto_atTop_ciInf (h205 v) ⟨0,by rintro _ ⟨n,rfl⟩;exact sNN _⟩
  have m6:CauchySeq (fun n=>‖q_n n v‖^2):=h794.cauchySeq;rw[Metric.cauchySeq_iff] at m6 ⊢;intro a hε;obtain ⟨N₀,hN0⟩:=m6 (a^2) (sq_pos_of_pos hε);refine ⟨N₀,fun m hm n hn=>?_⟩
  wlog hmn:m<=n generalizing m n
  . rw[dist_comm];exact this n hn m hm (le_of_not_ge hmn)
  rw[dEN];have hlt:=hN0 m hm n hn;rw[Real.dist_eq,abs_lt] at hlt;have hsq:‖q_n m v - q_n n v‖^2 < a^2:=by rw[h558 hmn v];linarith
  nlinarith [nNN (q_n m v - q_n n v)]
 have hex:∀ v:H,∃ w:H,Tendsto (fun n=>q_n n v) atTop (𝓝 w):=fun v=>cauchySeq_tendsto_of_complete (h78 v)
 choose qFun hqFun using hex
 have h203:∀ n v,‖q_n n v‖<=‖v‖:=by
  intro n v
  have hsq:‖q_n n v‖^2<=‖v‖^2:=by
   have b1:⟪q_n n v,v - q_n n v⟫_KK=0:=by
    rw[iSB]
    have h1:⟪q_n n v,q_n n v⟫_KK=⟪q_n n v,v⟫_KK:=by
     rw[<- cAL,<- cSA,(y6 n).2.star_eq];congr 1;exact cAg (fun F:H →L[KK] H=>F v) (y6 n).1.eq
    rw[h1,sNZ]
   have hadd:=norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (q_n n v) (v - q_n n v) b1;simp only[add_sub_cancel] at hadd;linarith [sNN ‖v - q_n n v‖]
  nlinarith [nNN (q_n n v),nNN v]
 let q:H →L[KK] H:=LinearMap.mkContinuous
  { toFun:=qFun
    map_add':=fun u v=>by
      have h:=(hqFun u).add (hqFun v);simp only[<- map_add] at h;exact tNH (hqFun (u+v)) h
    map_smul':=fun c v=>by
      have h:=(hqFun v).const_smul c;simp only[<- map_smul] at h
      exact tNH (hqFun (c•v)) h }
  1
  (fun v=>by
   rw[oMl];simp only[lCM,aCM]
   exact le_of_tendsto (hqFun v).norm (fEF fun n=>h203 n v))
 have y0:∀ v:H,Tendsto (fun n=>q_n n v) atTop (𝓝 (q v)):=hqFun;have hqM:q∈N:=R9 N q2 y0
 have h214:IsSelfAdjoint q:=by
  rw[IsSelfAdjoint,cSA]
  symm;rw[cEA]
  intro x y
  have h1:Tendsto (fun n=>⟪q_n n x,y⟫_KK) atTop (𝓝 ⟪q x,y⟫_KK):=by
   have h:=(Complex.conjCLE.continuous.tendsto ⟪y,q x⟫_KK).comp (((innerSL KK y).continuous.tendsto (q x)).comp (y0 x));simpa[Function.comp_def,iSY] using h
  have h2:Tendsto (fun n=>⟪x,q_n n y⟫_KK) atTop (𝓝 ⟪x,q y⟫_KK):=((innerSL KK x).continuous.tendsto (q y)).comp (y0 y)
  have h12:(fun n=>⟪q_n n x,y⟫_KK)=fun n=>⟪x,q_n n y⟫_KK:=by
   funext n;rw[<- cAR,<- cSA,(y6 n).2.star_eq]
  rw[h12] at h1;exact tNH h1 h2
 have h70:IsIdempotentElem q:=by
  change q*q=q;ext v;have h1:Tendsto (fun n=>q (q_n n v)) atTop (𝓝 (q (q v))):=(q.continuous.tendsto (q v)).comp (y0 v)
  have h760:∀ n,q (q_n n v)=q v:=fun n=>by
   have ha:Tendsto (fun m=>q_n (m+n) (q_n n v)) atTop (𝓝 (q (q_n n v))):=(y0 (q_n n v)).comp (tendsto_add_atTop_nat n);have hb:Tendsto (fun m=>q_n (m+n) v) atTop (𝓝 (q v)):=(y0 v).comp (tendsto_add_atTop_nat n)
   have hab:(fun m=>q_n (m+n) (q_n n v))=fun m=>q_n (m+n) v:=by
    funext m;exact cAg (fun F:H →L[KK] H=>F v) (h232 (Nat.le_add_left n m))
   rw[hab] at ha;exact tNH ha hb
  simp_rw[h760] at h1;exact tNH h1 tCN
 exact ⟨q,hqM,⟨h70,h214⟩,y0⟩
def X0 (f:O->KK) (h7:MBl f) (C:RR) (hC:0<=C) (h9:∀ a,‖f a‖<=C):CPH d l →L[KK] CPH d l:=Q29 (fun p:(Rd d)×O=>f (p.1+ᵥp.2)) (h7.comp cVA.measurable) C hC (fun p=>h9 _)
lemma G8 (f:O->KK) (h7:MBl f) (C:RR) (hC:0<=C) (h9:∀ b,‖f b‖<=C) (a:CPH d l):(X0 l f h7 C hC h9 a:(Rd d)×O->KK) =ᵐ[volume.prod l] fun p=>f (p.1+ᵥp.2)*a p:=J1 _ _ C hC _ a
lemma Q98 (f:O->KK) (h7:MBl f) (C:RR) (hC:0<=C) (h9:∀ b,‖f b‖<=C):X0 l f h7 C hC h9∈cpG d l:=Or.inl ⟨f,h7,⟨C,h9⟩,fun a=>J1 _ _ C hC _ a⟩
lemma R2 {H:Type*} [NormedAddCommGroup H] [InnerProductSpace KK H]
 [CompleteSpace H] {S:Set (H →L[KK] H)} {T:H →L[KK] H} (hT:T∈S) :
 T∈generatedVNAlgebra S:=by
 change T∈StarSubalgebra.centralizer KK (StarSubalgebra.centralizer KK S:Set (H →L[KK] H));rw[sMC];intro y hy;rw[sLM,sMC] at hy;have ⟨h1,h2⟩:=hy T hT;refine ⟨h1.symm,?_⟩;have h2':=cAg star h2;simp only[sMl,sSt] at h2';exact h2'
lemma V4 {H:Type*} [NormedAddCommGroup H]
 [InnerProductSpace KK H] [CompleteSpace H] {S:Set (H →L[KK] H)} {X:H →L[KK] H}
 (hX:∀ T∈S,T*X=X*T) (h671:∀ T∈S,T*star X=star X*T) :
 X∈(generatedVNAlgebra S).commutant:=by
 have hsub:X∈(StarSubalgebra.centralizer KK S:Set (H →L[KK] H)):=by
  rw[sLM,sMC];intro T hT;refine ⟨hX T hT,?_⟩;have h:=cAg star (h671 T hT);simp only[sMl,sSt] at h;exact h.symm
 rw[<- sLM,VonNeumannAlgebra.coe_commutant];intro Y hY;change Y∈StarSubalgebra.centralizer KK (StarSubalgebra.centralizer KK S:Set (H →L[KK] H)) at hY;rw[sMC] at hY;exact (hY X hsub).1.symm
lemma Q21 (f:O->KK) (h7:MBl f) (C:RR) (hC:0<=C) (h9:∀ a,‖f a‖<=C):X0 l f h7 C hC h9∈cpVN d l:=R2 (Q98 (d:=d) l f h7 C hC h9)
lemma Y0 (a:Rd d):MP (fun p:(Rd d)×O=>(p.1 - a,p.2)) (volume.prod l) (volume.prod l):=by
 have h1:MP (fun t:Rd d=>t - a) volume volume:=by
  simpa[sAN] using measurePreserving_add_right volume (-a)
 exact h1.prod (MeasurePreserving.id l)
lemma P8 (a:Rd d) (b:CPH d l):MemLp (fun p:(Rd d)×O=>b (p.1 - a,p.2)) 2 (volume.prod l):=(lpM b).comp_measurePreserving (Y0 l a)
def K1 (a:Rd d):CPH d l →L[KK] CPH d l:=LinearMap.mkContinuous
 { toFun:=fun b=>(P8 l a b).toLp (fun p=>b (p.1 - a,p.2))
   map_add':=fun ψ₁ ψ₂=>by
     apply lpE;filter_upwards[cTL (P8 l a (ψ₁+ψ₂)),cTL (P8 l a ψ₁),cTL (P8 l a ψ₂),(Y0 l a).quasiMeasurePreserving.ae_eq_comp (lpA ψ₁ ψ₂),lpA ((P8 l a ψ₁).toLp _) ((P8 l a ψ₂).toLp _)]
       with p h1 h2 h3 h4 h5
     simp only[Function.comp_apply,pAA] at h4 h5;rw[h1,h5,h2,h3,h4]
   map_smul':=fun c b=>by
     apply lpE;filter_upwards[cTL (P8 l a (c•b)),cTL (P8 l a b),(Y0 l a).quasiMeasurePreserving.ae_eq_comp (lpS c b),lpS c ((P8 l a b).toLp _)]
       with p h1 h2 h3 h4
     simp only[Function.comp_apply,pSA,sEM,rIA2] at h3 h4 ⊢
     rw[h1,h4,h2,h3] }
 1
 (fun b=>by
  rw[oMl];simp only[lCM,aCM];rw[Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (cTL (P8 l a b))];have h119:=eLpNorm_comp_measurePreserving (p:=2) (aSM b) (Y0 l a)
  exact le_of_eq (cAg ENNReal.toReal h119))
lemma G3 (a:Rd d) (b:CPH d l):(K1 l a b:(Rd d)×O->KK) =ᵐ[volume.prod l] fun p=>b (p.1 - a,p.2):=cTL (P8 l a b)
lemma Q88 (a:Rd d):K1 l a∈cpG d l:=Or.inr ⟨a,fun b=>G3 l a b⟩
lemma Q14 (a:Rd d):K1 l a∈cpVN d l:=R2 (Q88 (d:=d) l a)
lemma Q68 (a:Rd d):star (K1 l a)=K1 l (-a):=by
 symm
 rw[cSA,cEA];intro x y;rw[iND,iND]
 have h1:(fun p:(Rd d)×O =>
  ⟪(K1 l (-a) x:(Rd d)×O->KK) p,(y:(Rd d)×O->KK) p⟫_KK) =ᵐ[volume.prod l]
  fun p=>⟪(x:(Rd d)×O->KK) (p.1+a,p.2),(y:(Rd d)×O->KK) p⟫_KK:=by
  filter_upwards[G3 l (-a) x] with p hp;rw[hp,sNA]
 have h2:(fun p:(Rd d)×O =>
  ⟪(x:(Rd d)×O->KK) p,(K1 l a y:(Rd d)×O->KK) p⟫_KK) =ᵐ[volume.prod l]
  fun p=>⟪(x:(Rd d)×O->KK) p,(y:(Rd d)×O->KK) (p.1 - a,p.2)⟫_KK:=by
  filter_upwards[G3 l a y] with p hp;rw[hp]
 rw[iCA h1,iCA h2]
 let e:((Rd d)×O) ≃ᵐ ((Rd d)×O) :=
  (MeasurableEquiv.subRight a).prodCongr (MeasurableEquiv.refl O)
 have hmp:=(Y0 l a).integral_comp e.measurableEmbedding (fun p:(Rd d)×O=>⟪(x:(Rd d)×O->KK) (p.1+a,p.2),(y:(Rd d)×O->KK) p⟫_KK);rw[<- hmp];refine iCA (fEF fun p=>?_);simp[e,sAC]
def V0 (g:O->KK) (q3:MBl g) (C:RR) (hC:0<=C) (q5:∀ a,‖g a‖<=C):CPH d l →L[KK] CPH d l:=Q29 (fun p:(Rd d)×O=>g p.2) (q3.comp mSn) C hC (fun p=>q5 _)
lemma Q20 (g:O->KK) (q3:MBl g) (C:RR) (hC:0<=C) (q5:∀ b,‖g b‖<=C) (a:CPH d l):(V0 l g q3 C hC q5 a:(Rd d)×O->KK) =ᵐ[volume.prod l] fun p=>g p.2*a p:=J1 _ _ C hC _ a
lemma Q30 (g:O->KK) (q3:MBl g) (C:RR) (hC:0<=C) (q5:∀ c,‖g c‖<=C):∀ T∈cpG d l,T*V0 (d:=d) l g q3 C hC q5=V0 (d:=d) l g q3 C hC q5*T:=by
 rintro T (⟨f,v8,⟨Cf,hCf⟩,hTf⟩ | ⟨a,hTa⟩)
 . ext1 b;apply lpE
   filter_upwards[hTf (V0 l g q3 C hC q5 b),J1 (ν:=volume.prod l) (fun p:(Rd d)×O=>g p.2) (q3.comp mSn) C hC (fun p=>q5 _) (T b),hTf b,J1 (ν:=volume.prod l) (fun p:(Rd d)×O=>g p.2) (q3.comp mSn) C hC (fun p=>q5 _) b]
    with p h1 h2 h3 h4
   simp only[cMA,V0] at h1 ⊢;rw[h1,h2,h3,h4];ring
 . ext1 b;apply lpE
   filter_upwards[hTa (V0 l g q3 C hC q5 b),(Y0 l a).quasiMeasurePreserving.ae_eq_comp (J1 (ν:=volume.prod l) (fun p:(Rd d)×O=>g p.2) (q3.comp mSn) C hC (fun p=>q5 _) b),J1 (ν:=volume.prod l) (fun p:(Rd d)×O=>g p.2) (q3.comp mSn) C hC (fun p=>q5 _) (T b),hTa b] with p h1 h2 h3 h4;simp only[Function.comp_apply,cMA,V0] at h1 h2 ⊢;rw[h1,h2,h3,h4]
lemma T5 (g:O->KK) (q3:MBl g) (C:RR) (hC:0<=C) (q5:∀ a,‖g a‖<=C):V0 (d:=d) l g q3 C hC q5∈(cpVN d l).commutant:=by
 refine V4 (Q30 l g q3 C hC q5) ?_
 have v3:star (V0 (d:=d) l g q3 C hC q5)=V0 (d:=d) l (fun a=>star (g a)) (cSt.measurable.comp q3) C hC (fun a=>by simpa using q5 a):=Q59 _ _ C hC _
 rw[v3];exact Q30 l _ _ C hC _
lemma K0 (hmp:Hmp d l) (b:Rd d):MP (fun p:(Rd d)×O=>(p.1+b,(-b)+ᵥp.2)) (volume.prod l) (volume.prod l):=(measurePreserving_add_right volume b).prod (hmp (-b))
lemma P5 (hmp:Hmp d l) (b:Rd d) (a:CPH d l):MemLp (fun p:(Rd d)×O=>a (p.1+b,(-b)+ᵥp.2)) 2 (volume.prod l):=(lpM a).comp_measurePreserving (K0 l hmp b)
def K9 (hmp:Hmp d l) (b:Rd d):CPH d l →L[KK] CPH d l:=LinearMap.mkContinuous
 { toFun:=fun a=>(P5 l hmp b a).toLp (fun p=>a (p.1+b,(-b)+ᵥp.2))
   map_add':=fun ψ₁ ψ₂=>by
     apply lpE;filter_upwards[cTL (P5 l hmp b (ψ₁+ψ₂)),cTL (P5 l hmp b ψ₁),cTL (P5 l hmp b ψ₂),(K0 l hmp b).quasiMeasurePreserving.ae_eq_comp (lpA ψ₁ ψ₂),lpA ((P5 l hmp b ψ₁).toLp _) ((P5 l hmp b ψ₂).toLp _)]
       with p h1 h2 h3 h4 h5
     simp only[Function.comp_apply,pAA] at h4 h5;rw[h1,h5,h2,h3,h4]
   map_smul':=fun c a=>by
     apply lpE;filter_upwards[cTL (P5 l hmp b (c•a)),cTL (P5 l hmp b a),(K0 l hmp b).quasiMeasurePreserving.ae_eq_comp (lpS c a),lpS c ((P5 l hmp b a).toLp _)]
       with p h1 h2 h3 h4
     simp only[Function.comp_apply,pSA,sEM,rIA2] at h3 h4 ⊢
     rw[h1,h4,h2,h3] }
 1
 (fun a=>by
  rw[oMl];simp only[lCM,aCM];rw[Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (cTL (P5 l hmp b a))];have h119:=eLpNorm_comp_measurePreserving (p:=2) (aSM a) (K0 l hmp b)
  exact le_of_eq (cAg ENNReal.toReal h119))
lemma B1 (hmp:Hmp d l) (b:Rd d) (a:CPH d l):(K9 l hmp b a:(Rd d)×O->KK) =ᵐ[volume.prod l] fun p=>a (p.1+b,(-b)+ᵥp.2):=cTL (P5 l hmp b a)
lemma Q27 (hmp:Hmp d l) (b:Rd d):∀ T∈cpG d l,T*K9 l hmp b=K9 l hmp b*T:=by
 rintro T (⟨f,v8,⟨Cf,hCf⟩,hTf⟩ | ⟨a,hTa⟩)
 . ext1 c;apply lpE
   filter_upwards[hTf (K9 l hmp b c),B1 l hmp b c,B1 l hmp b (T c),(K0 l hmp b).quasiMeasurePreserving.ae_eq_comp (hTf c)]
    with p h1 h2 h3 h4
   simp only[Function.comp_apply] at h4;rw[cMA,cMA,h1,h2,h3,h4];congr 1;congr 1;rw[vVd,add_neg_cancel_right]
 . ext1 c;apply lpE
   filter_upwards[hTa (K9 l hmp b c),(Y0 l a).quasiMeasurePreserving.ae_eq_comp (B1 l hmp b c),B1 l hmp b (T c),(K0 l hmp b).quasiMeasurePreserving.ae_eq_comp (hTa c)]
    with p h1 h2 h3 h4
   simp only[Function.comp_apply] at h2 h4;rw[cMA,cMA,h1,h2,h3,h4];congr 1;exact pEx (by abel) rfl
lemma S8 (hmp:Hmp d l) (b:Rd d):K9 l hmp b∈(cpVN d l).commutant:=by
 refine V4 (Q27 l hmp b) ?_
 have v3:star (K9 l hmp b)=K9 l hmp (-b):=by
  symm;rw[cSA,cEA]
  intro x y;rw[iND,iND]
  have h1:(fun p:(Rd d)×O =>
   ⟪(K9 l hmp (-b) x:(Rd d)×O->KK) p,(y:(Rd d)×O->KK) p⟫_KK) =ᵐ[volume.prod l]
   fun p=>⟪(x:(Rd d)×O->KK) (p.1 - b,b+ᵥp.2),(y:(Rd d)×O->KK) p⟫_KK:=by
   filter_upwards[B1 l hmp (-b) x] with p hp;rw[hp,nN2,sAN]
  have h2:(fun p:(Rd d)×O =>
   ⟪(x:(Rd d)×O->KK) p,(K9 l hmp b y:(Rd d)×O->KK) p⟫_KK) =ᵐ[volume.prod l]
   fun p=>⟪(x:(Rd d)×O->KK) p,(y:(Rd d)×O->KK) (p.1+b,(-b)+ᵥp.2)⟫_KK:=by
   filter_upwards[B1 l hmp b y] with p hp;rw[hp]
  rw[iCA h1,iCA h2]
  let e:((Rd d)×O) ≃ᵐ ((Rd d)×O) :=
   (MeasurableEquiv.addRight b).prodCongr
    { toFun:=fun a=>(-b)+ᵥa
      invFun:=fun a=>b+ᵥa
      left_inv:=fun a=>vNV b a
      right_inv:=fun a=>nVV b a
      measurable_toFun:=(cCV (-b)).measurable
      measurable_invFun:=(cCV b).measurable }
  have h594:=(K0 l hmp b).integral_comp e.measurableEmbedding (fun p:(Rd d)×O=>⟪(x:(Rd d)×O->KK) (p.1 - b,b+ᵥp.2),(y:(Rd d)×O->KK) p⟫_KK);rw[<- h594];refine iCA (fEF fun p=>?_);simp[aSC,vNV]
 rw[v3];exact Q27 l hmp (-b)
lemma Z17 (hmp:Hmp d l) (b:Rd d):star (K9 l hmp b)=K9 l hmp (-b):=by
 symm
 rw[cSA,cEA];intro x y;rw[iND,iND]
 have h1:(fun p:(Rd d)×O =>
  ⟪(K9 l hmp (-b) x:(Rd d)×O->KK) p,(y:(Rd d)×O->KK) p⟫_KK) =ᵐ[volume.prod l]
  fun p=>⟪(x:(Rd d)×O->KK) (p.1 - b,b+ᵥp.2),(y:(Rd d)×O->KK) p⟫_KK:=by
  filter_upwards[B1 l hmp (-b) x] with p hp;rw[hp,nN2,sAN]
 have h2:(fun p:(Rd d)×O =>
  ⟪(x:(Rd d)×O->KK) p,(K9 l hmp b y:(Rd d)×O->KK) p⟫_KK) =ᵐ[volume.prod l]
  fun p=>⟪(x:(Rd d)×O->KK) p,(y:(Rd d)×O->KK) (p.1+b,(-b)+ᵥp.2)⟫_KK:=by
  filter_upwards[B1 l hmp b y] with p hp;rw[hp]
 rw[iCA h1,iCA h2]
 let e:((Rd d)×O) ≃ᵐ ((Rd d)×O) :=
  (MeasurableEquiv.addRight b).prodCongr
   { toFun:=fun a=>(-b)+ᵥa
     invFun:=fun a=>b+ᵥa
     left_inv:=fun a=>vNV b a
     right_inv:=fun a=>nVV b a
     measurable_toFun:=(cCV (-b)).measurable
     measurable_invFun:=(cCV b).measurable }
 have h594:=(K0 l hmp b).integral_comp e.measurableEmbedding (fun p:(Rd d)×O=>⟪(x:(Rd d)×O->KK) (p.1 - b,b+ᵥp.2),(y:(Rd d)×O->KK) p⟫_KK);rw[<- h594];refine iCA (fEF fun p=>?_);simp[e,aSC,vNV]
def M6 (d:ℕ) (r:RR) (m:ℕ) (a:Ix d m):Set (Rd d):=Metric.ball (0:Rd d) r∩pi univ (fun i:Fin d =>
 Ico (-r+(2*r / (2^m:RR))*(a i:RR)) (-r+(2*r / (2^m:RR))*((a i:RR)+1)))
def Q0 (d:ℕ) (r:RR) (m:ℕ) (a:Ix d m):Rd d:=fun i=>(2*r / (2^m:RR))*(a i:RR)
lemma Q67 (m:ℕ) (a:Ix d m):MSt (M6 d r m a):=iOB.measurableSet.inter (mUP fun _=>measurableSet_Ico)
lemma Q43 (hr:0 < r) (m:ℕ):Pairwise (Disjoint on M6 d r m):=by
 intro a b hne;rw[Function.onFun,dLf];intro u huα huβ;apply hne;funext i;have h1:=huα.2 i (mUv i);have h2:=huβ.2 i (mUv i);simp only[mIc] at h1 h2;have hstep:0 < 2*r / (2^m:RR):=by positivity
 apply Fin.ext
 by_contra p9
 rcases lt_or_gt_of_ne p9 with hlt | hgt
 . have hle:((a i:ℕ):RR)+1<=((b i:ℕ):RR):=by exact_mod_cast hlt
   have:-r+(2*r / (2^m:RR))*((a i:RR)+1) ≤
    -r+(2*r / (2^m:RR))*(b i:RR):=by nlinarith
   linarith
 . have hle:((b i:ℕ):RR)+1<=((a i:ℕ):RR):=by exact_mod_cast hgt
   have:-r+(2*r / (2^m:RR))*((b i:RR)+1) ≤
    -r+(2*r / (2^m:RR))*(a i:RR):=by nlinarith
   linarith
lemma Q60 (hr:0 < r) (m:ℕ):(⋃ a:Ix d m,M6 d r m a)=Metric.ball (0:Rd d) r:=by
 ext u;simp only[mIU,M6,mII,mem_univ_pi,mIc]
 constructor
 . rintro ⟨_,hu,_⟩;exact hu
 . intro hu
   have h341:∀ i:Fin d,-r < u i/\u i < r:=by
    have:=(P2 (d:=d) hr) ▸ hu;intro i;exact this i (mUv i)
   have hstep:0 < 2*r / (2^m:RR):=by positivity
   have hex:∀ i:Fin d,∃ k:Fin (2^m),-r+(2*r / (2^m:RR))*(k:RR)<=u i ∧
    u i < -r+(2*r / (2^m:RR))*((k:RR)+1):=by
    intro i;set x:RR:=(u i+r) / (2*r / (2^m:RR));have hx0:0<=x:=div_nonneg (by linarith [(h341 i).1]) hstep.le
    have h303:x < (2^m:RR):=by
     rw[div_lt_iff₀ hstep];have h2m:(2^m:RR)≠0:=by positivity
     have:2*r / (2^m:RR)*(2^m:RR)=2*r:=div_mul_cancel₀ _ h2m;linarith [(h341 i).2]
    set n:ℕ:=Nat.floor x
    have h772:n < 2^m:=by
     have:(n:RR)<=x:=Nat.floor_le hx0
     exact_mod_cast lt_of_le_of_lt this h303
    refine ⟨⟨n,h772⟩,?_,?_⟩
    . have hle:(n:RR)<=x:=Nat.floor_le hx0
      have:=(le_div_iff₀ hstep).mp hle;linarith
    . have hlt:x < (n:RR)+1:=Nat.lt_floor_add_one x
      have:=(div_lt_iff₀ hstep).mp hlt;linarith
   choose a hα using hex
   exact ⟨a,hu,fun i=>hα i⟩
def Z0 (d:ℕ) (r:RR) (m:ℕ) (a:Ix d m):Set (Rd d):=pi univ fun i =>
 Ioo (-r+(2*r / (2^m:RR))*(a i:RR)) (-r+(2*r / (2^m:RR))*((a i:RR)+1))
lemma V8 (r:RR) (m:ℕ) (a:Ix d m):IsOpen (Z0 d r m a):=isOpen_set_pi finite_univ fun _ _=>isOpen_Ioo
lemma Q45 (r:RR) (m:ℕ) (a:Ix d m):MSt (Z0 d r m a):=(V8 r m a).measurableSet
lemma K6 (hr:0 < r) (m:ℕ) (a:Ix d m):Z0 d r m a⊆Metric.ball (0:Rd d) r:=by
 intro u hu;rw[P2 hr];have hstep:0 < 2*r / (2^m:RR):=by positivity
 have h2m:(2^m:RR)≠0:=by positivity
 have m9:(2*r / (2^m:RR))*(2^m:RR)=2*r:=div_mul_cancel₀ _ h2m;intro i _;have hi:=hu i (mUv i);have hα0:(0:RR)<=(a i:RR):=Nat.cast_nonneg _;have hα1:((a i:RR)+1)<=(2^m:RR):=by exact_mod_cast (a i).2
 constructor
 . have:0<=(2*r / (2^m:RR))*(a i:RR):=mNN hstep.le hα0
   linarith [hi.1]
 . have:(2*r / (2^m:RR))*((a i:RR)+1)<=2*r:=by
    calc (2*r / (2^m:RR))*((a i:RR)+1)
        <= (2*r / (2^m:RR))*(2^m:RR):=mLL hα1 hstep.le
      _=2*r:=m9
   linarith [hi.2]
lemma B6 (hr:0 < r) (m:ℕ):Pairwise (Disjoint on Z0 d r m):=by
 intro a b hne;rw[Function.onFun,dLf];intro u huα huβ
 have hex:∃ i:Fin d,a i≠b i:=by
  by_contra hall;push Not at hall;exact hne (funext hall)
 rcases hex with ⟨i,hi⟩;have h1:=huα i (mUv i);have h2:=huβ i (mUv i);have hstep:0 < 2*r / (2^m:RR):=by positivity
 rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
 . have hle:((a i:RR)+1)<=(b i:RR):=by exact_mod_cast hlt
   have:=mLL hle hstep.le;linarith [h1.2,h2.1]
 . have hle:((b i:RR)+1)<=(a i:RR):=by exact_mod_cast hgt
   have:=mLL hle hstep.le;linarith [h2.2,h1.1]
lemma V5 (m:ℕ) (a b:Ix d m) (u:Rd d):u - Q0 d r m a+Q0 d r m b∈Z0 d r m b ↔
 u∈Z0 d r m a:=by
 simp only[Z0,mPi,mUv,forall_true_left,mIo,pAA,Pi.sub_apply,Q0]
 refine forall_congr' fun i=>?_
 constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
lemma Q77 (i:Fin d) (c:RR):volume {u:Rd d | u i=c}=0:=by
 have heq:{u:Rd d | u i=c}=pi univ (Function.update (fun _:Fin d=>(univ:Set RR)) i {c}):=by
  ext u;simp only[mSO,mPi,mUv,forall_true_left]
  constructor
  . intro h j
    by_cases hji:j=i
    . subst hji;simp[h]
    . simp[hji]
  . intro h;have:=h i;simpa using this
 rw[heq];change (Measure.pi fun _:Fin d=>(volume:Measure RR)) _=0;rw[Measure.pi_pi]
 refine Finset.prod_eq_zero (fMU i) ?_
 simp
lemma N1 (hr:0 < r) (m:ℕ):volume (Metric.ball (0:Rd d) r \ ⋃ a:Ix d m,Z0 d r m a)=0:=by
 have hsub:Metric.ball (0:Rd d) r \ ⋃ a:Ix d m,Z0 d r m a ⊆
  ⋃ i:Fin d,⋃ k:Fin (2^m),
   {u:Rd d | u i=-r+(2*r / (2^m:RR))*(k:RR)}:=by
  intro u ⟨h458,h613⟩;have h457:u∈⋃ a,M6 d r m a:=by rw[Q60 r hr m];exact h458
  rcases mIU.mp h457 with ⟨a,hα⟩;have hnot:u∉Z0 d r m a:=fun h=>h613 (mIU.mpr ⟨a,h⟩);simp only[Z0,mPi,mUv,forall_true_left,mIo,not_forall] at hnot;rcases hnot with ⟨i,hi⟩;have hαi:=hα.2 i (mUv i)
  have heq:u i=-r+(2*r / (2^m:RR))*(a i:RR):=by
   rcases lt_or_eq_of_le hαi.1 with hlt | heq
   . exact absurd ⟨hlt,hαi.2⟩ hi
   . exact heq.symm
  exact mIU.mpr ⟨i,mIU.mpr ⟨a i,heq⟩⟩
 refine mMN hsub ?_
 refine mI0 fun i=>mI0 fun k=>Q77 i _
def Z8 {m:ℕ} (a:Ix d m) (b:Fin d->Fin 2):Fin d->Fin (2^(m+1)):=fun i=>⟨2*(a i).1+(b i).1,by
 have h1:=(a i).2;have h2:=(b i).2;rw[pow_succ];omega⟩
def X2 (d m:ℕ):(Ix d m)×(Fin d->Fin 2) ≃ (Fin d->Fin (2^(m+1))) where
 toFun p:=Z8 p.1 p.2
 invFun o:=(fun i=>⟨(o i).1 / 2,by
  have h:(o i).1 < 2^m*2:=by simpa[pow_succ] using (o i).2
  omega⟩,
  fun i=>⟨(o i).1 % 2,Nat.mod_lt _ (by omega)⟩)
 left_inv p:=by
  ext i
  . simp only[Z8];have:=(p.2 i).2;omega
  . simp only[Z8];have:=(p.2 i).2;omega
 right_inv o:=by
  ext i;simp only[Z8];omega
lemma Q91 (r:RR) (m:ℕ) (a c:Ix d m) (b:Fin d->Fin 2):Q0 d r (m+1) (Z8 a b) - Q0 d r (m+1) (Z8 c b)=Q0 d r m a - Q0 d r m c:=by
 ext i;simp only[Pi.sub_apply,Q0,Z8,Fin.val_mk,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,pow_succ];have h2m:(2^m:RR)≠0:=by positivity
 field_simp[h2m]
 ring
lemma G5 (r:RR) (hr:0 < r) (m:ℕ) (a:Ix d m) (b:Fin d->Fin 2):Z0 d r (m+1) (Z8 a b)⊆Z0 d r m a:=by
 intro u hu i _;have hi:=hu i (mUv i);simp only[mIo,Z8,Fin.val_mk,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,pow_succ] at hi ⊢;have hstep:0 < 2*r / (2^m:RR):=by positivity
 have h343:0 < 2*r / ((2^m:RR)*2):=by positivity
 have hb0:(0:RR)<=(b i:RR):=Nat.cast_nonneg _;have hb1:((b i:RR)+1)<=2:=by have:=(b i).2;exact_mod_cast this
 have h350:2*r / ((2^m:RR)*2)*2=2*r / (2^m:RR):=by
  have h2m:(2^m:RR)≠0:=by positivity
  field_simp[h2m]
 constructor
 . have h1:2*r / ((2^m:RR)*2)*(2*(a i:RR))=2*r / (2^m:RR)*(a i:RR):=by
    calc 2*r / ((2^m:RR)*2)*(2*(a i:RR))
        = (2*r / ((2^m:RR)*2)*2)*(a i:RR):=by ring
      _=2*r / (2^m:RR)*(a i:RR):=by rw[h350]
   have h2:0<=2*r / ((2^m:RR)*2)*(b i:RR):=mNN h343.le hb0;linarith [hi.1]
 . have h1:2*r / ((2^m:RR)*2)*(2*(a i:RR)+(b i:RR)+1) ≤
    2*r / (2^m:RR)*((a i:RR)+1):=by
    calc 2*r / ((2^m:RR)*2)*(2*(a i:RR)+(b i:RR)+1)
        <= 2*r / ((2^m:RR)*2)*(2*(a i:RR)+2):=mLL (by linarith) h343.le
      _=(2*r / ((2^m:RR)*2)*2)*((a i:RR)+1):=by ring
      _=2*r / (2^m:RR)*((a i:RR)+1):=by rw[h350]
   linarith [hi.2]
def Q8 (d:ℕ) {O:Type} [AddAction (Rd d) O] (I:Set O) (r:RR) (m:ℕ) (a:Ix d m):Set O:=fB d I r '' (univ×ˢ((Subtype.val:Metric.ball (0:Rd d) r->Rd d) ⁻¹'
 Z0 d r m a))
lemma Q65 (hF:IOE (fB d I r)) (m:ℕ) (a:Ix d m):IsOpen (Q8 d I r m a):=hF.isOpenMap _ (isOpen_univ.prod ((V8 r m a).preimage continuous_subtype_val))
lemma W7 (hF:IOE (fB d I r)) (m:ℕ) (a:Ix d m):MSt (Q8 d I r m a):=(Q65 I r hF m a).measurableSet
lemma G1 (m:ℕ) (a:Ix d m):Q8 d I r m a⊆range (fB d I r):=Set.image_subset_range _ _
lemma B7 (hr:0 < r) (hF:IOE (fB d I r)) (m:ℕ):Pairwise (Disjoint on Q8 d I r m):=by
 intro a b hne;rw[Function.onFun,dLf];rintro _ ⟨p₁,⟨_,hu₁⟩,rfl⟩ ⟨p₂,⟨_,hu₂⟩,heq⟩;have hp:p₁=p₂:=hF.injective heq.symm;subst hp;exact dLf.mp (B6 r hr m hne) hu₁ hu₂
lemma D8 (hr:0 < r) (m:ℕ) (b e:Ix d m) (c:O):(Q0 d r m e - Q0 d r m b)+ᵥc∈Q8 d I r m e ↔
 c∈Q8 d I r m b:=by
 constructor
 . rintro ⟨⟨a,u⟩,⟨_,hu⟩,heq⟩
   have hu':u.1 - Q0 d r m e+Q0 d r m b∈Z0 d r m b:=(V5 r m e b u.1).mpr hu;refine ⟨⟨a,⟨u.1 - Q0 d r m e+Q0 d r m b,K6 r hr m b hu'⟩⟩,⟨trivial,hu'⟩,?_⟩;change (u.1 - Q0 d r m e+Q0 d r m b)+ᵥa.1=c
   have y7:(Q0 d r m b - Q0 d r m e)+ᵥ(u.1+ᵥa.1)=c:=by
    have h880:u.1+ᵥa.1=(Q0 d r m e - Q0 d r m b)+ᵥc:=heq;rw[h880,vVd];have:Q0 d r m b - Q0 d r m e+(Q0 d r m e - Q0 d r m b)=0:=by abel
    rw[this,zero_vadd]
   rw[<- y7,vVd];congr 1;abel
 . rintro ⟨⟨a,u⟩,⟨_,hu⟩,rfl⟩
   have hu':u.1 - Q0 d r m b+Q0 d r m e∈Z0 d r m e:=(V5 r m b e u.1).mpr hu;refine ⟨⟨a,⟨u.1 - Q0 d r m b+Q0 d r m e,K6 r hr m e hu'⟩⟩,⟨trivial,hu'⟩,?_⟩;change (u.1 - Q0 d r m b+Q0 d r m e)+ᵥa.1=(Q0 d r m e - Q0 d r m b)+ᵥ(u.1+ᵥa.1);rw[vVd];congr 1;abel
lemma Q40 (hd:0 < d) (hr:0 < r) (hmp:Hmp d l) (hF:IOE (fB d I r))
 {A:Set (Rd d)} (d8:MSt A) (h705:A⊆Metric.ball (0:Rd d) r)
 (h550:volume A=0) :
 l (fB d I r '' (univ×ˢ((Subtype.val:Metric.ball (0:Rd d) r->Rd d)⁻¹'A)))=0:=by
 have y2:MSt ((univ:Set I)×ˢ((Subtype.val:Metric.ball (0:Rd d) r->Rd d)⁻¹'A)):=msU.prod (mSb d8)
 have h1:l (fB d I r '' ((univ:Set I)×ˢ((Subtype.val:Metric.ball (0:Rd d) r->Rd d)⁻¹'A)))=(l.comap (fB d I r)) ((univ:Set I)×ˢ((Subtype.val:Metric.ball (0:Rd d) r->Rd d)⁻¹'A)):=by
  rw[mCm _ hF.injective (fun s hs=>hF.measurableEmbedding.measurableSet_image.mpr hs) _ y2]
 have:IsFiniteMeasure (volume.comap (Subtype.val:Metric.ball (0:Rd d) r->Rd d)):=by
  constructor
  rw[mCm _ sVI (fun s hs=>(meS iOB.measurableSet).measurableSet_image.mpr hs)
   _ msU,image_univ,sRC]
  exact G2 hr
 rw[h1,B4 l I r hd hr hmp hF,mPP]
 have h2:(volume.comap (Subtype.val:Metric.ball (0:Rd d) r->Rd d)) ((Subtype.val:Metric.ball (0:Rd d) r->Rd d)⁻¹'A)=0:=by
  rw[mCm _ sVI (fun s hs=>(meS iOB.measurableSet).measurableSet_image.mpr hs)
   _ (mSb d8)]
  have him:(Subtype.val:Metric.ball (0:Rd d) r->Rd d) '' ((Subtype.val:Metric.ball (0:Rd d) r->Rd d)⁻¹'A)=A:=by
   ext u;simp only[mIm,mPI];exact ⟨by rintro ⟨⟨_,_⟩,hu,rfl⟩;exact hu,fun hu=>⟨⟨u,h705 hu⟩,hu,rfl⟩⟩
  rw[him,h550]
 rw[h2,mZr]
lemma G0 (hd:0 < d) (hr:0 < r) (hmp:Hmp d l) (hF:IOE (fB d I r)) (m:ℕ):l (range (fB d I r) \ ⋃ a:Ix d m,Q8 d I r m a)=0:=by
 have heq:range (fB d I r) \ ⋃ a:Ix d m,Q8 d I r m a=fB d I r '' (univ×ˢ((Subtype.val:Metric.ball (0:Rd d) r->Rd d)⁻¹'(Metric.ball (0:Rd d) r \ ⋃ a:Ix d m,Z0 d r m a))):=by
  ext b;simp only[mem_diff,mem_range,mIU,Q8,mIm,mPr,mUv,true_and,mPI]
  constructor
  . rintro ⟨⟨p,rfl⟩,hnot⟩
    refine ⟨p,⟨p.2.2,fun ⟨a,hα⟩=>hnot ⟨a,p,hα,rfl⟩⟩,rfl⟩
  . rintro ⟨p,⟨_,hnot⟩,rfl⟩
    refine ⟨⟨p,rfl⟩,fun ⟨a,p',hp',heq⟩=>?_⟩;have hp:p'=p:=hF.injective heq;subst hp;exact hnot ⟨a,hp'⟩
 rw[heq];exact Q40 l I r hd hr hmp hF (iOB.measurableSet.diff (msI fun a=>Q45 r m a))
  Set.diff_subset (N1 r hr m)
lemma T8 (hd:0 < d) (hr:0 < r) (hmp:Hmp d l) (hF:IOE (fB d I r)) (m:ℕ) (a:Ix d m):l (Q8 d I r m a \ ⋃ b:Fin d->Fin 2,Q8 d I r (m+1) (Z8 a b))=0:=by
 have hsub:Q8 d I r m a \ ⋃ b:Fin d->Fin 2,Q8 d I r (m+1) (Z8 a b) ⊆
  range (fB d I r) \ ⋃ o:Fin d->Fin (2^(m+1)),Q8 d I r (m+1) o:=by
  intro c ⟨hωα,hnot⟩;refine ⟨G1 I r m a hωα,fun hU=>hnot ?_⟩;rcases mIU.mp hU with ⟨o,hγ⟩;set α':=((X2 d m).symm o).1;set b':=((X2 d m).symm o).2;have h28:Z8 α' b'=o:=(X2 d m).apply_symm_apply o;rw[<- h28] at hγ
  have h825:c∈Q8 d I r m α':=by
   rcases hγ with ⟨p,⟨_,hp⟩,rfl⟩;exact ⟨p,⟨trivial,G5 r hr m α' b' hp⟩,rfl⟩
  have h740:α'=a:=by
   by_contra hne
   exact dLf.mp (B7 I r hr hF m hne) h825 hωα
  subst h740;exact mIU.mpr ⟨b',hγ⟩
 exact mMN hsub (G0 l I r hd hr hmp hF (m+1))
def Z5 (hF:IOE (fB d I r)) (m:ℕ) (a c:Ix d m):CPH d l →L[KK] CPH d l:=X0 (d:=d) l (indicator (Q8 d I r m a) fun _=>(1:KK)) (mCs.indicator (W7 I r hF m a)) 1 zLO (fun b=>by by_cases h:b∈Q8 d I r m a <;> simp[h])*K1 l (Q0 d r m a - Q0 d r m c)
lemma Q86 (hF:IOE (fB d I r)) (m:ℕ) (a b:Ix d m):Z5 l I r hF m a b∈cpVN d l:=mMm (Q21 (d:=d) l _ _ 1 zLO _) (Q14 l (Q0 d r m a - Q0 d r m b))
lemma V6 (hF:IOE (fB d I r)) (m:ℕ) (a e:Ix d m) (b:CPH d l):(Z5 l I r hF m a e b:(Rd d)×O->KK) =ᵐ[volume.prod l] fun p=>indicator (Q8 d I r m a) (fun _=>(1:KK)) (p.1+ᵥp.2)*b (p.1 - (Q0 d r m a - Q0 d r m e),p.2):=by
 change (X0 (d:=d) l (indicator (Q8 d I r m a) fun _=>(1:KK)) (mCs.indicator (W7 I r hF m a)) 1 zLO (fun c=>by by_cases h:c∈Q8 d I r m a <;> simp[h]) (K1 l (Q0 d r m a - Q0 d r m e) b):(Rd d)×O->KK) =ᵐ[volume.prod l] _
 filter_upwards[J1 _ _ 1 zLO _ (K1 l (Q0 d r m a - Q0 d r m e) b),G3 l (Q0 d r m a - Q0 d r m e) b] with p h1 h2;simp only[X0];rw[h1,h2]
lemma N6 (hr:0 < r) (hF:IOE (fB d I r)) (m:ℕ) (a c o e:Ix d m):Z5 l I r hF m a c*Z5 l I r hF m o e=if c=o then Z5 l I r hF m a e else 0:=by
 refine cEx0 fun b=>lpE ?_
 have w5:=Y0 l (Q0 d r m a - Q0 d r m c);filter_upwards[V6 l I r hF m a c (Z5 l I r hF m o e b),w5.quasiMeasurePreserving.ae_eq_comp (V6 l I r hF m o e b),V6 l I r hF m a e b,lpZ KK 2 (volume.prod l)] with p h1 h2 h3 h0;simp only[ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,Function.comp_apply] at h1 h2 ⊢;rw[h1,h2]
 have h145:(p.1 - (Q0 d r m a - Q0 d r m c))+ᵥp.2=(Q0 d r m c - Q0 d r m a)+ᵥ(p.1+ᵥp.2):=by
  rw[vVd];congr 1;abel
 by_cases hα:p.1+ᵥp.2∈Q8 d I r m a
 . have hβ:(p.1 - (Q0 d r m a - Q0 d r m c))+ᵥp.2∈Q8 d I r m c:=by
    rw[h145];exact (D8 I r hr m a c (p.1+ᵥp.2)).mpr hα
   split_ifs with hbg
   . subst hbg
     rw[h3,iom hα,iom hβ,oMl,oMl,oMl];exact cAg (b:(Rd d)×O->KK) (pEx (by abel) rfl)
   . have h769:(p.1 - (Q0 d r m a - Q0 d r m c))+ᵥp.2 ∉
      Q8 d I r m o :=
      dLf.mp (B7 I r hr hF m hbg) hβ
     simp only[cZA];rw[h0,ion h769,zMl,mZr];rfl
 . rw[ion hα,zMl]
   split_ifs with hbg
   . rw[h3,ion hα,zMl]
   . simp only[cZA];rw[h0];rfl
lemma Q96 (hr:0 < r) (hF:IOE (fB d I r)) (m:ℕ) (a e:Ix d m):star (Z5 l I r hF m a e)=Z5 l I r hF m e a:=by
 refine cEx0 fun b=>lpE ?_
 have x3:star (Z5 l I r hF m a e)=K1 l (Q0 d r m e - Q0 d r m a)*X0 (d:=d) l (indicator (Q8 d I r m a) fun _=>(1:KK)) (mCs.indicator (W7 I r hF m a)) 1 zLO (fun c=>by by_cases h:c∈Q8 d I r m a <;> simp[h]):=by
  simp only[Z5,sMl,Q68,neg_sub];congr 1;rw[X0,Q59];congr 1;funext p;by_cases h:p.1+ᵥp.2∈Q8 d I r m a <;> simp[h]
 rw[x3];have w5:=Y0 l (Q0 d r m e - Q0 d r m a);filter_upwards[G3 l (Q0 d r m e - Q0 d r m a) _,w5.quasiMeasurePreserving.ae_eq_comp (J1 _ _ 1 zLO _ b),V6 l I r hF m e a b] with p h1 h2 h3;simp only[ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,Function.comp_apply,X0] at h1 h2 ⊢;rw[h1,h2,h3];have h97:(p.1 - (Q0 d r m e - Q0 d r m a))+ᵥp.2∈Q8 d I r m a ↔
  p.1+ᵥp.2∈Q8 d I r m e:=by
  have heq:(p.1 - (Q0 d r m e - Q0 d r m a))+ᵥp.2=(Q0 d r m a - Q0 d r m e)+ᵥ(p.1+ᵥp.2):=by
   rw[vVd];congr 1;abel
  rw[heq];exact D8 I r hr m e a (p.1+ᵥp.2)
 by_cases hβ:p.1+ᵥp.2∈Q8 d I r m e
 . rw[iom (h97.mpr hβ),iom hβ]
 . rw[ion (fun h=>hβ (h97.mp h)),ion hβ]
lemma Q83 (hd:0 < d) (hr:0 < r) (hmp:Hmp d l) (hF:IOE (fB d I r)) (m:ℕ) (a f:Ix d m):∑ b:Fin d->Fin 2,Z5 l I r hF (m+1) (Z8 a b) (Z8 f b)=Z5 l I r hF m a f:=by
 refine cEx0 fun c=>lpE ?_
 have k6:(∑ b:Fin d->Fin 2,Z5 l I r hF (m+1) (Z8 a b) (Z8 f b) c:CPH d l) =ᵐ[volume.prod l] fun p=>∑ b:Fin d->Fin 2,(Z5 l I r hF (m+1) (Z8 a b) (Z8 f b) c:(Rd d)×O->KK) p:=by
  have h98:∀ F:Finset (Fin d->Fin 2),(∑ b∈F,Z5 l I r hF (m+1) (Z8 a b) (Z8 f b) c:CPH d l) =ᵐ[volume.prod l] fun p=>∑ b∈F,(Z5 l I r hF (m+1) (Z8 a b) (Z8 f b) c:(Rd d)×O->KK) p:=by
   intro F
   induction F using Finset.cons_induction with
   | empty =>
    filter_upwards[lpZ KK 2 (volume.prod l)] with p hp;simpa using hp
   | cons b F hb ih =>
    rw[fSC2];filter_upwards[lpA (Z5 l I r hF (m+1) (Z8 a b) (Z8 f b) c) (∑ b'∈F,Z5 l I r hF (m+1) (Z8 a b') (Z8 f b') c),ih] with p h1 h2;simp only[pAA] at h1;rw[h1,h2,fSC2]
  exact h98 Finset.univ
 have h513:∀ᵐ p ∂(volume.prod l),∀ b:Fin d->Fin 2,(Z5 l I r hF (m+1) (Z8 a b) (Z8 f b) c:(Rd d)×O->KK) p=indicator (Q8 d I r (m+1) (Z8 a b)) (fun _=>(1:KK)) (p.1+ᵥp.2)*c (p.1 - (Q0 d r m a - Q0 d r m f),p.2):=by
  refine aeA.mpr fun b=>?_
  filter_upwards[V6 l I r hF (m+1) (Z8 a b) (Z8 f b) c] with p hp;rw[hp,Q91]
 have h483:l (Q8 d I r m a \ ⋃ b:Fin d->Fin 2,Q8 d I r (m+1) (Z8 a b))=0:=T8 l I r hd hr hmp hF m a
 have p4:∀ᵐ p:(Rd d)×O ∂(volume.prod l),p.1+ᵥp.2∉Q8 d I r m a \ ⋃ b:Fin d->Fin 2,Q8 d I r (m+1) (Z8 a b):=by
  set Z:=Q8 d I r m a \ ⋃ b:Fin d->Fin 2,Q8 d I r (m+1) (Z8 a b);have h84:MSt Z:=(W7 I r hF m a).diff (msI fun b=>W7 I r hF (m+1) (Z8 a b));have d0:∀ᵐ e ∂l,e∉Z:=by rw[aIF];simpa using h483
  rw[Measure.ae_prod_iff_ae_ae]
  . exact fEF fun t=>(hmp t).quasiMeasurePreserving.ae d0
  . exact (cVA.measurable h84).compl
 filter_upwards[k6,h513,V6 l I r hF m a f c,p4] with p hs ha hd_eq hnotdiff;simp only[ContinuousLinearMap.coe_sum',Finset.sum_apply] at hs ⊢;rw[hs,hd_eq];simp_rw[ha,<- fSM];congr 1
 by_cases hα:p.1+ᵥp.2∈Q8 d I r m a
 . have n7:p.1+ᵥp.2∈⋃ b:Fin d->Fin 2,Q8 d I r (m+1) (Z8 a b):=by
    by_contra h;exact hnotdiff ⟨hα,h⟩
   rcases mIU.mp n7 with ⟨b₀,hb₀⟩;rw[iom hα,fSS b₀]
   . rw[iom hb₀]
   . intro b _ hne
     have h867:Z8 a b≠Z8 a b₀:=fun h=>by
      have:=(X2 d m).injective (show X2 d m (a,b)=X2 d m (a,b₀) from h);exact hne (cAg Prod.snd this)
     exact ion (dLf.mp (B7 I r hr hF (m+1) h867.symm) hb₀) (fun _=>(1:KK))
   . intro h;exact absurd (fMU b₀) h
 . rw[ion hα]
   refine fSZ fun b _=>ion (fun hb=>hα ?_) (fun _=>(1:KK));rcases hb with ⟨q,⟨_,hq⟩,heq⟩;exact ⟨q,⟨trivial,G5 r hr m a b hq⟩,heq⟩
def Z7 (hF:IOE (fB d I r)) (m:ℕ):CPH d l →L[KK] CPH d l:=(((2^m:KK)^d)⁻¹)•∑ a:Ix d m,∑ b:Ix d m,Z5 l I r hF m a b
lemma Q81 (hF:IOE (fB d I r)) (m:ℕ):Z7 l I r hF m∈cpVN d l:=Subalgebra.smul_mem _ (sMm fun _ _=>sMm fun _ _=>Q86 l I r hF m _ _) _
lemma B5 (hr:0 < r) (hF:IOE (fB d I r)) (m:ℕ):ISP (Z7 l I r hF m):=by
 have y9:(Fintype.card (Ix d m):KK)=(2^m:KK)^d:=by
  simp[Fintype.card_pi]
 have hne:((2^m:KK)^d)≠0:=by positivity
 refine ⟨?_,?_⟩
 . simp only[IsIdempotentElem,Z7,smul_mul_smul_comm]
   simp_rw[fSM];simp_rw[fMS];simp_rw[N6 l I r hr hF m]
   have w7:∀ a b:Ix d m,∑ o:Ix d m,∑ c:Ix d m,(if b=o then Z5 l I r hF m a c else 0)=∑ c:Ix d m,Z5 l I r hF m a c:=fun a b=>by
    rw[fSS b]
    . simp
    . intro o _ hne;simp[hne.symm]
    . intro h;exact absurd (fMU b) h
   simp_rw[w7,Finset.sum_const,fCU,<- Nat.cast_smul_eq_nsmul KK,y9];rw[<- Finset.smul_sum,smul_smul];congr 1;field_simp[hne]
 . simp only[IsSelfAdjoint,Z7,star_smul,star_sum,Q96 l I r hr hF m]
   have h465:star (((2^m:KK)^d)⁻¹)=((2^m:KK)^d)⁻¹:=by
    simp[map_inv₀,map_pow]
   rw[h465,Finset.sum_comm]
lemma N3 (hd:0 < d) (hr:0 < r) (hmp:Hmp d l) (hF:IOE (fB d I r)) (m:ℕ):Z7 l I r hF (m+1)*Z7 l I r hF m=Z7 l I r hF (m+1):=by
 have y9:(Fintype.card (Ix d m):KK)=(2^m:KK)^d:=by
  simp[Fintype.card_pi]
 have hne:((2^m:KK)^d)≠0:=by positivity
 conv_lhs=>rw[Z7,Z7]
 have hqm:∑ a:Ix d m,∑ c:Ix d m,Z5 l I r hF m a c=∑ a:Ix d m,∑ c:Ix d m,∑ b:Fin d->Fin 2,Z5 l I r hF (m+1) (Z8 a b) (Z8 c b):=by
  refine fSC rfl fun a _=>fSC rfl fun c _ =>
   (Q83 l I r hd hr hmp hF m a c).symm
 rw[hqm,smul_mul_smul_comm]
 have g3:(∑ o:Fin d->Fin (2^(m+1)),∑ e:Fin d->Fin (2^(m+1)),Z5 l I r hF (m+1) o e)*(∑ a:Ix d m,∑ c:Ix d m,∑ b:Fin d->Fin 2,Z5 l I r hF (m+1) (Z8 a b) (Z8 c b))=((2^m:KK)^d)•∑ o:Fin d->Fin (2^(m+1)),∑ δ':Fin d->Fin (2^(m+1)),Z5 l I r hF (m+1) o δ':=by
  rw[fSM,Finset.smul_sum]
  refine fSC rfl fun o _=>?_
  rw[fSM]
  have h627:∑ e:Fin d->Fin (2^(m+1)),Z5 l I r hF (m+1) o e*(∑ a:Ix d m,∑ c:Ix d m,∑ b:Fin d->Fin 2,Z5 l I r hF (m+1) (Z8 a b) (Z8 c b))=∑ δ₁:Ix d m,∑ b₂:Fin d->Fin 2,Z5 l I r hF (m+1) o (Z8 δ₁ b₂)*(∑ a:Ix d m,∑ c:Ix d m,∑ b:Fin d->Fin 2,Z5 l I r hF (m+1) (Z8 a b) (Z8 c b)):=by
   conv_rhs=>rw[<- Fintype.sum_prod_type']
   exact (Equiv.sum_comp (X2 d m) (fun e =>
    Z5 l I r hF (m+1) o e*(∑ a:Ix d m,∑ c:Ix d m,∑ b:Fin d->Fin 2,Z5 l I r hF (m+1) (Z8 a b) (Z8 c b)))).symm
  rw[h627]
  have w7:∀ (δ₁:Ix d m) (b₂:Fin d->Fin 2),Z5 l I r hF (m+1) o (Z8 δ₁ b₂)*(∑ a:Ix d m,∑ c:Ix d m,∑ b:Fin d->Fin 2,Z5 l I r hF (m+1) (Z8 a b) (Z8 c b))=∑ c:Ix d m,Z5 l I r hF (m+1) o (Z8 c b₂):=by
   intro δ₁ b₂;simp_rw[fMS,N6 l I r hr hF (m+1)]
   have h503:∀ a b,Z8 δ₁ b₂=Z8 a b↔δ₁=a/\b₂=b:=fun a b=>by
    constructor
    . intro h
      have:=(X2 d m).injective (show X2 d m (δ₁,b₂)=X2 d m (a,b) from h);exact ⟨cAg Prod.fst this,cAg Prod.snd this⟩
    . rintro ⟨rfl,rfl⟩;rfl
   simp_rw[h503];rw[fSS δ₁]
   . refine fSC rfl fun c _=>?_
     rw[fSS b₂]
     . simp
     . intro b _ hb;simp[hb.symm]
     . intro h;exact absurd (fMU b₂) h
   . intro a _ hα;refine fSZ fun c _=>fSZ fun b _=>?_;simp[hα.symm]
   . intro h;exact absurd (fMU δ₁) h
  simp_rw[w7,Finset.sum_const,fCU,<- Nat.cast_smul_eq_nsmul KK,y9];congr 1;rw[Finset.sum_comm,<- Fintype.sum_prod_type'];exact Equiv.sum_comp (X2 d m) (fun δ'=>Z5 l I r hF (m+1) o δ')
 rw[g3,smul_smul];simp only[Z7];congr 1;field_simp[hne]
lemma S5 (hd:0 < d) (hr:0 < r) (hmp:Hmp d l) (hF:IOE (fB d I r)):∃ q:CPH d l →L[KK] CPH d l,q∈cpVN d l/\ISP q ∧
 ∀ a:CPH d l,Tendsto (fun m=>Z7 l I r hF m a) atTop (𝓝 (q a)) :=
 Q61 (cpVN d l) (Z7 l I r hF) (Q81 l I r hF) (B5 l I r hr hF) (N3 l I r hd hr hmp hF)
def J2 (hmp:Hmp d l) (hF:IOE (fB d I r)) (m:ℕ) (a c:Ix d m):CPH d l →L[KK] CPH d l:=V0 (d:=d) l (indicator (Q8 d I r m a) fun _=>(1:KK)) (mCs.indicator (W7 I r hF m a)) 1 zLO (fun b=>by by_cases h:b∈Q8 d I r m a <;> simp[h])*K9 l hmp (Q0 d r m a - Q0 d r m c)
lemma M1 (hmp:Hmp d l) (hF:IOE (fB d I r)) (m:ℕ) (a e:Ix d m) (b:CPH d l):(J2 l I r hmp hF m a e b:(Rd d)×O->KK) =ᵐ[volume.prod l] fun p=>indicator (Q8 d I r m a) (fun _=>(1:KK)) p.2*b (p.1+(Q0 d r m a - Q0 d r m e),(Q0 d r m e - Q0 d r m a)+ᵥp.2):=by
 change (V0 (d:=d) l (indicator (Q8 d I r m a) fun _=>(1:KK)) (mCs.indicator (W7 I r hF m a)) 1 zLO (fun c=>by by_cases h:c∈Q8 d I r m a <;> simp[h]) (K9 l hmp (Q0 d r m a - Q0 d r m e) b):(Rd d)×O->KK) =ᵐ[volume.prod l] _
 filter_upwards[J1 _ _ 1 zLO _ (K9 l hmp (Q0 d r m a - Q0 d r m e) b),B1 l hmp (Q0 d r m a - Q0 d r m e) b] with p h1 h2;simp only[V0];rw[h1,h2,neg_sub]
def Y5 (hmp:Hmp d l) (hF:IOE (fB d I r)) (m:ℕ):CPH d l →L[KK] CPH d l:=(((2^m:KK)^d)⁻¹)•∑ a:Ix d m,∑ b:Ix d m,J2 l I r hmp hF m a b
lemma K7 (hmp:Hmp d l):MP (fun p:(Rd d)×O=>(-p.1,p.1+ᵥp.2)) (volume.prod l) (volume.prod l):=by
 have hm:MBl (fun p:(Rd d)×O=>(-p.1,p.1+ᵥp.2)):=(measurable_neg.comp mFs).prodMk cVA.measurable;refine ⟨hm,?_⟩;ext E hE;rw[mMp hm hE,mPA hE,mPA (hm hE)]
 conv_rhs =>
  rw[<- Measure.map_neg_eq_self (volume:Measure (Rd d)),lMp (measurable_measure_prodMk_left hE) measurable_neg]
 refine lCg fun t=>?_
 have h588:MSt (Prod.mk (-t)⁻¹'E):=hE.preimage (mCs.prodMk mId);exact (hmp t).measure_preimage h588.nullMeasurableSet
lemma F8 (hmp:Hmp d l) (a:CPH d l):MemLp (fun p:(Rd d)×O=>a (-p.1,p.1+ᵥp.2)) 2 (volume.prod l):=(lpM a).comp_measurePreserving (K7 l hmp)
def Q9 (hmp:Hmp d l):CPH d l →L[KK] CPH d l:=LinearMap.mkContinuous
 { toFun:=fun a=>(F8 l hmp a).toLp (fun p=>a (-p.1,p.1+ᵥp.2))
   map_add':=fun ψ₁ ψ₂=>by
     apply lpE;filter_upwards[cTL (F8 l hmp (ψ₁+ψ₂)),cTL (F8 l hmp ψ₁),cTL (F8 l hmp ψ₂),(K7 l hmp).quasiMeasurePreserving.ae_eq_comp (lpA ψ₁ ψ₂),lpA ((F8 l hmp ψ₁).toLp _) ((F8 l hmp ψ₂).toLp _)]
       with p h1 h2 h3 h4 h5
     simp only[Function.comp_apply,pAA] at h4 h5;rw[h1,h5,h2,h3,h4]
   map_smul':=fun c a=>by
     apply lpE;filter_upwards[cTL (F8 l hmp (c•a)),cTL (F8 l hmp a),(K7 l hmp).quasiMeasurePreserving.ae_eq_comp (lpS c a),lpS c ((F8 l hmp a).toLp _)]
       with p h1 h2 h3 h4
     simp only[Function.comp_apply,pSA,sEM,rIA2] at h3 h4 ⊢
     rw[h1,h4,h2,h3] }
 1
 (fun a=>by
  rw[oMl];simp only[lCM,aCM];rw[Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (cTL (F8 l hmp a))];have h119:=eLpNorm_comp_measurePreserving (p:=2) (aSM a) (K7 l hmp)
  exact le_of_eq (cAg ENNReal.toReal h119))
lemma P7 (hmp:Hmp d l) (a:CPH d l):(Q9 l hmp a:(Rd d)×O->KK) =ᵐ[volume.prod l] fun p=>a (-p.1,p.1+ᵥp.2):=cTL (F8 l hmp a)
lemma L1 (hmp:Hmp d l):Q9 l hmp*Q9 l hmp=1:=by
 refine cEx0 fun a=>lpE ?_
 have v7:=K7 l hmp;filter_upwards[P7 l hmp (Q9 l hmp a),v7.quasiMeasurePreserving.ae_eq_comp (P7 l hmp a)] with p h1 h2;simp only[ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,cOA,Function.comp_apply,nN2,nVV] at h1 h2 ⊢;rw[h1,h2]
lemma L9 (hmp:Hmp d l):star (Q9 l hmp)=Q9 l hmp:=by
 rw[cSA]
 refine cEx0 fun a=>ext_inner_left KK fun b=>?_
 rw[cAR,iND,iND];have v7:=K7 l hmp;have h1:(∫ p,⟪(Q9 l hmp b:(Rd d)×O->KK) p,(a:(Rd d)×O->KK) p⟫_KK ∂(volume.prod l))=∫ p,⟪(b:(Rd d)×O->KK) (-p.1,p.1+ᵥp.2),(a:(Rd d)×O->KK) p⟫_KK ∂(volume.prod l):=iCA ((P7 l hmp b).mono fun p hp=>by dsimp only;rw[hp])
 have h2:(∫ p,⟪(b:(Rd d)×O->KK) p,(Q9 l hmp a:(Rd d)×O->KK) p⟫_KK ∂(volume.prod l))=∫ p,⟪(b:(Rd d)×O->KK) p,(a:(Rd d)×O->KK) (-p.1,p.1+ᵥp.2)⟫_KK ∂(volume.prod l):=iCA ((P7 l hmp a).mono fun p hp=>by dsimp only;rw[hp])
 let eFlip:((Rd d)×O) ≃ᵐ ((Rd d)×O) :=
  { toFun:=fun p=>(-p.1,p.1+ᵥp.2)
    invFun:=fun p=>(-p.1,p.1+ᵥp.2)
    left_inv:=fun p=>by simp[nN2,nVV]
    right_inv:=fun p=>by simp[nN2,nVV]
    measurable_toFun:=v7.measurable
    measurable_invFun:=v7.measurable }
 have h869:MP eFlip (volume.prod l) (volume.prod l):=v7;rw[h1,h2,<- h869.integral_comp' (g:=fun p=>⟪(b:(Rd d)×O->KK) (-p.1,p.1+ᵥp.2),(a:(Rd d)×O->KK) p⟫_KK)];refine iCA (fEF fun p=>?_);simp[eFlip,nN2,nVV]
lemma D3 (hmp:Hmp d l) (g:O->KK) (hg:MBl g) (C:RR) (hC:0<=C) (hbd:∀ b,‖g b‖<=C):Q9 l hmp*X0 l g hg C hC hbd*Q9 l hmp=V0 l g hg C hC hbd:=by
 refine cEx0 fun a=>lpE ?_
 have v7:=K7 l hmp;filter_upwards[P7 l hmp (X0 l g hg C hC hbd (Q9 l hmp a)),v7.quasiMeasurePreserving.ae_eq_comp (G8 l g hg C hC hbd (Q9 l hmp a)),v7.quasiMeasurePreserving.ae_eq_comp (P7 l hmp a),Q20 l g hg C hC hbd a] with p h1 h2 h3 h4;simp only[ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,Function.comp_apply,nN2,nVV] at h1 h2 h3 h4 ⊢;rw[h1,h2,h3,h4]
lemma D1 (hmp:Hmp d l) (a:Rd d):Q9 l hmp*K1 l a*Q9 l hmp=K9 l hmp a:=by
 refine cEx0 fun b=>lpE ?_
 have v7:=K7 l hmp;have h296:=Y0 l a;filter_upwards[P7 l hmp (K1 l a (Q9 l hmp b)),v7.quasiMeasurePreserving.ae_eq_comp (G3 l a (Q9 l hmp b)),(h296.comp v7).quasiMeasurePreserving.ae_eq_comp (P7 l hmp b),B1 l hmp a b] with p h1 h2 h3 h4;simp only[ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,Function.comp_apply] at h1 h2 h3 h4 ⊢;rw[h1,h2,h3,h4];congr 1;apply pEx
 . abel
 . rw[vVd];congr 1;abel
lemma P9 (hmp:Hmp d l) (hF:IOE (fB d I r)) (m:ℕ):Q9 l hmp*Z7 l I r hF m*Q9 l hmp=Y5 l I r hmp hF m:=by
 have h308:∀ a c:Ix d m,Q9 l hmp*Z5 l I r hF m a c*Q9 l hmp=J2 l I r hmp hF m a c:=fun a c=>by
  simp only[Z5,J2];have hsq:=L1 l hmp;set M:=X0 (d:=d) l (indicator (Q8 d I r m a) (fun _=>(1:KK))) (mCs.indicator (W7 I r hF m a)) 1 zLO (fun b=>by by_cases h:b∈Q8 d I r m a <;> simp[h])
  set T:=K1 l (Q0 d r m a - Q0 d r m c)
  calc Q9 l hmp*(M*T)*Q9 l hmp
      = (Q9 l hmp*M*Q9 l hmp)*(Q9 l hmp*T*Q9 l hmp):=by
        simp only[mAs,<- mAs (Q9 l hmp) (Q9 l hmp),hsq,oMl]
    _=V0 l (indicator (Q8 d I r m a) (fun _=>(1:KK))) (mCs.indicator (W7 I r hF m a)) 1 zLO (fun b=>by by_cases h:b∈Q8 d I r m a <;> simp[h])*K9 l hmp (Q0 d r m a - Q0 d r m c):=by
        rw[D3,D1]
 simp only[Z7,Y5,mul_smul_comm,smul_mul_assoc,fMS,fSM];congr 1;refine fSC rfl fun a _=>fSC rfl fun c _=>h308 a c
lemma D5 (hmp:Hmp d l) (hF:IOE (fB d I r)) (m:ℕ) (a c:Ix d m):Q9 l hmp*Z5 l I r hF m a c*Q9 l hmp=J2 l I r hmp hF m a c:=by
 simp only[Z5,J2];have hsq:=L1 l hmp;set M:=X0 (d:=d) l (indicator (Q8 d I r m a) (fun _=>(1:KK))) (mCs.indicator (W7 I r hF m a)) 1 zLO (fun b=>by by_cases h:b∈Q8 d I r m a <;> simp[h])
 set T:=K1 l (Q0 d r m a - Q0 d r m c)
 calc Q9 l hmp*(M*T)*Q9 l hmp
     = (Q9 l hmp*M*Q9 l hmp)*(Q9 l hmp*T*Q9 l hmp):=by
       simp only[mAs,<- mAs (Q9 l hmp) (Q9 l hmp),hsq,oMl]
   _=V0 l (indicator (Q8 d I r m a) (fun _=>(1:KK))) (mCs.indicator (W7 I r hF m a)) 1 zLO (fun b=>by by_cases h:b∈Q8 d I r m a <;> simp[h])*K9 l hmp (Q0 d r m a - Q0 d r m c):=by
       rw[D3,D1]
lemma M2 (hmp:Hmp d l) (A B:CPH d l →L[KK] CPH d l):(Q9 l hmp*A*Q9 l hmp)*(Q9 l hmp*B*Q9 l hmp)=Q9 l hmp*(A*B)*Q9 l hmp:=by
 set U:=Q9 l hmp
 calc U*A*U*(U*B*U)
     = U*A*(U*U)*B*U:=by simp only[mAs]
   _=U*(A*B)*U:=by rw[L1 l hmp,mOn];simp only[mAs]
lemma Q95 (hr:0 < r) (hmp:Hmp d l) (hF:IOE (fB d I r)) (m:ℕ) (a b o c:Ix d m):J2 l I r hmp hF m a b*J2 l I r hmp hF m o c=if b=o then J2 l I r hmp hF m a c else 0:=by
 rw[<- D5 l I r hmp hF m a b,<- D5 l I r hmp hF m o c,M2 l hmp,N6 l I r hr hF m a b o c]
 split_ifs
 . exact D5 l I r hmp hF m a c
 . simp
lemma D9 (hr:0 < r) (hmp:Hmp d l) (hF:IOE (fB d I r)) (m:ℕ):ISP (Y5 l I r hmp hF m):=by
 rw[<- P9 l I r hmp hF m];have hp:=B5 l I r hr hF m;refine ⟨?_,by change star _=_;simp[sMl,L9,hp.2.star_eq,mAs]⟩
 change (Q9 l hmp*Z7 l I r hF m*Q9 l hmp)*(Q9 l hmp*Z7 l I r hF m*Q9 l hmp)=_;rw[M2 l hmp,hp.1.eq]
lemma Q66 (hd:0 < d) (hr:0 < r) (hmp:Hmp d l) (hF:IOE (fB d I r)) (m:ℕ):Y5 l I r hmp hF (m+1)*Y5 l I r hmp hF m=Y5 l I r hmp hF (m+1):=by
 rw[<- P9 l I r hmp hF (m+1),<- P9 l I r hmp hF m,M2 l hmp,N3 l I r hd hr hmp hF m]
lemma Q46 (hd:0 < d) (hr:0 < r) (hmp:Hmp d l) (hF:IOE (fB d I r)):∃ q':CPH d l →L[KK] CPH d l,q'∈(cpVN d l).commutant/\ISP q' ∧
 ∀ b:CPH d l,Tendsto (fun m=>Y5 l I r hmp hF m b) atTop (𝓝 (q' b)):=by
 obtain ⟨q,c3,q9,j7⟩:=S5 l I r hd hr hmp hF;set U:=Q9 l hmp;have hsq:=L1 l hmp;have hst:star U=U:=L9 l hmp
 have k8:ISP (U*q*U):=by
  refine ⟨?_,by change star (U*q*U)=U*q*U;simp[sMl,hst,q9.2.star_eq,mAs]⟩
  change (U*q*U)*(U*q*U)=U*q*U;rw[M2 l hmp,q9.1.eq]
 have u6:∀ g∈cpG d l,g*(U*q*U)=(U*q*U)*g:=by
  intro g hg
  have h896:U*g*U∈(cpVN d l).commutant:=by
   rcases hg with ⟨f,hfm,⟨C0,hfb⟩,h298⟩ | ⟨a,h298⟩
   . set C:=max C0 0
     have hC:0<=C:=le_max_right _ _;have hbd:∀ c,‖f c‖<=C:=fun c=>(hfb c).trans (le_max_left _ _);have heq:g=X0 l f hfm C hC hbd:=cEx0 fun b=>lpE ((h298 b).trans (G8 l f hfm C hC hbd b).symm);rw[heq,D3];exact T5 l f hfm C hC hbd
   . have heq:g=K1 l a:=cEx0 fun b=>lpE ((h298 b).trans (G3 l a b).symm)
     rw[heq,D1];exact S8 l hmp a
  have h854:q*(U*g*U)=(U*g*U)*q:=vNC.mp h896 q c3
  have hU2:U*(U*g*U)*U=g:=by
   calc U*(U*g*U)*U=(U*U)*g*(U*U):=by simp only[mAs]
     _=g:=by rw[hsq,oMl,mOn]
  calc g*(U*q*U)=(U*(U*g*U)*U)*(U*q*U):=by rw[hU2]
    _=U*((U*g*U)*q)*U:=M2 l hmp _ _
    _=U*(q*(U*g*U))*U:=by rw[h854]
    _=(U*q*U)*(U*(U*g*U)*U):=(M2 l hmp _ _).symm
    _=(U*q*U)*g:=by rw[hU2]
 refine ⟨U*q*U,V4 u6 (by rw[k8.2.star_eq];exact u6),k8,fun b=>?_⟩;have h1:Tendsto (fun m=>U (Z7 l I r hF m (U b))) atTop (𝓝 (U (q (U b)))):=(U.continuous.tendsto _).comp (j7 (U b))
 refine h1.congr fun m=>?_
 have:=cAg (fun T:CPH d l →L[KK] CPH d l=>T b) (P9 l I r hmp hF m);simpa[U,ContinuousLinearMap.mul_def] using this
end Stage7
section Stage8
variable {d:ℕ} {O:Type}
 [TopologicalSpace O] [T2Space O] [SecondCountableTopology O]
 [MeasurableSpace O] [BorelSpace O]
 [AddAction (Rd d) O] [ContinuousVAdd (Rd d) O]
 (l:Measure O) [IsProbabilityMeasure l]
 (I:Set O) (r:RR)
def W1 (d:ℕ) {O:Type} [AddAction (Rd d) O] (I:Set O) (r:RR):Set ((Rd d)×O) :=
 {p:(Rd d)×O | p.2∈range (fB d I r)/\p.1+ᵥp.2∈range (fB d I r)}
lemma Q82 (hF:IOE (fB d I r)):IsOpen (W1 d I r):=(hF.isOpen_range.preimage continuous_snd).inter (hF.isOpen_range.preimage cVA)
lemma J7 (hF:IOE (fB d I r)):MSt (W1 d I r):=(Q82 I r hF).measurableSet
lemma Y9 (hr:0 < r) (xi0:I) (hF:IOE (fB d I r)) (p:FBG d I r):(fBR d I r p).1=(p.1.1+(Q7 d I r hr xi0 p.1.2).2.1 - (Q7 d I r hr xi0 (p.1.1+ᵥp.1.2)).2.1,(Q7 d I r hr xi0 p.1.2).1):=by
 have h1:Classical.choose p.2.1=Q7 d I r hr xi0 p.1.2:=hF.injective ((Classical.choose_spec p.2.1).trans (J5 I r hr xi0 p.2.1).symm);have h2:Classical.choose p.2.2=Q7 d I r hr xi0 (p.1.1+ᵥp.1.2):=hF.injective ((Classical.choose_spec p.2.2).trans (J5 I r hr xi0 p.2.2).symm);simp only[flowBoxRetract,h1,h2]
def Y1 (hr:0 < r) (a:TG d I->KK):(Rd d)×O->KK:=fun p =>
 open Classical in
 if h:p.2∈range (fB d I r)/\p.1+ᵥp.2∈range (fB d I r) then (((volume (Metric.ball (0:Rd d) r)).toReal:KK)⁻¹)*a (fBR d I r ⟨p,h⟩)
 else 0
lemma V2 (hr:0 < r) (xi0:I) (hF:IOE (fB d I r)) (a:GH d l I r):MemLp (Y1 I r hr (a:TG d I->KK)) 2 (volume.prod l) ∧
 eLpNorm (Y1 I r hr (a:TG d I->KK)) 2 (volume.prod l)=eLpNorm (a:TG d I->KK) 2 (gM d l I r):=by
 classical
 have w1:0 < (volume (Metric.ball (0:Rd d) r)).toReal:=eTP (F2 hr) (X9 hr);have w0:MSt (W1 d I r):=J7 I r hF;have k3:MBl (fBR d I r):=X3 I r hr xi0 hF;set φ₀:TG d I->KK:=(aSM a).mk _;have h301:MBl φ₀:=(aSM a).measurable_mk;have h333:(a:TG d I->KK) =ᵐ[gM d l I r] φ₀:=(aSM a).ae_eq_mk;have q8:MEm (Subtype.val:FBG d I r->(Rd d)×O):=meS w0;have h39:Y1 I r hr (a:TG d I->KK) =ᵐ[volume.prod l]
  Y1 I r hr φ₀:=by
  have h83:gM d l I r {o | (a:TG d I->KK) o≠φ₀ o}=0:=ae_iff.mp h333;obtain ⟨Z,c5,b7,n1⟩:=eIS h83;rw[gM,groupoidMeasure,mSm,sEM,mMp k3 b7,mCm _ sVI (fun s hs=>q8.measurableSet_image.mpr hs)
   _ (k3 b7)] at n1
  have k9:((volume (Metric.ball (0:Rd d) r))^2)⁻¹≠0:=ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (X9 hr));have t3:(volume.prod l) (Subtype.val '' (fBR d I r⁻¹'Z))=0:=(mul_eq_zero.mp n1).resolve_left k9;rw[Filter.EventuallyEq,aIF];refine mMN (fun p hp=>?_) t3;simp only[mSO,Y1] at hp
  by_cases h:p.2∈range (fB d I r)/\p.1+ᵥp.2∈range (fB d I r)
  . rw[dif_pos h,dif_pos h] at hp
    refine ⟨⟨p,h⟩,c5 (fun heq=>hp (by rw[heq])),rfl⟩
  . rw[dif_neg h,dif_neg h] at hp;exact absurd rfl hp
 have h132:MBl (Y1 I r hr φ₀):=by
  intro S hS
  have b4:Y1 I r hr φ₀⁻¹'S=(Subtype.val '' ((fun q:FBG d I r =>
   (((volume (Metric.ball (0:Rd d) r)).toReal:KK)⁻¹)*φ₀ (fBR d I r q))⁻¹'S)) ∪
   (if (0:KK)∈S then (W1 d I r)ᶜ else ∅):=by
   ext p;simp only[mPI,Set.mem_union,mIm,Y1]
   by_cases h:p.2∈range (fB d I r)/\p.1+ᵥp.2∈range (fB d I r)
   . rw[dif_pos h];constructor
     . intro hs;exact Or.inl ⟨⟨p,h⟩,hs,rfl⟩
     . rintro (⟨⟨p',h'⟩,hs,rfl⟩ | b6)
       . exact hs
       . split_ifs at b6 with h0
         . exact absurd h b6
         . exact False.elim b6
   . rw[dif_neg h];constructor
     . intro hs;right;rw[if_pos hs];exact h
     . rintro (⟨⟨p',h'⟩,_,rfl⟩ | h2)
       . exact absurd h' h
       . split_ifs at h2 with hm
         . exact hm
         . exact False.elim h2
  rw[b4]
  refine MeasurableSet.union (q8.measurableSet_image.mpr ((mCs.mul (h301.comp k3)) hS)) ?_
  split_ifs
  . exact w0.compl
  . exact MeasurableSet.empty
 have h231:eLpNorm (Y1 I r hr (a:TG d I->KK)) 2 (volume.prod l)=eLpNorm (a:TG d I->KK) 2 (gM d l I r):=by
  rw[eLpNorm_congr_ae h39,eLpNorm_congr_ae h333];rw[eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)];congr 1;simp only[ENNReal.toReal_ofNat];have h163:∫⁻ p,‖Y1 I r hr φ₀ p‖ₑ^(2:RR) ∂(volume.prod l)=∫⁻ q:FBG d I r,‖(((volume (Metric.ball (0:Rd d) r)).toReal:KK)⁻¹)*φ₀ (fBR d I r q)‖ₑ^(2:RR)
   ∂((volume.prod l).comap Subtype.val):=by
   have h18:(fun p=>‖Y1 I r hr φ₀ p‖ₑ^(2:RR))=indicator (W1 d I r) (fun p=>‖Y1 I r hr φ₀ p‖ₑ^(2:RR)):=by
    funext p;by_cases h:p∈W1 d I r
    . rw[iom h]
    . rw[ion h];simp only[Y1]
      rw[dif_neg (show ¬(p.2∈range (fB d I r)/\p.1+ᵥp.2∈range (fB d I r)) from h)];simp
   rw[h18,lIn w0]
   have j3:((volume.prod l).comap (Subtype.val:FBG d I r->(Rd d)×O)).map Subtype.val=(volume.prod l).restrict (W1 d I r):=by
    ext S hS;rw[mMp q8.measurable hS,mCm _ sVI (fun s hs=>q8.measurableSet_image.mpr hs)
     _ (q8.measurable hS),mRs hS]
    congr 1;ext p;simp[W1]
   rw[<- j3,lMp (h132.enorm.pow_const (2:RR)) q8.measurable]
   refine lCg fun q=>?_
   simp only[Y1];rw[dif_pos q.2]
  rw[h163]
  have h762:(fun q:FBG d I r =>
   ‖(((volume (Metric.ball (0:Rd d) r)).toReal:KK)⁻¹)*φ₀ (fBR d I r q)‖ₑ^(2:RR)) =
   fun q=>((volume (Metric.ball (0:Rd d) r))^2)⁻¹*‖φ₀ (fBR d I r q)‖ₑ^(2:RR):=by
   funext q;rw[enorm_mul,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)];congr 1;rw[show (2:RR)=((2:ℕ):RR) by norm_num,ENNReal.rpow_natCast]
   have h1:‖(((volume (Metric.ball (0:Rd d) r)).toReal:KK)⁻¹)‖ₑ=(volume (Metric.ball (0:Rd d) r))⁻¹:=by
    rw[<- ofReal_norm,norm_inv,Complex.norm_of_nonneg w1.le,ENNReal.ofReal_inv_of_pos w1,ENNReal.ofReal_toReal (X9 hr)]
   rw[h1,ENNReal.inv_pow]
  have h489:MBl (fun q:FBG d I r=>‖φ₀ (fBR d I r q)‖ₑ^(2:RR)):=(h301.enorm.pow_const (2:RR)).comp k3;rw[h762,lintegral_const_mul _ h489];rw[gM,groupoidMeasure,lintegral_smul_measure,sEM,lMp (h301.enorm.pow_const (2:RR)) k3]
 refine ⟨⟨h132.aestronglyMeasurable.congr h39.symm,?_⟩,h231⟩;rw[h231];exact (lpM a).2
def W9 (hr:0 < r) (xi0:I) (hF:IOE (fB d I r)):GH d l I r →ₗᵢ[KK] CPH d l :=
 { toFun:=fun a=>(V2 l I r hr xi0 hF a).1.toLp _
   map_add':=fun φ₁ φ₂=>by
     classical
     have w0:=J7 I r hF;have q8:MEm (Subtype.val:FBG d I r->(Rd d)×O):=meS w0;have k3:=X3 I r hr xi0 hF
     have h518:∀ᵐ p:(Rd d)×O ∂(volume.prod l),∀ h:p.2∈range (fB d I r)/\p.1+ᵥp.2∈range (fB d I r),((φ₁+φ₂:GH d l I r) (fBR d I r ⟨p,h⟩))=φ₁ (fBR d I r ⟨p,h⟩)+φ₂ (fBR d I r ⟨p,h⟩):=by
       have hZ:=ae_iff.mp (lpA φ₁ φ₂);obtain ⟨Z,c5,b7,n1⟩:=eIS hZ;simp only[groupoidMeasure,mSm,sEM,mMp k3 b7,mCm _ sVI (fun s hs=>q8.measurableSet_image.mpr hs)
           _ (k3 b7)] at n1
       have k9:((volume (Metric.ball (0:Rd d) r))^2)⁻¹≠0:=ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (X9 hr));have t3:(volume.prod l) (Subtype.val '' (fBR d I r⁻¹'Z))=0:=(mul_eq_zero.mp n1).resolve_left k9;rw[aIF];refine mMN (fun p hp=>?_) t3;simp only[mSO,not_forall] at hp;rcases hp with ⟨h,hne⟩;exact ⟨⟨p,h⟩,c5 hne,rfl⟩
     apply lpE;filter_upwards[cTL (V2 l I r hr xi0 hF (φ₁+φ₂)).1,cTL (V2 l I r hr xi0 hF φ₁).1,cTL (V2 l I r hr xi0 hF φ₂).1,lpA ((V2 l I r hr xi0 hF φ₁).1.toLp _) ((V2 l I r hr xi0 hF φ₂).1.toLp _),h518] with p h1 h2 h3 h4 hadd;simp only[pAA] at h4;rw[h1,h4,h2,h3];simp only[Y1]
     by_cases h:p.2∈range (fB d I r)/\p.1+ᵥp.2∈range (fB d I r)
     . rw[dif_pos h,dif_pos h,dif_pos h,hadd h,mul_add]
     . rw[dif_neg h,dif_neg h,dif_neg h,add_zero]
   map_smul':=fun c a=>by
     classical
     have w0:=J7 I r hF;have q8:MEm (Subtype.val:FBG d I r->(Rd d)×O):=meS w0;have k3:=X3 I r hr xi0 hF
     have h383:∀ᵐ p:(Rd d)×O ∂(volume.prod l),∀ h:p.2∈range (fB d I r)/\p.1+ᵥp.2∈range (fB d I r),((c•a:GH d l I r) (fBR d I r ⟨p,h⟩))=c*a (fBR d I r ⟨p,h⟩):=by
       have hZ:=ae_iff.mp (lpS c a);obtain ⟨Z,c5,b7,n1⟩:=eIS hZ;simp only[groupoidMeasure,mSm,sEM,mMp k3 b7,mCm _ sVI (fun s hs=>q8.measurableSet_image.mpr hs)
           _ (k3 b7)] at n1
       have k9:((volume (Metric.ball (0:Rd d) r))^2)⁻¹≠0:=ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (X9 hr));have t3:(volume.prod l) (Subtype.val '' (fBR d I r⁻¹'Z))=0:=(mul_eq_zero.mp n1).resolve_left k9;rw[aIF];refine mMN (fun p hp=>?_) t3;simp only[mSO,not_forall] at hp;rcases hp with ⟨h,hne⟩;exact ⟨⟨p,h⟩,c5 (by simpa[pSA,sEM] using hne),rfl⟩
     apply lpE;filter_upwards[cTL (V2 l I r hr xi0 hF (c•a)).1,cTL (V2 l I r hr xi0 hF a).1,lpS c ((V2 l I r hr xi0 hF a).1.toLp _),h383] with p h1 h2 h3 hsmul;simp only[rIA2,pSA,sEM] at h3 ⊢;rw[h1,h3,h2];simp only[Y1]
     by_cases h:p.2∈range (fB d I r)/\p.1+ᵥp.2∈range (fB d I r)
     . rw[dif_pos h,dif_pos h,hsmul h];ring
     . rw[dif_neg h,dif_neg h,mZr]
   norm_map':=fun a=>by
     change ‖(V2 l I r hr xi0 hF a).1.toLp _‖=‖a‖
     rw[Lp.norm_toLp,Lp.norm_def,(V2 l I r hr xi0 hF a).2] }
lemma B3 (hr:0 < r) (xi0:I) (hF:IOE (fB d I r)) (a:GH d l I r):(W9 l I r hr xi0 hF a:(Rd d)×O->KK) =ᵐ[volume.prod l]
 Y1 I r hr (a:TG d I->KK) :=
 cTL (V2 l I r hr xi0 hF a).1
lemma R5 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (hF:IOE (fB d I r)) (m:ℕ) (e:GH d l I r):Z7 l I r hF m (W9 l I r hr xi0 hF e)=W9 l I r hr xi0 hF e:=by
 classical
 set Wφ:=W9 l I r hr xi0 hF e
 have x1:∀ a c:Ix d m,(Z5 l I r hF m a c Wφ:(Rd d)×O->KK) =ᵐ[volume.prod l] fun p=>indicator (Q8 d I r m a) (fun _=>(1:KK)) (p.1+ᵥp.2)*Y1 I r hr (e:TG d I->KK) p:=by
  intro a c;have c9:=Y0 l (Q0 d r m a - Q0 d r m c);filter_upwards[V6 l I r hF m a c Wφ,c9.quasiMeasurePreserving.ae_eq_comp (B3 l I r hr xi0 hF e)] with p h1 h2;simp only[Function.comp_apply] at h2;rw[h1,h2]
  by_cases hα:p.1+ᵥp.2∈Q8 d I r m a
  . rw[iom hα,oMl,oMl]
    have hβ:(p.1 - (Q0 d r m a - Q0 d r m c))+ᵥp.2∈Q8 d I r m c:=by
     have hv:(p.1 - (Q0 d r m a - Q0 d r m c))+ᵥp.2=(Q0 d r m c - Q0 d r m a)+ᵥ(p.1+ᵥp.2):=by
      rw[vVd];congr 1;abel
     rw[hv];exact (D8 I r hr m a c (p.1+ᵥp.2)).mpr hα
    have hV1:p.1+ᵥp.2∈range (fB d I r):=G1 I r m a hα;have hV2:(p.1 - (Q0 d r m a - Q0 d r m c))+ᵥp.2∈range (fB d I r):=G1 I r m c hβ;simp only[Y1]
    by_cases hωV:p.2∈range (fB d I r)
    . rw[dif_pos ⟨hωV,hV2⟩,dif_pos ⟨hωV,hV1⟩]
      congr 2;apply sEt;rw[Y9 I r hr xi0 hF,Y9 I r hr xi0 hF];apply pEx
      . rcases hα with ⟨⟨f,u⟩,⟨_,hu⟩,heq⟩
        have n9:Q7 d I r hr xi0 (p.1+ᵥp.2)=(f,u):=by
         rw[<- heq,Y2 I r hr xi0 hF]
        have hu':u.1 - Q0 d r m a+Q0 d r m c∈Z0 d r m c:=(V5 r m a c u.1).mpr hu
        have h244:fB d I r (f,⟨u.1 - Q0 d r m a+Q0 d r m c,K6 r hr m c hu'⟩)=(p.1 - (Q0 d r m a - Q0 d r m c))+ᵥp.2:=by
         change (u.1 - Q0 d r m a+Q0 d r m c)+ᵥf.1=_;have h1':u.1+ᵥf.1=p.1+ᵥp.2:=heq;rw[show u.1 - Q0 d r m a+Q0 d r m c=(-(Q0 d r m a - Q0 d r m c))+u.1 by abel,aVd,h1',vVd]
         congr 1;abel
        have n8:Q7 d I r hr xi0 ((p.1 - (Q0 d r m a - Q0 d r m c))+ᵥp.2)=(f,⟨u.1 - Q0 d r m a+Q0 d r m c,K6 r hr m c hu'⟩):=by
         rw[<- h244,Y2 I r hr xi0 hF]
        rw[n9,n8];dsimp only;abel
      . rfl
    . rw[dif_neg (fun h=>hωV h.1),dif_neg (fun h=>hωV h.1)]
  . rw[ion hα,zMl,zMl]
 have k6:∀ {ι:Type} (F:Finset ι) (u:ι->CPH d l),(∑ i∈F,u i:CPH d l) =ᵐ[volume.prod l] fun p=>∑ i∈F,(u i:(Rd d)×O->KK) p:=by
  intro ι F u
  induction F using Finset.cons_induction with
  | empty=>filter_upwards[lpZ KK 2 (volume.prod l)] with p hp;simpa using hp
  | cons i F hi ih =>
   rw[fSC2];filter_upwards[lpA (u i) (∑ j∈F,u j),ih] with p h1 h2;simp only[pAA] at h1;rw[h1,h2,fSC2]
 have t7:∀ᵐ p ∂(volume.prod l),∀ a c:Ix d m,(Z5 l I r hF m a c Wφ:(Rd d)×O->KK) p=indicator (Q8 d I r m a) (fun _=>(1:KK)) (p.1+ᵥp.2)*Y1 I r hr (e:TG d I->KK) p:=aeA.mpr fun a=>aeA.mpr fun c=>x1 a c
 have p4:∀ᵐ p:(Rd d)×O ∂(volume.prod l),p.1+ᵥp.2∉range (fB d I r) \ ⋃ a:Ix d m,Q8 d I r m a:=by
  set Z:=range (fB d I r) \ ⋃ a:Ix d m,Q8 d I r m a;have b7:MSt Z:=hF.isOpen_range.measurableSet.diff (msI fun a=>W7 I r hF m a)
  have d0:∀ᵐ b ∂l,b∉Z:=by
   rw[aIF];simpa using G0 l I r hd hr hmp hF m
  rw[Measure.ae_prod_iff_ae_ae]
  . exact fEF fun t=>(hmp t).quasiMeasurePreserving.ae d0
  . exact (cVA.measurable b7).compl
 have y9:(Fintype.card (Ix d m):KK)=(2^m:KK)^d:=by simp[Fintype.card_pi]
 have hne:((2^m:KK)^d)≠0:=by positivity
 apply lpE
 have t4:=k6 Finset.univ (fun a:Ix d m =>
  ∑ c:Ix d m,Z5 l I r hF m a c Wφ)
 have v2:∀ᵐ p ∂(volume.prod l),∀ a:Ix d m,((∑ c:Ix d m,Z5 l I r hF m a c Wφ:CPH d l):(Rd d)×O->KK) p=∑ c:Ix d m,(Z5 l I r hF m a c Wφ:(Rd d)×O->KK) p:=aeA.mpr fun a=>k6 Finset.univ (fun c=>Z5 l I r hF m a c Wφ);filter_upwards[lpS (((2^m:KK)^d)⁻¹) (∑ a:Ix d m,∑ c:Ix d m,Z5 l I r hF m a c Wφ),t4,v2,t7,B3 l I r hr xi0 hF e,p4]
  with p hsmul hout hin hall hW hnotZ
 have hL:(Z7 l I r hF m Wφ:(Rd d)×O->KK) p=(((2^m:KK)^d)⁻¹)*∑ a:Ix d m,∑ c:Ix d m,(Z5 l I r hF m a c Wφ:(Rd d)×O->KK) p:=by
  have h330:Z7 l I r hF m Wφ=(((2^m:KK)^d)⁻¹)•∑ a:Ix d m,∑ c:Ix d m,Z5 l I r hF m a c Wφ:=by
   simp[Z7,Finset.sum_apply]
  rw[h330];simp only[pSA,sEM] at hsmul;rw[hsmul,hout];congr 1;exact fSC rfl fun a _=>hin a
 rw[hL,hW];simp_rw[hall,Finset.sum_const,fCU,nsmul_eq_mul,y9,<- fMS,<- fSM];rw[<- mAs,inv_mul_cancel₀ hne,oMl]
 by_cases hV:p.1+ᵥp.2∈range (fB d I r)
 . have hU:p.1+ᵥp.2∈⋃ a,Q8 d I r m a:=by
    by_contra h;exact hnotZ ⟨hV,h⟩
   rcases mIU.mp hU with ⟨a0,hα₀⟩;rw[fSS a0]
   . rw[iom hα₀,oMl]
   . intro a _ h109
     exact ion (dLf.mp (B7 I r hr hF m h109.symm) hα₀) _
   . intro h;exact absurd (fMU a0) h
 . have j9:Y1 I r hr (e:TG d I->KK) p=0:=by
    simp only[Y1];rw[dif_neg (fun h=>hV h.2)]
   rw[j9,mZr]
lemma R1 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (hF:IOE (fB d I r)) (m:ℕ) (f:GH d l I r):Y5 l I r hmp hF m (W9 l I r hr xi0 hF f)=W9 l I r hr xi0 hF f:=by
 classical
 set Wφ:=W9 l I r hr xi0 hF f
 have x1:∀ b e:Ix d m,(J2 l I r hmp hF m b e Wφ:(Rd d)×O->KK) =ᵐ[volume.prod l] fun p=>indicator (Q8 d I r m b) (fun _=>(1:KK)) p.2*Y1 I r hr (f:TG d I->KK) p:=by
  intro b e;have c9:=K0 l hmp (Q0 d r m b - Q0 d r m e);filter_upwards[M1 l I r hmp hF m b e Wφ,c9.quasiMeasurePreserving.ae_eq_comp (B3 l I r hr xi0 hF f)] with p h1 h2;simp only[Function.comp_apply,neg_sub] at h2;rw[h1,h2]
  by_cases hα:p.2∈Q8 d I r m b
  . rw[iom hα,oMl,oMl]
    have hβ:(Q0 d r m e - Q0 d r m b)+ᵥp.2∈Q8 d I r m e:=(D8 I r hr m b e p.2).mpr hα;have hV1:p.2∈range (fB d I r):=G1 I r m b hα;have hV2:(Q0 d r m e - Q0 d r m b)+ᵥp.2∈range (fB d I r):=G1 I r m e hβ
    have h306:(p.1+(Q0 d r m b - Q0 d r m e))+ᵥ((Q0 d r m e - Q0 d r m b)+ᵥp.2)=p.1+ᵥp.2:=by
     rw[vVd];congr 1;abel
    simp only[Y1]
    by_cases htv:p.1+ᵥp.2∈range (fB d I r)
    . rw[dif_pos ⟨hV2,h306 ▸ htv⟩,dif_pos ⟨hV1,htv⟩]
      congr 2;apply sEt;rw[Y9 I r hr xi0 hF,Y9 I r hr xi0 hF];rcases hα with ⟨⟨a,u⟩,⟨_,hu⟩,heq⟩
      have n9:Q7 d I r hr xi0 p.2=(a,u):=by
       rw[<- heq,Y2 I r hr xi0 hF]
      have hu':u.1 - Q0 d r m b+Q0 d r m e∈Z0 d r m e:=(V5 r m b e u.1).mpr hu
      have h244:fB d I r (a,⟨u.1 - Q0 d r m b+Q0 d r m e,K6 r hr m e hu'⟩)=(Q0 d r m e - Q0 d r m b)+ᵥp.2:=by
       change (u.1 - Q0 d r m b+Q0 d r m e)+ᵥa.1=_;have h1':u.1+ᵥa.1=p.2:=heq;rw[show u.1 - Q0 d r m b+Q0 d r m e=(Q0 d r m e - Q0 d r m b)+u.1 by abel,aVd,h1']
      have n8:Q7 d I r hr xi0 ((Q0 d r m e - Q0 d r m b)+ᵥp.2)=(a,⟨u.1 - Q0 d r m b+Q0 d r m e,K6 r hr m e hu'⟩):=by
       rw[<- h244,Y2 I r hr xi0 hF]
      apply pEx
      . dsimp only;rw[h306,n9,n8];dsimp only;abel
      . dsimp only;rw[n9,n8]
    . rw[dif_neg (fun h=>htv (h306 ▸ h.2)),dif_neg (fun h=>htv h.2)]
  . rw[ion hα,zMl,zMl]
 have k6:∀ {ι:Type} (F:Finset ι) (u:ι->CPH d l),(∑ i∈F,u i:CPH d l) =ᵐ[volume.prod l] fun p=>∑ i∈F,(u i:(Rd d)×O->KK) p:=by
  intro ι F u
  induction F using Finset.cons_induction with
  | empty=>filter_upwards[lpZ KK 2 (volume.prod l)] with p hp;simpa using hp
  | cons i F hi ih =>
   rw[fSC2];filter_upwards[lpA (u i) (∑ j∈F,u j),ih] with p h1 h2;simp only[pAA] at h1;rw[h1,h2,fSC2]
 have t7:∀ᵐ p ∂(volume.prod l),∀ b e:Ix d m,(J2 l I r hmp hF m b e Wφ:(Rd d)×O->KK) p=indicator (Q8 d I r m b) (fun _=>(1:KK)) p.2*Y1 I r hr (f:TG d I->KK) p:=aeA.mpr fun b=>aeA.mpr fun e=>x1 b e
 have p4:∀ᵐ p:(Rd d)×O ∂(volume.prod l),p.2∉range (fB d I r) \ ⋃ b:Ix d m,Q8 d I r m b:=by
  set Z:=range (fB d I r) \ ⋃ b:Ix d m,Q8 d I r m b
  have d0:∀ᵐ c ∂l,c∉Z:=by
   rw[aIF];simpa using G0 l I r hd hr hmp hF m
  exact Measure.quasiMeasurePreserving_snd.ae d0
 have y9:(Fintype.card (Ix d m):KK)=(2^m:KK)^d:=by simp[Fintype.card_pi]
 have hne:((2^m:KK)^d)≠0:=by positivity
 apply lpE
 have t4:=k6 Finset.univ (fun b:Ix d m =>
  ∑ e:Ix d m,J2 l I r hmp hF m b e Wφ)
 have v2:∀ᵐ p ∂(volume.prod l),∀ b:Ix d m,((∑ e:Ix d m,J2 l I r hmp hF m b e Wφ:CPH d l):(Rd d)×O->KK) p=∑ e:Ix d m,(J2 l I r hmp hF m b e Wφ:(Rd d)×O->KK) p:=aeA.mpr fun b=>k6 Finset.univ (fun e=>J2 l I r hmp hF m b e Wφ);filter_upwards[lpS (((2^m:KK)^d)⁻¹) (∑ b:Ix d m,∑ e:Ix d m,J2 l I r hmp hF m b e Wφ),t4,v2,t7,B3 l I r hr xi0 hF f,p4]
  with p hsmul hout hin hall hW hnotZ
 have hR:(Y5 l I r hmp hF m Wφ:(Rd d)×O->KK) p=(((2^m:KK)^d)⁻¹)*∑ b:Ix d m,∑ e:Ix d m,(J2 l I r hmp hF m b e Wφ:(Rd d)×O->KK) p:=by
  have h809:Y5 l I r hmp hF m Wφ=(((2^m:KK)^d)⁻¹)•∑ b:Ix d m,∑ e:Ix d m,J2 l I r hmp hF m b e Wφ:=by
   simp[Y5,Finset.sum_apply]
  rw[h809];simp only[pSA,sEM] at hsmul;rw[hsmul,hout];congr 1;exact fSC rfl fun b _=>hin b
 rw[hR,hW];simp_rw[hall,Finset.sum_const,fCU,nsmul_eq_mul,y9,<- fMS,<- fSM];rw[<- mAs,inv_mul_cancel₀ hne,oMl]
 by_cases hV:p.2∈range (fB d I r)
 . have hU:p.2∈⋃ b,Q8 d I r m b:=by
    by_contra h;exact hnotZ ⟨hV,h⟩
   rcases mIU.mp hU with ⟨a0,hα₀⟩;rw[fSS a0]
   . rw[iom hα₀,oMl]
   . intro b _ h109
     exact ion (dLf.mp (B7 I r hr hF m h109.symm) hα₀) _
   . intro h;exact absurd (fMU a0) h
 . have j9:Y1 I r hr (f:TG d I->KK) p=0:=by
    simp only[Y1];rw[dif_neg (fun h=>hV h.1)]
   rw[j9,mZr]
def J0 (d:ℕ) (r:RR):Measure (Metric.ball (0:Rd d) r):=volume.comap (Subtype.val:Metric.ball (0:Rd d) r->Rd d)
lemma D2 (hr:0 < r):IsFiniteMeasure (J0 d r):=by
 refine ⟨?_⟩;rw[J0,mCm _ sVI (fun s hs=>(meS iOB.measurableSet).measurableSet_image.mpr hs)
  _ msU,image_univ,sRC]
 exact G2 hr
def Z3 (d:ℕ) {O:Type} [AddAction (Rd d) O] (I:Set O) (r:RR):TG d I×(Metric.ball (0:Rd d) r×Metric.ball (0:Rd d) r) → (Rd d)×O:=fun x=>(x.1.1.1+x.2.2.1 - x.2.1.1,x.2.1.1+ᵥx.1.1.2.1)
lemma Q15 (x:TG d I×(Metric.ball (0:Rd d) r×Metric.ball (0:Rd d) r)):Z3 d I r x∈W1 d I r:=by
 refine ⟨⟨(x.1.1.2,x.2.1),rfl⟩,⟨(⟨x.1.1.1+ᵥx.1.1.2.1,x.1.2⟩,x.2.2),?_⟩⟩;change x.2.2.1+ᵥ(x.1.1.1+ᵥx.1.1.2.1)=(x.1.1.1+x.2.2.1 - x.2.1.1)+ᵥ(x.2.1.1+ᵥx.1.1.2.1);rw[vVd,vVd];congr 1;abel
lemma N0 (hF:IOE (fB d I r)):Function.Injective (Z3 d I r):=by
 intro ⟨γ₁,u₁,v₁⟩ ⟨γ₂,u₂,v₂⟩ h;have h2:fB d I r (γ₁.1.2,u₁)=fB d I r (γ₂.1.2,u₂):=cAg Prod.snd h;have h12:=hF.injective h2;have hξ:γ₁.1.2=γ₂.1.2:=cAg Prod.fst h12;have hu:u₁=u₂:=cAg Prod.snd h12
 have h1':(γ₁.1.1+v₁.1 - u₁.1)+ᵥ(u₁.1+ᵥγ₁.1.2.1)=(γ₂.1.1+v₂.1 - u₂.1)+ᵥ(u₂.1+ᵥγ₂.1.2.1):=by
  have:=cAg (fun p:(Rd d)×O=>p.1+ᵥp.2) h;exact this
 have h797:fB d I r (⟨γ₁.1.1+ᵥγ₁.1.2.1,γ₁.2⟩,v₁)=fB d I r (⟨γ₂.1.1+ᵥγ₂.1.2.1,γ₂.2⟩,v₂):=by
  change v₁.1+ᵥ(γ₁.1.1+ᵥγ₁.1.2.1)=v₂.1+ᵥ(γ₂.1.1+ᵥγ₂.1.2.1)
  have ha:∀ (t u v:Rd d) (a:O),v+ᵥ(t+ᵥa)=(t+v - u)+ᵥ(u+ᵥa):=fun t u v a=>by
   rw[vVd,vVd];congr 1;abel
  rw[ha γ₁.1.1 u₁.1 v₁.1 γ₁.1.2.1,ha γ₂.1.1 u₂.1 v₂.1 γ₂.1.2.1];exact h1'
 have hv:v₁=v₂:=cAg Prod.snd (hF.injective h797)
 have ht:γ₁.1.1=γ₂.1.1:=by
  have hf:γ₁.1.1+v₁.1 - u₁.1=γ₂.1.1+v₂.1 - u₂.1:=cAg Prod.fst h;rw[hu,hv] at hf;have:=cAg (fun w=>w+u₂.1 - v₂.1) hf;simpa[sAC,aSC] using this
 exact pEx (sEt (pEx ht hξ)) (pEx hu hv)
def B8 (d:ℕ) {O:Type} [AddAction (Rd d) O] (I:Set O) (r:RR) (hr:0 < r) (xi0:I) (p:(Rd d)×O):TG d I×(Metric.ball (0:Rd d) r×Metric.ball (0:Rd d) r):=open Classical in if h:p∈W1 d I r then (fBR d I r ⟨p,h⟩,((Q7 d I r hr xi0 p.2).2,(Q7 d I r hr xi0 (p.1+ᵥp.2)).2))
 else (⟨(0,xi0),by simpa using xi0.2⟩,(⟨0,mBS hr⟩,⟨0,mBS hr⟩))
lemma F7 (hr:0 < r) (xi0:I) {p:(Rd d)×O} (hp:p∈W1 d I r) (hF:IOE (fB d I r)):Z3 d I r (B8 d I r hr xi0 p)=p:=by
 classical
 simp only[B8,dif_pos hp,Z3];rw[Y9 I r hr xi0 hF];apply pEx
 . dsimp only;abel
 . exact J5 I r hr xi0 hp.1
lemma N8 (hr:0 < r) (xi0:I) (hF:IOE (fB d I r)) (x:TG d I×(Metric.ball (0:Rd d) r×Metric.ball (0:Rd d) r)):B8 d I r hr xi0 (Z3 d I r x)=x:=N0 I r hF (F7 I r hr xi0 (Q15 I r x) hF)
lemma T4:MBl (Z3 d I r):=by
 have h1:MBl (fun x:TG d I×(Metric.ball (0:Rd d) r×Metric.ball (0:Rd d) r) =>
  x.1.1.1+x.2.2.1 - x.2.1.1) :=
  (((mFs.comp mSb).comp mFs).add (mSb.comp (mSn.comp mSn))).sub (mSb.comp (mFs.comp mSn))
 have h2:MBl (fun x:TG d I×(Metric.ball (0:Rd d) r×Metric.ball (0:Rd d) r) =>
  x.2.1.1+ᵥx.1.1.2.1) :=
  cVA.measurable.comp ((mSb.comp (mFs.comp mSn)).prodMk (mSb.comp ((mSn.comp mSb).comp mFs)))
 exact h1.prodMk h2
lemma Q63 (hr:0 < r) (xi0:I) (hF:IOE (fB d I r)):MBl (B8 d I r hr xi0):=by
 classical
 have hSV:=J7 I r hF;have h852:=X3 I r hr xi0 hF;have j4:=K3 I r hr xi0 hF;intro S hS;have q8:MEm (Subtype.val:FBG d I r->(Rd d)×O):=meS hSV;set g:FBG d I r->TG d I×(Metric.ball (0:Rd d) r×Metric.ball (0:Rd d) r):=fun q=>(fBR d I r q,((Q7 d I r hr xi0 q.1.2).2,(Q7 d I r hr xi0 (q.1.1+ᵥq.1.2)).2));have j6:MBl g:=h852.prodMk ((mSn.comp (j4.comp (mSn.comp mSb))).prodMk (mSn.comp (j4.comp (cVA.measurable.comp mSb))))
 have b4:B8 d I r hr xi0⁻¹'S=(Subtype.val '' (g⁻¹'S))∪(if (⟨(0,xi0),by simpa using xi0.2⟩,(⟨0,mBS hr⟩,⟨0,mBS hr⟩))∈S
  then (W1 d I r)ᶜ else ∅):=by
  ext p;simp only[mPI,Set.mem_union,mIm,B8]
  by_cases h:p∈W1 d I r
  . rw[dif_pos h];constructor
    . intro hs;exact Or.inl ⟨⟨p,h⟩,hs,rfl⟩
    . rintro (⟨⟨p',h'⟩,hs,rfl⟩ | b6)
      . exact hs
      . split_ifs at b6 with hm;exact absurd h b6;exact False.elim b6
  . rw[dif_neg h];constructor
    . intro hs;right;rw[if_pos hs];exact h
    . rintro (⟨⟨p',h'⟩,_,rfl⟩ | h2)
      . exact absurd h' h
      . split_ifs at h2 with hm;exact hm;exact False.elim h2
 rw[b4]
 refine (q8.measurableSet_image.mpr (j6 hS)).union ?_
 split_ifs
 . exact hSV.compl
 . exact MeasurableSet.empty
lemma M5 (hr:0 < r) (xi0:I) (hF:IOE (fB d I r)):MEm (Z3 d I r):=by
 refine ⟨N0 I r hF,T4 I r,fun S hS=>?_⟩
 have heq:Z3 d I r '' S=W1 d I r∩(B8 d I r hr xi0⁻¹'S):=by
  ext p;constructor
  . rintro ⟨x,hx,rfl⟩
    exact ⟨Q15 I r x,by simpa[N8 I r hr xi0 hF] using hx⟩
  . rintro ⟨hp,j4⟩
    exact ⟨B8 d I r hr xi0 p,j4,F7 I r hr xi0 hp hF⟩
 rw[heq];exact (J7 I r hF).inter (Q63 I r hr xi0 hF hS)
lemma Q28 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)):MP (Z3 d I r) ((gM d l I r).prod ((J0 d r).prod (J0 d r))) ((volume.prod l).restrict (W1 d I r)):=by
 haveI:SigmaFinite (gM d l I r):=S3 l I r hd hr xi0 hmp h6 hF
 haveI:IsFiniteMeasure (J0 d r):=D2 r hr
 haveI:IsFiniteMeasure (tM d l I r):=⟨J8 l I r hr hF⟩
 have s4:=M5 I r hr xi0 hF;refine ⟨T4 I r,?_⟩;ext E hE;rw[mMp s4.measurable hE,mRs hE];set G:=fun n=>W0 d I r hr xi0 n;set S:=fun n=>Z3 d I r '' (G n×ˢuniv)
 have n2:∀ n,MSt (S n):=fun n =>
  s4.measurableSet_image.mpr ((X4 I r hr xi0 hF n).prod msU)
 have h88:Pairwise (Disjoint on S):=fun n m hnm =>
  Set.disjoint_image_of_injective (N0 I r hF) (Set.disjoint_prod.mpr (Or.inl (L5 I r hr xi0 hnm)))
 have h285:(⋃ n,S n)=W1 d I r:=by
  ext p;constructor
  . rintro ⟨_,⟨n,rfl⟩,x,_,rfl⟩;exact Q15 I r x
  . intro hp
    set x:=B8 d I r hr xi0 p;have hx1:x.1∈⋃ n,G n:=by rw[P1 I r hr xi0 hF];trivial
    rcases mIU.mp hx1 with ⟨n,hn⟩;exact mIU.mpr ⟨n,x,⟨hn,trivial⟩,F7 I r hr xi0 hp hF⟩
 have h263:Pairwise (Disjoint on fun n=>(Z3 d I r⁻¹'E)∩(G n×ˢuniv)):=fun n m hnm=>(Set.disjoint_prod.mpr (Or.inl (L5 I r hr xi0 hnm))).mono inter_subset_right inter_subset_right
 have h148:(⋃ n,(Z3 d I r⁻¹'E)∩(G n×ˢuniv))=Z3 d I r⁻¹'E:=by
  rw[<- inter_iUnion,<- iUnion_prod_const,P1 I r hr xi0 hF,univ_prod_univ,inter_univ]
 have h289:(⋃ n,E∩S n)=E∩W1 d I r:=by rw[<- inter_iUnion,h285]
 rw[<- h148,<- h289,measure_iUnion h263 (fun n=>(s4.measurable hE).inter ((X4 I r hr xi0 hF n).prod msU)),measure_iUnion (fun n m hnm=>(h88 hnm).mono inter_subset_right inter_subset_right) (fun n=>hE.inter (n2 n))]
 refine tsum_congr fun n=>?_
 set q:=Z2 d n;set D:=S2 d I r hr xi0 n;have h729:MSt D:=R8 I r hr xi0 hF n;have n3:MSt (G n):=X4 I r hr xi0 hF n
 let ι:I->TG d I:=fun a =>
  open Classical in
  if h:a∈Q2 d I r q then
   ⟨(Q3 d I r hr xi0 q a,a),by
    rw[(Z6 I r hr xi0 hF h).2.2.1];exact (Q4 d I r hr xi0 q a).2⟩
  else ⟨(0,a),by simpa using a.2⟩
 have h438:MBl ι:=by
  classical
  have p9:MBl (fun a:I=>(ι a).1):=by
   have heq:(fun a:I=>(ι a).1)=fun a:I =>
    if a∈Q2 d I r q then (Q3 d I r hr xi0 q a,a) else (0,a):=by
    funext a;simp only[ι];split_ifs <;> rfl
   rw[heq];exact Measurable.ite (Z9 I r hF q).measurableSet ((W8 I r hr xi0 hF q).prodMk mId) (mCs.prodMk mId)
  exact p9.subtype_mk
 have h738:MP ι ((tM d l I r).restrict D) ((gM d l I r).restrict (G n)):=by
  refine ⟨h438,?_⟩;ext A hA;rw[mMp h438 hA,mRs (h438 hA),mRs hA];have hsub:∀ o∈A∩G n,o.1.2∈Q2 d I r q/\o.1.1=Q3 d I r hr xi0 q o.1.2:=fun o hγ=>⟨hγ.2.1.1,hγ.2.2⟩;rw[J9 l I r hd hr xi0 hmp h6 hF q (hA.inter n3) hsub];congr 1;ext a;constructor
  . rintro ⟨h603,hξD⟩
    refine ⟨hξD.1,?_⟩
    have u4:ι a=⟨(Q3 d I r hr xi0 q a,a),by
     rw[(Z6 I r hr xi0 hF hξD.1).2.2.1];exact (Q4 d I r hr xi0 q a).2⟩ :=
     dif_pos hξD.1
    rw[<- u4];exact ⟨h603,by simp[G,W0,u4,q];exact hξD⟩
  . rintro ⟨hdom,hmemA,h112⟩
    have u4:ι a=⟨(Q3 d I r hr xi0 q a,a),by
     rw[(Z6 I r hr xi0 hF hdom).2.2.1];exact (Q4 d I r hr xi0 q a).2⟩ :=
     dif_pos hdom
    exact ⟨by rwa[mPI,u4],h112.1⟩
 have hRHS:(volume.prod l) (E∩S n)=∫⁻ b,volume {t:Rd d | (t,b)∈E∩S n} ∂l:=mPS (hE.inter (n2 n));have h144:∀ b,b∉fB d I r '' (D×ˢuniv) →
  volume {t:Rd d | (t,b)∈E∩S n}=0:=by
  intro b hω
  have hempty:{t:Rd d | (t,b)∈E∩S n}=∅:=by
   ext t;simp only[mSO,mEF2,iff_false];rintro ⟨_,⟨⟨o,u₁,u₂⟩,⟨hγG,_⟩,heq⟩⟩;apply hω;refine ⟨(o.1.2,u₁),⟨hγG.1,trivial⟩,cAg Prod.snd heq⟩
  rw[hempty,measure_empty]
 have h257:∀ a∈D,∀ u₁:Metric.ball (0:Rd d) r,volume {t:Rd d | (t,fB d I r (a,u₁))∈E∩S n}=J0 d r {u₂:Metric.ball (0:Rd d) r | Z3 d I r (ι a,u₁,u₂)∈E}:=by
  intro a hξ u₁
  have u4:ι a=⟨(Q3 d I r hr xi0 q a,a),by
   rw[(Z6 I r hr xi0 hF hξ.1).2.2.1];exact (Q4 d I r hr xi0 q a).2⟩ :=
   dif_pos hξ.1
  have hιG:ι a∈G n:=⟨by simp[u4];exact hξ,by simp[u4,q]⟩
  set c:Rd d:=Q3 d I r hr xi0 q a - u₁.1
  have h160:{t:Rd d | (t,fB d I r (a,u₁))∈E∩S n}=(fun w:Rd d=>w+(-c))⁻¹'(Subtype.val '' {u₂:Metric.ball (0:Rd d) r | Z3 d I r (ι a,u₁,u₂)∈E}):=by
   ext t;simp only[mSO,mPI,mIm]
   constructor
   . rintro ⟨htE,⟨o,u₁',u₂⟩,⟨hγG,_⟩,heq⟩
     have h886:fB d I r (o.1.2,u₁')=fB d I r (a,u₁):=cAg Prod.snd heq;have h12:=hF.injective h886;have hξ':o.1.2=a:=cAg Prod.fst h12;have h842:u₁'=u₁:=cAg Prod.snd h12;have h28:o=ι a:=sEt (pEx (by rw[hγG.2,hξ',u4]) (by rw[hξ',u4]));rw[h28,h842] at heq;refine ⟨u₂,?_,?_⟩
     . have y7:Z3 d I r (ι a,u₁,u₂)=(t,fB d I r (a,u₁)):=heq
       rwa[y7]
     . have hf:(ι a).1.1+u₂.1 - u₁.1=t:=cAg Prod.fst heq
       simp only[u4,c] at hf ⊢;rw[<- hf];abel
   . rintro ⟨u₂,h841,heq⟩
     have h213:t=(ι a).1.1+u₂.1 - u₁.1:=by
      have h1:t=u₂.1+c:=eq_add_of_add_neg_eq heq.symm;simp only[u4,c] at h1 ⊢;rw[h1];abel
     have j3:Z3 d I r (ι a,u₁,u₂)=(t,fB d I r (a,u₁)):=by
      apply pEx
      . exact h213.symm
      . simp[Z3,flowBox,u4]
     exact ⟨j3 ▸ h841,(ι a,u₁,u₂),⟨hιG,trivial⟩,j3⟩
  rw[h160,mAR,J0,mCm _ sVI (fun s hs=>(meS iOB.measurableSet).measurableSet_image.mpr hs)];exact (s4.measurable hE).preimage (mCs.prodMk (mCs.prodMk mId))
 have h810:(volume.prod l) (E∩S n)=∫⁻ a in D,((J0 d r).prod (J0 d r))
  {u:Metric.ball (0:Rd d) r×Metric.ball (0:Rd d) r |
   Z3 d I r (ι a,u)∈E} ∂(tM d l I r):=by
  rw[hRHS];have h726:MSt (fB d I r '' (D×ˢuniv)):=hF.measurableEmbedding.measurableSet_image.mpr (h729.prod msU);have s7:MBl (fun b:O=>volume {t:Rd d | (t,b)∈E∩S n}):=measurable_measure_prodMk_right (hE.inter (n2 n))
  have h18:(fun b:O=>volume {t:Rd d | (t,b)∈E∩S n})=indicator (fB d I r '' (D×ˢuniv)) (fun b:O=>volume {t:Rd d | (t,b)∈E∩S n}):=by
   funext b;by_cases h:b∈fB d I r '' (D×ˢuniv)
   . rw[iom h]
   . rw[ion h,h144 b h]
  rw[h18,lIn h726]
  have z8:(l.comap (fB d I r)).map (fB d I r)=l.restrict (range (fB d I r)):=by
   ext B hB;rw[mMp hF.measurableEmbedding.measurable hB,mCm _ hF.injective (fun s hs=>hF.measurableEmbedding.measurableSet_image.mpr hs)
    _ (hF.measurableEmbedding.measurable hB),mRs hB,image_preimage_eq_inter_range]
  have h380:fB d I r '' (D×ˢuniv)⊆range (fB d I r):=by
   rintro _ ⟨p,_,rfl⟩;exact ⟨p,rfl⟩
  rw[<- Measure.restrict_restrict_of_subset h380,<- z8,setLIntegral_map h726 s7 hF.measurableEmbedding.measurable];have h71:fB d I r⁻¹'(fB d I r '' (D×ˢuniv))=D×ˢuniv:=Set.preimage_image_eq _ hF.injective;rw[h71,B4 l I r hd hr hmp hF]
  have h509:MBl (fun p:I×Metric.ball (0:Rd d) r =>
   volume {t:Rd d | (t,fB d I r p)∈E∩S n}) :=
   s7.comp hF.measurableEmbedding.measurable
  change ∫⁻ p in D×ˢuniv,volume {t | (t,fB d I r p)∈E∩S n}
   ∂((tM d l I r).prod (J0 d r))=_
  rw[<- mRU D,lintegral_prod _ h509.aemeasurable]
  refine setLIntegral_congr_fun h729 fun a hξ=>?_
  have h488:MSt {u:Metric.ball (0:Rd d) r×Metric.ball (0:Rd d) r |
   Z3 d I r (ι a,u)∈E} :=
   (s4.measurable hE).preimage (mCs.prodMk mId)
  rw[mPA h488];refine lCg fun u₁=>h257 a hξ u₁
 rw[h810];have h539:((gM d l I r).prod ((J0 d r).prod (J0 d r))) ((Z3 d I r⁻¹'E)∩(G n×ˢuniv))=∫⁻ o in G n,((J0 d r).prod (J0 d r))
  {u:Metric.ball (0:Rd d) r×Metric.ball (0:Rd d) r |
   Z3 d I r (o,u)∈E} ∂(gM d l I r):=by
  have h268:MSt ((Z3 d I r⁻¹'E)∩(G n×ˢuniv)):=(s4.measurable hE).inter (n3.prod msU);rw[mPA h268,<- lIn n3]
  refine lCg fun o=>?_
  by_cases hγ:o∈G n
  . rw[iom hγ];congr 1;ext u;simp[hγ]
  . rw[ion hγ]
    have:Prod.mk o⁻¹'((Z3 d I r⁻¹'E)∩(G n×ˢuniv))=∅:=by
     ext u;simp[hγ]
    rw[this,measure_empty]
 have h490:MBl (fun o:TG d I =>
  ((J0 d r).prod (J0 d r)) {u | Z3 d I r (o,u)∈E}) :=
  measurable_measure_prodMk_left (s4.measurable hE)
 rw[h539,<- h738.map_eq,lMp h490 h438]
lemma M7 (hr:0 < r):∀ {m₁ m₂:ℕ} (α₁:Fin d->Fin (2^m₁)) (a2:Fin d->Fin (2^m₂)),m₁<=m₂ →
 Disjoint (Z0 d r m₁ α₁) (Z0 d r m₂ a2) ∨
  Z0 d r m₂ a2⊆Z0 d r m₁ α₁:=by
 intro m₁ m₂ α₁ a2 hle;obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hle;clear hle
 induction k with
 | zero =>
  by_cases h:α₁=a2
  . subst h;exact Or.inr Subset.rfl
  . exact Or.inl (B6 r hr m₁ h)
 | succ k ih =>
  set α₂':=(X2 d (m₁+k)).symm a2 |>.1;set b₂:=(X2 d (m₁+k)).symm a2 |>.2;have hα₂:Z8 α₂' b₂=a2:=(X2 d (m₁+k)).apply_symm_apply a2
  have hsub:Z0 d r (m₁+k+1) a2⊆Z0 d r (m₁+k) α₂':=by
   rw[<- hα₂];exact G5 r hr (m₁+k) α₂' b₂
  rcases ih α₂' with j0 | n0
  . exact Or.inl (j0.mono_right hsub)
  . exact Or.inr (hsub.trans n0)
def F0 (d:ℕ) (r:RR):Set (Metric.ball (0:Rd d) r) :=
 {u | ∃ m:ℕ,u.1∉⋃ a:Ix d m,Z0 d r m a}
lemma Q48:MSt (F0 d r):=by
 have heq:F0 d r=⋃ m:ℕ,(⋃ a:Ix d m,(Subtype.val:Metric.ball (0:Rd d) r->Rd d)⁻¹'Z0 d r m a)ᶜ:=by
  ext u;simp[F0]
 rw[heq]
 exact msI fun m =>
  (msI fun a=>(V8 r m a).measurableSet.preimage mSb).compl
lemma S1 (hr:0 < r):J0 d r (F0 d r)=0:=by
 have heq:F0 d r=⋃ m:ℕ,{u:Metric.ball (0:Rd d) r | u.1∉⋃ a:Ix d m,Z0 d r m a}:=by
  ext u;simp[F0]
 rw[heq]
 refine mI0 fun m=>?_
 have h622:MSt {u:Metric.ball (0:Rd d) r |
  u.1∉⋃ a:Ix d m,Z0 d r m a}:=by
  have y7:{u:Metric.ball (0:Rd d) r | u.1∉⋃ a:Ix d m,Z0 d r m a}=(⋃ a:Ix d m,(Subtype.val:Metric.ball (0:Rd d) r->Rd d)⁻¹'Z0 d r m a)ᶜ:=by
   ext u;simp
  rw[y7];exact (msI fun a=>(V8 r m a).measurableSet.preimage mSb).compl
 rw[J0,mCm _ sVI (fun s hs=>(meS iOB.measurableSet).measurableSet_image.mpr hs)
  _ h622]
 refine mMN (fun x hx=>?_) (N1 r hr m);rcases hx with ⟨u,hu,rfl⟩;exact ⟨u.2,hu⟩
lemma D6 {a:Type*} [MeasurableSpace a] {b:Measure a}
 {f:a->KK} (hf:Integrable f b) (h0:∀ E:Set a,MSt E->∫ x in E,f x ∂b=0) :
 ∀ᵐ x ∂b,f x=0:=by
 let f₀:a->KK:=hf.aestronglyMeasurable.mk f;have h53:f =ᵐ[b] f₀:=hf.aestronglyMeasurable.ae_eq_mk;have h565:MBl f₀:=hf.aestronglyMeasurable.measurable_mk;have m5:Integrable f₀ b:=hf.congr h53
 have h559:∀ (L:KK →L[RR] RR),∀ᵐ x ∂b,L (f₀ x)=0:=fun L=>by
  have u3:∀ᵐ x ∂b,0<=L (f₀ x)->L (f₀ x)=0:=by
   have hE:MSt {x | 0<=L (f₀ x)}:=mSB mCs (L.continuous.measurable.comp h565)
   have hI:∫ x in {x | 0<=L (f₀ x)},L (f₀ x) ∂b=0:=by
    rw[L.integral_comp_comm (m5.integrableOn (s:={x | 0<=L (f₀ x)})),setIntegral_congr_ae hE (h53.symm.mono fun _ h _=>h),h0 _ hE,map_zero]
   exact (aeI hE).mp ((setIntegral_eq_zero_iff_of_nonneg_ae (aRF hE fun _ hx=>hx) (L.integrable_comp m5).integrableOn).mp hI)
  have h864:∀ᵐ x ∂b,L (f₀ x)<=0->L (f₀ x)=0:=by
   have hE:MSt {x | L (f₀ x)<=0}:=mSB (L.continuous.measurable.comp h565) mCs
   have hI:∫ x in {x | L (f₀ x)<=0},-L (f₀ x) ∂b=0:=by
    rw[integral_neg,L.integral_comp_comm (m5.integrableOn (s:={x | L (f₀ x)<=0})),setIntegral_congr_ae hE (h53.symm.mono fun _ h _=>h),h0 _ hE,map_zero,neg_zero]
   exact ((aeI hE).mp ((setIntegral_eq_zero_iff_of_nonneg_ae (aRF hE fun _ hx=>neg_nonneg.mpr hx) (L.integrable_comp m5).neg.integrableOn).mp hI)).mono fun x hx hle=>by
    have:-L (f₀ x)=0:=hx hle;linarith
  filter_upwards[u3,h864] with x h1 h2;rcases le_total 0 (L (f₀ x)) with h | h;exact h1 h;exact h2 h
 filter_upwards[h53,h559 Complex.reCLM,h559 Complex.imCLM] with x hx hre him;rw[hx];exact cEx hre him
lemma Q19 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)) (w:CPH d l) (hq:∀ m:ℕ,Z7 l I r hF m w=w) (hq':∀ m:ℕ,Y5 l I r hmp hF m w=w) (b1:∀ D:GH d l I r,⟪W9 l I r hr xi0 hF D,w⟫_KK=0):w=0:=by
 classical
 haveI:SigmaFinite (gM d l I r):=S3 l I r hd hr xi0 hmp h6 hF
 haveI:IsFiniteMeasure (J0 d r):=D2 r hr
 haveI:IsFiniteMeasure (tM d l I r):=⟨J8 l I r hr hF⟩
 have h101:=Q28 l I r hd hr xi0 hmp h6 hF;have s4:=M5 I r hr xi0 hF
 have h452:∀ᵐ p:(Rd d)×O ∂(volume.prod l),p∉W1 d I r->(w:(Rd d)×O->KK) p=0:=by
  let α0:Fin d->Fin (2^0):=fun _=>⟨0,by norm_num⟩
  have h660:Z0 d r 0 α0=Metric.ball (0:Rd d) r:=by
   rw[P2 hr];ext u;simp only[Z0,mPi,mUv,forall_true_left,mIo,α0,pow_zero,div_one,Fin.val_mk,Nat.cast_zero,mZr,add_zero,zero_add,mOn];refine forall_congr' fun i=>?_;constructor <;> intro ⟨h1,h2⟩ <;> exact ⟨h1,by linarith⟩
  have h351:Q8 d I r 0 α0=range (fB d I r):=by
   ext j;simp only[Q8,mIm,mPr,mUv,true_and,mPI,h660,mem_range];exact ⟨fun ⟨p,_,h⟩=>⟨p,h⟩,fun ⟨p,h⟩=>⟨p,p.2.2,h⟩⟩
  have h632:Z7 l I r hF 0=X0 l (indicator (range (fB d I r)) (fun _=>(1:KK))) (mCs.indicator hF.isOpen_range.measurableSet) 1 zLO (fun j=>by by_cases h:j∈range (fB d I r) <;> simp[h]):=by
   have p0:∀ c:Fin d->Fin (2^0),c=α0:=fun c=>by
    ext i;have h1:=(c i).2;simp at h1;omega
   simp only[Z7,pow_zero,one_pow,inv_one,one_smul];rw[fSS α0 (fun c _ h=>absurd (p0 c) h) (fun h=>absurd (fMU _) h),fSS α0 (fun z _ h=>absurd (p0 z) h) (fun h=>absurd (fMU _) h)]
   refine cEx0 fun e=>lpE ?_
   filter_upwards[V6 l I r hF 0 α0 α0 e,G8 l (indicator (range (fB d I r)) (fun _=>(1:KK))) (mCs.indicator hF.isOpen_range.measurableSet) 1 zLO (fun j=>by by_cases h:j∈range (fB d I r) <;> simp[h]) e] with p h1 h2
   rw[h1,h2,h351,sNZ,sub_zero]
  have h473:Y5 l I r hmp hF 0=V0 l (indicator (range (fB d I r)) (fun _=>(1:KK))) (mCs.indicator hF.isOpen_range.measurableSet) 1 zLO (fun j=>by by_cases h:j∈range (fB d I r) <;> simp[h]):=by
   have p0:∀ c:Fin d->Fin (2^0),c=α0:=fun c=>by
    ext i;have h1:=(c i).2;simp at h1;omega
   simp only[Y5,pow_zero,one_pow,inv_one,one_smul];rw[fSS α0 (fun c _ h=>absurd (p0 c) h) (fun h=>absurd (fMU _) h),fSS α0 (fun z _ h=>absurd (p0 z) h) (fun h=>absurd (fMU _) h)]
   refine cEx0 fun e=>lpE ?_
   filter_upwards[M1 l I r hmp hF 0 α0 α0 e,Q20 l (indicator (range (fB d I r)) (fun _=>(1:KK))) (mCs.indicator hF.isOpen_range.measurableSet) 1 zLO (fun j=>by by_cases h:j∈range (fB d I r) <;> simp[h]) e] with p h1 h2
   rw[h1,h2,h351,sNZ,add_zero,zero_vadd]
  have hL0:=G8 l (indicator (range (fB d I r)) (fun _=>(1:KK))) (mCs.indicator hF.isOpen_range.measurableSet) 1 zLO (fun j=>by by_cases h:j∈range (fB d I r) <;> simp[h]) w
  rw[<- h632,hq 0] at hL0;have hR0:=Q20 l (indicator (range (fB d I r)) (fun _=>(1:KK))) (mCs.indicator hF.isOpen_range.measurableSet) 1 zLO (fun j=>by by_cases h:j∈range (fB d I r) <;> simp[h]) w
  rw[<- h473,hq' 0] at hR0;filter_upwards[hL0,hR0] with p hL hR hp
  by_cases h1:p.2∈range (fB d I r)
  . have h2:p.1+ᵥp.2∉range (fB d I r):=fun h2=>hp ⟨h1,h2⟩
    rw[hL,ion h2,zMl]
  . rw[hR,ion h1,zMl]
 have h430:∀ (m:ℕ) (c z:Ix d m),Z5 l I r hF m c z w=Z5 l I r hF m c c w:=by
  intro m c z
  have m9:∀ o:Ix d m,Z5 l I r hF m c o*Z7 l I r hF m=(((2^m:KK)^d)⁻¹)•∑ H:Ix d m,Z5 l I r hF m c H:=by
   intro o;simp only[Z7,mul_smul_comm];congr 1;simp_rw[fMS,N6 l I r hr hF m];rw[fSS o]
   . simp
   . intro a _ ha;exact fSZ fun b _=>by simp[ha.symm]
   . intro h;exact absurd (fMU o) h
  have heq:Z5 l I r hF m c z*Z7 l I r hF m=Z5 l I r hF m c c*Z7 l I r hF m:=by
   rw[m9 z,m9 c]
  have h1:=cAg (fun T:CPH d l →L[KK] CPH d l=>T w) heq;simp only[ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,hq m] at h1;exact h1
 have h287:∀ (m:ℕ) (c z:Ix d m),J2 l I r hmp hF m c z w=J2 l I r hmp hF m c c w:=by
  intro m c z
  have m9:∀ o:Ix d m,J2 l I r hmp hF m c o*Y5 l I r hmp hF m=(((2^m:KK)^d)⁻¹)•∑ H:Ix d m,J2 l I r hmp hF m c H:=by
   intro o;simp only[Y5,mul_smul_comm];congr 1;simp_rw[fMS,Q95 l I r hr hmp hF m];rw[fSS o]
   . simp
   . intro a _ ha;exact fSZ fun b _=>by simp[ha.symm]
   . intro h;exact absurd (fMU o) h
  have heq:J2 l I r hmp hF m c z*Y5 l I r hmp hF m=J2 l I r hmp hF m c c*Y5 l I r hmp hF m:=by
   rw[m9 z,m9 c]
  have h1:=cAg (fun T:CPH d l →L[KK] CPH d l=>T w) heq;simp only[ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,hq' m] at h1;exact h1
 set w₀:(Rd d)×O->KK:=(aSM w).mk _;have h304:MBl w₀:=(aSM w).measurable_mk;have c2:(w:(Rd d)×O->KK) =ᵐ[volume.prod l] w₀:=(aSM w).ae_eq_mk;set μProd:=(gM d l I r).prod ((J0 d r).prod (J0 d r));set F:TG d I×(Metric.ball (0:Rd d) r×Metric.ball (0:Rd d) r)->KK:=fun x=>w₀ (Z3 d I r x);have h599:MBl F:=h304.comp s4.measurable
 have h332:MemLp F 2 μProd:=by
  have h1:MemLp w₀ 2 ((volume.prod l).restrict (W1 d I r)):=((lpM w).ae_eq c2).restrict (W1 d I r);exact h1.comp_measurePreserving h101
 have h288:∀ n:ℕ,∀ᵐ x ∂(μProd.restrict (W0 d I r hr xi0 n×ˢuniv)),F x=0:=by
  intro n;set G:=W0 d I r hr xi0 n;have n3:MSt G:=X4 I r hr xi0 hF n
  have h331:gM d l I r G < ⊤:=by
   have hle:gM d l I r G<=tM d l I r univ:=by
    rw[J9 l I r hd hr xi0 hmp h6 hF (Z2 d n) n3 (fun o hγ=>⟨hγ.1.1,hγ.2⟩)];exact measure_mono (subset_univ _)
   exact lt_of_le_of_lt hle (J8 l I r hr hF)
  haveI:IsFiniteMeasure ((gM d l I r).restrict G):=⟨by rw[mRU2];exact h331⟩
  set μn:=((gM d l I r).restrict G).prod ((J0 d r).prod (J0 d r));have t1:μProd.restrict (G×ˢuniv)=μn:=(mRU G).symm
  have f1:Integrable F μn:=by
   have h2:MemLp F 2 μn:=by rw[<- t1];exact h332.restrict (G×ˢuniv)
   exact h2.integrable one_le_two
  have h405:∀ A:Set (TG d I),MSt A->A⊆G →
   ∫ x in A×ˢuniv,F x ∂μn=0:=by
   intro A hA hAG;have h823:gM d l I r A < ⊤:=lt_of_le_of_lt (measure_mono hAG) h331;have h346:MemLp (indicator A (fun _=>(1:KK))) 2 (gM d l I r):=memLp_indicator_const 2 hA 1 (Or.inr h823.ne);set φA:GH d l I r:=h346.toLp _;have h0:⟪W9 l I r hr xi0 hF φA,w⟫_KK=0:=b1 φA;rw[iND] at h0;have w1:0 < (volume (Metric.ball (0:Rd d) r)).toReal:=eTP (F2 hr) (X9 hr)
   have h676:(W9 l I r hr xi0 hF φA:(Rd d)×O->KK) =ᵐ[volume.prod l] fun p =>
    if h:p.2∈range (fB d I r)/\p.1+ᵥp.2∈range (fB d I r) then (((volume (Metric.ball (0:Rd d) r)).toReal:KK)⁻¹)*indicator A (fun _=>(1:KK)) (fBR d I r ⟨p,h⟩)
    else 0:=by
    have q8:MEm (Subtype.val:FBG d I r->(Rd d)×O):=meS (J7 I r hF);have hZ:=ae_iff.mp (cTL h346);obtain ⟨Z,c5,b7,n1⟩:=eIS hZ;rw[gM,groupoidMeasure,mSm,sEM,mMp (X3 I r hr xi0 hF) b7,mCm _ sVI (fun s hs=>q8.measurableSet_image.mpr hs)
     _ (X3 I r hr xi0 hF b7)] at n1
    have h107:(volume.prod l) (Subtype.val '' (fBR d I r⁻¹'Z))=0:=(mul_eq_zero.mp n1).resolve_left (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (X9 hr)))
    have h422:∀ᵐ p ∂(volume.prod l),∀ h:p.2∈range (fB d I r)/\p.1+ᵥp.2∈range (fB d I r),(φA:TG d I->KK) (fBR d I r ⟨p,h⟩)=indicator A (fun _=>(1:KK)) (fBR d I r ⟨p,h⟩):=by
     rw[aIF];refine mMN (fun p hp=>?_) h107;simp only[mSO,not_forall] at hp;rcases hp with ⟨h,hne⟩;exact ⟨⟨p,h⟩,c5 hne,rfl⟩
    filter_upwards[B3 l I r hr xi0 hF φA,h422] with p h1 h2;rw[h1];simp only[Y1]
    by_cases h:p.2∈range (fB d I r)/\p.1+ᵥp.2∈range (fB d I r)
    . rw[dif_pos h,dif_pos h,h2 h]
    . rw[dif_neg h,dif_neg h]
   have h496:∫ p,⟪(W9 l I r hr xi0 hF φA:(Rd d)×O->KK) p,(w:(Rd d)×O->KK) p⟫_KK ∂(volume.prod l)=∫ p in W1 d I r,(((volume (Metric.ball (0:Rd d) r)).toReal:KK)⁻¹)*indicator (Z3 d I r '' (A×ˢuniv)) (fun _=>(1:KK)) p*w₀ p ∂(volume.prod l):=by
    rw[<- iIn (J7 I r hF)]
    refine iCA ?_
    filter_upwards[h676,c2] with p h1 h2;rw[h1,h2]
    by_cases hp:p.2∈range (fB d I r)/\p.1+ᵥp.2∈range (fB d I r)
    . rw[dif_pos hp,iom (show p∈W1 d I r from hp),rIA,map_mul,map_inv₀,cCR]
      have h131:fBR d I r ⟨p,hp⟩∈A↔p∈Z3 d I r '' (A×ˢuniv):=by
       constructor
       . intro hA';exact ⟨B8 d I r hr xi0 p,⟨by simpa[B8,dif_pos (show p∈W1 d I r from hp)] using hA',trivial⟩,F7 I r hr xi0 hp hF⟩
       . rintro ⟨x,⟨hxA,_⟩,rfl⟩
         have:=N8 I r hr xi0 hF x;simp only[B8,dif_pos (show Z3 d I r x∈W1 d I r from hp)] at this;have d4:fBR d I r ⟨Z3 d I r x,hp⟩=x.1:=cAg Prod.fst this;rwa[d4]
      by_cases hA':fBR d I r ⟨p,hp⟩∈A
      . rw[iom hA',iom (h131.mp hA')];simp[mul_comm]
      . rw[ion hA',ion (mt h131.mpr hA')];simp
    . rw[dif_neg hp,ion (show p∉W1 d I r from hp),inner_zero_left]
   rw[h496] at h0
   have h0':∫ p in W1 d I r,indicator (Z3 d I r '' (A×ˢuniv)) (fun _=>(1:KK)) p*w₀ p ∂(volume.prod l)=0:=by
    have hc:((((volume (Metric.ball (0:Rd d) r)).toReal:KK)⁻¹))≠0:=inv_ne_zero (Complex.ofReal_ne_zero.mpr w1.ne')
    have h0'':((((volume (Metric.ball (0:Rd d) r)).toReal:KK)⁻¹))*∫ p in W1 d I r,indicator (Z3 d I r '' (A×ˢuniv)) (fun _=>(1:KK)) p*w₀ p ∂(volume.prod l)=0:=by
     have h879:(fun p:(Rd d)×O =>
      (((volume (Metric.ball (0:Rd d) r)).toReal:KK)⁻¹)*(indicator (Z3 d I r '' (A×ˢuniv)) (fun _=>(1:KK)) p*w₀ p)) =
      fun p=>(((volume (Metric.ball (0:Rd d) r)).toReal:KK)⁻¹)*indicator (Z3 d I r '' (A×ˢuniv)) (fun _=>(1:KK)) p*w₀ p :=
      funext fun p=>(mAs _ _ _).symm
     rw[<- iCM,h879];exact h0
    exact (mul_eq_zero.mp h0'').resolve_left hc
   have h876:MBl (fun p:(Rd d)×O =>
    indicator (Z3 d I r '' (A×ˢuniv)) (fun _=>(1:KK)) p*w₀ p) :=
    (mCs.indicator (s4.measurableSet_image.mpr (hA.prod msU))).mul h304
   rw[<- h101.map_eq,iMp s4.measurable.aemeasurable h876.aestronglyMeasurable] at h0'
   have h75:∫ x,indicator (Z3 d I r '' (A×ˢuniv)) (fun _=>(1:KK)) (Z3 d I r x)*F x ∂μProd=∫ x in A×ˢuniv,F x ∂μn:=by
    have h763:(fun x=>indicator (Z3 d I r '' (A×ˢuniv)) (fun _=>(1:KK)) (Z3 d I r x)*F x)=indicator (A×ˢuniv) F:=by
     funext x;by_cases hx:x∈A×ˢuniv
     . rw[iom (show Z3 d I r x∈Z3 d I r '' (A×ˢuniv) from ⟨x,hx,rfl⟩),oMl,iom hx]
     . rw[ion (show Z3 d I r x∉Z3 d I r '' (A×ˢuniv) from fun ⟨y,hy,heq⟩=>hx (s4.injective heq ▸ hy)),zMl,ion hx]
    rw[h763,iIn (hA.prod msU),<- t1,Measure.restrict_restrict_of_subset (Set.prod_mono_left hAG)]
   rw[<- h75];exact h0'
  have h153:∀ (A:Set (TG d I)),MSt A->A⊆G →
   ∀ (m:ℕ) (α₁ a2:Ix d m),
   ∫ x in A×ˢ((Subtype.val⁻¹'Z0 d r m α₁)×ˢ(Subtype.val⁻¹'Z0 d r m a2)),F x ∂μn=0:=by
   intro A hA hAG m α₁ a2
   set C:=fun c:Ix d m =>
    (Subtype.val:Metric.ball (0:Rd d) r->Rd d)⁻¹'Z0 d r m c
   have h100:∀ c,MSt (C c):=fun c =>
    (V8 r m c).measurableSet.preimage mSb
   let K:(Ix d m)->(Ix d m) →
    Metric.ball (0:Rd d) r->Metric.ball (0:Rd d) r:=fun c z u =>
    if h:u.1+(Q0 d r m z - Q0 d r m c)∈Metric.ball (0:Rd d) r then
     ⟨u.1+(Q0 d r m z - Q0 d r m c),h⟩
    else u
   have h553:∀ c z,MP (K c z) ((J0 d r).restrict (C c)) ((J0 d r).restrict (C z)):=by
    intro c z;set v:=Q0 d r m z - Q0 d r m c
    have h437:MBl (K c z):=by
     have p9:MBl (fun u:Metric.ball (0:Rd d) r=>(K c z u).1):=by
      have heq:(fun u:Metric.ball (0:Rd d) r=>(K c z u).1)=fun u =>
       if u.1+v∈Metric.ball (0:Rd d) r then u.1+v else u.1:=by
       funext u;simp only[K,v];split_ifs <;> rfl
      rw[heq];exact Measurable.ite (iOB.measurableSet.preimage (mSb.add mCs)) (mSb.add mCs) mSb
     exact p9.subtype_mk
    refine ⟨h437,?_⟩;ext B hB;rw[mMp h437 hB,mRs (h437 hB),mRs hB,J0,mCm _ sVI (fun s hs=>(meS iOB.measurableSet).measurableSet_image.mpr hs)
     _ ((h437 hB).inter (h100 c)),
     mCm _ sVI (fun s hs=>(meS iOB.measurableSet).measurableSet_image.mpr hs)
      _ (hB.inter (h100 z))]
    have h875:Subtype.val '' ((K c z⁻¹'B)∩C c)=(fun w:Rd d=>w+v)⁻¹'(Subtype.val '' (B∩C z)):=by
     ext w;simp only[mIm,mII,mPI]
     constructor
     . rintro ⟨u,⟨huB,huα⟩,rfl⟩
       have huβ:u.1+v∈Z0 d r m z:=by
        have:=(V5 r m c z u.1).mpr huα;rwa[show u.1 - Q0 d r m c+Q0 d r m z=u.1+v by simp only[v];abel] at this
       have u7:u.1+v∈Metric.ball (0:Rd d) r:=K6 r hr m z huβ;have h302:K c z u=⟨u.1+v,u7⟩:=dif_pos u7;exact ⟨⟨u.1+v,u7⟩,⟨by rwa[<- h302],huβ⟩,rfl⟩
     . rintro ⟨u',⟨hu'B,h847⟩,heq⟩
       have huα:w∈Z0 d r m c:=by
        have h1:=(V5 r m z c u'.1).mpr h847;have h2:u'.1 - Q0 d r m z+Q0 d r m c=w:=by rw[heq];simp only[v];abel
        rwa[h2] at h1
       have u7:w∈Metric.ball (0:Rd d) r:=K6 r hr m c huα
       have h302:K c z ⟨w,u7⟩=u':=by
        have q2:w+(Q0 d r m z - Q0 d r m c)∈Metric.ball (0:Rd d) r:=by
         rw[<- heq];exact u'.2
        simp only[K,dif_pos q2];exact sEt heq.symm
       exact ⟨⟨w,u7⟩,⟨by rwa[h302],huα⟩,rfl⟩
    rw[h875,mAR]
   have h468:∀ (β₁ β₂:Ix d m),∫ x in A×ˢ(C β₁×ˢC a2),F x ∂μn=∫ x in A×ˢ(C β₁×ˢC β₂),F x ∂μn:=by
    intro β₁ β₂;have h325:∀ᵐ p:(Rd d)×O ∂(volume.prod l),p.1+ᵥp.2∈Q8 d I r m a2 →
     w₀ (p.1 - (Q0 d r m a2 - Q0 d r m β₂),p.2)=w₀ p:=by
     have h1:=V6 l I r hF m a2 β₂ w;have h2:=V6 l I r hF m a2 a2 w;rw[h430 m a2 β₂] at h1;have c9:=Y0 l (Q0 d r m a2 - Q0 d r m β₂);filter_upwards[h1,h2,c2,c9.quasiMeasurePreserving.ae_eq_comp c2] with p hp1 hp2 hw1 hw2 hα₂;simp only[Function.comp_apply] at hw2;have h:=hp1.symm.trans hp2;rw[iom hα₂,oMl,oMl,sNZ,sub_zero,hw1,hw2] at h;exact h
    have h324:∀ᵐ x ∂μProd,x.2.2∈C a2 →
     w₀ ((Z3 d I r x).1 - (Q0 d r m a2 - Q0 d r m β₂),(Z3 d I r x).2)=F x:=by
     have h320:=h101.quasiMeasurePreserving.ae (aeR h325);filter_upwards[h320] with x hx hu₂;apply hx;refine ⟨(⟨x.1.1.1+ᵥx.1.1.2.1,x.1.2⟩,x.2.2),⟨trivial,hu₂⟩,?_⟩;change x.2.2.1+ᵥ(x.1.1.1+ᵥx.1.1.2.1)=(x.1.1.1+x.2.2.1 - x.2.1.1)+ᵥ(x.2.1.1+ᵥx.1.1.2.1);rw[vVd,vVd];congr 1;abel
    let Φ2:TG d I×(Metric.ball (0:Rd d) r×Metric.ball (0:Rd d) r) →
     TG d I×(Metric.ball (0:Rd d) r×Metric.ball (0:Rd d) r) :=
     fun x=>(x.1,x.2.1,K a2 β₂ x.2.2)
    have h338:MP Φ2 (μn.restrict (A×ˢ(C β₁×ˢC a2))) (μn.restrict (A×ˢ(C β₁×ˢC β₂))):=by
     rw[show μn.restrict (A×ˢ(C β₁×ˢC a2))=(((gM d l I r).restrict G).restrict A).prod (((J0 d r).restrict (C β₁)).prod ((J0 d r).restrict (C a2))) by
      rw[mPR,mPR],
      show μn.restrict (A×ˢ(C β₁×ˢC β₂))=(((gM d l I r).restrict G).restrict A).prod (((J0 d r).restrict (C β₁)).prod ((J0 d r).restrict (C β₂))) by
       rw[mPR,mPR]]
     exact (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod (h553 a2 β₂))
    rw[<- h338.map_eq,iMp h338.measurable.aemeasurable h599.aestronglyMeasurable]
    refine iCA ?_
    have h81:∀ᵐ x ∂(μn.restrict (A×ˢ(C β₁×ˢC a2))),x.2.2∈C a2 ∧ (x.2.2∈C a2->w₀ ((Z3 d I r x).1 - (Q0 d r m a2 - Q0 d r m β₂),(Z3 d I r x).2)=F x):=by
     have h1:=aRM (μ:=μn) (hA.prod ((h100 β₁).prod (h100 a2)))
     have h2:∀ᵐ x ∂(μn.restrict (A×ˢ(C β₁×ˢC a2))),x.2.2∈C a2->w₀ ((Z3 d I r x).1 - (Q0 d r m a2 - Q0 d r m β₂),(Z3 d I r x).2)=F x:=by
      rw[<- t1];exact aeR (aeR h324)
     filter_upwards[h1,h2] with x hx1 hx2 using ⟨hx1.2.2,hx2⟩
    filter_upwards[h81] with x ⟨hu₂,heq⟩
    have huβ:x.2.2.1+(Q0 d r m β₂ - Q0 d r m a2)∈Z0 d r m β₂:=by
     have:=(V5 r m a2 β₂ x.2.2.1).mpr hu₂;rwa[show x.2.2.1 - Q0 d r m a2+Q0 d r m β₂=x.2.2.1+(Q0 d r m β₂ - Q0 d r m a2) by abel] at this
    have u7:x.2.2.1+(Q0 d r m β₂ - Q0 d r m a2)∈Metric.ball (0:Rd d) r:=K6 r hr m β₂ huβ
    have x0:Z3 d I r (Φ2 x)=((Z3 d I r x).1 - (Q0 d r m a2 - Q0 d r m β₂),(Z3 d I r x).2):=by
     simp only[Φ2,K,dif_pos u7,Z3];exact pEx (by abel) rfl
    change F x=w₀ (Z3 d I r (Φ2 x));rw[x0,heq hu₂]
   have h469:∀ (β₁ β₂:Ix d m),∫ x in A×ˢ(C α₁×ˢC β₂),F x ∂μn=∫ x in A×ˢ(C β₁×ˢC β₂),F x ∂μn:=by
    intro β₁ β₂;have h325:∀ᵐ p:(Rd d)×O ∂(volume.prod l),p.2∈Q8 d I r m α₁ →
     w₀ (p.1+(Q0 d r m α₁ - Q0 d r m β₁),(-(Q0 d r m α₁ - Q0 d r m β₁))+ᵥp.2)=w₀ p:=by
     have h1:=M1 l I r hmp hF m α₁ β₁ w;have h2:=M1 l I r hmp hF m α₁ α₁ w;rw[h287 m α₁ β₁] at h1;have c9:=K0 l hmp (Q0 d r m α₁ - Q0 d r m β₁);filter_upwards[h1,h2,c2,c9.quasiMeasurePreserving.ae_eq_comp c2] with p hp1 hp2 hw1 hw2 hα₁;simp only[Function.comp_apply] at hw2;have h:=hp1.symm.trans hp2;rw[iom hα₁,oMl,oMl,sNZ,add_zero,zero_vadd,<- neg_sub (Q0 d r m α₁),hw1,hw2] at h;exact h
    have h324:∀ᵐ x ∂μProd,x.2.1∈C α₁ →
     w₀ ((Z3 d I r x).1+(Q0 d r m α₁ - Q0 d r m β₁),(-(Q0 d r m α₁ - Q0 d r m β₁))+ᵥ(Z3 d I r x).2)=F x:=by
     have h320:=h101.quasiMeasurePreserving.ae (aeR h325);filter_upwards[h320] with x hx hu₁;exact hx ⟨(x.1.1.2,x.2.1),⟨trivial,hu₁⟩,rfl⟩
    let Φ1:TG d I×(Metric.ball (0:Rd d) r×Metric.ball (0:Rd d) r) →
     TG d I×(Metric.ball (0:Rd d) r×Metric.ball (0:Rd d) r) :=
     fun x=>(x.1,K α₁ β₁ x.2.1,x.2.2)
    have h339:MP Φ1 (μn.restrict (A×ˢ(C α₁×ˢC β₂))) (μn.restrict (A×ˢ(C β₁×ˢC β₂))):=by
     rw[show μn.restrict (A×ˢ(C α₁×ˢC β₂))=(((gM d l I r).restrict G).restrict A).prod (((J0 d r).restrict (C α₁)).prod ((J0 d r).restrict (C β₂))) by
      rw[mPR,mPR],
      show μn.restrict (A×ˢ(C β₁×ˢC β₂))=(((gM d l I r).restrict G).restrict A).prod (((J0 d r).restrict (C β₁)).prod ((J0 d r).restrict (C β₂))) by
       rw[mPR,mPR]]
     exact (MeasurePreserving.id _).prod ((h553 α₁ β₁).prod (MeasurePreserving.id _))
    rw[<- h339.map_eq,iMp h339.measurable.aemeasurable h599.aestronglyMeasurable]
    refine iCA ?_
    have h81:∀ᵐ x ∂(μn.restrict (A×ˢ(C α₁×ˢC β₂))),x.2.1∈C α₁ ∧ (x.2.1∈C α₁->w₀ ((Z3 d I r x).1+(Q0 d r m α₁ - Q0 d r m β₁),(-(Q0 d r m α₁ - Q0 d r m β₁))+ᵥ(Z3 d I r x).2)=F x):=by
     have h1:=aRM (μ:=μn) (hA.prod ((h100 α₁).prod (h100 β₂)))
     have h2:∀ᵐ x ∂(μn.restrict (A×ˢ(C α₁×ˢC β₂))),x.2.1∈C α₁->w₀ ((Z3 d I r x).1+(Q0 d r m α₁ - Q0 d r m β₁),(-(Q0 d r m α₁ - Q0 d r m β₁))+ᵥ(Z3 d I r x).2)=F x:=by
      rw[<- t1];exact aeR (aeR h324)
     filter_upwards[h1,h2] with x hx1 hx2 using ⟨hx1.2.1,hx2⟩
    filter_upwards[h81] with x ⟨hu₁,heq⟩
    have huβ:x.2.1.1+(Q0 d r m β₁ - Q0 d r m α₁)∈Z0 d r m β₁:=by
     have:=(V5 r m α₁ β₁ x.2.1.1).mpr hu₁;rwa[show x.2.1.1 - Q0 d r m α₁+Q0 d r m β₁=x.2.1.1+(Q0 d r m β₁ - Q0 d r m α₁) by abel] at this
    have u7:x.2.1.1+(Q0 d r m β₁ - Q0 d r m α₁)∈Metric.ball (0:Rd d) r:=K6 r hr m β₁ huβ
    have x0:Z3 d I r (Φ1 x)=((Z3 d I r x).1+(Q0 d r m α₁ - Q0 d r m β₁),(-(Q0 d r m α₁ - Q0 d r m β₁))+ᵥ(Z3 d I r x).2):=by
     simp only[Φ1,K,dif_pos u7,Z3];exact pEx (by abel) (by rw[vVd];congr 1;abel)
    change F x=w₀ (Z3 d I r (Φ1 x));rw[x0,heq hu₁]
   have h187:∀ β₁ β₂:Ix d m,∫ x in A×ˢ(C β₁×ˢC β₂),F x ∂μn=∫ x in A×ˢ(C α₁×ˢC a2),F x ∂μn:=fun β₁ β₂ =>
    ((h469 β₁ β₂).symm.trans (h468 α₁ β₂).symm)
   have d2:∑ p:(Ix d m)×(Ix d m),∫ x in A×ˢ(C p.1×ˢC p.2),F x ∂μn=∫ x in A×ˢuniv,F x ∂μn:=by
    rw[<- integral_biUnion_finset Finset.univ (fun p _=>hA.prod ((h100 p.1).prod (h100 p.2))) (fun p _ q _ hpq=>by
     by_cases h1:p.1=q.1
     . have h2:p.2≠q.2:=fun h2=>hpq (pEx h1 h2)
       exact Set.disjoint_prod.mpr (Or.inr (Set.disjoint_prod.mpr (Or.inr ((B6 r hr m h2).preimage _))))
     . exact Set.disjoint_prod.mpr (Or.inr (Set.disjoint_prod.mpr (Or.inl ((B6 r hr m h1).preimage _)))))
     (fun p _=>f1.integrableOn)]
    refine setIntegral_congr_set ?_
    have h209:μn ((A×ˢuniv) \ ⋃ p∈(Finset.univ:Finset ((Ix d m)×(Ix d m))),A×ˢ(C p.1×ˢC p.2))=0:=by
     have hsub:(A×ˢuniv) \ ⋃ p∈(Finset.univ:Finset ((Ix d m)×(Ix d m))),A×ˢ(C p.1×ˢC p.2)⊆(univ×ˢ(F0 d r×ˢuniv))∪(univ×ˢ(univ×ˢF0 d r)):=by
      rintro ⟨o,u₁,u₂⟩ ⟨⟨hγA,_⟩,hnot⟩
      by_cases h1:u₁∈F0 d r
      . exact Or.inl ⟨trivial,h1,trivial⟩
      . right;refine ⟨trivial,trivial,?_⟩
        by_contra h2
        have hm1:∃ β₁,u₁∈C β₁:=by
         have:=not_exists.mp h1 m;rwa[not_not,mIU] at this
        have hm2:∃ β₂,u₂∈C β₂:=by
         have:=not_exists.mp h2 m;rwa[not_not,mIU] at this
        rcases hm1 with ⟨β₁,hβ₁⟩;rcases hm2 with ⟨β₂,hβ₂⟩;exact hnot (Set.mem_biUnion (fMU (β₁,β₂)) ⟨hγA,hβ₁,hβ₂⟩)
     refine mMN hsub (measure_union_null ?_ ?_)
     . rw[mPP,mPP,S1 r hr];simp
     . rw[mPP,mPP,S1 r hr];simp
    exact Filter.EventuallyEq.symm (ae_eq_set.mpr ⟨h209,mMN (by
     rintro x ⟨h1,h2⟩;exfalso;apply h2
     rcases Set.mem_iUnion₂.mp h1 with ⟨_,_,hxA,_⟩;exact ⟨hxA,trivial⟩) measure_empty⟩)
   rw[h405 A hA hAG] at d2;simp_rw[h187,Finset.sum_const,fCU,nsmul_eq_mul] at d2
   have h417:(Fintype.card ((Ix d m)×(Ix d m)):KK)≠0:=by
    simp[Fintype.card_pi]
   exact (mul_eq_zero.mp d2).resolve_left h417
  set U0:={u:Metric.ball (0:Rd d) r // u∈(F0 d r)ᶜ};have h220:MSt (F0 d r)ᶜ:=(Q48 r).compl;set ι0:G×(U0×U0)->TG d I×(Metric.ball (0:Rd d) r×Metric.ball (0:Rd d) r):=fun y=>(y.1.1,y.2.1.1,y.2.2.1);have h65:MEm ι0:=(meS n3).prodMap ((meS h220).prodMap (meS h220));set μG:Measure G:=(gM d l I r).comap Subtype.val;set μU0:Measure U0:=(J0 d r).comap Subtype.val
  haveI:IsFiniteMeasure μG:=⟨by
   rw[mCm _ sVI (fun s hs=>(meS n3).measurableSet_image.mpr hs) _ msU,image_univ,sRC];exact h331⟩
  haveI:IsFiniteMeasure μU0:=⟨by
   rw[show μU0=(J0 d r).comap Subtype.val from rfl,mCm _ sVI (fun s hs=>(meS h220).measurableSet_image.mpr hs) _ msU];exact lt_of_le_of_lt (measure_mono (subset_univ _)) (D2 r hr).measure_univ_lt_top⟩
  set μ0:Measure (G×(U0×U0)):=μG.prod (μU0.prod μU0)
  have h168:MP ι0 μ0 μn:=by
   have h776:μG.map Subtype.val=(gM d l I r).restrict G:=by
    ext s hs;rw[mMp mSb hs,show μG=(gM d l I r).comap Subtype.val from rfl,mCm _ sVI (fun t ht=>(meS n3).measurableSet_image.mpr ht)
     _ (mSb hs),mRs hs,image_preimage_eq_inter_range,sRC]
   have h643:μU0.map Subtype.val=J0 d r:=by
    ext s hs;rw[mMp mSb hs,show μU0=(J0 d r).comap Subtype.val from rfl,mCm _ sVI (fun t ht=>(meS h220).measurableSet_image.mpr ht)
     _ (mSb hs),image_preimage_eq_inter_range,sRC]
    exact measure_inter_conull (by simpa[compl_compl] using S1 r hr)
   have h1:MP (Subtype.val:G->TG d I) μG ((gM d l I r).restrict G):=⟨mSb,h776⟩;have h2:MP (Subtype.val:U0->Metric.ball (0:Rd d) r) μU0 (J0 d r):=⟨mSb,h643⟩;exact h1.prod (h2.prod h2)
  let CubeSys:Set (Set U0):={∅}∪{s | ∃ m c,s={u:U0 | u.1.1∈Z0 d r m c}}
  have h𝒞_pi:IsPiSystem CubeSys:=by
   rintro s₁ hs1 s₂ hs2 _;rcases hs1 with rfl | ⟨m₁,α₁,rfl⟩
   . simp[CubeSys]
   . rcases hs2 with rfl | ⟨m₂,a2,rfl⟩
     . simp[CubeSys]
     . rcases le_total m₁ m₂ with hle | hle
       . rcases M7 r hr α₁ a2 hle with j0 | hsub
         . left;ext u;simp only[mII,mSO,mEF2,iff_false]
           rintro ⟨h1,h2⟩;exact dLf.mp j0 h1 h2
         . right;refine ⟨m₂,a2,?_⟩;ext u;simp only[mII,mSO]
           exact ⟨fun h=>h.2,fun h=>⟨hsub h,h⟩⟩
       . rcases M7 r hr a2 α₁ hle with j0 | hsub
         . left;ext u;simp only[mII,mSO,mEF2,iff_false]
           rintro ⟨h1,h2⟩;exact dLf.mp j0 h2 h1
         . right;refine ⟨m₁,α₁,?_⟩;ext u;simp only[mII,mSO]
           exact ⟨fun h=>h.1,fun h=>⟨h,hsub h⟩⟩
  have h𝒞_gen:(inferInstance:MeasurableSpace U0)=MeasurableSpace.generateFrom CubeSys:=by
   apply lAS
   . rw[BorelSpace.measurable_eq (α:=U0)]
     refine mGL fun O0 hO=>?_
     change IsOpen O0 at hO;rw[isOpen_induced_iff] at hO;rcases hO with ⟨O1,hO1,rfl⟩;rw[isOpen_induced_iff] at hO1;rcases hO1 with ⟨O2,hO2,rfl⟩;let idx:Set (Σ m:ℕ,Ix d m):={p | Z0 d r p.1 p.2⊆O2}
     have h812:(Subtype.val:U0->Metric.ball (0:Rd d) r)⁻¹'(Subtype.val⁻¹'O2)=⋃ p:idx,{u:U0 | u.1.1∈Z0 d r p.1.1 p.1.2}:=by
      ext u;simp only[mPI,mIU,mSO]
      constructor
      . intro hu
        obtain ⟨J,hε,u7⟩:=Metric.isOpen_iff.mp hO2 u.1.1 hu;obtain ⟨m,hm⟩:=exists_nat_gt (2*r / J)
        have h2m_lt:2*r / (2^m:RR) < J:=by
         have hlt:(m:RR) < (2^m:RR):=by exact_mod_cast Nat.lt_two_pow_self
         have h1:2*r / J < (2^m:RR):=lt_trans hm hlt;exact (div_lt_iff₀ (by positivity)).mpr (by rw[mul_comm J];exact (div_lt_iff₀ hε).mp h1)
        have hex:∃ c:Ix d m,u.1.1∈Z0 d r m c:=by
         have hnot:=not_exists.mp u.2 m;rwa[not_not,mIU] at hnot
        rcases hex with ⟨c,hα⟩
        have hsub:Z0 d r m c⊆O2:=fun v hv=>u7 (by
         rw[mBl,dEN,pi_norm_lt_iff hε];intro i;have hi1:=hα i (mUv i);have hi2:=hv i (mUv i);simp only[mIo] at hi1 hi2;rw[rNA,abs_lt];simp only[Pi.sub_apply];have hstep:0 < 2*r / (2^m:RR):=by positivity
         constructor <;> linarith)
        exact ⟨⟨⟨m,c⟩,hsub⟩,hα⟩
      . rintro ⟨⟨⟨m,c⟩,hsub⟩,hα⟩;exact hsub hα
     rw[h812]
     haveI:Countable idx:=Subtype.countable
     exact msI fun p =>
      mMG (Or.inr ⟨p.1.1,p.1.2,rfl⟩)
   . refine mGL fun s hs=>?_
     rcases hs with rfl | ⟨m,c,rfl⟩
     . exact MeasurableSet.empty
     . exact (V8 r m c).measurableSet.preimage (mSb.comp mSb)
  let PiSys:Set (Set (G×(U0×U0))) :=
   {E | ∃ (A:Set G) (B₁ B₂:Set U0),MSt A/\B₁∈CubeSys/\B₂∈CubeSys/\E=A×ˢ(B₁×ˢB₂)}
  have h𝒫_pi:IsPiSystem PiSys:=by
   rintro _ ⟨A,B₁,B₂,hA,hB1,hB2,rfl⟩ _ ⟨A',B₁',B₂',hA',hB₁',hB₂',rfl⟩ hne
   have h1:(B₁∩B₁').Nonempty:=by
    rcases hne with ⟨⟨_,u₁,_⟩,⟨_,hu1,_⟩,⟨_,h586,_⟩⟩;exact ⟨u₁,hu1,h586⟩
   have h2:(B₂∩B₂').Nonempty:=by
    rcases hne with ⟨⟨_,_,u₂⟩,⟨_,_,hu2⟩,⟨_,_,h585⟩⟩;exact ⟨u₂,hu2,h585⟩
   refine ⟨A∩A',B₁∩B₁',B₂∩B₂',hA.inter hA',h𝒞_pi B₁ hB1 B₁' hB₁' h1,h𝒞_pi B₂ hB2 B₂' hB₂' h2,?_⟩;ext ⟨g,u₁,u₂⟩;simp only[mII,mPr];tauto
  have h𝒫_gen:(inferInstance:MeasurableSpace (G×(U0×U0)))=MeasurableSpace.generateFrom PiSys:=by
   apply lAS
   . have h478:(inferInstance:MeasurableSpace (U0×U0))=MeasurableSpace.generateFrom {S | ∃ B₁∈CubeSys,∃ B₂∈CubeSys,S=B₁×ˢB₂}:=by
      have h1:IsCountablySpanning CubeSys:=by
       refine ⟨fun _=>{u:U0 | u.1.1∈Z0 d r 0 (fun _=>⟨0,by norm_num⟩)},fun _=>Or.inr ⟨0,fun _=>⟨0,by norm_num⟩,rfl⟩,?_⟩
       ext u;simp only[mIU,mSO,mUv,iff_true];refine ⟨0,?_⟩;have h0:=not_exists.mp u.2 0;rw[not_not,mIU] at h0;rcases h0 with ⟨c,hα⟩
       have:c=fun _=>⟨0,by norm_num⟩:=by
        ext i;have h1':=(c i).2;simp at h1';omega
       rwa[<- this]
      have h98:=generateFrom_prod_eq h1 h1;rw[<- h𝒞_gen] at h98
      have h160:image2 (.×ˢ·) CubeSys CubeSys={S | ∃ B₁∈CubeSys,∃ B₂∈CubeSys,S=B₁×ˢB₂}:=by
       ext S;simp only[Set.mem_image2,mSO];exact ⟨fun ⟨a,ha,b,hb,h⟩=>⟨a,ha,b,hb,h.symm⟩,fun ⟨a,ha,b,hb,h⟩=>⟨a,ha,b,hb,h.symm⟩⟩
      rwa[h160] at h98
     have h696:(inferInstance:MeasurableSpace G)=MeasurableSpace.generateFrom {A:Set G | MSt A}:=MeasurableSpace.generateFrom_measurableSet.symm;have h540:IsCountablySpanning {A:Set G | MSt A}:=⟨fun _=>univ,fun _=>show MSt (univ:Set G) from msU,iUnion_const univ⟩
     have h524:IsCountablySpanning {S:Set (U0×U0) | ∃ B₁∈CubeSys,∃ B₂∈CubeSys,S=B₁×ˢB₂}:=by
      let B0:Set U0:={u:U0 | u.1.1∈Z0 d r 0 (fun _=>⟨0,by norm_num⟩)}
      have h436:B0=univ:=by
       ext u;simp only[B0,mSO,mUv,iff_true];have h0:=not_exists.mp u.2 0;rw[not_not,mIU] at h0;rcases h0 with ⟨c,hα⟩
       have:c=fun _=>⟨0,by norm_num⟩:=by
        ext i;have h1':=(c i).2;simp at h1';omega
       rwa[<- this]
      refine ⟨fun _=>B0×ˢB0,fun _=>⟨B0,Or.inr ⟨0,_,rfl⟩,B0,Or.inr ⟨0,_,rfl⟩,rfl⟩,by simp[h436,iUnion_const]⟩
     have h566:=generateFrom_prod_eq h540 h524;rw[<- h696,<- h478] at h566;rw[h566]
     refine mGL ?_
     rintro _ ⟨A,hA,S,⟨B₁,hB1,B₂,hB2,rfl⟩,rfl⟩;exact mMG ⟨A,B₁,B₂,hA,hB1,hB2,rfl⟩
   . refine mGL ?_
     rintro _ ⟨A,B₁,B₂,hA,hB1,hB2,rfl⟩
     have hB1m:MSt B₁:=by
      have:MeasurableSet[MeasurableSpace.generateFrom CubeSys] B₁:=mMG hB1;rwa[<- h𝒞_gen] at this
     have hB2m:MSt B₂:=by
      have:MeasurableSet[MeasurableSpace.generateFrom CubeSys] B₂:=mMG hB2;rwa[<- h𝒞_gen] at this
     exact hA.prod (hB1m.prod hB2m)
  have m7:Integrable (F∘ι0) μ0:=(h168.integrable_comp_emb h65).mpr f1
  have h563𝒫:∀ E∈PiSys,∫ y in E,(F∘ι0) y ∂μ0=0:=by
   rintro _ ⟨A,B₁,B₂,hA,hB1,hB2,rfl⟩;rcases hB1 with rfl | ⟨m₁,α₁,rfl⟩
   . simp
   . rcases hB2 with rfl | ⟨m₂,a2,rfl⟩
     . simp
     . set A':Set (TG d I):=Subtype.val '' A
       have h575:MSt A':=(meS n3).measurableSet_image.mpr hA;have h552:A'⊆G:=by rintro _ ⟨g,_,rfl⟩;exact g.2
       have g7:∀ (m₀ k:ℕ) (a0:Fin d->Fin (2^m₀)),∃ S:Finset (Fin d->Fin (2^(m₀+k))),(⋃ z∈S,{u:U0 | u.1.1∈Z0 d r (m₀+k) z}) =
        {u:U0 | u.1.1∈Z0 d r m₀ a0}:=by
        intro m₀ k
        induction k with
        | zero=>intro a0;exact ⟨{a0},by simp⟩
        | succ k ih =>
         intro a0;rcases ih a0 with ⟨S,hS⟩;refine ⟨S.biUnion (fun z=>Finset.univ.image (fun b:Fin d->Fin 2=>Z8 z b)),?_⟩;ext u;simp only[mIU,Finset.mem_biUnion,Finset.mem_image,fMU,true_and,mSO]
         constructor
         . rintro ⟨o,⟨z,hβS,b,rfl⟩,hγ⟩
           have h1:u.1.1∈Z0 d r (m₀+k) z:=G5 r hr (m₀+k) z b hγ;have h2:u∈⋃ z∈S,{u:U0 | u.1.1∈Z0 d r (m₀+k) z}:=Set.mem_iUnion₂.mpr ⟨z,hβS,h1⟩;rwa[hS] at h2
         . intro hu
           have h1:u∈⋃ z∈S,{u:U0 | u.1.1∈Z0 d r (m₀+k) z}:=by
            rwa[hS]
           rcases Set.mem_iUnion₂.mp h1 with ⟨z,hβS,hβ⟩;have h561:=not_exists.mp u.2 (m₀+k+1);rw[not_not,mIU] at h561;rcases h561 with ⟨o,hγ⟩;set β':=(X2 d (m₀+k)).symm o |>.1;set b':=(X2 d (m₀+k)).symm o |>.2;have h28:Z8 β' b'=o:=(X2 d (m₀+k)).apply_symm_apply o;have hβ':u.1.1∈Z0 d r (m₀+k) β':=G5 r hr (m₀+k) β' b' (h28.symm ▸ hγ)
           have heq:β'=z:=by
            by_contra hne;exact dLf.mp (B6 r hr (m₀+k) hne) hβ' hβ
           subst heq;exact ⟨o,⟨β',hβS,b',h28⟩,hγ⟩
       set m:=max m₁ m₂;obtain ⟨k₁,hk1⟩:=Nat.exists_eq_add_of_le (le_max_left m₁ m₂);obtain ⟨k₂,hk2⟩:=Nat.exists_eq_add_of_le (le_max_right m₁ m₂);obtain ⟨S₁,hS1⟩:=g7 m₁ k₁ α₁;obtain ⟨S₂,hS2⟩:=g7 m₂ k₂ a2;have hS1':∃ T₁:Finset (Ix d m),(⋃ z∈T₁,{u:U0 | u.1.1∈Z0 d r m z}) =
        {u:U0 | u.1.1∈Z0 d r m₁ α₁}:=by
        change ∃ T₁:Finset (Fin d->Fin (2^max m₁ m₂)),(⋃ z∈T₁,{u:U0 | u.1.1∈Z0 d r (max m₁ m₂) z})=_;rw[hk1];exact ⟨S₁,hS1⟩
       have hS2':∃ T₂:Finset (Ix d m),(⋃ z∈T₂,{u:U0 | u.1.1∈Z0 d r m z}) =
        {u:U0 | u.1.1∈Z0 d r m₂ a2}:=by
        change ∃ T₂:Finset (Fin d->Fin (2^max m₁ m₂)),(⋃ z∈T₂,{u:U0 | u.1.1∈Z0 d r (max m₁ m₂) z})=_;rw[hk2];exact ⟨S₂,hS2⟩
       rcases hS1' with ⟨T₁,hT₁⟩;rcases hS2' with ⟨T₂,hT2⟩
       have h507:A×ˢ({u:U0 | u.1.1∈Z0 d r m₁ α₁} ×ˢ
        {u:U0 | u.1.1∈Z0 d r m₂ a2}) =
        ⋃ p∈(T₁×ˢT₂),A×ˢ({u:U0 | u.1.1∈Z0 d r m p.1} ×ˢ
         {u:U0 | u.1.1∈Z0 d r m p.2}):=by
        rw[<- hT₁,<- hT2];ext ⟨g,u₁,u₂⟩;simp only[mPr,mIU,Finset.mem_product,mSO]
        constructor
        . rintro ⟨hg,⟨β₁,hβ₁,hu₁⟩,⟨β₂,hβ₂,hu₂⟩⟩;exact ⟨(β₁,β₂),⟨hβ₁,hβ₂⟩,hg,hu₁,hu₂⟩
        . rintro ⟨⟨β₁,β₂⟩,⟨hβ₁,hβ₂⟩,hg,hu₁,hu₂⟩;exact ⟨hg,⟨β₁,hβ₁,hu₁⟩,⟨β₂,hβ₂,hu₂⟩⟩
       have hP_m:∀ p:(Ix d m)×(Ix d m),MSt (A×ˢ({u:U0 | u.1.1∈Z0 d r m p.1} ×ˢ
        {u:U0 | u.1.1∈Z0 d r m p.2})):=fun p =>
        hA.prod (((V8 r m p.1).measurableSet.preimage (mSb.comp mSb)).prod ((V8 r m p.2).measurableSet.preimage (mSb.comp mSb)))
       rw[h507,integral_biUnion_finset (T₁×ˢT₂) (fun p _=>hP_m p) (fun p _ q _ hpq=>by
        by_cases h1:p.1=q.1
        . have h2:p.2≠q.2:=fun h2=>hpq (pEx h1 h2)
          exact Set.disjoint_prod.mpr (Or.inr (Set.disjoint_prod.mpr (Or.inr ((B6 r hr m h2).preimage _))))
        . exact Set.disjoint_prod.mpr (Or.inr (Set.disjoint_prod.mpr (Or.inl ((B6 r hr m h1).preimage _)))))
        (fun p _=>m7.integrableOn)]
       refine fSZ fun p _=>?_
       set B_p:=A'×ˢ(((Subtype.val:Metric.ball (0:Rd d) r->Rd d)⁻¹'Z0 d r m p.1)×ˢ((Subtype.val:Metric.ball (0:Rd d) r->Rd d)⁻¹'Z0 d r m p.2));have h47:MSt B_p:=h575.prod (((V8 r m p.1).measurableSet.preimage mSb).prod ((V8 r m p.2).measurableSet.preimage mSb))
       have h635:ι0⁻¹'B_p=A×ˢ({u:U0 | u.1.1∈Z0 d r m p.1} ×ˢ
        {u:U0 | u.1.1∈Z0 d r m p.2}):=by
        ext ⟨g,u₁,u₂⟩;simp[ι0,B_p,A']
       dsimp only[Function.comp_apply];rw[<- h635,h168.setIntegral_preimage_emb h65 F B_p];exact h153 A' h575 h552 m p.1 p.2
  have z1:∀ E:Set (G×(U0×U0)),MSt E->∫ y in E,(F∘ι0) y ∂μ0=0:=by
   intro E hE;refine MeasurableSpace.induction_on_inter h𝒫_gen h𝒫_pi (by simp) h563𝒫 (fun t ht hti=>?_) (fun f j0 hfm hfi=>?_) E hE
   . have h587:∫ y,(F∘ι0) y ∂μ0=0:=by
      have h307:univ∈PiSys:=by
       let B0:Set U0:={u:U0 | u.1.1∈Z0 d r 0 (fun _=>⟨0,by norm_num⟩)}
       have hB0:B0=univ:=by
        ext u;simp only[B0,mSO,mUv,iff_true];have h0:=not_exists.mp u.2 0;rw[not_not,mIU] at h0;rcases h0 with ⟨c,hα⟩
        have:c=fun _=>⟨0,by norm_num⟩:=by
         ext i;have h1':=(c i).2;simp at h1';omega
        rwa[<- this]
       exact ⟨univ,B0,B0,msU,Or.inr ⟨0,_,rfl⟩,Or.inr ⟨0,_,rfl⟩,by simp[hB0]⟩
      have h:=h563𝒫 univ h307;simpa using h
     have hadd:=iAC ht m7;rw[hti,zero_add,h587] at hadd;exact hadd
   . rw[iIU hfm j0 m7.integrableOn]
     simp only[Function.comp_apply] at hfi;simp[hfi]
  have h697:∀ᵐ y ∂μ0,(F∘ι0) y=0:=D6 m7 z1;rw[t1,<- h168.map_eq];exact (ae_map_iff h65.measurable.aemeasurable (mEF h599 mCs)).mpr h697
 have h542:∀ᵐ x ∂μProd,F x=0:=by
  rw[aIF]
  have h719:{x | F x≠0}=⋃ n:ℕ,({x | F x≠0}∩(W0 d I r hr xi0 n×ˢuniv)):=by
   rw[<- inter_iUnion,<- iUnion_prod_const,P1 I r hr xi0 hF,univ_prod_univ,inter_univ]
  rw[h719]
  refine mI0 fun n=>?_
  have hn:=h288 n;rw[aIF,Measure.restrict_apply' ((X4 I r hr xi0 hF n).prod msU)] at hn;exact hn
 have h609:∀ᵐ p ∂((volume.prod l).restrict (W1 d I r)),w₀ p=0:=by
  rw[<- h101.map_eq];exact (ae_map_iff s4.measurable.aemeasurable (mEF h304 mCs)).mpr h542
 apply lpE;filter_upwards[c2,h452,(aeI (J7 I r hF)).mp h609,lpZ KK 2 (volume.prod l)] with p h1 h2 h3 h4;rw[h4]
 by_cases hp:p∈W1 d I r
 . rw[h1,h3 hp];rfl
 . exact h2 hp
lemma Q37 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r))
 {q q':CPH d l →L[KK] CPH d l}
 (c3:q∈cpVN d l) (q9:ISP q)
 (j7:∀ a,Tendsto (fun m=>Z7 l I r hF m a) atTop (𝓝 (q a)))
 (m3:q'∈(cpVN d l).commutant) (k8:ISP q')
 (v4:∀ a,Tendsto (fun m=>Y5 l I r hmp hF m a) atTop (𝓝 (q' a))) :
 (W9 l I r hr xi0 hF).toContinuousLinearMap.comp (ContinuousLinearMap.adjoint (W9 l I r hr xi0 hF).toContinuousLinearMap)=q*q':=by
 set W:=W9 l I r hr xi0 hF;have h36:q*q'=q'*q:=m3 q (Or.inl c3)
 have h759:∀ m,Z7 l I r hF m*q=q:=fun m=>by
  have hle:∀ k,Z7 l I r hF (k+m)*Z7 l I r hF m=Z7 l I r hF (k+m):=fun k=>by
   induction k with
   | zero=>simpa using (B5 l I r hr hF m).1.eq
   | succ k ih =>
    rw[show (k+1)+m=(k+m)+1 by omega,<- N3 l I r hd hr hmp hF (k+m),mAs,ih]
  refine cEx0 fun a=>?_
  have h1:Tendsto (fun k=>Z7 l I r hF m (Z7 l I r hF (k+m) a)) atTop (𝓝 (Z7 l I r hF m (q a))):=((Z7 l I r hF m).continuous.tendsto (q a)).comp ((j7 a).comp (tendsto_add_atTop_nat m));have h2:Tendsto (fun k=>Z7 l I r hF (k+m) a) atTop (𝓝 (q a)):=(j7 a).comp (tendsto_add_atTop_nat m)
  have heq:(fun k=>Z7 l I r hF m (Z7 l I r hF (k+m) a))=fun k=>Z7 l I r hF (k+m) a:=by
   funext k;have v3:=cAg star (hle k);rw[sMl,(B5 l I r hr hF m).2,(B5 l I r hr hF (k+m)).2] at v3;exact cAg (fun T:CPH d l →L[KK] CPH d l=>T a) v3
  rw[heq] at h1;exact tNH h1 h2
 have h474:∀ m,Y5 l I r hmp hF m*q'=q':=fun m=>by
  have hle:∀ k,Y5 l I r hmp hF (k+m)*Y5 l I r hmp hF m=Y5 l I r hmp hF (k+m):=fun k=>by
   induction k with
   | zero=>simpa using (D9 l I r hr hmp hF m).1.eq
   | succ k ih =>
    rw[show (k+1)+m=(k+m)+1 by omega,<- Q66 l I r hd hr hmp hF (k+m),mAs,ih]
  refine cEx0 fun a=>?_
  have h1:Tendsto (fun k=>Y5 l I r hmp hF m (Y5 l I r hmp hF (k+m) a)) atTop (𝓝 (Y5 l I r hmp hF m (q' a))):=((Y5 l I r hmp hF m).continuous.tendsto (q' a)).comp ((v4 a).comp (tendsto_add_atTop_nat m));have h2:Tendsto (fun k=>Y5 l I r hmp hF (k+m) a) atTop (𝓝 (q' a)):=(v4 a).comp (tendsto_add_atTop_nat m)
  have heq:(fun k=>Y5 l I r hmp hF m (Y5 l I r hmp hF (k+m) a))=fun k=>Y5 l I r hmp hF (k+m) a:=by
   funext k;have v3:=cAg star (hle k);rw[sMl,(D9 l I r hr hmp hF m).2,(D9 l I r hr hmp hF (k+m)).2] at v3;exact cAg (fun T:CPH d l →L[KK] CPH d l=>T a) v3
  rw[heq] at h1;exact tNH h1 h2
 have hqW:∀ b,q (W b)=W b:=fun b=>by
  have hc:Tendsto (fun m=>Z7 l I r hF m (W b)) atTop (𝓝 (W b)):=by
   have heq:(fun m=>Z7 l I r hF m (W b))=fun _=>W b:=funext fun m=>R5 l I r hd hr xi0 hmp hF m b;rw[heq];exact tCN
  exact tNH (j7 (W b)) hc
 have h295:∀ b,q' (W b)=W b:=fun b=>by
  have hc:Tendsto (fun m=>Y5 l I r hmp hF m (W b)) atTop (𝓝 (W b)):=by
   have heq:(fun m=>Y5 l I r hmp hF m (W b))=fun _=>W b:=funext fun m=>R1 l I r hd hr xi0 hmp hF m b;rw[heq];exact tCN
  exact tNH (v4 (W b)) hc
 refine cEx0 fun a=>?_
 set w:=(q*q') a - (W.toContinuousLinearMap.comp (ContinuousLinearMap.adjoint W.toContinuousLinearMap)) a
 suffices hw:w=0 by exact (sub_eq_zero.mp hw).symm
 apply Q19 l I r hd hr xi0 hmp h6 hF w
 . intro m
   have h1:Z7 l I r hF m ((q*q') a)=(q*q') a:=by
    have:=cAg (fun T:CPH d l →L[KK] CPH d l=>T (q' a)) (h759 m);simpa[ContinuousLinearMap.mul_def] using this
   have h2:Z7 l I r hF m ((W.toContinuousLinearMap.comp (ContinuousLinearMap.adjoint W.toContinuousLinearMap)) a)=(W.toContinuousLinearMap.comp (ContinuousLinearMap.adjoint W.toContinuousLinearMap)) a:=R5 l I r hd hr xi0 hmp hF m _;simp only[w,map_sub,h1,h2]
 . intro m
   have h1:Y5 l I r hmp hF m ((q*q') a)=(q*q') a:=by
    rw[h36];have:=cAg (fun T:CPH d l →L[KK] CPH d l=>T (q a)) (h474 m);simpa[ContinuousLinearMap.mul_def] using this
   have h2:Y5 l I r hmp hF m ((W.toContinuousLinearMap.comp (ContinuousLinearMap.adjoint W.toContinuousLinearMap)) a)=(W.toContinuousLinearMap.comp (ContinuousLinearMap.adjoint W.toContinuousLinearMap)) a:=R1 l I r hd hr xi0 hmp hF m _;simp only[w,map_sub,h1,h2]
 . intro b
   simp only[w,iSB,ContinuousLinearMap.comp_apply]
   have h1:⟪W b,(q*q') a⟫_KK=⟪W b,a⟫_KK:=by
    have v3:star (q*q')=q*q':=by rw[sMl,k8.2,q9.2,h36]
    have:=cAR (q*q') (W b) a;rw[<- cSA,v3] at this;rw[this];simp only[ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,h295,hqW]
   have h2:⟪W b,W.toContinuousLinearMap ((ContinuousLinearMap.adjoint W.toContinuousLinearMap) a)⟫_KK=⟪W b,a⟫_KK:=by
    have h802:(ContinuousLinearMap.adjoint W.toContinuousLinearMap) (W.toContinuousLinearMap b)=b:=by
     apply ext_inner_left KK;intro u;rw[cAR];exact W.inner_map_map u b
    rw[<- cAL W.toContinuousLinearMap,show W b=W.toContinuousLinearMap b from rfl,h802,cAR]
   rw[h1,h2,sNZ]
lemma Q12 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h8:∀ g:O,∃ t:Rd d,t+ᵥg∈I) (hF:IOE (fB d I r))
 {q:CPH d l →L[KK] CPH d l}
 (j7:∀ e,Tendsto (fun m=>Z7 l I r hF m e) atTop (𝓝 (q e)))
 (v:CPH d l)
 (hv:∀ (a:Rd d) (B:Set O) (hB:MSt B) (w:CPH d l),⟪K1 l a (X0 l (indicator B (fun _=>(1:KK))) (mCs.indicator hB) 1 zLO (fun g=>by by_cases h:g∈B <;> simp[h]) (q w)),v⟫_KK=0) :
 v=0:=by
 classical
 haveI:IsFiniteMeasure (J0 d r):=D2 r hr
 set v₀:(Rd d)×O->KK:=(aSM v).mk _;have h554:MBl v₀:=(aSM v).measurable_mk;have h169:(v:(Rd d)×O->KK) =ᵐ[volume.prod l] v₀:=(aSM v).ae_eq_mk;have h370:∀ (a q₀:Rd d),∀ᵐ p:(Rd d)×O ∂(volume.prod l),p.1+ᵥp.2∈range (fB d I r) →
  p.1 - (Q7 d I r hr xi0 (p.1+ᵥp.2)).2.1∈Metric.ball q₀ (r / 2) →
  v₀ (p.1 - a,p.2)=0:=by
  intro a q₀;set A:Set O:={g:O | q₀+ᵥg∈fB d I r '' (univ×ˢ{u:Metric.ball (0:Rd d) r | u.1∈Metric.ball (0:Rd d) (r / 2)})};have h551:IsOpen A:=(hF.isOpenMap _ (isOpen_univ.prod (iOB.preimage continuous_subtype_val))).preimage (cCV q₀);have b9:MSt A:=h551.measurableSet;let s:O->(Rd d):=fun g=>q₀ - (Q7 d I r hr xi0 (q₀+ᵥg)).2.1;have h588:MBl s:=mCs.sub (mSb.comp (mSn.comp ((K3 I r hr xi0 hF).comp (cCV q₀).measurable)))
  set S:Set ((Rd d)×O) :=
   {p:(Rd d)×O | p.1+ᵥp.2∈range (fB d I r) ∧
    p.1 - (Q7 d I r hr xi0 (p.1+ᵥp.2)).2.1∈Metric.ball q₀ (r / 2)}
  have n2:MSt S:=(hF.isOpen_range.measurableSet.preimage cVA.measurable).inter (iOB.measurableSet.preimage (mFs.sub (mSb.comp (mSn.comp ((K3 I r hr xi0 hF).comp cVA.measurable)))));let C:Metric.ball (0:Rd d) r×A->(Rd d)×O:=fun y=>(s y.2.1+y.1.1,y.2.1);have h95:MBl C:=((h588.comp mSb).comp mSn |>.add (mSb.comp mFs)).prodMk (mSb.comp mSn)
  have h49:Function.Injective C:=fun ⟨u₁,ω₁⟩ ⟨u₂,ω₂⟩ h=>by
   have hω:ω₁=ω₂:=sEt (cAg Prod.snd h);subst hω;have hu:u₁.1=u₂.1:=add_left_cancel (cAg Prod.fst h);exact pEx (sEt hu) rfl
  have c0:∀ y:Metric.ball (0:Rd d) r×A,C y∈S:=by
   rintro ⟨u₂,g,hω⟩;rcases hω with ⟨⟨b,v₀'⟩,⟨_,h711⟩,heq⟩
   have v9:Q7 d I r hr xi0 (q₀+ᵥg)=(b,v₀'):=by
    rw[<- heq,Y2 I r hr xi0 hF]
   have w9:s g+ᵥg=b.1:=by
    simp only[s,v9];have h1:v₀'.1+ᵥb.1=q₀+ᵥg:=heq;rw[show q₀ - v₀'.1=(-v₀'.1)+q₀ by abel,aVd,<- h1,nVV]
   have htv:(s g+u₂.1)+ᵥg=fB d I r (b,u₂):=by
    change (s g+u₂.1)+ᵥg=u₂.1+ᵥb.1;rw[add_comm,aVd,w9]
   refine ⟨⟨(b,u₂),htv.symm⟩,?_⟩;simp only[C];rw[htv,Y2 I r hr xi0 hF];simp only[aSC,s,v9,mBl,dEN,sub_sub_cancel_left,nNg];simpa[mBl,dEN] using h711
  have z6:∀ p∈S,∃ y:Metric.ball (0:Rd d) r×A,C y=p:=by
   rintro ⟨t,g⟩ ⟨htV,htB⟩;set pr:=Q7 d I r hr xi0 (t+ᵥg);have h637:pr.2.1+ᵥpr.1.1=t+ᵥg:=J5 I r hr xi0 htV;set t₀:=t - pr.2.1
   have h375:t₀+ᵥg=pr.1.1:=by
    rw[show t₀=(-pr.2.1)+t by simp only[t₀];abel,aVd,<- h637,nVV]
   have h394:‖q₀ - t₀‖ < r / 2:=by
    rw[nSN];simpa[mBl,dEN,t₀] using htB
   have hqω:q₀+ᵥg=fB d I r (pr.1,⟨q₀ - t₀,by
    rw[mBl,dZR];linarith⟩):=by
    change q₀+ᵥg=(q₀ - t₀)+ᵥpr.1.1;rw[<- h375,vVd,sAC]
   have hωA:g∈A:=⟨(pr.1,⟨q₀ - t₀,by rw[mBl,dZR];linarith⟩),⟨trivial,by show q₀ - t₀∈Metric.ball 0 (r / 2);rw[mBl,dZR];exact h394⟩,hqω.symm⟩
   have v9:(Q7 d I r hr xi0 (q₀+ᵥg)).2.1=q₀ - t₀:=by
    rw[hqω,Y2 I r hr xi0 hF]
   refine ⟨(pr.2,⟨g,hωA⟩),pEx ?_ rfl⟩;simp only[C,s,v9,sub_sub_cancel,t₀,sAC]
  have h336:MEm C:=by
   refine ⟨h49,h95,fun K hK=>?_⟩
   let ψ_inv:(Rd d)×O->Metric.ball (0:Rd d) r×O:=fun p =>
    ((Q7 d I r hr xi0 (p.1+ᵥp.2)).2,p.2)
   have h94:MBl ψ_inv:=(mSn.comp ((K3 I r hr xi0 hF).comp cVA.measurable)).prodMk mSn;have h752:MEm (fun y:Metric.ball (0:Rd d) r×A=>(y.1,y.2.1)):=MeasurableEmbedding.id.prodMap (meS b9)
   have heq:C '' K=S∩(ψ_inv⁻¹'((fun y:Metric.ball (0:Rd d) r×A=>(y.1,y.2.1)) '' K)):=by
    ext p;constructor
    . rintro ⟨y,hyK,rfl⟩
      refine ⟨c0 y,y,hyK,pEx ?_ rfl⟩;rcases y with ⟨u₂,g,hω⟩;rcases hω with ⟨⟨b,v₀'⟩,⟨_,h711⟩,heq⟩
      have v9:Q7 d I r hr xi0 (q₀+ᵥg)=(b,v₀'):=by
       rw[<- heq,Y2 I r hr xi0 hF]
      have w9:s g+ᵥg=b.1:=by
       simp only[s,v9];have h1:v₀'.1+ᵥb.1=q₀+ᵥg:=heq;rw[show q₀ - v₀'.1=(-v₀'.1)+q₀ by abel,aVd,<- h1,nVV]
      have htv:(s g+u₂.1)+ᵥg=fB d I r (b,u₂):=by
       change (s g+u₂.1)+ᵥg=u₂.1+ᵥb.1;rw[add_comm,aVd,w9]
      simp only[ψ_inv,C,htv,Y2 I r hr xi0 hF]
    . rintro ⟨hpS,y,hyK,j4⟩
      obtain ⟨y',hy'⟩:=z6 p hpS
      have h834:y'=y:=by
       rcases y' with ⟨u',ω',hω'⟩;rcases y with ⟨u,g,hω⟩
       have h44:ω'=g:=by
        have h1:p.2=ω':=(cAg Prod.snd hy').symm;have h2:p.2=g:=(cAg Prod.snd j4).symm;exact h1.symm.trans h2
       have hu':(Q7 d I r hr xi0 (p.1+ᵥp.2)).2=u':=by
        rw[<- hy'];rcases hω' with ⟨⟨b,v₀'⟩,⟨_,_⟩,heq⟩
        have v9:Q7 d I r hr xi0 (q₀+ᵥω')=(b,v₀'):=by
         rw[<- heq,Y2 I r hr xi0 hF]
        have w9:s ω'+ᵥω'=b.1:=by
         simp only[s,v9];have h1:v₀'.1+ᵥb.1=q₀+ᵥω':=heq;rw[show q₀ - v₀'.1=(-v₀'.1)+q₀ by abel,aVd,<- h1,nVV]
        have htv:(s ω'+u'.1)+ᵥω'=fB d I r (b,u'):=by
         change (s ω'+u'.1)+ᵥω'=u'.1+ᵥb.1;rw[add_comm,aVd,w9]
        simp only[C,htv,Y2 I r hr xi0 hF]
       have h844:u'=u:=hu'.symm.trans (cAg Prod.fst j4).symm;exact pEx h844 (sEt h44)
      exact ⟨y,hyK,h834 ▸ hy'⟩
   rw[heq];exact n2.inter (h94 (h752.measurableSet_image.mpr hK))
  set μA:Measure A:=l.comap Subtype.val
  haveI:IsFiniteMeasure μA:=⟨by
   rw[mCm _ sVI (fun s hs=>(meS b9).measurableSet_image.mpr hs) _ msU];exact lt_of_le_of_lt (measure_mono (subset_univ _)) (mLT l univ)⟩
  have h212:MP C ((J0 d r).prod μA) ((volume.prod l).restrict S):=by
   refine ⟨h95,?_⟩;ext K hK;rw[mMp h95 hK,mRs hK,mPS (hK.inter n2),mPS (h95 hK)]
   have h777:μA.map Subtype.val=l.restrict A:=by
    ext E hE;rw[mMp mSb hE,mCm _ sVI (fun t ht=>(meS b9).measurableSet_image.mpr ht)
     _ (mSb hE),mRs hE,image_preimage_eq_inter_range,sRC]
   have h247:∀ g∉A,volume {t | (t,g)∈K∩S}=0:=fun g hω=>by
    have hempty:{t | (t,g)∈K∩S}=∅:=by
     ext t;simp only[mSO,mEF2,iff_false];rintro ⟨_,htS⟩;obtain ⟨⟨_,ω',hω'⟩,heq⟩:=z6 (t,g) htS;have h44:ω'=g:=cAg Prod.snd heq;exact hω (h44 ▸ hω')
    rw[hempty,measure_empty]
   have h18:(fun g=>volume {t | (t,g)∈K∩S})=indicator A (fun g=>volume {t | (t,g)∈K∩S}):=by
    funext g;by_cases h:g∈A
    . rw[iom h]
    . rw[ion h,h247 g h]
   change ∫⁻ y:A,J0 d r ((fun x=>(x,y))⁻¹'(C⁻¹'K)) ∂μA=∫⁻ g:O,volume {t | (t,g)∈K∩S} ∂l;have h499:MBl (fun g:O=>volume {t:Rd d | (t,g)∈K∩S}):=measurable_measure_prodMk_right (hK.inter n2);rw[h18,lIn b9,<- h777,lMp h499 mSb]
   refine lCg fun g=>?_
   have h636:MSt ((fun x:Metric.ball (0:Rd d) r=>(x,g))⁻¹'(C⁻¹'K)):=(h95 hK).preimage (measurable_id.prodMk mCs);rw[J0,mCm _ sVI (fun s hs=>(meS iOB.measurableSet).measurableSet_image.mpr hs)
    _ h636]
   have h160:{t | (t,g.1)∈K∩S}=(fun w:Rd d=>w+(-s g.1))⁻¹'(Subtype.val '' ((fun x:Metric.ball (0:Rd d) r=>(x,g))⁻¹'(C⁻¹'K))):=by
    ext t;simp only[mSO,mPI,mIm,mII]
    constructor
    . rintro ⟨htK,htS⟩
      obtain ⟨⟨u,ω'⟩,heq⟩:=z6 (t,g.1) htS;have h44:ω'=g:=sEt (cAg Prod.snd heq);rw[h44] at heq;refine ⟨u,show C (u,g)∈K by rw[heq];exact htK,?_⟩
      have hf:s g.1+u.1=t:=cAg Prod.fst heq;rw[<- hf];abel
    . rintro ⟨u,huK,heq⟩
      have ht:t=s g.1+u.1:=by rw[heq];abel
      exact ⟨by simpa[C,<- ht] using huK,by simpa[C,<- ht] using c0 (u,g)⟩
   rw[h160,mAR]
  have h332:MemLp (fun y=>v₀ ((C y).1 - a,(C y).2)) 2 ((J0 d r).prod μA):=by
   have h1:MemLp (fun p:(Rd d)×O=>v₀ (p.1 - a,p.2)) 2 (volume.prod l):=((lpM v).ae_eq h169).comp_measurePreserving (Y0 l a);exact (h1.restrict S).comp_measurePreserving h212
  have f1:Integrable (fun y=>v₀ ((C y).1 - a,(C y).2)) ((J0 d r).prod μA):=h332.integrable one_le_two;have h33:∀ (B₂:Set (Metric.ball (0:Rd d) r)) (E:Set A),MSt B₂->MSt E →
   ∫ y in B₂×ˢE,v₀ ((C y).1 - a,(C y).2) ∂((J0 d r).prod μA)=0:=by
   intro B₂ E hB2 hE;set S_E:=C '' (univ×ˢE);have h329:MSt S_E:=h336.measurableSet_image.mpr (msU.prod hE)
   have h685:(volume.prod l) S_E < ⊤:=by
    have hsub:S_E⊆S:=by rintro _ ⟨y,_,rfl⟩;exact c0 y
    have h161:((volume.prod l).restrict S) S_E=(volume.prod l) S_E:=by
     rw[mRs h329,Set.inter_eq_left.mpr hsub]
    rw[<- h161,<- h212.map_eq,mMp h95 h329];exact lt_of_le_of_lt (measure_mono (subset_univ _)) (mLT _ univ)
   have h216:MemLp (indicator S_E (fun _=>(1:KK))) 2 (volume.prod l):=memLp_indicator_const 2 h329 1 (Or.inr h685.ne);set wE:CPH d l:=h216.toLp _
   have h629:∀ m:ℕ,Z7 l I r hF m wE=wE:=by
    intro m
    have h308:∀ c z:Ix d m,(Z5 l I r hF m c z wE:(Rd d)×O->KK) =ᵐ[volume.prod l] fun p=>indicator (Q8 d I r m c) (fun _=>(1:KK)) (p.1+ᵥp.2)*indicator S_E (fun _=>(1:KK)) p:=by
     intro c z;have c9:=Y0 l (Q0 d r m c - Q0 d r m z);filter_upwards[V6 l I r hF m c z wE,c9.quasiMeasurePreserving.ae_eq_comp (cTL h216)] with p h1 h2;simp only[Function.comp_apply] at h2;rw[h1,h2]
     by_cases hα:p.1+ᵥp.2∈Q8 d I r m c
     . rw[iom hα,oMl,oMl]
       have h97:(p.1 - (Q0 d r m c - Q0 d r m z),p.2)∈S_E↔p∈S_E:=by
        rcases hα with ⟨⟨D,u⟩,⟨_,hu⟩,heq⟩;have hu':u.1 - Q0 d r m c+Q0 d r m z∈Z0 d r m z:=(V5 r m c z u.1).mpr hu;set u':Metric.ball (0:Rd d) r:=⟨u.1 - Q0 d r m c+Q0 d r m z,K6 r hr m z hu'⟩
        have n9:Q7 d I r hr xi0 (p.1+ᵥp.2)=(D,u):=by
         rw[<- heq,Y2 I r hr xi0 hF]
        have h244:fB d I r (D,u')=(p.1 - (Q0 d r m c - Q0 d r m z))+ᵥp.2:=by
         change (u.1 - Q0 d r m c+Q0 d r m z)+ᵥD.1=_;have h1':u.1+ᵥD.1=p.1+ᵥp.2:=heq;rw[show u.1 - Q0 d r m c+Q0 d r m z=(-(Q0 d r m c - Q0 d r m z))+u.1 by abel,aVd,h1',vVd];congr 1;abel
        have n8:Q7 d I r hr xi0 ((p.1 - (Q0 d r m c - Q0 d r m z))+ᵥp.2)=(D,u'):=by
         rw[<- h244,Y2 I r hr xi0 hF]
        have h224:(p.1 - (Q0 d r m c - Q0 d r m z)) - u'.1=p.1 - u.1:=by
         simp only[u'];abel
        constructor
        . rintro ⟨⟨u₁,ω₁⟩,⟨_,h576⟩,hp2⟩
          have h44:ω₁.1=p.2:=cAg Prod.snd hp2;have hf:s ω₁.1+u₁.1=p.1 - (Q0 d r m c - Q0 d r m z):=cAg Prod.fst hp2
          have h775:p∈S:=by
           have h862:(p.1 - (Q0 d r m c - Q0 d r m z),p.2)∈S:=hp2 ▸ c0 (u₁,ω₁);refine ⟨⟨(D,u),heq⟩,?_⟩;rw[n9];have h2B:=h862.2;rw[n8,h224] at h2B;exact h2B
          obtain ⟨⟨u₂,ω₂⟩,hφ2⟩:=z6 p h775;have h577:ω₂=ω₁:=sEt ((cAg Prod.snd hφ2).trans h44.symm);exact ⟨(u₂,ω₁),⟨trivial,h576⟩,h577 ▸ hφ2⟩
        . rintro ⟨⟨u₁,ω₁⟩,⟨_,h576⟩,hp1⟩
          have h44:ω₁.1=p.2:=cAg Prod.snd hp1
          have h642:(p.1 - (Q0 d r m c - Q0 d r m z),p.2)∈S:=by
           have h863:p∈S:=hp1 ▸ c0 (u₁,ω₁);refine ⟨⟨(D,u'),h244⟩,?_⟩;rw[n8,h224];have h1B:=h863.2;rwa[n9] at h1B
          obtain ⟨⟨u₂,ω₂⟩,hφ2⟩:=z6 _ h642;have h577:ω₂=ω₁:=sEt ((cAg Prod.snd hφ2).trans h44.symm);exact ⟨(u₂,ω₁),⟨trivial,h576⟩,h577 ▸ hφ2⟩
       by_cases hSE:p∈S_E
       . rw[iom (h97.mpr hSE),iom hSE]
       . rw[ion (mt h97.mp hSE),ion hSE]
     . rw[ion hα,zMl,zMl]
    have k6:∀ {ι:Type} (F:Finset ι) (u:ι->CPH d l),(∑ i∈F,u i:CPH d l) =ᵐ[volume.prod l] fun p=>∑ i∈F,(u i:(Rd d)×O->KK) p:=by
     intro ι F u
     induction F using Finset.cons_induction with
     | empty=>filter_upwards[lpZ KK 2 (volume.prod l)] with p hp;simpa using hp
     | cons i F hi ih =>
      rw[fSC2];filter_upwards[lpA (u i) (∑ j∈F,u j),ih] with p h1 h2;simp only[pAA] at h1;rw[h1,h2,fSC2]
    have t7:=aeA.mpr fun c=>aeA.mpr fun z=>h308 c z
    have p4:∀ᵐ p:(Rd d)×O ∂(volume.prod l),p.1+ᵥp.2∉range (fB d I r) \ ⋃ c:Ix d m,Q8 d I r m c:=by
     set Z:=range (fB d I r) \ ⋃ c:Ix d m,Q8 d I r m c;have b7:MSt Z:=hF.isOpen_range.measurableSet.diff (msI fun c=>W7 I r hF m c)
     have d0:∀ᵐ g ∂l,g∉Z:=by
      rw[aIF];simpa using G0 l I r hd hr hmp hF m
     rw[Measure.ae_prod_iff_ae_ae]
     . exact fEF fun t=>(hmp t).quasiMeasurePreserving.ae d0
     . exact (cVA.measurable b7).compl
    have y9:(Fintype.card (Ix d m):KK)=(2^m:KK)^d:=by simp[Fintype.card_pi]
    have hne:((2^m:KK)^d)≠0:=by positivity
    apply lpE
    have t4:=k6 Finset.univ (fun c:Ix d m =>
     ∑ z:Ix d m,Z5 l I r hF m c z wE)
    have v2:=aeA.mpr fun c =>
     k6 Finset.univ (fun z:Ix d m=>Z5 l I r hF m c z wE)
    filter_upwards[lpS (((2^m:KK)^d)⁻¹) (∑ c:Ix d m,∑ z:Ix d m,Z5 l I r hF m c z wE),t4,v2,t7,cTL h216,p4]
     with p hsmul hout hin hall hwE hnotZ
    have h330:Z7 l I r hF m wE=(((2^m:KK)^d)⁻¹)•∑ c:Ix d m,∑ z:Ix d m,Z5 l I r hF m c z wE:=by
     simp[Z7,Finset.sum_apply]
    rw[h330,show ((((2^m:KK)^d)⁻¹•_:CPH d l):(Rd d)×O->KK) p=(((2^m:KK)^d)⁻¹)*∑ c,∑ z,(Z5 l I r hF m c z wE:(Rd d)×O->KK) p by
     simp only[pSA,sEM] at hsmul;rw[hsmul,hout];congr 1;exact fSC rfl fun c _=>hin c,hwE]
    simp_rw[hall,Finset.sum_const,fCU,nsmul_eq_mul,y9,<- fMS,<- fSM];rw[<- mAs,inv_mul_cancel₀ hne,oMl]
    by_cases hV:p.1+ᵥp.2∈range (fB d I r)
    . have hU:p.1+ᵥp.2∈⋃ c,Q8 d I r m c:=by by_contra h;exact hnotZ ⟨hV,h⟩
      rcases mIU.mp hU with ⟨a0,hα₀⟩;rw[fSS a0]
      . rw[iom hα₀,oMl]
      . intro c _ h109
        exact ion (dLf.mp (B7 I r hr hF m h109.symm) hα₀) _
      . intro h;exact absurd (fMU a0) h
    . have h177:p∉S_E:=fun h=>hV (by rcases h with ⟨y,_,rfl⟩;exact (c0 y).1)
      rw[ion h177,mZr]
   have h853:q wE=wE:=tNH (j7 wE) (by simpa[h629] using tCN);set B_set:Set O:=fB d I r '' (univ×ˢB₂);have h47:MSt B_set:=hF.measurableEmbedding.measurableSet_image.mpr (msU.prod hB2);have h0:=hv (-a) B_set h47 wE;rw[h853] at h0
   have h165:⟪K1 l (-a) (X0 l (indicator B_set (fun _=>(1:KK))) (mCs.indicator h47) 1 zLO (fun g=>by by_cases h:g∈B_set <;> simp[h]) wE),v⟫_KK=⟪X0 l (indicator B_set (fun _=>(1:KK))) (mCs.indicator h47) 1 zLO (fun g=>by by_cases h:g∈B_set <;> simp[h]) wE,K1 l a v⟫_KK:=by
    rw[<- cAR,<- cSA,Q68,nN2]
   rw[h165,iND] at h0
   have h74:(∫ p,⟪(X0 l (indicator B_set (fun _=>(1:KK))) (mCs.indicator h47) 1 zLO (fun g=>by by_cases h:g∈B_set <;> simp[h]) wE:(Rd d)×O->KK) p,(K1 l a v:(Rd d)×O->KK) p⟫_KK ∂(volume.prod l))=∫ y in B₂×ˢE,v₀ ((C y).1 - a,(C y).2) ∂((J0 d r).prod μA):=by
    have h691:(∫ p,⟪(X0 l (indicator B_set (fun _=>(1:KK))) (mCs.indicator h47) 1 zLO (fun g=>by by_cases h:g∈B_set <;> simp[h]) wE:(Rd d)×O->KK) p,(K1 l a v:(Rd d)×O->KK) p⟫_KK ∂(volume.prod l))=∫ p in S,indicator (C '' (B₂×ˢE)) (fun _=>(1:KK)) p*v₀ (p.1 - a,p.2) ∂(volume.prod l):=by
     rw[<- iIn n2]
     refine iCA ?_
     have h296:=Y0 l a;filter_upwards[G8 l (indicator B_set (fun _=>(1:KK))) (mCs.indicator h47) 1 zLO (fun g=>by by_cases h:g∈B_set <;> simp[h]) wE,cTL h216,G3 l a v,h296.quasiMeasurePreserving.ae_eq_comp h169] with p hM hwE hT hvT
     simp only[Function.comp_apply] at hvT;rw[hM,hwE,hT,hvT]
     by_cases hp:p∈S
     . rw[iom hp]
       obtain ⟨y,rfl⟩:=z6 p hp
       have h63:(C y).1+ᵥ(C y).2∈B_set↔y.1∈B₂:=by
        rcases y with ⟨u₂,g,hω⟩;rcases hω with ⟨⟨b,v₀'⟩,⟨_,_⟩,heq⟩
        have v9:Q7 d I r hr xi0 (q₀+ᵥg)=(b,v₀'):=by
         rw[<- heq,Y2 I r hr xi0 hF]
        have w9:s g+ᵥg=b.1:=by
         simp only[s,v9];have h1:v₀'.1+ᵥb.1=q₀+ᵥg:=heq;rw[show q₀ - v₀'.1=(-v₀'.1)+q₀ by abel,aVd,<- h1,nVV]
        have htv:(s g+u₂.1)+ᵥg=fB d I r (b,u₂):=by
         change (s g+u₂.1)+ᵥg=u₂.1+ᵥb.1;rw[add_comm,aVd,w9]
        simp only[C,htv,B_set,mIm,mPr,mUv,true_and];exact ⟨fun ⟨p',hp',he⟩=>by have hu':p'.2=u₂:=cAg Prod.snd (hF.injective he);exact hu' ▸ hp',fun hu=>⟨(b,u₂),hu,rfl⟩⟩
       have h361:C y∈S_E↔y.2∈E:=⟨fun ⟨y',hy',he⟩=>h49 he ▸ hy'.2,fun hy=>⟨y,⟨trivial,hy⟩,rfl⟩⟩;have m8:C y∈C '' (B₂×ˢE)↔y.1∈B₂/\y.2∈E:=⟨fun ⟨y',hy',he⟩=>h49 he ▸ hy',fun hy=>⟨y,hy,rfl⟩⟩
       by_cases h1:y.1∈B₂ <;> by_cases h2:y.2∈E
       . rw[iom (h63.mpr h1),iom (h361.mpr h2),iom (m8.mpr ⟨h1,h2⟩)];simp
       . rw[iom (h63.mpr h1),ion (mt h361.mp h2),ion (mt m8.mp (fun h=>h2 h.2))];simp
       . rw[ion (mt h63.mp h1),ion (mt m8.mp (fun h=>h1 h.1))];simp
       . rw[ion (mt h63.mp h1),ion (mt m8.mp (fun h=>h1 h.1))];simp
     . rw[ion hp]
       have h177:p∉S_E:=fun ⟨y,_,he⟩=>hp (he ▸ c0 y);rw[ion h177,mZr,inner_zero_left]
    have s7:MBl (fun p:(Rd d)×O =>
     indicator (C '' (B₂×ˢE)) (fun _=>(1:KK)) p*v₀ (p.1 - a,p.2)) :=
     (mCs.indicator (h336.measurableSet_image.mpr (hB2.prod hE))).mul (h554.comp ((mFs.sub mCs).prodMk mSn))
    rw[h691,<- h212.map_eq,iMp h95.aemeasurable s7.aestronglyMeasurable];rw[<- iIn (hB2.prod hE)];refine iCA (fEF fun y=>?_);dsimp only
    by_cases hy:y∈B₂×ˢE
    . rw[iom (show C y∈C '' (B₂×ˢE) from ⟨y,hy,rfl⟩),oMl,iom hy]
    . rw[ion (show C y∉C '' (B₂×ˢE) from fun ⟨y',hy',he⟩=>hy (h49 he ▸ hy')),zMl,ion hy]
   rw[<- h74];exact h0
  let PiSys:Set (Set (Metric.ball (0:Rd d) r×A)) :=
   {K | ∃ (B₂:Set (Metric.ball (0:Rd d) r)) (E:Set A),MSt B₂/\MSt E/\K=B₂×ˢE}
  have h𝒫_pi:IsPiSystem PiSys:=by
   rintro _ ⟨B₁,E1,hB1,hE₁,rfl⟩ _ ⟨B₂,E2,hB2,hE2,rfl⟩ _;exact ⟨B₁∩B₂,E1∩E2,hB1.inter hB2,hE₁.inter hE2,prod_inter_prod⟩
  have h𝒫_gen:(inferInstance:MeasurableSpace (Metric.ball (0:Rd d) r×A))=MeasurableSpace.generateFrom PiSys:=by
   rw[<- generateFrom_prod (α:=Metric.ball (0:Rd d) r) (β:=A)]
   refine cAg MeasurableSpace.generateFrom ?_
   ext K;rw[Set.mem_image2]
   constructor
   . rintro ⟨B,hB,E,hE,rfl⟩;exact ⟨B,E,hB,hE,rfl⟩
   . rintro ⟨B,E,hB,hE,rfl⟩;exact ⟨B,hB,E,hE,rfl⟩
  have z1:∀ K,MSt K->∫ y in K,v₀ ((C y).1 - a,(C y).2) ∂((J0 d r).prod μA)=0:=by
   intro K hK
   refine MeasurableSpace.induction_on_inter h𝒫_gen h𝒫_pi (by simp) (by rintro _ ⟨B₂,E,hB2,hE,rfl⟩;exact h33 B₂ E hB2 hE) (fun t ht hti=>by
       have h587:∫ y,v₀ ((C y).1 - a,(C y).2) ∂((J0 d r).prod μA)=0:=by
         simpa using h33 univ univ msU msU
       have hadd:=iAC ht f1
       rw[hti,zero_add,h587] at hadd;exact hadd)
     (fun f j0 hfm hfi=>by rw[iIU hfm j0 f1.integrableOn];rw[tsum_congr hfi,tsum_zero]) K hK
  have h447:∀ᵐ y ∂((J0 d r).prod μA),v₀ ((C y).1 - a,(C y).2)=0:=D6 f1 z1
  have h449:∀ᵐ p ∂((volume.prod l).restrict S),v₀ (p.1 - a,p.2)=0:=by
   rw[<- h212.map_eq];exact (ae_map_iff h95.aemeasurable (mEF (h554.comp ((mFs.sub mCs).prodMk mSn)) mCs)).mpr h447
  filter_upwards[(aeI n2).mp h449] with p hp h1 h2;exact hp ⟨h1,h2⟩
 have hall:∀ᵐ p:(Rd d)×O ∂(volume.prod l),∀ n k:ℕ,(p.1+Z2 d n)+ᵥp.2∈range (fB d I r) → (p.1+Z2 d n) - (Q7 d I r hr xi0 ((p.1+Z2 d n)+ᵥp.2)).2.1 ∈
  Metric.ball (Z2 d k) (r / 2) →
  v₀ p=0:=by
  refine aeA.mpr fun n=>aeA.mpr fun k=>?_
  have w5:=Y0 l (-Z2 d n);have h:=w5.quasiMeasurePreserving.ae (h370 (Z2 d n) (Z2 d k));filter_upwards[h] with p hp h1 h2;simp only[sNA] at hp;have h161:=hp h1 h2;rwa[aSC] at h161
 apply lpE;filter_upwards[h169,hall,lpZ KK 2 (volume.prod l)] with p hv1 hp hv0;rw[hv1,hv0];obtain ⟨s,hs⟩:=h8 p.2;obtain ⟨n,hn⟩:=Q16 d (s - p.1) hr
 have b2:(p.1+Z2 d n)+ᵥp.2∈range (fB d I r):=by
  refine ⟨(⟨s+ᵥp.2,hs⟩,⟨p.1+Z2 d n - s,?_⟩),?_⟩
  . rw[mBl,dZR]
    rwa[show p.1+Z2 d n - s=-(s - p.1 - Z2 d n) by abel,nNg]
  . change (p.1+Z2 d n - s)+ᵥ(s+ᵥp.2)=(p.1+Z2 d n)+ᵥp.2
    rw[vVd,sAC]
 obtain ⟨k,hk⟩:=Q16 d ((p.1+Z2 d n) - (Q7 d I r hr xi0 ((p.1+Z2 d n)+ᵥp.2)).2.1) (half_pos hr);exact hp n k b2 (by simpa[mBl,dEN] using hk)
lemma Q97 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h8:∀ c:O,∃ t:Rd d,t+ᵥc∈I) (hF:IOE (fB d I r))
 {q:CPH d l →L[KK] CPH d l}
 (j7:∀ b,Tendsto (fun m=>Z7 l I r hF m b) atTop (𝓝 (q b))) :
 Submodule.topologicalClosure (Submodule.span KK {v:CPH d l |
  ∃ T∈cpVN d l,∃ w:CPH d l,v=T (q w)})=⊤:=by
 set K:=(Submodule.span KK {v:CPH d l |
  ∃ T∈cpVN d l,∃ w:CPH d l,v=T (q w)}).topologicalClosure
 have d6:Kᗮ=⊥:=by
  rw[Submodule.eq_bot_iff];intro v hv;apply Q12 l I r hd hr xi0 hmp h8 hF j7 v;intro a B hB w;have hT:K1 l a*X0 l (indicator B (fun _=>(1:KK))) (mCs.indicator hB) 1 zLO (fun c=>by by_cases h:c∈B <;> simp[h])∈cpVN d l:=mMm (Q14 l a) (Q21 l _ _ 1 zLO _)
  have q2:K1 l a (X0 l (indicator B (fun _=>(1:KK))) (mCs.indicator hB) 1 zLO (fun c=>by by_cases h:c∈B <;> simp[h]) (q w))∈K:=Submodule.le_topologicalClosure _ (sSS ⟨_,hT,w,rfl⟩);exact (Submodule.inner_right_of_mem_orthogonal q2 hv)
 haveI:K.HasOrthogonalProjection:=Submodule.HasOrthogonalProjection.ofCompleteSpace K
 ext x;simp only[Submodule.mem_top,iff_true];have hsub:x - K.starProjection x∈Kᗮ:=Submodule.sub_starProjection_mem_orthogonal x;rw[d6,Submodule.mem_bot,sub_eq_zero] at hsub;rw[hsub];exact sPM K x
lemma Q92 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h8:∀ c:O,∃ t:Rd d,t+ᵥc∈I) (hF:IOE (fB d I r))
 {q q':CPH d l →L[KK] CPH d l}
 (j7:∀ b,Tendsto (fun m=>Z7 l I r hF m b) atTop (𝓝 (q b)))
 (v4:∀ b,Tendsto (fun m=>Y5 l I r hmp hF m b) atTop (𝓝 (q' b))) :
 Submodule.topologicalClosure (Submodule.span KK {v:CPH d l |
  ∃ T'∈(cpVN d l).commutant,∃ w:CPH d l,v=T' (q' w)})=⊤:=by
 have h508:Q9 l hmp*q*Q9 l hmp=q':=by
  refine cEx0 fun b=>?_
  have h1:=((Q9 l hmp).continuous.tendsto (q (Q9 l hmp b))).comp (j7 (Q9 l hmp b))
  have h2:(fun m=>Q9 l hmp (Z7 l I r hF m (Q9 l hmp b)))=fun m=>Y5 l I r hmp hF m b:=by
   funext m;exact cAg (fun T:CPH d l →L[KK] CPH d l=>T b) (P9 l I r hmp hF m)
  rw[Function.comp_def,h2] at h1;exact tNH (v4 b) h1 |>.symm
 set K:=(Submodule.span KK {v:CPH d l |
  ∃ T'∈(cpVN d l).commutant,∃ w:CPH d l,v=T' (q' w)}).topologicalClosure
 have d6:Kᗮ=⊥:=by
  rw[Submodule.eq_bot_iff];intro v hv
  have hUv:Q9 l hmp v=0:=by
   apply Q12 l I r hd hr xi0 hmp h8 hF j7 (Q9 l hmp v);intro a B hB w;have hT':K9 l hmp a*V0 l (indicator B (fun _=>(1:KK))) (mCs.indicator hB) 1 zLO (fun c=>by by_cases h:c∈B <;> simp[h])∈(cpVN d l).commutant:=mMm (S8 l hmp a) (T5 l _ _ 1 zLO _)
   have q2:K9 l hmp a (V0 l (indicator B (fun _=>(1:KK))) (mCs.indicator hB) 1 zLO (fun c=>by by_cases h:c∈B <;> simp[h]) (q' (Q9 l hmp w)))∈K:=Submodule.le_topologicalClosure _ (sSS ⟨_,hT',Q9 l hmp w,rfl⟩);have h0:⟪K9 l hmp a (V0 l (indicator B (fun _=>(1:KK))) (mCs.indicator hB) 1 zLO (fun c=>by by_cases h:c∈B <;> simp[h]) (q' (Q9 l hmp w))),v⟫_KK=0:=Submodule.inner_right_of_mem_orthogonal q2 hv
   have h851:K9 l hmp a (V0 l (indicator B (fun _=>(1:KK))) (mCs.indicator hB) 1 zLO (fun c=>by by_cases h:c∈B <;> simp[h]) (q' (Q9 l hmp w)))=Q9 l hmp (K1 l a (X0 l (indicator B (fun _=>(1:KK))) (mCs.indicator hB) 1 zLO (fun c=>by by_cases h:c∈B <;> simp[h]) (q w))):=by
    have hsq:=L1 l hmp;have h1:=D1 l hmp a;have h2:=D3 l hmp (indicator B (fun _=>(1:KK))) (mCs.indicator hB) 1 zLO (fun c=>by by_cases h:c∈B <;> simp[h])
    have g3:K9 l hmp a*V0 l (indicator B (fun _=>(1:KK))) (mCs.indicator hB) 1 zLO (fun c=>by by_cases h:c∈B <;> simp[h])*q'*Q9 l hmp=Q9 l hmp*(K1 l a*X0 l (indicator B (fun _=>(1:KK))) (mCs.indicator hB) 1 zLO (fun c=>by by_cases h:c∈B <;> simp[h])*q):=by
     rw[<- h1,<- h2,<- h508];simp only[mAs,<- mAs (Q9 l hmp) (Q9 l hmp),hsq,oMl,mOn]
    exact cAg (fun T:CPH d l →L[KK] CPH d l=>T w) g3
   rw[h851,<- cAR,<- cSA,L9] at h0;exact h0
  have hsq:=cAg (fun T:CPH d l →L[KK] CPH d l=>T v) (L1 l hmp);simpa[ContinuousLinearMap.mul_def,hUv] using hsq.symm
 haveI:K.HasOrthogonalProjection:=Submodule.HasOrthogonalProjection.ofCompleteSpace K
 ext x;simp only[Submodule.mem_top,iff_true];have hsub:x - K.starProjection x∈Kᗮ:=Submodule.sub_starProjection_mem_orthogonal x;rw[d6,Submodule.mem_bot,sub_eq_zero] at hsub;rw[hsub];exact sPM K x
lemma Q32 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)) (q:Rd d):MP (Q4 d I r hr xi0 q) ((tM d l I r).restrict (Q2 d I r q)) ((tM d l I r).restrict (Q2 d I r (-q))):=by
 refine ⟨W3 I r hr xi0 hF q,?_⟩;ext A hA;rw[mMp (W3 I r hr xi0 hF q) hA,mRs (W3 I r hr xi0 hF q hA),mRs hA]
 set E:Set (TG d I) :=
  {o | o.1.2∈Q2 d I r q/\o.1.1=Q3 d I r hr xi0 q o.1.2 ∧
   Q4 d I r hr xi0 q o.1.2∈A}
 have m1:MSt E:=((Z9 I r hF q).measurableSet.preimage (mSn.comp mSb)).inter ((mEF (mFs.comp mSb) ((W8 I r hr xi0 hF q).comp (mSn.comp mSb))).inter ((W3 I r hr xi0 hF q hA).preimage (mSn.comp mSb)))
 have h819:gM d l I r E=tM d l I r ((Q4 d I r hr xi0 q⁻¹'A)∩Q2 d I r q):=by
  rw[J9 l I r hd hr xi0 hmp h6 hF q m1 (fun o hγ=>⟨hγ.1,hγ.2.1⟩)];congr 1;ext a;simp only[mSO,mII,mPI,E];exact ⟨fun ⟨h,_,_,hA'⟩=>⟨hA',h⟩,fun ⟨hA',h⟩=>⟨h,h,trivial,hA'⟩⟩
 set E':Set (TG d I):=Z1 d I⁻¹'E;have h820:MSt E':=(D7 I) m1;have e3:∀ o:TG d I,o∈E' ↔
  o.1.2∈Q2 d I r (-q)/\o.1.1=Q3 d I r hr xi0 (-q) o.1.2/\o.1.2∈A:=by
  intro o;simp only[E',E,mPI,mSO,Z1]
  constructor
  . rintro ⟨hdom,g2,hA'⟩
    have hsp:=Z6 I r hr xi0 hF hdom
    have j3:Q4 d I r hr xi0 q ⟨o.1.1+ᵥo.1.2.1,o.2⟩=o.1.2:=by
     apply sEt;rw[<- hsp.2.2.1,<- g2,nVV]
    refine ⟨j3 ▸ hsp.2.2.2.1,?_,j3 ▸ hA'⟩;have ht:=hsp.2.2.2.2.2;rw[j3] at ht;rw[ht,<- g2,nN2]
  . rintro ⟨p1,h342,hA'⟩
    have z9:=Z6 I r hr xi0 hF p1
    have j3:Q4 d I r hr xi0 (-q) o.1.2=⟨o.1.1+ᵥo.1.2.1,o.2⟩:=by
     apply sEt;rw[<- z9.2.2.1,<- h342]
    have g4:Q4 d I r hr xi0 (-q) o.1.2∈Q2 d I r q:=by
     simpa only [nN2] using z9.2.2.2.1
    refine ⟨j3 ▸ g4,?_,?_⟩
    . have ht:=z9.2.2.2.2.2;simp only[nN2] at ht;rw[<- j3,ht,<- h342]
    . have hm:=z9.2.2.2.2.1;simp only[nN2] at hm;rwa[<- j3,hm]
 have h698:gM d l I r E'=tM d l I r (A∩Q2 d I r (-q)):=by
  rw[J9 l I r hd hr xi0 hmp h6 hF (-q) h820 (fun o hγ=>⟨(e3 o).mp hγ |>.1,(e3 o).mp hγ |>.2.1⟩)];congr 1;ext a;simp only[mSO,mII]
  constructor
  . rintro ⟨h,q2⟩;exact ⟨((e3 _).mp q2).2.2,h⟩
  . rintro ⟨hA',h⟩;exact ⟨h,(e3 _).mpr ⟨h,rfl,hA'⟩⟩
 rw[<- h819,<- h698];exact ((W6 l I r hr xi0 hmp hF).measure_preimage m1.nullMeasurableSet).symm
def Q6 (d:ℕ) {O:Type} [AddAction (Rd d) O] (I:Set O) (r:RR) (q:Rd d):Set O:=fB d I r '' (Q2 d I r q×ˢuniv)
lemma Q90 (hF:IOE (fB d I r)) (q:Rd d):IsOpen (Q6 d I r q):=hF.isOpenMap _ ((Z9 I r hF q).prod isOpen_univ)
lemma W4 (hF:IOE (fB d I r)) (q:Rd d):MSt (Q6 d I r q):=(Q90 I r hF q).measurableSet
def Q5 (d:ℕ) {O:Type} [AddAction (Rd d) O] (I:Set O) (r:RR) (hr:0 < r) (xi0:I) (q:Rd d):(Rd d)×O->(Rd d)×O:=fun p =>
 open Classical in
 if p.2∈Q6 d I r q then (p.1 - Q3 d I r hr xi0 q (Q7 d I r hr xi0 p.2).1,Q3 d I r hr xi0 q (Q7 d I r hr xi0 p.2).1+ᵥp.2)
 else p
lemma Q50 (hr:0 < r) (xi0:I) (hF:IOE (fB d I r)) (q:Rd d):MBl (Q5 d I r hr xi0 q):=by
 classical
 have hV:MSt {p:(Rd d)×O | p.2∈Q6 d I r q}:=(W4 I r hF q).preimage mSn
 have hα:MBl (fun p:(Rd d)×O =>
  Q3 d I r hr xi0 q (Q7 d I r hr xi0 p.2).1) :=
  (W8 I r hr xi0 hF q).comp (mFs.comp ((K3 I r hr xi0 hF).comp mSn))
 exact Measurable.ite hV ((mFs.sub hα).prodMk (cVA.measurable.comp (hα.prodMk mSn)))
  mId
lemma L4 (hr:0 < r) (xi0:I) (hF:IOE (fB d I r)) (q:Rd d) {p:(Rd d)×O} (hp:p.2∈Q6 d I r q):(Q5 d I r hr xi0 q p).2∈Q6 d I r (-q) ∧
 Q7 d I r hr xi0 (Q5 d I r hr xi0 q p).2=(Q4 d I r hr xi0 q (Q7 d I r hr xi0 p.2).1,(Q7 d I r hr xi0 p.2).2) ∧
 (Q5 d I r hr xi0 q p).1+ᵥ(Q5 d I r hr xi0 q p).2=p.1+ᵥp.2 ∧
 Q5 d I r hr xi0 (-q) (Q5 d I r hr xi0 q p)=p:=by
 classical
 rcases hp with ⟨⟨a,u⟩,⟨hξ,_⟩,heq⟩;have j4:Q7 d I r hr xi0 p.2=(a,u):=by rw[<- heq,Y2 I r hr xi0 hF]
 have hsp:=Z6 I r hr xi0 hF hξ
 have p9:Q5 d I r hr xi0 q p=(p.1 - Q3 d I r hr xi0 q a,Q3 d I r hr xi0 q a+ᵥp.2):=by
  simp only[Q5,if_pos (show p.2∈Q6 d I r q from ⟨(a,u),⟨hξ,trivial⟩,heq⟩),j4]
 have h730:Q3 d I r hr xi0 q a+ᵥp.2=fB d I r (Q4 d I r hr xi0 q a,u):=by
  change Q3 d I r hr xi0 q a+ᵥp.2=u.1+ᵥ(Q4 d I r hr xi0 q a).1;rw[<- heq,show fB d I r (a,u)=u.1+ᵥa.1 from rfl,vVd,add_comm,<- vVd,hsp.2.2.1]
 have h115:(Q5 d I r hr xi0 q p).2∈Q6 d I r (-q):=by
  rw[p9,h730];exact ⟨(Q4 d I r hr xi0 q a,u),⟨hsp.2.2.2.1,trivial⟩,rfl⟩
 have h562:Q7 d I r hr xi0 (Q5 d I r hr xi0 q p).2=(Q4 d I r hr xi0 q a,u):=by
  rw[p9,h730,Y2 I r hr xi0 hF]
 refine ⟨h115,by rw[h562,j4],?_,?_⟩
 . rw[p9];dsimp only;rw[vVd,sAC]
 . conv_lhs=>rw[Q5]
   rw[if_pos h115,h562,hsp.2.2.2.2.2,p9];apply pEx
   . dsimp only;abel
   . dsimp only;rw[vVd,neg_add_cancel,zero_vadd]
lemma Y8 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)) (q:Rd d):MP (Q5 d I r hr xi0 q) ((volume.prod l).restrict (univ×ˢQ6 d I r q)) ((volume.prod l).restrict (univ×ˢQ6 d I r (-q))):=by
 classical
 haveI:IsFiniteMeasure (J0 d r):=D2 r hr
 haveI:IsFiniteMeasure (tM d l I r):=⟨J8 l I r hr hF⟩
 have hm:=Q50 I r hr xi0 hF q;have hVq:=W4 I r hF q;have b8:=W4 I r hF (-q)
 let b:O->O:=fun e =>
  if e∈Q6 d I r q then
   Q3 d I r hr xi0 q (Q7 d I r hr xi0 e).1+ᵥe
  else e
 have h94:MBl b:=Measurable.ite hVq (cVA.measurable.comp (((W8 I r hr xi0 hF q).comp (mFs.comp (K3 I r hr xi0 hF))).prodMk mId))
  mId
 have h731:MP b (l.restrict (Q6 d I r q)) (l.restrict (Q6 d I r (-q))):=by
  refine ⟨h94,?_⟩;ext B hB;rw[mMp h94 hB,mRs (h94 hB),mRs hB]
  have z8:(l.comap (fB d I r)).map (fB d I r)=l.restrict (range (fB d I r)):=by
   ext S hS;rw[mMp hF.measurableEmbedding.measurable hS,mCm _ hF.injective (fun s hs=>hF.measurableEmbedding.measurableSet_image.mpr hs)
    _ (hF.measurableEmbedding.measurable hS),mRs hS,image_preimage_eq_inter_range]
  have h309:(b⁻¹'B)∩Q6 d I r q⊆range (fB d I r):=Set.inter_subset_right.trans (by rintro _ ⟨p,_,rfl⟩;exact ⟨p,rfl⟩);have h753:B∩Q6 d I r (-q)⊆range (fB d I r):=Set.inter_subset_right.trans (by rintro _ ⟨p,_,rfl⟩;exact ⟨p,rfl⟩)
  have h1:l ((b⁻¹'B)∩Q6 d I r q)=((tM d l I r).prod (J0 d r)) (fB d I r⁻¹'((b⁻¹'B)∩Q6 d I r q)):=by
   have h161:(l.restrict (range (fB d I r))) ((b⁻¹'B)∩Q6 d I r q)=l ((b⁻¹'B)∩Q6 d I r q):=by
    rw[mRs ((h94 hB).inter hVq),Set.inter_eq_left.mpr h309]
   rw[<- h161,<- z8,mMp hF.measurableEmbedding.measurable ((h94 hB).inter hVq),B4 l I r hd hr hmp hF];rfl
  have h2:l (B∩Q6 d I r (-q))=((tM d l I r).prod (J0 d r)) (fB d I r⁻¹'(B∩Q6 d I r (-q))):=by
   have h161:(l.restrict (range (fB d I r))) (B∩Q6 d I r (-q))=l (B∩Q6 d I r (-q)):=by
    rw[mRs (hB.inter b8),Set.inter_eq_left.mpr h753]
   rw[<- h161,<- z8,mMp hF.measurableEmbedding.measurable (hB.inter b8),B4 l I r hd hr hmp hF];rfl
  rw[h1,h2];have h130:MP (Prod.map (Q4 d I r hr xi0 q) id) (((tM d l I r).restrict (Q2 d I r q)).prod (J0 d r)) (((tM d l I r).restrict (Q2 d I r (-q))).prod (J0 d r)):=(Q32 l I r hd hr xi0 hmp h6 hF q).prod (MeasurePreserving.id _)
  have h71:fB d I r⁻¹'((b⁻¹'B)∩Q6 d I r q)=(Prod.map (Q4 d I r hr xi0 q) id⁻¹'(fB d I r⁻¹'B))∩(Q2 d I r q×ˢuniv):=by
   ext ⟨a,u⟩;simp only[mPI,mII,mPr,mUv,and_true,Prod.map_apply,id_eq];have h137:fB d I r (a,u)∈Q6 d I r q↔a∈Q2 d I r q:=⟨fun ⟨p,hp,he⟩=>by have h1:=cAg Prod.fst (hF.injective he);dsimp only at h1;exact h1 ▸ hp.1,fun h=>⟨(a,u),⟨h,trivial⟩,rfl⟩⟩
   constructor
   . rintro ⟨hB',hV⟩
     have hξ:=h137.mp hV;have hsp:=Z6 I r hr xi0 hF hξ
     have h300:b (fB d I r (a,u))=fB d I r (Q4 d I r hr xi0 q a,u):=by
      simp only[b,if_pos hV,Y2 I r hr xi0 hF];change Q3 d I r hr xi0 q a+ᵥ(u.1+ᵥa.1)=u.1+ᵥ(Q4 d I r hr xi0 q a).1;rw[vVd,add_comm,<- vVd,hsp.2.2.1]
     exact ⟨by rwa[<- h300],hξ⟩
   . rintro ⟨hB',hξ⟩
     have hV:=h137.mpr hξ;have hsp:=Z6 I r hr xi0 hF hξ
     have h300:b (fB d I r (a,u))=fB d I r (Q4 d I r hr xi0 q a,u):=by
      simp only[b,if_pos hV,Y2 I r hr xi0 hF];change Q3 d I r hr xi0 q a+ᵥ(u.1+ᵥa.1)=u.1+ᵥ(Q4 d I r hr xi0 q a).1;rw[vVd,add_comm,<- vVd,hsp.2.2.1]
     exact ⟨by rwa[h300],hV⟩
  have h764:fB d I r⁻¹'(B∩Q6 d I r (-q))=(fB d I r⁻¹'B)∩(Q2 d I r (-q)×ˢuniv):=by
   ext ⟨a,u⟩;simp only[mPI,mII,mPr,mUv,and_true]
   exact and_congr_right fun _ =>
    ⟨fun ⟨p,hp,he⟩=>by have h1:=cAg Prod.fst (hF.injective he);dsimp only at h1;exact h1 ▸ hp.1,fun h=>⟨(a,u),⟨h,trivial⟩,rfl⟩⟩
  rw[h71,h764,<- mRs ((hF.measurableEmbedding.measurable hB).preimage h130.measurable),<- mRs (hF.measurableEmbedding.measurable hB),<- mRU (Q2 d I r q),<- mRU (Q2 d I r (-q))];exact h130.measure_preimage (hF.measurableEmbedding.measurable hB).nullMeasurableSet
 refine ⟨hm,?_⟩;ext E hE;rw[mMp hm hE,mRs (hm hE),mRs hE,mPS ((hm hE).inter (msU.prod hVq)),mPS (hE.inter (msU.prod b8))]
 have h607:∀ e∉Q6 d I r q,volume ((fun t=>(t,e))⁻¹'(Q5 d I r hr xi0 q⁻¹'E∩univ×ˢQ6 d I r q))=0:=by
  intro e hω;have:(fun t=>(t,e))⁻¹'(Q5 d I r hr xi0 q⁻¹'E∩univ×ˢQ6 d I r q)=∅:=by
   ext t;simp[hω]
  rw[this,measure_empty]
 have h606:∀ e∉Q6 d I r (-q),volume ((fun t=>(t,e))⁻¹'(E∩univ×ˢQ6 d I r (-q)))=0:=by
  intro e hω;have:(fun t=>(t,e))⁻¹'(E∩univ×ˢQ6 d I r (-q))=∅:=by
   ext t;simp[hω]
  rw[this,measure_empty]
 have h786:(fun e=>volume ((fun t=>(t,e))⁻¹'(Q5 d I r hr xi0 q⁻¹'E∩univ×ˢQ6 d I r q)))=indicator (Q6 d I r q) (fun e=>volume ((fun t=>(t,e))⁻¹'(Q5 d I r hr xi0 q⁻¹'E∩univ×ˢQ6 d I r q))):=by
  funext e;by_cases h:e∈Q6 d I r q
  . rw[iom h]
  . rw[ion h,h607 e h]
 have h785:(fun e=>volume ((fun t=>(t,e))⁻¹'(E∩univ×ˢQ6 d I r (-q))))=indicator (Q6 d I r (-q)) (fun e=>volume ((fun t=>(t,e))⁻¹'(E∩univ×ˢQ6 d I r (-q)))):=by
  funext e;by_cases h:e∈Q6 d I r (-q)
  . rw[iom h]
  . rw[ion h,h606 e h]
 rw[h786,h785,lIn hVq,lIn b8,<- h731.map_eq];have h877:MBl (fun e:O=>volume ((fun t=>(t,e))⁻¹'(E∩univ×ˢQ6 d I r (-q)))):=measurable_measure_prodMk_right (hE.inter (msU.prod b8));rw[lMp h877 h94]
 refine setLIntegral_congr_fun hVq fun e hω=>?_
 set c:=Q3 d I r hr xi0 q (Q7 d I r hr xi0 e).1
 have h600:b e∈Q6 d I r (-q):=by
  have hsp:=L4 I r hr xi0 hF q (p:=(0,e)) hω;simpa[b,Q5,if_pos hω] using hsp.1
 have h621:(fun t=>(t,e))⁻¹'(Q5 d I r hr xi0 q⁻¹'E∩univ×ˢQ6 d I r q)=(fun t=>t+(-c))⁻¹'((fun t=>(t,b e))⁻¹'(E∩univ×ˢQ6 d I r (-q))):=by
  ext t;simp only[mPI,mII,mPr,mUv,true_and,hω,h600,and_true];simp only[Q5,b,if_pos hω,c,sAN]
 rw[h621,mAR]
lemma K2 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)) (q:Rd d) (f:I->KK) (h7:MBl f) (C:RR) (hC:0<=C) (h9:∀ a,‖f a‖<=C) (b:CPH d l):MemLp (indicator (univ×ˢQ6 d I r q) (fun p:(Rd d)×O =>
 f (Q7 d I r hr xi0 p.2).1*b (Q5 d I r hr xi0 q p)))
 2 (volume.prod l):=by
 have hVq:MSt ((univ:Set (Rd d))×ˢQ6 d I r q):=msU.prod (W4 I r hF q);have p6:=Y8 l I r hd hr xi0 hmp h6 hF q;have h31:MemLp (fun p=>b (Q5 d I r hr xi0 q p)) 2 ((volume.prod l).restrict (univ×ˢQ6 d I r q)):=((lpM b).restrict (univ×ˢQ6 d I r (-q))).comp_measurePreserving p6
 have h389:MemLp (fun p:(Rd d)×O =>
  f (Q7 d I r hr xi0 p.2).1*b (Q5 d I r hr xi0 q p)) 2
  ((volume.prod l).restrict (univ×ˢQ6 d I r q)):=by
  refine (h31.const_mul (C:KK)).norm.mono' (((h7.comp (mFs.comp ((K3 I r hr xi0 hF).comp mSn))).aestronglyMeasurable).mul
   h31.1) ?_
  filter_upwards with p;rw[nML,nML,Complex.norm_of_nonneg hC];exact mLR (h9 _) (nNN _)
 exact (memLp_indicator_iff_restrict hVq).mpr h389
def X7 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)) (q:Rd d) (f:I->KK) (h7:MBl f) (C:RR) (hC:0<=C) (h9:∀ a,‖f a‖<=C):CPH d l →L[KK] CPH d l:=LinearMap.mkContinuous
 { toFun:=fun b=>(K2 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 b).toLp _
   map_add':=fun ψ₁ ψ₂=>by
     have p6:=Y8 l I r hd hr xi0 hmp h6 hF q;have hVq:MSt ((univ:Set (Rd d))×ˢQ6 d I r q):=msU.prod (W4 I r hF q);have h517:∀ᵐ p ∂((volume.prod l).restrict (univ×ˢQ6 d I r q)),((ψ₁+ψ₂:CPH d l):(Rd d)×O->KK) (Q5 d I r hr xi0 q p)=ψ₁ (Q5 d I r hr xi0 q p)+ψ₂ (Q5 d I r hr xi0 q p):=p6.quasiMeasurePreserving.ae (aeR (lpA ψ₁ ψ₂));apply lpE;filter_upwards[cTL (K2 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 (ψ₁+ψ₂)),cTL (K2 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 ψ₁),cTL (K2 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 ψ₂),lpA ((K2 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 ψ₁).toLp _) ((K2 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 ψ₂).toLp _),(aeI hVq).mp h517] with p h1 h2 h3 h4 h5;simp only[pAA] at h4;rw[h1,h4,h2,h3]
     by_cases hp:p∈univ×ˢQ6 d I r q
     . rw[iom hp,iom hp,iom hp,h5 hp,mul_add]
     . rw[ion hp,ion hp,ion hp,add_zero]
   map_smul':=fun c b=>by
     have p6:=Y8 l I r hd hr xi0 hmp h6 hF q;have hVq:MSt ((univ:Set (Rd d))×ˢQ6 d I r q):=msU.prod (W4 I r hF q);have h620:∀ᵐ p ∂((volume.prod l).restrict (univ×ˢQ6 d I r q)),((c•b:CPH d l):(Rd d)×O->KK) (Q5 d I r hr xi0 q p)=c*b (Q5 d I r hr xi0 q p):=p6.quasiMeasurePreserving.ae (aeR (lpS c b));apply lpE;filter_upwards[cTL (K2 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 (c•b)),cTL (K2 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 b),lpS c ((K2 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 b).toLp _),(aeI hVq).mp h620] with p h1 h2 h3 h4;simp only[rIA2,pSA,sEM] at h3 ⊢;rw[h1,h3,h2]
     by_cases hp:p∈univ×ˢQ6 d I r q
     . rw[iom hp,iom hp,h4 hp];ring
     . rw[ion hp,ion hp,mZr] }
 C
 (fun b=>by
  simp only[lCM,aCM];have hVq:MSt ((univ:Set (Rd d))×ˢQ6 d I r q):=msU.prod (W4 I r hF q);have b8:MSt ((univ:Set (Rd d))×ˢQ6 d I r (-q)):=msU.prod (W4 I r hF (-q));have p6:=Y8 l I r hd hr xi0 hmp h6 hF q
  have hsq:‖(K2 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 b).toLp _‖^2 ≤ (C*‖b‖)^2:=by
   rw[mPw,J3 ((K2 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 b).toLp _),J3 b]
   have h1:∫ p,‖((K2 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 b).toLp _:(Rd d)×O->KK) p‖^2 ∂(volume.prod l)=∫ p in univ×ˢQ6 d I r q,‖f (Q7 d I r hr xi0 p.2).1*b (Q5 d I r hr xi0 q p)‖^2 ∂(volume.prod l):=by
    rw[<- iIn hVq];refine iCA ((cTL (K2 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 b)).mono fun p hp=>?_);dsimp only;rw[hp]
    by_cases h:p∈univ×ˢQ6 d I r q
    . rw[iom h,iom h]
    . rw[ion h,ion h,nS0,zP2 tN2]
   have h199:Integrable (fun p=>‖(b:(Rd d)×O->KK) (Q5 d I r hr xi0 q p)‖^2) ((volume.prod l).restrict (univ×ˢQ6 d I r q)):=((((lpM b).restrict (univ×ˢQ6 d I r (-q))).comp_measurePreserving p6).norm).integrable_sq
   have f4:∫ p in univ×ˢQ6 d I r q,‖(b:(Rd d)×O->KK) (Q5 d I r hr xi0 q p)‖^2 ∂(volume.prod l)=∫ p in univ×ˢQ6 d I r (-q),‖(b:(Rd d)×O->KK) p‖^2 ∂(volume.prod l):=by
    have h799:AEStronglyMeasurable (fun p=>‖(b:(Rd d)×O->KK) p‖^2) (Measure.map (Q5 d I r hr xi0 q) ((volume.prod l).restrict (univ×ˢQ6 d I r q))):=by
     rw[p6.map_eq];exact ((aSM b).norm.pow 2).mono_measure mIn
    rw[<- p6.map_eq,iMp p6.measurable.aemeasurable h799]
   rw[h1];have h2:∫ p in univ×ˢQ6 d I r q,‖f (Q7 d I r hr xi0 p.2).1*b (Q5 d I r hr xi0 q p)‖^2 ∂(volume.prod l) ≤
    C^2*∫ p in univ×ˢQ6 d I r q,‖(b:(Rd d)×O->KK) (Q5 d I r hr xi0 q p)‖^2 ∂(volume.prod l):=by
    rw[<- iCM];refine iMA ((((K2 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 b).restrict _).ae_eq (aRF hVq fun p hp=>iom hp _)).norm.integrable_sq) (h199.const_mul (C^2)) (fEF fun p=>?_);dsimp only;rw[nML,mPw];exact mLR (pLE (nNN _) (h9 _) 2) (sNN _)
   calc _<=C^2*∫ p in univ×ˢQ6 d I r q,
         ‖(b:(Rd d)×O->KK) (Q5 d I r hr xi0 q p)‖^2 ∂(volume.prod l):=h2
     _=C^2*∫ p in univ×ˢQ6 d I r (-q),‖(b:(Rd d)×O->KK) p‖^2 ∂(volume.prod l):=by
         rw[f4]
     _<=C^2*∫ p,‖(b:(Rd d)×O->KK) p‖^2 ∂(volume.prod l):=mLL (setIntegral_le_integral (((lpM b).norm).integrable_sq) (fEF fun _=>sNN _)) (sNN C)
  nlinarith [nNN ((K2 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 b).toLp _),mNN hC (nNN b)])
lemma V9 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)) (q:Rd d) (f:I->KK) (h7:MBl f) (C:RR) (hC:0<=C) (h9:∀ a,‖f a‖<=C) (b:CPH d l):(X7 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 b:(Rd d)×O->KK) =ᵐ[volume.prod l]
 indicator (univ×ˢQ6 d I r q) (fun p:(Rd d)×O=>f (Q7 d I r hr xi0 p.2).1*b (Q5 d I r hr xi0 q p)) :=
 cTL (K2 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 b)
lemma S6 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)) (q:Rd d) (f:I->KK) (h7:MBl f) (C:RR) (hC:0<=C) (h9:∀ a,‖f a‖<=C):star (X7 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9)=X7 l I r hd hr xi0 hmp h6 hF (-q) (indicator (Q2 d I r (-q)) (fun b=>star (f (Q4 d I r hr xi0 (-q) b)))) ((cSt.measurable.comp (h7.comp (W3 I r hr xi0 hF (-q)))).indicator (Z9 I r hF (-q)).measurableSet)
 C hC (fun b=>by by_cases h:b∈Q2 d I r (-q) <;> simp[h,h9,hC]):=by
 symm
 rw[cSA,cEA];intro x y;rw[iND,iND];set fStar:I->KK:=indicator (Q2 d I r (-q)) (fun b=>star (f (Q4 d I r hr xi0 (-q) b)));have s6:MBl fStar:=(cSt.measurable.comp (h7.comp (W3 I r hr xi0 hF (-q)))).indicator (Z9 I r hF (-q)).measurableSet
 have p5:∀ b,‖fStar b‖<=C:=fun b=>by
  by_cases h:b∈Q2 d I r (-q) <;> simp[fStar,h,h9,hC]
 have hVq:MSt ((univ:Set (Rd d))×ˢQ6 d I r q):=msU.prod (W4 I r hF q);have b8:MSt ((univ:Set (Rd d))×ˢQ6 d I r (-q)):=msU.prod (W4 I r hF (-q));have p6:=Y8 l I r hd hr xi0 hmp h6 hF q;have hL:(fun p=>⟪(X7 l I r hd hr xi0 hmp h6 hF (-q) fStar s6 C hC p5 x:(Rd d)×O->KK) p,(y:(Rd d)×O->KK) p⟫_KK) =ᵐ[volume.prod l]
  indicator (univ×ˢQ6 d I r (-q)) (fun p=>f (Q4 d I r hr xi0 (-q) (Q7 d I r hr xi0 p.2).1)*star (x (Q5 d I r hr xi0 (-q) p))*y p):=by
  filter_upwards[V9 l I r hd hr xi0 hmp h6 hF (-q) fStar s6 C hC p5 x] with p hp;rw[hp]
  by_cases h:p∈univ×ˢQ6 d I r (-q)
  . rw[iom h,iom h,rIA]
    have hdom:(Q7 d I r hr xi0 p.2).1∈Q2 d I r (-q):=by
     rcases h.2 with ⟨⟨a,u⟩,⟨hξ,_⟩,heq⟩;rw[<- heq,Y2 I r hr xi0 hF];exact hξ
    simp only[fStar,iom hdom,sR1,sMl2,sSt];ring
  . simp[ion h]
 have hR:(fun p=>⟪(x:(Rd d)×O->KK) p,(X7 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 y:(Rd d)×O->KK) p⟫_KK) =ᵐ[volume.prod l]
  indicator (univ×ˢQ6 d I r q) (fun p=>f (Q7 d I r hr xi0 p.2).1*star (x p)*y (Q5 d I r hr xi0 q p)):=by
  filter_upwards[V9 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 y] with p hp;rw[hp]
  by_cases h:p∈univ×ˢQ6 d I r q
  . rw[iom h,iom h,rIA];simp only[sR1];ring
  . simp[ion h]
 rw[iCA hL,iCA hR,iIn b8,iIn hVq]
 set g:(Rd d)×O->KK:=fun p =>
  f (Q4 d I r hr xi0 (-q) (Q7 d I r hr xi0 p.2).1)*star (x (Q5 d I r hr xi0 (-q) p))*y p
 have h498:AEStronglyMeasurable g ((volume.prod l).restrict (univ×ˢQ6 d I r (-q))):=by
  have h773:=Y8 l I r hd hr xi0 hmp h6 hF (-q)
  have h451:AEStronglyMeasurable (fun p=>star ((x:(Rd d)×O->KK) (Q5 d I r hr xi0 (-q) p))) ((volume.prod l).restrict (univ×ˢQ6 d I r (-q))):=cSt.comp_aestronglyMeasurable (((aSM x).mono_measure mIn).comp_quasiMeasurePreserving
   h773.quasiMeasurePreserving)
  exact ((h7.comp ((W3 I r hr xi0 hF (-q)).comp (mFs.comp ((K3 I r hr xi0 hF).comp mSn)))).aestronglyMeasurable.mul
   h451).mul ((aSM y).mono_measure mIn)
 rw[<- p6.map_eq,iMp p6.measurable.aemeasurable (p6.map_eq.symm ▸ h498)]
 refine setIntegral_congr_fun hVq fun p hp=>?_
 have hsp:=L4 I r hr xi0 hF q hp.2
 have hdom:(Q7 d I r hr xi0 p.2).1∈Q2 d I r q:=by
  rcases hp.2 with ⟨⟨a,u⟩,⟨hξ,_⟩,heq⟩;rw[<- heq,Y2 I r hr xi0 hF];exact hξ
 have hb:=Z6 I r hr xi0 hF hdom;simp only[g,hsp.2.1,hsp.2.2.2,hb.2.2.2.2.1]
lemma T3 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)) (q:Rd d) (f:I->KK) (h7:MBl f) (C:RR) (hC:0<=C) (h9:∀ b,‖f b‖<=C):∀ T∈cpG d l,T*X7 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9=X7 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9*T:=by
 have p6:=Y8 l I r hd hr xi0 hmp h6 hF q;have hVq:MSt ((univ:Set (Rd d))×ˢQ6 d I r q):=msU.prod (W4 I r hF q);rintro T (⟨g,j6,⟨Cg,hCg⟩,hTg⟩ | ⟨a,hTa⟩)
 . refine cEx0 fun c=>lpE ?_
   have h327:∀ᵐ p ∂((volume.prod l).restrict (univ×ˢQ6 d I r q)),(T c:(Rd d)×O->KK) (Q5 d I r hr xi0 q p)=g ((Q5 d I r hr xi0 q p).1+ᵥ(Q5 d I r hr xi0 q p).2)*c (Q5 d I r hr xi0 q p):=p6.quasiMeasurePreserving.ae (aeR (hTg c));filter_upwards[hTg (X7 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 c),V9 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 c,V9 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 (T c),(aeI hVq).mp h327] with p h1 h2 h3 h4;simp only[ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply] at h1 ⊢;rw[h1,h2,h3]
   by_cases hp:p∈univ×ˢQ6 d I r q
   . rw[iom hp,iom hp,h4 hp,(L4 I r hr xi0 hF q hp.2).2.2.1];ring
   . rw[ion hp,ion hp,mZr]
 . refine cEx0 fun c=>lpE ?_
   have h296:=Y0 l a;have h327:∀ᵐ p ∂((volume.prod l).restrict (univ×ˢQ6 d I r q)),(T c:(Rd d)×O->KK) (Q5 d I r hr xi0 q p)=c ((Q5 d I r hr xi0 q p).1 - a,(Q5 d I r hr xi0 q p).2):=p6.quasiMeasurePreserving.ae (aeR (hTa c));filter_upwards[hTa (X7 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 c),h296.quasiMeasurePreserving.ae_eq_comp (V9 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 c),V9 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 (T c),(aeI hVq).mp h327] with p h1 h2 h3 h4;simp only[ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,Function.comp_apply] at h1 h2 ⊢;rw[h1,h2,h3]
   by_cases hp:p.2∈Q6 d I r q
   . have hp1:(p.1 - a,p.2)∈univ×ˢQ6 d I r q:=⟨trivial,hp⟩
     have hp2:p∈univ×ˢQ6 d I r q:=⟨trivial,hp⟩;rw[iom hp1,iom hp2,h4 hp2];congr 2;simp only[Q5,if_pos hp];apply pEx <;> [abel;rfl]
   . have hp1:(p.1 - a,p.2)∉univ×ˢQ6 d I r q:=fun h=>hp h.2
     have hp2:p∉univ×ˢQ6 d I r q:=fun h=>hp h.2;rw[ion hp1,ion hp2]
lemma Q38 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)) (q:Rd d) (f:I->KK) (h7:MBl f) (C:RR) (hC:0<=C) (h9:∀ a,‖f a‖<=C):X7 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9∈(cpVN d l).commutant:=by
 refine V4 (T3 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9) ?_
 rw[S6];exact T3 l I r hd hr xi0 hmp h6 hF (-q) _ _ C hC _
lemma S9 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)) (q:Rd d) (f:I->KK) (h7:MBl f) (C:RR) (hC:0<=C) (h9:∀ a,‖f a‖<=C) (b:GH d l I r):X7 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 (W9 l I r hr xi0 hF b)=W9 l I r hr xi0 hF (W2 l I r hr xi0 hmp hF (V1 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9) b):=by
 classical
 have h687:(W2 l I r hr xi0 hmp hF (V1 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9) b:TG d I->KK) =ᵐ[gM d l I r] fun o =>
  if h:o.1.2∈Q2 d I r q then
   f o.1.2*b ⟨(o.1.1 - Q3 d I r hr xi0 q o.1.2,Q4 d I r hr xi0 q o.1.2),by
    rw[<- (Z6 I r hr xi0 hF h).2.2.1,vVd,sAC];exact o.2⟩
  else 0:=by
  have s3:=W6 l I r hr xi0 hmp hF;set T:=V1 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9;set fStar:I->KK:=indicator (Q2 d I r (-q)) (fun c=>star (f (Q4 d I r hr xi0 (-q) c)));have s6:MBl fStar:=(cSt.measurable.comp (h7.comp (W3 I r hr xi0 hF (-q)))).indicator (Z9 I r hF (-q)).measurableSet
  have p5:∀ c,‖fStar c‖<=C:=fun c=>by
   by_cases h:c∈Q2 d I r (-q) <;> simp[fStar,h,h9,hC]
  have h617:star T=V1 l I r hd hr xi0 hmp h6 hF (-q) fStar s6 C hC p5:=R4 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9;have h1:=G4 l I r hr xi0 hmp hF ((star T) (K5 l I r hr xi0 hmp hF b));have h707:((star T) (K5 l I r hr xi0 hmp hF b):TG d I->KK) =ᵐ[gM d l I r]
   indicator (Q1 d I⁻¹'Q2 d I r (-(-q))) (fun o=>fStar (Q4 d I r hr xi0 (-(-q)) (Q1 d I o))*K5 l I r hr xi0 hmp hF b (Z4 I r hr xi0 hF (-q) o)):=by
   rw[h617];exact B2 l I r hd hr xi0 hmp h6 hF (-q) fStar s6 C hC p5 (K5 l I r hr xi0 hmp hF b)
  have h2:=s3.quasiMeasurePreserving.ae_eq_comp h707;have h202:∀ Z:Set (TG d I),MSt Z->gM d l I r Z=0 →
   gM d l I r {o:TG d I |
    ∃ h:o.1.2∈Q2 d I r q,(⟨(o.1.1 - Q3 d I r hr xi0 q o.1.2,Q4 d I r hr xi0 q o.1.2),by
     rw[<- (Z6 I r hr xi0 hF h).2.2.1,vVd,sAC];exact o.2⟩ :
     TG d I)∈Z}=0:=by
   intro Z hZ hZ0;have w0:=J7 I r hF;have q8:MEm (Subtype.val:FBG d I r->(Rd d)×O):=meS w0;have k3:=X3 I r hr xi0 hF;have k9:((volume (Metric.ball (0:Rd d) r))^2)⁻¹≠0:=ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (X9 hr))
   have h519:(volume.prod l) (Subtype.val '' (fBR d I r⁻¹'Z))=0:=by
    rw[gM,groupoidMeasure,mSm,sEM,mMp k3 hZ,mCm _ sVI (fun s hs=>q8.measurableSet_image.mpr hs)
     _ (k3 hZ)] at hZ0
    exact (mul_eq_zero.mp hZ0).resolve_left k9
   set W_set:Set (TG d I) :=
    {o:TG d I | ∃ h:o.1.2∈Q2 d I r q,(⟨(o.1.1 - Q3 d I r hr xi0 q o.1.2,Q4 d I r hr xi0 q o.1.2),by
     rw[<- (Z6 I r hr xi0 hF h).2.2.1,vVd,sAC];exact o.2⟩ :
     TG d I)∈Z}
   have h677:Subtype.val '' (fBR d I r⁻¹'W_set)⊆(Q5 d I r hr xi0 q⁻¹'(Subtype.val '' (fBR d I r⁻¹'Z)))∩(univ×ˢQ6 d I r q):=by
    rintro p ⟨⟨p',hp'⟩,q2,rfl⟩;rcases q2 with ⟨hdom,h219⟩
    have h354:(Q7 d I r hr xi0 p'.2).1∈Q2 d I r q:=by
     have heq:=Y9 I r hr xi0 hF ⟨p',hp'⟩;have h2:(fBR d I r ⟨p',hp'⟩).1.2=(Q7 d I r hr xi0 p'.2).1:=cAg Prod.snd heq;rwa[<- h2]
    have h96:p'.2∈Q6 d I r q:=⟨Q7 d I r hr xi0 p'.2,⟨h354,trivial⟩,J5 I r hr xi0 hp'.1⟩;have hsp:=L4 I r hr xi0 hF q h96
    have h593:Q5 d I r hr xi0 q p'∈W1 d I r:=⟨⟨Q7 d I r hr xi0 (Q5 d I r hr xi0 q p').2,J5 I r hr xi0 (by rcases hsp.1 with ⟨x,_,hx⟩;exact ⟨x,hx⟩)⟩,
     by rw[hsp.2.2.1];exact hp'.2⟩
    refine ⟨⟨⟨Q5 d I r hr xi0 q p',h593⟩,?_,rfl⟩,⟨trivial,h96⟩⟩
    show fBR d I r ⟨Q5 d I r hr xi0 q p',h593⟩∈Z
    convert h219 using 1
    apply sEt;have h106:=Y9 I r hr xi0 hF ⟨Q5 d I r hr xi0 q p',h593⟩;have n6:=Y9 I r hr xi0 hF ⟨p',hp'⟩;apply pEx
    . dsimp only
      rw[cAg Prod.fst h106,cAg Prod.fst n6,cAg Prod.snd n6];dsimp only;rw[hsp.2.1,hsp.2.2.1];simp only[Q5,if_pos h96];abel
    . dsimp only
      rw[cAg Prod.snd h106,cAg Prod.snd n6];dsimp only;rw[hsp.2.1]
   have p6:=Y8 l I r hd hr xi0 hmp h6 hF q
   have h261:(volume.prod l) (Subtype.val '' (fBR d I r⁻¹'W_set))=0:=by
    refine mMN h677 ?_
    have hZm:MSt (Subtype.val '' (fBR d I r⁻¹'Z)):=q8.measurableSet_image.mpr (k3 hZ);rw[<- mRs (p6.measurable hZm),p6.measure_preimage hZm.nullMeasurableSet,mRs hZm];exact mMN inter_subset_left h519
   have h725:MSt W_set:=by
    let g:TG d I->(Rd d)×I:=fun o =>
     (o.1.1 - Q3 d I r hr xi0 q o.1.2,Q4 d I r hr xi0 q o.1.2)
    have j6:MBl g:=((mFs.comp mSb).sub ((W8 I r hr xi0 hF q).comp (mSn.comp mSb))).prodMk ((W3 I r hr xi0 hF q).comp (mSn.comp mSb));have n3:MSt {p:(Rd d)×I | p.1+ᵥp.2.1∈I}:=h6.measurableSet.preimage (cVA.measurable.comp (mFs.prodMk (mSb.comp mSn)));have h668:MSt (Subtype.val '' Z):=(meS n3).measurableSet_image.mpr hZ
    have h893:W_set=((fun o:TG d I=>o.1.2)⁻¹'Q2 d I r q)∩(g⁻¹'(Subtype.val '' Z)):=by
     ext o;simp only[W_set,mSO,mII,mPI,mIm]
     constructor
     . rintro ⟨hdom,h219⟩
       exact ⟨hdom,⟨_,h219,rfl⟩⟩
     . rintro ⟨hdom,⟨γ',h219,hEq⟩⟩
       refine ⟨hdom,?_⟩
       have:γ'=⟨g o,by
        dsimp only[g]
        rw[<- (Z6 I r hr xi0 hF hdom).2.2.1,vVd,sAC];exact o.2⟩ :=
        sEt hEq
       rwa[<- this]
    rw[h893];exact ((Z9 I r hF q).measurableSet.preimage (mSn.comp mSb)).inter (j6 h668)
   rw[gM,groupoidMeasure,mSm,sEM,mMp k3 h725,mCm _ sVI (fun s hs=>q8.measurableSet_image.mpr hs)
    _ (k3 h725),h261,mZr]
  have h693:∀ᵐ o ∂(gM d l I r),(K5 l I r hr xi0 hmp hF b:TG d I->KK) (Z1 d I o)=star (b o):=by
   filter_upwards[s3.quasiMeasurePreserving.ae_eq_comp (G4 l I r hr xi0 hmp hF b)] with o hγ;simp only[Function.comp_apply,V3 I o] at hγ;exact hγ
  obtain ⟨Z,h801,hZm,hZ0⟩:=eIS (ae_iff.mp h693)
  have h3:∀ᵐ o ∂(gM d l I r),∀ h:o.1.2∈Q2 d I r q,(K5 l I r hr xi0 hmp hF b:TG d I->KK) (Z1 d I ⟨(o.1.1 - Q3 d I r hr xi0 q o.1.2,Q4 d I r hr xi0 q o.1.2),by
   rw[<- (Z6 I r hr xi0 hF h).2.2.1,vVd,sAC];exact o.2⟩) =
   star (b ⟨(o.1.1 - Q3 d I r hr xi0 q o.1.2,Q4 d I r hr xi0 q o.1.2),by
    rw[<- (Z6 I r hr xi0 hF h).2.2.1,vVd,sAC];exact o.2⟩):=by
   rw[aIF];refine mMN ?_ (h202 Z hZm hZ0);intro o hnot
   push Not at hnot
   rcases hnot with ⟨hdom,hne⟩;exact ⟨hdom,h801 hne⟩
  rw[B9];filter_upwards[h1,h2,h3] with o h1γ h2γ h3γ;simp only[Function.comp_apply] at h2γ;rw[h1γ,h2γ]
  have hrg:Q1 d I (Z1 d I o)=o.1.2:=by
   apply sEt;change (-o.1.1)+ᵥ(o.1.1+ᵥo.1.2.1)=o.1.2.1;rw[nVV]
  by_cases hdom:o.1.2∈Q2 d I r q
  . have q2:Z1 d I o∈Q1 d I⁻¹'Q2 d I r (-(-q)):=by
     simpa[mPI,hrg,nN2] using hdom
    rw[iom q2,dif_pos hdom];have hsp:=Z6 I r hr xi0 hF hdom
    have hfS:fStar (Q4 d I r hr xi0 (-(-q)) (Q1 d I (Z1 d I o)))=star (f o.1.2):=by
     simp only[fStar,nN2,hrg,iom hsp.2.2.2.1,hsp.2.2.2.2.1]
    have c4:Z4 I r hr xi0 hF (-q) (Z1 d I o)=Z1 d I ⟨(o.1.1 - Q3 d I r hr xi0 q o.1.2,Q4 d I r hr xi0 q o.1.2),by
     rw[<- hsp.2.2.1,vVd,sAC];exact o.2⟩:=by
     have hls:=Y7 I r hr xi0 hF (-q) (o:=Z1 d I o) (by simpa[hrg,nN2] using hdom);apply sEt;rw[hls.1,hrg];simp only[Z1,nN2];apply pEx
     . dsimp only;abel
     . apply sEt;dsimp only;rw[<- hsp.2.2.1,vVd,sAC]
    rw[hfS,c4,h3γ hdom,sMl,sSt,sSt,mul_comm]
  . have hnot:Z1 d I o∉Q1 d I⁻¹'Q2 d I r (-(-q)):=by
     simpa[mPI,hrg,nN2] using hdom
    rw[ion hnot,dif_neg hdom,star_zero]
 obtain ⟨ZR,h669,h720,h721⟩:=eIS (ae_iff.mp h687);have h534:∀ᵐ p:(Rd d)×O ∂(volume.prod l),∀ hp:p∈W1 d I r,(W2 l I r hr xi0 hmp hF (V1 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9) b:TG d I->KK) (fBR d I r ⟨p,hp⟩)=if h:(fBR d I r ⟨p,hp⟩).1.2∈Q2 d I r q then
  f (fBR d I r ⟨p,hp⟩).1.2*b ⟨((fBR d I r ⟨p,hp⟩).1.1 - Q3 d I r hr xi0 q (fBR d I r ⟨p,hp⟩).1.2,Q4 d I r hr xi0 q (fBR d I r ⟨p,hp⟩).1.2),by
   rw[<- (Z6 I r hr xi0 hF h).2.2.1,vVd,sAC];exact (fBR d I r ⟨p,hp⟩).2⟩
  else 0:=by
  have w0:=J7 I r hF;have q8:MEm (Subtype.val:FBG d I r->(Rd d)×O):=meS w0;have k3:=X3 I r hr xi0 hF;have k9:((volume (Metric.ball (0:Rd d) r))^2)⁻¹≠0:=ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (X9 hr))
  have h107:(volume.prod l) (Subtype.val '' (fBR d I r⁻¹'ZR))=0:=by
   rw[gM,groupoidMeasure,mSm,sEM,mMp k3 h720,mCm _ sVI (fun s hs=>q8.measurableSet_image.mpr hs)
    _ (k3 h720)] at h721
   exact (mul_eq_zero.mp h721).resolve_left k9
  rw[aIF];refine mMN ?_ h107;intro p hnot
  push Not at hnot
  rcases hnot with ⟨hp,hne⟩;exact ⟨⟨p,hp⟩,h669 hne,rfl⟩
 have hVq:MSt ((univ:Set (Rd d))×ˢQ6 d I r q):=msU.prod (W4 I r hF q);have b8:MSt ((univ:Set (Rd d))×ˢQ6 d I r (-q)):=msU.prod (W4 I r hF (-q));have p6:=Y8 l I r hd hr xi0 hmp h6 hF q
 have x6:∀ᵐ p:(Rd d)×O ∂(volume.prod l),p∈univ×ˢQ6 d I r q → (W9 l I r hr xi0 hF b:(Rd d)×O->KK) (Q5 d I r hr xi0 q p)=Y1 I r hr (b:TG d I->KK) (Q5 d I r hr xi0 q p):=by
  have h82:(W9 l I r hr xi0 hF b:(Rd d)×O->KK) =ᵐ[(volume.prod l).restrict (univ×ˢQ6 d I r (-q))]
   Y1 I r hr (b:TG d I->KK) :=
   aeR (B3 l I r hr xi0 hF b)
  exact (aeI hVq).mp (p6.quasiMeasurePreserving.ae_eq_comp h82)
 apply lpE;filter_upwards[V9 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 (W9 l I r hr xi0 hF b),B3 l I r hr xi0 hF (W2 l I r hr xi0 hmp hF (V1 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9) b),h534,x6] with p hL hR hRp hWs;rw[hL,hR]
 by_cases hp:p∈univ×ˢQ6 d I r q
 . rw[iom hp,hWs hp]
   have h96:p.2∈Q6 d I r q:=hp.2;have hsp:=L4 I r hr xi0 hF q h96
   have h861:p.2∈range (fB d I r):=by
    rcases h96 with ⟨x,_,hx⟩;exact ⟨x,hx⟩
   have h860:(Q5 d I r hr xi0 q p).2∈range (fB d I r):=by
    rcases hsp.1 with ⟨x,_,hx⟩;exact ⟨x,hx⟩
   have h354:(Q7 d I r hr xi0 p.2).1∈Q2 d I r q:=by
    rcases h96 with ⟨⟨a,u⟩,⟨hξ,_⟩,heq⟩;rwa[<- heq,Y2 I r hr xi0 hF]
   simp only[Y1]
   by_cases htv:p.1+ᵥp.2∈range (fB d I r)
   . have hpS:p.2∈range (fB d I r)/\p.1+ᵥp.2∈range (fB d I r):=⟨h861,htv⟩
     have h243:(Q5 d I r hr xi0 q p).2∈range (fB d I r) ∧ (Q5 d I r hr xi0 q p).1+ᵥ(Q5 d I r hr xi0 q p).2∈range (fB d I r):=⟨h860,hsp.2.2.1.symm ▸ htv⟩;rw[dif_pos h243,dif_pos hpS,hRp hpS];have e2:(fBR d I r ⟨p,hpS⟩).1.2=(Q7 d I r hr xi0 p.2).1:=cAg Prod.snd (Y9 I r hr xi0 hF ⟨p,hpS⟩)
     have h136:(fBR d I r ⟨p,hpS⟩).1.2∈Q2 d I r q:=by
      rwa[e2]
     rw[dif_pos h136]
     have d4:fBR d I r ⟨Q5 d I r hr xi0 q p,h243⟩=⟨((fBR d I r ⟨p,hpS⟩).1.1 - Q3 d I r hr xi0 q (fBR d I r ⟨p,hpS⟩).1.2,Q4 d I r hr xi0 q (fBR d I r ⟨p,hpS⟩).1.2),by
      rw[<- (Z6 I r hr xi0 hF h136).2.2.1,vVd,sAC]
      exact (fBR d I r ⟨p,hpS⟩).2⟩:=by
      apply sEt;have h106:=Y9 I r hr xi0 hF ⟨Q5 d I r hr xi0 q p,h243⟩;have n6:=Y9 I r hr xi0 hF ⟨p,hpS⟩;apply pEx
      . dsimp only
        rw[cAg Prod.fst h106,cAg Prod.fst n6,cAg Prod.snd n6];dsimp only;rw[hsp.2.1,hsp.2.2.1];simp only[Q5,if_pos h96];abel
      . dsimp only
        rw[cAg Prod.snd h106,cAg Prod.snd n6];dsimp only;rw[hsp.2.1]
     rw[d4,<- e2];ring
   . have h108:¬ (p.2∈range (fB d I r)/\p.1+ᵥp.2∈range (fB d I r)):=fun h=>htv h.2
     have h178:¬ ((Q5 d I r hr xi0 q p).2∈range (fB d I r) ∧ (Q5 d I r hr xi0 q p).1+ᵥ(Q5 d I r hr xi0 q p).2∈range (fB d I r)):=fun h=>htv (hsp.2.2.1 ▸ h.2);rw[dif_neg h178,dif_neg h108,mZr]
 . rw[ion hp]
   have h640:p.2∉Q6 d I r q:=fun h=>hp ⟨trivial,h⟩;simp only[Y1]
   by_cases hpS:p.2∈range (fB d I r)/\p.1+ᵥp.2∈range (fB d I r)
   . rw[dif_pos hpS,hRp hpS]
     have e2:(fBR d I r ⟨p,hpS⟩).1.2=(Q7 d I r hr xi0 p.2).1:=cAg Prod.snd (Y9 I r hr xi0 hF ⟨p,hpS⟩)
     have h393:(fBR d I r ⟨p,hpS⟩).1.2∉Q2 d I r q:=by
      intro hdom;apply h640;refine ⟨Q7 d I r hr xi0 p.2,⟨by rwa[<- e2],trivial⟩,J5 I r hr xi0 hpS.1⟩
     rw[dif_neg h393,mZr]
   . rw[dif_neg hpS]
lemma Q85 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (h8:∀ a:O,∃ t:Rd d,t+ᵥa∈I) (hF:IOE (fB d I r))
 {q:CPH d l →L[KK] CPH d l}
 (hq:q∈cpVN d l)
 (T:CPH d l →L[KK] CPH d l)
 (hT:T∈cpVN d l) :
 ((ContinuousLinearMap.adjoint (W9 l I r hr xi0 hF).toContinuousLinearMap).comp (q*T*q)).comp (W9 l I r hr xi0 hF).toContinuousLinearMap ∈
  gVN d l I r:=by
 set W:=(W9 l I r hr xi0 hF).toContinuousLinearMap;set Wstar:=ContinuousLinearMap.adjoint W;set A:=(Wstar.comp (q*T*q)).comp W;have h294:q*T*q∈cpVN d l:=mMm (mMm hq hT) hq;rw[J6 l I r hd hr xi0 hmp h6 h8 hF];intro g hg;rcases hg with ⟨k,q0,⟨C₀,h181⟩,k7,k4,k2⟩;set C:=max C₀ 0;have hC:0<=C:=le_max_right _ _;have q4:∀ o,‖k o‖<=C:=fun o=>(h181 o).trans (le_max_left _ _)
 have h77:∀ n:ℕ,A*W2 l I r hr xi0 hmp hF (Y3 l I r hd hr xi0 hmp h6 hF q0 hC q4 n)=W2 l I r hr xi0 hmp hF (Y3 l I r hd hr xi0 hmp h6 hF q0 hC q4 n)*A:=by
  intro n;set qn:=Z2 d n;set fn:=X5 I r hr xi0 hF k n;have s7:=G7 I r hr xi0 h6 hF q0 n;have u9:=F6 I r hr xi0 hF hC q4 n;set Rn:=W2 l I r hr xi0 hmp hF (Y3 l I r hd hr xi0 hmp h6 hF q0 hC q4 n);set Sn:=X7 l I r hd hr xi0 hmp h6 hF qn fn s7 C hC u9;have h428:Sn∈(cpVN d l).commutant:=Q38 l I r hd hr xi0 hmp h6 hF qn fn s7 C hC u9;have h529:(q*T*q)*Sn=Sn*(q*T*q):=h428 (q*T*q) (Or.inl h294)
  have h805:Sn.comp W=W.comp Rn:=cEx0 fun b =>
   S9 l I r hd hr xi0 hmp h6 hF qn fn s7 C hC u9 b
  have h282:Wstar.comp Sn=Rn.comp Wstar:=by
   have z3:(star Sn).comp W=W.comp (star Rn):=by
    rw[S6,<- Q71];change (X7 l I r hd hr xi0 hmp h6 hF (-qn) _ _ C hC _).comp W=W.comp (W2 l I r hr xi0 hmp hF (star (V1 l I r hd hr xi0 hmp h6 hF qn fn s7 C hC u9)));rw[R4]
    exact cEx0 fun b =>
     S9 l I r hd hr xi0 hmp h6 hF (-qn) _ _ C hC _ b
   have h165:=cAg ContinuousLinearMap.adjoint z3;simp only[cAC,cSA,cAA] at h165;exact h165
  change A.comp Rn=Rn.comp A
  calc A.comp Rn
      = Wstar.comp ((q*T*q).comp (W.comp Rn)):=by simp only[A,cCO]
    _=Wstar.comp ((q*T*q).comp (Sn.comp W)):=by rw[<- h805]
    _=Wstar.comp (((q*T*q)*Sn).comp W):=by
        simp only[ContinuousLinearMap.mul_def,cCO]
    _=Wstar.comp ((Sn*(q*T*q)).comp W):=by rw[h529]
    _=(Wstar.comp Sn).comp ((q*T*q).comp W):=by
        simp only[ContinuousLinearMap.mul_def,cCO]
    _=(Rn.comp Wstar).comp ((q*T*q).comp W):=by rw[h282]
    _=Rn.comp A:=by simp only[A,cCO]
 refine cEx0 fun b=>?_
 have y5:=M8 l I r hd hr xi0 hmp h6 hF
  q0 hC q4 k7 k4 k2 b
 have h615:=M8 l I r hd hr xi0 hmp h6 hF
  q0 hC q4 k7 k4 k2 (A b)
 have h1:Tendsto (fun N=>A (∑ n∈Finset.range N,W2 l I r hr xi0 hmp hF (Y3 l I r hd hr xi0 hmp h6 hF q0 hC q4 n) b))
  atTop (𝓝 ((A*W2 l I r hr xi0 hmp hF g) b)) :=
  (A.continuous.tendsto _).comp y5
 have heq:(fun N=>A (∑ n∈Finset.range N,W2 l I r hr xi0 hmp hF (Y3 l I r hd hr xi0 hmp h6 hF q0 hC q4 n) b))=fun N=>∑ n∈Finset.range N,W2 l I r hr xi0 hmp hF (Y3 l I r hd hr xi0 hmp h6 hF q0 hC q4 n) (A b):=by
  funext N;rw[map_sum]
  refine fSC rfl fun n _=>?_
  exact cAg (fun F:GH d l I r →L[KK] GH d l I r=>F b) (h77 n)
 rw[heq] at h1;exact tNH h1 h615
def F1 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)) (q:Rd d) (f:I->KK) (h7:MBl f) (C:RR) (hC:0<=C) (h9:∀ a,‖f a‖<=C):CPH d l →L[KK] CPH d l:=Q9 l hmp*X7 l I r hd hr xi0 hmp h6 hF (-q) (fun b=>f (Q4 d I r hr xi0 (-q) b)) (h7.comp (W3 I r hr xi0 hF (-q)))
 C hC (fun b=>h9 _) *
 Q9 l hmp
lemma S7 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)) (q:Rd d) (f:I->KK) (h7:MBl f) (C:RR) (hC:0<=C) (h9:∀ a,‖f a‖<=C) (b:CPH d l):(F1 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 b:(Rd d)×O->KK) =ᵐ[volume.prod l] fun p=>indicator (Q6 d I r (-q)) (fun x=>f (Q4 d I r hr xi0 (-q) (Q7 d I r hr xi0 x).1)) (p.1+ᵥp.2)*b (p.1+Q3 d I r hr xi0 (-q) (Q7 d I r hr xi0 (p.1+ᵥp.2)).1,p.2):=by
 have v7:=K7 l hmp;have p6:=Y8 l I r hd hr xi0 hmp h6 hF (-q);have b8:MSt ((univ:Set (Rd d))×ˢQ6 d I r (-q)):=msU.prod (W4 I r hF (-q))
 have h425:∀ᵐ p:(Rd d)×O ∂(volume.prod l),(-p.1,p.1+ᵥp.2)∈univ×ˢQ6 d I r (-q) → (Q9 l hmp b:(Rd d)×O->KK) (Q5 d I r hr xi0 (-q) (-p.1,p.1+ᵥp.2))=b (-(Q5 d I r hr xi0 (-q) (-p.1,p.1+ᵥp.2)).1,(Q5 d I r hr xi0 (-q) (-p.1,p.1+ᵥp.2)).1+ᵥ(Q5 d I r hr xi0 (-q) (-p.1,p.1+ᵥp.2)).2):=by
  have h1:∀ᵐ x ∂(volume.prod l),x∈univ×ˢQ6 d I r (-q) → (Q9 l hmp b:(Rd d)×O->KK) (Q5 d I r hr xi0 (-q) x)=b (-(Q5 d I r hr xi0 (-q) x).1,(Q5 d I r hr xi0 (-q) x).1+ᵥ(Q5 d I r hr xi0 (-q) x).2):=by
   have h82:=aeR (s:=univ×ˢQ6 d I r (-(-q))) (P7 l hmp b);exact (aeI b8).mp (p6.quasiMeasurePreserving.ae_eq_comp h82)
  exact v7.quasiMeasurePreserving.ae h1
 set S':=X7 l I r hd hr xi0 hmp h6 hF (-q) (fun c=>f (Q4 d I r hr xi0 (-q) c)) (h7.comp (W3 I r hr xi0 hF (-q))) C hC (fun c=>h9 _);filter_upwards[P7 l hmp (S' (Q9 l hmp b)),v7.quasiMeasurePreserving.ae_eq_comp (V9 l I r hd hr xi0 hmp h6 hF (-q) _ _ C hC _ (Q9 l hmp b)),h425] with p h1 h2 h3;simp only[F1,ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,Function.comp_apply] at h1 h2 ⊢;rw[h1,h2]
 by_cases q2:p.1+ᵥp.2∈Q6 d I r (-q)
 . have h115:(-p.1,p.1+ᵥp.2)∈univ×ˢQ6 d I r (-q):=⟨trivial,q2⟩
   rw[iom h115,iom q2,h3 h115];congr 2;simp only[Q5,if_pos q2];apply pEx
   . dsimp only;abel
   . dsimp only
     rw[vVd,vVd];have:-p.1 - Q3 d I r hr xi0 (-q) (Q7 d I r hr xi0 (p.1+ᵥp.2)).1+Q3 d I r hr xi0 (-q) (Q7 d I r hr xi0 (p.1+ᵥp.2)).1+p.1=0:=by abel
     rw[this,zero_vadd]
 . have h771:(-p.1,p.1+ᵥp.2)∉univ×ˢQ6 d I r (-q):=fun h=>q2 h.2
   rw[ion h771,ion q2,zMl]
lemma Q94 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)) (q:Rd d) (f:I->KK) (h7:MBl f) (C:RR) (hC:0<=C) (h9:∀ a,‖f a‖<=C):star (F1 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9)=F1 l I r hd hr xi0 hmp h6 hF (-q) (indicator (Q2 d I r (-q)) (fun c=>star (f (Q4 d I r hr xi0 (-q) c)))) ((cSt.measurable.comp (h7.comp (W3 I r hr xi0 hF (-q)))).indicator (Z9 I r hF (-q)).measurableSet)
 C hC (fun c=>by by_cases h:c∈Q2 d I r (-q) <;> simp[h,h9,hC]):=by
 simp only[F1,sMl,L9,mAs];rw[S6];congr 1;congr 1
 refine cEx0 fun b=>lpE ?_
 filter_upwards[V9 l I r hd hr xi0 hmp h6 hF (-(-q)) _ _ C hC _ b,V9 l I r hd hr xi0 hmp h6 hF (-(-q)) _ _ C hC _ b] with p h1 h2;rw[h1,h2]
 by_cases hp:p∈univ×ˢQ6 d I r (-(-q))
 . rw[iom hp,iom hp]
   congr 1
   have hdom:(Q7 d I r hr xi0 p.2).1∈Q2 d I r q:=by
    rcases hp.2 with ⟨⟨a,u⟩,⟨hξ,_⟩,heq⟩;rw[<- heq,Y2 I r hr xi0 hF];simpa[nN2] using hξ
   have hsp:=Z6 I r hr xi0 hF hdom;simp only[nN2,iom hdom,iom hsp.2.2.2.1,hsp.2.2.2.2.1]
 . rw[ion hp,ion hp]
lemma T2 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)) (q:Rd d) (f:I->KK) (h7:MBl f) (C:RR) (hC:0<=C) (h9:∀ a,‖f a‖<=C) (c:GH d l I r):F1 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 (W9 l I r hr xi0 hF c)=W9 l I r hr xi0 hF (V1 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 c):=by
 classical
 obtain ⟨ZL,h670,h722,h723⟩:=eIS (ae_iff.mp (B2 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 c))
 have h538:∀ᵐ p:(Rd d)×O ∂(volume.prod l),∀ hp:p∈W1 d I r,(V1 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 c:TG d I->KK) (fBR d I r ⟨p,hp⟩)=indicator (Q1 d I⁻¹'Q2 d I r (-q)) (fun o=>f (Q4 d I r hr xi0 (-q) (Q1 d I o))*c (Z4 I r hr xi0 hF q o)) (fBR d I r ⟨p,hp⟩):=by
  have w0:=J7 I r hF;have q8:MEm (Subtype.val:FBG d I r->(Rd d)×O):=meS w0;have k3:=X3 I r hr xi0 hF;have k9:((volume (Metric.ball (0:Rd d) r))^2)⁻¹≠0:=ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (X9 hr))
  have h107:(volume.prod l) (Subtype.val '' (fBR d I r⁻¹'ZL))=0:=by
   rw[gM,groupoidMeasure,mSm,sEM,mMp k3 h722,mCm _ sVI (fun s hs=>q8.measurableSet_image.mpr hs)
    _ (k3 h722)] at h723
   exact (mul_eq_zero.mp h723).resolve_left k9
  rw[aIF];refine mMN ?_ h107;intro p hnot;push Not at hnot;rcases hnot with ⟨hp,hne⟩;exact ⟨⟨p,hp⟩,h670 hne,rfl⟩
 have v7:=K7 l hmp;have p6:=Y8 l I r hd hr xi0 hmp h6 hF (-q);have b8:MSt ((univ:Set (Rd d))×ˢQ6 d I r (-q)):=msU.prod (W4 I r hF (-q))
 have x6:∀ᵐ p:(Rd d)×O ∂(volume.prod l),p.1+ᵥp.2∈Q6 d I r (-q) → (W9 l I r hr xi0 hF c:(Rd d)×O->KK) (p.1+Q3 d I r hr xi0 (-q) (Q7 d I r hr xi0 (p.1+ᵥp.2)).1,p.2)=Y1 I r hr (c:TG d I->KK) (p.1+Q3 d I r hr xi0 (-q) (Q7 d I r hr xi0 (p.1+ᵥp.2)).1,p.2):=by
  have h1:∀ᵐ x ∂(volume.prod l),(W9 l I r hr xi0 hF c:(Rd d)×O->KK) (-x.1,x.1+ᵥx.2)=Y1 I r hr (c:TG d I->KK) (-x.1,x.1+ᵥx.2):=v7.quasiMeasurePreserving.ae_eq_comp (B3 l I r hr xi0 hF c);have h2:∀ᵐ x ∂(volume.prod l),x∈univ×ˢQ6 d I r (-q) → (W9 l I r hr xi0 hF c:(Rd d)×O->KK) (-(Q5 d I r hr xi0 (-q) x).1,(Q5 d I r hr xi0 (-q) x).1+ᵥ(Q5 d I r hr xi0 (-q) x).2)=Y1 I r hr (c:TG d I->KK) (-(Q5 d I r hr xi0 (-q) x).1,(Q5 d I r hr xi0 (-q) x).1+ᵥ(Q5 d I r hr xi0 (-q) x).2):=(aeI b8).mp (p6.quasiMeasurePreserving.ae_eq_comp (aeR h1));filter_upwards[v7.quasiMeasurePreserving.ae h2] with p hp q2;have h596:=hp ⟨trivial,q2⟩
  have hpt:(-(Q5 d I r hr xi0 (-q) (-p.1,p.1+ᵥp.2)).1,(Q5 d I r hr xi0 (-q) (-p.1,p.1+ᵥp.2)).1+ᵥ(Q5 d I r hr xi0 (-q) (-p.1,p.1+ᵥp.2)).2)=(p.1+Q3 d I r hr xi0 (-q) (Q7 d I r hr xi0 (p.1+ᵥp.2)).1,p.2):=by
   simp only[Q5,if_pos q2];apply pEx
   . dsimp only;abel
   . dsimp only;rw[vVd,vVd]
     have:-p.1 - Q3 d I r hr xi0 (-q) (Q7 d I r hr xi0 (p.1+ᵥp.2)).1+Q3 d I r hr xi0 (-q) (Q7 d I r hr xi0 (p.1+ᵥp.2)).1+p.1=0:=by abel
     rw[this,zero_vadd]
  rwa[hpt] at h596
 apply lpE;filter_upwards[S7 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 (W9 l I r hr xi0 hF c),B3 l I r hr xi0 hF (V1 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 c),h538,x6] with p hL hR hLp hWs;rw[hL,hR]
 by_cases q2:p.1+ᵥp.2∈Q6 d I r (-q)
 . rw[iom q2,hWs q2]
   set x:=p.1+ᵥp.2;set b:=Q3 d I r hr xi0 (-q) (Q7 d I r hr xi0 x).1
   have h353:(Q7 d I r hr xi0 x).1∈Q2 d I r (-q):=by
    rcases q2 with ⟨⟨e,u⟩,⟨hη,_⟩,heq⟩;rwa[<- heq,Y2 I r hr xi0 hF]
   have hxV:x∈range (fB d I r):=by rcases q2 with ⟨y,_,hy⟩;exact ⟨y,hy⟩
   have hsp:=Z6 I r hr xi0 hF h353
   have h126:(p.1+b)+ᵥp.2=fB d I r (Q4 d I r hr xi0 (-q) (Q7 d I r hr xi0 x).1,(Q7 d I r hr xi0 x).2):=by
    change (p.1+b)+ᵥp.2=(Q7 d I r hr xi0 x).2.1+ᵥ(Q4 d I r hr xi0 (-q) (Q7 d I r hr xi0 x).1).1;have h744:x=(Q7 d I r hr xi0 x).2.1+ᵥ(Q7 d I r hr xi0 x).1.1:=(J5 I r hr xi0 hxV).symm;rw[add_comm,aVd,show p.1+ᵥp.2=x from rfl]
    conv_lhs=>rw[h744]
    rw[vVd,add_comm,<- vVd,hsp.2.2.1]
   have h838:(p.1+b)+ᵥp.2∈range (fB d I r):=⟨_,h126.symm⟩;simp only[Y1]
   by_cases hp2:p.2∈range (fB d I r)
   . have hpS:p.2∈range (fB d I r)/\p.1+ᵥp.2∈range (fB d I r):=⟨hp2,hxV⟩
     have h243:p.2∈range (fB d I r)/\(p.1+b)+ᵥp.2∈range (fB d I r):=⟨hp2,h838⟩;rw[dif_pos h243,dif_pos hpS,hLp hpS]
     have hrg:Q1 d I (fBR d I r ⟨p,hpS⟩)=(Q7 d I r hr xi0 x).1:=by
      apply sEt;have heq:=Y9 I r hr xi0 hF ⟨p,hpS⟩;change (fBR d I r ⟨p,hpS⟩).1.1+ᵥ(fBR d I r ⟨p,hpS⟩).1.2.1=_;rw[cAg Prod.fst heq,cAg Prod.snd heq];dsimp only;have h1':(Q7 d I r hr xi0 p.2).2.1+ᵥ(Q7 d I r hr xi0 p.2).1.1=p.2:=J5 I r hr xi0 hp2;have h2':(Q7 d I r hr xi0 x).2.1+ᵥ(Q7 d I r hr xi0 x).1.1=x:=J5 I r hr xi0 hxV;rw[show p.1+(Q7 d I r hr xi0 p.2).2.1 - (Q7 d I r hr xi0 x).2.1=(-(Q7 d I r hr xi0 x).2.1)+(p.1+(Q7 d I r hr xi0 p.2).2.1) by abel,aVd,aVd,h1',show p.1+ᵥp.2=x from rfl]
      conv_lhs=>arg 2;rw[<- h2']
      rw[nVV]
     have h487:fBR d I r ⟨p,hpS⟩∈Q1 d I⁻¹'Q2 d I r (-q):=by
      simpa[mPI,hrg] using h353
     rw[iom h487,hrg]
     have d4:fBR d I r ⟨(p.1+b,p.2),h243⟩=Z4 I r hr xi0 hF q (fBR d I r ⟨p,hpS⟩):=by
      have hls:=Y7 I r hr xi0 hF q (by rwa[hrg]);apply sEt;rw[hls.1,hrg,Y9 I r hr xi0 hF,Y9 I r hr xi0 hF];dsimp only;rw[h126,Y2 I r hr xi0 hF];apply pEx
      . dsimp only[b];abel
      . rfl
     rw[d4];ring
   . have h108:¬ (p.2∈range (fB d I r)/\p.1+ᵥp.2∈range (fB d I r)):=fun h=>hp2 h.1
     have h178:¬ (p.2∈range (fB d I r)/\(p.1+b)+ᵥp.2∈range (fB d I r)):=fun h=>hp2 h.1;rw[dif_neg h178,dif_neg h108,mZr]
 . rw[ion q2,zMl]
   simp only[Y1]
   by_cases hpS:p.2∈range (fB d I r)/\p.1+ᵥp.2∈range (fB d I r)
   . rw[dif_pos hpS,hLp hpS]
     have hrg:Q1 d I (fBR d I r ⟨p,hpS⟩)=(Q7 d I r hr xi0 (p.1+ᵥp.2)).1:=by
      apply sEt;have heq:=Y9 I r hr xi0 hF ⟨p,hpS⟩;change (fBR d I r ⟨p,hpS⟩).1.1+ᵥ(fBR d I r ⟨p,hpS⟩).1.2.1=_;rw[cAg Prod.fst heq,cAg Prod.snd heq];dsimp only;have h1':(Q7 d I r hr xi0 p.2).2.1+ᵥ(Q7 d I r hr xi0 p.2).1.1=p.2:=J5 I r hr xi0 hpS.1;have h2':(Q7 d I r hr xi0 (p.1+ᵥp.2)).2.1+ᵥ(Q7 d I r hr xi0 (p.1+ᵥp.2)).1.1=p.1+ᵥp.2:=J5 I r hr xi0 hpS.2;rw[show p.1+(Q7 d I r hr xi0 p.2).2.1 - (Q7 d I r hr xi0 (p.1+ᵥp.2)).2.1=(-(Q7 d I r hr xi0 (p.1+ᵥp.2)).2.1)+(p.1+(Q7 d I r hr xi0 p.2).2.1) by abel,aVd,aVd,h1']
      conv_lhs=>arg 2;rw[<- h2']
      rw[nVV]
     have h485:fBR d I r ⟨p,hpS⟩∉Q1 d I⁻¹'Q2 d I r (-q):=by
      intro hdom;apply q2;refine ⟨Q7 d I r hr xi0 (p.1+ᵥp.2),⟨by simpa[mPI,hrg] using hdom,trivial⟩,J5 I r hr xi0 hpS.2⟩
     rw[ion h485,mZr]
   . rw[dif_neg hpS]
lemma Q73:Submodule.topologicalClosure (Submodule.span KK
 {u:CPH d l |
  ∃ (s:(Rd d)->KK) (E:Set O),Continuous s/\HasCompactSupport s/\MSt E ∧ (u:(Rd d)×O->KK) =ᵐ[volume.prod l] fun p=>s p.1*indicator E (fun _=>(1:KK)) p.2})=⊤:=by
 classical
 set S_elem:Set (CPH d l) :=
  {u:CPH d l |
   ∃ (s:(Rd d)->KK) (E:Set O),Continuous s/\HasCompactSupport s/\MSt E ∧ (u:(Rd d)×O->KK) =ᵐ[volume.prod l] fun p=>s p.1*indicator E (fun _=>(1:KK)) p.2}
 set Kcl:=(Submodule.span KK S_elem).topologicalClosure
 have h204:∀ v:CPH d l,(∀ u∈S_elem,⟪u,v⟫_KK=0)->v=0:=by
  intro v hv;have h135:∀ (a b:Rd d) (E:Set O),MSt E →
   ∫ p in (pi univ fun i=>Icc (a i) (b i))×ˢE,(v:(Rd d)×O->KK) p ∂(volume.prod l)=0:=by
   intro a b E hE;set B:Set (Rd d):=pi univ fun i=>Icc (a i) (b i);set K:Set (Rd d):=pi univ fun i=>Icc (a i - 1) (b i+1);have h47:MSt B:=mUP fun _=>measurableSet_Icc;have h193:IsCompact K:=isCompact_univ_pi fun _=>isCompact_Icc;have hK_m:MSt K:=h193.measurableSet;have h816:volume K < ⊤:=h193.measure_lt_top
   let φn:ℕ->(Rd d)->KK:=fun n t =>
    ((∏ i:Fin d,max (0:RR) (1 - (n+1:RR)*max 0 (max (a i - t i) (t i - b i))):RR):KK)
   have t9:∀ n,Continuous (φn n):=fun n =>
    Complex.continuous_ofReal.comp <| continuous_finset_prod Finset.univ fun i _ =>
     continuous_const.max <| continuous_const.sub <| continuous_const.mul <|
      continuous_const.max <| (continuous_const.sub (continuous_apply i)).max ((continuous_apply i).sub continuous_const)
   have t8:∀ n t,t∉K->φn n t=0:=by
    intro n t ht;simp only[K,mem_univ_pi,mIc2,not_forall] at ht;rcases ht with ⟨i,hi⟩
    have h318:1 < max (a i - t i) (t i - b i):=by
     by_cases h1:a i - 1<=t i
     . have h2:b i+1 < t i:=lt_of_not_ge fun hle=>hi ⟨h1,hle⟩
       exact lt_max_of_lt_right (by linarith)
     . exact lt_max_of_lt_left (by linarith)
    have j9:max (0:RR) (1 - (n+1:RR)*max 0 (max (a i - t i) (t i - b i)))=0:=by
     have hm:1 < max (0:RR) (max (a i - t i) (t i - b i)):=lt_max_of_lt_right h318;have hn:(1:RR)<=(n+1:RR):=by exact_mod_cast Nat.succ_pos n
     exact max_eq_left (by nlinarith)
    simp only[φn,Finset.prod_eq_zero (f:=fun j=>max (0:RR) (1 - (n+1:RR)*max 0 (max (a j - t j) (t j - b j)))) (fMU i) j9,Complex.ofReal_zero]
   have h443:∀ n,HasCompactSupport (φn n):=fun n =>
    HasCompactSupport.of_support_subset_isCompact h193 fun t ht=>by
     by_contra hnot;exact ht (t8 n t hnot)
   have h334:∀ n t,‖φn n t‖<=1:=fun n t=>by
    simp only[φn,Complex.norm_real,rNA];have g9:∀ i:Fin d,0<=max (0:RR) (1 - (n+1:RR)*max 0 (max (a i - t i) (t i - b i))) ∧
     max (0:RR) (1 - (n+1:RR)*max 0 (max (a i - t i) (t i - b i)))<=1:=fun i =>
     ⟨le_max_left _ _,max_le zLO (by
      have:0<=(n+1:RR)*max (0:RR) (max (a i - t i) (t i - b i)):=mNN (by positivity) (le_max_left _ _)
      linarith)⟩
    rw[abs_of_nonneg (Finset.prod_nonneg fun i _=>(g9 i).1)];exact Finset.prod_le_one (fun i _=>(g9 i).1) (fun i _=>(g9 i).2)
   have h367:∀ t,Tendsto (fun n=>φn n t) atTop (𝓝 (indicator B (fun _=>(1:KK)) t)):=by
    intro t
    by_cases ht:t∈B
    . rw[iom ht]
      have p9:∀ n,φn n t=1:=fun n=>by
       have h1:∀ i:Fin d,max (0:RR) (1 - (n+1:RR)*max 0 (max (a i - t i) (t i - b i)))=1:=by
        intro i;have hi:=ht i (mUv i);have h870:max (0:RR) (max (a i - t i) (t i - b i))=0:=max_eq_left (max_le (by linarith [hi.1]) (by linarith [hi.2]));simp[h870]
       simp[φn,h1]
      simpa[p9] using tCN
    . rw[ion ht]
      simp only[B,mem_univ_pi,mIc2,not_forall] at ht;rcases ht with ⟨i,hi⟩;set w:=max (a i - t i) (t i - b i)
      have hδ:0 < w:=by
       by_cases h1:a i<=t i
       . exact lt_max_of_lt_right (by linarith [lt_of_not_ge fun h2=>hi ⟨h1,h2⟩])
       . exact lt_max_of_lt_left (by linarith)
      obtain ⟨N₀,hN0⟩:=exists_nat_gt (1 / w)
      have hev:∀ n ≥ N₀,φn n t=0:=fun n hn=>by
       have hle:(1 / w) < (n+1:RR):=lt_of_lt_of_le hN0 (by exact_mod_cast Nat.le_succ_of_le hn);have g3:1 < (n+1:RR)*w:=(div_lt_iff₀ hδ).mp hle
       have j9:max (0:RR) (1 - (n+1:RR)*max 0 (max (a i - t i) (t i - b i)))=0:=by
        rw[max_eq_right hδ.le];exact max_eq_left (by linarith)
       simp only[φn,Finset.prod_eq_zero (f:=fun j=>max (0:RR) (1 - (n+1:RR)*max 0 (max (a j - t j) (t j - b j))))
      (fMU i) j9,Complex.ofReal_zero]
      exact tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N₀,fun n hn=>(hev n hn).symm⟩)
   have h573:MemLp (indicator (K×ˢuniv) (fun _:(Rd d)×O=>(1:KK))) 2 (volume.prod l):=by
    refine memLp_indicator_const 2 (hK_m.prod msU) 1 (Or.inr ?_);rw[mPP,measure_univ,mOn];exact h816.ne
   have h651:∀ n:ℕ,∫ p:(Rd d)×O,φn n p.1*indicator E (fun _=>(1:KK)) p.2*(v:(Rd d)×O->KK) p ∂(volume.prod l)=0:=by
    intro n
    have h179:MemLp (fun p:(Rd d)×O =>
     φn n p.1*indicator E (fun _=>(1:KK)) p.2) 2 (volume.prod l):=by
     refine h573.norm.mono' (((t9 n).measurable.comp mFs).mul ((mCs.indicator hE).comp mSn)).aestronglyMeasurable (fEF fun p=>?_)
     by_cases hpK:p.1∈K
     . rw[iom (show p∈K×ˢuniv from ⟨hpK,trivial⟩),nS1,nML]
       have hE1:‖indicator E (fun _=>(1:KK)) p.2‖<=1:=by
        by_cases h:p.2∈E <;> simp[h]
       calc ‖φn n p.1‖*‖indicator E (fun _=>(1:KK)) p.2‖
           <= 1*1:=mul_le_mul (h334 n p.1) hE1 (nNN _) zLO
         _=1:=oMl 1
     . rw[t8 n p.1 hpK,zMl,nS0];exact nNN _
    set un:CPH d l:=h179.toLp _;have h454:un∈S_elem:=⟨φn n,E,t9 n,h443 n,hE,cTL h179⟩;have h0:=hv un h454;rw[iND] at h0
    have h319:∀ p:(Rd d)×O,inner KK (φn n p.1*indicator E (fun _=>(1:KK)) p.2) ((v:(Rd d)×O->KK) p)=φn n p.1*indicator E (fun _=>(1:KK)) p.2*(v:(Rd d)×O->KK) p:=by
     intro p;rw[RCLike.inner_apply'];congr 1;have h756:starRingEnd KK (φn n p.1)=φn n p.1:=cCR _
     have h18:starRingEnd KK (indicator E (fun _=>(1:KK)) p.2)=indicator E (fun _=>(1:KK)) p.2:=by
      by_cases h:p.2∈E <;> simp[h]
     rw[map_mul,h756,h18]
    rw[<- h0]
    refine iCA ?_
    filter_upwards[cTL h179] with p hp;rw[hp,h319 p]
   have h211:Integrable (fun p:(Rd d)×O =>
    ‖indicator (K×ˢuniv) (fun _:(Rd d)×O=>(1:KK)) p‖*‖(v:(Rd d)×O->KK) p‖) (volume.prod l) :=
    h573.norm.integrable_mul (lpM v).norm
   have h253:Tendsto (fun n=>∫ p:(Rd d)×O,φn n p.1*indicator E (fun _=>(1:KK)) p.2*(v:(Rd d)×O->KK) p ∂(volume.prod l))
    atTop (𝓝 (∫ p:(Rd d)×O,indicator B (fun _=>(1:KK)) p.1*indicator E (fun _=>(1:KK)) p.2*(v:(Rd d)×O->KK) p ∂(volume.prod l))):=by
    refine eTC _ (fun n=>?_) h211 (fun n=>?_) ?_
    . exact ((((t9 n).measurable.comp mFs).mul ((mCs.indicator hE).comp mSn)).aestronglyMeasurable).mul (aSM v)
    . refine fEF fun p=>?_
      by_cases hpK:p.1∈K
      . rw[iom (show p∈K×ˢuniv from ⟨hpK,trivial⟩),nS1,oMl,nML,nML]
        have hE1:‖indicator E (fun _=>(1:KK)) p.2‖<=1:=by
         by_cases h:p.2∈E <;> simp[h]
        calc ‖φn n p.1‖*‖indicator E (fun _=>(1:KK)) p.2‖*‖(v:(Rd d)×O->KK) p‖
            <= (1*1)*‖(v:(Rd d)×O->KK) p‖:=mLR (mul_le_mul (h334 n p.1) hE1 (nNN _) zLO) (nNN _)
          _=‖(v:(Rd d)×O->KK) p‖:=by rw[oMl,oMl]
      . rw[t8 n p.1 hpK,zMl,zMl,nS0];positivity
    . exact fEF fun p =>
       ((h367 p.1).mul tCN).mul tCN
   have h780:∫ p:(Rd d)×O,indicator B (fun _=>(1:KK)) p.1*indicator E (fun _=>(1:KK)) p.2*(v:(Rd d)×O->KK) p ∂(volume.prod l)=0:=tNH h253 (by simpa[h651] using tCN);rw[<- h780,<- iIn (h47.prod hE)];congr 1;funext p
   by_cases hpB:p.1∈B <;> by_cases hpE:p.2∈E <;>
    simp[mPr,hpB,hpE]
  have h450:∀ N:ℕ,∀ᵐ p:(Rd d)×O ∂(volume.prod l),p.1∈pi univ (fun _:Fin d=>Icc (-(N:RR)) (N:RR)) → (v:(Rd d)×O->KK) p=0:=by
   intro N;set Q:Set (Rd d):=pi univ (fun _:Fin d=>Icc (-(N:RR)) (N:RR));have h360:IsCompact Q:=isCompact_univ_pi fun _=>isCompact_Icc;have hQ_m:MSt Q:=h360.measurableSet;have h811:volume Q < ⊤:=h360.measure_lt_top;set νN:Measure ((Rd d)×O):=(volume.restrict Q).prod l
   haveI:IsFiniteMeasure (volume.restrict Q):=⟨by rw[mRU2];exact h811⟩
   haveI:IsFiniteMeasure νN:=Measure.prod.instIsFiniteMeasure _ _
   have h50:νN=(volume.prod l).restrict (Q×ˢuniv):=mRU Q
   have h171:Integrable (v:(Rd d)×O->KK) νN:=by
    have hL2:MemLp (v:(Rd d)×O->KK) 2 νN:=by
     rw[h50];exact (lpM v).restrict (Q×ˢuniv)
    exact hL2.integrable one_le_two
   set C_box:Set (Set (Rd d)) :=
    {B | ∃ a b:Rd d,B=pi univ fun i=>Icc (a i) (b i)}
   have h822:IsPiSystem C_box:=by
    rintro _ ⟨a1,b₁,rfl⟩ _ ⟨a₂,b₂,rfl⟩ _;refine ⟨fun i=>max (a1 i) (a₂ i),fun i=>min (b₁ i) (b₂ i),?_⟩;ext x;simp only[mII,mem_univ_pi,mIc2,max_le_iff,le_min_iff];exact ⟨fun ⟨h1,h2⟩ i=>⟨⟨(h1 i).1,(h2 i).1⟩,⟨(h1 i).2,(h2 i).2⟩⟩,fun h=>⟨fun i=>⟨(h i).1.1,(h i).2.1⟩,fun i=>⟨(h i).1.2,(h i).2.2⟩⟩⟩
   have h549:IsCountablySpanning C_box:=⟨fun k=>pi univ fun _:Fin d=>Icc (-(k:RR)) (k:RR),fun k=>⟨fun _=>-(k:RR),fun _=>(k:RR),rfl⟩,by
    ext x;simp only[mIU,mem_univ_pi,mIc2,mUv,iff_true];obtain ⟨k,hk⟩:=exists_nat_ge ‖x‖;refine ⟨k,fun i=>?_⟩
    have hi:|x i|<=‖x‖:=by
     simpa[rNA] using norm_le_pi_norm x i
    exact abs_le.mp (hi.trans hk)⟩
   have h702:MeasurableSpace.generateFrom C_box=(inferInstance:MeasurableSpace (Rd d)):=by
    apply lAS
    . refine mGL ?_
      rintro _ ⟨a,b,rfl⟩;exact mUP fun _=>measurableSet_Icc
    . rw[BorelSpace.measurable_eq (α:=Rd d)]
      refine mGL fun U hU=>?_
      have h80:∀ (c:Rd d) (z:RR),0 < z →
       MeasurableSet[MeasurableSpace.generateFrom C_box] (Metric.ball c z):=by
       intro c z hρ
       have heq:Metric.ball c z=⋃ k:ℕ,pi univ fun i=>Icc (c i - z+z / (k+2:RR)) (c i+z - z / (k+2:RR)):=by
        ext x;simp only[mBl,dEN,mIU,mem_univ_pi,mIc2]
        constructor
        . intro hx
          have u3:0 < z - ‖x - c‖:=sub_pos.mpr hx;obtain ⟨k,hk⟩:=exists_nat_gt (z / (z - ‖x - c‖));refine ⟨k,fun i=>?_⟩
          have hk':z / (k+2:RR) < z - ‖x - c‖:=by
           have hlt:z / (z - ‖x - c‖) < (k+2:RR):=by linarith
           exact (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ u3).mp hlt |> fun h=>by linarith)
          have hi:|x i - c i|<=‖x - c‖:=by
           simpa[rNA] using norm_le_pi_norm (x - c) i
          have h891:=abs_le.mp hi;constructor <;> linarith
        . rintro ⟨k,hk⟩
          have u3:0 < z / (k+2:RR):=by positivity
          rw[pi_norm_lt_iff hρ];intro i;have hi:=hk i;rw[Pi.sub_apply,rNA,abs_lt];constructor <;> linarith
       rw[heq]
       exact msI fun k =>
        mMG ⟨_,_,rfl⟩
      obtain ⟨D,hDc,hDd⟩:=TopologicalSpace.exists_countable_dense (Rd d)
      have h326:U=⋃ (c∈D) (q:ℚ) (_:(0:RR) < q/\Metric.ball c q⊆U),Metric.ball c q:=by
       ext x;simp only[mIU,exists_prop]
       constructor
       . intro hx
         have hUo:IsOpen U:=hU;obtain ⟨C,hε,hεU⟩:=Metric.isOpen_iff.mp hUo x hx;obtain ⟨q,hq1,hq2⟩:=exists_rat_btwn (show (0:RR) < C / 3 by linarith)
         obtain ⟨c,hcD,hcx⟩:=Metric.mem_closure_iff.mp (hDd x) q hq1;refine ⟨c,hcD,q,⟨hq1,fun y hy=>hεU ?_⟩,by simpa[mBl,dist_comm] using hcx⟩
         rw[mBl] at hy ⊢
         calc dist y x<=dist y c+dist c x:=dist_triangle y c x
           _ < (q:RR)+(q:RR):=add_lt_add hy (by rwa[dist_comm])
           _ < C:=by linarith
       . rintro ⟨c,_,q,⟨_,hsub⟩,hx⟩;exact hsub hx
      rw[h326]
      refine MeasurableSet.biUnion hDc fun c _=>msI fun q =>
       msI fun hq=>h80 c q hq.1
   set C_prod:Set (Set ((Rd d)×O)):=image2 (.×ˢ·) C_box {E | MSt E};have h701:IsPiSystem C_prod:=h822.prod (fun _ h1 _ h2 _=>h1.inter h2)
   have h548:(inferInstance:MeasurableSpace ((Rd d)×O))=MeasurableSpace.generateFrom C_prod:=by
    have h547:IsCountablySpanning {E:Set O | MSt E}:=⟨fun _=>univ,fun _=>msU,iUnion_const univ⟩;have h700:MeasurableSpace.generateFrom {E:Set O | MSt E}=(inferInstance:MeasurableSpace O):=MeasurableSpace.generateFrom_measurableSet
    calc (inferInstance:MeasurableSpace ((Rd d)×O))
        = @Prod.instMeasurableSpace _ _ (MeasurableSpace.generateFrom C_box) (MeasurableSpace.generateFrom {E:Set O | MSt E}):=by
          rw[h702,h700]
      _=MeasurableSpace.generateFrom C_prod:=generateFrom_prod_eq h549 h547
   have z1:∀ A:Set ((Rd d)×O),MSt A →
    ∫ p in A,(v:(Rd d)×O->KK) p ∂νN=0:=by
    intro A hA;refine MeasurableSpace.induction_on_inter h548 h701 ?_ ?_ ?_ ?_ A hA
    . simp
    . rintro _ ⟨B,⟨a,b,rfl⟩,E,hE,rfl⟩
      rw[h50,Measure.restrict_restrict ((mUP fun _=>measurableSet_Icc).prod hE)]
      have h649:(pi univ fun i=>Icc (a i) (b i))×ˢE∩Q×ˢuniv=(pi univ fun i=>Icc (max (a i) (-(N:RR))) (min (b i) (N:RR)))×ˢE:=by
       ext ⟨t,m⟩;simp only[mII,mPr,mUv,and_true,mem_univ_pi,mIc2,max_le_iff,le_min_iff,Q];exact ⟨fun ⟨⟨h1,hE'⟩,h2⟩=>⟨fun i=>⟨⟨(h1 i).1,(h2 i).1⟩,⟨(h1 i).2,(h2 i).2⟩⟩,hE'⟩,fun ⟨h,hE'⟩=>⟨⟨fun i=>⟨(h i).1.1,(h i).2.1⟩,hE'⟩,fun i=>⟨(h i).1.2,(h i).2.2⟩⟩⟩
      rw[h649];exact h135 _ _ E hE
    . intro A hA ih
      have h1:=iAC hA h171
      have h307:∫ p,(v:(Rd d)×O->KK) p ∂νN=0:=by
       rw[h50];exact h135 (fun _=>-(N:RR)) (fun _=>(N:RR)) univ msU
      rw[ih,h307,zero_add] at h1;exact h1
    . intro f j0 hfm ih
      rw[iIU hfm j0 h171.integrableOn];simp[ih]
   have h340:∀ᵐ p ∂νN,(v:(Rd d)×O->KK) p=0:=D6 h171 z1;rw[h50,aeI (hQ_m.prod msU)] at h340;exact h340.mono fun p hp hQ=>hp ⟨hQ,trivial⟩
  apply lpE;filter_upwards[aeA.mpr h450,lpZ KK 2 (volume.prod l)] with p hall h0;obtain ⟨N,hN⟩:=exists_nat_ge ‖p.1‖
  have hpQ:p.1∈pi univ (fun _:Fin d=>Icc (-(N:RR)) (N:RR)):=fun i _ =>
   abs_le.mp ((by simpa[rNA] using norm_le_pi_norm p.1 i:|p.1 i|<=‖p.1‖).trans hN)
  rw[hall N hpQ,h0];rfl
 rw[eq_top_iff];intro g _;have d1:g - Kcl.starProjection g∈Kclᗮ:=Submodule.sub_starProjection_mem_orthogonal (K:=Kcl) g
 have hv0:g - Kcl.starProjection g=0:=h204 _ fun u hu =>
  Submodule.inner_right_of_mem_orthogonal (Submodule.le_topologicalClosure _ (sSS hu)) d1
 have heq:g=Kcl.starProjection g:=sub_eq_zero.mp hv0;rw[heq];exact sPM Kcl g
lemma Q84 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)) (q:Rd d) (f:I->KK) (h7:MBl f) (C:RR) (hC:0<=C) (h9:∀ b,‖f b‖<=C):F1 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 ∈
 cpVN d l:=by
 classical
 set T:=F1 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9;set g:O->KK:=fun x=>f (Q4 d I r hr xi0 (-q) (Q7 d I r hr xi0 x).1);have j6:MBl g:=h7.comp ((W3 I r hr xi0 hF (-q)).comp (mFs.comp (K3 I r hr xi0 hF)));set v:O->(Rd d):=fun x=>Q3 d I r hr xi0 (-q) (Q7 d I r hr xi0 x).1;have h830:MBl v:=(W8 I r hr xi0 hF (-q)).comp (mFs.comp (K3 I r hr xi0 hF))
 let Vδ:RR->Set O:=fun D =>
  fB d I r '' (Q2 d I r (-q) ×ˢ
   {u:Metric.ball (0:Rd d) r | ‖u.1‖ < r - D})
 have t0:∀ D:RR,MSt (Vδ D):=fun D =>
  hF.measurableEmbedding.measurableSet_image.mpr ((Z9 I r hF (-q)).measurableSet.prod (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const).measurableSet)
 have h525:∀ D:RR,0 < D->D < r →
  X0 (d:=d) l (indicator (Vδ D) fun _=>(1:KK)) (mCs.indicator (t0 D)) 1 zLO (fun n=>by by_cases h:n∈Vδ D <;> simp[h])*T ∈
   cpVN d l:=by
  intro D hδ hδr;set Tδ:=X0 (d:=d) l (indicator (Vδ D) fun _=>(1:KK)) (mCs.indicator (t0 D)) 1 zLO (fun n=>by by_cases h:n∈Vδ D <;> simp[h])*T
  have d5:Vδ D⊆Q6 d I r (-q):=by
   rintro _ ⟨⟨b,u⟩,⟨hξ,_⟩,rfl⟩;exact ⟨(b,u),⟨hξ,trivial⟩,rfl⟩
  have h526:∀ j:CPH d l,(Tδ j:(Rd d)×O->KK) =ᵐ[volume.prod l] fun p =>
   indicator (Vδ D) g (p.1+ᵥp.2)*j (p.1+v (p.1+ᵥp.2),p.2):=by
   intro j;filter_upwards[G8 l (indicator (Vδ D) fun _=>(1:KK)) (mCs.indicator (t0 D)) 1 zLO _ (T j),S7 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 j] with p h1 h2;dsimp only[Tδ,ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply];rw[h1,h2]
   by_cases hp:p.1+ᵥp.2∈Vδ D
   . rw[iom hp,oMl,iom (d5 hp),iom hp]
   . rw[ion hp,ion hp,zMl,zMl]
  let E:∀ (m:ℕ),(Ix d m)->Set O:=fun m e =>
   Vδ D∩{x:O | v x+q∈M6 d r m e}
  have m1:∀ m e,MSt (E m e):=fun m e =>
   (t0 D).inter ((h830.add mCs) (Q67 r m e))
  have u1:∀ m,Pairwise (Disjoint on E m):=fun m α₁ a2 hne=>by
   rw[Function.onFun,dLf];rintro x ⟨_,h1⟩ ⟨_,h2⟩;exact dLf.mp (Q43 r hr m hne) h1 h2
  have x8:∀ m x,x∈Vδ D->∃! e:Ix d m,x∈E m e:=by
   intro m x hx
   have hdom:(Q7 d I r hr xi0 x).1∈Q2 d I r (-q):=by
    rcases d5 hx with ⟨⟨b,u⟩,⟨hξ,_⟩,heq⟩;rwa[<- heq,Y2 I r hr xi0 hF]
   have hsp:=Z6 I r hr xi0 hF hdom
   have u7:v x+q∈Metric.ball (0:Rd d) r:=by
    have h1:v x+q=-((Q7 d I r hr xi0 ((-q)+ᵥ(Q7 d I r hr xi0 x).1.1)).2.1):=by
     simp only[v,Q3];abel
    rw[h1,mBl,dZR,nNg];have hlt:=hsp.2.1;rw[mBl,dZR] at hlt;linarith
   have n7:v x+q∈⋃ e,M6 d r m e:=by rwa[Q60 r hr m]
   rcases mIU.mp n7 with ⟨e,hα⟩
   exact ⟨e,⟨hx,hα⟩,fun α' hα'=>by
    by_contra hne;exact dLf.mp (u1 m hne) hα' ⟨hx,hα⟩⟩
  let c:∀ (m:ℕ),(Ix d m)->(Rd d):=fun m e i =>
   (-q) i - r+Q0 d r m e i
  have h79:∀ m e x,x∈E m e->‖v x - c m e‖<=2*r / (2^m:RR):=by
   intro m e x ⟨_,hα⟩;rw[pNC (by positivity)];intro i;have hi:=hα.2 i (mUv i);simp only[mIc,pAA] at hi;simp only[Pi.sub_apply,c,Pi.neg_apply,Q0,rNA];rw[abs_le];constructor <;> linarith
  have h510:∀ m e,‖c m e‖<=‖q‖+r:=by
   intro m e
   have g5:‖c m e+q‖<=r:=by
    rw[pNC hr.le];intro i;have hstep:0 < 2*r / (2^m:RR):=by positivity
    have hα0:(0:RR)<=(e i:RR):=Nat.cast_nonneg _;have hα1:(e i:RR)<=(2^m:RR):=by exact_mod_cast (e i).2.le
    have h2m:(2^m:RR)≠0:=by positivity
    have m9:(2*r / (2^m:RR))*(2^m:RR)=2*r:=div_mul_cancel₀ _ h2m
    have hle:Q0 d r m e i<=2*r:=by
     simp only[Q0]
     calc (2*r / (2^m:RR))*(e i:RR)
         <= (2*r / (2^m:RR))*(2^m:RR):=mLL hα1 hstep.le
       _=2*r:=m9
    have hge:0<=Q0 d r m e i:=mNN hstep.le hα0;simp only[pAA,c,Pi.neg_apply,rNA,neg_add_cancel_comm,abs_le];constructor <;> linarith
   calc ‖c m e‖=‖(c m e+q) - q‖:=by congr 1;abel
     _<=‖c m e+q‖+‖q‖:=nSL _ _
     _<=‖q‖+r:=by linarith
  have h146:∀ m:ℕ,2*r / (2^m:RR) < D →
   Pairwise (Disjoint on fun e:Ix d m=>(c m e+ᵥ·) '' E m e):=by
   intro m hm α₁ a2 hne;rw[Function.onFun,dLf];rintro z ⟨x₁,hx₁,rfl⟩ ⟨x₂,hx₂,heq⟩;rcases hx₁.1 with ⟨⟨η₁,u₁⟩,⟨hη₁,hu₁⟩,rfl⟩;rcases hx₂.1 with ⟨⟨η₂,u₂⟩,⟨hη₂,hu₂⟩,rfl⟩;have h293:=Z6 I r hr xi0 hF hη₁;have h292:=Z6 I r hr xi0 hF hη₂
   have hβ₁:v (fB d I r (η₁,u₁))=Q3 d I r hr xi0 (-q) η₁:=by
    simp only[v,Y2 I r hr xi0 hF]
   have hβ₂:v (fB d I r (η₂,u₂))=Q3 d I r hr xi0 (-q) η₂:=by
    simp only[v,Y2 I r hr xi0 hF]
   set w₁:=u₁.1+(c m α₁ - Q3 d I r hr xi0 (-q) η₁);set w₂:=u₂.1+(c m a2 - Q3 d I r hr xi0 (-q) η₂)
   have hw₁:w₁∈Metric.ball (0:Rd d) r:=by
    rw[mBl,dZR];have hd1:=h79 m α₁ _ hx₁;rw[hβ₁,nSN] at hd1;have h586:‖u₁.1‖ < r - D:=hu₁
    calc ‖w₁‖<=‖u₁.1‖+‖c m α₁ - Q3 d I r hr xi0 (-q) η₁‖:=nAL _ _
      _ < (r - D)+D:=add_lt_add h586 (lt_of_le_of_lt hd1 hm)
      _=r:=by ring
   have hw₂:w₂∈Metric.ball (0:Rd d) r:=by
    rw[mBl,dZR];have hd2:=h79 m a2 _ hx₂;rw[hβ₂,nSN] at hd2;have h585:‖u₂.1‖ < r - D:=hu₂
    calc ‖w₂‖<=‖u₂.1‖+‖c m a2 - Q3 d I r hr xi0 (-q) η₂‖:=nAL _ _
      _ < (r - D)+D:=add_lt_add h585 (lt_of_le_of_lt hd2 hm)
      _=r:=by ring
   have hz₁:c m α₁+ᵥfB d I r (η₁,u₁)=fB d I r (Q4 d I r hr xi0 (-q) η₁,⟨w₁,hw₁⟩):=by
    change c m α₁+ᵥ(u₁.1+ᵥη₁.1)=w₁+ᵥ(Q4 d I r hr xi0 (-q) η₁).1;rw[<- h293.2.2.1,vVd,vVd];congr 1;simp only[w₁];abel
   have hz2:c m a2+ᵥfB d I r (η₂,u₂)=fB d I r (Q4 d I r hr xi0 (-q) η₂,⟨w₂,hw₂⟩):=by
    change c m a2+ᵥ(u₂.1+ᵥη₂.1)=w₂+ᵥ(Q4 d I r hr xi0 (-q) η₂).1;rw[<- h292.2.2.1,vVd,vVd];congr 1;simp only[w₂];abel
   have h826:Q4 d I r hr xi0 (-q) η₁=Q4 d I r hr xi0 (-q) η₂:=by
    have h788:fB d I r (Q4 d I r hr xi0 (-q) η₁,⟨w₁,hw₁⟩)=fB d I r (Q4 d I r hr xi0 (-q) η₂,⟨w₂,hw₂⟩):=by
     dsimp only at heq;exact hz₁.symm.trans (heq.symm.trans hz2)
    exact (Prod.mk.inj (hF.injective h788)).1
   have h828:η₁=η₂:=by
    have:=cAg (Q4 d I r hr xi0 (-(-q))) h826;rwa[h293.2.2.2.2.1,h292.2.2.2.2.1] at this
   subst h828;have h1:Q3 d I r hr xi0 (-q) η₁+q∈M6 d r m α₁:=by simpa[hβ₁] using hx₁.2
   have h2:Q3 d I r hr xi0 (-q) η₁+q∈M6 d r m a2:=by simpa[hβ₂] using hx₂.2
   exact dLf.mp (Q43 r hr m hne) h1 h2
  let X:ℕ->CPH d l →L[KK] CPH d l:=fun m =>
   ∑ e:Ix d m,X0 (d:=d) l (indicator (E m e) g) (j6.indicator (m1 m e)) C hC (fun x=>by by_cases h:x∈E m e <;> simp[h,g,h9,hC])*K1 l (-c m e)
  have h672:∀ m,X m∈cpVN d l:=fun m =>
   sMm fun e _=>mMm (Q21 l _ _ C hC _) (Q14 l _)
  have h359:∀ m (j:CPH d l),(X m j:(Rd d)×O->KK) =ᵐ[volume.prod l] fun p =>
   ∑ e:Ix d m,indicator (E m e) g (p.1+ᵥp.2)*j (p.1+c m e,p.2):=by
   intro m j
   have k6:∀ (F:Finset (Ix d m)) (u:(Ix d m)->CPH d l),(∑ e∈F,u e:CPH d l) =ᵐ[volume.prod l] fun p=>∑ e∈F,(u e:(Rd d)×O->KK) p:=by
    intro F u
    induction F using Finset.cons_induction with
    | empty=>filter_upwards[lpZ KK 2 (volume.prod l)] with p hp;simpa using hp
    | cons e F hα ih =>
     rw[fSC2];filter_upwards[lpA (u e) (∑ v∈F,u v),ih] with p h1 h2;simp only[pAA] at h1;rw[h1,h2,fSC2]
   have h102:∀ e:Ix d m,((X0 (d:=d) l (indicator (E m e) g) (j6.indicator (m1 m e)) C hC (fun x=>by by_cases h:x∈E m e <;> simp[h,g,h9,hC])*K1 l (-c m e)) j:(Rd d)×O->KK) =ᵐ[volume.prod l] fun p=>indicator (E m e) g (p.1+ᵥp.2)*j (p.1+c m e,p.2):=by
    intro e;filter_upwards[G8 l (indicator (E m e) g) (j6.indicator (m1 m e)) C hC _ (K1 l (-c m e) j),G3 l (-c m e) j] with p h1 h2;simp only[ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,sNA] at h1 h2 ⊢;rw[h1,h2]
   have h673:X m j=∑ e:Ix d m,(X0 (d:=d) l (indicator (E m e) g) (j6.indicator (m1 m e)) C hC (fun x=>by by_cases h:x∈E m e <;> simp[h,g,h9,hC])*K1 l (-c m e)) j:=by
    simp[X,Finset.sum_apply]
   rw[h673];filter_upwards[k6 Finset.univ _,aeA.mpr h102] with p h1 h2;rw[h1];exact fSC rfl fun e _=>h2 e
  have h520:∀ m:ℕ,2*r / (2^m:RR) < D →
   ∀ j:CPH d l,‖X m j‖<=C*‖j‖:=by
   intro m hm j
   have hsq:‖X m j‖^2<=(C*‖j‖)^2:=by
    rw[J3,mPw,J3]
    have hpw:(fun p:(Rd d)×O=>‖(X m j:(Rd d)×O->KK) p‖^2) =ᵐ[volume.prod l] fun p=>∑ e:Ix d m,indicator (E m e) (fun x=>‖g x‖^2) (p.1+ᵥp.2)*‖(j:(Rd d)×O->KK) (p.1+c m e,p.2)‖^2:=by
     filter_upwards[h359 m j] with p hp;rw[hp]
     by_cases hV:p.1+ᵥp.2∈Vδ D
     . obtain ⟨a0,hα₀,p0⟩:=x8 m (p.1+ᵥp.2) hV
       rw[fSS a0,fSS a0]
       . rw[iom hα₀,iom hα₀,nML,mPw]
       . intro e _ hne
         have hnot:p.1+ᵥp.2∉E m e:=fun h=>hne (p0 e h);rw[ion hnot,zMl]
       . intro h;exact absurd (fMU a0) h
       . intro e _ hne
         have hnot:p.1+ᵥp.2∉E m e:=fun h=>hne (p0 e h);rw[ion hnot,zMl]
       . intro h;exact absurd (fMU a0) h
     . have hnot:∀ e,p.1+ᵥp.2∉E m e:=fun e h=>hV h.1
       simp[hnot]
    rw[iCA hpw]
    have h349:∀ e:Ix d m,Integrable (fun p:(Rd d)×O =>
     indicator (E m e) (fun x=>‖g x‖^2) (p.1+ᵥp.2)*‖(j:(Rd d)×O->KK) (p.1+c m e,p.2)‖^2) (volume.prod l):=by
     intro e
     have hL2:MemLp (fun p:(Rd d)×O=>(j:(Rd d)×O->KK) (p.1+c m e,p.2)) 2 (volume.prod l):=by
      convert (lpM j).comp_measurePreserving (Y0 l (-c m e)) using 1
      funext p;simp[sNA]
     refine (hL2.norm.integrable_sq.const_mul (C^2)).mono' ?_ (fEF fun p=>?_)
     . exact (((j6.norm.pow_const 2).indicator (m1 m e)).comp cVA.measurable).aestronglyMeasurable.mul (hL2.norm.aestronglyMeasurable.pow 2)
     . rw[rNN (mNN (by by_cases h:p.1+ᵥp.2∈E m e <;> simp[h,sNN]) (sNN _))]
       refine mLR ?_ (sNN _)
       by_cases h:p.1+ᵥp.2∈E m e
       . rw[iom h];exact pLE (nNN _) (h9 _) 2
       . rw[ion h];positivity
    have f5:∀ (s:Set O) (p:(Rd d)×O),‖indicator s (fun _=>(1:RR)) (p.1+ᵥp.2)*‖(j:(Rd d)×O->KK) p‖^2‖ ≤
     ‖(j:(Rd d)×O->KK) p‖^2:=fun s p=>by
     by_cases h:p.1+ᵥp.2∈s
     . rw[iom h,oMl,rNN (sNN _)]
     . rw[ion h,zMl,nS0];exact sNN _
    have h463:∀ e:Ix d m,∫ p:(Rd d)×O,indicator (E m e) (fun x=>‖g x‖^2) (p.1+ᵥp.2)*‖(j:(Rd d)×O->KK) (p.1+c m e,p.2)‖^2 ∂(volume.prod l) ≤
     C^2*∫ p:(Rd d)×O,indicator ((c m e+ᵥ·) '' E m e) (fun _=>(1:RR)) (p.1+ᵥp.2)*‖(j:(Rd d)×O->KK) p‖^2 ∂(volume.prod l):=by
     intro e;have h868:=Y0 l (-c m e)
     have h104:MSt ((c m e+ᵥ·) '' E m e):=by
      have heq:(c m e+ᵥ·) '' E m e=((-c m e)+ᵥ·)⁻¹'E m e:=by
       ext y;simp only[mIm,mPI];exact ⟨fun ⟨x,hx,hxy⟩=>by rw[<- hxy,nVV];exact hx,fun hy=>⟨(-c m e)+ᵥy,hy,vNV _ _⟩⟩
      rw[heq];exact (cCV (-c m e)).measurable (m1 m e)
     have h404:Integrable (fun p:(Rd d)×O =>
      indicator ((c m e+ᵥ·) '' E m e) (fun _=>(1:RR)) (p.1+ᵥp.2)*‖(j:(Rd d)×O->KK) p‖^2) (volume.prod l) :=
      (lpM j).norm.integrable_sq.mono' (((mCs.indicator h104).comp cVA.measurable).aestronglyMeasurable.mul ((aSM j).norm.pow 2)) (fEF fun p=>f5 _ p)
     let eT:((Rd d)×O) ≃ᵐ ((Rd d)×O) :=
      (MeasurableEquiv.subRight (-c m e)).prodCongr (MeasurableEquiv.refl O)
     have h352:MP eT (volume.prod l) (volume.prod l):=h868
     rw[<- h352.integral_comp' (g:=fun p:(Rd d)×O =>
      indicator ((c m e+ᵥ·) '' E m e) (fun _=>(1:RR)) (p.1+ᵥp.2)*‖(j:(Rd d)×O->KK) p‖^2),<- iCM]
     refine iMO (h349 e) (((h352.integrable_comp_emb eT.measurableEmbedding).mpr h404).const_mul (C^2)) fun ⟨t,n⟩=>?_
     have h506:((MeasurableEquiv.subRight (-c m e)).prodCongr (MeasurableEquiv.refl O)) (t,n)=(t+c m e,n):=by
      change (t - -c m e,n)=(t+c m e,n);simp[sNA]
     dsimp only[eT,Function.comp_apply];rw[h506]
     have h97:(t+c m e)+ᵥn∈(c m e+ᵥ·) '' E m e↔t+ᵥn∈E m e:=by
      rw[add_comm,aVd];exact ⟨fun ⟨x,hx,hxy⟩=>(vadd_left_cancel (c m e) hxy) ▸ hx,fun h=>⟨t+ᵥn,h,rfl⟩⟩
     by_cases h:t+ᵥn∈E m e
     . rw[iom h,iom (h97.mpr h),oMl]
       exact mLR (pLE (nNN _) (h9 _) 2) (sNN _)
     . rw[ion h,ion (mt h97.mp h)];simp
    rw[integral_finset_sum _ fun e _=>h349 e]
    calc ∑ e:Ix d m,∫ p:(Rd d)×O,
            indicator (E m e) (fun x=>‖g x‖^2) (p.1+ᵥp.2)*‖(j:(Rd d)×O->KK) (p.1+c m e,p.2)‖^2 ∂(volume.prod l)
        <= ∑ e:Ix d m,C^2*∫ p:(Rd d)×O,indicator ((c m e+ᵥ·) '' E m e) (fun _=>(1:RR)) (p.1+ᵥp.2)*‖(j:(Rd d)×O->KK) p‖^2 ∂(volume.prod l):=Finset.sum_le_sum fun e _=>h463 e
      _=C^2*∑ e:Ix d m,∫ p:(Rd d)×O,indicator ((c m e+ᵥ·) '' E m e) (fun _=>(1:RR)) (p.1+ᵥp.2)*‖(j:(Rd d)×O->KK) p‖^2 ∂(volume.prod l):=(fMS _ _ _).symm
      _=C^2*∫ p:(Rd d)×O,(∑ e:Ix d m,indicator ((c m e+ᵥ·) '' E m e) (fun _=>(1:RR)) (p.1+ᵥp.2)*‖(j:(Rd d)×O->KK) p‖^2) ∂(volume.prod l):=by
          congr 1;symm
          refine integral_finset_sum _ fun e _=>?_
          have h104:MSt ((c m e+ᵥ·) '' E m e):=by
            have heq:(c m e+ᵥ·) '' E m e=((-c m e)+ᵥ·)⁻¹'E m e:=by
              ext y;simp only[mIm,mPI];exact ⟨fun ⟨x,hx,hxy⟩=>by rw[<- hxy,nVV];exact hx,fun hy=>⟨(-c m e)+ᵥy,hy,vNV _ _⟩⟩
            rw[heq];exact (cCV (-c m e)).measurable (m1 m e)
          exact (lpM j).norm.integrable_sq.mono' (((mCs.indicator h104).comp cVA.measurable).aestronglyMeasurable.mul ((aSM j).norm.pow 2)) (fEF fun p=>f5 _ p)
      _<=C^2*∫ p:(Rd d)×O,‖(j:(Rd d)×O->KK) p‖^2 ∂(volume.prod l):=by
          refine mLL (iMO ?_ (lpM j).norm.integrable_sq fun p=>?_) (sNN C)
          . refine integrable_finset_sum _ fun e _=>?_
            have h104:MSt ((c m e+ᵥ·) '' E m e):=by
              have heq:(c m e+ᵥ·) '' E m e=((-c m e)+ᵥ·)⁻¹'E m e:=by
                ext y;simp only[mIm,mPI];exact ⟨fun ⟨x,hx,hxy⟩=>by rw[<- hxy,nVV];exact hx,fun hy=>⟨(-c m e)+ᵥy,hy,vNV _ _⟩⟩
              rw[heq];exact (cCV (-c m e)).measurable (m1 m e)
            exact (lpM j).norm.integrable_sq.mono' (((mCs.indicator h104).comp cVA.measurable).aestronglyMeasurable.mul ((aSM j).norm.pow 2)) (fEF fun p=>f5 _ p)
          . rw[<- fSM]
            have h462:∑ e:Ix d m,indicator ((c m e+ᵥ·) '' E m e) (fun _=>(1:RR)) (p.1+ᵥp.2)<=1:=by
              by_cases hex:∃ a0,p.1+ᵥp.2∈(c m a0+ᵥ·) '' E m a0
              . rcases hex with ⟨a0,hα₀⟩
                rw[fSS a0]
                . rw[iom hα₀]
                . intro e _ hne
                  exact ion (dLf.mp (h146 m hm hne.symm) hα₀) _
                . intro h;exact absurd (fMU a0) h
              . push Not at hex
                have h0:∀ e,indicator ((c m e+ᵥ·) '' E m e) (fun _=>(1:RR)) (p.1+ᵥp.2)=0:=fun e=>ion (hex e) _;simp_rw[h0];simp
            calc (∑ e,indicator ((c m e+ᵥ·) '' E m e) (fun _=>(1:RR)) (p.1+ᵥp.2)) *
                  ‖(j:(Rd d)×O->KK) p‖^2
                <= 1*‖(j:(Rd d)×O->KK) p‖^2:=mLR h462 (sNN _)
              _=‖(j:(Rd d)×O->KK) p‖^2:=oMl _
   nlinarith [nNN (X m j),mNN hC (nNN j)]
  have h426:∀ j:CPH d l,‖Tδ j‖<=C*‖j‖:=by
   intro j
   have hsq:‖Tδ j‖^2<=(C*‖j‖)^2:=by
    have v7:=K7 l hmp;have p6:=Y8 l I r hd hr xi0 hmp h6 hF (-q)
    have h803:‖T j‖<=C*‖j‖:=by
     have h316:MBl (fun B=>f (Q4 d I r hr xi0 (-q) B)):=h7.comp (W3 I r hr xi0 hF (-q));have h186:∀ B,‖f (Q4 d I r hr xi0 (-q) B)‖<=C:=fun _=>h9 _;have h1:‖Q9 l hmp (X7 l I r hd hr xi0 hmp h6 hF (-q) (fun B=>f (Q4 d I r hr xi0 (-q) B)) h316 C hC h186 (Q9 l hmp j))‖ ≤
      C*‖j‖:=by
      have h235:∀ w:CPH d l,‖Q9 l hmp w‖=‖w‖:=by
       intro w
       have w7:⟪Q9 l hmp w,Q9 l hmp w⟫_KK=⟪w,w⟫_KK:=by
        rw[<- cAR,<- cSA,L9];change ⟪w,(Q9 l hmp*Q9 l hmp) w⟫_KK=⟪w,w⟫_KK;rw[L1];rfl
       have hsq':‖Q9 l hmp w‖^2=‖w‖^2:=by
        rw[iSK,iSK] at w7
        exact_mod_cast w7
       nlinarith [nNN (Q9 l hmp w),nNN w]
      rw[h235]
      have h808:∀ w:CPH d l,‖X7 l I r hd hr xi0 hmp h6 hF (-q) (fun B=>f (Q4 d I r hr xi0 (-q) B)) h316 C hC h186 w‖<=C*‖w‖:=fun w=>by
       have:=ContinuousLinearMap.le_opNorm (X7 l I r hd hr xi0 hmp h6 hF (-q) (fun B=>f (Q4 d I r hr xi0 (-q) B)) h316 C hC h186) w;exact this.trans (mLR (LinearMap.mkContinuous_norm_le _ hC _) (nNN w))
      simpa[h235] using h808 (Q9 l hmp j)
     exact h1
    have h813:‖Tδ j‖<=‖T j‖:=by
     have hsqM:‖Tδ j‖^2<=‖T j‖^2:=by
      rw[J3,J3]
      refine iMA (lpM (Tδ j)).norm.integrable_sq (lpM (T j)).norm.integrable_sq ?_
      filter_upwards[G8 l (indicator (Vδ D) fun _=>(1:KK)) (mCs.indicator (t0 D)) 1 zLO _ (T j)] with p hp;dsimp only[Tδ,ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply];rw[hp,nML,mPw]
      by_cases h:p.1+ᵥp.2∈Vδ D
      . rw[iom h,nS1,one_pow,oMl]
      . rw[ion h,nS0,zP2 tN2,zMl];exact sNN _
     nlinarith [nNN (Tδ j),nNN (T j)]
    exact pLE (nNN _) (h813.trans h803) 2
   nlinarith [nNN (Tδ j),mNN hC (nNN j)]
  have h198:∀ (A:(Rd d)->KK) (E_ω:Set O),Continuous A->HasCompactSupport A->MSt E_ω →
   ∀ u:CPH d l,
   (u:(Rd d)×O->KK) =ᵐ[volume.prod l] (fun p=>A p.1*indicator E_ω (fun _=>(1:KK)) p.2) →
   Tendsto (fun m=>X m u) atTop (𝓝 (Tδ u)):=by
   intro A E_ω hφc hφs hEω u hu;have h732:UniformContinuous A:=hφs.uniformContinuous_of_continuous hφc;obtain ⟨M,hM⟩:=hφs.exists_bound_of_continuous hφc;have hM0:0<=M:=le_trans (nNN (A 0)) (hM 0);obtain ⟨R,hR⟩:=(Metric.isBounded_iff_subset_closedBall (0:Rd d)).mp hφs.isBounded;have hR0:0<=max R 0:=le_max_right _ _;set R':=max R 0+‖q‖+r;have h80:MSt (Metric.closedBall (0:Rd d) R'×ˢ(univ:Set O)):=Metric.isClosed_closedBall.measurableSet.prod msU
   have h420:(volume.prod l) (Metric.closedBall (0:Rd d) R'×ˢ(univ:Set O)) < ⊤:=by
    rw[mPP,measure_univ,mOn];exact ProperSpace.isCompact_closedBall _ _ |>.measure_lt_top
   have h846:∀ m e,∀ᵐ p ∂(volume.prod l),(u:(Rd d)×O->KK) (p.1+c m e,p.2)=A (p.1+c m e)*indicator E_ω (fun _=>(1:KK)) p.2:=fun m e=>by
    filter_upwards[(Y0 l (-c m e)).quasiMeasurePreserving.ae_eq_comp hu] with p hp;simpa[Function.comp_apply,sNA] using hp
   have h845:∀ᵐ p ∂(volume.prod l),p.1+ᵥp.2∈Vδ D → (u:(Rd d)×O->KK) (p.1+v (p.1+ᵥp.2),p.2)=A (p.1+v (p.1+ᵥp.2))*indicator E_ω (fun _=>(1:KK)) p.2:=by
    have v7:=K7 l hmp;have p6:=Y8 l I r hd hr xi0 hmp h6 hF (-q);have b8:MSt ((univ:Set (Rd d))×ˢQ6 d I r (-q)):=msU.prod (W4 I r hF (-q));have h1:=v7.quasiMeasurePreserving.ae_eq_comp hu;have h2:=(aeI b8).mp (p6.quasiMeasurePreserving.ae_eq_comp (aeR h1));filter_upwards[v7.quasiMeasurePreserving.ae h2] with p hp hV;have h596:=hp ⟨trivial,d5 hV⟩
    have hpt:(-(Q5 d I r hr xi0 (-q) (-p.1,p.1+ᵥp.2)).1,(Q5 d I r hr xi0 (-q) (-p.1,p.1+ᵥp.2)).1+ᵥ(Q5 d I r hr xi0 (-q) (-p.1,p.1+ᵥp.2)).2)=(p.1+v (p.1+ᵥp.2),p.2):=by
     simp only[Q5,if_pos (d5 hV),v];apply pEx
     . dsimp only;abel
     . dsimp only;rw[vVd,vVd]
       have:-p.1 - Q3 d I r hr xi0 (-q) (Q7 d I r hr xi0 (p.1+ᵥp.2)).1+Q3 d I r hr xi0 (-q) (Q7 d I r hr xi0 (p.1+ᵥp.2)).1+p.1=0:=by abel
       rw[this,zero_vadd]
    have h858:-(Q5 d I r hr xi0 (-q) (-p.1,p.1+ᵥp.2)).1=p.1+v (p.1+ᵥp.2):=cAg Prod.fst hpt;have h857:(Q5 d I r hr xi0 (-q) (-p.1,p.1+ᵥp.2)).1+ᵥ(Q5 d I r hr xi0 (-q) (-p.1,p.1+ᵥp.2)).2=p.2:=cAg Prod.snd hpt;simpa[Function.comp_apply,h858,h857] using h596
   have x4:Tendsto (fun m=>‖X m u - Tδ u‖^2) atTop (𝓝 0):=by
    have h75:∀ m,‖X m u - Tδ u‖^2=∫ p:(Rd d)×O,‖((X m u - Tδ u:CPH d l):(Rd d)×O->KK) p‖^2 ∂(volume.prod l):=fun m=>J3 _;simp_rw[h75];have f3:(0:RR)=∫ _:(Rd d)×O,(0:RR) ∂(volume.prod l):=by simp
    rw[f3];have h663:Integrable (indicator (Metric.closedBall (0:Rd d) R'×ˢ(univ:Set O)) (fun _=>(2*C*M)^2)) (volume.prod l):=integrable_indicator_iff h80 |>.mpr (integrableOn_const h420.ne)
    have h234:∀ᵐ p:(Rd d)×O ∂(volume.prod l),(∀ m,((X m u - Tδ u:CPH d l):(Rd d)×O->KK) p=(∑ e:Ix d m,indicator (E m e) g (p.1+ᵥp.2)*(A (p.1+c m e)*indicator E_ω (fun _=>(1:KK)) p.2)) - indicator (Vδ D) g (p.1+ᵥp.2)*(A (p.1+v (p.1+ᵥp.2))*indicator E_ω (fun _=>(1:KK)) p.2)):=by
     have h779:∀ m,∀ᵐ p ∂(volume.prod l),((X m u - Tδ u:CPH d l):(Rd d)×O->KK) p=(∑ e:Ix d m,indicator (E m e) g (p.1+ᵥp.2)*(A (p.1+c m e)*indicator E_ω (fun _=>(1:KK)) p.2)) - indicator (Vδ D) g (p.1+ᵥp.2)*(A (p.1+v (p.1+ᵥp.2))*indicator E_ω (fun _=>(1:KK)) p.2):=by
      intro m;filter_upwards[lpB (X m u) (Tδ u),h359 m u,h526 u,aeA.mpr (h846 m),h845] with p hsub hX1 hT1 huc huβ;simp only[Pi.sub_apply] at hsub;rw[hsub,hX1,hT1];congr 1
      . exact fSC rfl fun e _=>by rw[huc e]
      . by_cases hV:p.1+ᵥp.2∈Vδ D
        . rw[iom hV,huβ hV]
        . rw[ion hV,zMl,zMl]
     exact aeA.mpr h779
    refine eTC _ (fun m=>(aSM _).norm.pow 2)
     h663 (fun m=>?_) ?_
    . filter_upwards[h234] with p hp
      rw[rNN (sNN _),hp m]
      by_cases hV:p.1+ᵥp.2∈Vδ D
      . obtain ⟨a0,hα₀,p0⟩:=x8 m (p.1+ᵥp.2) hV
        rw[fSS a0]
        . rw[iom hα₀,iom hV,<- mul_sub]
          by_cases hpR:p.1∈Metric.closedBall (0:Rd d) R'
          . rw[iom (show p∈Metric.closedBall 0 R'×ˢuniv from ⟨hpR,trivial⟩)]
            have h1:‖g (p.1+ᵥp.2)*(A (p.1+c m a0)*indicator E_ω (fun _=>(1:KK)) p.2 - A (p.1+v (p.1+ᵥp.2))*indicator E_ω (fun _=>(1:KK)) p.2)‖<=2*C*M:=by
             rw[nML,<- sub_mul,nML]
             have hE1:‖indicator E_ω (fun _=>(1:KK)) p.2‖<=1:=by
              by_cases h:p.2∈E_ω <;> simp[h]
             have hd:‖A (p.1+c m a0) - A (p.1+v (p.1+ᵥp.2))‖<=2*M:=(nSL _ _).trans (by linarith [hM (p.1+c m a0),hM (p.1+v (p.1+ᵥp.2))])
             calc ‖g (p.1+ᵥp.2)‖*(‖A (p.1+c m a0) - A (p.1+v (p.1+ᵥp.2))‖ *
                     ‖indicator E_ω (fun _=>(1:KK)) p.2‖)
                 <= C*((2*M)*1):=mul_le_mul (h9 _) (mul_le_mul hd hE1 (nNN _) (by linarith)) (by positivity) hC
               _=2*C*M:=by ring
            exact pLE (nNN _) h1 2
          . have hgt:R' < ‖p.1‖:=by simpa[mCB,dZR] using hpR
            have hβ_norm:‖v (p.1+ᵥp.2)‖<=‖q‖+r:=by
             have hdom:(Q7 d I r hr xi0 (p.1+ᵥp.2)).1∈Q2 d I r (-q):=by
              rcases d5 hV with ⟨⟨b,u⟩,⟨hξ,_⟩,heq⟩;rwa[<- heq,Y2 I r hr xi0 hF]
             have hsp:=Z6 I r hr xi0 hF hdom;have hlt:=hsp.2.1;rw[mBl,dZR] at hlt;have h1:v (p.1+ᵥp.2)=(-q) - (Q7 d I r hr xi0 ((-q)+ᵥ(Q7 d I r hr xi0 (p.1+ᵥp.2)).1.1)).2.1:=rfl;rw[h1]
             calc ‖(-q) - _‖<=‖-q‖+‖_‖:=nSL _ _
               _<=‖q‖+r:=by rw[nNg];linarith
            have hφ1:A (p.1+c m a0)=0:=by
             by_contra hne
             have q2:=hR (subset_tsupport A (Function.mem_support.mpr hne));rw[mCB,dZR] at q2;have:‖p.1‖<=‖p.1+c m a0‖+‖c m a0‖:=calc ‖p.1‖=‖(p.1+c m a0) - c m a0‖:=by congr 1;abel
              _<=‖p.1+c m a0‖+‖c m a0‖:=nSL _ _
             linarith [h510 m a0,le_max_left R 0]
            have hφ2:A (p.1+v (p.1+ᵥp.2))=0:=by
             by_contra hne
             have q2:=hR (subset_tsupport A (Function.mem_support.mpr hne));rw[mCB,dZR] at q2;have:‖p.1‖<=‖p.1+v (p.1+ᵥp.2)‖+‖v (p.1+ᵥp.2)‖:=calc ‖p.1‖=‖(p.1+v (p.1+ᵥp.2)) - v (p.1+ᵥp.2)‖:=by congr 1;abel
              _<=‖p.1+v (p.1+ᵥp.2)‖+‖v (p.1+ᵥp.2)‖:=nSL _ _
             linarith [le_max_left R 0]
            rw[hφ1,hφ2,zMl,sNZ,mZr,nS0,zP2 tN2]
            by_cases h:p∈Metric.closedBall 0 R'×ˢuniv <;> simp[h,sNN]
        . intro e _ hne;rw[ion (fun h=>hne (p0 e h)),zMl]
        . intro h;exact absurd (fMU a0) h
      . have hnot:∀ e,p.1+ᵥp.2∉E m e:=fun e h=>hV h.1
        simp only[ion hV,zMl,sub_zero];have h29:∑ e:Ix d m,indicator (E m e) g (p.1+ᵥp.2)*(A (p.1+c m e)*indicator E_ω (fun _=>(1:KK)) p.2)=0:=fSZ fun e _=>by rw[ion (hnot e),zMl]
        rw[h29,nS0,zP2 tN2]
        by_cases h:p∈Metric.closedBall 0 R'×ˢuniv <;> simp[h,sNN]
    . filter_upwards[h234] with p hp
      by_cases hV:p.1+ᵥp.2∈Vδ D
      . rw[mTA]
        intro G hε;set B:=√G / (C+1);have hη:0 < B:=div_pos (Real.sqrt_pos.mpr hε) (by linarith);obtain ⟨o,hγ,huc⟩:=Metric.uniformContinuous_iff.mp h732 B hη;obtain ⟨N₀,hN0⟩:=exists_nat_gt (2*r / o);refine ⟨N₀,fun m hm=>?_⟩;rw[Real.dist_eq,sub_zero,abs_of_nonneg (sNN _),hp m];obtain ⟨a0,hα₀,p0⟩:=x8 m (p.1+ᵥp.2) hV;rw[fSS a0]
        . rw[iom hα₀,iom hV,<- mul_sub,<- sub_mul]
          have h2m:(2*r / o) < (2^m:RR):=by
           calc 2*r / o < (N₀:RR):=hN0
             _<=(m:RR):=by exact_mod_cast hm
             _ < (2^m:RR):=by exact_mod_cast Nat.lt_two_pow_self
          have hstep:2*r / (2^m:RR) < o:=(div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hγ).mp h2m |> fun h=>by linarith)
          have h411:dist (p.1+c m a0) (p.1+v (p.1+ᵥp.2)) < o:=by
           rw[dEN,add_sub_add_left_eq_sub,nSN];exact lt_of_le_of_lt (h79 m a0 _ hα₀) hstep
          have hφd:‖A (p.1+c m a0) - A (p.1+v (p.1+ᵥp.2))‖ < B:=by
           simpa[dEN] using huc h411
          have hE1:‖indicator E_ω (fun _=>(1:KK)) p.2‖<=1:=by
           by_cases h:p.2∈E_ω <;> simp[h]
          have hlt:‖g (p.1+ᵥp.2)*((A (p.1+c m a0) - A (p.1+v (p.1+ᵥp.2)))*indicator E_ω (fun _=>(1:KK)) p.2)‖ < √G:=by
           rw[nML,nML]
           calc ‖g (p.1+ᵥp.2)‖*(‖A (p.1+c m a0) - A (p.1+v (p.1+ᵥp.2))‖ *
                   ‖indicator E_ω (fun _=>(1:KK)) p.2‖)
               <= C*(‖A (p.1+c m a0) - A (p.1+v (p.1+ᵥp.2))‖*1):=mul_le_mul (h9 _) (mLL hE1 (nNN _)) (by positivity) hC
             _=C*‖A (p.1+c m a0) - A (p.1+v (p.1+ᵥp.2))‖:=by rw[mOn]
             _<=C*B:=mLL hφd.le hC
             _ < (C+1)*B:=by nlinarith
             _=√G:=mul_div_cancel₀ _ (by linarith)
          calc ‖g (p.1+ᵥp.2)*((A (p.1+c m a0) - A (p.1+v (p.1+ᵥp.2))) *
                  indicator E_ω (fun _=>(1:KK)) p.2)‖^2
              < (√G)^2:=by nlinarith [nNN (g (p.1+ᵥp.2)*((A (p.1+c m a0) - A (p.1+v (p.1+ᵥp.2)))*indicator E_ω (fun _=>(1:KK)) p.2)),Real.sqrt_nonneg G]
            _=G:=Real.sq_sqrt hε.le
        . intro e _ hne;rw[ion (fun h=>hne (p0 e h)),zMl]
        . intro h;exact absurd (fMU a0) h
      . have hev:∀ m,‖((X m u - Tδ u:CPH d l):(Rd d)×O->KK) p‖^2=0:=by
         intro m;rw[hp m,ion hV,zMl,sub_zero];have hnot:∀ e,p.1+ᵥp.2∉E m e:=fun e h=>hV h.1;have h29:∑ e:Ix d m,indicator (E m e) g (p.1+ᵥp.2)*(A (p.1+c m e)*indicator E_ω (fun _=>(1:KK)) p.2)=0:=fSZ fun e _=>by rw[ion (hnot e),zMl]
         rw[h29,nS0,zP2 tN2]
        exact (tCN (x:=(0:RR))).congr fun m=>(hev m).symm
   rw[tendsto_iff_norm_sub_tendsto_zero];have h103:=(Real.continuous_sqrt.tendsto 0).comp x4;rw[Real.sqrt_zero] at h103;refine h103.congr fun m=>by simp[Real.sqrt_sq (nNN _)]
  obtain ⟨m₀,hm₀⟩:=exists_nat_gt (2*r / D)
  have h641:∀ m ≥ m₀,2*r / (2^m:RR) < D:=fun m hm=>by
   have h1:2*r / D < (2^m:RR):=calc
    2*r / D < (m₀:RR):=hm₀
    _<=(m:RR):=by exact_mod_cast hm
    _ < (2^m:RR):=by exact_mod_cast Nat.lt_two_pow_self
   exact (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hδ).mp h1 |> fun h=>by linarith)
  have h254:∀ j:CPH d l,Tendsto (fun k=>X (k+m₀) j) atTop (𝓝 (Tδ j)):=by
   intro j;rw[mTA];intro G hε
   have h397:j∈Submodule.topologicalClosure (Submodule.span KK
    {u:CPH d l |
     ∃ (A:(Rd d)->KK) (E_ω:Set O),Continuous A/\HasCompactSupport A/\MSt E_ω ∧ (u:(Rd d)×O->KK) =ᵐ[volume.prod l] fun p=>A p.1*indicator E_ω (fun _=>(1:KK)) p.2}):=by
    rw[Q73];trivial
   obtain ⟨ψ₀,h366,h122⟩:=Metric.mem_closure_iff.mp h397 (G / (3*(C+1))) (by positivity)
   have h365:Tendsto (fun m=>X m ψ₀) atTop (𝓝 (Tδ ψ₀)):=by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ h366
    . rintro u ⟨A,E_ω,hφc,hφs,hEω,hu⟩;exact h198 A E_ω hφc hφs hEω u hu
    . simpa using tCN
    . intro x y _ _ hx hy;simpa[map_add] using hx.add hy
    . intro a x _ hx;simpa[map_smul] using hx.const_smul a
   obtain ⟨K₀,hK0⟩:=Metric.tendsto_atTop.mp h365 (G / 3) (by linarith);refine ⟨K₀,fun k hk=>?_⟩;have hkm:m₀<=k+m₀:=Nat.le_add_left _ _;have hk':K₀<=k+m₀:=le_trans hk (Nat.le_add_right _ _);rw[dEN] at h122 ⊢;have h1:‖X (k+m₀) (j - ψ₀)‖<=C*‖j - ψ₀‖:=h520 (k+m₀) (h641 _ hkm) (j - ψ₀);have h2:‖Tδ (j - ψ₀)‖<=C*‖j - ψ₀‖:=h426 (j - ψ₀);have h3:‖X (k+m₀) ψ₀ - Tδ ψ₀‖ < G / 3:=by simpa[dEN] using hK0 (k+m₀) hk'
   have h848:X (k+m₀) j - Tδ j=X (k+m₀) (j - ψ₀)+(X (k+m₀) ψ₀ - Tδ ψ₀) - Tδ (j - ψ₀):=by
    simp only[map_sub];abel
   have hCε:C*‖j - ψ₀‖ < G / 3:=by
    have hlt:‖j - ψ₀‖ < G / (3*(C+1)):=h122
    have h1':(C+1)*‖j - ψ₀‖ < G / 3:=by
     have:=mul_lt_mul_of_pos_left hlt (show (0:RR) < C+1 by linarith)
     rwa[show (C+1)*(G / (3*(C+1)))=G / 3 by field_simp] at this
    nlinarith [nNN (j - ψ₀)]
   calc ‖X (k+m₀) j - Tδ j‖
       = ‖X (k+m₀) (j - ψ₀)+(X (k+m₀) ψ₀ - Tδ ψ₀) - Tδ (j - ψ₀)‖:=by rw[h848]
     _<=‖X (k+m₀) (j - ψ₀)+(X (k+m₀) ψ₀ - Tδ ψ₀)‖+‖Tδ (j - ψ₀)‖:=nSL _ _
     _<=‖X (k+m₀) (j - ψ₀)‖+‖X (k+m₀) ψ₀ - Tδ ψ₀‖+‖Tδ (j - ψ₀)‖:=by
         linarith [nAL (X (k+m₀) (j - ψ₀)) (X (k+m₀) ψ₀ - Tδ ψ₀)]
     _ < G / 3+G / 3+G / 3:=by linarith
     _=G:=by ring
  exact R9 (cpVN d l) (fun k=>h672 (k+m₀)) h254
 let D:ℕ->RR:=fun k=>r / (k+2:RR);have h604:∀ k,0 < D k:=fun k=>by positivity
 have h739:∀ k,D k < r:=fun k=>div_lt_self hr (by exact_mod_cast (show 1 < k+2 by omega))
 let Tk:ℕ->CPH d l →L[KK] CPH d l:=fun k =>
  X0 (d:=d) l (indicator (Vδ (D k)) fun _=>(1:KK)) (mCs.indicator (t0 (D k))) 1 zLO (fun n=>by by_cases h:n∈Vδ (D k) <;> simp[h])*T
 refine R9 (cpVN d l) (fun k=>h525 (D k) (h604 k) (h739 k)) fun j=>?_
 have x4:Tendsto (fun k=>‖Tk k j - T j‖^2) atTop (𝓝 0):=by
  simp_rw[J3];have f3:(0:RR)=∫ _:(Rd d)×O,(0:RR) ∂(volume.prod l):=by simp
  rw[f3]
  have hae:∀ᵐ p:(Rd d)×O ∂(volume.prod l),(∀ k,((Tk k j - T j:CPH d l):(Rd d)×O->KK) p=(indicator (Vδ (D k)) (fun _=>(1:KK)) (p.1+ᵥp.2) - 1)*(T j:(Rd d)×O->KK) p) ∧ (T j:(Rd d)×O->KK) p=indicator (Q6 d I r (-q)) g (p.1+ᵥp.2)*j (p.1+v (p.1+ᵥp.2),p.2):=by
   have h784:∀ k,∀ᵐ p ∂(volume.prod l),((Tk k j - T j:CPH d l):(Rd d)×O->KK) p=(indicator (Vδ (D k)) (fun _=>(1:KK)) (p.1+ᵥp.2) - 1)*(T j:(Rd d)×O->KK) p:=fun k=>by
    filter_upwards[lpB (Tk k j) (T j),G8 l (indicator (Vδ (D k)) fun _=>(1:KK)) (mCs.indicator (t0 (D k))) 1 zLO _ (T j)] with p hsub hM;simp only[Pi.sub_apply] at hsub;dsimp only[Tk,ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply] at hsub ⊢;rw[hsub,hM];ring
   filter_upwards[aeA.mpr h784,S7 l I r hd hr xi0 hmp h6 hF q f h7 C hC h9 j] with p h1 h2;exact ⟨h1,h2⟩
  refine eTC (fun p=>‖(T j:(Rd d)×O->KK) p‖^2) (fun k=>(aSM _).norm.pow 2) (lpM (T j)).norm.integrable_sq (fun k=>?_) ?_
  . filter_upwards[hae] with p hp
    rw[rNN (sNN _),hp.1 k,nML,mPw]
    by_cases h:p.1+ᵥp.2∈Vδ (D k)
    . rw[iom h,sNZ,nS0,zP2 tN2,zMl];exact sNN _
    . rw[ion h,zero_sub,nNg,nS1,one_pow,oMl]
  . filter_upwards[hae] with p hp
    by_cases q2:p.1+ᵥp.2∈Q6 d I r (-q)
    . rcases q2 with ⟨⟨b,u⟩,⟨hξ,_⟩,heq⟩
      have h749:‖u.1‖ < r:=by have h:=u.2;rwa[mBl,dZR] at h
      obtain ⟨K₀,hK0⟩:=exists_nat_gt (r / (r - ‖u.1‖))
      have hev:∀ k ≥ K₀,‖((Tk k j - T j:CPH d l):(Rd d)×O->KK) p‖^2=0:=by
       intro k hk
       have hδk:D k < r - ‖u.1‖:=by
        have hlt:r / (r - ‖u.1‖) < (k+2:RR):=by
         have:(K₀:RR)<=(k:RR):=by exact_mod_cast hk
         linarith
        exact (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ (sub_pos.mpr h749)).mp hlt |> fun h=>by linarith)
       have hpV:p.1+ᵥp.2∈Vδ (D k):=⟨(b,u),⟨hξ,show ‖u.1‖ < r - D k by linarith⟩,heq⟩
       rw[hp.1 k,iom hpV,sNZ,zMl,nS0,zP2 tN2]
      exact tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨K₀,fun k hk=>(hev k hk).symm⟩)
    . have hev:∀ k,‖((Tk k j - T j:CPH d l):(Rd d)×O->KK) p‖^2=0:=by
       intro k;rw[hp.1 k,hp.2,ion q2,zMl,mZr,nS0,zP2 tN2]
      exact (tCN (x:=(0:RR))).congr fun k=>(hev k).symm
 rw[tendsto_iff_norm_sub_tendsto_zero];have h103:=(Real.continuous_sqrt.tendsto 0).comp x4;rw[Real.sqrt_zero] at h103
 refine h103.congr fun k=>by
  dsimp only[Function.comp_apply,Tk];exact Real.sqrt_sq (nNN _)
lemma Q75 (hd:0 < d) (hr:0 < r) (xi0:I) (hmp:Hmp d l) (h6:IsClosed I) (hF:IOE (fB d I r)) (S':CPH d l →L[KK] CPH d l) (hS':S'∈(cpVN d l).commutant):((ContinuousLinearMap.adjoint (W9 l I r hr xi0 hF).toContinuousLinearMap).comp S').comp (W9 l I r hr xi0 hF).toContinuousLinearMap∈(gVN d l I r).commutant:=by
 set W:=(W9 l I r hr xi0 hF).toContinuousLinearMap;set Wstar:=ContinuousLinearMap.adjoint W;have h38:∀ (R':CPH d l →L[KK] CPH d l),R'∈(cpVN d l).commutant →
  ∀ g∈gG d l I r,((Wstar.comp R').comp W)*g=g*((Wstar.comp R').comp W):=by
  intro R' hR' g hg;rcases hg with ⟨k,q0,⟨C₀,h181⟩,k7,k4,k2⟩;set C:=max C₀ 0;have hC:0<=C:=le_max_right _ _;have q4:∀ o,‖k o‖<=C:=fun o=>(h181 o).trans (le_max_left _ _);set B:=(Wstar.comp R').comp W
  have h77:∀ n:ℕ,B*Y3 l I r hd hr xi0 hmp h6 hF q0 hC q4 n=Y3 l I r hd hr xi0 hmp h6 hF q0 hC q4 n*B:=by
   intro n;set qn:=Z2 d n;set fn:=X5 I r hr xi0 hF k n;have s7:=G7 I r hr xi0 h6 hF q0 n;have u9:=F6 I r hr xi0 hF hC q4 n;set gn:=Y3 l I r hd hr xi0 hmp h6 hF q0 hC q4 n;set Ln:=F1 l I r hd hr xi0 hmp h6 hF qn fn s7 C hC u9;have h537:Ln∈cpVN d l:=Q84 l I r hd hr xi0 hmp h6 hF qn fn s7 C hC u9;have h688:R'*Ln=Ln*R':=(hR' Ln (Or.inl h537)).symm
   have h815:Ln.comp W=W.comp gn:=cEx0 fun a =>
    T2 l I r hd hr xi0 hmp h6 hF qn fn s7 C hC u9 a
   have h283:Wstar.comp Ln=gn.comp Wstar:=by
    set fnStar:I->KK:=indicator (Q2 d I r (-qn)) (fun b=>star (fn (Q4 d I r hr xi0 (-qn) b)));have f8:MBl fnStar:=(cSt.measurable.comp (s7.comp (W3 I r hr xi0 hF (-qn)))).indicator (Z9 I r hF (-qn)).measurableSet
    have c7:∀ b,‖fnStar b‖<=C:=fun b=>by
     by_cases h:b∈Q2 d I r (-qn)
     . simpa[fnStar,h] using u9 _
     . simp[fnStar,h,hC]
    have h466:star Ln=F1 l I r hd hr xi0 hmp h6 hF (-qn) fnStar f8 C hC c7:=Q94 l I r hd hr xi0 hmp h6 hF qn fn s7 C hC u9;have h464:star gn=V1 l I r hd hr xi0 hmp h6 hF (-qn) fnStar f8 C hC c7:=R4 l I r hd hr xi0 hmp h6 hF qn fn s7 C hC u9
    have z3:(star Ln).comp W=W.comp (star gn):=by
     rw[h466,h464]
     exact cEx0 fun a =>
      T2 l I r hd hr xi0 hmp h6 hF (-qn) fnStar f8 C hC c7 a
    have h165:=cAg ContinuousLinearMap.adjoint z3;simp only[cAC,cSA,cAA] at h165;exact h165
   change B.comp gn=gn.comp B
   calc B.comp gn
       = Wstar.comp (R'.comp (W.comp gn)):=by simp only[B,cCO]
     _=Wstar.comp (R'.comp (Ln.comp W)):=by rw[<- h815]
     _=Wstar.comp ((R'*Ln).comp W):=by
         simp only[ContinuousLinearMap.mul_def,cCO]
     _=Wstar.comp ((Ln*R').comp W):=by rw[h688]
     _=(Wstar.comp Ln).comp (R'.comp W):=by
         simp only[ContinuousLinearMap.mul_def,cCO]
     _=(gn.comp Wstar).comp (R'.comp W):=by rw[h283]
     _=gn.comp B:=by simp only[B,cCO]
  refine cEx0 fun a=>?_
  have y5:=M9 l I r hd hr xi0 hmp h6 hF q0 hC q4 k4 k2 a;have h614:=M9 l I r hd hr xi0 hmp h6 hF q0 hC q4 k4 k2 (B a);have h1:Tendsto (fun N=>B (∑ n∈Finset.range N,Y3 l I r hd hr xi0 hmp h6 hF q0 hC q4 n a))
   atTop (𝓝 ((B*g) a)) :=
   (B.continuous.tendsto _).comp y5
  have heq:(fun N=>B (∑ n∈Finset.range N,Y3 l I r hd hr xi0 hmp h6 hF q0 hC q4 n a))=fun N=>∑ n∈Finset.range N,Y3 l I r hd hr xi0 hmp h6 hF q0 hC q4 n (B a):=by
   funext N;rw[map_sum]
   refine fSC rfl fun n _=>?_
   exact cAg (fun F:GH d l I r →L[KK] GH d l I r=>F a) (h77 n)
  rw[heq] at h1;exact tNH h1 h614
 refine V4 (fun g hg=>(h38 S' hS' g hg).symm) ?_
 have x3:star ((Wstar.comp S').comp W)=(Wstar.comp (star S')).comp W:=by
  simp only[cSA,cAC,cAA,Wstar,cCO]
 rw[x3];exact fun g hg=>(h38 (star S') (star_mem hS') g hg).symm
theorem Z10 (hd:0 < d) (hr:0 < r) (_hfree:∀ (t:Rd d) (a:O),t+ᵥa=a->t=0) (hmp:Hmp d l) (_hunique:∀ b:Measure O,IsProbabilityMeasure b → (∀ t:Rd d,MP (t+ᵥ·) b b)->b=l) (h6:IsClosed I) (h8:∀ a:O,∃ t:Rd d,t+ᵥa∈I) (hF:IOE (fB d I r)):IsFullCorner (gVN d l I r) (cpVN d l):=by
 obtain ⟨xi0⟩:=Q36 I l h8;obtain ⟨q,c3,q9,j7⟩:=S5 l I r hd hr hmp hF;obtain ⟨q',m3,k8,v4⟩:=Q46 l I r hd hr hmp hF;exact T9 (gVN d l I r) (cpVN d l)
  q c3 q9 q' m3 k8
  (W9 l I r hr xi0 hF)
  (Q37 l I r hd hr xi0 hmp h6 hF c3 q9 j7 m3 k8 v4)
  (Q97 l I r hd hr xi0 hmp h8 hF j7)
  (Q92 l I r hd hr xi0 hmp h8 hF j7 v4)
  (fun T hT=>Q85 l I r hd hr xi0 hmp h6 h8 hF c3 T hT)
  (fun S' hS'=>Q75 l I r hd hr xi0 hmp h6 hF S' hS')
end Stage8
end
end OMA.P_mo_144456
theorem OMA.solution : type_of% @OMA.S_mo_144456.main := by
  intro d hd Ω _ _ _ _ _ _ _ μ _ Ξ r hr hfree hmp hunique hΞ_closed hΞ_complete hΦ
  exact ⟨OMA.P_mo_144456.Q99 μ Ξ r hd hr hfree hmp hunique hΞ_closed hΞ_complete hΦ,
         OMA.P_mo_144456.Z10 μ Ξ r hd hr hfree hmp hunique hΞ_closed hΞ_complete hΦ⟩
