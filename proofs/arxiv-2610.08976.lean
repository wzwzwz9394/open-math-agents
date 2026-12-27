import OMAStatements.S_arxiv_2610_08976
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
-- Earlier partial proof by: gpt-6.3-astra
open OMA.S_arxiv_2610_08976
open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff ENNReal FourierTransform Topology Real
noncomputable section
namespace bQ
abbrev n0 (n:ℕ):=Fin n->Bool
def sign (b:Bool):ℂ:=if b then 1 else-1
def u1 {n:ℕ} (z:Fin n->ℂ) (e:n0 n):ℂ:=∑j,sign (e j)*z j
def u7 {n:ℕ} (z:Fin n->ℂ):ℝ:=∑j,‖z j‖^2
private lemma li{n:ℕ}(z:Fin (n+1)->ℂ)(f:ℂ->ℝ):(∑e:n0 (n+1),f (u1 z e))=∑e:n0 n,(f (u1 (λj=>z j.succ) e+z 0)+f (u1 (λj=>z j.succ) e-z 0)):=by
 rw[<-(Fin.consEquiv (λ_:Fin (n+1)=>Bool)).sum_comp,Fintype.sum_prod_type,Fintype.sum_bool,<-Finset.sum_add_distrib];refine Finset.sum_congr rfl λe _=>?_;change f (u1 z (Fin.cons true e))+f (u1 z (Fin.cons false e))=_;simp only[u1,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,sign,if_true,Bool.false_eq_true,if_false,one_mul,neg_mul,sub_eq_add_neg];rw[add_comm (z 0),add_comm (-z 0)]
private lemma tG(x y:ℂ):‖x+y‖^4+‖x-y‖^4<=2*‖x‖^4+12*‖y‖^2*‖x‖^2+2*‖y‖^4:=by
 have h:=pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2;rw[sq_abs,mul_pow]at h;rw[show(4:ℕ)=2*2 by decide,pow_mul ‖x+y‖,pow_mul ‖x-y‖,norm_add_sq_real,norm_sub_sq_real];rw[show(2:ℕ)*2=4 by decide];linarith only[h]
lemma tH{n:ℕ}(z:Fin n->ℂ):(∑e:n0 n,‖u1 z e‖^2)=(2:ℝ)^n*u7 z∧(∑e:n0 n,‖u1 z e‖^4)<=3*(2:ℝ)^n*(u7 z)^2:=by
 induction n with
 | zero=>simp[u1,u7]
 | succ n ih=>
  let w:Fin n->ℂ:=λj=>z j.succ
  obtain⟨hm,hf⟩:=ih w
  have he:u7 z=‖z 0‖^2+u7 w:=by
   rw[u7,Fin.sum_univ_succ];rfl
  have hc:(Fintype.card (n0 n):ℝ)=2^n:=by
   simp[n0]
  rw[he,li z (λx=>‖x‖^2),li z (λx=>‖x‖^4)];constructor
  ·simp_rw[parallelogram_law_with_norm ℂ];rw[<-Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc,hm];ring
  ·refine(Finset.sum_le_sum (s:=Finset.univ) (λe _=>tG (u1 w e) (z 0))).trans ?_;rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc,hm];have hp:0<=(2:ℝ)^n*‖z 0‖^4:=by positivity
   rw[pow_succ (2:ℝ) n];linarith only[hf,hp]
lemma tI{n:ℕ}(z:Fin n->ℂ){a:ℝ} (ha:0<a)(hz:3*a^2<=u7 z):(2:ℝ)^n<=9*∑e:n0 n,(if a<‖u1 z e‖ then(1:ℝ)else 0):=by
 have j7:0<u7 z:=lt_of_lt_of_le (by positivity) hz;have h (e:n0 n):6*u7 z*‖u1 z e‖^2-‖u1 z e‖^4-2*u7 z^2<=9*u7 z^2*(if a<‖u1 z e‖ then(1:ℝ)else 0):=by
  split
  ·linarith only[sq_nonneg (‖u1 z e‖^2-3*u7 z),sq_nonneg (u7 z)]
  ·rename_i he
   have p2:=pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt he) 2;have hh:3*‖u1 z e‖^2<=u7 z:=by linarith
   linarith only[mul_le_mul_of_nonneg_left hh j7.le,pow_nonneg (norm_nonneg (u1 z e)) 4]
 have ht:=Finset.sum_le_sum (s:=Finset.univ) λe _=>h e
 obtain⟨hm,hf⟩:=tH z;have hc:(Fintype.card (n0 n):ℝ)=2^n:=by simp[n0]
 rw[Finset.sum_sub_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,hm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc,<-Finset.mul_sum]at ht;apply le_of_mul_le_mul_left _ (sq_pos_of_pos j7);linarith only[hf,ht]
def R8 {n:ℕ} (v:Fin n->L2) (e:n0 n):L2:=∑i,sign (e i)•v i
lemma tJ{n:ℕ}(v:Fin n->L2):∀ᵐ x ∂(volume:Measure Engel),∀e:n0 n,R8 v e x=u1 (λi=>v i x) e:=by
 refine ae_all_iff.mpr λe=>?_;have hs:∀ᵐ x ∂(volume:Measure Engel),∀i:Fin n,(sign (e i)•v i:L2) x=sign (e i)*v i x:=ae_all_iff.mpr λi=>Lp.coeFn_smul _ _
 filter_upwards [Lp.coeFn_finsetSum Finset.univ (λi=>sign (e i)•v i),hs]with x hx h;unfold R8 u1;rw[hx,Finset.sum_apply];exact Finset.sum_congr rfl λi _=>h i
lemma tK{v:L2}{a M:ℝ}(ha:0<a)(hM:0<=M) (hv:weakL1 v<=ENNReal.ofReal M)(B:Set Engel):a*(volume.restrict B).real {x | a<‖v x‖}<=M:=by
 let A:={x:Engel | a<‖v x‖};have hx:ENNReal.ofReal a*(volume.restrict B) A<=ENNReal.ofReal M:=(mul_le_mul_right (Measure.restrict_apply_le B A) _).trans ((le_iSup (λt:{r:ℝ//0<r}=>
    ENNReal.ofReal t.val*volume {x:Engel | t.val<‖v x‖}) ⟨a,ha⟩).trans hv)
 have ht:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hx;rw[ENNReal.toReal_mul,ENNReal.toReal_ofReal ha.le,ENNReal.toReal_ofReal hM]at ht;exact ht
lemma tL{n:ℕ}(v:Fin n->L2)(B:Set Engel) (hB:volume B<⊤){a M:ℝ}(ha:0<a)(hM:0<=M) (hl:∀ᵐ x ∂volume.restrict B,3*a^2<=u7 (λi=>v i x)) (hu:∀e,weakL1 (R8 v e)<=ENNReal.ofReal M):a*volume.real B<=9*M:=by
 let μ:=(volume:Measure Engel).restrict B;have:IsFiniteMeasure μ:=⟨by simpa[μ]using hB⟩;let A:=λe:n0 n=>{x:Engel | a<‖R8 v e x‖}
 have hA (e:n0 n):MeasurableSet (A e):=measurableSet_lt measurable_const (Lp.stronglyMeasurable (R8 v e)).measurable.norm;have hi (e:n0 n):Integrable ((A e).indicator (1:Engel->ℝ)) μ:=(integrable_const (1:ℝ)).indicator (hA e);have ey:∀ᵐ x ∂μ,(2:ℝ)^n<=9*∑e:n0 n,(A e).indicator (1:Engel->ℝ) x:=by
  filter_upwards [hl,ae_restrict_of_ae (s:=B) (tJ v)]with x hx he;simpa only[A,Set.indicator,Set.mem_ofPred_eq,Pi.one_apply,he]using tI (λi=>v i x) ha hx
 have hc:=integral_mono_ae (integrable_const ((2:ℝ)^n)) ((integrable_finsetSum _ (λe _=>hi e)).const_mul 9) ey;rw[integral_const,smul_eq_mul,integral_const_mul,integral_finsetSum _ (λe _=>hi e)]at hc;have hr:μ.real univ=volume.real B:=by simp[Measure.real,μ]
 simp_rw[hr,integral_indicator_one (hA _)]at hc;have hs:=Finset.sum_le_sum (s:=Finset.univ) λe _=>tK ha hM (hu e) B
 rw[<-Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]at hs;have tM:(Fintype.card (n0 n):ℝ)=2^n:=by simp[n0]
 rw[tM]at hs;change a*(∑e:n0 n,μ.real (A e))<=(2:ℝ)^n*M at hs;apply le_of_mul_le_mul_left _ (show 0<(2:ℝ)^n by positivity);linarith only[mul_le_mul_of_nonneg_left hc ha.le,hs]
abbrev x2:=Ici (0:ℝ)->ℂ
abbrev Op:=L2→L[ℂ] L2
def R9 (F:x2):Prop:=∃M:ℝ,∀s,‖F s‖<=M
def T0 {n:ℕ} (F:Fin n->x2) (e:n0 n):x2:=λs=>∑i,sign (e i)*F i s
def ez {n:ℕ} (T:Fin n->Op) (e:n0 n):Op:=∑i,sign (e i)•T i
lemma lj{n:ℕ}(T:Fin n->Op)(e:n0 n)(u:L2):ez T e u=R8 (λi=>T i u) e:=by
 simp only[ez,sum_apply,smul_apply,R8]
lemma tN{n:ℕ}{F:Fin n->x2} (hf:∀i,Measurable (F i))(e:n0 n):Measurable (T0 F e):=Finset.measurable_fun_sum _ λi _=>measurable_const.mul (hf i)
lemma tO{n:ℕ}{F:Fin n->x2} (hf:∀i,R9 (F i))(e:n0 n):R9 (T0 F e):=by
 unfold R9 at hf;choose M hM using hf;refine⟨∑i,M i,λs=>(norm_sum_le _ _).trans ?_⟩;refine Finset.sum_le_sum λi _=>?_;have hs:‖sign (e i)‖=1:=by unfold sign;split<;>simp
 rw[norm_mul,hs,one_mul];exact hM i s
lemma lk{n:ℕ}(F:Fin n->x2)(e:n0 n)(r:ℝ):extendMultiplier (T0 F e) r=∑i,sign (e i)*extendMultiplier (F i) r:=by
 by_cases h:0<=r<;>simp[extendMultiplier,h,T0]
lemma tP{R:SpectralResolution}(hR:IsEngelResolution R)(u:L2):IsFiniteMeasure (R.scalarMeasure u):=by
 constructor;rw[hR.2.2.2.1 u univ MeasurableSet.univ,hR.1,ContinuousLinearMap.id_apply];exact ENNReal.ofReal_lt_top
lemma ll{F:x2}(hF:Measurable F):Measurable (extendMultiplier F):=by
 have he:extendMultiplier F=(Ici (0:ℝ)).indicator (λr=>F ⟨max 0 r,mem_Ici.mpr (le_max_left 0 r)⟩):=by
  funext r;by_cases hr:0<=r<;>simp[extendMultiplier,hr]
 rw[he];exact(hF.comp (measurable_const.max measurable_id).subtype_mk).indicator measurableSet_Ici
lemma tQ{F:x2}(hf:Measurable F)(hb:R9 F) (μ:Measure ℝ)[IsFiniteMeasure μ]:Integrable (extendMultiplier F) μ:=by
 obtain⟨M,hM⟩:=hb;refine(integrable_const M).mono' (ll hf).aestronglyMeasurable ?_;refine ae_of_all _ λr=>?_;unfold extendMultiplier
 split
 ·exact hM _
 ·rw[norm_zero];exact(norm_nonneg _).trans (hM ⟨0,self_mem_Ici⟩)
lemma tR{R:SpectralResolution}(hR:IsEngelResolution R) {n:ℕ}{F:Fin n->x2}{T:Fin n->Op} (hm:∀i,Measurable (F i))(hb:∀i,R9 (F i)) (ht:∀i,IsMultiplier R (F i) (T i))(e:n0 n):IsMultiplier R (T0 F e) (ez T e):=by
 intro u;have:=tP hR u;simp only[lj,R8,inner_sum,inner_smul_right,lk];rw[integral_finsetSum _ (λi _=>(tQ (hm i) (hb i) (R.scalarMeasure u)).const_mul (sign (e i)))];simp_rw[integral_const_mul];exact Finset.sum_congr rfl λi _=>congrArg (sign (e i)* ·) (ht i u)
lemma lm{R:SpectralResolution}{F:x2}{S T:Op} (hs:IsMultiplier R F S)(ht:IsMultiplier R F T):S=T:=by
 have h:S.toLinearMap=T.toLinearMap:=by
  apply(ext_inner_map _ _).mp;intro u;change inner ℂ (S u) u=inner ℂ (T u) u;rw[<-inner_conj_symm,<-inner_conj_symm (T u) u,hs,ht]
 exact ContinuousLinearMap.ext λu=>DFunLike.congr_fun h u
def A4 (χ:ℝ->ℂ) (F:x2) (r:ℝ) (x:ℝ):=χ x*extendMultiplier F (r*x)
def fA (χ:ℝ->ℂ) (F:ℕ->x2):Prop:=∀r:ℝ,0<r→∀i j:ℕ,A4 χ (F i) r≠0->A4 χ (F j) r≠0->i=j
lemma tS(b:Bool)(g:ℝ->ℂ):sobolevTwo (λx=>sign b*g x)=sobolevTwo g:=by
 cases b
 ·have hn:𝓕 (λx=>sign false*g x)=λw=>-𝓕 g w:=by
   funext w;simp[Real.fourier_eq,sign,integral_neg]
  unfold sobolevTwo;simp only[hn,norm_neg]
 ·simp[sign]
lemma ln:sobolevTwo 0=0:=by
 have hz:𝓕 (0:ℝ->ℂ)=0:=by
  funext w;simp[Real.fourier_eq]
 simp[sobolevTwo,hz]
lemma tT{χ:ℝ->ℂ}{F:ℕ->x2}{M:ℝ≥0∞} (hs:fA χ F)(hb:∀i,localSobolevTwo χ (F i)<=M) {n:ℕ}(e:n0 n):localSobolevTwo χ (T0 (λi:Fin n=>F i) e)<=M:=by
 refine iSup_le λr=>?_;let g:=λi:Fin n=>A4 χ (F i) r.val
 have hg:A4 χ (T0 (λi:Fin n=>F i) e) r.val=λx=>∑i,sign (e i)*g i x:=by
  funext x;simp only[g,A4,lk,Finset.mul_sum];exact Finset.sum_congr rfl λi _=>mul_left_comm _ _ _
 change sobolevTwo (A4 χ _ r.val)<=M;rw[hg];by_cases ha:∃i:Fin n,g i≠0
 ·obtain⟨i,hi⟩:=ha;have he:(λx=>∑j,sign (e j)*g j x)=λx=>sign (e i)*g i x:=by
   funext x;apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i);intro j _ tU;have hj:g j=0:=by
    by_contra hj
    exact tU (Fin.ext (hs r.val r.property j i hj hi))
   simp[hj]
  rw[he,tS];exact(le_iSup (λr:{r:ℝ//0<r}=>
   sobolevTwo (A4 χ (F i) r.val)) r).trans (hb i)
 ·push Not at ha
  have he:(λx=>∑j,sign (e j)*g j x)=0:=by
   funext x;simp[ha]
  rw[he,ln];exact zero_le
def lq (χ:ℝ->ℂ):Prop:=χ≠0∧ContDiff ℝ ∞ χ∧HasCompactSupport χ∧tsupport χ⊆Ioi 0
def lr (R:SpectralResolution) (G:ℕ->ℕ->x2):Prop:=∃b c:ℝ,0<b∧0<c∧ ∀n:ℕ,∃(k:ℕ) (B:Set Engel) (u:L2),b<=volume.real B∧volume B<⊤∧MemLp (u:Engel->ℂ) 1 volume∧eLpNorm (u:Engel->ℂ) 1 volume<=1∧ ∀i:Fin n,∀T:Op,IsMultiplier R (G k i) T→∀ᵐ x ∂volume.restrict B,c<=‖T u x‖
theorem tV{R:SpectralResolution}(hR:IsEngelResolution R) {χ:ℝ->ℂ}(hχ:lq χ){G:ℕ->ℕ->x2}(tW:∀k i,Measurable (G k i)) (tX:∀k i,R9 (G k i))(tY:∀k,fA χ (G k)) {M:ℝ}(hM:0<=M)(tZ:∀k i,localSobolevTwo χ (G k i)<=ENNReal.ofReal M) (hl:lr R G):¬(type_of% @OMA.S_arxiv_2610_08976.main):=by
 intro h;obtain⟨C,hC,hT⟩:=h R hR χ hχ.1 hχ.2.1 hχ.2.2.1 hχ.2.2.2;obtain⟨b,c,hB,hc,lower⟩:=hl;let a:=9*(C*M)/b+1;have ha:0<a:=by unfold a;positivity
 have ta:9*(C*M)<a*b:=by
  unfold a;rw[add_mul,div_mul_cancel₀ _ hB.ne',one_mul];exact lt_add_of_pos_right _ hB
 obtain⟨n,hn⟩:=exists_nat_gt (3*a^2/c^2);have tb:=(div_lt_iff₀ (sq_pos_of_pos hc)).mp hn;obtain⟨k,B,u,tc,td,hu,te,tf⟩:=lower n;let F:=G k;have hm:=tW k;have hb:=tX k;have hs:=tY k;have hS:=tZ k;have ht (i:Fin n):∃T:Op,IsMultiplier R (F i) T:=by
  obtain⟨T,ht,_⟩:=hT (F i) (hm i) (hb i) ((hS i).trans_lt ENNReal.ofReal_lt_top);exact⟨T,ht⟩
 choose T ht using ht;let v:=λi:Fin n=>T i u
 have ey:∀ᵐ x ∂volume.restrict B,3*a^2<=u7 (λi=>v i x):=by
  have he:∀ᵐ x ∂volume.restrict B,∀i:Fin n,c<=‖v i x‖:=ae_all_iff.mpr λi=>tf i (T i) (ht i)
  filter_upwards [he]with x hx;refine tb.le.trans ?_;have heq:(n:ℝ)*c^2=∑_i:Fin n,c^2:=by simp
  rw[heq];exact Finset.sum_le_sum λi _=>pow_le_pow_left₀ hc.le (hx i) _
 apply ta.not_ge;refine(mul_le_mul_of_nonneg_left tc ha.le).trans ?_;refine tL v B td ha (mul_nonneg hC.le hM) ey ?_;intro e;let f:=λi:Fin n=>F i.val
 have ls:∀i,Measurable (f i):=λi=>hm i
 have lu:∀i,R9 (f i):=λi=>hb i
 have lv:=tT hs hS e;obtain⟨S,tg,th⟩:=hT (T0 f e) (tN ls e) (tO lu e) (lv.trans_lt ENNReal.ofReal_lt_top);have heq:=lm tg (tR hR ls lu ht e);have hh:=th u hu;rw[heq,lj]at hh;refine hh.trans ?_;rw[ENNReal.ofReal_mul hC.le];exact(mul_le_mul' (mul_le_mul_right lv _) te).trans_eq (mul_one _)
lemma ti{g:ℝ->ℂ}(hg:ContDiff ℝ ∞ g)(hk:HasCompactSupport g):(∫⁻ w:ℝ,ENNReal.ofReal (‖𝓕 g w‖^2))=∫⁻ x:ℝ,ENNReal.ofReal (‖g x‖^2):=by
 let f:=hk.toSchwartzMap hg;have hi:=(memLp_two_iff_integrable_sq_norm (f.memLp 2).1).mp (f.memLp 2);have ho:=(memLp_two_iff_integrable_sq_norm ((𝓕 f).memLp 2).1).mp ((𝓕 f).memLp 2);change(∫⁻ w:ℝ,ENNReal.ofReal (‖𝓕 f w‖^2))=∫⁻ x:ℝ,ENNReal.ofReal (‖f x‖^2);rw[<-ofReal_integral_eq_lintegral_ofReal ho (ae_of_all _ λ_=>sq_nonneg _),<-ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ λ_=>sq_nonneg _),SchwartzMap.integral_norm_sq_fourier]
lemma tj{g:ℝ->ℂ}(hg:ContDiff ℝ ∞ g)(hk:HasCompactSupport g) (w:ℝ):𝓕 (g-deriv (deriv g)) w=((1+(2*π*w)^2:ℝ):ℂ)*𝓕 g w:=by
 have hd:=(contDiff_infty_iff_deriv.mp hg).2;have bR:=(contDiff_infty_iff_deriv.mp hd).2;have h0:=hg.continuous.integrable_of_hasCompactSupport (μ:=volume) hk;have h1:=hd.continuous.integrable_of_hasCompactSupport (μ:=volume) hk.deriv;have h2:=bR.continuous.integrable_of_hasCompactSupport (μ:=volume) hk.deriv.deriv;have he:𝓕 (g-deriv (deriv g)) w=𝓕 g w-𝓕 (deriv (deriv g)) w:=by
  simp only[Real.fourier_eq,Pi.sub_apply,smul_sub];exact integral_sub ((Real.fourierIntegral_convergent_iff w).mpr h0) ((Real.fourierIntegral_convergent_iff w).mpr h2)
 rw[he,Real.fourier_deriv h1 (hd.differentiable (by simp)) h2,Real.fourier_deriv h0 (hg.differentiable (by simp)) h1];simp only[smul_eq_mul,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_ofNat];linear_combination-4*(π:ℂ)^2*(w:ℂ)^2*𝓕 g w*Complex.I_sq
lemma tl{g:ℝ->ℂ}(hg:ContDiff ℝ ∞ g)(hk:HasCompactSupport g):sobolevTwo g=(∫⁻ x:ℝ,ENNReal.ofReal (‖g x-deriv (deriv g) x‖^2))^(1/2:ℝ):=by
 have hd:=(contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hg).2).2;unfold sobolevTwo;congr 1;refine Eq.trans ?_ (ti (g:=g-deriv (deriv g)) (hg.sub hd) (hk.sub hk.deriv.deriv));apply lintegral_congr;intro w;rw[tj hg hk,norm_mul,Complex.norm_real,Real.norm_of_nonneg (show(0:ℝ)<=1+(2*π*w)^2 by positivity),mul_pow _ ‖𝓕 g w‖]
lemma tn{g:ℝ->ℂ}(hg:ContDiff ℝ ∞ g) (hs:tsupport g⊆Icc 1 2){C:ℝ}(hC:0<=C) (h:∀x∈Icc (1:ℝ) 2,‖g x-deriv (deriv g) x‖<=C):sobolevTwo g<=ENNReal.ofReal C:=by
 have hk:HasCompactSupport g:=isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs;rw[tl hg hk];have hl:(∫⁻ x:ℝ,ENNReal.ofReal (‖g x-deriv (deriv g) x‖^2))<=∫⁻ x:ℝ,(Icc (1:ℝ) 2).indicator (λ_=>ENNReal.ofReal (C^2)) x:=by
  refine lintegral_mono λx=>?_;by_cases hx:x∈Icc (1:ℝ) 2
  ·rw[Set.indicator_of_mem hx];exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (h x hx) _)
  ·have bS:x∉tsupport g:=mt (@hs x) hx;have J3:x∉tsupport (deriv g):=λhh=>bS (tsupport_deriv_subset hh)
   simp[image_eq_zero_of_notMem_tsupport bS,deriv_of_notMem_tsupport J3,hx]
 rw[lintegral_indicator measurableSet_Icc,setLIntegral_const,Real.volume_Icc]at hl;rw[show(2:ℝ)-1=1 by norm_num,ENNReal.ofReal_one,mul_one]at hl;refine(ENNReal.rpow_le_rpow hl (show(0:ℝ)<=1/2 by norm_num)).trans_eq ?_;rw[ENNReal.ofReal_pow hC,<-ENNReal.rpow_two,one_div,ENNReal.rpow_rpow_inv (by norm_num)]
structure u2 (ψ:ℝ->ℂ):Prop where
 nonzero:ψ≠0
 smooth:ContDiff ℝ ∞ ψ
 supp:tsupport ψ⊆Icc 1 2
lemma u2.lw{ψ:ℝ->ℂ}(h:u2 ψ):lq ψ:=⟨h.nonzero,h.smooth,isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) h.supp,λ_ hx=>lt_of_lt_of_le zero_lt_one (h.supp hx).1⟩
lemma u2.bound{ψ:ℝ->ℂ}(h:u2 ψ):∃M:ℝ,∀x,‖ψ x‖<=M:=h.lw.2.2.1.exists_bound_of_continuous h.smooth.continuous
def k6:ContDiffBump (3/2:ℝ):=⟨1/8,1/4,by norm_num,by norm_num⟩
def v4 (x:ℝ):ℂ:=k6 x
lemma aJ:u2 v4:=by
 constructor
 ·intro h;have hx:k6 (3/2)=1:=k6.one_of_mem_closedBall (Metric.mem_closedBall_self k6.rIn_pos.le);have hy:=congrFun h (3/2);simp[v4,hx]at hy
 ·exact Complex.ofRealCLM.contDiff.comp k6.contDiff
 ·have hs:Function.support v4⊆Icc (1:ℝ) 2:=by
   intro x hx;have hn:x∈Function.support k6:=by
    simpa[v4,Function.mem_support]using hx
   rw[k6.support_eq,Metric.mem_ball,Real.dist_eq,abs_lt]at hn;change-(1/4:ℝ)<x-3/2∧x-3/2<1/4 at hn;exact⟨by linarith,by linarith⟩
  exact closure_minimal hs isClosed_Icc
def u3 (a x:ℝ):ℂ:=Complex.exp (((a*x:ℝ):ℂ)*Complex.I)
lemma cz(a x:ℝ):‖u3 a x‖=1:=Complex.norm_exp_ofReal_mul_I _
lemma fB(a:ℝ):ContDiff ℝ ∞ (u3 a):=by
 unfold u3;exact((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp
lemma lx(a x:ℝ):HasDerivAt (u3 a) (u3 a x*(a*Complex.I)) x:=by
 have hd:HasDerivAt (λy:ℝ=>a*y) a x:=by
  simpa using(hasDerivAt_id' x).const_mul a
 exact(hd.ofReal_comp.mul_const Complex.I).cexp
def B6 (ψ:ℝ->ℂ) (L:ℝ):x2:=λE=>(L:ℂ)⁻¹^2*ψ (E.val/L^2)*u3 L (E.val/L^2)
lemma ly{ψ:ℝ->ℂ}(h:u2 ψ)(L:ℝ):Measurable (B6 ψ L):=by
 have J4:=h.smooth.continuous;have hp:=(fB L).continuous;unfold B6;apply Continuous.measurable;fun_prop
lemma tp{ψ:ℝ->ℂ}(h:u2 ψ)(L:ℝ):R9 (B6 ψ L):=by
 obtain⟨M,hm⟩:=h.bound;refine⟨‖(L:ℂ)⁻¹^2‖*M,λs=>?_⟩;rw[B6,norm_mul,cz,mul_one,norm_mul];exact mul_le_mul_of_nonneg_left (hm _) (norm_nonneg _)
def E0 (ψ:ℝ->ℂ) (t x:ℝ):ℂ:=ψ x*ψ (t*x)
def bT (ψ:ℝ->ℂ) (t x:ℝ):ℂ:=deriv ψ x*ψ (t*x)+ψ x*(t*deriv ψ (t*x))
def dA (ψ:ℝ->ℂ) (t x:ℝ):ℂ:=deriv (deriv ψ) x*ψ (t*x)+2*deriv ψ x*(t*deriv ψ (t*x))+ψ x*(t^2*deriv (deriv ψ) (t*x))
lemma fC{f:ℝ->ℂ}(hf:ContDiff ℝ ∞ f)(t x:ℝ):HasDerivAt (λy=>f (t*y)) ((t:ℂ)*deriv f (t*x)) x:=by
 have hd:HasDerivAt (λy:ℝ=>t*y) t x:=by
  simpa using(hasDerivAt_id' x).const_mul t
 simpa only[Complex.real_smul]using! ((hf.differentiable (by simp) (t*x)).hasDerivAt.scomp x hd)
lemma lz{ψ:ℝ->ℂ}(h:u2 ψ)(t x:ℝ):HasDerivAt (E0 ψ t) (bT ψ t x) x:=(h.smooth.differentiable (by simp) x).hasDerivAt.mul (fC h.smooth t x)
lemma tq{ψ:ℝ->ℂ}(h:u2 ψ)(t x:ℝ):HasDerivAt (bT ψ t) (dA ψ t x) x:=by
 have hd:=(contDiff_infty_iff_deriv.mp h.smooth).2;have h1:=(hd.differentiable (by simp) x).hasDerivAt.mul (fC h.smooth t x);have h2:=(h.smooth.differentiable (by simp) x).hasDerivAt.mul ((fC hd t x).const_mul (t:ℂ));convert! h1.add h2 using 1;unfold dA;ring
def y4 (ψ:ℝ->ℂ) (L t x:ℝ):ℂ:=(L:ℂ)⁻¹^2*E0 ψ t x*u3 (L*t) x
lemma ts{ψ:ℝ->ℂ}(h:u2 ψ)(L t:ℝ):ContDiff ℝ ∞ (y4 ψ L t):=by
 have hs:=h.smooth;have he:=fB (L*t);unfold y4 E0;fun_prop
lemma tu{ψ:ℝ->ℂ}(h:u2 ψ)(L t:ℝ):tsupport (y4 ψ L t)⊆Icc 1 2:=by
 refine closure_minimal (λx hx=>h.supp (subset_tsupport ψ ?_)) isClosed_Icc;exact λhz=>hx (by simp[y4,E0,hz])
lemma mA{ψ:ℝ->ℂ}(h:u2 ψ){r:ℝ}(hr:0<r)(L:ℝ):A4 ψ (B6 ψ L) r=y4 ψ L (r/L^2):=by
 funext x;by_cases hx:ψ x=0
 ·simp[A4,y4,E0,hx]
 have h1:1<=x:=(h.supp (subset_tsupport ψ hx)).1;have h0:0<=r*x:=mul_nonneg hr.le (by linarith);simp only[A4,extendMultiplier,dif_pos h0,B6,y4,E0,u3];rw[show r*x/L^2=r/L^2*x by ring,<-mul_assoc L (r/L^2) x];ring
def mB (ψ:ℝ->ℂ) (L t x:ℝ):ℂ:=(L:ℂ)⁻¹^2*bT ψ t x*u3 (L*t) x+(L:ℂ)⁻¹^2*E0 ψ t x*(u3 (L*t) x*((L*t:ℝ)*Complex.I))
lemma tv{ψ:ℝ->ℂ}(h:u2 ψ)(L t:ℝ):deriv (y4 ψ L t)=mB ψ L t:=by
 funext x;exact(((lz h t x).const_mul ((L:ℂ)⁻¹^2)).mul (lx (L*t) x)).deriv
def bU (ψ:ℝ->ℂ) (s t x:ℝ):ℂ:=(s:ℂ)^2*(E0 ψ t x-dA ψ t x)-2*s*bT ψ t x*(t*Complex.I)-E0 ψ t x*(t*Complex.I)^2
lemma tw{ψ:ℝ->ℂ}(h:u2 ψ){L:ℝ}(hL:0<L)(t x:ℝ):y4 ψ L t x-deriv (deriv (y4 ψ L t)) x=bU ψ L⁻¹ t x*u3 (L*t) x:=by
 rw[tv h];have hd:=lx (L*t) x;have h1:=((tq h t x).const_mul ((L:ℂ)⁻¹^2)).mul hd;have h2:=((lz h t x).const_mul ((L:ℂ)⁻¹^2)).mul (hd.mul_const (((L*t:ℝ):ℂ)*Complex.I));have he:=(h1.add h2).deriv;change deriv (mB ψ L t) x=_ at he;rw[he];unfold y4 bU;push_cast;have h':(L:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hL.ne';field_simp;ring
lemma tx{ψ:ℝ->ℂ}(h:u2 ψ):∃C:ℝ,0<=C∧ ∀s∈Icc (0:ℝ) 1,∀t∈Icc (1/2:ℝ) 2,∀x∈Icc (1:ℝ) 2,‖bU ψ s t x‖<=C:=by
 have h0:=h.smooth.continuous;have h1:=(contDiff_infty_iff_deriv.mp h.smooth).2.continuous;have h2:=(contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp h.smooth).2).2.continuous;let f:ℝ×ℝ×ℝ->ℂ:=λp=>bU ψ p.1 p.2.1 p.2.2
 have hf:Continuous f:=by
  unfold f bU E0 bT dA;fun_prop
 have hK:IsCompact (Icc (0:ℝ) 1×ˢ Icc (1/2:ℝ) 2×ˢ Icc (1:ℝ) 2):=isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc);obtain⟨C,hC⟩:=hK.exists_bound_of_continuousOn hf.continuousOn;exact⟨max 0 C,le_max_left _ _,λs hs t ht x hx=>
  (hC (s,t,x) ⟨hs,ht,hx⟩).trans (le_max_right _ _)⟩
lemma mC{ψ:ℝ->ℂ}(h:u2 ψ){L t:ℝ}(hp:y4 ψ L t≠0):t∈Icc (1/2:ℝ) 2:=by
 obtain⟨x,hx⟩:=Function.ne_iff.mp hp;have h1:ψ x≠0:=λh0=>hx (by simp[y4,E0,h0])
 have h2:ψ (t*x)≠0:=λh0=>hx (by simp[y4,E0,h0])
 obtain⟨J3,N4⟩:=h.supp (subset_tsupport ψ h1);obtain⟨ht1,ht2⟩:=h.supp (subset_tsupport ψ h2);have bS:0<x:=by linarith
 exact⟨le_of_mul_le_mul_right (by linarith) bS,le_of_mul_le_mul_right (by linarith) bS⟩
lemma ty{ψ:ℝ->ℂ}(h:u2 ψ):∃C:ℝ,0<=C∧ ∀L:ℝ,1<=L->localSobolevTwo ψ (B6 ψ L)<=ENNReal.ofReal C:=by
 obtain⟨C,hC,hb⟩:=tx h;refine⟨C,hC,λL hL=>iSup_le λr=>?_⟩;have hp:0<L:=zero_lt_one.trans_le hL;change sobolevTwo (A4 ψ (B6 ψ L) r.val)<=_;rw[mA h r.property];by_cases hn:y4 ψ L (r.val/L^2)=0
 ·rw[hn,ln];exact zero_le
 refine tn (ts h _ _) (tu h _ _) hC ?_;intro x hx;rw[tw h hp,norm_mul,cz,mul_one];exact hb _ ⟨inv_nonneg.mpr hp.le,inv_le_one_of_one_le₀ hL⟩ _ (mC h hn) x hx
def x3 (k i:ℕ):ℝ:=4^(k+i)
lemma fD(k i:ℕ):1<=x3 k i:=one_le_pow₀ (by norm_num)
lemma bV(k i:ℕ):0<x3 k i:=zero_lt_one.trans_le (fD k i)
lemma tz{k i j:ℕ}(hij:i<j):4*x3 k i<=x3 k j:=by
 unfold x3;rw[mul_comm,<-pow_succ];exact pow_le_pow_right₀ (by norm_num) (by omega)
def aK (ψ:ℝ->ℂ) (k i:ℕ):=B6 ψ (x3 k i)
lemma uA{ψ:ℝ->ℂ}(h:u2 ψ)(k:ℕ):fA ψ (aK ψ k):=by
 intro r hr i j hi hj;have he (m:ℕ) (hm:A4 ψ (aK ψ k m) r≠0):1/2*x3 k m^2<=r∧r<=2*x3 k m^2:=by
  unfold aK at hm;rw[mA h hr]at hm;have hh:=mC h hm;have hp:=sq_pos_of_pos (bV k m);exact⟨(le_div_iff₀ hp).mp hh.1,(div_le_iff₀ hp).mp hh.2⟩
 have mD (m n:ℕ) (hm:A4 ψ (aK ψ k m) r≠0) (hn:A4 ψ (aK ψ k n) r≠0) (fE:m<n):False:=by
  have uB:=pow_le_pow_left₀ (mul_nonneg (by norm_num) (bV k m).le) (tz (k:=k) fE) 2;linarith only[uB,(he m hm).2,(he n hn).1,sq_pos_of_pos (bV k m)]
 exact le_antisymm (le_of_not_gt (mD j i hj hi)) (le_of_not_gt (mD i j hi hj))
open Metric
def fF (s:Set Engel) (hs:MeasurableSet s) (hf:volume s<⊤):L2:=indicatorConstLp 2 hs hf.ne (((volume.real s)⁻¹:ℝ):ℂ)
lemma uC(s:Set Engel)(hs:MeasurableSet s)(hf:volume s<⊤) (hp:0<volume s):eLpNorm (fF s hs hf:Engel->ℂ) 1 volume=1:=by
 rw[fF,eLpNorm_congr_ae indicatorConstLp_coeFn,eLpNorm_indicator_const hs one_ne_zero ENNReal.one_ne_top];simp only[ENNReal.toReal_one,div_one,ENNReal.rpow_one,<-ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg)];have j7:0<volume.real s:=ENNReal.toReal_pos hp.ne' hf.ne;rw[ENNReal.ofReal_inv_of_pos j7,Measure.real,ENNReal.ofReal_toReal hf.ne,ENNReal.inv_mul_cancel hp.ne' hf.ne]
abbrev Kernel:=Engel->Engel->ℂ
lemma uD{K:Kernel}(hK:Continuous (Function.uncurry K)) (s:Set Engel)(hk:IsCompact s)(hp:0<volume s) {c:ℝ}(x:Engel)(hx:2*c<=‖K x 0‖) (hs:∀y∈s,‖K x y-K x 0‖<=c):c<=‖(volume.real s)⁻¹• ∫y in s,K x y‖:=by
 have hf:=hk.measure_lt_top (μ:=volume);have hv:0<volume.real s:=ENNReal.toReal_pos hp.ne' hf.ne;have hi:Continuous (K x):=hK.comp (continuous_const.prodMk continuous_id);have ht:IntegrableOn (K x) s:=hi.continuousOn.integrableOn_compact hk;have hb:=norm_setIntegral_le_of_norm_le_const (μ:=volume) hf hs;rw[integral_sub ht (integrableOn_const hf.ne),setIntegral_const]at hb;have hd:‖(volume.real s)⁻¹•(∫y in s,K x y)-K x 0‖<=c:=by
  calc
   _=‖(volume.real s)⁻¹•((∫y in s,K x y)-volume.real s•K x 0)‖:=by
    rw[smul_sub,inv_smul_smul₀ hv.ne']
   _<=c:=by
    rw[norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hv.le),inv_mul_le_iff₀ hv,mul_comm (volume.real s)];exact hb
 rw[norm_sub_rev]at hd;linarith only[norm_le_norm_sub_add (K x 0) ((volume.real s)⁻¹•(∫y in s,K x y)),hx,hd]
def T1 (B:Set Engel) (c:ℝ) (v:L2):=B∩{x:Engel | ‖v x‖<c}
lemma mE{B:Set Engel}(hB:MeasurableSet B)(c:ℝ)(v:L2):MeasurableSet (T1 B c v):=hB.inter (measurableSet_lt (Lp.stronglyMeasurable v).measurable.norm measurable_const)
lemma uE{n:ℕ}(v:Fin n->L2) {B:Set Engel}(hB:MeasurableSet B)(hf:volume B<⊤)(c:ℝ) (he:∑i,volume.real (T1 B c (v i))<=volume.real B/2):∃D:Set Engel,volume.real B/2<=volume.real D∧volume D<⊤∧ ∀i,∀ᵐ x ∂volume.restrict D,c<=‖v i x‖:=by
 let E:= ⋃ i,T1 B c (v i);have hm:MeasurableSet E:=MeasurableSet.iUnion λi=>mE hB _ _
 have hs:E⊆B:=iUnion_subset λi=>inter_subset_left
 refine⟨B \ E,?_,(measure_mono sdiff_subset).trans_lt hf,λi=>?_⟩
 ·have hi:volume.real E<=volume.real B/2:=(measureReal_iUnion_fintype_le _).trans he;rw[measureReal_sdiff hs hm hf.ne];linarith
 ·filter_upwards [ae_restrict_mem (hB.diff hm)]with x hx;exact le_of_not_gt λh=>hx.2 (mem_iUnion.mpr ⟨i,hx.1,h⟩)
def fG (u:ℕ->L2):Prop:=∀k,MemLp (u k:Engel->ℂ) 1 volume∧eLpNorm (u k:Engel->ℂ) 1 volume<=1
def fH (T:ℕ->Op) (u:ℕ->L2) (B:Set Engel) (c:ℝ):Prop:=∀j:ℕ,Tendsto (λm:ℕ=>volume.real (T1 B c (T m (u (m+j))))) atTop (𝓝 0)
theorem uF{R:SpectralResolution}{ψ:ℝ->ℂ}{u:ℕ->L2}(hu:fG u) {T:ℕ->Op}(ht:∀i:ℕ,IsMultiplier R (B6 ψ (4^i)) (T i)) {B:Set Engel}(hB:MeasurableSet B)(hf:volume B<⊤) (hp:0<volume.real B){c:ℝ}(hc:0<c)(hd:fH T u B c):lr R (aK ψ):=by
 refine⟨volume.real B/2,c,by positivity,hc,λn=>?_⟩;let v:=λ(k:ℕ) (i:Fin n)=>T (k+i.val) (u (k+n))
 have hi (i:Fin n):Tendsto (λk=>volume.real (T1 B c (v k i))) atTop (𝓝 0):=by
  have hh:=(hd (n-i.val)).comp (tendsto_add_atTop_nat i.val);simpa only[Function.comp_def,v,add_assoc,Nat.add_sub_of_le i.isLt.le]using hh
 have aL:Tendsto (λk=>∑i,volume.real (T1 B c (v k i))) atTop (𝓝 0):=by
  simpa using tendsto_finsetSum Finset.univ (λi _=>hi i)
 obtain⟨k,hk⟩:=(aL.eventually (gt_mem_nhds (show 0<volume.real B/2 by positivity))).exists;obtain⟨D,hD,uG,hv⟩:=uE (v k) hB hf c hk.le;refine⟨k,D,u (k+n),hD,uG,(hu _).1,(hu _).2,λi S hS=>?_⟩;rw[lm hS (ht (k+i.val))];exact hv i
theorem uH{R:SpectralResolution}(hR:IsEngelResolution R) {ψ:ℝ->ℂ}(h:u2 ψ){u:ℕ->L2}(hu:fG u) {T:ℕ->Op}(ht:∀i:ℕ,IsMultiplier R (B6 ψ (4^i)) (T i)) {B:Set Engel}(hB:MeasurableSet B)(hf:volume B<⊤) (hp:0<volume.real B){c:ℝ}(hc:0<c)(hd:fH T u B c):¬(type_of% @OMA.S_arxiv_2610_08976.main):=by
 obtain⟨M,hM,bW⟩:=ty h;exact tV hR h.lw (λk i=>ly h (x3 k i)) (λk i=>tp h (x3 k i)) (uA h) hM (λk i=>bW _ (fD k i)) (uF hu ht hB hf hp hc hd)
def l9 (k:ℕ):Set Engel:=closedBall (0:Engel) ((x3 k 0)⁻¹/100)
lemma fI(k:ℕ):0<volume (l9 k):=Metric.measure_closedBall_pos _ _ (div_pos (inv_pos.mpr (bV k 0)) (by norm_num))
lemma W6(k:ℕ):volume (l9 k)<⊤:=(isCompact_closedBall _ _).measure_lt_top
def f5 (k:ℕ):L2:=fF (l9 k) measurableSet_closedBall (W6 k)
lemma uI:fG f5:=by
 intro k;have h:eLpNorm (f5 k:Engel->ℂ) 1 volume=1:=uC _ _ _ (fI k);exact⟨⟨(Lp.stronglyMeasurable _).aestronglyMeasurable,h.trans_lt ENNReal.one_lt_top⟩,h.le⟩
def bX (B:Set Engel) (c:ℝ) (v:L2):ℝ:=∫x in B,max (2*c-‖v x‖) 0^2
lemma uJ{B:Set Engel}(hB:MeasurableSet B)(hf:volume B<⊤)(v:L2) {c:ℝ}(hc:0<c):volume.real (T1 B c v)*c^2<=bX B c v:=by
 let A:=T1 B c v;have hA:MeasurableSet A:=mE hB c v;have hs:A⊆B:=inter_subset_left;have hi:IntegrableOn (λx=>max (2*c-‖v x‖) 0^2) B volume:=by
  apply(integrableOn_const (C:=(2*c)^2) hf.ne).mono'
  ·exact(((measurable_const.sub (Lp.stronglyMeasurable v).measurable.norm).max measurable_const).pow_const 2).aestronglyMeasurable
  ·exact ae_of_all _ λx=>by
    rw[Real.norm_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ (norm_nonneg _)) (by positivity)) 2
 have he:volume.real A*c^2=∫_x in A,c^2:=by rw[setIntegral_const,smul_eq_mul]
 rw[he];refine le_trans ?_ (setIntegral_mono_set hi (ae_of_all _ λ_=>sq_nonneg _) (Eventually.of_forall hs));have ht:IntegrableOn (λ_=>c^2) A volume:=integrableOn_const (C:=c^2) (measure_ne_top_of_subset hs hf.ne);apply integral_mono_ae ht (hi.mono_set hs);filter_upwards [ae_restrict_mem hA]with x hx;exact pow_le_pow_left₀ hc.le (le_max_of_le_left (by linarith only[show ‖v x‖<c from hx.2])) _
def mF (T:ℕ->Op) (u:ℕ->L2) (B:Set Engel) (c:ℝ):Prop:=∀j:ℕ,Tendsto (λm:ℕ=>bX B c (T m (u (m+j)))) atTop (𝓝 0)
lemma uK{T:ℕ->Op}{u:ℕ->L2}{B:Set Engel} (hB:MeasurableSet B)(hf:volume B<⊤){c:ℝ}(hc:0<c) (hd:mF T u B c):fH T u B c:=by
 intro j;have h:=(hd j).div_const (c^2);rw[zero_div]at h;exact squeeze_zero (λ_=>measureReal_nonneg) (λi=>(le_div_iff₀ (sq_pos_of_pos hc)).mpr (uJ hB hf _ hc)) h
def y5 (w:Engel->ℂ) (x y:Engel):=(‖w (x+y)‖-‖w x‖)^2
def y6 (c:ℝ) (w:Engel->ℂ) (x:Engel):=max (2*c-‖w x‖) 0^2
lemma uL{w:Engel->ℂ}(hw:Continuous w):Continuous (Function.uncurry (y5 w)):=by
 unfold Function.uncurry y5;fun_prop
lemma uN{w:Engel->ℂ}(hw:Continuous w) (x:Engel){S:Set Engel}(hs:IsCompact S){c:ℝ}(_hc:0<c) (hl:volume.real S*(8*c^2)<=∫y in S,‖w (x+y)‖^2):volume.real S*y6 c w x<=∫y in S,y5 w x y:=by
 by_cases hx:2*c<=‖w x‖
 ·have he:y6 c w x=0:=by
   simp[y6,max_eq_right (sub_nonpos.mpr hx)]
  rw[he,mul_zero];exact integral_nonneg λ_=>sq_nonneg _
 have hi:IntegrableOn (λy=>‖w (x+y)‖^2) S volume:=(show Continuous (λy=>‖w (x+y)‖^2) by fun_prop).continuousOn.integrableOn_compact hs;have hd:IntegrableOn (y5 w x) S volume:=(show Continuous (y5 w x) by unfold y5;fun_prop).continuousOn.integrableOn_compact hs;have ht:IntegrableOn (λ_=>2*‖w x‖^2) S volume:=integrableOn_const (C:=2*‖w x‖^2) hs.measure_lt_top.ne;have hh:=integral_mono hi ((hd.const_mul 2).add ht) (λy=>by
  change ‖w (x+y)‖^2<=2*(‖w (x+y)‖-‖w x‖)^2+2*‖w x‖^2;nlinarith only[sq_nonneg (‖w (x+y)‖-2*‖w x‖)])
 simp only[Pi.add_apply]at hh;rw[integral_add (hd.const_mul 2) ht,integral_const_mul,setIntegral_const,smul_eq_mul]at hh;have ha:y6 c w x<=4*c^2-‖w x‖^2:=by
  rw[y6,max_eq_left (sub_nonneg.mpr (not_le.mp hx).le)];nlinarith only[mul_nonneg (norm_nonneg (w x)) (sub_nonneg.mpr (not_le.mp hx).le)]
 apply(mul_le_mul_of_nonneg_left ha (measureReal_nonneg (μ:=volume) (s:=S))).trans;linarith only[hh,hl]
lemma uO{B S:Set Engel}(hB:IsCompact B)(hS:IsCompact S) (hp:0<volume.real S){c:ℝ}(hc:0<c) {w:Engel->ℂ}(hw:Continuous w){ε:ℝ} (hl:∀x∈B,volume.real S*(8*c^2)<=∫y in S,‖w (x+y)‖^2) (ht:∀y∈S,(∫x in B,y5 w x y)<=ε):(∫x in B,y6 c w x)<=ε:=by
 have hi:Integrable (Function.uncurry (y5 w)) ((volume.restrict B).prod (volume.restrict S)):=by
  rw[Measure.prod_restrict];exact(uL hw).continuousOn.integrableOn_compact (hB.prod hS)
 have hs:IntegrableOn (y6 c w) B volume:=(show Continuous (y6 c w) by unfold y6;fun_prop).continuousOn.integrableOn_compact hB;have uQ:IntegrableOn (λ_=>ε) S volume:=integrableOn_const (C:=ε) hS.measure_lt_top.ne;apply le_of_mul_le_mul_left _ hp;rw[<-integral_const_mul];refine(setIntegral_mono_on (hs.const_mul _) hi.integral_prod_left hB.measurableSet (λx hx=>uN hw x hS hc (hl x hx))).trans ?_;refine le_trans (integral_integral_swap hi).le ?_;refine(setIntegral_mono_on hi.integral_prod_right uQ hS.measurableSet ht).trans_eq ?_;rw[setIntegral_const,smul_eq_mul]
lemma uR{B:Set Engel}(hB:IsCompact B)(c:ℝ)(v:L2) {w:Engel->ℂ}(hw:Continuous w):bX B c v<=2*(∫x in B,y6 c w x)+2*(∫x in B,‖v x-w x‖^2):=by
 have hs:IntegrableOn (y6 c w) B volume:=(show Continuous (y6 c w) by unfold y6;fun_prop).continuousOn.integrableOn_compact hB;have uS:MemLp w 2 (volume.restrict B):=(memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mpr ((hw.norm.pow 2).continuousOn.integrableOn_compact hB);have hm:MemLp (λx=>v x-w x) 2 (volume.restrict B):=((Lp.memLp v).restrict _).sub uS;have hd:=(memLp_two_iff_integrable_sq_norm hm.1).mp hm;have hz:IntegrableOn (y6 c v) B volume:=by
  apply(integrableOn_const (C:=(2*|c|)^2) hB.measure_lt_top.ne).mono'
  ·exact(((measurable_const.sub (Lp.stronglyMeasurable v).measurable.norm).max measurable_const).pow_const 2).aestronglyMeasurable
  ·exact ae_of_all _ λx=>by
    unfold y6;rw[Real.norm_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith[norm_nonneg (v x),le_abs_self c]) (by positivity)) 2
 rw[<-integral_const_mul,<-integral_const_mul,<-integral_add (hs.const_mul 2) (hd.const_mul 2)];refine integral_mono hz ((hs.const_mul 2).add (hd.const_mul 2)) λx=>?_;have hh:max (2*c-‖v x‖) 0<=max (2*c-‖w x‖) 0+‖v x-w x‖:=by
  refine max_le ?_ (add_nonneg (le_max_right _ _) (norm_nonneg _));linarith only[le_max_left (2*c-‖w x‖) 0,norm_sub_norm_le (w x) (v x),norm_sub_rev (w x) (v x)]
 change(max (2*c-‖v x‖) 0)^2<=2*(max (2*c-‖w x‖) 0)^2+2*‖v x-w x‖^2;nlinarith only[pow_le_pow_left₀ (le_max_right _ _) hh 2,sq_nonneg (max (2*c-‖w x‖) 0-‖v x-w x‖)]
def mG (z:ℕ->L2) (B:Set Engel) (c:ℝ):Prop:=∀ε:ℝ,0<ε→∃(w:ℕ->Engel->ℂ) (S:Set Engel),IsCompact S∧0<volume.real S∧ ∀ᶠ m in atTop,Continuous (w m)∧(∫x in B,‖z m x-w m x‖^2)<=ε∧(∀x∈B,volume.real S*(8*c^2)<=∫y in S,‖w m (x+y)‖^2)∧ ∀y∈S,(∫x in B,y5 (w m) x y)<=ε
lemma uT{z:ℕ->L2}{B:Set Engel}(hB:IsCompact B){c:ℝ} (hc:0<c)(h:mG z B c):Tendsto (λm=>bX B c (z m)) atTop (𝓝 0):=by
 refine Metric.tendsto_nhds.mpr λε hε=>?_;obtain⟨w,S,hs,hp,he⟩:=h (ε/5) (by positivity);filter_upwards [he]with m hm;obtain⟨hw,hd,hl,ht⟩:=hm;rw[Real.dist_eq,sub_zero,abs_of_nonneg (show 0<=bX B c (z m) from integral_nonneg λ_=>sq_nonneg _)];linarith only[hε,uR hB c (z m) hw,uO hB hs hp hc hw hl ht,hd]
def bY (w:Engel->ℂ) (B:Set Engel) (r C:ℝ):Prop:=Differentiable ℝ w∧ ∃R:Engel->ℝ,Continuous R∧Integrable (λx=>‖w x‖^2+R x^2) volume∧(∫x,‖w x‖^2+R x^2)<=C∧ ∀x∈B,∀z:Engel,‖z‖<=r→∀y:Engel,∃a:ℝ,‖fderiv ℝ w (x+z) y-(a:ℂ)*Complex.I*w (x+z)‖<=R (x+z)*‖y‖
lemma uU{u v:ℂ}{R s a:ℝ}(hs:0<=s) (h:‖v-(a:ℂ)*Complex.I*u‖<=R*s):‖2*inner ℝ u v‖<=(‖u‖^2+R^2)*s:=by
 have hz:inner ℝ u ((a:ℂ)*Complex.I*u)=0:=by
  change(inner ℂ u ((a:ℂ)*Complex.I*u)).re=0;rw[<-smul_eq_mul,inner_smul_right,inner_self_eq_norm_sq_to_K];rw[RCLike.ofReal_eq_complex_ofReal,<-Complex.ofReal_pow];simp only[Complex.mul_re,Complex.ofReal_im,Complex.I_re,mul_zero,zero_mul,sub_zero]
 have hh:=(abs_real_inner_le_norm u (v-(a:ℂ)*Complex.I*u)).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _));rw[inner_sub_right,hz,sub_zero]at hh;rw[Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)];nlinarith only[hh,mul_nonneg (sq_nonneg (‖u‖-R)) hs]
lemma uV{w:Engel->ℂ}{B:Set Engel}{r C:ℝ}(h:bY w B r C) (hB:IsCompact B)(y:Engel)(hy:‖y‖<=r):(∫x in B,y5 w x y)<=C*‖y‖:=by
 obtain⟨hw,R,hR,hi,hc,hg⟩:=h;let D (x:Engel):=‖w x‖^2+R x^2;have hD:Continuous D:=(hw.continuous.norm.pow 2).add (hR.pow 2);have hn (x:Engel):0<=D x:=add_nonneg (sq_nonneg _) (sq_nonneg _);let G (x:Engel) (t:ℝ):=D (x+t•y)*‖y‖;have hG:Continuous (Function.uncurry G):=by unfold Function.uncurry G;fun_prop
 have hg' (x:Engel) (hx:x∈B):y5 w x y<=∫t in Icc (0:ℝ) 1,G x t:=by
  let f (t:ℝ):=‖w (x+t•y)‖^2;have hd (t:ℝ):HasDerivAt f (2*inner ℝ (w (x+t•y)) (fderiv ℝ w (x+t•y) y)) t:=by
   have hv:HasDerivAt (λs:ℝ=>x+s•y) y t:=by
    simpa using((hasDerivAt_id' t).smul_const y).const_add x
   exact((hw _).hasFDerivAt.comp_hasDerivAt t hv).norm_sq
  have he:Differentiable ℝ f:=λt=>(hd t).differentiableAt
  have uW:∀ᵐ t:ℝ,t∈Ioo (0:ℝ) 1→‖deriv f t‖<=G x t:=by
   refine ae_of_all _ λt ht=>?_;have hz:‖t•y‖<=r:=by
    rw[norm_smul,Real.norm_of_nonneg ht.1.le];exact(mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans hy
   obtain⟨a,ha⟩:=hg x hx (t•y) hz y;rw[(hd t).deriv];exact uU (norm_nonneg _) ha
  have hu:=norm_sub_le_integral_of_norm_deriv_le_of_le zero_le_one he.continuous.continuousOn he.differentiableOn uW ((show Continuous (G x) by unfold G;fun_prop).intervalIntegrable _ _);rw[intervalIntegral.integral_of_le zero_le_one,<-integral_Icc_eq_integral_Ioc]at hu;refine le_trans ?_ hu;simp only[f,y5,one_smul,zero_smul,add_zero,Real.norm_eq_abs];rcases le_total ‖w (x+y)‖ ‖w x‖ with ht | ht
  ·refine le_trans ?_ (neg_le_abs _);nlinarith only[mul_nonneg (norm_nonneg (w (x+y))) (sub_nonneg.mpr ht)]
  ·refine le_trans ?_ (le_abs_self _);nlinarith only[mul_nonneg (norm_nonneg (w x)) (sub_nonneg.mpr ht)]
 have fJ:Integrable (Function.uncurry G) ((volume.restrict B).prod (volume.restrict (Icc (0:ℝ) 1))):=by
  rw[Measure.prod_restrict];exact hG.continuousOn.integrableOn_compact (hB.prod isCompact_Icc)
 have fK:IntegrableOn (λx=>y5 w x y) B volume:=(show Continuous (λx=>y5 w x y) by
   have hcw:=hw.continuous;unfold y5;fun_prop).continuousOn.integrableOn_compact hB
 refine(setIntegral_mono_on fK fJ.integral_prod_left hB.measurableSet hg').trans ?_;refine(integral_integral_swap fJ).le.trans ?_;have hu (t:ℝ):(∫x in B,G x t)<=C*‖y‖:=by
  have uX:Integrable (λx=>D (x+t•y)) volume:=memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hi).comp_measurePreserving (measurePreserving_add_right volume (t•y)));unfold G;rw[integral_mul_const];apply mul_le_mul_of_nonneg_right _ (norm_nonneg _);refine(setIntegral_le_integral uX (ae_of_all _ λ_=>hn _)).trans ?_;rw[integral_add_right_eq_self D];exact hc
 have uY:IntegrableOn (λ_:ℝ=>C*‖y‖) (Icc (0:ℝ) 1) volume:=integrableOn_const (C:=C*‖y‖) isCompact_Icc.measure_lt_top.ne;refine(setIntegral_mono_on fJ.integral_prod_right uY measurableSet_Icc (λt _=>hu t)).trans_eq ?_;simp[Measure.real,Real.volume_Icc]
def fL (w:ℕ->Engel->ℂ) (B:Set Engel) (r c:ℝ):Prop:=∀x∈B,∀s:ℝ,0<s->s<=r→∀ᶠ m in atTop,volume.real (closedBall x s)*(128*c^2)<=∫y in closedBall x s,‖w m y‖^2
lemma uZ(x:Engel){s:ℝ}(hs:0<s):volume.real (closedBall (0:Engel) (2*s))=16*volume.real (closedBall x s):=by
 rw[Measure.addHaar_real_closedBall' volume _ (by positivity:0<=2*s),Measure.addHaar_real_closedBall' volume _ hs.le];have he:Module.finrank ℝ Engel=4:=by simp[Engel]
 rw[he];ring
lemma ua(w:Engel->ℂ)(x:Engel)(s:ℝ):(∫y in closedBall (0:Engel) s,‖w (x+y)‖^2)=∫z in closedBall x s,‖w z‖^2:=by
 have h:=(measurePreserving_add_left volume x).setIntegral_preimage_emb (MeasurableEquiv.addLeft x).measurableEmbedding (λz=>‖w z‖^2) (closedBall x s);have he:(x+ ·) ⁻¹' closedBall x s=closedBall (0:Engel) s:=by
  ext y;simp[mem_closedBall,dist_eq_norm]
 rwa [he]at h
lemma uc{w:ℕ->Engel->ℂ}{B:Set Engel}{r c s:ℝ} (hB:IsCompact B)(hm:fL w B r c)(hs:0<s)(hr:s<=r):∀ᶠ m in atTop,Continuous (w m)→∀x∈B,volume.real (closedBall (0:Engel) (2*s))*(8*c^2)<=∫y in closedBall (0:Engel) (2*s),‖w m (x+y)‖^2:=by
 obtain⟨T,ht,hf,bZ⟩:=finite_cover_balls_of_compact hB hs;have he:=(eventually_all_finite hf).mpr λy hy=>hm y (ht hy) s hs hr
 filter_upwards [he]with m h;intro hw x hx;obtain⟨y,hy,ud⟩:=mem_iUnion₂.mp (bZ hx);rw[ua,uZ y hs,show 16*volume.real (closedBall y s)*(8*c^2)=volume.real (closedBall y s)*(128*c^2) by ring];refine(h y hy).trans (setIntegral_mono_set ((hw.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)) (ae_of_all _ λ_=>sq_nonneg _) ?_);refine Eventually.of_forall λz hz=>?_;have E1:=mem_ball.mp ud;have T2:=mem_closedBall.mp hz;exact mem_closedBall.mpr (by linarith only[dist_triangle z y x,dist_comm y x,E1,T2])
def fM (z:ℕ->L2) (B:Set Engel) (c:ℝ):Prop:=∀ε:ℝ,0<ε→∃(w:ℕ->Engel->ℂ) (r C:ℝ),0<r∧0<C∧fL w B r c∧ ∀ᶠ m in atTop,bY (w m) B r C∧(∫x in B,‖z m x-w m x‖^2)<=ε
lemma ue{z:ℕ->L2}{B:Set Engel}{c:ℝ} (hB:IsCompact B)(h:fM z B c):mG z B c:=by
 intro ε hε;obtain⟨w,r,C,hr,hC,hm,he⟩:=h ε hε;let s:=min r (ε/C)/2;have hs:0<s:=by unfold s;positivity
 have hu:2*s<=r:=by unfold s;rw[mul_div_cancel₀ _ (by norm_num:(2:ℝ)≠0)];exact min_le_left _ _
 have hv:2*s<=ε/C:=by unfold s;rw[mul_div_cancel₀ _ (by norm_num:(2:ℝ)≠0)];exact min_le_right _ _
 let S:=closedBall (0:Engel) (2*s);have hS:IsCompact S:=isCompact_closedBall _ _;have hp:0<volume S:=Metric.measure_closedBall_pos _ _ (by positivity);refine⟨w,S,hS,ENNReal.toReal_pos hp.ne' hS.measure_lt_top.ne,?_⟩;filter_upwards [he,uc hB hm hs (by linarith)]with m hx hl;refine⟨hx.1.1.continuous,hx.2,hl hx.1.1.continuous,λy hy=>?_⟩;have hn:‖y‖<=2*s:=by simpa[S,mem_closedBall]using hy
 refine(uV hx.1 hB y (hn.trans hu)).trans ?_;rw[mul_comm];exact(le_div_iff₀ hC).mp (hn.trans hv)
end bQ
end
open OMA.S_arxiv_2610_08976
open MeasureTheory Set Filter InnerProductSpace
open scoped CStarAlgebra Topology ENNReal ContDiff InnerProductSpace CompactlySupported
noncomputable section
namespace dB
instance af0:Nontrivial L2:=by
 let S:=Metric.closedBall (0:Engel) 1;have hp:0<volume S:=Metric.measure_closedBall_pos _ _ zero_lt_one;have hf:volume S<⊤:=(isCompact_closedBall _ _).measure_lt_top;have hs:MeasurableSet S:=measurableSet_closedBall;apply nontrivial_of_ne (indicatorConstLp 2 hs hf.ne (1:ℂ)) 0;intro h;have hv:0<volume.real S:=ENNReal.toReal_pos hp.ne' hf.ne;have j7:0<‖indicatorConstLp 2 hs hf.ne (1:ℂ)‖:=by
  rw[norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top,norm_one,one_mul];exact Real.rpow_pos_of_pos hv _
 simp[h]at j7
abbrev v5:=L2→L[ℂ] L2
abbrev X:=Icc (0:ℝ) 1
abbrev CX:=C(X,ℝ)
structure b5 where
 T:v5
 nonneg:0<=T
 bound:‖T‖<=1
 inj:Function.Injective T
namespace b5
variable (A:b5)
lemma sa:IsSelfAdjoint A.T:=IsSelfAdjoint.of_nonneg A.nonneg
lemma spec:spectrum ℝ A.T⊆Icc 0 1:=λ_ hx=>
 ⟨spectrum_nonneg_of_nonneg A.nonneg hx,(le_abs_self _).trans ((spectrum.norm_le_norm_of_mem hx).trans A.bound)⟩
instance af1:IsometricContinuousFunctionalCalculus ℝ v5 IsSelfAdjoint:= @IsSelfAdjoint.instIsometricContinuousFunctionalCalculus v5 _
def act:CX→⋆ₐ[ℝ] v5:=cfcHomSuperset A.sa A.spec
def n1:CX:=⟨Subtype.val,continuous_subtype_val⟩
lemma N5:A.act n1=A.T:=by
 exact cfcHomSuperset_id A.sa A.spec
lemma mH(f:CX):IsSelfAdjoint (A.act f):=by
 change star (A.act f)=A.act f;rw[<-map_star,star_trivial]
lemma W7(f:CX)(u v:L2):inner ℂ (A.act f u) v=inner ℂ u (A.act f v):=(ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (A.mH f)) u v
lemma mI{f:CX}(hf:0<=f):0<=A.act f:=by
 apply(cfcHom_nonneg_iff A.sa).mpr;intro x;exact hf ⟨x.val,A.spec x.property⟩
def weight (u:L2):C_c(X,ℝ)→ₚ[ℝ] ℝ:=PositiveLinearMap.mk₀
  {toFun:=λf=>(inner ℂ u (A.act f.toContinuousMap u)).re
   map_add':=by
    intro f g;change(inner ℂ u (A.act (f.toContinuousMap+g.toContinuousMap) u)).re=_;rw[map_add,add_apply,inner_add_right,Complex.add_re]
   map_smul':=by
    intro c f;change(inner ℂ u (A.act (c•f.toContinuousMap) u)).re=_;rw[map_smul,smul_apply,inner_smul_right_eq_smul,Complex.real_smul,Complex.re_ofReal_mul]
    rfl}
  (λf hf=>((ContinuousLinearMap.nonneg_iff_isPositive _).mp (A.mI (show 0<=f.toContinuousMap from hf))).re_inner_nonneg_right u)
def μ (u:L2):Measure X:=RealRMK.rieszMeasure (A.weight u)
instance finite (u:L2):IsFiniteMeasure (A.μ u):=by
 unfold μ
 infer_instance
lemma fN(u:L2)(f:CX):∫x,f x ∂A.μ u=(inner ℂ u (A.act f u)).re:=by
 exact RealRMK.integral_rieszMeasure (A.weight u) ⟨f,HasCompactSupport.of_compactSpace _⟩
lemma fO(u:L2)(f:CX):Complex.ofReal (∫x,f x ∂A.μ u)=inner ℂ u (A.act f u):=by
 rw[A.fN,<-Complex.conj_eq_iff_re,inner_conj_symm,A.W7]
def orbit (u:L2):CX→ₗ[ℝ] L2 where
 toFun f:=A.act f u
 map_add' f g:=by rw[map_add,add_apply]
 map_smul' c f:=by rw[map_smul,smul_apply];rfl
abbrev Fib (u:L2):=Lp ℝ 2 (A.μ u)
def emb (u:L2):CX→L[ℝ] A.Fib u:=ContinuousMap.toLp 2 (A.μ u) ℝ
lemma dense(u:L2):DenseRange (A.emb u):=ContinuousMap.toLp_denseRange ℝ (A.μ u) ℝ ENNReal.ofNat_ne_top
lemma N6(u:L2)(f:CX): ⇑(A.emb u f)=ᵐ[A.μ u] f:=ContinuousMap.coeFn_toLp (A.μ u) f
lemma mJ(u:L2)(f g:CX):inner ℂ (A.orbit u f) (A.orbit u g)=(inner ℝ (A.emb u f) (A.emb u g):ℂ):=by
 change inner ℂ (A.act f u) (A.act g u)=_;rw[A.W7,<-mul_apply_eq_comp (A.act f) (A.act g),<-map_mul,<-A.fO,MeasureTheory.L2.inner_def];congr 1;apply integral_congr_ae;filter_upwards [A.N6 u f,A.N6 u g]with x hx hy;simp[hx,hy,mul_comm]
lemma fP(u:L2)(f:CX):‖A.orbit u f‖=‖A.emb u f‖:=by
 have h:=A.mJ u f f;rw[inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,<-Complex.ofReal_pow,real_inner_self_eq_norm_sq]at h;exact(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective h)
def V (u:L2):A.Fib u→L[ℝ] L2:=(A.orbit u).extendOfNorm (A.emb u).toLinearMap
lemma T3(u:L2)(f:CX):A.V u (A.emb u f)=A.act f u:=by
 apply LinearMap.extendOfNorm_eq (A.dense u);exact⟨1,λg=>by rw[one_mul];exact(A.fP u g).le⟩
lemma mK(u:L2)(f g:A.Fib u):inner ℂ (A.V u f) (A.V u g)=(inner ℝ f g:ℂ):=by
 refine(A.dense u).induction_on f ?_ λa=>?_
 ·exact isClosed_eq (by fun_prop) (by fun_prop)
 refine(A.dense u).induction_on g ?_ λb=>?_
 ·exact isClosed_eq (by fun_prop) (by fun_prop)
 rw[A.T3,A.T3];exact A.mJ u a b
lemma uf(u:L2)(f:A.Fib u):‖A.V u f‖=‖f‖:=by
 have h:=A.mK u f f;rw[inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,<-Complex.ofReal_pow,real_inner_self_eq_norm_sq]at h;exact(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective h)
def step (μ:Measure X) [IsFiniteMeasure μ] {s:Set X} (hs:MeasurableSet s):
 Lp ℝ 2 μ:=indicatorConstLp 2 hs (measure_ne_top μ s) 1
lemma aM(μ:Measure X)[IsFiniteMeasure μ]{s:Set X}(hs:MeasurableSet s): ⇑(step μ hs)=ᵐ[μ] s.indicator (1:X->ℝ):=indicatorConstLp_coeFn
lemma ug(μ:Measure X)[IsFiniteMeasure μ]{s t:Set X} (hs:MeasurableSet s)(ht:MeasurableSet t):inner ℝ (step μ hs) (step μ ht)=μ.real (s∩t):=by
 rw[MeasureTheory.L2.inner_def,<-integral_indicator_one (hs.inter ht)];apply integral_congr_ae;filter_upwards [aM μ hs,aM μ ht]with x hx hy;rw[hx,hy];by_cases a:x∈s<;>by_cases b:x∈t<;>simp[a,b]
def t7 {s:Set X} (hs:MeasurableSet s) (u:L2):L2:=A.V u (step (A.μ u) hs)
lemma fQ{s t:Set X}(hs:MeasurableSet s)(ht:MeasurableSet t)(u:L2):inner ℂ (A.t7 hs u) (A.t7 ht u)=((A.μ u).real (s∩t):ℂ):=by
 rw[t7,t7,A.mK,ug]
lemma fR(u:L2):A.t7 MeasurableSet.univ u=u:=by
 have he:step (A.μ u) MeasurableSet.univ=A.emb u 1:=by
  apply Lp.ext;filter_upwards [aM (A.μ u) MeasurableSet.univ,A.N6 u 1]with x hx hy;simp[hx,hy]
 rw[t7,he,A.T3,map_one,one_apply_eq_self]
lemma dC{s:Set X}(hs:MeasurableSet s)(u:L2):‖A.t7 hs u‖^2=(A.μ u).real s:=by
 have h:=A.fQ hs hs u;rw[inter_self,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,<-Complex.ofReal_pow]at h;exact Complex.ofReal_injective h
lemma total(u:L2):(A.μ u).real univ=‖u‖^2:=by
 rw[<-A.dC MeasurableSet.univ,A.fR]
def drop {μ ν:Measure X} (h:μ<=ν):Lp ℝ 2 ν→L[ℝ] Lp ℝ 2 μ:=Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (by simpa using h:μ<=(1:ℝ≥0∞)•ν)
lemma mL{μ ν:Measure X}(h:μ<=ν)(f:Lp ℝ 2 ν): ⇑(drop h f)=ᵐ[μ] ⇑f:=Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _
lemma uh{μ ν:Measure X}[IsFiniteMeasure μ][IsFiniteMeasure ν](h:μ<=ν) {s:Set X}(hs:MeasurableSet s):drop h (step ν hs)=step μ hs:=by
 apply Lp.ext;exact((mL h _).trans ((Measure.absolutelyContinuous_of_le h).ae_eq (aM ν hs))).trans (aM μ hs).symm
lemma mM{ν:Measure X}[IsFiniteMeasure ν](u:L2)(h:A.μ u<=ν) (f:CX):drop h (ContinuousMap.toLp 2 ν ℝ f)=A.emb u f:=by
 apply Lp.ext;exact((mL h _).trans ((Measure.absolutelyContinuous_of_le h).ae_eq (ContinuousMap.coeFn_toLp ν f))).trans (A.N6 u f).symm
lemma W8{s:Set X}(hs:MeasurableSet s)(u v:L2):inner ℂ (A.t7 hs u) v=inner ℂ u (A.t7 hs v):=by
 let ν:=A.μ u+A.μ v;have hu:A.μ u<=ν:=Measure.le_add_right le_rfl;have hv:A.μ v<=ν:=Measure.le_add_left le_rfl;have he (f:Lp ℝ 2 ν):inner ℂ (A.V u (drop hu f)) v=inner ℂ u (A.V v (drop hv f)):=by
  refine(ContinuousMap.toLp_denseRange ℝ ν ℝ (p:=2) ENNReal.ofNat_ne_top).induction_on f ?_ λg=>?_
  ·exact isClosed_eq (by fun_prop) (by fun_prop)
  rw[A.mM u hu,A.mM v hv,A.T3,A.T3,A.W7]
 simpa only[uh,t7]using he (step ν hs)
def P {s:Set X} (hs:MeasurableSet s):v5:=LinearMap.mkContinuous ({
   toFun:=A.t7 hs
   map_add':=by
    intro u v;apply ext_inner_right ℂ;intro w;rw[inner_add_left,A.W8,A.W8,A.W8,inner_add_left]
   map_smul':=by
    intro c u;apply ext_inner_right ℂ;intro w;change inner ℂ (A.t7 hs (c•u)) w=inner ℂ (c•A.t7 hs u) w;rw[A.W8,inner_smul_left,inner_smul_left,A.W8]}:L2→ₗ[ℂ] L2)
  1 (λu=>by
   change ‖A.t7 hs u‖<=1*‖u‖;rw[one_mul,<-sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),A.dC,<-A.total];exact measureReal_mono (subset_univ _))
lemma ui{s t:Set X}(hs:MeasurableSet s)(ht:MeasurableSet t):A.P (hs.inter ht)=(A.P hs).comp (A.P ht):=by
 suffices h:(A.P (hs.inter ht)).toLinearMap=((A.P hs).comp (A.P ht)).toLinearMap from ContinuousLinearMap.ext λu=>DFunLike.congr_fun h u;apply(ext_inner_map _ _).mp;intro u;change inner ℂ (A.t7 (hs.inter ht) u) u=inner ℂ (A.t7 hs (A.t7 ht u)) u;rw[A.W8 hs,A.fQ ht hs,inter_comm t s];have h:=A.fQ (hs.inter ht) MeasurableSet.univ u;rwa [A.fR,inter_univ]at h
lemma mN(u:L2)(f g:A.Fib u) (uj:∀ᵐ x ∂A.μ u,g x=x.val*f x):A.T (A.V u f)=A.V u g:=by
 have h (v:A.Fib u):‖A.T (A.V u v)-A.V u g‖<=‖v-f‖:=by
  refine(A.dense u).induction_on v ?_ λb=>?_
  ·exact isClosed_le (by fun_prop) (by fun_prop)
  have hh:A.T (A.V u (A.emb u b))=A.V u (A.emb u (n1*b)):=by
   rw[A.T3,A.T3,map_mul,A.N5]
   rfl
  rw[hh,<-map_sub,A.uf];apply Lp.norm_le_norm_of_ae_le;filter_upwards [Lp.coeFn_sub (A.emb u (n1*b)) g,Lp.coeFn_sub (A.emb u b) f,A.N6 u (n1*b),A.N6 u b,uj]with x h1 h2 h3 h4 h5;rw[h1,h2,Pi.sub_apply,Pi.sub_apply,h3,h4,h5];change ‖x.val*b x-x.val*f x‖<=_;rw[<-mul_sub,norm_mul,Real.norm_of_nonneg x.property.1];exact mul_le_of_le_one_left (norm_nonneg _) x.property.2
 have hh:=h f;simpa[sub_eq_zero]using hh
lemma ba(u:L2):∀ᵐ x ∂A.μ u,x.val≠0:=by
 let s:={x:X | x.val=0};have hs:MeasurableSet s:=measurableSet_eq_fun measurable_subtype_coe measurable_const;have h:A.T (A.t7 hs u)=0:=by
  rw[t7,A.mN u _ 0,map_zero];filter_upwards [aM (A.μ u) hs,Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=A.μ u)]with x hx hz;rw[hx,hz];by_cases h0:x.val=0
  ·simp[h0]
  ·rw[Set.indicator_of_notMem (show x∉s from h0),mul_zero];rfl
 have he:=A.inj (h.trans (map_zero A.T).symm);have hm:A.μ u s=0:=by
  have hh:=A.dC hs u;rw[he,norm_zero,zero_pow (by decide:2≠0),Measure.real]at hh;exact(ENNReal.toReal_eq_zero_iff _).mp hh.symm |>.resolve_right (measure_ne_top _ _)
 simpa[ae_iff,s]using hm
def T4 (x:X):ℝ≥0∞:=ENNReal.ofReal (x.val^2)
lemma mO:Measurable T4:=(measurable_subtype_coe.pow_const 2).ennreal_ofReal
lemma uk(u:L2):A.μ (A.T u)=(A.μ u).withDensity T4:=by
 have hi:IsFiniteMeasure ((A.μ u).withDensity T4):=by
  apply isFiniteMeasure_withDensity;have h:T4<=λ_=>1:=by
   intro x;exact ENNReal.ofReal_le_one.mpr (pow_le_one₀ x.property.1 x.property.2)
  exact((lintegral_mono h).trans_lt (by simp)).ne
 apply Measure.ext_of_integral_eq_on_compactlySupported;intro f;let g:CX:=f.toContinuousMap;rw[integral_withDensity_eq_integral_toReal_smul mO (ae_of_all _ λ_=>ENNReal.ofReal_lt_top)];have h:(λx=>(T4 x).toReal•f x)=(⇑(n1*(g*n1))):=by
  funext x;simp only[T4,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,ContinuousMap.mul_apply];change x.val^2*g x=x.val*(g x*x.val);ring
 rw[h];change(∫x,g x ∂A.μ (A.T u))=_;rw[A.fN,A.fN,map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,<-A.N5,A.W7]
def bb (u:L2):ℝ≥0∞:=∫⁻ x:X,ENNReal.ofReal ((x.val⁻¹)^2) ∂A.μ u
lemma mP(u:L2):A.bb (A.T u)=ENNReal.ofReal (‖u‖^2):=by
 rw[bb,A.uk,lintegral_withDensity_eq_lintegral_mul (g:=λx:X=>ENNReal.ofReal (x.val⁻¹^2)) _ mO ((measurable_subtype_coe.inv.pow_const 2).ennreal_ofReal)];have h:(T4*λx:X=>ENNReal.ofReal ((x.val⁻¹)^2))=ᵐ[A.μ u] λ_=>1:=by
  filter_upwards [A.ba u]with x hx;rw[Pi.mul_apply,T4,<-ENNReal.ofReal_mul (sq_nonneg _),<-mul_pow,mul_inv_cancel₀ hx,one_pow,ENNReal.ofReal_one]
 rw[lintegral_congr_ae h,lintegral_const,one_mul,<-A.total,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
lemma ul{u:L2}(h:A.bb u≠⊤):∃v,A.T v=u:=by
 let f:=λx:X=>x.val⁻¹
 have hf:Measurable f:=measurable_subtype_coe.inv;have h2:MemLp f 2 (A.μ u):=by
  rw[memLp_two_iff_integrable_sq hf.aestronglyMeasurable];exact(lintegral_ofReal_ne_top_iff_integrable (hf.pow_const 2).aestronglyMeasurable (ae_of_all _ λ_=>sq_nonneg _)).mp h
 refine⟨A.V u (h2.toLp f),?_⟩;rw[A.mN u _ (A.emb u 1),A.T3,map_one,one_apply_eq_self];filter_upwards [A.ba u,h2.coeFn_toLp,A.N6 u 1]with x hx um h1;rw[um,h1,ContinuousMap.one_apply];exact(mul_inv_cancel₀ hx).symm
def y7 (x:X):ℝ:=(x.val⁻¹)^2-1
lemma aN:Measurable y7:=(measurable_subtype_coe.inv.pow_const 2).sub measurable_const
lemma fT{x:X}(hx:x.val≠0):0<=y7 x:=sub_nonneg.mpr (one_le_pow₀ (one_le_inv_iff₀.mpr ⟨lt_of_le_of_ne x.property.1 hx.symm,x.property.2⟩))
def res:SpectralResolution where
 projection s:=by
  classical
  exact if hs:MeasurableSet s then A.P (aN hs)else 0
 scalarMeasure u:=(A.μ u).map y7
lemma aO{s:Set ℝ}(hs:MeasurableSet s):A.res.projection s=A.P (aN hs):=by
 simp only[res,dif_pos hs]
lemma uo(u:L2){s:Set ℝ}(hs:MeasurableSet s):A.res.scalarMeasure u s=ENNReal.ofReal (‖A.res.projection s u‖^2):=by
 rw[A.aO hs];change(A.μ u).map y7 s=ENNReal.ofReal (‖A.t7 _ u‖^2);rw[Measure.map_apply aN hs,A.dC,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
lemma uq(u:L2):ENNReal.ofReal (‖u‖^2)+(∫⁻ r,ENNReal.ofReal r ∂(A.res.scalarMeasure u))=A.bb u:=by
 change _+(∫⁻ r,ENNReal.ofReal r ∂(A.μ u).map y7)=_;have hm:(∫⁻ _x:X,(1:ℝ≥0∞) ∂A.μ u)=ENNReal.ofReal (‖u‖^2):=by
  rw[lintegral_const,one_mul,<-A.total,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
 rw[<-hm,lintegral_map ENNReal.measurable_ofReal aN,<-lintegral_add_left measurable_const];apply lintegral_congr_ae;filter_upwards [A.ba u]with x hx;rw[<-ENNReal.ofReal_one,<-ENNReal.ofReal_add zero_le_one (fT hx)];congr 1;unfold y7;ring
lemma ur(u:L2)(q:ℝ)(hq:0<=q):((∫⁻ r,ENNReal.ofReal r ∂(A.res.scalarMeasure u))=ENNReal.ofReal q)↔ ∃v,A.T v=u∧‖v‖^2=‖u‖^2+q:=by
 rw[<-ENNReal.add_right_inj (show ENNReal.ofReal (‖u‖^2)≠⊤ from ENNReal.ofReal_ne_top),A.uq,<-ENNReal.ofReal_add (sq_nonneg _) hq];constructor
 ·intro h;obtain⟨v,hv⟩:=A.ul (h.trans_ne ENNReal.ofReal_ne_top);refine⟨v,hv,ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (by positivity) |>.mp ?_⟩;exact(A.mP v).symm.trans ((congrArg A.bb hv).trans h)
 ·rintro⟨v,rfl,hv⟩;rw[A.mP,hv]
theorem us(fW:∀u:L2,∀q:ℝ,HasDirichletEnergy u q↔0<=q∧ ∃v,A.T v=u∧‖v‖^2=‖u‖^2+q):IsEngelResolution A.res:=by
 refine⟨?_,?_,?_,λu _ hs=>A.uo u hs,?_,?_⟩
 ·rw[A.aO MeasurableSet.univ];exact ContinuousLinearMap.ext λu=>A.fR u
 ·intro s t hs ht;rw[A.aO (hs.inter ht),A.aO hs,A.aO ht];exact A.ui _ _
 ·intro s hs u v;rw[A.aO hs];exact A.W8 _ u v
 ·intro u;change(A.μ u).map y7 (Iio 0)=0;rw[Measure.map_apply aN measurableSet_Iio];apply measure_mono_null _ (ae_iff.mp (A.ba u));exact λ_ hx h=>(fT h).not_gt hx
 ·intro u q;rw[fW];exact and_congr_right λhq=>(A.ur u q hq).symm
end b5
open scoped InnerProduct
section ut
variable {E F:Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
lemma fX(T:E→L[ℂ] F):DenseRange T↔Function.Injective (T†):=by
 change Dense (T.range:Set F)↔Function.Injective (T†);rw[Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff,T.orthogonal_range,LinearMap.ker_eq_bot]
 rfl
omit [CompleteSpace E] in
lemma mQ(S:L2→L[ℂ] E)(T:L2→L[ℂ] F) (J:E→L[ℂ] L2)(K:F→L[ℂ] L2) (hS:DenseRange S)(hn:∀x,‖T x‖=‖S x‖)(he:∀x,K (T x)=J (S x)) (u:L2)(w:ℝ):(∃g,J g=u∧‖g‖^2=w)→∃f,K f=u∧‖f‖^2=w:=by
 let U:=T.toLinearMap.extendOfNorm S.toLinearMap;have hU (x:L2):U (S x)=T x:=by
  apply LinearMap.extendOfNorm_eq hS;exact⟨1,λz=>by rw[one_mul];exact(hn z).le⟩
 rintro⟨g,rfl,rfl⟩;refine⟨U g,?_,?_⟩
 ·refine hS.induction_on g (isClosed_eq (by fun_prop) (by fun_prop)) λx=>?_;rw[hU,he]
 ·refine hS.induction_on g (isClosed_eq (by fun_prop) (by fun_prop)) λx=>?_;rw[hU,hn]
def W9:CX:=⟨λx=>Real.sqrt x.val,by fun_prop⟩
lemma uu:W9*W9=b5.n1:=ContinuousMap.ext λx=>Real.mul_self_sqrt x.property.1
lemma polar(J:E→L[ℂ] L2)(af2:Function.Injective J)(hd:DenseRange J) (uv:∀y,‖J y‖<=‖y‖):∃A:b5,(∀x,A.T (A.T x)=J ((J†) x))∧ ∀u:L2,∀w:ℝ,(∃g,J g=u∧‖g‖^2=w)↔ ∃v,A.T v=u∧‖v‖^2=w:=by
 have hb:‖J‖<=1:=J.opNorm_le_bound zero_le_one λy=>by rw[one_mul];exact uv y
 have mR:‖(J†)‖<=1:=(ContinuousLinearMap.adjoint.norm_map J).trans_le hb;let B:b5:=⟨J.comp (J†),(ContinuousLinearMap.nonneg_iff_isPositive _).mpr J.isPositive_self_comp_adjoint,(J.opNorm_comp_le (J†)).trans (mul_le_one₀ hb (norm_nonneg _) mR),J.self_comp_adjoint_injective_iff.mpr ((fX J).mp hd)⟩;let S:=B.act W9;have p2 (x:L2):S (S x)=J ((J†) x):=by
  unfold S;rw[<-mul_apply_eq_comp (B.act W9) (B.act W9),<-map_mul,uu,B.N5]
  rfl
 have hn (x:L2):‖S x‖=‖(J†) x‖:=by
  apply(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp;rw[<-inner_self_eq_norm_sq (𝕜:=ℂ),<-inner_self_eq_norm_sq (𝕜:=ℂ),J.adjoint_inner_left,<-p2];exact congrArg RCLike.re (B.W7 W9 x (S x))
 have hi:Function.Injective S:=by
  intro x y h;apply B.inj;change J ((J†) x)=J ((J†) y);rw[<-p2,<-p2,h]
 have hS:DenseRange S:=by
  rw[fX,show(S†)=S from(B.mH W9).star_eq];exact hi
 have hJ:DenseRange (J†):=by rwa [fX,J.adjoint_adjoint]
 have uw:‖S‖<=1:=S.opNorm_le_bound zero_le_one λx=>
  (hn x).trans_le ((J†).le_of_opNorm_le mR x)
 let A:b5:=⟨S,B.mI (λx=>Real.sqrt_nonneg x.val),uw,hi⟩;exact⟨A,p2,λu w=>⟨mQ (J†) S J S hJ hn p2 u w,mQ S (J†) S J hS (λx=>(hn x).symm) (λx=>(p2 x).symm) u w⟩⟩
end ut
def b5.bc (A:b5):=∀u:L2,∀q:ℝ,HasDirichletEnergy u q↔0<=q∧ ∃v,A.T v=u∧‖v‖^2=‖u‖^2+q
theorem ux{E:Type}[NormedAddCommGroup E][InnerProductSpace ℂ E][CompleteSpace E] (f:E->L2)(hi:Function.Injective f)(hd:DenseRange f) (hb:∀g,‖f g‖<=‖g‖)(J:E→L[ℂ] L2)(he:∀g,J g=f g) (fW:∀u:L2,∀q:ℝ,HasDirichletEnergy u q↔0<=q∧ ∃g:E,f g=u∧‖g‖^2=‖u‖^2+q):∃A:b5,A.bc∧ ∀x u,A.T (A.T x)=u↔ ∃p:E,f p=u∧ ∀g,inner ℂ p g=inner ℂ x (f g):=by
 have h: ⇑J=f:=funext he;subst f;obtain⟨A,p2,hA⟩:=polar J hi hd hb;refine⟨A,?_,?_⟩
 ·intro u q;rw[fW,hA]
 ·intro x u;rw[p2];constructor
  ·intro hu;exact⟨(J†) x,hu,λg=>J.adjoint_inner_left g x⟩
  ·rintro⟨p,rfl,hp⟩;congr 1;exact ext_inner_right ℂ λg=>(J.adjoint_inner_left g x).trans (hp g).symm
abbrev T5:=L2×L2×L2
def A5:Submodule ℂ T5 where
 carrier:={p | ∃f:Engel->ℂ,ContDiff ℝ ∞ f∧HasCompactSupport f∧(p.1:Engel->ℂ)=ᵐ[volume] f∧(p.2.1:Engel->ℂ)=ᵐ[volume] horizontalX f∧(p.2.2:Engel->ℂ)=ᵐ[volume] horizontalY f}
 zero_mem':=by
  refine⟨0,contDiff_const,HasCompactSupport.zero,Lp.coeFn_zero _ _ _,?_,?_⟩
  ·exact(Lp.coeFn_zero _ _ _).trans (Eventually.of_forall λx=>by simp[horizontalX])
  ·exact(Lp.coeFn_zero _ _ _).trans (Eventually.of_forall λx=>by simp[horizontalY])
 add_mem':=by
  rintro p q ⟨f,hf,v6,hp,hx,hy⟩ ⟨g,hg,l4,hq,hu,hv⟩;refine⟨f+g,hf.add hg,v6.add l4,(Lp.coeFn_add p.1 q.1).trans (hp.add hq),(Lp.coeFn_add p.2.1 q.2.1).trans ((hx.add hu).trans ?_),(Lp.coeFn_add p.2.2 q.2.2).trans ((hy.add hv).trans ?_)⟩
  ·exact Eventually.of_forall λx=>by
    simp[horizontalX,fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  ·exact Eventually.of_forall λx=>by
    simp[horizontalY,fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
 smul_mem':=by
  rintro c p ⟨f,hf,v6,hp,hx,hy⟩;refine⟨c•f,hf.const_smul c,v6.smul_left (f:=λ_=>c),?_,?_,?_⟩
  ·refine(Lp.coeFn_smul c p.1).trans ?_;filter_upwards [hp]with x h;simp[h]
  ·refine(Lp.coeFn_smul c p.2.1).trans ?_;filter_upwards [hx]with x h;simp[h,horizontalX,fderiv_const_smul (hf.differentiable (by simp) x) c]
  ·refine(Lp.coeFn_smul c p.2.2).trans ?_;filter_upwards [hy]with x h;simp[h,horizontalY,fderiv_const_smul (hf.differentiable (by simp) x) c]
abbrev dD:=WithLp 2 (L2×L2)
abbrev H3:=WithLp 2 (L2×dD)
def u8:H3→L[ℂ] T5:=(WithLp.fstL 2 ℂ L2 dD).prod ((WithLp.prodContinuousLinearEquiv 2 ℂ L2 L2).toContinuousLinearMap.comp (WithLp.sndL 2 ℂ L2 dD))
def graph:Submodule ℂ H3:=A5.topologicalClosure.comap u8.toLinearMap
lemma uy:IsClosed (graph:Set H3):=(show IsClosed (closure (A5:Set T5)) from isClosed_closure).preimage u8.continuous
instance af3:CompleteSpace graph:=uy.completeSpace_coe
def J:graph→L[ℂ] L2:=(WithLp.fstL 2 ℂ L2 dD).comp graph.subtypeL
lemma dE(p:graph):‖p‖^2=‖J p‖^2+(‖(u8 p.val).2.1‖^2+‖(u8 p.val).2.2‖^2):=by
 change ‖p.val‖^2=_;rw[WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
 rfl
lemma uz(p:graph):‖J p‖<=‖p‖:=by
 rw[<-sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),dE];exact le_add_of_nonneg_right (by positivity)
lemma vA(u:L2)(q:ℝ):HasDirichletEnergy u q↔0<=q∧ ∃p:graph,J p=u∧‖p‖^2=‖u‖^2+q:=by
 constructor
 ·rintro⟨a,b,h,rfl⟩;let p:graph:=⟨WithLp.toLp 2 (u,WithLp.toLp 2 (a,b)),h⟩;exact⟨by positivity,p,rfl,dE p⟩
 ·rintro⟨_,p,rfl,h⟩;refine⟨(u8 p.val).2.1,(u8 p.val).2.2,p.property,?_⟩;exact add_left_cancel (h.symm.trans (dE p))
def fY:={u:L2 | ∃f:Engel->ℂ,(u:Engel->ℂ)=ᵐ[volume] f∧HasCompactSupport f∧ContDiff ℝ ∞ f}
lemma mS:Dense fY:=Lp.dense_hasCompactSupport_contDiff ENNReal.ofNat_ne_top
lemma x4{f:Engel->ℂ}(hf:ContDiff ℝ ∞ f)(hc:HasCompactSupport f) {v:Engel->Engel}(hv:Continuous v):MemLp (λx=>fderiv ℝ f x (v x)) 2 volume:=by
 apply((hf.continuous_fderiv (by simp)).clm_apply hv).memLp_of_hasCompactSupport;apply(hc.fderiv ℝ).mono';intro x h;apply subset_closure;exact λh'=>h (by simp[h'])
lemma vB:DenseRange J:=by
 apply mS.mono;rintro u ⟨f,hu,hc,hf⟩;have hx:MemLp (horizontalX f) 2 volume:=x4 hf hc continuous_const;have hy:MemLp (horizontalY f) 2 volume:=x4 hf hc (by fun_prop);let p:=WithLp.toLp 2 (u,WithLp.toLp 2 (hx.toLp _,hy.toLp _));have hp:u8 p∈A5:=⟨f,hf,hc,hu,hx.coeFn_toLp,hy.coeFn_toLp⟩;exact⟨⟨p,A5.le_topologicalClosure hp⟩,rfl⟩
lemma E2{f g:Engel->ℂ}(hf:MemLp f 2 volume)(hg:MemLp g 2 volume):Integrable (λx=>inner ℝ (f x) (g x)) volume:=by
 apply(MeasureTheory.L2.integrable_inner (𝕜:=ℝ) (hf.toLp f) (hg.toLp g)).congr;filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp]with x hx E1;rw[hx,E1]
def Dual (v:Engel->Engel):Prop:=Continuous v∧ ∀g:Engel->ℂ,ContDiff ℝ ∞ g->HasCompactSupport g→∃h:L2,∀f:Engel->ℂ,ContDiff ℝ ∞ f->HasCompactSupport f→∀u:L2,(u:Engel->ℂ)=ᵐ[volume] f→(∫x,inner ℝ (g x) (fderiv ℝ f x (v x)))=inner ℝ h u
lemma dF(v:Engel):Dual (λ_=>v):=by
 refine⟨continuous_const,λg hg hc=>?_⟩;have hd:=x4 hg hc (v:=λ_=>v) continuous_const;have F9:MemLp g 2 volume:=hg.continuous.memLp_of_hasCompactSupport hc;refine⟨-hd.toLp _,λf hf hk u hu=>?_⟩;have bd:MemLp f 2 volume:=hf.continuous.memLp_of_hasCompactSupport hk;have s7:=x4 hf hk (v:=λ_=>v) continuous_const;have he:=integral_bilinear_fderiv_right_eq_neg_left_of_integrable (B:=(innerSL ℝ:ℂ→L[ℝ] ℂ→L[ℝ] ℝ)) (f:=g) (g:=f) (v:=v) (E2 hd bd) (E2 F9 s7) (E2 F9 bd) (λx _=>hg.differentiable (by simp) x) (λx _=>hf.differentiable (by simp) x);rw[inner_neg_left,MeasureTheory.L2.inner_def];refine he.trans (congrArg Neg.neg (integral_congr_ae ?_));filter_upwards [hd.coeFn_toLp,hu]with x hx E1;rw[hx,E1]
 rfl
lemma Dual.add{v w:Engel->Engel}(hv:Dual v)(hw:Dual w):Dual (v+w):=by
 refine⟨hv.1.add hw.1,λg hg hc=>?_⟩;obtain⟨a,ha⟩:=hv.2 g hg hc;obtain⟨b,hb⟩:=hw.2 g hg hc;refine⟨a+b,λf hf hk u hu=>?_⟩;have F9:MemLp g 2 volume:=hg.continuous.memLp_of_hasCompactSupport hc;simp only[Pi.add_apply,map_add,inner_add_right];rw[integral_add (E2 F9 (x4 hf hk hv.1)) (E2 F9 (x4 hf hk hw.1)),ha f hf hk u hu,hb f hf hk u hu,inner_add_left]
lemma Dual.smul{v:Engel->Engel}(hv:Dual v) {a:Engel->ℝ}(ha:ContDiff ℝ ∞ a):Dual (a•v):=by
 refine⟨ha.continuous.smul hv.1,λg hg hc=>?_⟩;obtain⟨b,hb⟩:=hv.2 (a•g) (ha.smul hg) hc.smul_left;refine⟨b,λf hf hk u hu=>?_⟩;rw[<-hb f hf hk u hu];simp only[Pi.smul_apply',map_smul,real_inner_smul_left,real_inner_smul_right]
lemma mT{v:Engel->Engel}(hv:Dual v) (D:T5→L[ℂ] L2) (hD:∀p∈A5,∃f:Engel->ℂ,ContDiff ℝ ∞ f∧HasCompactSupport f∧(p.1:Engel->ℂ)=ᵐ[volume] f∧(D p:Engel->ℂ)=ᵐ[volume] (λx=>fderiv ℝ f x (v x))) (p:T5)(hp:p∈horizontalGraph)(hu:p.1=0):D p=0:=by
 have fZ (z:L2) (hz:z∈fY):inner ℝ z (D p)=0:=by
  obtain⟨g,hz,hc,hg⟩:=hz;obtain⟨h,hh⟩:=hv.2 g hg hc;have he:closure (A5:Set T5)⊆{q | inner ℝ z (D q)=inner ℝ h q.1}:=by
   apply closure_minimal _ (isClosed_eq (by fun_prop) (by fun_prop));intro q hq;obtain⟨f,hf,hk,N7,bf⟩:=hD q hq;change inner ℝ z (D q)=inner ℝ h q.1;rw[<-hh f hf hk q.1 N7,MeasureTheory.L2.inner_def];apply integral_congr_ae;filter_upwards [hz,bf]with x hx E1;rw[hx,E1]
  have dG:inner ℝ z (D p)=inner ℝ h p.1:=he hp;rwa [hu,inner_zero_right]at dG
 have hf:closure fY⊆{z | inner ℝ z (D p)=0}:=closure_minimal (λz hz=>fZ z hz) (isClosed_eq (by fun_prop) continuous_const);exact inner_self_eq_zero.mp (show inner ℝ (D p) (D p)=0 from hf (mS (D p)))
lemma vC:Function.Injective J:=by
 refine(injective_iff_map_eq_zero J).mpr λp hp=>?_;have hx:=dF (Pi.single (0:Fin 4) 1);have hy:=((dF (Pi.single (1:Fin 4) 1)).add ((dF (Pi.single (2:Fin 4) 1)).smul (a:=λx=>x 0) (by fun_prop))).add ((dF (Pi.single (3:Fin 4) 1)).smul (a:=λx=>(x 0)^2/2) (by fun_prop));have hu:(u8 p.val).2.1=0:=mT hx ((ContinuousLinearMap.fst ℂ L2 L2).comp (ContinuousLinearMap.snd ℂ L2 (L2×L2))) (by rintro q ⟨f,hf,hc,hu,hv,_⟩;exact⟨f,hf,hc,hu,hv⟩) (u8 p.val) p.property hp;have hv:(u8 p.val).2.2=0:=mT hy ((ContinuousLinearMap.snd ℂ L2 L2).comp (ContinuousLinearMap.snd ℂ L2 (L2×L2))) (by rintro q ⟨f,hf,hc,hu,_,hv⟩;exact⟨f,hf,hc,hu,hv⟩) (u8 p.val) p.property hp;have he:=dE p;simp[hp,hu,hv]at he;exact he
open bQ
namespace b5
abbrev l2:=C(X,ℂ)
def m6 (f:l2):CX:=⟨λx=>(f x).re,by fun_prop⟩
def m2 (f:l2):CX:=⟨λx=>(f x).im,by fun_prop⟩
variable (A:b5)
def d2 (f:l2):v5:=A.act (m6 f)+Complex.I•A.act (m2 f)
lemma dH(f:l2)(u:L2):inner ℂ u (A.d2 f u)=∫x,f x ∂A.μ u:=by
 rw[d2,add_apply,smul_apply,inner_add_right,inner_smul_right,<-A.fO,<-A.fO,mul_comm Complex.I];exact integral_re_add_im (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
lemma aP(f g:l2)(u:L2):A.d2 (f*g) u=A.d2 f (A.d2 g u):=by
 have hr:m6 (f*g)=m6 f*m6 g-m2 f*m2 g:=ContinuousMap.ext λ_=>Complex.mul_re _ _
 have hi:m2 (f*g)=m6 f*m2 g+m2 f*m6 g:=ContinuousMap.ext λ_=>Complex.mul_im _ _
 simp only[d2,hr,hi,map_add,map_sub,map_mul,add_apply,sub_apply,smul_apply,map_smul,mul_apply_eq_comp,smul_add,smul_smul,Complex.I_mul_I,neg_one_smul];abel
lemma X0(f:l2)(u:L2):‖A.d2 f u‖^2=∫x,‖f x‖^2 ∂A.μ u:=by
 have vD:A.d2 (star f)=A.act (m6 f)-Complex.I•A.act (m2 f):=by
  have hr:m6 (star f)=m6 f:=ContinuousMap.ext λ_=>rfl
  have hi:m2 (star f)=-m2 f:=ContinuousMap.ext λ_=>rfl
  simp[d2,hr,hi,sub_eq_add_neg]
 have he (v:L2):inner ℂ (A.d2 f u) v=inner ℂ u (A.d2 (star f) v):=by
  rw[vD,d2,add_apply,smul_apply,sub_apply,smul_apply,inner_add_left,inner_sub_right,inner_smul_left,inner_smul_right,A.W7,A.W7];simp[sub_eq_add_neg]
 have ht:=A.dH (star f*f) u;rw[A.aP,<-he,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal]at ht;apply Complex.ofReal_injective;rw[Complex.ofReal_pow,ht,<-integral_complex_ofReal];exact integral_congr_ae (ae_of_all _ λx=>by
  simp[mul_comm (starRingEnd ℂ _),Complex.mul_conj,Complex.normSq_eq_norm_sq])
def A6 (L:ℝ):CX where
 toFun x:=((max (x.val^2) (3*L^2+1)⁻¹)⁻¹-1)/L^2
 continuous_toFun:=by
  have j7 (x:X):0<max (x.val^2) (3*L^2+1)⁻¹:=lt_of_lt_of_le (by positivity) (le_max_right _ _);exact(((continuous_subtype_val.pow 2 |>.max continuous_const).inv₀ (λx=>(j7 x).ne')).sub continuous_const).div_const _
def s8 (L t:ℝ):l2 where
 toFun x:=(L:ℂ)⁻¹^2*v4 (A6 L x)*u3 (t*L) (A6 L x)
 continuous_toFun:=by
  have hw:=aJ.smooth.continuous;have hp:=(fB (t*L)).continuous;fun_prop
lemma mU{L:ℝ}(hL:0<L){x:X}(hx:x.val≠0):A6 L x=y7 x/L^2∨(A6 L x=3∧3<=y7 x/L^2):=by
 change((max (x.val^2) (3*L^2+1)⁻¹)⁻¹-1)/L^2=_∨_;by_cases h:(3*L^2+1)⁻¹<=x.val^2
 ·left;rw[max_eq_left h,<-inv_pow]
  rfl
 ·right;have hs:=(le_inv_comm₀ (sq_pos_of_ne_zero hx) (show 0<3*L^2+1 by positivity)).mp (not_le.mp h).le;constructor
  ·change((max (x.val^2) (3*L^2+1)⁻¹)⁻¹-1)/L^2=3;rw[max_eq_right (not_le.mp h).le,inv_inv,add_sub_cancel_right,mul_div_cancel_right₀ _ (pow_ne_zero _ hL.ne')]
  ·rw[le_div_iff₀ (by positivity:0<L^2)];unfold y7;rw[inv_pow];linarith
lemma vE{L:ℝ}(hL:0<L){x:X}(hx:x.val≠0):s8 L 1 x=extendMultiplier (B6 v4 L) (y7 x):=by
 rw[extendMultiplier,dif_pos (fT hx)];change(L:ℂ)⁻¹^2*v4 (A6 L x)*u3 (1*L) (A6 L x)=(L:ℂ)⁻¹^2*v4 (y7 x/L^2)*u3 L (y7 x/L^2);rw[one_mul];rcases mU hL hx with he | ⟨he,e5⟩
 ·rw[he]
 ·have hz (y:ℝ) (hy:3<=y):v4 y=0:=image_eq_zero_of_notMem_tsupport λh=>by linarith only[(aJ.supp h).2,hy]
  simp[he,hz 3 le_rfl,hz _ e5]
def y8 (k:ℕ) (t:ℝ):v5:=A.d2 (s8 (4^k) t)
lemma vF(k:ℕ):IsMultiplier A.res (B6 v4 (4^k)) (A.y8 k 1):=by
 intro u;rw[y8,A.dH];change _=∫r,extendMultiplier _ r ∂(A.μ u).map y7;rw[integral_map aN.aemeasurable (ll (ly aJ _)).aestronglyMeasurable];exact integral_congr_ae ((A.ba u).mono λx hx=>vE (by positivity) hx)
end b5
namespace b5
variable (A:b5)
lemma mV(u:L2)(f:l2):‖A.d2 f u‖<=‖u‖*‖f‖:=by
 rw[<-sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),A.X0,mul_pow,<-A.total];have hi:Integrable (λx=>‖f x‖^2) (A.μ u):=(f.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _);have hh:=integral_mono hi (integrable_const (μ:=A.μ u) (‖f‖^2)) (λx=>
  pow_le_pow_left₀ (norm_nonneg (f x)) (f.norm_coe_le_norm x) 2)
 simpa[smul_eq_mul]using hh
def mW (u:L2):l2→L[ℝ] L2:=LinearMap.mkContinuous ({
   toFun:=λf=>A.d2 f u
   map_add':=by
    intro f g;have hr:m6 (f+g)=m6 f+m6 g:=ContinuousMap.ext λ_=>rfl
    have hi:m2 (f+g)=m2 f+m2 g:=ContinuousMap.ext λ_=>rfl
    simp only[d2,hr,hi,map_add,add_apply,smul_apply,smul_add];abel
   map_smul':=by
    intro c f;have hr:m6 (c•f)=c•m6 f:=ContinuousMap.ext λx=>by simp[m6,Complex.real_smul]
    have hi:m2 (c•f)=c•m2 f:=ContinuousMap.ext λx=>by simp[m2,Complex.real_smul]
    change A.d2 (c•f) u=c•A.d2 f u;simp only[d2,hr,hi,map_smul,smul_apply,smul_add,add_apply];rw[smul_comm Complex.I c]}:l2→ₗ[ℝ] L2)
  ‖u‖ (A.mV u)
lemma vG(a:ℂ)(f:l2)(u:L2):A.d2 (a•f) u=a•A.d2 f u:=by
 have he:A.d2 (a•f)=a•A.d2 f:=by
  suffices h:(A.d2 (a•f)).toLinearMap=(a•A.d2 f).toLinearMap from ContinuousLinearMap.ext λv=>DFunLike.congr_fun h v;apply(ext_inner_map _ _).mp;intro v;change inner ℂ (A.d2 (a•f) v) v=inner ℂ (a•A.d2 f v) v;rw[<-inner_conj_symm,<-inner_conj_symm (a•A.d2 f v) v,A.dH,inner_smul_right,A.dH,<-integral_const_mul]
  rfl
 rw[he]
 rfl
lemma vH(f g:l2)(u:L2):A.d2 (f+g) u=A.d2 f u+A.d2 g u:=map_add (A.mW u) f g
def X1 (L:ℝ):l2:=⟨λx=>((L^2*A6 L x:ℝ):ℂ),by fun_prop⟩
def X2 (L:ℝ):l2:=(Complex.I/(L:ℂ))•X1 L
lemma mX{L:ℝ}(hL:0<L):s8 L=λt:ℝ=>s8 L 0*NormedSpace.exp (t•X2 L):=by
 funext t;refine ContinuousMap.ext λx=>?_;have he:NormedSpace.exp (t•X2 L) x=Complex.exp ((t•X2 L) x):=(NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℂ x) (continuous_eval_const x) (t•X2 L)).trans (congrFun Complex.exp_eq_exp_ℂ _).symm;rw[ContinuousMap.mul_apply,he];have hL':(L:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hL.ne';simp only[s8,u3,ContinuousMap.coe_mk,zero_mul,Complex.ofReal_zero,Complex.exp_zero,mul_one,X2,X1,ContinuousMap.smul_apply,Complex.real_smul,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_pow];congr 2;field_simp
lemma vI{L:ℝ}(hL:0<L)(t:ℝ):HasDerivAt (s8 L) ((Complex.I/(L:ℂ))•(X1 L*s8 L t)) t:=by
 have hh:=(hasDerivAt_exp_smul_const (X2 L) t).const_mul (s8 L 0);rw[<-mX hL]at hh;have he:=(congrFun (mX hL) t).symm;rw[<-mul_assoc,he,X2,mul_smul_comm,mul_comm (s8 L t)]at hh;exact hh
def p3 (u v:L2):Prop:=A.T (A.T (u+v))=u
def bg (k:ℕ) (t:ℝ) (u:L2):=A.d2 (X1 (4^k)*s8 (4^k) t) u
lemma vJ(k:ℕ)(u:L2)(t:ℝ):HasDerivAt (λs=>A.y8 k s u) ((Complex.I/((4^k:ℝ):ℂ))•A.bg k t u) t:=by
 rw[bg,<-A.vG];exact(A.mW u).hasFDerivAt.comp_hasDerivAt t (vI (show 0<(4:ℝ)^k by positivity) t)
def index:l2:=⟨λx=>x.val,by fun_prop⟩
lemma vK:A.d2 index=A.T:=by
 have hr:m6 index=n1:=ContinuousMap.ext λ_=>rfl
 have hi:m2 index=0:=ContinuousMap.ext λ_=>rfl
 simp[d2,hr,hi,A.N5]
lemma vL{L:ℝ}(hL:0<L)(t:ℝ):index*(index*(s8 L t+X1 L*s8 L t))=s8 L t:=by
 refine ContinuousMap.ext λx=>?_;by_cases hx:x.val=0
 ·have he:A6 L x=3:=by
   change((max (x.val^2) (3*L^2+1)⁻¹)⁻¹-1)/L^2=3;rw[hx,zero_pow (by norm_num:(2:ℕ)≠0),max_eq_right (by positivity),inv_inv,add_sub_cancel_right,mul_div_cancel_right₀ _ (pow_ne_zero 2 hL.ne')]
  have hz:v4 3=0:=image_eq_zero_of_notMem_tsupport λh=>by
   linarith only[(aJ.supp h).2]
  simp[index,s8,he,hz]
 simp only[ContinuousMap.mul_apply,ContinuousMap.add_apply];rcases mU hL hx with he | ⟨he,_⟩
 ·have hi:index x*index x*(1+X1 L x)=1:=by
   have hh:x.val*x.val*(1+L^2*A6 L x)=1:=by
    rw[he,mul_div_cancel₀ _ (pow_ne_zero 2 hL.ne'),y7];field_simp;ring
   unfold index X1;simp only[ContinuousMap.coe_mk];exact_mod_cast hh
  linear_combination s8 L t x*hi
 ·have hz:v4 3=0:=image_eq_zero_of_notMem_tsupport λh=>by
   linarith only[(aJ.supp h).2]
  simp[s8,he,hz]
lemma vM(k:ℕ)(u:L2)(t:ℝ):A.p3 (A.y8 k t u) (A.bg k t u):=by
 rw[p3,y8,bg,<-A.vK,<-A.vH,<-A.aP,<-A.aP,mul_assoc,vL (by positivity)]
end b5
namespace b5
lemma fa{A:b5}{x y u v:L2} (h:A.p3 x y)(h':A.p3 u v):inner ℂ x v=inner ℂ y u:=by
 have hh (a b:L2):inner ℂ (A.T a) b=inner ℂ a (A.T b):=(ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp A.sa) a b;have he:inner ℂ x (u+v)=inner ℂ (x+y) u:=by
  calc
   _=inner ℂ (A.T (A.T (x+y))) (u+v):=congrArg (λz=>inner ℂ z (u+v)) h.symm
   _=_:=by rw[hh,hh,show A.T (A.T (u+v))=u from h']
 rw[inner_add_right,inner_add_left]at he;exact add_left_cancel he
lemma bh(u v:L2):inner ℝ u v=(inner ℂ u v).re:=by
 rw[MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def];exact integral_re (MeasureTheory.L2.integrable_inner (𝕜:=ℂ) u v)
lemma vN{A:b5}{u v:L2}(h:A.p3 u v)(L:ℝ):inner ℝ u ((Complex.I/(L:ℂ))•v)=0:=by
 have hz:(inner ℂ u v).im=0:=by
  have he:(starRingEnd ℂ) (inner ℂ u v)=inner ℂ u v:=(inner_conj_symm _ _).trans (fa h h).symm;have hi:=congrArg Complex.im he;rw[Complex.conj_im]at hi;linarith
 rw[bh,inner_smul_right];simp[Complex.mul_re,hz,Complex.div_re]
lemma vO{z v r:ℝ->L2}{A:b5}{L C:ℝ} (hd:∀t∈Icc (0:ℝ) 1,HasDerivAt z ((Complex.I/(L:ℂ))•v t+r t) t) (hg:∀t∈Icc (0:ℝ) 1,A.p3 (z t) (v t)) (hb:∀t∈Icc (0:ℝ) 1,‖r t‖<=C):
 |‖z 1‖-‖z 0‖|<=C:=by
 have hC:0<=C:=(norm_nonneg _).trans (hb 0 (left_mem_Icc.mpr zero_le_one));let f (ε t:ℝ):=Real.sqrt (‖z t‖^2+ε)
 have he (ε:ℝ) (hε:0<ε): |f ε 1-f ε 0|<=C:=by
  have j7 (t:ℝ):0<‖z t‖^2+ε:=by positivity
  let g (t:ℝ):=(2*inner ℝ (z t) (r t))/(2*f ε t);have X3 (t:ℝ) (ht:t∈Icc (0:ℝ) 1):HasDerivAt (f ε) (g t) t:=by
   have h:=(((hd t ht).norm_sq).add_const ε).sqrt (j7 t).ne';rw[inner_add_right,vN (hg t ht),zero_add]at h;exact h
  rw[<-Real.norm_eq_abs];refine norm_image_sub_le_of_norm_deriv_le_segment_01' (λt ht=>(X3 t ht).hasDerivWithinAt) λt ht=>?_;have hn:‖z t‖<=f ε t:=(Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_right hε.le));have vP:0<f ε t:=Real.sqrt_pos.2 (j7 _);have hu:=(abs_real_inner_le_norm (z t) (r t)).trans (mul_le_mul hn (hb t (Ico_subset_Icc_self ht)) (norm_nonneg _) vP.le);unfold g;rw[Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (show 0<(2:ℝ) by norm_num),abs_of_pos (show 0<2*f ε t by positivity),div_le_iff₀ (by positivity)];linarith
 have hc:Continuous (λε=>|f ε 1-f ε 0|):=by unfold f;fun_prop
 have hh:=le_of_tendsto (hc.continuousAt.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0)).tendsto (eventually_mem_nhdsWithin.mono λε h=>he ε h);simpa[f,Real.sqrt_sq]using hh
variable (A:b5)
theorem vQ(k:ℕ)(u:L2){B B':ℝ->v5}{C:ℝ} (hB:∀t∈Icc (0:ℝ) 1,HasDerivAt (λs=>(B s).restrictScalars ℝ) ((B' t).restrictScalars ℝ) t) (bi:∀t∈Icc (0:ℝ) 1,∀a b:L2,A.p3 a b→∃d:L2,A.p3 (B t a) d∧‖B' t a+(Complex.I/((4^k:ℝ):ℂ))•(B t b-d)‖<=C*‖a‖):
 |‖B 1 (A.y8 k 1 u)‖-‖B 0 (A.y8 k 0 u)‖|<=C*‖A.y8 k 0 u‖:=by
 let a (t:ℝ):=A.y8 k t u;let b (t:ℝ):=A.bg k t u;let c:=Complex.I/((4^k:ℝ):ℂ)
 have ha (t:ℝ):‖a t‖=‖a 0‖:=by
  rw[<-sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)];unfold a y8;rw[A.X0,A.X0];exact integral_congr_ae (ae_of_all _ λx=>by simp[s8,cz])
 have hs (t:ℝ) (ht:t∈Icc (0:ℝ) 1):∃d:L2,A.p3 (B t (a t)) d∧‖B' t (a t)+c•(B t (b t)-d)‖<=C*‖a t‖:=bi t ht _ _ (A.vM k u t);choose! d hd he using hs;refine vO (z:=λt=>B t (a t)) (v:=d) (L:=(4:ℝ)^k) (r:=λt=>B' t (a t)+c•(B t (b t)-d t)) ?_ hd ?_
 ·intro t ht;have h:=(hB t ht).clm_apply (A.vJ k u t);have heq:c•d t+(B' t (a t)+c•(B t (b t)-d t))=B' t (a t)+B t (c•b t):=by
   rw[map_smul,smul_sub];abel
  change HasDerivAt (λs=>B s (a s)) (c•d t+(B' t (a t)+c•(B t (b t)-d t))) t;rw[heq];exact h
 ·intro t ht;exact(he t ht).trans_eq (congrArg (C* ·) (ha t))
end b5
namespace b5
lemma mY(k:ℕ):‖f5 k‖^2=(volume.real (l9 k))⁻¹:=by
 have hp:0<volume.real (l9 k):=ENNReal.toReal_pos (fI k).ne' (W6 k).ne;change ‖indicatorConstLp 2 (show MeasurableSet (l9 k) from measurableSet_closedBall) (W6 k).ne (((volume.real (l9 k))⁻¹:ℝ):ℂ)‖^2=_;rw[norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),ENNReal.toReal_ofNat,<-Real.sqrt_eq_rpow,mul_pow,Real.sq_sqrt hp.le];field_simp
lemma mZ(k j:ℕ):volume.real (l9 (k+j))=((4:ℝ)^k)⁻¹^4*volume.real (l9 j):=by
 have hm (m:ℕ):0<=(x3 m 0)⁻¹/100:=by have:=bV m 0;positivity
 unfold l9;rw[Measure.addHaar_real_closedBall' volume _ (hm (k+j)),Measure.addHaar_real_closedBall' volume _ (hm j)];have he:Module.finrank ℝ Engel=4:=by simp[Engel]
 rw[he];simp only[x3,add_zero,pow_add,mul_inv];ring
lemma vR{L:ℝ}(hL:0<L)(t:ℝ):‖s8 L t‖<=L⁻¹^2:=by
 apply(ContinuousMap.norm_le _ (by positivity:0<=L⁻¹^2)).mpr;intro x;change ‖(L:ℂ)⁻¹^2*v4 (A6 L x)*u3 (t*L) (A6 L x)‖<=_;rw[norm_mul,cz,mul_one,norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg hL.le,v4,Complex.norm_real,Real.norm_of_nonneg k6.nonneg];exact mul_le_of_le_one_right (sq_nonneg _) k6.le_one
variable (A:b5)
def e6 (j k:ℕ) (t:ℝ):L2:=A.y8 k t (f5 (k+j))
lemma ma(j k:ℕ)(t:ℝ):‖A.e6 j k t‖<=‖f5 j‖:=by
 refine(A.mV _ _).trans ?_;refine(mul_le_mul_of_nonneg_left (vR (by positivity) t) (norm_nonneg _)).trans ?_;rw[<-sq_le_sq₀ (by positivity) (norm_nonneg _),mul_pow,mY,mY,mZ];field_simp;exact le_rfl
def t8 (B:ℕ->ℝ->v5):Prop:=∃(M:ℝ) (D:ℕ->ℝ->v5),0<=M∧ ∀ᶠ k in atTop,(∀t∈Icc (0:ℝ) 1,HasDerivAt (λs=>(B k s).restrictScalars ℝ) ((D k t).restrictScalars ℝ) t)∧ ∀t∈Icc (0:ℝ) 1,∀a b:L2,A.p3 a b→∃d,A.p3 (B k t a) d∧‖D k t a+(Complex.I/((4^k:ℝ):ℂ))•(B k t b-d)‖<=(M/(4:ℝ)^k)*‖a‖
lemma mb{B:ℕ->ℝ->v5}(h:A.t8 B)(j:ℕ):∃M:ℝ,0<=M∧ ∀ᶠ k in atTop,
  |‖B k 1 (A.e6 j k 1)‖-‖B k 0 (A.e6 j k 0)‖|<=M/(4:ℝ)^k:=by
 obtain⟨M,D,hM,he⟩:=h;refine⟨M*‖f5 j‖,by positivity,?_⟩;filter_upwards [he]with k hk;refine(A.vQ k (f5 (k+j)) hk.1 hk.2).trans ?_;rw[div_mul_eq_mul_div];exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (A.ma j k 0) hM) (by positivity)
lemma fc{B:ℕ->ℝ->v5}(h:A.t8 B)(j:ℕ){b:ℝ} (hi:Tendsto (λk=>‖B k 0 (A.e6 j k 0)‖) atTop (𝓝 b)):Tendsto (λk=>‖B k 1 (A.e6 j k 1)‖) atTop (𝓝 b):=by
 obtain⟨M,_,he⟩:=A.mb h j;have ht:Tendsto (λk:ℕ=>M/(4:ℝ)^k) atTop (𝓝 0):=tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num));have vS:Tendsto (λk=>‖B k 0 (A.e6 j k 0)‖-M/(4:ℝ)^k) atTop (𝓝 b):=by
  simpa only[sub_zero]using hi.sub ht
 have vT:Tendsto (λk=>‖B k 0 (A.e6 j k 0)‖+M/(4:ℝ)^k) atTop (𝓝 b):=by
  simpa only[add_zero]using hi.add ht
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' vS vT ?_ ?_
 ·filter_upwards [he]with k hk;linarith only[(abs_le.mp hk).1]
 ·filter_upwards [he]with k hk;linarith only[(abs_le.mp hk).2]
end b5
namespace k1
def b9 (η ζ ν s:ℝ):=η+s*ζ+s^2*ν/2
lemma mc{x:ℝ->ℝ}(hx:Continuous x)(h0:x 0=0)(h1:1<=x 1) {P:ℝ->Prop}(hp:∀t∈Ioo (0:ℝ) 1,P (x t)):P (1/4)∧P (1/2)∧P (3/4):=by
 have hi (s:ℝ) (hs:0<s) (hs':s<1):P s:=by
  have hu:s∈Ioo (x 0) (x 1):=⟨by rwa [h0],hs'.trans_le h1⟩;obtain⟨t,ht,rfl⟩:=intermediate_value_Ioo zero_le_one hx.continuousOn hu;exact hp t ht
 exact⟨hi _ (by norm_num) (by norm_num),hi _ (by norm_num) (by norm_num),hi _ (by norm_num) (by norm_num)⟩
lemma vU{x:ℝ->ℝ}(hx:Continuous x)(h0:x 0=0)(h1:1<=x 1) {η ζ ν:ℝ}(h:∀t∈Ioo (0:ℝ) 1,b9 η ζ ν (x t)^2<=2):
 |η|<=14∧|ζ|<=64∧|ν|<=128:=by
 have he (t:ℝ) (ht:t∈Ioo (0:ℝ) 1): |b9 η ζ ν (x t)|<=2:=by
  rw[abs_le];constructor<;>nlinarith only[h t ht]
 obtain⟨h2,h3,h4⟩:=mc hx h0 h1 (P:=λs=>|b9 η ζ ν s|<=2) he;simp only[abs_le,b9]at h2 h3 h4 ⊢;constructor
 ·constructor<;>linarith only[h2.1,h2.2,h3.1,h3.2,h4.1,h4.2]
 constructor<;>constructor<;>linarith only[h2.1,h2.2,h3.1,h3.2,h4.1,h4.2]
lemma vV{x W:ℝ->ℝ}(hx:Continuous x)(h0:x 0=0)(h1:1<=x 1) {η ζ ν:ℝ}(hd:∀t:ℝ,HasDerivAt W (-2*b9 η ζ ν (x t)^2) t) (hw:W 0=W 1):η=0∧ζ=0∧ν=0:=by
 have hm:Antitone W:=antitone_of_deriv_nonpos (λt=>(hd t).differentiableAt) (λt=>by rw[(hd t).deriv];exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _));have hh (t:ℝ) (ht:t∈Ioo (0:ℝ) 1):b9 η ζ ν (x t)=0:=by
  have he:W=ᶠ[𝓝 t] λ_=>W 0:=by
   filter_upwards [Ioo_mem_nhds ht.1 ht.2]with y hy;exact le_antisymm (hm hy.1.le) (hw.trans_le (hm hy.2.le))
  have hu:=(hd t).unique ((hasDerivAt_const t (W 0)).congr_of_eventuallyEq he);nlinarith only[hu]
 obtain⟨h2,h3,h4⟩:=mc hx h0 h1 (P:=λs=>b9 η ζ ν s=0) hh;unfold b9 at h2 h3 h4;exact⟨by linarith only[h2,h3,h4],by linarith only[h2,h3,h4],by linarith only[h2,h3,h4]⟩
end k1
open Metric
namespace b5
abbrev E3:=ℕ->ℝ->v5
abbrev J5:=ℕ->Engel->ℂ
variable (A:b5)
def fe (j:ℕ) (B:Set Engel) (w:J5) (ε:ℝ):Prop:=∃(Q:E3) (b:ℝ),A.t8 Q∧b^2<ε∧Tendsto (λk=>‖Q k 0 (A.e6 j k 0)‖) atTop (𝓝 b)∧ ∀ᶠ k in atTop,(∫x in B,‖A.e6 j k 1 x-w k x‖^2)<=‖Q k 1 (A.e6 j k 1)‖^2
def ff (j:ℕ) (B:Set Engel) (w:J5) (r c:ℝ):Prop:=∀x∈B,∀s:ℝ,0<s->s<=r→∃(Q:E3) (b:ℝ),A.t8 Q∧volume.real (closedBall x s)*(128*c^2)<b^2∧Tendsto (λk=>‖Q k 0 (A.e6 j k 0)‖) atTop (𝓝 b)∧ ∀ᶠ k in atTop,‖Q k 1 (A.e6 j k 1)‖^2<=∫y in closedBall x s,‖w k y‖^2
def dI (j:ℕ) (B:Set Engel) (w:J5) (r:ℝ):Prop:=∃(Q:Fin 4->E3) (D:ℝ),(∀l,A.t8 (Q l))∧(∀l,∀ᶠ k in atTop,‖Q l k 0 (A.e6 j k 0)‖<=D/(4:ℝ)^k)∧ ∀ᶠ k in atTop,bY (w k) B r (D+4*∑l,((4:ℝ)^k*‖Q l k 1 (A.e6 j k 1)‖)^2)
lemma vW{j:ℕ}{B:Set Engel}{w:J5}{ε:ℝ} (h:A.fe j B w ε):∀ᶠ k in atTop,(∫x in B,‖A.e6 j k 1 x-w k x‖^2)<=ε:=by
 obtain⟨Q,b,hQ,hb,hi,he⟩:=h;have hl:=(A.fc hQ j hi).pow 2;filter_upwards [he,hl.eventually (gt_mem_nhds hb)]with k hk fh;exact hk.trans fh.le
lemma vX{j:ℕ}{B:Set Engel}{w:J5}{r c:ℝ} (h:A.ff j B w r c):fL w B r c:=by
 intro x hx s hs hs';obtain⟨Q,b,hQ,hb,hi,he⟩:=h x hx s hs hs';have hl:=(A.fc hQ j hi).pow 2;filter_upwards [he,hl.eventually (lt_mem_nhds hb)]with k hk fh;exact fh.le.trans hk
lemma vY{j:ℕ}{B:Set Engel}{w:J5}{r:ℝ} (h:A.dI j B w r):∃C:ℝ,0<C∧ ∀ᶠ k in atTop,bY (w k) B r C:=by
 obtain⟨Q,D,hQ,hi,he⟩:=h;choose M hM hm using λl=>A.mb (hQ l) j;let C:=|D| +1+4*∑l,(D+M l)^2
 refine⟨C,by unfold C;positivity,?_⟩;have hu:∀ᶠ k in atTop,∀l,‖Q l k 0 (A.e6 j k 0)‖<=D/(4:ℝ)^k:=eventually_all.mpr hi;filter_upwards [he,hu,eventually_all.mpr hm]with k hk N7 dJ;obtain⟨hw,R,hr,hint,hh,hd⟩:=hk;refine⟨hw,R,hr,hint,hh.trans ?_,hd⟩;refine add_le_add (by linarith only[le_abs_self D]:D<=|D| +1) (mul_le_mul_of_nonneg_left (Finset.sum_le_sum λl _=>?_) (by norm_num));apply pow_le_pow_left₀ (by positivity);rw[mul_comm,<-le_div_iff₀ (by positivity:0<(4:ℝ)^k),add_div];linarith only[N7 l,(abs_le.mp (dJ l)).2]
def fi (j:ℕ) (B:Set Engel) (c:ℝ):Prop:=∀ε:ℝ,0<ε→∃(w:J5) (r:ℝ),0<r∧A.fe j B w ε∧A.ff j B w r c∧A.dI j B w r
lemma vZ{j:ℕ}{B:Set Engel}{c:ℝ} (h:A.fi j B c):fM (λk=>A.y8 k 1 (f5 (k+j))) B c:=by
 intro ε hε;obtain⟨w,r,hr,hl,hb,hm⟩:=h ε hε;obtain⟨C,hC,he⟩:=A.vY hm;exact⟨w,r,C,hr,hC,A.vX hb,he.and (A.vW hl)⟩
end b5
namespace b5
lemma md{A:b5}{Q:E3}(h:A.t8 Q):A.t8 (λk t=>ContinuousLinearMap.id ℂ L2-Q k t):=by
 obtain⟨M,D,hM,he⟩:=h;refine⟨M,λk t=>-D k t,hM,?_⟩;filter_upwards [he]with k hk;constructor
 ·intro t ht;exact(hk.1 t ht).const_sub ((ContinuousLinearMap.id ℂ L2).restrictScalars ℝ)
 ·intro t ht a b hab;obtain⟨d,hd,hb⟩:=hk.2 t ht a b hab;refine⟨b-d,?_,?_⟩
  ·simp only[sub_apply,ContinuousLinearMap.id_apply];rw[p3,show a-Q k t a+(b-d)=(a+b)-(Q k t a+d) by abel,map_sub,map_sub,show A.T (A.T (a+b))=a from hab,show A.T (A.T (Q k t a+d))=Q k t a from hd]
  ·simp only[neg_apply,sub_apply,ContinuousLinearMap.id_apply];rw[show b-Q k t b-(b-d)=-(Q k t b-d) by abel,smul_neg,<-neg_add,norm_neg];exact hb
end b5
namespace k1
def G0 (p y:Engel):ℂ:=Complex.exp (Complex.I*((-(∑i,p i*y i):ℝ):ℂ))
def q3 (j:ℕ) (p:Engel):=(volume.real (l9 j))⁻¹• ∫y in l9 j,G0 p y
lemma va(j:ℕ){p:Engel}(hp:∑i,|p i|<=3):1/2<=‖q3 j p‖:=by
 have hc:Continuous (Function.uncurry G0):=by unfold Function.uncurry G0;fun_prop
 refine uD hc _ (isCompact_closedBall _ _) (fI j) p ?_ ?_
 ·norm_num[G0]
 intro y hy;have N8:‖y‖<=(x3 j 0)⁻¹/100:=by simpa[l9,Metric.mem_closedBall]using hy
 have hl:(x3 j 0)⁻¹<=1:=inv_le_one_of_one_le₀ (fD j 0);have hb (i:Fin 4): |y i|<=1/100:=by
  rw[<-Real.norm_eq_abs];exact(norm_le_pi_norm y i).trans (by linarith only[hl,N8])
 have hs: |∑i,p i*y i|<=(1/2:ℝ):=by
  refine(Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
   _<=∑i,|p i| *(1/100):=Finset.sum_le_sum λi _=>by
    rw[abs_mul];exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
   _<=_:=by rw[<-Finset.sum_mul];linarith only[hp]
 rw[show G0 p 0=1 by simp[G0]];exact(Real.norm_exp_I_mul_ofReal_sub_one_le (x:=-(∑i,p i*y i))).trans (by rw[Real.norm_eq_abs,abs_neg];exact hs)
lemma me(j:ℕ)(p:Engel):(∫y,G0 p y*f5 j y)=q3 j p:=by
 let c:ℂ:=((volume.real (l9 j))⁻¹:ℝ);have he:(f5 j:Engel->ℂ)=ᵐ[volume] (l9 j).indicator (λ_=>c):=indicatorConstLp_coeFn (hs:=show MeasurableSet (l9 j) from measurableSet_closedBall) (hμs:=(W6 j).ne);have hi:(λy=>G0 p y*f5 j y)=ᵐ[volume] (l9 j).indicator (λy=>c*G0 p y):=by
  filter_upwards [he]with y hy;rw[hy];by_cases h:y∈l9 j<;>simp[h,mul_comm]
 rw[integral_congr_ae hi,integral_indicator (show MeasurableSet (l9 j) from measurableSet_closedBall),integral_const_mul,q3,Complex.real_smul]
end k1
namespace k1
lemma vb{Q:Engel->Engel}{Q':Engel->Engel→L[ℝ] Engel} {P W:Set Engel}(hk:IsCompact P)(hw:W⊆Q '' P) (hd:∀p∈P,HasFDerivAt Q (Q' p) p) {D:ℝ}(hD:0<=D)(hb:∀p∈P,|(Q' p).det|<=D):volume.real W<=D*volume.real P:=by
 have he:volume W<=ENNReal.ofReal D*volume P:=by
  refine(measure_mono hw).trans ((addHaar_image_le_lintegral_abs_det_fderiv volume hk.measurableSet (λp hp=>(hd p hp).hasFDerivWithinAt)).trans ?_);rw[<-setLIntegral_const];apply lintegral_mono_ae;filter_upwards [ae_restrict_mem hk.measurableSet]with p hp;exact ENNReal.ofReal_le_ofReal (hb p hp)
 have ht:=ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk.measure_lt_top.ne) he;rw[ENNReal.toReal_mul,ENNReal.toReal_ofReal hD]at ht;exact ht
lemma vc{Q:Engel->Engel}{Q':Engel->Engel→L[ℝ] Engel} {P:Set Engel}(hk:IsCompact P){x:Engel}{s:ℝ}(hs:0<s) (hw:Metric.closedBall x (s/2)⊆Q '' P) (hd:∀p∈P,HasFDerivAt Q (Q' p) p) {D:ℝ}(hD:0<=D)(hb:∀p∈P,|(Q' p).det|<=D) (aQ:∀p∈P,∑i,|p i|<=3) {c m:ℝ}(hc:8192*D*c^2<m)(j:ℕ) {g:Engel->ℝ}(hi:Integrable g volume)(hn:∀p,0<=g p) (hl:∀p∈P,m*‖q3 j p‖^2<=g p):volume.real (Metric.closedBall x s)*(128*c^2)< ∫p,g p:=by
 have hv:=vb hk hw hd hD hb;have hp:0<volume.real (Metric.closedBall x (s/2)):=ENNReal.toReal_pos (Metric.measure_closedBall_pos volume x (by positivity:0<s/2)).ne' (isCompact_closedBall _ _).measure_lt_top.ne;have hP:0<volume.real P:=pos_of_mul_pos_right (hp.trans_le hv) hD;have hm:0<m:=lt_of_le_of_lt (by positivity) hc;have he:volume.real (Metric.closedBall x s)=16*volume.real (Metric.closedBall x (s/2)):=by
  rw[Measure.addHaar_real_closedBall' volume x hs.le,Measure.addHaar_real_closedBall' volume x (by positivity:0<=s/2),show Module.finrank ℝ Engel=4 by simp[Engel]];ring
 have ht:volume.real P*(m/4)<=∫p,g p:=by
  rw[<-smul_eq_mul,<-setIntegral_const];refine(setIntegral_mono_on (integrableOn_const (C:=m/4) hk.measure_lt_top.ne) hi.integrableOn hk.measurableSet ?_).trans (setIntegral_le_integral hi (ae_of_all _ hn));intro p aR;refine le_trans ?_ (hl p aR);have hq:=pow_le_pow_left₀ (by norm_num) (va j (aQ p aR)) 2;linarith only[mul_le_mul_of_nonneg_left hq hm.le]
 refine lt_of_lt_of_le ?_ ht;rw[he];linarith only[mul_le_mul_of_nonneg_right hv (sq_nonneg c),mul_lt_mul_of_pos_left hc hP]
end k1
namespace b5
variable (A:b5)
lemma vd{u v:L2}(h:A.p3 u v):0<= inner ℝ u v:=by
 have hh (a b:L2):inner ℂ (A.T a) b=inner ℂ a (A.T b):=(ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp A.sa) a b;have he:inner ℝ u (u+v)=‖A.T (u+v)‖^2:=by
  rw[bh]
  calc
   _=(inner ℂ (A.T (A.T (u+v))) (u+v)).re:=by rw[show A.T (A.T (u+v))=u from h]
   _=_:=by rw[hh,<-bh,real_inner_self_eq_norm_sq]
 have hl:‖u‖<=‖A.T (u+v)‖:=by
  calc
   _=‖A.T (A.T (u+v))‖:=congrArg norm (Eq.symm h)
   _<=_:=by simpa only[one_mul]using A.T.le_of_opNorm_le A.bound (A.T (u+v))
 rw[inner_add_right,real_inner_self_eq_norm_sq]at he;linarith only[he,pow_le_pow_left₀ (norm_nonneg _) hl 2]
def base (k:ℕ):ℝ:=((4:ℝ)^k)⁻¹^2
lemma bj(k:ℕ):0<base k:=by unfold base;positivity
lemma ve(k:ℕ):base k<=1:=pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
def v7 (k:ℕ):CX:=n1*n1+base k•(1-n1*n1)
lemma dK(k:ℕ)(x:X):v7 k x=x.val^2+base k*(1-x.val^2):=by
 simp[v7,n1,sq]
lemma aS(k:ℕ)(x:X):0<v7 k x:=by
 rw[dK];linarith only[bj k,mul_nonneg (sub_nonneg.mpr (ve k)) (sq_nonneg x.val)]
def l6 (k:ℕ):CX:=⟨λx=>x.val^2/v7 k x,(continuous_subtype_val.pow 2).div (v7 k).continuous (λx=>(aS k x).ne')⟩
lemma dL(k:ℕ)(x:X):l6 k x∈X:=by
 change x.val^2/v7 k x∈Icc (0:ℝ) 1;refine⟨div_nonneg (sq_nonneg _) (aS k x).le,(div_le_one (aS k x)).mpr ?_⟩;rw[dK];exact le_add_of_nonneg_right (mul_nonneg (bj _).le (sub_nonneg.mpr (pow_le_one₀ x.property.1 x.property.2)))
lemma vg(k:ℕ):l6 k*v7 k=n1*n1:=by
 refine ContinuousMap.ext λx=>?_;change x.val^2/v7 k x*v7 k x=x.val*x.val;rw[div_mul_cancel₀ _ (aS _ _).ne',sq]
def n5 (k:ℕ):v5:=A.act (l6 k)
lemma vh(k:ℕ){u v:L2}(h:A.p3 u v):A.n5 k (u+base k•v)=u:=by
 have he:A.act (v7 k) (u+v)=u+base k•v:=by
  rw[v7,map_add A.act,map_smul A.act,map_sub A.act,map_one A.act,map_mul A.act,A.N5,add_apply,smul_apply,sub_apply,one_apply_eq_self,mul_apply_eq_comp,show A.T (A.T (u+v))=u from h,add_sub_cancel_left]
 rw[n5,<-he,<-mul_apply_eq_comp (A.act _) (A.act _),<-map_mul,vg,map_mul,A.N5,mul_apply_eq_comp];exact h
lemma mf(k:ℕ)(z:L2):A.p3 (A.n5 k z) ((base k)⁻¹•(z-A.n5 k z)):=by
 have vi:n1*n1*(l6 k+(base k)⁻¹•(1-l6 k))=l6 k:=by
  refine ContinuousMap.ext λx=>?_;change x.val*x.val*(x.val^2/v7 k x+(base k)⁻¹*(1-x.val^2/v7 k x))=x.val^2/v7 k x;have hd:=(aS k x).ne';have hb:=(bj k).ne';field_simp;rw[dK];ring
 have ht:=congrArg (λf:CX=>A.act f z) vi;simp only[map_mul A.act,map_add A.act,map_smul A.act,map_sub A.act,map_one A.act,A.N5,mul_apply_eq_comp,add_apply,smul_apply,sub_apply,one_apply_eq_self]at ht;exact ht
lemma fj(k:ℕ)(z:L2):‖A.n5 k z‖<=‖z‖:=by
 have hh:=A.vd (A.mf k z);rw[real_inner_smul_right]at hh;have hn:=nonneg_of_mul_nonneg_right hh (inv_pos.mpr (bj k));have h:=norm_add_sq_real (A.n5 k z) (z-A.n5 k z);rw[add_sub_cancel]at h;rw[<-sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)];linarith only[h,hn,sq_nonneg ‖z-A.n5 k z‖]
lemma vj(k:ℕ){u v:L2}(h:A.p3 u v)(z:L2):‖A.n5 k z-u‖<=‖z-(u+base k•v)‖:=by
 have hh:=A.fj k (z-(u+base k•v));rwa [map_sub,A.vh k h]at hh
end b5
namespace b5
abbrev mg:=ℕ->L2→ₗᵢ[ℂ] L2
def fk (k:ℕ):C(X,X):=⟨λx=>⟨l6 k x,dL k x⟩,(l6 k).continuous.subtype_mk _⟩
def l5 (k:ℕ) (f:CX):CX:=f.comp (fk k)
lemma vk(k:ℕ)(f g:CX):l5 k (f-g)=l5 k f-l5 k g:=ContinuousMap.ext λ_=>rfl
lemma vl(k:ℕ)(f g:CX):l5 k (f+g)=l5 k f+l5 k g:=ContinuousMap.ext λ_=>rfl
lemma vm(k:ℕ)(f g:CX):l5 k (f*g)=l5 k f*l5 k g:=ContinuousMap.ext λ_=>rfl
lemma mh(k:ℕ)(f:CX):‖l5 k f‖<=‖f‖:=(ContinuousMap.norm_le _ (norm_nonneg _)).mpr λx=>f.norm_coe_le_norm (fk k x)
lemma dM(A:b5)(f:CX)(u:L2):‖A.act f u‖<=‖f‖*‖u‖:=by
 have he:‖A.emb u 1‖=‖u‖:=by
  rw[<-A.fP];change ‖A.act 1 u‖=_;rw[map_one,one_apply_eq_self]
 refine(A.fP u f).trans_le ?_;rw[<-he];apply Lp.norm_le_mul_norm_of_ae_le_mul;filter_upwards [A.N6 u f,A.N6 u 1]with x hx hy;rw[hx,hy,ContinuousMap.one_apply,norm_one,mul_one];exact f.norm_coe_le_norm _
def A7 (A B:b5) (D:mg) (f:CX):Prop:=∀u,Tendsto (λk=>A.act (l5 k f) (D k u)-D k (B.act f u)) atTop (𝓝 0)
variable {A B:b5} {D:mg} {f g:CX}
lemma A7.add(hf:A7 A B D f)(hg:A7 A B D g):A7 A B D (f+g):=by
 intro u;have hh:=(hf u).add (hg u);rw[add_zero]at hh;refine hh.congr (λk=>?_);simp only[vl,map_add A.act,map_add B.act,add_apply,map_add];abel
lemma A7.mul(hf:A7 A B D f)(hg:A7 A B D g):A7 A B D (f*g):=by
 intro u;let e:=λk=>A.act (l5 k g) (D k u)-D k (B.act g u)
 have he:Tendsto (λk=>A.act (l5 k f) (e k)) atTop (𝓝 0):=by
  rw[tendsto_zero_iff_norm_tendsto_zero];have ht:Tendsto (λk=>‖f‖*‖e k‖) atTop (𝓝 0):=by
   simpa only[norm_zero,mul_zero]using(hg u).norm.const_mul ‖f‖
  exact squeeze_zero (λ_=>norm_nonneg _) (λk=>
   (A.dM _ _).trans (mul_le_mul_of_nonneg_right (mh k f) (norm_nonneg _))) ht
 have hh:=he.add (hf (B.act g u));rw[add_zero]at hh;refine hh.congr (λk=>?_);simp only[e,vm,map_mul A.act,map_mul B.act,mul_apply_eq_comp,map_sub];abel
lemma vo(ht:A7 A B D n1)(p:Polynomial ℝ):A7 A B D (Polynomial.toContinuousMapOnAlgHom X p):=by
 refine p.induction_on (λr=>?_) (λa b ha hb=>?_) (λn r hn=>?_)
 ·have hr:Polynomial.toContinuousMapOnAlgHom X (Polynomial.C r)=r•(1:CX):=by
   rw[Polynomial.C_eq_algebraMap,AlgHomClass.commutes,Algebra.algebraMap_eq_smul_one]
  rw[hr];intro u;have hv (k:ℕ):l5 k (r•(1:CX))=r•(1:CX):=ContinuousMap.ext λx=>rfl
  have hh (k:ℕ):D k (r•u)=r•D k u:=(D k).toContinuousLinearMap.map_smul_of_tower r u;simp only[hv,map_smul A.act,map_smul B.act,map_one A.act,map_one B.act,smul_apply,one_apply_eq_self,hh,sub_self];exact tendsto_const_nhds
 ·rw[map_add];exact ha.add hb
 ·rw[pow_succ,<-mul_assoc,map_mul];have he:Polynomial.toContinuousMapOnAlgHom X Polynomial.X=n1:=by
   rw[Polynomial.toContinuousMapOnAlgHom_apply,Polynomial.toContinuousMapOn_X_eq_restrict_id]
   rfl
  rw[he];exact hn.mul ht
lemma vq(ht:A7 A B D n1)(f:CX):A7 A B D f:=by
 intro u;rw[Metric.tendsto_nhds];intro ε hε;let δ:=ε/(4*(‖u‖+1));have hd:0<δ:=by unfold δ;positivity
 obtain⟨p,hp⟩:=exists_polynomial_near_continuousMap 0 1 f δ hd;let g:=Polynomial.toContinuousMapOnAlgHom X p;have bk:‖f-g‖<=δ:=by rw[norm_sub_rev];exact hp.le
 have hu:δ*‖u‖<ε/4:=by
  have he:δ*(4*(‖u‖+1))=ε:=div_mul_cancel₀ _ (by positivity);linarith only[hd,he]
 have he:=(vo ht p u).eventually (Metric.ball_mem_nhds _ (by positivity:0<ε/2));filter_upwards [he]with k hk;rw[dist_zero_right];have h1:‖A.act (l5 k f) (D k u)-A.act (l5 k g) (D k u)‖<=δ*‖u‖:=by
  rw[<-sub_apply,<-map_sub,<-vk];exact(A.dM _ _).trans (mul_le_mul ((mh _ _).trans bk) (D k |>.norm_map u).le (norm_nonneg _) hd.le)
 have h2:‖D k (B.act f u)-D k (B.act g u)‖<=δ*‖u‖:=by
  rw[<-map_sub,LinearIsometry.norm_map,<-sub_apply,<-map_sub];exact(B.dM _ _).trans (mul_le_mul_of_nonneg_right bk (norm_nonneg _))
 have h3:‖A.act (l5 k g) (D k u)-D k (B.act g u)‖<ε/2:=by
  rw[dist_zero_right]at hk;exact hk
 have h4:=dist_triangle (A.act (l5 k f) (D k u)) (A.act (l5 k g) (D k u)) (D k (B.act g u));have h5:=dist_triangle (A.act (l5 k f) (D k u)) (D k (B.act g u)) (D k (B.act f u));simp only[dist_eq_norm]at h4 h5;rw[norm_sub_rev (D k (B.act f u))]at h2;linarith only[h1,h2,h3,h4,h5,hu]
end b5
def p4 (A:b5):Prop:=∀x u,A.T (A.T x)=u↔ ∃p:graph,J p=u∧ ∀g:graph,inner ℂ p g=inner ℂ x (J g)
def X4 (u v:L2):Prop:=∃a b:L2,(u,a,b)∈horizontalGraph∧ ∀q∈A5,inner ℂ a q.2.1+inner ℂ b q.2.2=inner ℂ v q.1
lemma p4.fl{A:b5}(h:p4 A)(u v:L2):A.p3 u v↔X4 u v:=by
 rw[b5.p3,h];constructor
 ·rintro⟨p,rfl,hp⟩;refine⟨(u8 p.val).2.1,(u8 p.val).2.2,p.property,λq hq=>?_⟩;let g:graph:=⟨WithLp.toLp 2 (q.1,WithLp.toLp 2 (q.2.1,q.2.2)),A5.le_topologicalClosure hq⟩;have he:=hp g;rw[inner_add_left]at he;change inner ℂ (J p) q.1+(inner ℂ (u8 p.val).2.1 q.2.1+inner ℂ (u8 p.val).2.2 q.2.2)=inner ℂ (J p) q.1+inner ℂ v q.1 at he;exact add_left_cancel he
 ·rintro⟨a,b,hg,hq⟩;let p:graph:=⟨WithLp.toLp 2 (u,WithLp.toLp 2 (a,b)),hg⟩;refine⟨p,rfl,λg=>?_⟩;have hh:closure (A5:Set T5)⊆{q | inner ℂ a q.2.1+inner ℂ b q.2.2=inner ℂ v q.1}:=closure_minimal (λq bf=>hq q bf) (isClosed_eq (by fun_prop) (by fun_prop));have he:inner ℂ a (u8 g.val).2.1+inner ℂ b (u8 g.val).2.2=inner ℂ v (J g):=hh (show u8 g.val∈horizontalGraph from g.property);rw[inner_add_left];exact congrArg (inner ℂ u (J g)+ ·) he
abbrev Vec:=Engel->Engel
def field (V:Vec) (f:Engel->ℂ) (x:Engel):=fderiv ℝ f x (V x)
lemma p8{V:Vec}(hv:ContDiff ℝ ∞ V) {f:Engel->ℂ}(hf:ContDiff ℝ ∞ f):ContDiff ℝ ∞ (field V f):=(hf.fderiv_right (by simp)).clm_apply hv
lemma u9(V:Vec){f:Engel->ℂ}(hc:HasCompactSupport f):HasCompactSupport (field V f):=by
 apply(hc.fderiv ℝ).mono';intro x h;apply subset_closure;exact λh'=>h (by simp[field,h'])
def T6 (V:Vec):Prop:=ContDiff ℝ ∞ V∧ ∀f g:Engel->ℂ,ContDiff ℝ ∞ f->HasCompactSupport f->ContDiff ℝ ∞ g->HasCompactSupport g→(∫x,inner ℝ (f x) (field V g x))=-(∫x,inner ℝ (field V f x) (g x))
lemma fm(v:Engel):T6 (λ_=>v):=by
 refine⟨contDiff_const,λf g hf hc hg hk=>?_⟩;have bd:MemLp f 2 volume:=hf.continuous.memLp_of_hasCompactSupport hc;have F9:MemLp g 2 volume:=hg.continuous.memLp_of_hasCompactSupport hk;have s7:=x4 hf hc (v:=λ_=>v) continuous_const;have N9:=x4 hg hk (v:=λ_=>v) continuous_const;exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable (B:=(innerSL ℝ:ℂ→L[ℝ] ℂ→L[ℝ] ℝ)) (f:=f) (g:=g) (v:=v) (E2 s7 F9) (E2 bd N9) (E2 bd F9) (λx _=>hf.differentiable (by simp) x) (λx _=>hg.differentiable (by simp) x)
lemma T6.add{V W:Vec}(hv:T6 V)(hw:T6 W):T6 (V+W):=by
 refine⟨hv.1.add hw.1,λf g hf hc hg hk=>?_⟩;have hm (D:Vec) (hd:ContDiff ℝ ∞ D):Integrable (λx=>inner ℝ (f x) (field D g x)) volume:=E2 (hf.continuous.memLp_of_hasCompactSupport hc) (x4 hg hk hd.continuous);have hn (D:Vec) (hd:ContDiff ℝ ∞ D):Integrable (λx=>inner ℝ (field D f x) (g x)) volume:=E2 (x4 hf hc hd.continuous) (hg.continuous.memLp_of_hasCompactSupport hk);have he (k:Engel->ℂ) (x:Engel):field (V+W) k x=field V k x+field W k x:=map_add (fderiv ℝ k x) _ _;simp only[he,inner_add_right,inner_add_left];rw[integral_add (hm V hv.1) (hm W hw.1),integral_add (hn V hv.1) (hn W hw.1),hv.2 f g hf hc hg hk,hw.2 f g hf hc hg hk,neg_add]
lemma mi(v:Engel){a:Engel->ℝ}(ha:ContDiff ℝ ∞ a) (hk:∀x:Engel,∀t:ℝ,a (x+t•v)=a x):T6 (a•λ_=>v):=by
 refine⟨ha.smul contDiff_const,λf g hf hc hg hl=>?_⟩;have hd (x:Engel):fderiv ℝ (a•f) x v=a x•fderiv ℝ f x v:=by
  have h1:=((ha.smul hf).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v;have h2:=(hf.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v;apply h1.unique;unfold HasLineDerivAt at*
  simp only[Pi.smul_apply',hk];exact h2.const_smul (a x)
 have he:=(fm v).2 (a•f) g (ha.smul hf) hc.smul_left hg hl;simpa only[field,Pi.smul_apply',hd,map_smul,real_inner_smul_left,real_inner_smul_right]using he
def vx:Vec:=λ_=>Pi.single (0:Fin 4) 1
def vy:Vec:=λx=>Pi.single (1:Fin 4) 1+x 0•Pi.single (2:Fin 4) 1+((x 0)^2/2)•Pi.single (3:Fin 4) 1
lemma x5:T6 vx:=fm _
lemma A8:T6 vy:=((fm (Pi.single (1:Fin 4) 1)).add (mi (Pi.single (2:Fin 4) 1) (a:=λx=>x 0) (by fun_prop) (by intro x t;simp))).add (mi (Pi.single (3:Fin 4) 1) (a:=λx=>(x 0)^2/2) (by fun_prop) (by intro x t;simp))
def s3 (f:Engel->ℂ) (x:Engel):=-(horizontalX (horizontalX f) x+horizontalY (horizontalY f) x)
lemma dN{f:Engel->ℂ}(hf:ContDiff ℝ ∞ f)(hc:HasCompactSupport f) {a b v:L2}(ha:(a:Engel->ℂ)=ᵐ[volume] horizontalX f) (hb:(b:Engel->ℂ)=ᵐ[volume] horizontalY f) (hv:(v:Engel->ℂ)=ᵐ[volume] s3 f) (q:T5)(hq:q∈A5):inner ℝ a q.2.1+inner ℝ b q.2.2=inner ℝ v q.1:=by
 obtain⟨g,hg,hk,hu,hm,hn⟩:=hq;have mj:=p8 x5.1 hf;have ml:=p8 A8.1 hf;have mm:=u9 vx hc;have mn:=u9 vy hc;have F9:MemLp g 2 volume:=hg.continuous.memLp_of_hasCompactSupport hk;have h1:=E2 (x4 mj mm x5.1.continuous) F9;have h2:=E2 (x4 ml mn A8.1.continuous) F9;have he:inner ℝ a q.2.1=-(∫x,inner ℝ (field vx (field vx f) x) (g x)):=by
  rw[<-x5.2 (field vx f) g mj mm hg hk,MeasureTheory.L2.inner_def];apply integral_congr_ae;filter_upwards [ha,hm]with x hx hy;rw[hx,hy]
  rfl
 have fo:inner ℝ b q.2.2=-(∫x,inner ℝ (field vy (field vy f) x) (g x)):=by
  rw[<-A8.2 (field vy f) g ml mn hg hk,MeasureTheory.L2.inner_def];apply integral_congr_ae;filter_upwards [hb,hn]with x hx hy;rw[hx,hy]
  rfl
 rw[he,fo,<-neg_add,MeasureTheory.L2.inner_def];change-((∫x,inner ℝ (fderiv ℝ (field vx f) x (vx x)) (g x))+(∫x,inner ℝ (fderiv ℝ (field vy f) x (vy x)) (g x)))=_;rw[<-integral_add h1 h2,<-integral_neg];apply integral_congr_ae;filter_upwards [hv,hu]with x hx hy;rw[hx,hy,s3,inner_neg_left,inner_add_left]
 rfl
lemma vr{f:Engel->ℂ}(hf:ContDiff ℝ ∞ f)(hc:HasCompactSupport f) {u v:L2}(hu:(u:Engel->ℂ)=ᵐ[volume] f) (hv:(v:Engel->ℂ)=ᵐ[volume] s3 f):X4 u v:=by
 have hx:MemLp (horizontalX f) 2 volume:=x4 hf hc continuous_const;have hy:MemLp (horizontalY f) 2 volume:=x4 hf hc (by fun_prop);let a:=hx.toLp _;let b:=hy.toLp _;have hp:(u,a,b)∈A5:=⟨f,hf,hc,hu,hx.coeFn_toLp,hy.coeFn_toLp⟩;refine⟨a,b,A5.le_topologicalClosure hp,λq hq=>?_⟩;have hr:=dN hf hc hx.coeFn_toLp hy.coeFn_toLp hv q hq;have hi:=dN hf hc hx.coeFn_toLp hy.coeFn_toLp hv (Complex.I•q) (A5.smul_mem _ hq);simp only[b5.bh,Prod.smul_fst,Prod.smul_snd,inner_smul_right,Complex.I_mul_re]at hr hi;exact Complex.ext hr (by rw[Complex.add_im];linarith only[hi])
theorem p4.mo{A:b5}(h:p4 A){f:Engel->ℂ} (hf:ContDiff ℝ ∞ f)(hc:HasCompactSupport f) {u v:L2}(hu:(u:Engel->ℂ)=ᵐ[volume] f) (hv:(v:Engel->ℂ)=ᵐ[volume] s3 f):A.p3 u v:=(h.fl u v).mpr (vr hf hc hu hv)
namespace k2
abbrev y9:=Lp L2 2 (volume:Measure Engel)
def T7 (K:y9) (u:L2):L2:=((Lp.memLp K).inner_const (𝕜:=ℂ) u).toLp _
lemma X5(K:y9)(u:L2):(T7 K u:Engel->ℂ)=ᵐ[volume] (λx=>inner ℂ (K x) u):=((Lp.memLp K).inner_const (𝕜:=ℂ) u).coeFn_toLp
def op (K:y9):v5:=LinearMap.mkContinuous ({
   toFun:=T7 K
   map_add':=by
    intro u v;apply Lp.ext;filter_upwards [X5 K (u+v),Lp.coeFn_add (T7 K u) (T7 K v),X5 K u,X5 K v]with x h h' hu hv;rw[h,h',Pi.add_apply,hu,hv,inner_add_right]
   map_smul':=by
    intro a u;change T7 K (a•u)=a•T7 K u;apply Lp.ext;filter_upwards [X5 K (a•u),Lp.coeFn_smul a (T7 K u),X5 K u]with x h h' hu;rw[h,h',Pi.smul_apply,hu,inner_smul_right,smul_eq_mul]}:L2→ₗ[ℂ] L2)
  ‖K‖ (λu=>by
   change ‖T7 K u‖<=‖K‖*‖u‖;rw[mul_comm];apply Lp.norm_le_mul_norm_of_ae_le_mul;filter_upwards [X5 K u]with x hx;rw[hx,mul_comm];exact norm_inner_le_norm _ _)
lemma P0(K:y9)(u:L2):(op K u:Engel->ℂ)=ᵐ[volume] (λx=>inner ℂ (K x) u):=X5 K u
lemma mq(K:y9):‖(op K).restrictScalars ℝ‖<=1*‖K‖:=by
 rw[one_mul];apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _);intro u;change ‖op K u‖<=‖K‖*‖u‖;rw[mul_comm];apply Lp.norm_le_mul_norm_of_ae_le_mul;filter_upwards [P0 K u]with x hx;rw[hx,mul_comm];exact norm_inner_le_norm _ _
set_option maxHeartbeats 1000000 in
def mr:y9→L[ℝ] (L2→L[ℝ] L2):=LinearMap.mkContinuous ({
   toFun:=λK=>(op K).restrictScalars ℝ
   map_add':=by
    intro K L;apply ContinuousLinearMap.ext;intro u;change op (K+L) u=op K u+op L u;apply Lp.ext;filter_upwards [P0 (K+L) u,Lp.coeFn_add K L,Lp.coeFn_add (op K u) (op L u),P0 K u,P0 L u]with x h h' he hu hv;rw[h,h',he,Pi.add_apply,Pi.add_apply,hu,hv,inner_add_left]
   map_smul':=by
    intro a K;apply ContinuousLinearMap.ext;intro u;change op (a•K) u=a•op K u;apply Lp.ext;filter_upwards [P0 (a•K) u,Lp.coeFn_smul a K,Lp.coeFn_smul a (op K u),P0 K u]with x h h' he hu;rw[h,h',he,Pi.smul_apply,Pi.smul_apply,hu];exact inner_smul_left_eq_smul _ _ _}:y9→ₗ[ℝ] (L2→L[ℝ] L2))
  1 mq
lemma ms{K:y9}{f:Engel->L2} (h:(K:Engel->L2)=ᵐ[volume] f)(hf:ContDiff ℝ ∞ f)(hc:HasCompactSupport f) (u:L2):ContDiff ℝ ∞ (λx=>inner ℂ (f x) u)∧HasCompactSupport (λx=>inner ℂ (f x) u)∧(op K u:Engel->ℂ)=ᵐ[volume] λx=>inner ℂ (f x) u:=by
 refine⟨hf.inner ℂ contDiff_const,?_,(P0 K u).trans ?_⟩
 ·apply hc.mono';intro x hx;apply subset_closure;exact λhz=>hx (by simp[hz])
 ·filter_upwards [h]with x hx;rw[hx]
lemma vs{A:b5}(hg:p4 A) {K:y9}{f:Engel->L2}(h:(K:Engel->L2)=ᵐ[volume] f) (hf:ContDiff ℝ ∞ f)(hc:HasCompactSupport f)(u:L2):∃v,A.p3 (op K u) v∧(v:Engel->ℂ)=ᵐ[volume] s3 (λx=>inner ℂ (f x) u):=by
 obtain⟨hs,ht,hu⟩:=ms h hf hc u;have h1:=x4 (p8 x5.1 hs) (u9 vx ht) x5.1.continuous;have h2:=x4 (p8 A8.1 hs) (u9 vy ht) A8.1.continuous;have hv:MemLp (s3 (λx=>inner ℂ (f x) u)) 2 volume:=(h1.add h2).neg;exact⟨hv.toLp _,hg.mo hs ht hu hv.coeFn_toLp,hv.coeFn_toLp⟩
lemma G1(v:L2):‖v‖^2=∫x,‖v x‖^2:=by
 rw[<-real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def];simp only[real_inner_self_eq_norm_sq]
def fp (k:ℕ) (f:Engel->L2) (G D:y9) (u:L2) (x:Engel):ℂ:=inner ℂ (D x) u+(Complex.I/((4^k:ℝ):ℂ))*(inner ℂ (G x) u-s3 (λy=>inner ℂ (f y) u) x)
lemma commute{A:b5}(hg:p4 A){K G D:y9}{f:Engel->L2} (h:(K:Engel->L2)=ᵐ[volume] f) (hf:ContDiff ℝ ∞ f)(hc:HasCompactSupport f) (hy:∀ᵐ x ∂volume,X4 (f x) (G x)) (k:ℕ){M:ℝ}(hM:0<=M) (hr:∀u:L2,(∫x,‖fp k f G D u x‖^2)<=(M*‖u‖)^2) (a b:L2)(hab:A.p3 a b):∃d,A.p3 (op K a) d∧‖op D a+(Complex.I/((4^k:ℝ):ℂ))•(op K b-d)‖<=M*‖a‖:=by
 obtain⟨d,hd,he⟩:=vs hg h hf hc a;refine⟨d,hd,?_⟩;let c:=Complex.I/((4^k:ℝ):ℂ);rw[<-sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)),G1];refine le_trans (le_of_eq (integral_congr_ae ?_)) (hr a);filter_upwards [Lp.coeFn_add (op D a) (c•(op K b-d)),Lp.coeFn_smul c (op K b-d),Lp.coeFn_sub (op K b) d,P0 D a,P0 K b,h,hy,he]with x h1 h2 h3 h4 h5 h6 h7 h8;change ‖(op D a+c•(op K b-d):L2) x‖^2=_;rw[h1,Pi.add_apply,h4,h2,Pi.smul_apply,h3,Pi.sub_apply,h5,h6,h8,b5.fa ((hg.fl _ _).mpr h7) hab]
 rfl
set_option maxHeartbeats 800000 in
lemma vt{A:b5}(hg:p4 A) {K D G:ℕ->ℝ->y9}{f:ℕ->ℝ->Engel->L2} {M:ℝ}(hM:0<=M) (hp:∀ᶠ k in atTop,∀t∈Icc (0:ℝ) 1,HasDerivAt (K k) (D k t) t∧(K k t:Engel->L2)=ᵐ[volume] f k t∧ContDiff ℝ ∞ (f k t)∧HasCompactSupport (f k t)∧(∀ᵐ x ∂volume,X4 (f k t x) (G k t x))∧ ∀u:L2,(∫x,‖fp k (f k t) (G k t) (D k t) u x‖^2)<=(M/(4:ℝ)^k*‖u‖)^2):A.t8 (λk t=>op (K k t)):=by
 refine⟨M,λk t=>op (D k t),hM,?_⟩;filter_upwards [hp]with k hk;refine⟨λt ht=>mr.hasFDerivAt.comp_hasDerivAt t (hk t ht).1,?_⟩;intro t ht;obtain⟨_,he,hf,hc,hy,hr⟩:=hk t ht;exact commute hg he hf hc hy k (by positivity) hr
end k2
namespace k2
lemma vu(K:Engel->ℝ)(hn:∀y,0<=K y)(hi:Integrable K volume) {M:ℝ}(hM:0<M)(hm:(∫y,K y)<=M)(u:L2)(v:ℂ) (hv:‖v‖<=∫y,K y*‖u y‖) (h2:Integrable (λy=>K y*‖u y‖^2) volume):‖v‖^2<=M*(∫y,K y*‖u y‖^2):=by
 by_cases h1:Integrable (λy=>K y*‖u y‖) volume
 ·have hh:(∫y,(2*M*‖v‖)*(K y*‖u y‖))<=∫y,(M^2*(K y*‖u y‖^2)+‖v‖^2*K y):=by
   refine integral_mono (h1.const_mul _) ((h2.const_mul _).add (hi.const_mul _)) λy=>?_;change(2*M*‖v‖)*(K y*‖u y‖)<=M^2*(K y*‖u y‖^2)+‖v‖^2*K y;nlinarith only[mul_nonneg (hn y) (sq_nonneg (M*‖u y‖-‖v‖))]
  rw[integral_const_mul,integral_add (h2.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul]at hh;apply le_of_mul_le_mul_left _ hM;linarith only[hh,mul_le_mul_of_nonneg_left hv (show 0<=2*M*‖v‖ by positivity),mul_le_mul_of_nonneg_left hm (sq_nonneg ‖v‖)]
 ·rw[integral_undef h1]at hv;rw[le_antisymm hv (norm_nonneg _),zero_pow (by norm_num:(2:ℕ)≠0)];exact mul_nonneg hM.le (integral_nonneg λy=>mul_nonneg (hn y) (sq_nonneg _))
structure dO (K:Engel->Engel->ℝ) (M:ℝ):Prop where
 measurable:Measurable (Function.uncurry K)
 nonneg:∀x y,0<=K x y
 row:∀x,Integrable (K x) volume
 col:∀y,Integrable (λx=>K x y) volume
 vv:∀x,(∫y,K x y)<=M
 vw:∀y,(∫x,K x y)<=M
lemma mv{K:Engel->Engel->ℝ}{M:ℝ}(hM:0<M) (h:dO K M)(u:L2)(v:Engel->ℂ) (hv:∀ᵐ x ∂volume,‖v x‖<=∫y,K x y*‖u y‖):(∫x,‖v x‖^2)<=(M*‖u‖)^2:=by
 let G:=λ(x y:Engel)=>K x y*‖u y‖^2
 have hG:Measurable (Function.uncurry G):=h.measurable.mul ((((Lp.stronglyMeasurable u).measurable.comp measurable_snd).norm).pow_const 2);have hg (x y:Engel):0<=G x y:=mul_nonneg (h.nonneg x y) (sq_nonneg _);have hu:=(memLp_two_iff_integrable_sq_norm (Lp.memLp u).1).mp (Lp.memLp u);have mw (y:Engel):(∫x,G x y)<=M*‖u y‖^2:=by
  unfold G;rw[integral_mul_const];exact mul_le_mul_of_nonneg_right (h.vw _) (sq_nonneg _)
 have hi:Integrable (Function.uncurry G) (volume.prod volume):=by
  apply(integrable_prod_iff' hG.aestronglyMeasurable).mpr;refine⟨ae_of_all _ λy=>(h.col y).mul_const (‖u y‖^2),?_⟩;refine(hu.const_mul M).mono' hG.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable ?_;filter_upwards with y;change ‖∫x,‖G x y‖‖<=M*‖u y‖^2;simp_rw[Real.norm_of_nonneg (hg _ _)];rw[Real.norm_of_nonneg (integral_nonneg λx=>hg x y)];exact mw y
 by_cases dG:Integrable (λx=>‖v x‖^2) volume
 ·have e5:(∫x,‖v x‖^2)<=∫x,M*(∫y,G x y):=by
   apply integral_mono_ae dG (hi.integral_prod_left.const_mul M);filter_upwards [hv,hi.prod_right_ae]with x hx bl;exact vu _ (h.nonneg x) (h.row x) hM (h.vv x) u (v x) hx bl
  rw[integral_const_mul,integral_integral_swap hi]at e5;refine e5.trans ?_;rw[mul_pow,sq M,mul_assoc];apply mul_le_mul_of_nonneg_left _ hM.le;rw[G1,<-integral_const_mul];exact integral_mono hi.integral_prod_right (hu.const_mul M) mw
 ·rw[integral_undef dG];exact sq_nonneg _
end k2
namespace k2
def z1 (Z:Engel->ℝ) (L:ℝ) (x y:Engel):ℝ:=L^3*Z (L•(x-y))
lemma mx{Z:Engel->ℝ}(hZ:Continuous Z) (hn:∀z,0<=Z z)(hi:Integrable Z volume){L:ℝ}(hL:0<L):dO (z1 Z L) ((∫z,Z z)/L):=by
 let f:=λx:Engel=>L^3*Z (L•x)
 have hf:Integrable f volume:=(hi.comp_smul hL.ne').const_mul _;have v8:(∫x,f x)=(∫z,Z z)/L:=by
  unfold f;rw[integral_const_mul,Measure.integral_comp_smul_of_nonneg volume Z L (hR:=hL.le),smul_eq_mul,show Module.finrank ℝ Engel=4 by simp[Engel]];field_simp
 constructor
 ·exact(show Continuous (Function.uncurry (z1 Z L)) by
   unfold Function.uncurry z1;fun_prop).measurable
 ·intro x y;exact mul_nonneg (by positivity) (hn _)
 ·intro x;exact memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving (volume.measurePreserving_sub_left x))
 ·intro y;change Integrable (λx=>f (x-y)) volume;simp only[sub_eq_add_neg];exact memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving (measurePreserving_add_right volume (-y)))
 ·intro x;change(∫y,f (x-y))<=_;rw[integral_sub_left_eq_self f volume x,v8]
 ·intro y;change(∫x,f (x-y))<=_;simp only[sub_eq_add_neg];rw[integral_add_right_eq_self f,v8]
end k2
namespace k2
lemma vz{A:b5}(hg:p4 A) {K D G:ℕ->ℝ->y9}{f:ℕ->ℝ->Engel->L2} {M:ℝ}(hM:0<M) (hp:∀ᶠ k in atTop,∀t∈Icc (0:ℝ) 1,HasDerivAt (K k) (D k t) t∧(K k t:Engel->L2)=ᵐ[volume] f k t∧ContDiff ℝ ∞ (f k t)∧HasCompactSupport (f k t)∧(∀ᵐ x ∂volume,X4 (f k t x) (G k t x))∧ ∃Z:Engel->Engel->ℝ,dO Z (M/(4:ℝ)^k)∧ ∀u:L2,∀ᵐ x ∂volume,‖fp k (f k t) (G k t) (D k t) u x‖<=∫y,Z x y*‖u y‖):A.t8 (λk t=>op (K k t)):=by
 refine vt (D:=D) (G:=G) (f:=f) hg hM.le ?_;filter_upwards [hp]with k hk;intro t ht;obtain⟨hd,he,hf,hc,hy,Z,hZ,hr⟩:=hk t ht;exact⟨hd,he,hf,hc,hy,λu=>mv (by positivity) hZ u _ (hr u)⟩
end k2
namespace b5
def P1 (k:ℕ) (u:L2) (x:Engel):=((4:ℝ)^k)^2•u ((4:ℝ)^k•x)
lemma my(k:ℕ)(u:L2)(x:Engel):‖P1 k u x‖^2=((4:ℝ)^k)^4*‖u ((4:ℝ)^k•x)‖^2:=by
 rw[P1,norm_smul,Real.norm_of_nonneg (sq_nonneg _),mul_pow,<-pow_mul]
lemma mz(k:ℕ)(u:L2):MemLp (P1 k u) 2 volume:=by
 have hu:=(memLp_two_iff_integrable_sq_norm (Lp.memLp u).1).mp (Lp.memLp u);have hm:Measurable (P1 k u):=((Lp.stronglyMeasurable u).measurable.comp (measurable_const_smul ((4:ℝ)^k))).const_smul (((4:ℝ)^k)^2);apply(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr;simp_rw[my];exact(hu.comp_smul (by positivity:(4:ℝ)^k≠0)).const_mul _
def G2 (k:ℕ) (u:L2):=(mz k u).toLp _
lemma P2(k:ℕ)(u:L2):(G2 k u:Engel->ℂ)=ᵐ[volume] P1 k u:=(mz k u).coeFn_toLp
lemma wA(k:ℕ)(u:L2):‖G2 k u‖=‖u‖:=by
 rw[<-sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),k2.G1,k2.G1];have hh:(∫x,‖G2 k u x‖^2)=∫x,((4:ℝ)^k)^4*‖u ((4:ℝ)^k•x)‖^2:=by
  apply integral_congr_ae;filter_upwards [P2 k u]with x hx;rw[hx,my]
 rw[hh,integral_const_mul,Measure.integral_comp_smul_of_nonneg volume (λx=>‖u x‖^2) ((4:ℝ)^k) (hR:=by positivity),smul_eq_mul,show Module.finrank ℝ Engel=4 by simp[Engel]];field_simp
def j1 (k:ℕ):L2→ₗᵢ[ℂ] L2 where
 toFun:=G2 k
 norm_map':=wA k
 map_add':=by
  intro u v;have h:=Measure.quasiMeasurePreserving_smul (volume:Measure Engel) (by positivity:(4:ℝ)^k≠0);apply Lp.ext;filter_upwards [P2 k (u+v),P2 k u,P2 k v,Lp.coeFn_add (G2 k u) (G2 k v),h.ae (Lp.coeFn_add u v)]with x hx hu hv he ht;simp only[hx,he,Pi.add_apply,hu,hv,P1,ht,smul_add]
 map_smul':=by
  intro c u;change G2 k (c•u)=c•G2 k u;have h:=Measure.quasiMeasurePreserving_smul (volume:Measure Engel) (by positivity:(4:ℝ)^k≠0);apply Lp.ext;filter_upwards [P2 k (c•u),P2 k u,Lp.coeFn_smul c (G2 k u),h.ae (Lp.coeFn_smul c u)]with x hx hu he ht;simp only[hx,he,Pi.smul_apply,hu,P1,ht];rw[smul_comm]
lemma nA(k j:ℕ)(x:Engel):(4:ℝ)^k•x∈l9 j↔x∈l9 (k+j):=by
 have hk:0<(4:ℝ)^k:=by positivity
 simp only[l9,Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg hk.le,x3,add_zero,pow_add,mul_inv];rw[<-le_div_iff₀' hk];ring_nf
lemma wB(k j:ℕ):j1 k (f5 j)=base k•f5 (k+j):=by
 have h (m:ℕ):(f5 m:Engel->ℂ)=ᵐ[volume] (l9 m).indicator (λ_=>(((volume.real (l9 m))⁻¹:ℝ):ℂ)):=indicatorConstLp_coeFn (hs:=show MeasurableSet (l9 m) from measurableSet_closedBall) (hμs:=(W6 m).ne);have hq:=Measure.quasiMeasurePreserving_smul (volume:Measure Engel) (by positivity:(4:ℝ)^k≠0);apply Lp.ext;filter_upwards [P2 k (f5 j),Lp.coeFn_smul (base k) (f5 (k+j)),hq.ae (h j),h (k+j)]with x hx he hu hv;change G2 k (f5 j) x=_;rw[hx,he,Pi.smul_apply,hv,P1,hu];by_cases h':x∈l9 (k+j)
 ·rw[indicator_of_mem h',indicator_of_mem ((nA k j x).mpr h'),mZ,base,Complex.real_smul,Complex.real_smul];push_cast;field_simp
 ·rw[indicator_of_notMem h',indicator_of_notMem (mt (nA k j x).mp h'),smul_zero,smul_zero]
end b5
namespace b5
def p9:CX where
 toFun x:=k6 ((max x.val (1/4))⁻¹-1)
 continuous_toFun:=(show ContDiff ℝ ∞ k6 from k6.contDiff).continuous.comp (((continuous_subtype_val.max continuous_const).inv₀ (λx:X=>(lt_of_lt_of_le (by norm_num:(0:ℝ)<1/4) (le_max_right x.val _)).ne')).sub continuous_const)
lemma wC(k:ℕ)(x:X):(max (l6 k x) (1/4))⁻¹-1=A6 (4^k) x:=by
 let L:=(4:ℝ)^k;have hL:0<L:=by unfold L;positivity
 have hs:L^2*v7 k x=L^2*x.val^2+1-x.val^2:=by
  rw[dK,show base k=L⁻¹^2 from rfl];field_simp;ring
 have he:(1:ℝ)/4<=l6 k x↔(3*L^2+1)⁻¹<=x.val^2:=by
  change(1:ℝ)/4<=x.val^2/v7 k x↔_;rw[le_div_iff₀ (aS k x),<-mul_le_mul_iff_right₀ (sq_pos_of_pos hL),inv_le_iff_one_le_mul₀ (by positivity:0<3*L^2+1)];constructor<;>intro h<;>linarith only[h,hs]
 change(max (l6 k x) (1/4))⁻¹-1=((max (x.val^2) (3*L^2+1)⁻¹)⁻¹-1)/L^2;by_cases h:1/4<=l6 k x
 ·have hx:0<x.val^2:=lt_of_lt_of_le (by positivity) (he.mp h);rw[max_eq_left h,max_eq_left (he.mp h)];change(x.val^2/v7 k x)⁻¹-1=_;rw[inv_div,eq_div_iff (pow_ne_zero 2 hL.ne')];have E1:x.val≠0:=by exact ne_of_apply_ne (λa:ℝ=>a^2) (by simpa using hx.ne')
  field_simp;linarith only[hs]
 ·rw[max_eq_right (not_le.mp h).le,max_eq_right (not_le.mp (mt he.mpr h)).le,inv_inv,add_sub_cancel_right,mul_div_cancel_right₀ _ (pow_ne_zero _ hL.ne')];norm_num
lemma nB(A:b5)(j k:ℕ):A.e6 j k 0=A.act (l5 k p9) (j1 k (f5 j)):=by
 have hr:m6 (s8 (4^k) 0)=base k•l5 k p9:=by
  refine ContinuousMap.ext λx=>?_;let L:=(4:ℝ)^k;change((L:ℂ)⁻¹^2*v4 (A6 L x)*u3 (0*L) (A6 L x)).re=base k*k6 ((max (l6 k x) (1/4))⁻¹-1);rw[wC];simp only[u3,zero_mul,Complex.ofReal_zero,Complex.exp_zero,mul_one,v4,<-Complex.ofReal_inv,<-Complex.ofReal_pow,<-Complex.ofReal_mul,Complex.ofReal_re]
  rfl
 have hi:m2 (s8 (4^k) 0)=0:=by
  refine ContinuousMap.ext λx=>?_;simp only[m2,s8,ContinuousMap.coe_mk,u3,zero_mul,Complex.ofReal_zero,Complex.exp_zero,mul_one,v4,<-Complex.ofReal_inv,<-Complex.ofReal_pow,<-Complex.ofReal_mul,Complex.ofReal_im,ContinuousMap.zero_apply]
 rw[e6,y8,d2,hr,hi,map_zero,smul_zero,add_zero,map_smul A.act,smul_apply,wB];exact((A.act (l5 k p9)).map_smul_of_tower (base k) (f5 (k+j))).symm
lemma wD{A B:b5}(h:A7 A B j1 n1)(j:ℕ):Tendsto (λk=>A.e6 j k 0-j1 k (B.act p9 (f5 j))) atTop (𝓝 0):=by
 simp_rw[nB];exact vq h p9 (f5 j)
end b5
namespace b5
variable (A B:b5)
def fq (u:L2):Prop:=∃v:ℕ->L2,(∀k,A.p3 (j1 k (B.T u)) (v k))∧Tendsto (λk=>j1 k u-(j1 k (B.T u)+base k•v k)) atTop (𝓝 0)
lemma wE{u:L2}(h:A.fq B u):Tendsto (λk=>A.n5 k (j1 k u)-j1 k (B.T u)) atTop (𝓝 0):=by
 obtain⟨v,hv,he⟩:=h;rw[tendsto_zero_iff_norm_tendsto_zero]at he ⊢;exact squeeze_zero (λ_=>norm_nonneg _) (λk=>A.vj k (hv k) _) he
lemma wF(hd:Dense {u | A.fq B u}):
 A7 A B j1 n1:=by
 intro u;have hL (k:ℕ):l5 k n1=l6 k:=ContinuousMap.ext λx=>rfl
 simp_rw[hL,B.N5];change Tendsto (λk=>A.n5 k (j1 k u)-j1 k (B.T u)) atTop (𝓝 0);refine Metric.tendsto_nhds.mpr λε hε=>?_;obtain⟨v,hv,hu⟩:=Metric.mem_closure_iff.mp (hd u) (ε/4) (by positivity);rw[dist_eq_norm]at hu;have he:=(A.wE B hv).eventually (Metric.ball_mem_nhds _ (by positivity:0<ε/2));filter_upwards [he]with k hk;rw[dist_zero_right]at hk ⊢
 have h1:‖A.n5 k (j1 k u)-A.n5 k (j1 k v)‖<=‖u-v‖:=by
  rw[<-map_sub,<-map_sub];exact(A.fj k _).trans_eq ((j1 k).norm_map _)
 have h2:‖j1 k (B.T v)-j1 k (B.T u)‖<=‖u-v‖:=by
  rw[norm_sub_rev,<-map_sub,LinearIsometry.norm_map,<-map_sub];simpa only[one_mul]using B.T.le_of_opNorm_le B.bound (u-v)
 have h4:=dist_triangle (A.n5 k (j1 k u)) (A.n5 k (j1 k v)) (j1 k (B.T v));have h5:=dist_triangle (A.n5 k (j1 k u)) (j1 k (B.T v)) (j1 k (B.T u));simp only[dist_eq_norm]at h4 h5;linarith only[h1,h2,h4,h5,hu,hk]
end b5
namespace b5
def G3 (r:ℝ):Vec:=λx=>
 Pi.single (1:Fin 4) 1+(r*x 0)•Pi.single (2:Fin 4) 1+((r*x 0)^2/2)•Pi.single (3:Fin 4) 1
def n6 (f:Engel->ℂ) (r:ℝ) (x:Engel):=-(field vx (field vx f) x+field (G3 r) (field (G3 r) f) x)
def v0 (L a:ℝ) (f:Engel->ℂ) (x:Engel):=a•f (L•x)
lemma dP(V W:Vec)(L a:ℝ){f:Engel->ℂ} (h:∀x,W (L•x)=V x)(hf:ContDiff ℝ ∞ f):field V (v0 L a f)=v0 L (a*L) (field W f):=by
 funext x;have he:HasFDerivAt (v0 L a f) (a•(fderiv ℝ f (L•x)).comp (L•ContinuousLinearMap.id ℝ Engel)) x:=(((hf.differentiable (by simp) (L•x)).hasFDerivAt).comp x ((hasFDerivAt_id x).const_smul L)).const_smul a;rw[field,he.fderiv];simp[v0,field,h,mul_smul]
lemma wG(r:ℝ):ContDiff ℝ ∞ (G3 r):=by
 unfold G3;fun_prop
lemma wH{L:ℝ}(hL:0<L){f:Engel->ℂ}(hf:ContDiff ℝ ∞ f):s3 (v0 L (L^2) f)=v0 L (L^4) (n6 f L⁻¹):=by
 have h:∀x,G3 L⁻¹ (L•x)=vy x:=by
  intro x;simp[G3,vy,Pi.smul_apply,inv_mul_cancel_left₀ hL.ne']
 funext x;change-(field vx (field vx (v0 L (L^2) f)) x+field vy (field vy (v0 L (L^2) f)) x)=_;rw[dP vx vx L _ (λ_=>rfl) hf,dP vx vx L _ (λ_=>rfl) (p8 x5.1 hf),dP vy _ L _ h hf,dP vy _ L _ h (p8 (wG _) hf),show L^2*L*L=L^4 by ring];simp only[v0,n6,smul_neg,smul_add]
lemma ft{f:Engel->ℂ}(hf:ContDiff ℝ ∞ f):ContDiff ℝ ∞ (λp:ℝ×Engel=>n6 f p.1 p.2):=by
 have h1:ContDiff ℝ ∞ (Function.uncurry (λp:ℝ×Engel=>field (G3 p.1) f)):=by
  apply((hf.fderiv_right (by simp:(∞:WithTop ℕ∞)+1<=(∞:WithTop ℕ∞))).comp (contDiff_snd (E:=ℝ×Engel))).clm_apply;unfold G3;fun_prop
 have h2:ContDiff ℝ ∞ (λp:ℝ×Engel=>G3 p.1 p.2):=by
  unfold G3;fun_prop
 exact(((p8 x5.1 (p8 x5.1 hf)).comp contDiff_snd).add ((h1.fderiv contDiff_snd (by simp)).clm_apply h2)).neg
lemma wI(V:Vec)(f:Engel->ℂ):tsupport (field V f)⊆tsupport f:=by
 refine closure_minimal ?_ (isClosed_tsupport _);intro x hx
 by_contra hn
 exact hx (by simp[field,fderiv_of_notMem_tsupport ℝ hn])
lemma nC(f:Engel->ℂ)(r:ℝ){x:Engel}(hx:x∉tsupport f):n6 f r x=0:=by
 have h (V:Vec):field V (field V f) x=0:=by
  have hh:x∉tsupport (field V f):=λhe=>hx (wI V f he)
  rw[field,fderiv_of_notMem_tsupport ℝ hh]
  rfl
 simp only[n6,h,zero_add,neg_zero]
lemma nD{f:Engel->ℂ}(hf:ContDiff ℝ ∞ f)(hc:HasCompactSupport f)(r:ℝ):MemLp (n6 f r) 2 volume:=by
 have h:Continuous (n6 f r):=(ft hf).continuous.comp (continuous_const.prodMk continuous_id);apply h.memLp_of_hasCompactSupport;apply hc.mono';intro x hx;exact by_contra λhn=>hx (nC f r hn)
lemma wJ{f:Engel->ℂ}(hf:ContDiff ℝ ∞ f)(hc:HasCompactSupport f) (w:ℝ->L2)(hw:∀r,(w r:Engel->ℂ)=ᵐ[volume] n6 f r):Tendsto (λk:ℕ=>w 0-w ((4:ℝ)^k)⁻¹) atTop (𝓝 0):=by
 let g (r:ℝ) (x:Engel):=‖n6 f 0 x-n6 f r x‖^2;have hg:Continuous g.uncurry:=by
  have ht:Continuous (λx:Engel=>n6 f 0 x):=(ft hf).continuous.comp (continuous_const.prodMk continuous_id);exact((ht.comp continuous_snd).sub (ft hf).continuous).norm.pow 2
 have hi:Continuous (λr=>∫x,g r x):=by
  rw[<-continuousOn_univ];apply continuousOn_integral_of_compact_support (f:=g) hc hg.continuousOn;intro p x _ hx;simp[g,nC f _ hx]
 have he (r:ℝ):‖w 0-w r‖^2=∫x,g r x:=by
  rw[k2.G1];apply integral_congr_ae;filter_upwards [Lp.coeFn_sub (w 0) (w r),hw 0,hw r]with x ha hb hd;simp only[ha,Pi.sub_apply,hb,hd,g]
 have ht:Tendsto (λk:ℕ=>((4:ℝ)^k)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num));have bl:=(hi.tendsto 0).comp ht;rw[tendsto_zero_iff_norm_tendsto_zero];simpa only[Function.comp_def,<-he,Real.sqrt_sq (norm_nonneg _),sub_self,norm_zero,zero_pow (by decide:(2:ℕ)≠0),Real.sqrt_zero]using bl.sqrt
lemma dR(k:ℕ){u:L2}{f:Engel->ℂ}(hu:(u:Engel->ℂ)=ᵐ[volume] f):(j1 k u:Engel->ℂ)=ᵐ[volume] v0 (4^k) ((4^k)^2) f:=by
 have h:=Measure.quasiMeasurePreserving_smul (volume:Measure Engel) (by positivity:(4:ℝ)^k≠0);apply(P2 k u).trans;filter_upwards [h.ae hu]with x hx;rw[P1,v0,hx]
set_option maxHeartbeats 800000 in
lemma wK{A:b5}(h:p4 A){f:Engel->ℂ} (hf:ContDiff ℝ ∞ f)(hc:HasCompactSupport f){u w:L2} (hu:(u:Engel->ℂ)=ᵐ[volume] f)(k:ℕ) (hw:(w:Engel->ℂ)=ᵐ[volume] n6 f ((4:ℝ)^k)⁻¹):A.p3 (j1 k u) ((base k)⁻¹•j1 k w):=by
 have hk:0<(4:ℝ)^k:=by positivity
 refine h.mo (f:=v0 (4^k) ((4^k)^2) f) ?_ ?_ (dR k hu) ?_
 ·exact(hf.comp (contDiff_id.const_smul ((4:ℝ)^k))).const_smul _
 ·apply(hc.comp_smul hk.ne').mono';intro x hx;apply subset_closure;intro ht;change f ((4:ℝ)^k•x)=0 at ht;exact hx (by rw[v0,ht,smul_zero])
 ·rw[wH hk hf];filter_upwards [Lp.coeFn_smul (base k)⁻¹ (j1 k w),dR k hw]with x hx he;rw[hx,Pi.smul_apply,he,v0,v0,smul_smul,show(base k)⁻¹*((4:ℝ)^k)^2=((4:ℝ)^k)^4 by
    rw[base,inv_pow,inv_inv];ring]
def bm (B:b5) (u:L2):Prop:=∃f:Engel->ℂ,ContDiff ℝ ∞ f∧HasCompactSupport f∧(B.T u:Engel->ℂ)=ᵐ[volume] f∧(u:Engel->ℂ)=ᵐ[volume] f+n6 f 0
lemma wL{A B:b5}(h:p4 A){u:L2}(hu:B.bm u):A.fq B u:=by
 obtain⟨f,hf,hc,he,hg⟩:=hu;let w:=λr=>(nD hf hc r).toLp _
 have hw (r:ℝ):(w r:Engel->ℂ)=ᵐ[volume] n6 f r:=(nD hf hc r).coeFn_toLp;have N7:u=B.T u+w 0:=Lp.ext (hg.trans ((Lp.coeFn_add (B.T u) (w 0)).trans (he.add (hw 0))).symm);refine⟨λk=>(base k)⁻¹•j1 k (w ((4:ℝ)^k)⁻¹),λk=>wK h hf hc he k (hw _),?_⟩;rw[tendsto_zero_iff_norm_tendsto_zero];have hl:=tendsto_zero_iff_norm_tendsto_zero.mp (wJ hf hc w hw);refine hl.congr (λk=>?_);rw[smul_inv_smul₀ (bj k).ne',<-map_add,<-map_sub,LinearIsometry.norm_map]
 conv_rhs=>arg 1;lhs;rw[N7]
 rw[add_sub_add_left_eq_sub]
theorem wM{A B:b5}(h:p4 A) (hd:Dense {u | B.bm u})(j:ℕ):Tendsto (λk=>A.e6 j k 0-j1 k (B.act p9 (f5 j))) atTop (𝓝 0):=wD (A.wF B (hd.mono (λ_ hu=>wL h hu))) j
end b5
namespace k2
lemma wN(L:Engel→L[ℝ] ℂ)(z:ℂ)(d:Fin 4->ℝ) (h:∀i,∃a:ℝ,‖L (Pi.single i 1)-(a:ℂ)*Complex.I*z‖<=d i) (y:Engel):∃a:ℝ,‖L y-(a:ℂ)*Complex.I*z‖<=(∑i,d i)*‖y‖:=by
 choose a ha using h;refine⟨∑i,y i*a i,?_⟩;have he:y=∑i,y i•(Pi.single i (1:ℝ):Engel):=by
  ext i;simp[Finset.sum_apply,Pi.single_apply]
 have ht:L y=∑i,(y i:ℂ)*L (Pi.single i 1):=by
  calc
   _=L (∑i,y i•(Pi.single i (1:ℝ):Engel)):=congrArg L he
   _=_:=by simp[map_sum,Complex.real_smul]
 rw[ht,Complex.ofReal_sum,Finset.sum_mul,Finset.sum_mul,<-Finset.sum_sub_distrib,Finset.sum_mul];apply(norm_sum_le _ _).trans;refine Finset.sum_le_sum λi _=>?_;rw[Complex.ofReal_mul,mul_assoc,mul_assoc,<-mul_sub,<-mul_assoc (a i:ℂ) Complex.I z,norm_mul,Complex.norm_real,mul_comm];exact mul_le_mul (ha i) (norm_le_pi_norm y i) (norm_nonneg _) ((norm_nonneg _).trans (ha i))
lemma bo{u:L2}{f:Engel->ℂ}(h:(u:Engel->ℂ)=ᵐ[volume] f):Integrable (λx=>‖f x‖^2) volume∧(∫x,‖f x‖^2)=‖u‖^2:=by
 have hh:(λx=>‖u x‖^2)=ᵐ[volume] (λx=>‖f x‖^2):=by
  filter_upwards [h]with x hx using by simp[hx]
 exact⟨((memLp_two_iff_integrable_sq_norm (Lp.memLp u).1).mp (Lp.memLp u)).congr hh,(integral_congr_ae hh.symm).trans (G1 _).symm⟩
lemma wO{w:Engel->ℂ}{B:Set Engel}{r D m:ℝ} (hw:Differentiable ℝ w){W:L2}(hW:(W:Engel->ℂ)=ᵐ[volume] w) (hb:‖W‖^2<=D)(E:Fin 4->L2)(e:Fin 4->Engel->ℂ) (he:∀i,(E i:Engel->ℂ)=ᵐ[volume] e i)(hc:∀i,Continuous (e i)) (hd:∀x∈B,∀z:Engel,‖z‖<=r→∀i:Fin 4,∃a:ℝ,‖fderiv ℝ w (x+z) (Pi.single i 1)-(a:ℂ)*Complex.I*w (x+z)‖<=m*‖e i (x+z)‖):bY w B r (D+4*∑i,(m*‖E i‖)^2):=by
 let R (x:Engel):=∑i,m*‖e i x‖;have hr:Continuous R:=by unfold R;fun_prop
 have hi (i:Fin 4):Integrable (λx=>(m*‖e i x‖)^2) volume:=by
  simp_rw[mul_pow];exact(bo (he i)).1.const_mul _
 let S (x:Engel):=4*∑i,(m*‖e i x‖)^2;have hs:Integrable S volume:=(integrable_finsetSum _ (λi _=>hi i)).const_mul _;have hl (x:Engel):R x^2<=S x:=by
  unfold R S;simpa using sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=λi=>m*‖e i x‖)
 have hj:Integrable (λx=>R x^2) volume:=hs.mono' (hr.pow 2).aestronglyMeasurable (ae_of_all _ λx=>by
   rw[Real.norm_of_nonneg (sq_nonneg _)];exact hl x)
 obtain⟨hu,N7⟩:=bo hW;refine⟨hw,R,hr,hu.add hj,?_,λx hx z hz y=>wN _ _ _ (hd x hx z hz) y⟩;rw[integral_add hu hj,N7];refine add_le_add hb ((integral_mono hj hs hl).trans_eq ?_);unfold S;rw[integral_const_mul,integral_finsetSum _ (λi _=>hi i)];congr 1;apply Finset.sum_congr rfl;intro i _;simp_rw[mul_pow,integral_const_mul,(bo (he i)).2]
end k2
namespace b5
variable {A:b5} {j:ℕ} {B:Set Engel} {w:J5}
lemma wP{ε b:ℝ}{Q:E3}(hQ:A.t8 Q) (hb:b^2<ε) (hi:Tendsto (λk=>‖A.e6 j k 0-Q k 0 (A.e6 j k 0)‖) atTop (𝓝 b)) (he:∀ᶠ k in atTop,(Q k 1 (A.e6 j k 1):Engel->ℂ)=ᵐ[volume] w k):A.fe j B w ε:=by
 refine⟨_,b,md hQ,hb,?_,?_⟩
 ·simpa only[sub_apply,ContinuousLinearMap.id_apply]using hi
 filter_upwards [he]with k hk;simp only[sub_apply,ContinuousLinearMap.id_apply];have hz:=(Lp.coeFn_sub (A.e6 j k 1) (Q k 1 (A.e6 j k 1))).trans ((Filter.EventuallyEq.refl _ _).sub hk);obtain⟨hu,hv⟩:=k2.bo hz;exact(setIntegral_le_integral hu (ae_of_all _ λ_=>sq_nonneg _)).trans_eq hv
lemma wQ{W V:L2}{f:Engel->ℂ}(hW:(W:Engel->ℂ)=ᵐ[volume] f) {s:Set Engel}(hs:MeasurableSet s) (hV:∀ᵐ x ∂volume,‖V x‖<=s.indicator (λx=>‖f x‖) x):‖V‖^2<=∫x in s,‖f x‖^2:=by
 rw[k2.G1,<-integral_indicator hs];have h:=(memLp_two_iff_integrable_sq_norm (Lp.memLp V).1).mp (Lp.memLp V);refine integral_mono_ae h ((k2.bo hW).1.indicator hs) ?_;filter_upwards [hV]with x hx;have he:=pow_le_pow_left₀ (norm_nonneg _) hx 2;by_cases hm:x∈s
 ·simpa only[indicator_of_mem hm]using he
 ·simpa only[indicator_of_notMem hm,zero_pow (by decide:(2:ℕ)≠0)]using he
lemma wR{r c:ℝ}{W:ℕ->L2}(hW:∀k,(W k:Engel->ℂ)=ᵐ[volume] w k) (h:∀x∈B,∀s:ℝ,0<s->s<=r→∃(Q:E3) (b:ℝ),A.t8 Q∧volume.real (closedBall x s)*(128*c^2)<b^2∧Tendsto (λk=>‖Q k 0 (A.e6 j k 0)‖) atTop (𝓝 b)∧ ∀ᶠ k in atTop,∀ᵐ y ∂volume,‖Q k 1 (A.e6 j k 1) y‖<=(closedBall x s).indicator (λy=>‖w k y‖) y):A.ff j B w r c:=by
 intro x hx s hs hr;obtain⟨Q,b,hQ,hb,hi,he⟩:=h x hx s hs hr;refine⟨Q,b,hQ,hb,hi,?_⟩;filter_upwards [he]with k hk;exact wQ (hW k) measurableSet_closedBall hk
end b5
namespace b5
variable {A:b5} {j:ℕ} {B:Set Engel} {w:J5}
lemma wS{r b C:ℝ}{U:E3}(hU:A.t8 U) (hl:Tendsto (λk=>‖A.e6 j k 0-U k 0 (A.e6 j k 0)‖) atTop (𝓝 b)) (hw:∀k,(U k 1 (A.e6 j k 1):Engel->ℂ)=ᵐ[volume] w k) (Q:Fin 4->E3)(hQ:∀i,A.t8 (Q i)) (hi:∀i,∀ᶠ k in atTop,‖Q i k 0 (A.e6 j k 0)‖<=C/(4:ℝ)^k) (he:∀ᶠ k in atTop,Differentiable ℝ (w k)∧ ∃e:Fin 4->Engel->ℂ,(∀i,(Q i k 1 (A.e6 j k 1):Engel->ℂ)=ᵐ[volume] e i)∧(∀i,Continuous (e i))∧ ∀x∈B,∀z:Engel,‖z‖<=r→∀i:Fin 4,∃a:ℝ,fderiv ℝ (w k) (x+z) (Pi.single i 1)-(a:ℂ)*Complex.I*w k (x+z)=Complex.ofReal ((4:ℝ)^k)*Complex.I*e i (x+z)):A.dI j B w r:=by
 let D:=max C ((‖f5 j‖+b+1)^2);refine⟨Q,D,hQ,?_,?_⟩
 ·intro i;filter_upwards [hi i]with k hk;exact hk.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
 have ht:Tendsto (λk=>‖A.e6 j k 1-U k 1 (A.e6 j k 1)‖) atTop (𝓝 b):=by
  exact A.fc (md hU) j hl
 filter_upwards [he,ht.eventually (gt_mem_nhds (by linarith:b<b+1))]with k hk hb;obtain⟨hd,e,fo,hc,hg⟩:=hk;have hm:‖U k 1 (A.e6 j k 1)‖^2<=D:=by
  apply le_trans _ (le_max_right _ _);apply pow_le_pow_left₀ (norm_nonneg _);have hg':=norm_sub_le (A.e6 j k 1) (A.e6 j k 1-U k 1 (A.e6 j k 1));rw[sub_sub_cancel]at hg';linarith only[hg',hb,A.ma j k 1]
 refine k2.wO (m:=(4:ℝ)^k) hd (hw k) hm (λi=>Q i k 1 (A.e6 j k 1)) e fo hc ?_;intro x hx z hz i;obtain⟨a,ha⟩:=hg x hx z hz i;exact⟨a,by rw[ha,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg (by positivity)]⟩
end b5
namespace b5
def E4 (U:ℕ->L2) (g:L2) (M:ℝ):Prop:=∀ᶠ k in atTop,‖U k-j1 k g‖<=M/(4:ℝ)^k
lemma wT{U:ℕ->L2}{g ρ:L2}{f Z:Engel->ℂ} (hg:(g:Engel->ℂ)=ᵐ[volume] f)(hz:(ρ:Engel->ℂ)=ᵐ[volume] Z) (h:∀ᶠ k in atTop,∀ᵐ x ∂volume,‖U k x-v0 (4^k) ((4^k)^2) f x‖<=(4:ℝ)^k*‖Z ((4:ℝ)^k•x)‖):E4 U g ‖ρ‖:=by
 filter_upwards [h]with k hk;rw[div_eq_inv_mul];have he:=(j1 k).norm_map ρ;rw[<-he];apply Lp.norm_le_mul_norm_of_ae_le_mul;have hl:0<(4:ℝ)^k:=by positivity
 filter_upwards [hk,Lp.coeFn_sub (U k) (j1 k g),dR k hg,dR k hz]with x hx ha hb hc;rw[ha,Pi.sub_apply,hb,hc];refine hx.trans_eq ?_;rw[v0,norm_smul,Real.norm_of_nonneg (sq_nonneg _)];field_simp
lemma nE{U:ℕ->L2}{g:L2} (h:Tendsto (λk=>U k-j1 k g) atTop (𝓝 0)):Tendsto (λk=>‖U k‖) atTop (𝓝 ‖g‖):=by
 refine Metric.tendsto_nhds.mpr λε hε=>?_;filter_upwards [Metric.tendsto_nhds.mp h ε hε]with k hk;rw[dist_zero_right]at hk;rw[<-(j1 k).norm_map g];exact(dist_norm_norm_le _ _).trans_lt hk
lemma E4.limit{U:ℕ->L2}{g:L2}{M:ℝ}(h:E4 U g M):Tendsto (λk=>U k-j1 k g) atTop (𝓝 0):=by
 rw[tendsto_zero_iff_norm_tendsto_zero];have ht:Tendsto (λk:ℕ=>M/(4:ℝ)^k) atTop (𝓝 0):=tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num));exact squeeze_zero' (Eventually.of_forall λ_=>norm_nonneg _) h ht
lemma E4.nF{U:ℕ->L2}{g:L2}{M:ℝ}(h:E4 U g M):Tendsto (λk=>‖U k‖) atTop (𝓝 ‖g‖):=nE h.limit
lemma E4.vanish{U:ℕ->L2}{M:ℝ}(h:E4 U 0 M):∀ᶠ k in atTop,‖U k‖<=M/(4:ℝ)^k:=by
 simpa only[E4,map_zero,sub_zero]using h
lemma wU{A B:b5}(h:p4 A)(hd:Dense {u | B.bm u}) {j:ℕ}{Q:E3}{g:L2}{M:ℝ} (hp:E4 (λk=>Q k 0 (A.e6 j k 0)) g M):Tendsto (λk=>‖A.e6 j k 0-Q k 0 (A.e6 j k 0)‖) atTop (𝓝 ‖B.act p9 (f5 j)-g‖):=by
 apply nE;have hi:=(wM h hd j).sub hp.limit;rw[sub_zero]at hi;refine hi.congr λk=>?_;rw[map_sub];abel
end b5
namespace k1
structure Ray (η ζ ν:ℝ) where
 x:ℝ->ℝ
 y:ℝ->ℝ
 z:ℝ->ℝ
 w:ℝ->ℝ
 ξ:ℝ->ℝ
 x0:x 0=0
 y0:y 0=0
 z0:z 0=0
 w0:w 0=0
 dx:∀t,HasDerivAt x (-2*ξ t) t
 dy:∀t,HasDerivAt y (-2*b9 η ζ ν (x t)) t
 dz:∀t,HasDerivAt z (-2*b9 η ζ ν (x t)*x t) t
 dw:∀t,HasDerivAt w (-2*b9 η ζ ν (x t)*(x t)^2/2) t
 dξ:∀t,HasDerivAt ξ (2*b9 η ζ ν (x t)*(ζ+x t*ν)) t
namespace Ray
variable {η ζ ν:ℝ} (p:Ray η ζ ν)
lemma nG:Continuous p.x:=continuous_iff_continuousAt.mpr λt=>(p.dx t).continuousAt
lemma u7(t:ℝ):p.ξ t^2+b9 η ζ ν (p.x t)^2=p.ξ 0^2+η^2:=by
 let E (s:ℝ):=p.ξ s^2+b9 η ζ ν (p.x s)^2;have hd (s:ℝ):HasDerivAt E 0 s:=by
  have ha:=(((p.dx s).mul_const ζ).const_add η).add ((((p.dx s).pow 2).mul_const ν).div_const 2);have hb:=((p.dξ s).pow 2).add (ha.pow 2)
  convert hb using 1<;>try rfl
  simp only[Pi.add_apply,Pi.pow_apply];unfold b9;ring
 have he:=is_const_of_deriv_eq_zero (f:=E) (λs=>(hd s).differentiableAt) (λs=>(hd s).deriv) t 0;simpa[E,p.x0,b9]using he
lemma bounded(hx:1<=p.x 1)(he:p.ξ 0^2+η^2<=2):
 |η|<=14∧|ζ|<=64∧|ν|<=128:=by
 refine vU p.nG p.x0 hx (λt _=>?_);exact(le_add_of_nonneg_left (sq_nonneg (p.ξ t))).trans ((p.u7 t).trans_le he)
lemma work(t:ℝ):HasDerivAt (λs=>η*p.y s+ζ*p.z s+ν*p.w s) (-2*b9 η ζ ν (p.x t)^2) t:=by
 have h:=(((p.dy t).const_mul η).add ((p.dz t).const_mul ζ)).add ((p.dw t).const_mul ν)
 convert h using 1<;>try rfl
 unfold b9;ring
lemma unique(hx:1<=p.x 1)(hy:p.y 1=0)(hz:p.z 1=0)(hw:p.w 1=0):p.ξ 0=-p.x 1/2∧η=0∧ζ=0∧ν=0:=by
 obtain⟨he,hf,hg⟩:=vV p.nG p.x0 hx p.work (by simp only[p.y0,p.z0,p.w0,hy,hz,hw]);refine⟨?_,he,hf,hg⟩;have z2 (s:ℝ):HasDerivAt p.ξ 0 s:=by
  simpa[b9,he,hf,hg]using p.dξ s
 have h0 (s:ℝ):p.ξ s=p.ξ 0:=is_const_of_deriv_eq_zero (λt=>(z2 t).differentiableAt) (λt=>(z2 t).deriv) s 0;have hd (s:ℝ):HasDerivAt (λt=>p.x t+t*(2*p.ξ 0)) 0 s:=by
  have h:=(p.dx s).add ((hasDerivAt_id' s).mul_const (2*p.ξ 0))
  convert h using 1<;>try rfl
  rw[h0 s];ring
 have h1:=is_const_of_deriv_eq_zero (f:=λt=>p.x t+t*(2*p.ξ 0)) (λt=>(hd t).differentiableAt) (λt=>(hd t).deriv) 1 0;rw[p.x0]at h1;linarith only[h1]
end Ray
lemma wV(η ζ ν x d:ℝ):b9 η ζ ν (x+d)^2=b9 η ζ ν x^2+2*b9 η ζ ν x*(ζ+x*ν)*d+((ζ+x*ν)^2+ν*b9 η ζ ν x)*d^2+ν*(ζ+x*ν)*d^3+ν^2/4*d^4:=by
 unfold b9;ring
end k1
namespace k1
def endpoint {η ζ ν:ℝ} (p:Ray η ζ ν):Engel:=![p.x 1,p.y 1,p.z 1,p.w 1]
lemma wW(P:∀p:Engel,Ray (p 1) (p 2) (p 3)) (hp:∀p,(P p).ξ 0=p 0)(hq:Continuous (λp=>endpoint (P p))) {a:ℝ}(ha:1<a){U:Set Engel}(hu:IsOpen U) (hs:![-a/2,0,0,0]∈U):∀ᶠ q in 𝓝 (![a,0,0,0]:Engel),∀p:Engel,p 0^2+p 1^2<=2->endpoint (P p)=q->p∈U:=by
 let K:Set Engel:=closedBall 0 128∩{p:Engel | p 0^2+p 1^2<=2};have hk:IsCompact K:=(isCompact_closedBall _ _).inter_right (isClosed_le (by fun_prop) continuous_const);have he:(![a,0,0,0]:Engel)∉(λp=>endpoint (P p)) '' (K \ U):=by
  rintro⟨p,aR,he⟩;have hx:(P p).x 1=a:=congrFun he 0;have hy:(P p).y 1=0:=congrFun he 1;have hz:(P p).z 1=0:=congrFun he 2;have hw:(P p).w 1=0:=congrFun he 3;obtain⟨h0,h1,h2,h3⟩:=(P p).unique (by rw[hx];exact ha.le) hy hz hw;rw[hp,hx]at h0;have hh:p=![-a/2,0,0,0]:=by
   ext i;fin_cases i
   ·exact h0
   ·exact h1
   ·exact h2
   ·exact h3
  exact aR.2 (hh.symm▸hs)
 have hn:∀ᶠ q in 𝓝 (![a,0,0,0]:Engel),1<q 0:=(continuous_apply 0).continuousAt.eventually (lt_mem_nhds ha);filter_upwards [hn,((hk.diff hu).image hq).isClosed.isOpen_compl.mem_nhds he]with q bf B7;intro p hE heq
 by_contra N7
 apply B7;refine⟨p,⟨⟨?_,hE⟩,N7⟩,heq⟩;have hx:(P p).x 1=q 0:=congrFun heq 0;obtain⟨h1,h2,h3⟩:=(P p).bounded (by rw[hx];exact bf.le) (by rw[hp];exact hE);rw[mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num)];intro i;rw[Real.norm_eq_abs];fin_cases i
 ·change |p 0|<=128
  rw[abs_le];constructor<;>nlinarith only[hE,sq_nonneg (p 1)]
 ·exact h1.trans (by norm_num)
 ·exact h2.trans (by norm_num)
 ·exact h3
end k1
set_option maxHeartbeats 500000 in
theorem wX:∃A:b5,A.bc∧p4 A:=by
 exact ux (E:= ↥graph) (λg=>J g) vC vB uz J (λ_=>rfl) vA
end dB
open bQ dB
def wY (A:b5):Prop:=∃(B:Set Engel) (c:ℝ),MeasurableSet B∧volume B<⊤∧0<volume.real B∧0<c∧mF (λm=>A.y8 m 1) f5 B c
def nH (A:b5):Prop:=∃(B:Set Engel) (c:ℝ),IsCompact B∧0<volume.real B∧0<c∧ ∀j:ℕ,fM (λm=>A.y8 m 1 (f5 (m+j))) B c
theorem wZ{A:b5}(hp:nH A):
 wY A:=by
 obtain⟨B,c,hB,hp,hc,ht⟩:=hp;exact⟨B,c,hB.measurableSet,hB.measure_lt_top,hp,hc,λj=>uT hB hc (ue hB (ht j))⟩
theorem wa (h:∀A:b5,A.bc->p4 A->nH A):¬(type_of% @OMA.S_arxiv_2610_08976.main):=by
 obtain⟨A,hA,hg⟩:=wX;obtain⟨B,c,hB,hf,hp,hc,hd⟩:=wZ (h A hA hg);exact uH (A.us hA) aJ uI A.vF hB hf hp hc (uK hB hf hc hd)
theorem wb (h:∀A:b5,A.bc->p4 A→∃(B:Set Engel) (c:ℝ),IsCompact B∧0<volume.real B∧0<c∧ ∀j:ℕ,A.fi j B c):¬(type_of% @OMA.S_arxiv_2610_08976.main):=by
 refine wa λA hA hg=>?_;obtain⟨B,c,hB,hp,hc,hl⟩:=h A hA hg;exact⟨B,c,hB,hp,hc,λj=>A.vZ (hl j)⟩
end
open OMA.S_arxiv_2610_08976
open Filter MeasureTheory Set Metric
open scoped ContDiff Topology
noncomputable section
namespace a6
lemma nI{E:Type*}[NormedAddCommGroup E] [NormedSpace ℝ E][CompleteSpace E]{f:E->E}(hf:ContDiff ℝ ∞ f) {f':E ≃L[ℝ] E}{x₀:E}(hd:HasFDerivAt f (f':E→L[ℝ] E) x₀):
 let e:=hf.contDiffAt.toOpenPartialHomeomorph f hd (by simp)
 ∀ᶠ y in 𝓝 (f x₀),y∈e.target∧ContDiffAt ℝ ∞ e.symm y:=by
 intro e;have dS:x₀∈e.source:=hf.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp);have nJ:f x₀∈e.target:=hf.contDiffAt.image_mem_toOpenPartialHomeomorph_target hd (by simp)
 have af5:IsUnit (fderiv ℝ f x₀):=by
  rw[hd.fderiv];exact⟨⟨(f':E→L[ℝ] E),(f'.symm:E→L[ℝ] E),ContinuousLinearMap.ext λx=>f'.apply_symm_apply x,ContinuousLinearMap.ext λx=>f'.symm_apply_apply x⟩,rfl⟩
 have wc:IsOpen {x:E | IsUnit (fderiv ℝ f x)}:=Units.isOpen.preimage (hf.continuous_fderiv (by simp));have wd:ContinuousAt e.symm (f x₀):=e.continuousAt_symm nJ;have wg:e.symm (f x₀)=x₀:=e.left_inv dS;have wh:∀ᶠ y in 𝓝 (f x₀),IsUnit (fderiv ℝ f (e.symm y)):=wd.tendsto.eventually (wc.mem_nhds (by rwa [wg]));filter_upwards [e.open_target.mem_nhds nJ,wh]with y nK wj;refine⟨nK,?_⟩;obtain⟨u,hu⟩:=wj;let L:E ≃L[ℝ] E:=
  {toFun:=u.val
   invFun:=u.inv
   map_add':=u.val.map_add
   map_smul':=u.val.map_smul
   left_inv:=λv=>DFunLike.congr_fun u.inv_mul v
   right_inv:=λv=>DFunLike.congr_fun u.mul_inv v
   continuous_toFun:=u.val.continuous
   continuous_invFun:=u.inv.continuous}
 have s7:HasFDerivAt (e:E->E) (L:E→L[ℝ] E) (e.symm y):=by
  have h1:=(hf.differentiable (by simp) (e.symm y)).hasFDerivAt;have hL:(L:E→L[ℝ] E)=fderiv ℝ f (e.symm y):=by
   rw[<-hu];rfl
  rwa [hL]
 exact e.contDiffAt_symm nK s7 hf.contDiffAt
def b9 (η ζ ν s:ℝ):ℝ:=η+s*ζ+s^2*ν/2
abbrev a7:=Engel×Engel
abbrev q4:=Set.Icc (0:ℝ) 1
abbrev Path:=C(q4,a7)
abbrev X6:=C(q4,ℝ)
def j0 (z:a7):ℝ:=z.2 0^2+b9 (z.2 1) (z.2 2) (z.2 3) (z.1 0)^2
lemma X7(z:a7):0<=j0 z:=by
 unfold j0;positivity
def vf (z:a7):a7:=
 let P:=b9 (z.2 1) (z.2 2) (z.2 3) (z.1 0)
 (![-2*z.2 0,-2*P,-2*P*z.1 0,-P*(z.1 0)^2],![2*P*(z.2 2+z.1 0*z.2 3),0,0,0])
lemma E5:ContDiff ℝ ∞ vf:=by
 have nL:∀i:Fin 4,ContDiff ℝ ∞ (λz:a7=>(vf z).1 i)∧ContDiff ℝ ∞ (λz:a7=>(vf z).2 i):=by
  intro i;fin_cases i<;>exact⟨by unfold vf b9;simp;fun_prop,by unfold vf b9;simp;fun_prop⟩
 exact(contDiff_pi.mpr λi=>(nL i).1).prodMk (contDiff_pi.mpr λi=>(nL i).2)
lemma fu(R:ℝ):∃K:NNReal,LipschitzOnWith K vf (closedBall 0 R):=by
 have q7:Continuous (fderiv ℝ vf):=E5.continuous_fderiv (by simp);obtain⟨C,hC⟩:=(isCompact_closedBall (0:a7) R).exists_bound_of_continuousOn q7.continuousOn;let K:NNReal:=⟨max C 0,le_max_right C 0⟩;refine⟨K,Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le (f':=fderiv ℝ vf) (λx _=>(E5.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt) (λx hx=>?_) (convex_closedBall 0 R)⟩;rw[<-NNReal.coe_le_coe,coe_nnnorm];exact(hC x hx).trans (le_max_left C 0)
lemma nM{K:NNReal}{s:ℝ}{f:a7->a7}{t:Set a7} (hf:LipschitzOnWith K f t):LipschitzOnWith (‖s‖₊ *K) (λy=>s•f y) t:=by
 intro x hx y hy;rw[edist_dist,edist_dist,dist_smul₀,ENNReal.ofReal_mul (norm_nonneg s),ofReal_norm,ENNReal.coe_mul,mul_assoc];have h:=hf hx hy;rw[edist_dist,edist_dist]at h;exact mul_le_mul_of_nonneg_left h (bot_le:(0:ENNReal)<=_)
def q0:a7→L[ℝ] Path:=LinearMap.mkContinuous
  {toFun:=λz=>ContinuousMap.const q4 z
   map_add':=λ_ _=>ContinuousMap.ext λ_=>rfl
   map_smul':=λ_ _=>ContinuousMap.ext λ_=>rfl}
  1 (λz=>by
   rw[one_mul];exact(ContinuousMap.norm_le _ (norm_nonneg _)).mpr λ_=>le_rfl)
def dT:Path→L[ℝ] a7:=LinearMap.mkContinuous
  {toFun:=λu=>u ⟨1,right_mem_Icc.mpr zero_le_one⟩
   map_add':=λ_ _=>rfl
   map_smul':=λ_ _=>rfl}
  1 (λu=>by
   rw[one_mul];exact ContinuousMap.norm_coe_le_norm u _)
def k3 (s:ℝ):q4:=Set.projIcc 0 1 zero_le_one s
lemma T8:Continuous k3:=continuous_projIcc (h:=zero_le_one)
lemma dU{s:ℝ}(hs:s∈q4):(k3 s:ℝ)=s:=by
 simp[k3,Set.projIcc_of_mem zero_le_one hs]
def nN (u:Path):Path:=⟨λt=>∫s in(0:ℝ)..t.val,u (k3 s),by
  have hc:Continuous (λs:ℝ=>u (k3 s)):=u.continuous.comp T8;have hp:Continuous (λt:ℝ=>∫s in(0:ℝ)..t,u (k3 s)):=intervalIntegral.continuous_primitive (λa b=>hc.intervalIntegrable a b) 0;exact hp.comp continuous_subtype_val⟩
def A9:Path→L[ℝ] Path:=LinearMap.mkContinuous
  {toFun:=nN
   map_add':=λu v=>ContinuousMap.ext λt=>by
    change(∫s in(0:ℝ)..t.val,(u (k3 s)+v (k3 s)))=_;exact intervalIntegral.integral_add ((u.continuous.comp T8).intervalIntegrable _ _) ((v.continuous.comp T8).intervalIntegrable _ _)
   map_smul':=λc u=>ContinuousMap.ext λt=>by
    change(∫s in(0:ℝ)..t.val,c•u (k3 s))=_;exact intervalIntegral.integral_smul c _}
  1 (λu=>by
   rw[one_mul];refine(ContinuousMap.norm_le _ (norm_nonneg _)).mpr λt=>?_;change ‖∫s in(0:ℝ)..t.val,u (k3 s)‖<=‖u‖;have h1:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=t.val) (C:=‖u‖) (λs _=>ContinuousMap.norm_coe_le_norm u (k3 s));have ht: |t.val-0|<=1:=by
    rw[sub_zero,abs_of_nonneg t.property.1];exact t.property.2
   exact h1.trans (by nlinarith[norm_nonneg u]))
def aT (i:Fin 4):Path→L[ℝ] X6:=LinearMap.mkContinuous
  {toFun:=λu=>⟨λt=>(u t).1 i,(continuous_apply i).comp (continuous_fst.comp u.continuous)⟩
   map_add':=λ_ _=>ContinuousMap.ext λ_=>rfl
   map_smul':=λ_ _=>ContinuousMap.ext λ_=>rfl}
  1 (λu=>by
   rw[one_mul];refine(ContinuousMap.norm_le _ (norm_nonneg _)).mpr λt=>?_;exact(norm_le_pi_norm (u t).1 i).trans ((le_max_left _ _).trans (ContinuousMap.norm_coe_le_norm u t)))
def X8 (i:Fin 4):Path→L[ℝ] X6:=LinearMap.mkContinuous
  {toFun:=λu=>⟨λt=>(u t).2 i,(continuous_apply i).comp (continuous_snd.comp u.continuous)⟩
   map_add':=λ_ _=>ContinuousMap.ext λ_=>rfl
   map_smul':=λ_ _=>ContinuousMap.ext λ_=>rfl}
  1 (λu=>by
   rw[one_mul];refine(ContinuousMap.norm_le _ (norm_nonneg _)).mpr λt=>?_;exact(norm_le_pi_norm (u t).2 i).trans ((le_max_right _ _).trans (ContinuousMap.norm_coe_le_norm u t)))
def fv:((Fin 4->X6)×(Fin 4->X6))→L[ℝ] Path:=LinearMap.mkContinuous
  {toFun:=λf=>⟨λt=>(λi=>f.1 i t,λi=>f.2 i t),(continuous_pi λi=>(f.1 i).continuous).prodMk (continuous_pi λi=>(f.2 i).continuous)⟩
   map_add':=λ_ _=>ContinuousMap.ext λ_=>rfl
   map_smul':=λ_ _=>ContinuousMap.ext λ_=>rfl}
  1 (λf=>by
   rw[one_mul];refine(ContinuousMap.norm_le _ (norm_nonneg _)).mpr λt=>?_;rw[Prod.norm_def];refine max_le ?_ ?_
   ·rw[pi_norm_le_iff_of_nonneg (norm_nonneg f)];intro i;exact(ContinuousMap.norm_coe_le_norm (f.1 i) t).trans ((norm_le_pi_norm f.1 i).trans (le_max_left _ _))
   ·rw[pi_norm_le_iff_of_nonneg (norm_nonneg f)];intro i;exact(ContinuousMap.norm_coe_le_norm (f.2 i) t).trans ((norm_le_pi_norm f.2 i).trans (le_max_right _ _)))
def v9 (u:Path):Path:=⟨λt=>vf (u t),E5.continuous.comp u.continuous⟩
lemma nO:ContDiff ℝ ∞ v9:=by
 let P (u:Path):X6:=X8 1 u+aT 0 u*X8 2 u+((1/2:ℝ)•(aT 0 u^2*X8 3 u));have hP:ContDiff ℝ ∞ P:=by unfold P;fun_prop
 let c1 (u:Path):Fin 4->X6:=![(-2:ℝ)•X8 0 u,(-2:ℝ)•P u,(-2:ℝ)•(P u*aT 0 u),-(P u*aT 0 u^2)];let c2 (u:Path):Fin 4->X6:=![(2:ℝ)•(P u*(X8 2 u+aT 0 u*X8 3 u)),0,0,0];have G4:ContDiff ℝ ∞ c1:=contDiff_pi.mpr λi=>by
  fin_cases i<;>(unfold c1;simp;fun_prop)
 have fw:ContDiff ℝ ∞ c2:=contDiff_pi.mpr λi=>by
  fin_cases i<;>(unfold c2;simp;fun_prop)
 have heq:v9=λu=>fv (c1 u,c2 u):=by
  funext u;refine ContinuousMap.ext λt=>Prod.ext ?_ ?_<;>
  ·funext i;fin_cases i<;>
   ·simp[v9,vf,b9,fv,c1,c2,P,aT,X8]
    try ring
 rw[heq];exact fv.contDiff.comp (G4.prodMk fw)
abbrev State:=(ℝ×a7)×Path
def P3 (w:State):State:=(w.1,w.2-q0 w.1.2-w.1.1•A9 (v9 w.2))
lemma nP:ContDiff ℝ ∞ P3:=by
 unfold P3;exact contDiff_fst.prodMk ((contDiff_snd.sub (q0.contDiff.comp (contDiff_snd.comp contDiff_fst))).sub ((contDiff_fst.comp contDiff_fst).smul (A9.contDiff.comp (nO.comp contDiff_snd))))
def dV (f6:a7):State ≃L[ℝ] State:=
 let X9:Path:=A9 (v9 (q0 f6))
 {toFun:=λd=>(d.1,d.2-q0 d.1.2-d.1.1•X9)
  invFun:=λd=>(d.1,d.2+q0 d.1.2+d.1.1•X9)
  map_add':=λa b=>by
   refine Prod.ext rfl ?_;simp only[Prod.fst_add,Prod.snd_add,map_add,add_smul];abel
  map_smul':=λc a=>by
   refine Prod.ext rfl ?_;simp only[Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,smul_sub,smul_assoc]
  left_inv:=λd=>by
   refine Prod.ext rfl ?_;change d.2-q0 d.1.2-d.1.1•X9+q0 d.1.2+d.1.1•X9=d.2;rw[add_right_comm,sub_add_cancel,sub_add_cancel]
  right_inv:=λd=>by
   refine Prod.ext rfl ?_;change d.2+q0 d.1.2+d.1.1•X9-q0 d.1.2-d.1.1•X9=d.2;rw[sub_right_comm,add_sub_cancel_right,add_sub_cancel_right]
  continuous_toFun:=by fun_prop
  continuous_invFun:=by fun_prop}
lemma wk(f6:a7):HasFDerivAt P3 (dV f6:State→L[ℝ] State) ((0,f6),q0 f6):=by
 let x₀:State:=((0,f6),q0 f6);let X9:Path:=A9 (v9 (q0 f6));have h1:HasFDerivAt (λw:State=>w.1.1) ((ContinuousLinearMap.fst ℝ ℝ a7).comp (ContinuousLinearMap.fst ℝ (ℝ×a7) Path)) x₀:=hasFDerivAt_fst.comp x₀ hasFDerivAt_fst;have dW:HasFDerivAt (Prod.snd:State->Path) (ContinuousLinearMap.snd ℝ (ℝ×a7) Path) x₀:=hasFDerivAt_snd;have wm:HasFDerivAt (λw:State=>v9 w.2) ((fderiv ℝ v9 (q0 f6)).comp (ContinuousLinearMap.snd ℝ (ℝ×a7) Path)) x₀:=by
  have hc:=(nO.differentiable (by simp) (q0 f6)).hasFDerivAt.comp x₀ dW;simpa[Function.comp_def]using hc
 have h2:HasFDerivAt (λw:State=>A9 (v9 w.2)) (A9.comp ((fderiv ℝ v9 (q0 f6)).comp (ContinuousLinearMap.snd ℝ (ℝ×a7) Path))) x₀:=A9.hasFDerivAt.comp x₀ wm;have hsmul:=h1.smul h2;have wn:=(dW.sub (q0.hasFDerivAt.comp x₀ (hasFDerivAt_snd.comp x₀ hasFDerivAt_fst))).sub hsmul;have v8:=hasFDerivAt_fst.prodMk wn;have heq:(ContinuousLinearMap.fst ℝ (ℝ×a7) Path).prod ((ContinuousLinearMap.snd ℝ (ℝ×a7) Path-q0.comp ((ContinuousLinearMap.snd ℝ ℝ a7).comp (ContinuousLinearMap.fst ℝ (ℝ×a7) Path)))-(x₀.1.1•(A9.comp ((fderiv ℝ v9 (q0 f6)).comp (ContinuousLinearMap.snd ℝ (ℝ×a7) Path)))+((ContinuousLinearMap.fst ℝ ℝ a7).comp (ContinuousLinearMap.fst ℝ (ℝ×a7) Path)).smulRight (A9 (v9 x₀.2))))=(dV f6:State→L[ℝ] State):=by
  refine ContinuousLinearMap.ext λd=>Prod.ext rfl ?_;simp[dV,x₀]
 rwa [heq]at v8
lemma wq(f6:a7):∃(δ:ℝ) (φ:ℝ×a7->Path),0<δ∧ContDiffOn ℝ ∞ φ (ball (0:ℝ) δ×ˢ ball f6 δ)∧ ∀s∈ball (0:ℝ) δ,∀z∈ball f6 δ,φ (s,z)=q0 z+s•A9 (v9 (φ (s,z))):=by
 let x₀:State:=((0,f6),q0 f6);have hf:ContDiffAt ℝ ∞ P3 x₀:=nP.contDiffAt;have hd:HasFDerivAt P3 (dV f6:State→L[ℝ] State) x₀:=wk f6;let e:=hf.toOpenPartialHomeomorph P3 hd (by simp);have wt:P3 x₀=((0,f6),0):=by simp[P3,x₀]
 have z3:∀ᶠ y in 𝓝 ((0,f6),(0:Path)),y∈e.target∧ContDiffAt ℝ ∞ e.symm y:=by
  have h:=nI nP hd;rwa [wt]at h
 have nQ:∀ᶠ p:ℝ×a7 in 𝓝 (0,f6),(p,(0:Path))∈e.target∧ContDiffAt ℝ ∞ e.symm (p,(0:Path)):=((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually z3;rw[Metric.eventually_nhds_iff]at nQ;obtain⟨r,hr,T9⟩:=nQ;let φ:ℝ×a7->Path:=λp=>(e.symm (p,0)).2
 refine⟨r,φ,hr,?_,?_⟩
 ·intro p hp;have B8:dist p (0,f6)<r:=by
   rw[Prod.dist_eq];exact max_lt hp.1 hp.2
  have p5:=(T9 B8).2;exact((contDiffAt_snd.comp (p,(0:Path)) p5).comp p (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
 ·intro s hs z hz;have B8:dist (s,z) (0,f6)<r:=by
   rw[Prod.dist_eq];exact max_lt hs hz
  have fx:=e.right_inv (T9 B8).1;have dX:e (e.symm ((s,z),0))=P3 (e.symm ((s,z),0)):=rfl;rw[dX]at fx;have h1:(e.symm ((s,z),0)).1=(s,z):=congrArg Prod.fst fx;have h2:(e.symm ((s,z),0)).2-q0 (e.symm ((s,z),0)).1.2-(e.symm ((s,z),0)).1.1•A9 (v9 (e.symm ((s,z),0)).2)=0:=congrArg Prod.snd fx;rw[h1]at h2;have h3:φ (s,z)-q0 z-s•A9 (v9 (φ (s,z)))=0:=h2;rw[sub_eq_zero,sub_eq_iff_eq_add,add_comm]at h3;exact h3
lemma dY{s:ℝ}{z:a7}{u:Path} (hu:u=q0 z+s•A9 (v9 u)):u ⟨0,left_mem_Icc.mpr zero_le_one⟩=z∧ ∀t∈q4,HasDerivWithinAt (λr=>u (k3 r)) (s•vf (u (k3 t))) q4 t:=by
 have heval (r:ℝ) (hr:r∈q4):u (k3 r)=z+s• ∫τ in(0:ℝ)..r,vf (u (k3 τ)):=by
  have h:=congrArg (λp:Path=>p (k3 r)) hu;simpa[q0,A9,nN,v9,dU hr]using h
 refine⟨?_,?_⟩
 ·have h0:=heval 0 (left_mem_Icc.mpr zero_le_one);have aU:k3 0=⟨0,left_mem_Icc.mpr zero_le_one⟩:=Subtype.ext (dU (left_mem_Icc.mpr zero_le_one));rw[aU]at h0;simpa using h0
 ·intro t ht;have hc:Continuous (λτ:ℝ=>vf (u (k3 τ))):=E5.continuous.comp (u.continuous.comp T8);have hd:HasDerivAt (λr:ℝ=>z+s• ∫τ in(0:ℝ)..r,vf (u (k3 τ))) (s•vf (u (k3 t))) t:=by
   have hi:=intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt;simpa using(hi.const_smul s).const_add z
  exact hd.hasDerivWithinAt.congr (λr hr=>heval r hr) (heval t ht)
set_option maxHeartbeats 600000 in
lemma nR(f6:a7):∃(δ:ℝ) (ψ:ℝ×a7->a7),0<δ∧ContDiffOn ℝ ∞ ψ (ball (0:ℝ) δ×ˢ ball f6 δ)∧ ∀z∈ball f6 δ,ψ (0,z)=z∧ ∀s∈ball (0:ℝ) δ,HasDerivAt (λt=>ψ (t,z)) (vf (ψ (s,z))) s:=by
 obtain⟨δ,φ,z4,wu,br⟩:=wq f6;let ψ:ℝ×a7->a7:=λp=>dT (φ p)
 refine⟨δ/2,ψ,by positivity,?_,?_⟩
 ·refine(dT.contDiff.contDiffOn.comp wu (mapsTo_univ _ _)).mono ?_;exact prod_mono (ball_subset_ball (by linarith)) (ball_subset_ball (by linarith))
 ·intro z hz;have T2:z∈ball f6 δ:=ball_subset_ball (by linarith) hz;have h0:ψ (0,z)=z:=by
   have:=congrArg dT (br 0 (mem_ball_self z4) z T2);simpa[ψ,dT,q0]using this
  refine⟨h0,?_⟩;let s₀:ℝ:=3*δ/4;have s9:0<s₀:=by unfold s₀;positivity
  have wv:s₀∈ball (0:ℝ) δ:=by
   rw[mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos s9];unfold s₀;linarith
  have ww:-s₀∈ball (0:ℝ) δ:=by
   rw[mem_ball,dist_zero_right,Real.norm_eq_abs,abs_neg,abs_of_pos s9];unfold s₀;linarith
  let uP:Path:=φ (s₀,z);let uM:Path:=φ (-s₀,z);obtain⟨wx,fy⟩:=dY (br s₀ wv z T2);obtain⟨wy,fz⟩:=dY (br (-s₀) ww z T2);have aU:k3 0=⟨0,left_mem_Icc.mpr zero_le_one⟩:=Subtype.ext (dU (left_mem_Icc.mpr zero_le_one));have j3:k3 1=⟨1,right_mem_Icc.mpr zero_le_one⟩:=Subtype.ext (dU (right_mem_Icc.mpr zero_le_one));have aV:∀s∈Icc (0:ℝ) s₀,ψ (s,z)=uP (k3 (s/s₀)):=by
   intro s hs;have hO:s∈ball (0:ℝ) δ:=by
    rw[mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hs.1];have:s₀<δ:=by unfold s₀;linarith
    linarith[hs.2]
   let w:Path:=φ (s,z);obtain⟨jA,jB⟩:=dY (br s hO z T2);let R:ℝ:=max ‖w‖ ‖uP‖+1;obtain⟨K,hK⟩:=fu R;have jC:∀t∈q4,w (k3 t)∈closedBall (0:a7) R:=λt _=>by
    rw[mem_closedBall,dist_zero_right];exact(ContinuousMap.norm_coe_le_norm w _).trans (by unfold R;linarith[le_max_left ‖w‖ ‖uP‖])
   have jD:∀t∈q4,uP (k3 ((s/s₀)*t))∈closedBall (0:a7) R:=λt _=>by
    rw[mem_closedBall,dist_zero_right];exact(ContinuousMap.norm_coe_le_norm uP _).trans (by unfold R;linarith[le_max_right ‖w‖ ‖uP‖])
   have bs:MapsTo (λr:ℝ=>(s/s₀)*r) q4 q4:=λr hr=>
    ⟨mul_nonneg (div_nonneg hs.1 s9.le) hr.1,by
     have:s/s₀<=1:=(div_le_one s9).mpr hs.2;nlinarith[hr.1,hr.2]⟩
   have jE:∀t∈q4,HasDerivWithinAt (λr:ℝ=>uP (k3 ((s/s₀)*r))) (s•vf (uP (k3 ((s/s₀)*t)))) q4 t:=by
    intro t ht;have w3:HasDerivWithinAt (λr:ℝ=>(s/s₀)*r) (s/s₀) q4 t:=by
     simpa using((hasDerivAt_id' t).const_mul (s/s₀)).hasDerivWithinAt
    have hcomp:=HasDerivWithinAt.scomp t (fy ((s/s₀)*t) (bs ht)) w3 bs;have P4:(s/s₀)•(s₀•vf (uP (k3 ((s/s₀)*t))))=s•vf (uP (k3 ((s/s₀)*t))):=by
     rw[smul_smul,div_mul_cancel₀ _ s9.ne']
    exact hcomp.congr_deriv P4
   have G5:=ODE_solution_unique_of_mem_Icc_right (a:=0) (b:=1) (v:=λ_ y=>s•vf y) (s:=λ_=>closedBall (0:a7) R) (K:=‖s‖₊ *K) (f:=λr=>uP (k3 ((s/s₀)*r))) (g:=λr=>w (k3 r)) (λ_ _=>nM hK) ((uP.continuous.comp T8).comp (continuous_const.mul continuous_id) |>.continuousOn) (λt ht=>(jE t ⟨ht.1,ht.2.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))) (λt ht=>jD t ⟨ht.1,ht.2.le⟩) ((w.continuous.comp T8).continuousOn) (λt ht=>(jB t ⟨ht.1,ht.2.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))) (λt ht=>jC t ⟨ht.1,ht.2.le⟩) (by
     rw[mul_zero,aU,wx,jA])
    (right_mem_Icc.mpr zero_le_one)
   change uP (k3 ((s/s₀)*1))=w (k3 1)at G5;rw[mul_one,j3]at G5;exact G5.symm
  have aW:∀s∈Icc (-s₀) (0:ℝ),ψ (s,z)=uM (k3 (-s/s₀)):=by
   intro s hs;have hO:s∈ball (0:ℝ) δ:=by
    rw[mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonpos hs.2];have:s₀<δ:=by unfold s₀;linarith
    linarith[hs.1]
   let w:Path:=φ (s,z);obtain⟨jA,jB⟩:=dY (br s hO z T2);let R:ℝ:=max ‖w‖ ‖uM‖+1;obtain⟨K,hK⟩:=fu R;have jC:∀t∈q4,w (k3 t)∈closedBall (0:a7) R:=λt _=>by
    rw[mem_closedBall,dist_zero_right];exact(ContinuousMap.norm_coe_le_norm w _).trans (by unfold R;linarith[le_max_left ‖w‖ ‖uM‖])
   have jD:∀t∈q4,uM (k3 ((-s/s₀)*t))∈closedBall (0:a7) R:=λt _=>by
    rw[mem_closedBall,dist_zero_right];exact(ContinuousMap.norm_coe_le_norm uM _).trans (by unfold R;linarith[le_max_right ‖w‖ ‖uM‖])
   have wz:0<=-s:=neg_nonneg.mpr hs.2;have bs:MapsTo (λr:ℝ=>(-s/s₀)*r) q4 q4:=λr hr=>
    ⟨mul_nonneg (div_nonneg wz s9.le) hr.1,by
     have:-s/s₀<=1:=(div_le_one s9).mpr (by linarith[hs.1]);nlinarith[hr.1,hr.2]⟩
   have jE:∀t∈q4,HasDerivWithinAt (λr:ℝ=>uM (k3 ((-s/s₀)*r))) (s•vf (uM (k3 ((-s/s₀)*t)))) q4 t:=by
    intro t ht;have w3:HasDerivWithinAt (λr:ℝ=>(-s/s₀)*r) (-s/s₀) q4 t:=by
     simpa using((hasDerivAt_id' t).const_mul (-s/s₀)).hasDerivWithinAt
    have hcomp:=HasDerivWithinAt.scomp t (fz ((-s/s₀)*t) (bs ht)) w3 bs;have P4:(-s/s₀)•(-s₀•vf (uM (k3 ((-s/s₀)*t))))=s•vf (uM (k3 ((-s/s₀)*t))):=by
     rw[smul_smul,mul_neg,div_mul_cancel₀ _ s9.ne',neg_neg]
    exact hcomp.congr_deriv P4
   have G5:=ODE_solution_unique_of_mem_Icc_right (a:=0) (b:=1) (v:=λ_ y=>s•vf y) (s:=λ_=>closedBall (0:a7) R) (K:=‖s‖₊ *K) (f:=λr=>uM (k3 ((-s/s₀)*r))) (g:=λr=>w (k3 r)) (λ_ _=>nM hK) ((uM.continuous.comp T8).comp (continuous_const.mul continuous_id) |>.continuousOn) (λt ht=>(jE t ⟨ht.1,ht.2.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))) (λt ht=>jD t ⟨ht.1,ht.2.le⟩) ((w.continuous.comp T8).continuousOn) (λt ht=>(jB t ⟨ht.1,ht.2.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))) (λt ht=>jC t ⟨ht.1,ht.2.le⟩) (by
     rw[mul_zero,aU,wy,jA])
    (right_mem_Icc.mpr zero_le_one)
   change uM (k3 ((-s/s₀)*1))=w (k3 1)at G5;rw[mul_one,j3]at G5;exact G5.symm
  have dZ:MapsTo (λr:ℝ=>r/s₀) (Icc 0 s₀) q4:=λr hr=>
   ⟨div_nonneg hr.1 s9.le,(div_le_one s9).mpr hr.2⟩
  have dc:MapsTo (λr:ℝ=>-r/s₀) (Icc (-s₀) 0) q4:=λr hr=>
   ⟨div_nonneg (neg_nonneg.mpr hr.2) s9.le,(div_le_one s9).mpr (by linarith[hr.1])⟩
  intro s hs;rw[mem_ball,dist_zero_right,Real.norm_eq_abs,abs_lt]at hs;have dd:s<s₀:=by unfold s₀;linarith[hs.2]
  have de:-s₀<s:=by unfold s₀;linarith[hs.1]
  rcases lt_trichotomy s 0 with E6 | rfl | j7
  ·have w3:HasDerivWithinAt (λr:ℝ=>-r/s₀) (-1/s₀) (Icc (-s₀) 0) s:=by
    simpa using((hasDerivAt_id' s).neg.div_const s₀).hasDerivWithinAt
   have hd:=HasDerivWithinAt.scomp s (fz (-s/s₀) (dc ⟨de.le,E6.le⟩)) w3 dc;have X3:HasDerivWithinAt (λt=>ψ (t,z)) (vf (ψ (s,z))) (Icc (-s₀) 0) s:=by
    refine(hd.congr (λr hr=>aW r hr) (aW s ⟨de.le,E6.le⟩)).congr_deriv ?_;rw[<-aW s ⟨de.le,E6.le⟩,smul_smul];have:(-1/s₀)*-s₀=1:=by field_simp[s9.ne']
    rw[this,one_smul]
   exact X3.hasDerivAt (Icc_mem_nhds de E6)
  ·have Y0:HasDerivWithinAt (λt=>ψ (t,z)) (vf (ψ (0,z))) (Ici 0) 0:=by
    have w3:HasDerivWithinAt (λr:ℝ=>r/s₀) (1/s₀) (Icc 0 s₀) 0:=by
     simpa using((hasDerivAt_id' (0:ℝ)).div_const s₀).hasDerivWithinAt
    have B9:=HasDerivWithinAt.scomp 0 (fy (0/s₀) (dZ ⟨le_rfl,s9.le⟩)) w3 dZ;have bR:HasDerivWithinAt (λt=>ψ (t,z)) (vf (ψ (0,z))) (Icc 0 s₀) 0:=by
     refine(B9.congr (λr hr=>aV r hr) (aV 0 ⟨le_rfl,s9.le⟩)).congr_deriv ?_;rw[<-aV 0 ⟨le_rfl,s9.le⟩,smul_smul];have:(1/s₀)*s₀=1:=by field_simp[s9.ne']
     rw[this,one_smul]
    exact bR.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE s9)
   have xA:HasDerivWithinAt (λt=>ψ (t,z)) (vf (ψ (0,z))) (Iic 0) 0:=by
    have w3:HasDerivWithinAt (λr:ℝ=>-r/s₀) (-1/s₀) (Icc (-s₀) 0) 0:=by
     simpa using((hasDerivAt_id' (0:ℝ)).neg.div_const s₀).hasDerivWithinAt
    have B9:=HasDerivWithinAt.scomp 0 (fz (-0/s₀) (dc ⟨by linarith,le_rfl⟩)) w3 dc;have bR:HasDerivWithinAt (λt=>ψ (t,z)) (vf (ψ (0,z))) (Icc (-s₀) 0) 0:=by
     refine(B9.congr (λr hr=>aW r hr) (aW 0 ⟨by linarith,le_rfl⟩)).congr_deriv ?_;rw[<-aW 0 ⟨by linarith,le_rfl⟩,smul_smul];have:(-1/s₀)*-s₀=1:=by field_simp[s9.ne']
     rw[this,one_smul]
    exact bR.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (neg_lt_zero.mpr s9))
   have nS:=xA.union Y0;rw[Iic_union_Ici]at nS;exact hasDerivWithinAt_univ.mp nS
  ·have w3:HasDerivWithinAt (λr:ℝ=>r/s₀) (1/s₀) (Icc 0 s₀) s:=by
    simpa using((hasDerivAt_id' s).div_const s₀).hasDerivWithinAt
   have hd:=HasDerivWithinAt.scomp s (fy (s/s₀) (dZ ⟨j7.le,dd.le⟩)) w3 dZ;have X3:HasDerivWithinAt (λt=>ψ (t,z)) (vf (ψ (s,z))) (Icc 0 s₀) s:=by
    refine(hd.congr (λr hr=>aV r hr) (aV s ⟨j7.le,dd.le⟩)).congr_deriv ?_;rw[<-aV s ⟨j7.le,dd.le⟩,smul_smul];have:(1/s₀)*s₀=1:=by field_simp[s9.ne']
    rw[this,one_smul]
   exact X3.hasDerivAt (Icc_mem_nhds j7 dd)
lemma df{a b:ℝ}{f:ℝ->ℝ} (hf:∀t∈Icc a b,HasDerivWithinAt f 0 (Icc a b) t) {x y:ℝ}(hx:x∈Icc a b)(hy:y∈Icc a b):f x=f y:=by
 rcases eq_or_lt_of_le (hx.1.trans hx.2)with hab | hab
 ·subst hab;have E1:x=a:=le_antisymm hx.2 hx.1;have N8:y=a:=le_antisymm hy.2 hy.1;rw[E1,N8]
 ·exact(convex_Icc a b).is_const_of_fderivWithin_eq_zero (λt ht=>(hf t ht).differentiableWithinAt) (λt ht=>by
    rw[(hf t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hab t ht)];ext;simp)
   hx hy
def U0 (T:ℝ) (z:a7):ℝ:=
 let E:=j0 z+1;let X:=‖z‖+2*T*E
 ‖z‖+(2*T+1)*E*(1+X^2)
lemma nT{T₁ T₂:ℝ}(hT1:0<=T₁)(jF:T₁<=T₂)(z:a7):U0 T₁ z<=U0 T₂ z:=by
 unfold U0;have hE:0<=j0 z+1:=by linarith[X7 z]
 have hX1:0<=‖z‖+2*T₁*(j0 z+1):=by positivity
 have af8:‖z‖+2*T₁*(j0 z+1)<=‖z‖+2*T₂*(j0 z+1):=by nlinarith
 have p2:(‖z‖+2*T₁*(j0 z+1))^2<=(‖z‖+2*T₂*(j0 z+1))^2:=by nlinarith
 have h1:1+(‖z‖+2*T₁*(j0 z+1))^2<=1+(‖z‖+2*T₂*(j0 z+1))^2:=by linarith
 have h2:(2*T₁+1)*(j0 z+1)<=(2*T₂+1)*(j0 z+1):=by nlinarith
 have h3:0<=(2*T₁+1)*(j0 z+1):=by positivity
 have h4:0<=1+(‖z‖+2*T₂*(j0 z+1))^2:=by positivity
 nlinarith
lemma dg{a b:ℝ}(ha:a<=0)(hb:0<=b){γ:ℝ->a7} (nU:∀t∈Icc a b,HasDerivWithinAt γ (vf (γ t)) (Icc a b) t):∀t∈Icc a b,(γ t).2 1=(γ 0).2 1∧(γ t).2 2=(γ 0).2 2∧(γ t).2 3=(γ 0).2 3∧j0 (γ t)=j0 (γ 0)∧‖γ t‖<=U0 (b-a) (γ 0):=by
 have aX:(0:ℝ)∈Icc a b:=⟨ha,hb⟩;have jG (i:Fin 4) (t:ℝ) (ht:t∈Icc a b):HasDerivWithinAt (λs=>(γ s).1 i) ((vf (γ t)).1 i) (Icc a b) t:=((ContinuousLinearMap.proj (R:=ℝ) (φ:=λ_:Fin 4=>ℝ) i).comp (ContinuousLinearMap.fst ℝ Engel Engel)).hasFDerivAt.comp_hasDerivWithinAt t (nU t ht);have Y1 (i:Fin 4) (t:ℝ) (ht:t∈Icc a b):HasDerivWithinAt (λs=>(γ s).2 i) ((vf (γ t)).2 i) (Icc a b) t:=((ContinuousLinearMap.proj (R:=ℝ) (φ:=λ_:Fin 4=>ℝ) i).comp (ContinuousLinearMap.snd ℝ Engel Engel)).hasFDerivAt.comp_hasDerivWithinAt t (nU t ht);have j3:∀t∈Icc a b,(γ t).2 1=(γ 0).2 1:=λt ht=>
  df (λs hs=>by simpa[vf]using Y1 1 s hs) ht aX
 have k0:∀t∈Icc a b,(γ t).2 2=(γ 0).2 2:=λt ht=>
  df (λs hs=>by simpa[vf]using Y1 2 s hs) ht aX
 have m7:∀t∈Icc a b,(γ t).2 3=(γ 0).2 3:=λt ht=>
  df (λs hs=>by simpa[vf]using Y1 3 s hs) ht aX
 have jH:∀t∈Icc a b,j0 (γ t)=j0 (γ 0):=by
  have hd:∀t∈Icc a b,HasDerivWithinAt (λs=>j0 (γ s)) 0 (Icc a b) t:=by
   intro t ht;have hx:=jG 0 t ht;have h1:HasDerivWithinAt (λs=>(γ s).2 1) 0 (Icc a b) t:=by simpa[vf]using Y1 1 t ht
   have h2:HasDerivWithinAt (λs=>(γ s).2 2) 0 (Icc a b) t:=by simpa[vf]using Y1 2 t ht
   have h3:HasDerivWithinAt (λs=>(γ s).2 3) 0 (Icc a b) t:=by simpa[vf]using Y1 3 t ht
   have hP:HasDerivWithinAt (λs=>b9 ((γ s).2 1) ((γ s).2 2) ((γ s).2 3) ((γ s).1 0)) (((vf (γ t)).1 0)*((γ t).2 2+(γ t).1 0*(γ t).2 3)) (Icc a b) t:=by
    have hc:=(h1.add (hx.mul h2)).add (((hx.pow 2).mul h3).div_const 2);refine hc.congr_deriv ?_;simp only[zero_add,mul_zero,add_zero];ring
   have v8:=((Y1 0 t ht).pow 2).add (hP.pow 2);refine v8.congr_deriv ?_;simp only[vf,Matrix.cons_val_zero];ring
  intro t ht;exact df hd ht aX
 have hE:0<=j0 (γ 0):=X7 (γ 0);have hT:0<=b-a:=by linarith
 have jI:∀t∈Icc a b,|(γ t).2 0|<=j0 (γ 0)+1:=λt ht=>by
  have p2:(γ t).2 0^2<=j0 (γ 0):=by
   rw[<-jH t ht];exact le_add_of_nonneg_right (sq_nonneg _)
  rw[abs_le];constructor<;>nlinarith
 have xB:∀t∈Icc a b,|b9 ((γ t).2 1) ((γ t).2 2) ((γ t).2 3) ((γ t).1 0)|<=j0 (γ 0)+1:=λt ht=>by
   have p2:b9 ((γ t).2 1) ((γ t).2 2) ((γ t).2 3) ((γ t).1 0)^2<=j0 (γ 0):=by
    rw[<-jH t ht];exact le_add_of_nonneg_left (sq_nonneg _)
   rw[abs_le];constructor<;>nlinarith
 have xC:∀t∈Icc a b,|(γ t).1 0|<=‖γ 0‖+2*(b-a)*(j0 (γ 0)+1):=by
  intro t ht;have P5:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s:=Icc a b) (f:=λs=>(γ s).1 0) (f':=λs=>(vf (γ s)).1 0) (C:=2*(j0 (γ 0)+1)) (λs hs=>jG 0 s hs) (λs hs=>by
    change |-2*(γ s).2 0|<=_
    rw[abs_mul,abs_neg,abs_of_pos (by norm_num:(0:ℝ)<2)];linarith[jI s hs])
   (convex_Icc a b) aX ht
  rw[Real.norm_eq_abs,Real.norm_eq_abs,sub_zero]at P5;have xD: |t|<=b-a:=by rw[abs_le];constructor<;>linarith[ht.1,ht.2]
  have dh: |(γ 0).1 0|<=‖γ 0‖:=(norm_le_pi_norm (γ 0).1 0).trans (le_max_left _ _)
  have h1:=abs_sub_abs_le_abs_sub ((γ t).1 0) ((γ 0).1 0);nlinarith[hE]
 intro t ht;refine⟨j3 t ht,k0 t ht,m7 t ht,jH t ht,?_⟩;let E:=j0 (γ 0)+1;let X:=‖γ 0‖+2*(b-a)*E;have af9:1<=E:=by unfold E;linarith
 have ag0:0<=X:=by unfold X;positivity
 rw[Prod.norm_def];refine max_le ?_ ?_
 ·rw[pi_norm_le_iff_of_nonneg (by unfold U0;positivity)];intro i;rw[Real.norm_eq_abs];have fK:∀s∈Icc a b,‖(vf (γ s)).1 i‖<=2*E*(1+X^2):=by
   intro s hs;rw[Real.norm_eq_abs];have hxs: |(γ s).1 0|<=X:=xC s hs
   have ag2:(γ s).1 0^2<=X^2:=by nlinarith[abs_nonneg ((γ s).1 0),sq_abs ((γ s).1 0)]
   have hPs: |b9 ((γ s).2 1) ((γ s).2 2) ((γ s).2 3) ((γ s).1 0)|<=E:=xB s hs
   fin_cases i
   ·change |-2*(γ s).2 0|<=_
    rw[abs_mul,abs_neg,abs_of_pos (by norm_num:(0:ℝ)<2)];nlinarith[jI s hs,sq_nonneg X]
   ·change |-2*b9 _ _ _ _|<=_
    rw[abs_mul,abs_neg,abs_of_pos (by norm_num:(0:ℝ)<2)];nlinarith[sq_nonneg X]
   ·change |-2*b9 _ _ _ _*(γ s).1 0|<=_
    rw[abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num:(0:ℝ)<2)];have: |(γ s).1 0|<=1+X^2:=by nlinarith[sq_nonneg (X-1)]
    nlinarith[abs_nonneg (b9 ((γ s).2 1) ((γ s).2 2) ((γ s).2 3) ((γ s).1 0))]
   ·change |-b9 _ _ _ _*(γ s).1 0^2|<=_
    rw[abs_mul,abs_neg,abs_of_nonneg (sq_nonneg ((γ s).1 0))];nlinarith[abs_nonneg (b9 ((γ s).2 1) ((γ s).2 2) ((γ s).2 3) ((γ s).1 0))]
  have P5:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s:=Icc a b) (f:=λs=>(γ s).1 i) (f':=λs=>(vf (γ s)).1 i) (C:=2*E*(1+X^2)) (λs hs=>jG i s hs) fK (convex_Icc a b) aX ht;rw[Real.norm_eq_abs,Real.norm_eq_abs,sub_zero]at P5;have xD: |t|<=b-a:=by rw[abs_le];constructor<;>linarith[ht.1,ht.2]
  have dh: |(γ 0).1 i|<=‖γ 0‖:=(norm_le_pi_norm (γ 0).1 i).trans (le_max_left _ _)
  have h1:=abs_sub_abs_le_abs_sub ((γ t).1 i) ((γ 0).1 i);change |(γ t).1 i|<=‖γ 0‖+(2*(b-a)+1)*E*(1+X^2)
  have hmul:2*E*(1+X^2)*|t|<=2*(b-a)*E*(1+X^2):=by
   have:0<=2*E*(1+X^2):=by positivity
   nlinarith
  have jJ:0<=E*(1+X^2):=by positivity
  linarith
 ·rw[pi_norm_le_iff_of_nonneg (by unfold U0;positivity)];intro i;rw[Real.norm_eq_abs];have jJ:0<=(2*(b-a)+1)*E*(1+X^2):=by positivity
  have ag4:E<=(2*(b-a)+1)*E*(1+X^2):=by
   have h1:1<=2*(b-a)+1:=by linarith
   have h2:1<=1+X^2:=by nlinarith
   have jF:1<=(2*(b-a)+1)*(1+X^2):=by nlinarith
   nlinarith
  change |(γ t).2 i|<=‖γ 0‖+(2*(b-a)+1)*E*(1+X^2)
  fin_cases i
  ·have:=jI t ht;change |(γ t).2 0|<=‖γ 0‖+(2*(b-a)+1)*E*(1+X^2)
   linarith[norm_nonneg (γ 0)]
  ·have dh: |(γ 0).2 1|<=‖γ 0‖:=(norm_le_pi_norm (γ 0).2 1).trans (le_max_right _ _)
   change |(γ t).2 1|<=‖γ 0‖+(2*(b-a)+1)*E*(1+X^2)
   rw[j3 t ht];linarith
  ·have dh: |(γ 0).2 2|<=‖γ 0‖:=(norm_le_pi_norm (γ 0).2 2).trans (le_max_right _ _)
   change |(γ t).2 2|<=‖γ 0‖+(2*(b-a)+1)*E*(1+X^2)
   rw[k0 t ht];linarith
  ·have dh: |(γ 0).2 3|<=‖γ 0‖:=(norm_le_pi_norm (γ 0).2 3).trans (le_max_right _ _)
   change |(γ t).2 3|<=‖γ 0‖+(2*(b-a)+1)*E*(1+X^2)
   rw[m7 t ht];linarith
lemma jK{a b:ℝ}(ha:a<=0)(hb:0<=b){γ₁ γ₂:ℝ->a7} (h1:∀t∈Icc a b,HasDerivWithinAt γ₁ (vf (γ₁ t)) (Icc a b) t) (h2:∀t∈Icc a b,HasDerivWithinAt γ₂ (vf (γ₂ t)) (Icc a b) t) (h0:γ₁ 0=γ₂ 0):∀t∈Icc a b,γ₁ t=γ₂ t:=by
 let R:ℝ:=U0 (b-a) (γ₁ 0)+1;obtain⟨K,hK⟩:=fu R;have di:∀t∈Icc a b,γ₁ t∈closedBall (0:a7) R:=λt ht=>by
  rw[mem_closedBall,dist_zero_right];exact((dg ha hb h1 t ht).2.2.2.2).trans (by unfold R;linarith)
 have nV:∀t∈Icc a b,γ₂ t∈closedBall (0:a7) R:=λt ht=>by
  rw[mem_closedBall,dist_zero_right];have h:=(dg ha hb h2 t ht).2.2.2.2;rw[<-h0]at h;exact h.trans (by unfold R;linarith)
 intro t ht;rcases le_total t 0 with e5 | Y2
 ·have h9:Icc a 0⊆Icc a b:=Icc_subset_Icc_right hb;exact ODE_solution_unique_of_mem_Icc_left (a:=a) (b:=0) (v:=λ_ y=>vf y) (s:=λ_=>closedBall (0:a7) R) (K:=K) (λ_ _=>hK) (λs hs=>(h1 s (h9 hs)).continuousWithinAt.mono h9) (λs hs=>((h1 s (h9 ⟨hs.1.le,hs.2⟩)).mono h9).mono_of_mem_nhdsWithin (Filter.mem_of_superset (Icc_mem_nhdsLE hs.1) (Icc_subset_Icc_right hs.2))) (λs hs=>di s (h9 ⟨hs.1.le,hs.2⟩)) (λs hs=>(h2 s (h9 hs)).continuousWithinAt.mono h9) (λs hs=>((h2 s (h9 ⟨hs.1.le,hs.2⟩)).mono h9).mono_of_mem_nhdsWithin (Filter.mem_of_superset (Icc_mem_nhdsLE hs.1) (Icc_subset_Icc_right hs.2))) (λs hs=>nV s (h9 ⟨hs.1.le,hs.2⟩)) h0 ⟨ht.1,e5⟩
 ·have h9:Icc 0 b⊆Icc a b:=Icc_subset_Icc_left ha;exact ODE_solution_unique_of_mem_Icc_right (a:=0) (b:=b) (v:=λ_ y=>vf y) (s:=λ_=>closedBall (0:a7) R) (K:=K) (λ_ _=>hK) (λs hs=>(h1 s (h9 hs)).continuousWithinAt.mono h9) (λs hs=>((h1 s (h9 ⟨hs.1,hs.2.le⟩)).mono h9).mono_of_mem_nhdsWithin (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))) (λs hs=>di s (h9 ⟨hs.1,hs.2.le⟩)) (λs hs=>(h2 s (h9 hs)).continuousWithinAt.mono h9) (λs hs=>((h2 s (h9 ⟨hs.1,hs.2.le⟩)).mono h9).mono_of_mem_nhdsWithin (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))) (λs hs=>nV s (h9 ⟨hs.1,hs.2.le⟩)) h0 ⟨Y2,ht.2⟩
lemma xE(R:ℝ):∃τ:ℝ,0<τ∧ ∀y∈closedBall (0:a7) R,∃γ:ℝ->a7,γ 0=y∧ ∀s∈Icc (-τ) τ,HasDerivAt γ (vf (γ s)) s:=by
 choose δ ψ z4 _ J4 using nR;have bZ:closedBall (0:a7) R⊆ ⋃ w:a7,ball w (δ w):=λy _=>mem_iUnion.mpr ⟨y,mem_ball_self (z4 y)⟩
 obtain⟨S,hS⟩:=(isCompact_closedBall (0:a7) R).elim_finite_subcover (λw=>ball w (δ w)) (λ_=>isOpen_ball) bZ;by_cases G6:S.Nonempty
 ·let τ:ℝ:=(S.inf' G6 δ)/2;have bt:0<τ:=by
   unfold τ;have:0<S.inf' G6 δ:=(Finset.lt_inf'_iff G6).mpr λw _=>z4 w
   linarith
  refine⟨τ,bt,λy hy=>?_⟩;have N8:=hS hy;simp only[mem_iUnion,exists_prop]at N8;obtain⟨w,jL,dj⟩:=N8;have jM:τ<δ w:=by
   have h1:S.inf' G6 δ<=δ w:=Finset.inf'_le δ jL;have h2:0<S.inf' G6 δ:=(Finset.lt_inf'_iff G6).mpr λu _=>z4 u
   unfold τ;linarith
  refine⟨λs=>ψ w (s,y),(J4 w y dj).1,λs hs=>(J4 w y dj).2 s ?_⟩;rw[mem_ball,dist_zero_right,Real.norm_eq_abs];exact(abs_le.mpr hs).trans_lt jM
 ·rw[Finset.not_nonempty_iff_eq_empty]at G6;refine⟨1,zero_lt_one,λy hy=>?_⟩;have:=hS hy;simp[G6]at this
lemma jN{a c b:ℝ}(a9:a<=c)(U1:c<=b){f g:ℝ->a7} (hf:∀t∈Icc a c,HasDerivWithinAt f (vf (f t)) (Icc a c) t) (hg:∀t∈Icc c b,HasDerivWithinAt g (vf (g t)) (Icc c b) t) (heq:f c=g c):
 let h:=λt=>if t<=c then f t else g t
 (∀t∈Icc a c,h t=f t)∧(∀t∈Icc c b,h t=g t)∧
 ∀t∈Icc a b,HasDerivWithinAt h (vf (h t)) (Icc a b) t:=by
 intro h;have hL:∀t∈Icc a c,h t=f t:=λt ht=>if_pos ht.2
 have hR:∀t∈Icc c b,h t=g t:=λt ht=>by
  dsimp only[h]
  split_ifs with e5
  ·have:t=c:=le_antisymm e5 ht.1;rw[this,heq]
  ·rfl
 refine⟨hL,hR,λt ht=>?_⟩;rcases lt_trichotomy t c with q8 | xF | aY
 ·have k7:Icc a c∈𝓝[Icc a b] t:=mem_nhdsWithin.mpr ⟨Iio c,isOpen_Iio,q8,λs hs=>⟨hs.2.1,hs.1.le⟩⟩;have h1:=(hf t ⟨ht.1,q8.le⟩).congr (λs hs=>hL s hs) (hL t ⟨ht.1,q8.le⟩);rw[<-hL t ⟨ht.1,q8.le⟩]at h1;exact h1.mono_of_mem_nhdsWithin k7
 ·subst xF;have h1:HasDerivWithinAt h (vf (h t)) (Icc a t) t:=by
   have hh:=(hf t ⟨a9,le_rfl⟩).congr (λs hs=>hL s hs) (hL t ⟨a9,le_rfl⟩);rwa [<-hL t ⟨a9,le_rfl⟩]at hh
  have h2:HasDerivWithinAt h (vf (h t)) (Icc t b) t:=by
   have hh:=(hg t ⟨le_rfl,U1⟩).congr (λs hs=>hR s hs) (hR t ⟨le_rfl,U1⟩);rwa [<-hR t ⟨le_rfl,U1⟩]at hh
  have xG:Icc a t∪Icc t b=Icc a b:=Icc_union_Icc_eq_Icc a9 U1;rw[<-xG];exact h1.union h2
 ·have k7:Icc c b∈𝓝[Icc a b] t:=mem_nhdsWithin.mpr ⟨Ioi c,isOpen_Ioi,aY,λs hs=>⟨hs.1.le,hs.2.2⟩⟩;have h1:=(hg t ⟨aY.le,ht.2⟩).congr (λs hs=>hR s hs) (hR t ⟨aY.le,ht.2⟩);rw[<-hR t ⟨aY.le,ht.2⟩]at h1;exact h1.mono_of_mem_nhdsWithin k7
lemma nW{f:ℝ->a7}{v:a7}{x:ℝ}:HasDerivWithinAt f v {x} x:=by
 rw[hasDerivWithinAt_iff_tendsto_slope];simp
lemma xH(z:a7)(T:ℝ)(hT:0<=T):∃γ:ℝ->a7,γ 0=z∧ ∀t∈Icc (-T) T,HasDerivWithinAt γ (vf (γ t)) (Icc (-T) T) t:=by
 let R:=U0 (2*T) z+1;obtain⟨τ,bt,aZ⟩:=xE R;have xI:∀n:ℕ,∃γ:ℝ->a7,γ 0=z∧ ∀t∈Icc (0:ℝ) (min T ((n:ℝ)*τ)),HasDerivWithinAt γ (vf (γ t)) (Icc 0 (min T ((n:ℝ)*τ))) t:=by
  intro n
  induction n with
  | zero=>
   refine⟨λ_=>z,rfl,λt ht=>?_⟩;simp only[Nat.cast_zero,zero_mul,min_eq_right hT,Icc_self,mem_singleton_iff]at ht ⊢;subst ht;exact nW
  | succ m ih=>
   obtain⟨γ₁,bu,bw⟩:=ih;let c:=min T ((m:ℝ)*τ);let b:=min T (((m+1:ℕ):ℝ)*τ);have z5:0<=c:=le_min hT (by positivity);have U1:c<=b:=min_le_min_left T (by push_cast;linarith)
   have xJ:b-c<=τ:=by
    unfold b c;by_cases h1:(m:ℝ)*τ<=T
    ·have h2:min T (((m+1:ℕ):ℝ)*τ)<=((m+1:ℕ):ℝ)*τ:=min_le_right _ _;rw[min_eq_right h1];push_cast at h2 ⊢;linarith
    ·have t9:T<=(m:ℝ)*τ:=le_of_not_ge h1;have h2:T<=((m+1:ℕ):ℝ)*τ:=by push_cast;linarith
     rw[min_eq_left t9,min_eq_left h2];linarith
   have jO:γ₁ c∈closedBall (0:a7) R:=by
    rw[mem_closedBall,dist_zero_right];have h1:=(dg le_rfl z5 bw c ⟨z5,le_rfl⟩).2.2.2.2;rw[bu,sub_zero]at h1;have jP:c<=2*T:=(min_le_left _ _).trans (by linarith);exact h1.trans ((nT z5 jP z).trans (by unfold R;linarith))
   obtain⟨η,jQ,jR⟩:=aZ (γ₁ c) jO;let γ₂ (t:ℝ):a7:=η (t-c)
   have jS:∀t∈Icc c b,HasDerivWithinAt γ₂ (vf (γ₂ t)) (Icc c b) t:=by
    intro t ht;have hs:t-c∈Icc (-τ) τ:=⟨by linarith[ht.1],by linarith[ht.2]⟩;have hd:=HasDerivAt.scomp t (jR (t-c) hs) ((hasDerivAt_id' t).sub_const c);simpa[γ₂,Function.comp_def]using hd.hasDerivWithinAt
   have heq:γ₁ c=γ₂ c:=by simp[γ₂,jQ]
   obtain⟨hL,_,v8⟩:=jN z5 U1 bw jS heq;exact⟨λt=>if t<=c then γ₁ t else γ₂ t,by rw[hL 0 ⟨le_rfl,z5⟩,bu],v8⟩
 have xK:∀n:ℕ,∃γ:ℝ->a7,γ 0=z∧ ∀t∈Icc (-(min T ((n:ℝ)*τ))) 0,HasDerivWithinAt γ (vf (γ t)) (Icc (-(min T ((n:ℝ)*τ))) 0) t:=by
  intro n
  induction n with
  | zero=>
   refine⟨λ_=>z,rfl,λt ht=>?_⟩;simp only[Nat.cast_zero,zero_mul,min_eq_right hT,neg_zero,Icc_self,mem_singleton_iff]at ht ⊢;subst ht;exact nW
  | succ m ih=>
   obtain⟨γ₁,bu,bw⟩:=ih;let c:=min T ((m:ℝ)*τ);let b:=min T (((m+1:ℕ):ℝ)*τ);have z5:0<=c:=le_min hT (by positivity);have U1:c<=b:=min_le_min_left T (by push_cast;linarith)
   have xJ:b-c<=τ:=by
    unfold b c;by_cases h1:(m:ℝ)*τ<=T
    ·have h2:min T (((m+1:ℕ):ℝ)*τ)<=((m+1:ℕ):ℝ)*τ:=min_le_right _ _;rw[min_eq_right h1];push_cast at h2 ⊢;linarith
    ·have t9:T<=(m:ℝ)*τ:=le_of_not_ge h1;have h2:T<=((m+1:ℕ):ℝ)*τ:=by push_cast;linarith
     rw[min_eq_left t9,min_eq_left h2];linarith
   have jO:γ₁ (-c)∈closedBall (0:a7) R:=by
    rw[mem_closedBall,dist_zero_right];have h1:=(dg (neg_nonpos.mpr z5) le_rfl bw (-c) ⟨le_rfl,neg_nonpos.mpr z5⟩).2.2.2.2;rw[bu,zero_sub,neg_neg]at h1;have jP:c<=2*T:=(min_le_left _ _).trans (by linarith);exact h1.trans ((nT z5 jP z).trans (by unfold R;linarith))
   obtain⟨η,jQ,jR⟩:=aZ (γ₁ (-c)) jO;let γ₂ (t:ℝ):a7:=η (t+c)
   have jS:∀t∈Icc (-b) (-c),HasDerivWithinAt γ₂ (vf (γ₂ t)) (Icc (-b) (-c)) t:=by
    intro t ht;have hs:t+c∈Icc (-τ) τ:=⟨by linarith[ht.1],by linarith[ht.2]⟩;have hd:=HasDerivAt.scomp t (jR (t+c) hs) ((hasDerivAt_id' t).add_const c);simpa[γ₂,Function.comp_def]using hd.hasDerivWithinAt
   have heq:γ₂ (-c)=γ₁ (-c):=by simp[γ₂,jQ]
   obtain⟨_,hR,v8⟩:=jN (neg_le_neg U1) (neg_nonpos.mpr z5) jS bw heq;exact⟨λt=>if t<=-c then γ₂ t else γ₁ t,by rw[hR 0 ⟨neg_nonpos.mpr z5,le_rfl⟩,bu],v8⟩
 let N:ℕ:=Nat.ceil (T/τ);have xL:T<=(N:ℝ)*τ:=(div_le_iff₀ bt).mp (Nat.le_ceil (T/τ));obtain⟨xM,nX,nY⟩:=xI N;obtain⟨xN,xO,nZ⟩:=xK N;rw[min_eq_left xL]at nY nZ;obtain⟨_,hR,v8⟩:=jN (neg_nonpos.mpr hT) hT nZ nY (by rw[xO,nX]);exact⟨λt=>if t<=0 then xN t else xM t,by rw[hR 0 ⟨le_rfl,hT⟩,nX],v8⟩
lemma jT(z:a7):∃γ:ℝ->a7,γ 0=z∧ ∀t:ℝ,HasDerivAt γ (vf (γ t)) t:=by
 choose aa jU jV using λn:ℕ=>xH z (n+1:ℝ) (by positivity);let γ (t:ℝ):a7:=aa (Nat.ceil |t|) t;have na:∀(m n:ℕ),m<=n→∀t∈Icc (-(m+1:ℝ)) (m+1:ℝ),aa m t=aa n t:=by
  intro m n fE t ht;have ag5:(m:ℝ)<=(n:ℝ):=Nat.cast_le.mpr fE;have h9:Icc (-(m+1:ℝ)) (m+1:ℝ)⊆Icc (-(n+1:ℝ)) (n+1:ℝ):=Icc_subset_Icc (by linarith) (by linarith);exact jK (by linarith[Nat.cast_nonneg (α:=ℝ) m]) (by linarith[Nat.cast_nonneg (α:=ℝ) m]) (jV m) (λs hs=>(jV n s (h9 hs)).mono h9) (by rw[jU m,jU n]) t ht
 have dk:∀(n:ℕ) (t:ℝ),|t|<=(n+1:ℝ)->γ t=aa n t:=by
  intro n t ht;let m:=Nat.ceil |t|
  have hm: |t|<=(m+1:ℝ):=(Nat.le_ceil |t|).trans (by linarith)
  rcases le_total m n with e5 | e5
  ·exact na m n e5 t (abs_le.mp hm)
  ·exact(na n m e5 t (abs_le.mp ht)).symm
 refine⟨γ,by rw[dk 0 0 (by simp),jU 0],λt=>?_⟩;let n:=Nat.ceil |t| +1
 have bx: |t| <(n+1:ℝ):=by
  unfold n;push_cast;linarith[Nat.le_ceil |t|]
 have xP:Icc (-(n+1:ℝ)) (n+1:ℝ)∈𝓝 t:=Icc_mem_nhds (by linarith[(abs_lt.mp bx).1]) (by linarith[(abs_lt.mp bx).2]);have hd:HasDerivWithinAt (aa n) (vf (aa n t)) (Icc (-(n+1:ℝ)) (n+1:ℝ)) t:=jV n t (abs_le.mp bx.le);have X3:HasDerivWithinAt γ (vf (γ t)) (Icc (-(n+1:ℝ)) (n+1:ℝ)) t:=by
  rw[dk n t bx.le];exact hd.congr (λs hs=>dk n s (abs_le.mpr hs)) (dk n t bx.le)
 exact X3.hasDerivAt xP
lemma nb{γ₁ γ₂:ℝ->a7} (h1:∀t,HasDerivAt γ₁ (vf (γ₁ t)) t)(h2:∀t,HasDerivAt γ₂ (vf (γ₂ t)) t) (h0:γ₁ 0=γ₂ 0)(t:ℝ):γ₁ t=γ₂ t:=by
 let T:=|t| +1
 exact jK (a:=-T) (b:=T) (by unfold T;linarith[abs_nonneg t]) (by unfold T;linarith[abs_nonneg t]) (λs _=>(h1 s).hasDerivWithinAt) (λs _=>(h2 s).hasDerivWithinAt) h0 t (by unfold T;constructor<;>linarith[le_abs_self t,neg_abs_le t])
def b8 (t:ℝ) (z:a7):a7:=(jT z).choose t
lemma w4(z:a7):b8 0 z=z:=(jT z).choose_spec.1
lemma C0(t:ℝ)(z:a7):HasDerivAt (λs=>b8 s z) (vf (b8 t z)) t:=(jT z).choose_spec.2 t
lemma jW(s t:ℝ)(z:a7):b8 (s+t) z=b8 s (b8 t z):=by
 have h1:∀r,HasDerivAt (λu=>b8 (u+t) z) (vf (b8 (r+t) z)) r:=λr=>by
  have hd:=HasDerivAt.scomp r (C0 (r+t) z) ((hasDerivAt_id' r).add_const t);simpa[Function.comp_def]using hd
 have h2:∀r,HasDerivAt (λu=>b8 u (b8 t z)) (vf (b8 r (b8 t z))) r:=λr=>C0 r (b8 t z)
 exact nb h1 h2 (by simp[w4]) s
lemma ab(t:ℝ)(z:a7):b8 (-t) (b8 t z)=z:=by
 rw[<-jW,neg_add_cancel,w4]
lemma xQ{f6:a7}{δ:ℝ}{ψ:ℝ×a7->a7} (J4:∀z∈ball f6 δ,ψ (0,z)=z∧ ∀s∈ball (0:ℝ) δ,HasDerivAt (λt=>ψ (t,z)) (vf (ψ (s,z))) s) {s:ℝ} (hs:s∈ball (0:ℝ) δ) {z:a7} (hz:z∈ball f6 δ):b8 s z=ψ (s,z):=by
 rw[mem_ball,dist_zero_right,Real.norm_eq_abs]at hs;have h1:∀t∈Icc (-|s|) |s|,HasDerivWithinAt (λu=>b8 u z) (vf (b8 t z)) (Icc (-|s|) |s|) t:=λt _=>(C0 t z).hasDerivWithinAt
 have h2:∀t∈Icc (-|s|) |s|,HasDerivWithinAt (λu=>ψ (u,z)) (vf (ψ (t,z))) (Icc (-|s|) |s|) t:=λt ht=>((J4 z hz).2 t (by
   rw[mem_ball,dist_zero_right,Real.norm_eq_abs];exact(abs_le.mpr ht).trans_lt hs)).hasDerivWithinAt
 exact jK (neg_nonpos.mpr (abs_nonneg s)) (abs_nonneg s) h1 h2 (by rw[w4,(J4 z hz).1]) s ⟨neg_abs_le s,le_abs_self s⟩
lemma w5:ContDiff ℝ ∞ (Function.uncurry b8):=by
 rw[contDiff_iff_contDiffAt];rintro⟨b7,f6⟩;choose δ ψ z4 xR xS using nR;let Γ:Set a7:=(λs=>b8 s f6) '' uIcc 0 b7;have xT:IsCompact Γ:=isCompact_uIcc.image (continuous_iff_continuousAt.mpr λs=>(C0 s f6).continuousAt);have bZ:Γ⊆ ⋃ w:a7,ball w (δ w):=λy _=>mem_iUnion.mpr ⟨y,mem_ball_self (z4 y)⟩
 obtain⟨S,hS⟩:=xT.elim_finite_subcover (λw=>ball w (δ w)) (λ_=>isOpen_ball) bZ;have G6:S.Nonempty:=by
  by_contra h
  rw[Finset.not_nonempty_iff_eq_empty]at h;have h0:f6∈Γ:=⟨0,left_mem_uIcc,w4 f6⟩;have:=hS h0;simp[h]at this
 let τ:ℝ:=S.inf' G6 δ;have bt:0<τ:=(Finset.lt_inf'_iff G6).mpr λw _=>z4 w
 let N:ℕ:=Nat.ceil ((|b7| +1)/τ)+1;have dl:(0:ℝ)<N:=by unfold N;positivity
 have xU: |b7|/(N:ℝ)<τ:=by
  rw[div_lt_iff₀ dl];have h1:(|b7| +1)/τ<=Nat.ceil ((|b7| +1)/τ):=Nat.le_ceil _;have h2: |b7| +1<=(Nat.ceil ((|b7| +1)/τ):ℝ)*τ:=(div_le_iff₀ bt).mp h1
  have hN:(N:ℝ)=(Nat.ceil ((|b7| +1)/τ):ℝ)+1:=by unfold N;push_cast;rfl
  rw[hN,mul_add,mul_one];linarith
 have xV:∀y∈Γ,ContDiffAt ℝ ∞ (Function.uncurry b8) (b7/N,y):=by
  intro y hy;have N8:=hS hy;simp only[mem_iUnion,exists_prop]at N8;obtain⟨w,jL,dj⟩:=N8;have jM:τ<=δ w:=Finset.inf'_le δ jL;have xW:b7/(N:ℝ)∈ball (0:ℝ) (δ w):=by
   rw[mem_ball,dist_zero_right,Real.norm_eq_abs,abs_div,abs_of_pos dl];exact xU.trans_le jM
  have k7:(b7/(N:ℝ),y)∈ball (0:ℝ) (δ w)×ˢ ball w (δ w):=⟨xW,dj⟩;have xX:ContDiffAt ℝ ∞ (ψ w) (b7/(N:ℝ),y):=(xR w).contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds k7);refine xX.congr_of_eventuallyEq ?_;filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds k7]with p hp;exact xQ (xS w) hp.1 hp.2
 have xY:∀k:ℕ,k<=N->ContDiffAt ℝ ∞ (λp:ℝ×a7=>b8 ((k:ℝ)*(p.1/N)) p.2) (b7,f6):=by
  intro k
  induction k with
  | zero=>
   intro _;simp only[Nat.cast_zero,zero_mul,w4];exact contDiffAt_snd
  | succ m ih=>
   intro e5;have xZ:=ih (Nat.le_of_succ_le e5)
   have xa:b8 ((m:ℝ)*(b7/N)) f6∈Γ:=by
    refine⟨(m:ℝ)*(b7/N),?_,rfl⟩;have ag6:0<=(m:ℝ)/N∧(m:ℝ)/N<=1:=⟨by positivity,(div_le_one dl).mpr (by exact_mod_cast Nat.le_of_succ_le e5)⟩;have heq:(m:ℝ)*(b7/N)=((m:ℝ)/N)*b7:=by ring
    rw[heq];rcases le_total 0 b7 with h0 | h0
    ·rw[uIcc_of_le h0];exact⟨by nlinarith,by nlinarith⟩
    ·rw[uIcc_of_ge h0];exact⟨by nlinarith,by nlinarith⟩
   have hcomp:=(xV _ xa).comp (b7,f6) ((contDiffAt_fst.div_const (N:ℝ)).prodMk xZ);refine hcomp.congr_of_eventuallyEq (Eventually.of_forall λp=>?_);change b8 (((m+1:ℕ):ℝ)*(p.1/N)) p.2=b8 (p.1/N) (b8 ((m:ℝ)*(p.1/N)) p.2);rw[<-jW];congr 1;push_cast;ring
 have xb:=xY N le_rfl;refine xb.congr_of_eventuallyEq (Eventually.of_forall λp=>?_);change b8 p.1 p.2=b8 ((N:ℝ)*(p.1/N)) p.2;rw[mul_div_cancel₀ _ dl.ne']
def d6:ℝ:=Real.sqrt (3/2)
def j5:Engel:=![-d6,0,0,0]
def k8:Engel:=![2*d6,0,0,0]
lemma jX:0<d6:=Real.sqrt_pos.mpr (by norm_num)
lemma nc:d6^2=3/2:=Real.sq_sqrt (by norm_num)
lemma nd(t:ℝ):b8 t (0,j5)=(![2*d6*t,0,0,0],![-d6,0,0,0]):=by
 let γ (s:ℝ):a7:=(![2*d6*s,0,0,0],![-d6,0,0,0]);have jY:γ 0=(0,j5):=by
  refine Prod.ext ?_ rfl;ext i;fin_cases i<;>simp[γ]
 have xc:∀s,HasDerivAt γ (vf (γ s)) s:=by
  intro s;have h1:HasDerivAt (λu=>(γ u).1) (vf (γ s)).1 s:=by
   rw[hasDerivAt_pi];intro i;fin_cases i
   ·simpa[γ,vf,b9]using((hasDerivAt_id' s).const_mul (2*d6))
   ·simpa[γ,vf,b9]using hasDerivAt_const s (0:ℝ)
   ·simpa[γ,vf,b9]using hasDerivAt_const s (0:ℝ)
   ·simpa[γ,vf,b9]using hasDerivAt_const s (0:ℝ)
  have h2:HasDerivAt (λu=>(γ u).2) (vf (γ s)).2 s:=by
   rw[hasDerivAt_pi];intro i;fin_cases i<;>simpa[γ,vf,b9]using hasDerivAt_const s _
  exact h1.prodMk h2
 exact nb (λs=>C0 s (0,j5)) xc (by rw[w4,jY]) t
def q1 (p:Engel):Engel:=(b8 1 (0,p)).1
lemma U2:ContDiff ℝ ∞ q1:=contDiff_fst.comp (w5.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
lemma jZ:q1 j5=k8:=by
 unfold q1 k8;rw[nd 1];simp
def t0:Matrix (Fin 4) (Fin 4) ℝ:=
 let a:=2*d6
 !![-2,0,0,0;0,-2,-a,-a^2/3;0,-a,-2*a^2/3,-a^3/4;0,-a^2/3,-a^3/4,-a^4/10]
lemma xd:t0.det=16*(2*d6)^6/8640:=by
 simp[t0,Matrix.det_succ_row_zero,Fin.sum_univ_four,Fin.sum_univ_three,Fin.succAbove];ring
lemma nf:t0.det≠0:=by
 rw[xd];have ha:2*d6≠0:=by linarith[jX]
 exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 6 ha)) (by norm_num)
lemma xe(t:ℝ)(z:a7):b8 t z=z+∫s in(0:ℝ)..t,vf (b8 s z):=by
 have hc:Continuous (λs=>vf (b8 s z)):=E5.continuous.comp (continuous_iff_continuousAt.mpr λs=>(C0 s z).continuousAt);have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt (λs _=>C0 s z) (hc.intervalIntegrable 0 t);rw[w4]at h;rw[h,add_sub_cancel]
def z6 (s:ℝ):a7→L[ℝ] a7:=LinearMap.toContinuousLinearMap
  {toFun:=λd=>
    let P:=b9 (d.2 1) (d.2 2) (d.2 3) (2*d6*s)
    (![-2*d.2 0,-2*P,-2*P*(2*d6*s),-P*(2*d6*s)^2],![0,0,0,0])
   map_add':=λa b=>by
    refine Prod.ext ?_ ?_<;>(ext i;fin_cases i<;>simp[b9]<;>try ring)
   map_smul':=λc a=>by
    refine Prod.ext ?_ ?_<;>(ext i;fin_cases i<;>simp[b9]<;>try ring)}
lemma ng(s:ℝ):HasFDerivAt vf (z6 s) (b8 s (0,j5)):=by
 rw[nd s];let f6:a7:=(![2*d6*s,0,0,0],![-d6,0,0,0]);have J6:HasFDerivAt (λz:a7=>z.1 0) ((ContinuousLinearMap.proj (R:=ℝ) (φ:=λ_:Fin 4=>ℝ) 0).comp (ContinuousLinearMap.fst ℝ Engel Engel)) f6:=((ContinuousLinearMap.proj (R:=ℝ) (φ:=λ_:Fin 4=>ℝ) 0).comp (ContinuousLinearMap.fst ℝ Engel Engel)).hasFDerivAt;have aU:HasFDerivAt (λz:a7=>z.2 0) ((ContinuousLinearMap.proj (R:=ℝ) (φ:=λ_:Fin 4=>ℝ) 0).comp (ContinuousLinearMap.snd ℝ Engel Engel)) f6:=((ContinuousLinearMap.proj (R:=ℝ) (φ:=λ_:Fin 4=>ℝ) 0).comp (ContinuousLinearMap.snd ℝ Engel Engel)).hasFDerivAt;have j3:HasFDerivAt (λz:a7=>z.2 1) ((ContinuousLinearMap.proj (R:=ℝ) (φ:=λ_:Fin 4=>ℝ) 1).comp (ContinuousLinearMap.snd ℝ Engel Engel)) f6:=((ContinuousLinearMap.proj (R:=ℝ) (φ:=λ_:Fin 4=>ℝ) 1).comp (ContinuousLinearMap.snd ℝ Engel Engel)).hasFDerivAt;have k0:HasFDerivAt (λz:a7=>z.2 2) ((ContinuousLinearMap.proj (R:=ℝ) (φ:=λ_:Fin 4=>ℝ) 2).comp (ContinuousLinearMap.snd ℝ Engel Engel)) f6:=((ContinuousLinearMap.proj (R:=ℝ) (φ:=λ_:Fin 4=>ℝ) 2).comp (ContinuousLinearMap.snd ℝ Engel Engel)).hasFDerivAt;have m7:HasFDerivAt (λz:a7=>z.2 3) ((ContinuousLinearMap.proj (R:=ℝ) (φ:=λ_:Fin 4=>ℝ) 3).comp (ContinuousLinearMap.snd ℝ Engel Engel)) f6:=((ContinuousLinearMap.proj (R:=ℝ) (φ:=λ_:Fin 4=>ℝ) 3).comp (ContinuousLinearMap.snd ℝ Engel Engel)).hasFDerivAt;let LP:a7→L[ℝ] ℝ:=LinearMap.toContinuousLinearMap
  {toFun:=λd:a7=>b9 (d.2 1) (d.2 2) (d.2 3) (2*d6*s)
   map_add':=λa b=>by simp[b9];ring
   map_smul':=λc a=>by simp[b9];ring}
 have hP:HasFDerivAt (λz:a7=>b9 (z.2 1) (z.2 2) (z.2 3) (z.1 0)) LP f6:=by
  have dm:=(j3.add (J6.mul k0)).add (((J6.pow 2).mul m7).const_mul (1/2:ℝ));have hfn:(λz:a7=>z.2 1+z.1 0*z.2 2+1/2*(z.1 0^2*z.2 3))=λz=>b9 (z.2 1) (z.2 2) (z.2 3) (z.1 0):=by
   funext z;unfold b9;ring
  have xf:HasFDerivAt (λz:a7=>b9 (z.2 1) (z.2 2) (z.2 3) (z.1 0)) _ f6:=dm.congr_of_eventuallyEq (Eventually.of_forall λz=>by
    simp only[Pi.add_apply,Pi.mul_apply,b9];ring)
  refine xf.congr_fderiv ?_;refine ContinuousLinearMap.ext λd=>?_;simp[LP,f6,b9];ring
 have hP0:b9 (f6.2 1) (f6.2 2) (f6.2 3) (f6.1 0)=0:=by simp[f6,b9]
 have h1:HasFDerivAt (λz:a7=>(vf z).1) (ContinuousLinearMap.pi λi:Fin 4=>
   (ContinuousLinearMap.proj (R:=ℝ) (φ:=λ_:Fin 4=>ℝ) i).comp ((ContinuousLinearMap.fst ℝ Engel Engel).comp (z6 s))) f6:=by
  rw[hasFDerivAt_pi];intro i;fin_cases i
  ·refine(aU.const_mul (-2)).congr_fderiv (ContinuousLinearMap.ext λd=>?_);simp[z6]
  ·refine(hP.const_mul (-2)).congr_fderiv (ContinuousLinearMap.ext λd=>?_);simp[LP,z6]
  ·refine((hP.const_mul (-2)).mul J6).congr_fderiv (ContinuousLinearMap.ext λd=>?_);simp[LP,z6,b9,f6];ring
  ·refine(hP.neg.mul (J6.pow 2)).congr_fderiv (ContinuousLinearMap.ext λd=>?_);simp[LP,z6,b9,f6];ring
 have h2:HasFDerivAt (λz:a7=>(vf z).2) (ContinuousLinearMap.pi λi:Fin 4=>
   (ContinuousLinearMap.proj (R:=ℝ) (φ:=λ_:Fin 4=>ℝ) i).comp ((ContinuousLinearMap.snd ℝ Engel Engel).comp (z6 s))) f6:=by
  rw[hasFDerivAt_pi];intro i;fin_cases i
  ·refine((hP.const_mul 2).mul (k0.add (J6.mul m7))).congr_fderiv (ContinuousLinearMap.ext λd=>?_);simp[LP,z6,b9,f6]
  ·refine(hasFDerivAt_const (0:ℝ) f6).congr_fderiv (ContinuousLinearMap.ext λd=>?_);simp[z6]
  ·refine(hasFDerivAt_const (0:ℝ) f6).congr_fderiv (ContinuousLinearMap.ext λd=>?_);simp[z6]
  ·refine(hasFDerivAt_const (0:ℝ) f6).congr_fderiv (ContinuousLinearMap.ext λd=>?_);simp[z6]
 have G7:=h1.prodMk h2;have xg:(ContinuousLinearMap.pi λi:Fin 4=>
   (ContinuousLinearMap.proj (R:=ℝ) (φ:=λ_:Fin 4=>ℝ) i).comp ((ContinuousLinearMap.fst ℝ Engel Engel).comp (z6 s))).prod
  (ContinuousLinearMap.pi λi:Fin 4=>
   (ContinuousLinearMap.proj (R:=ℝ) (φ:=λ_:Fin 4=>ℝ) i).comp ((ContinuousLinearMap.snd ℝ Engel Engel).comp (z6 s)))=z6 s:=by
  refine ContinuousLinearMap.ext λd=>Prod.ext ?_ ?_<;>(ext i;rfl)
 rwa [xg]at G7
lemma xh:HasFDerivAt q1 (LinearMap.toContinuousLinearMap (Matrix.toLin' t0)) j5:=by
 let G (s:ℝ) (p:Engel):a7:=b8 s (0,p);have U3:ContDiff ℝ ∞ (Function.uncurry G):=w5.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd));have nh:ContDiff ℝ ∞ (λq:ℝ×Engel=>vf (G q.1 q.2)):=E5.comp U3;have ni:∀s p,fderiv ℝ (G s) p=(fderiv ℝ (Function.uncurry G) (s,p)).comp (ContinuousLinearMap.inr ℝ ℝ Engel):=by
  intro s p;have ja:HasFDerivAt (λx:Engel=>(s,x)) (ContinuousLinearMap.inr ℝ ℝ Engel) p:=by
   have h:=(hasFDerivAt_const (𝕜:=ℝ) s p).prodMk (hasFDerivAt_id (𝕜:=ℝ) p);have heq:(0:Engel→L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Engel)=ContinuousLinearMap.inr ℝ ℝ Engel:=ContinuousLinearMap.ext λw=>Prod.ext rfl rfl
   rwa [heq]at h
  exact((U3.differentiable (by simp) (s,p)).hasFDerivAt.comp p ja).fderiv
 let L (s:ℝ):Engel→L[ℝ] a7:=fderiv ℝ (G s) j5;have xi:Continuous L:=by
  have heq:L=λs=>(fderiv ℝ (Function.uncurry G) (s,j5)).comp (ContinuousLinearMap.inr ℝ ℝ Engel):=funext λs=>ni s j5
  rw[heq];exact((ContinuousLinearMap.compL ℝ Engel (ℝ×Engel) a7).flip (ContinuousLinearMap.inr ℝ ℝ Engel)).continuous.comp ((U3.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const))
 have nj (t:ℝ):L t=ContinuousLinearMap.inr ℝ Engel Engel+∫s in(0:ℝ)..t,(fderiv ℝ vf (G s j5)).comp (L s):=by
  have xj:∀s p,HasFDerivAt (λx=>vf (G s x)) ((fderiv ℝ vf (G s p)).comp (fderiv ℝ (G s) p)) p:=λs p=>
   (E5.differentiable (by simp) _).hasFDerivAt.comp p (((U3.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p).hasFDerivAt)
  have dn:Continuous (λq:ℝ×Engel=>
   (fderiv ℝ vf (G q.1 q.2)).comp (fderiv ℝ (G q.1) q.2)):=by
   have h1:Continuous (λq:ℝ×Engel=>fderiv ℝ vf (G q.1 q.2)):=(E5.continuous_fderiv (by simp)).comp U3.continuous
   have h2:Continuous (λq:ℝ×Engel=>fderiv ℝ (G q.1) q.2):=by
    simp_rw[ni];exact((ContinuousLinearMap.compL ℝ Engel (ℝ×Engel) a7).flip (ContinuousLinearMap.inr ℝ ℝ Engel)).continuous.comp (U3.continuous_fderiv (by simp))
   exact(ContinuousLinearMap.compL ℝ Engel a7 a7).continuous₂.comp (h1.prodMk h2)
  have E7:IsCompact (uIcc (0:ℝ) t×ˢ closedBall j5 1):=isCompact_uIcc.prod (isCompact_closedBall _ _);obtain⟨C,hC⟩:=E7.exists_bound_of_continuousOn dn.continuousOn;have hint:HasFDerivAt (λp=>∫s in(0:ℝ)..t,vf (G s p)) (∫s in(0:ℝ)..t,(fderiv ℝ vf (G s j5)).comp (L s)) j5:=intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (s:=closedBall j5 1) (closedBall_mem_nhds j5 zero_lt_one) (Eventually.of_forall λp=>(nh.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable) ((nh.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 t) ((dn.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable) (ae_of_all _ λs hs p hp=>hC (s,p) ⟨Ioc_subset_Icc_self hs,hp⟩) (intervalIntegrable_const) (ae_of_all _ λs _ p _=>xj s p);have v8:=(ContinuousLinearMap.inr ℝ Engel Engel).hasFDerivAt.add hint;have heq:(λp=>G t p)=((ContinuousLinearMap.inr ℝ Engel Engel:Engel->a7)+λp=>∫s in(0:ℝ)..t,vf (G s p)):=by
   funext p;exact xe t (0,p)
  rw[<-heq]at v8;exact v8.fderiv
 have dq:Continuous (λs=>(fderiv ℝ vf (G s j5)).comp (L s)):=by
  have h1:Continuous (λs:ℝ=>fderiv ℝ vf (G s j5)):=(E5.continuous_fderiv (by simp)).comp (U3.continuous.comp (continuous_id.prodMk (continuous_const (y:=j5))));exact(ContinuousLinearMap.compL ℝ Engel a7 a7).continuous₂.comp (h1.prodMk xi)
 have xk:∀(t:ℝ) (v:Engel),(L t v).2=v:=by
  intro t v;have h:=congrArg (λM:Engel→L[ℝ] a7=>(M v).2) (nj t);have jb:(∫s in(0:ℝ)..t,(fderiv ℝ vf (G s j5)).comp (L s)) v=∫s in(0:ℝ)..t,fderiv ℝ vf (G s j5) (L s v):=((ContinuousLinearMap.apply ℝ a7 v).intervalIntegral_comp_comm (dq.intervalIntegrable 0 t)).symm;have h':(L t v).2=((ContinuousLinearMap.inr ℝ Engel Engel) v+(∫s in(0:ℝ)..t,(fderiv ℝ vf (G s j5)).comp (L s)) v).2:=h;rw[jb]at h';have dW:(∫s in(0:ℝ)..t,fderiv ℝ vf (G s j5) (L s v)).2=∫s in(0:ℝ)..t,(fderiv ℝ vf (G s j5) (L s v)).2:=((ContinuousLinearMap.snd ℝ Engel Engel).intervalIntegral_comp_comm ((dq.clm_apply continuous_const).intervalIntegrable 0 t)).symm;rw[Prod.snd_add,dW]at h';have w6:(λs=>(fderiv ℝ vf (G s j5) (L s v)).2)=λ_=>0:=by
   funext s;rw[(ng s).fderiv];ext i;fin_cases i<;>rfl
  rw[w6,intervalIntegral.integral_zero,add_zero]at h';exact h'
 have xl:fderiv ℝ q1 j5=(ContinuousLinearMap.fst ℝ Engel Engel).comp (L 1):=by
  have xm:ContDiff ℝ ∞ (G 1):=U3.comp ((contDiff_const (c:=(1:ℝ))).prodMk contDiff_id);have hd:=(ContinuousLinearMap.fst ℝ Engel Engel).hasFDerivAt.comp j5 ((xm.differentiable (by simp) j5).hasFDerivAt);exact hd.fderiv
 have xo:HasFDerivAt q1 (fderiv ℝ q1 j5) j5:=(U2.differentiable (by simp) j5).hasFDerivAt;have xp:LinearMap.toContinuousLinearMap (Matrix.toLin' t0)=fderiv ℝ q1 j5:=by
  refine ContinuousLinearMap.ext λv=>?_;rw[xl,ContinuousLinearMap.comp_apply];change(LinearMap.toContinuousLinearMap (Matrix.toLin' t0)) v=(L 1 v).1;have h1:=congrArg (λM:Engel→L[ℝ] a7=>(M v).1) (nj 1);have jb:(∫s in(0:ℝ)..1,(fderiv ℝ vf (G s j5)).comp (L s)) v=∫s in(0:ℝ)..1,fderiv ℝ vf (G s j5) (L s v):=((ContinuousLinearMap.apply ℝ a7 v).intervalIntegral_comp_comm (dq.intervalIntegrable 0 1)).symm;have t9:(L 1 v).1=((ContinuousLinearMap.inr ℝ Engel Engel) v+(∫s in(0:ℝ)..1,(fderiv ℝ vf (G s j5)).comp (L s)) v).1:=h1;rw[jb,Prod.fst_add]at t9;have xq:(∫s in(0:ℝ)..1,fderiv ℝ vf (G s j5) (L s v)).1=∫s in(0:ℝ)..1,(fderiv ℝ vf (G s j5) (L s v)).1:=((ContinuousLinearMap.fst ℝ Engel Engel).intervalIntegral_comp_comm ((dq.clm_apply continuous_const).intervalIntegrable 0 1)).symm;rw[xq]at t9;have h0:(ContinuousLinearMap.inr ℝ Engel Engel v).1=0:=rfl;rw[h0,zero_add]at t9;rw[t9];have G8:∀s:ℝ,(fderiv ℝ vf (G s j5) (L s v)).1=
   let P:=b9 (v 1) (v 2) (v 3) (2*d6*s)
   ![-2*v 0,-2*P,-2*P*(2*d6*s),-P*(2*d6*s)^2]:=by
   intro s;rw[(ng s).fderiv];simp[z6,xk s v]
  simp_rw[G8];ext i;have xr:=((ContinuousLinearMap.proj (R:=ℝ) (φ:=λ_:Fin 4=>ℝ) i).intervalIntegral_comp_comm (μ:=volume) (by
    have hc:Continuous (λs:ℝ=>
     let P:=b9 (v 1) (v 2) (v 3) (2*d6*s)
     (![-2*v 0,-2*P,-2*P*(2*d6*s),-P*(2*d6*s)^2]:Engel)):=by
     refine continuous_pi λj=>?_;fin_cases j<;>(simp[b9];fun_prop)
    exact hc.intervalIntegrable 0 1)).symm
  rw[show(∫s in(0:ℝ)..1,(![-2*v 0,-2*b9 (v 1) (v 2) (v 3) (2*d6*s),-2*b9 (v 1) (v 2) (v 3) (2*d6*s)*(2*d6*s),-b9 (v 1) (v 2) (v 3) (2*d6*s)*(2*d6*s)^2]:Engel)) i=(ContinuousLinearMap.proj (R:=ℝ) (φ:=λ_:Fin 4=>ℝ) i) (∫s in(0:ℝ)..1,(![-2*v 0,-2*b9 (v 1) (v 2) (v 3) (2*d6*s),-2*b9 (v 1) (v 2) (v 3) (2*d6*s)*(2*d6*s),-b9 (v 1) (v 2) (v 3) (2*d6*s)*(2*d6*s)^2]:Engel)) from rfl,xr];have xs:(∫s in(0:ℝ)..1,(1:ℝ))=1:=by simp
  have z7:(∫s in(0:ℝ)..1,s)=1/2:=by
   have h:=integral_pow (a:=(0:ℝ)) (b:=1) 1;simp only[pow_one]at h;rw[h];norm_num
  have x6:(∫s in(0:ℝ)..1,s^2)=1/3:=by rw[integral_pow];norm_num
  have U4:(∫s in(0:ℝ)..1,s^3)=1/4:=by rw[integral_pow];norm_num
  have xt:(∫s in(0:ℝ)..1,s^4)=1/5:=by rw[integral_pow];norm_num
  have xu:(LinearMap.toContinuousLinearMap (Matrix.toLin' t0)) v 0=-2*v 0:=by
   simp[t0,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  have xv:(LinearMap.toContinuousLinearMap (Matrix.toLin' t0)) v 1=-2*v 1+-(2*d6)*v 2+-((2*d6)^2/3)*v 3:=by
   simp[t0,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_four];ring
  have xw:(LinearMap.toContinuousLinearMap (Matrix.toLin' t0)) v 2=-(2*d6)*v 1+-(2*(2*d6)^2/3)*v 2+-((2*d6)^3/4)*v 3:=by
   simp[t0,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_four];ring
  have xx:(LinearMap.toContinuousLinearMap (Matrix.toLin' t0)) v 3=-((2*d6)^2/3)*v 1+-((2*d6)^3/4)*v 2+-((2*d6)^4/10)*v 3:=by
   simp[t0,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_four];ring
  have af:IntervalIntegrable (λs:ℝ=>s) volume 0 1:=continuous_id.intervalIntegrable 0 1;have bz:IntervalIntegrable (λs:ℝ=>s^2) volume 0 1:=(continuous_pow 2).intervalIntegrable 0 1;have jc:IntervalIntegrable (λs:ℝ=>s^3) volume 0 1:=(continuous_pow 3).intervalIntegrable 0 1;have xy:IntervalIntegrable (λs:ℝ=>s^4) volume 0 1:=(continuous_pow 4).intervalIntegrable 0 1;fin_cases i
  ·change(LinearMap.toContinuousLinearMap (Matrix.toLin' t0)) v 0=∫s in(0:ℝ)..1,(-2*v 0);rw[xu];simp
  ·change(LinearMap.toContinuousLinearMap (Matrix.toLin' t0)) v 1=∫s in(0:ℝ)..1,(-2*b9 (v 1) (v 2) (v 3) (2*d6*s));rw[xv];have P6:(λs:ℝ=>-2*b9 (v 1) (v 2) (v 3) (2*d6*s))=λs=>(-2*v 1)*(1:ℝ)+(-4*d6*v 2)*s+(-4*d6^2*v 3)*s^2:=by
    funext s;unfold b9;ring
   rw[P6,intervalIntegral.integral_add ((intervalIntegrable_const.add (af.const_mul _))) (bz.const_mul _),intervalIntegral.integral_add intervalIntegrable_const (af.const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,xs,z7,x6];ring
  ·change(LinearMap.toContinuousLinearMap (Matrix.toLin' t0)) v 2=∫s in(0:ℝ)..1,(-2*b9 (v 1) (v 2) (v 3) (2*d6*s)*(2*d6*s));rw[xw];have P6:(λs:ℝ=>-2*b9 (v 1) (v 2) (v 3) (2*d6*s)*(2*d6*s))=λs=>(-4*d6*v 1)*s+(-8*d6^2*v 2)*s^2+(-8*d6^3*v 3)*s^3:=by
    funext s;unfold b9;ring
   rw[P6,intervalIntegral.integral_add ((af.const_mul _).add (bz.const_mul _)) (jc.const_mul _),intervalIntegral.integral_add (af.const_mul _) (bz.const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,z7,x6,U4];ring
  ·change(LinearMap.toContinuousLinearMap (Matrix.toLin' t0)) v 3=∫s in(0:ℝ)..1,(-b9 (v 1) (v 2) (v 3) (2*d6*s)*(2*d6*s)^2);rw[xx];have P6:(λs:ℝ=>-b9 (v 1) (v 2) (v 3) (2*d6*s)*(2*d6*s)^2)=λs=>(-4*d6^2*v 1)*s^2+(-8*d6^3*v 2)*s^3+(-8*d6^4*v 3)*s^4:=by
    funext s;unfold b9;ring
   rw[P6,intervalIntegral.integral_add ((bz.const_mul _).add (jc.const_mul _)) (xy.const_mul _),intervalIntegral.integral_add (bz.const_mul _) (jc.const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,x6,U4,xt];ring
 rwa [<-xp]at xo
def nk:Engel ≃L[ℝ] Engel:=(LinearEquiv.ofLinearMap (Matrix.toLin' t0) (Matrix.toLin' t0⁻¹) (by
   rw[<-Matrix.toLin'_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr nf),Matrix.toLin'_one])
  (by
   rw[<-Matrix.toLin'_mul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr nf),Matrix.toLin'_one])).toContinuousLinearEquiv
lemma yA:∃(rB r0 D0:ℝ) (f8:Engel->Engel) (ag:Set Engel),0<rB∧0<r0∧0<D0∧IsOpen ag∧j5∈ag∧ContDiffOn ℝ ∞ f8 (ball k8 (rB+3*r0))∧(∀q∈closedBall k8 (rB+2*r0),f8 q∈ag∧q1 (f8 q)=q∧
   |((f8 q 0)^2+(f8 q 1)^2)-3/2| <1/8∧
   (∑i:Fin 4,|f8 q i|)<=3∧
   |(fderiv ℝ q1 (f8 q)).det|<=D0)∧
  (∀p∈ag,f8 (q1 p)=p):=by
 have dr:HasFDerivAt q1 (nk:Engel→L[ℝ] Engel) j5:=by
  have heq:(nk:Engel→L[ℝ] Engel)=LinearMap.toContinuousLinearMap (Matrix.toLin' t0):=ContinuousLinearMap.ext λ_=>rfl
  rw[heq];exact xh
 let e:=U2.contDiffAt.toOpenPartialHomeomorph q1 dr (by simp);have dS:j5∈e.source:=U2.contDiffAt.mem_toOpenPartialHomeomorph_source dr (by simp)
 have nl:e.symm k8=j5:=by
  rw[<-jZ];exact e.left_inv dS
 have ag9: |((j5 0)^2+(j5 1)^2)-3/2| <1/8:=by
  simp[j5,nc]
 have ah0:(∑i:Fin 4,|j5 i|)<3:=by
  simp[Fin.sum_univ_four,j5,abs_of_pos jX];have q8:d6<2:=by
   unfold d6;rw[Real.sqrt_lt' (by norm_num)];norm_num
  linarith
 have yB:∀ᶠ q in 𝓝 k8,q∈e.target∧ContDiffAt ℝ ∞ e.symm q:=by
  have h:=nI U2 dr;rwa [jZ]at h
 have jd:ContDiffAt ℝ ∞ e.symm k8:=by
  have h:=U2.contDiffAt.to_localInverse dr (by simp);rwa [jZ]at h
 have je:ContinuousAt e.symm k8:=jd.continuousAt
 have yC:∀ᶠ q in 𝓝 k8,|((e.symm q 0)^2+(e.symm q 1)^2)-3/2| <1/8:=by
  have hc:ContinuousAt (λq=>|((e.symm q 0)^2+(e.symm q 1)^2)-3/2|) k8:=by
   have h0:=(continuous_apply (0:Fin 4)).continuousAt.comp je;have h1:=(continuous_apply (1:Fin 4)).continuousAt.comp je;exact(((h0.pow 2).add (h1.pow 2)).sub continuousAt_const).abs
  exact hc.eventually (gt_mem_nhds (by dsimp only;rwa [nl]))
 have yD:∀ᶠ q in 𝓝 k8,(∑i:Fin 4,|e.symm q i|)<3:=by
  have hc:ContinuousAt (λq=>∑i:Fin 4,|e.symm q i|) k8:=by
   have hsum:ContinuousAt (λq=>∑i∈(Finset.univ:Finset (Fin 4)),|e.symm q i|) k8:=tendsto_finsetSum _ λi _=>((continuous_apply i).continuousAt.comp je).abs
   exact hsum
  exact hc.eventually (gt_mem_nhds (by dsimp only;rwa [nl]))
 have aL:=yB.and (yC.and yD);rw[Metric.eventually_nhds_iff]at aL;obtain⟨δ,z4,T9⟩:=aL;let rB:ℝ:=δ/8;let r0:ℝ:=δ/8;have cA:0<rB:=by unfold rB;positivity
 have ah:0<r0:=by unfold r0;positivity
 have yE:Continuous (λp:Engel=>|(fderiv ℝ q1 p).det|):=((ContinuousLinearMap.continuous_det (𝕜:=ℝ) (E:=Engel)).comp (U2.continuous_fderiv (by simp))).abs
 have E7:IsCompact (e.symm '' closedBall k8 (rB+2*r0)):=by
  refine(isCompact_closedBall _ _).image_of_continuousOn ?_;intro q hq;have cB:dist q k8<δ:=by
   rw[mem_closedBall]at hq;unfold rB r0 at hq;linarith
  exact(T9 cB).1.2.continuousAt.continuousWithinAt
 obtain⟨D1,yF⟩:=E7.exists_bound_of_continuousOn yE.continuousOn;refine⟨rB,r0,max D1 1,e.symm,e.source,cA,ah,by positivity,e.open_source,dS,?_,?_,?_⟩
 ·intro q hq;have cB:dist q k8<δ:=by
   rw[mem_ball]at hq;unfold rB r0 at hq;linarith
  exact(T9 cB).1.2.contDiffWithinAt
 ·intro q hq;have cB:dist q k8<δ:=by
   rw[mem_closedBall]at hq;unfold rB r0 at hq;linarith
  obtain⟨⟨ht,_⟩,yG,hsum⟩:=T9 cB;refine⟨e.map_target ht,e.right_inv ht,yG,hsum.le,?_⟩;have hb:=yF (e.symm q) ⟨q,hq,rfl⟩;rw[Real.norm_of_nonneg (abs_nonneg _)]at hb;exact hb.trans (le_max_left _ _)
 ·intro p hp;exact e.left_inv hp
end a6
open OMA.S_arxiv_2610_08976
open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff ENNReal FourierTransform Topology Real
noncomputable section
namespace c8
abbrev b6:=EuclideanSpace ℝ (Fin 4)
abbrev G9:=Lp ℂ 2 (volume:Measure b6)
def yH:Engel ≃ₜ b6:=
 {toFun:=WithLp.toLp 2
  invFun:=WithLp.ofLp
  left_inv:=λ_=>rfl
  right_inv:=λ_=>rfl
  continuous_toFun:=PiLp.continuous_toLp 2 (λ_:Fin 4=>ℝ)
  continuous_invFun:=PiLp.continuous_ofLp 2 (λ_:Fin 4=>ℝ)}
def ai:Engel ≃ᵐ b6:=yH.toMeasurableEquiv
def m3:Engel->b6:=ai
def ak:b6->Engel:=ai.symm
lemma x7:MeasurePreserving m3 volume volume:=PiLp.volume_preserving_toLp (Fin 4)
lemma v1:MeasurePreserving ak volume volume:=PiLp.volume_preserving_ofLp (Fin 4)
def t5:L2 ≃ₗᵢ[ℂ] G9:=
 {toFun:=Lp.compMeasurePreserving ak v1
  invFun:=Lp.compMeasurePreserving m3 x7
  map_add':=λu v=>map_add _ u v
  map_smul':=λc u=>by
   apply Lp.ext;filter_upwards [Lp.coeFn_compMeasurePreserving (c•u) v1,Lp.coeFn_smul c (Lp.compMeasurePreserving ak v1 u),Lp.coeFn_compMeasurePreserving u v1,v1.quasiMeasurePreserving.ae (Lp.coeFn_smul c u)]with x h1 h2 h3 h4;rw[RingHom.id_apply,h1,h2,Pi.smul_apply,h3,Function.comp_apply,Function.comp_apply,h4,Pi.smul_apply]
  left_inv:=λu=>by
   apply Lp.ext;filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving ak v1 u) x7,x7.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving u v1)]with x h1 h2;change(Lp.compMeasurePreserving m3 x7 (Lp.compMeasurePreserving ak v1 u):Engel->ℂ) x=u x;rw[h1,Function.comp_apply,h2,Function.comp_apply]
   rfl
  right_inv:=λu=>by
   apply Lp.ext;filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving m3 x7 u) v1,v1.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving u x7)]with x h1 h2;change(Lp.compMeasurePreserving ak v1 (Lp.compMeasurePreserving m3 x7 u):b6->ℂ) x=u x;rw[h1,Function.comp_apply,h2,Function.comp_apply]
   rfl
  norm_map':=λu=>Lp.norm_compMeasurePreserving u v1}
def v2 (a:ℝ) (u:L2) (p:Engel):ℂ:=(a^2:ℝ)•u (a•p)
lemma ds{a:ℝ}(ha:0<a)(u:L2):MemLp (v2 a u) 2 volume:=by
 have hu:=(memLp_two_iff_integrable_sq_norm (Lp.memLp u).1).mp (Lp.memLp u);have hm:Measurable (v2 a u):=((Lp.stronglyMeasurable u).measurable.comp (measurable_const_smul a)).const_smul (a^2);apply(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr;have p2:(λp=>‖v2 a u p‖^2)=λp=>a^4*‖u (a•p)‖^2:=by
  funext p;rw[v2,norm_smul,Real.norm_of_nonneg (sq_nonneg a),mul_pow,<-pow_mul]
 rw[p2];exact(hu.comp_smul ha.ne').const_mul _
def H0 {a:ℝ} (ha:0<a):L2 ≃ₗᵢ[ℂ] L2:=
 let J7 (r:ℝ) (hr:0<r):L2->L2:=λu=>(ds hr u).toLp _
 have J8 (r:ℝ) (hr:0<r) (u:L2):(J7 r hr u:Engel->ℂ)=ᵐ[volume] v2 r u:=(ds hr u).coeFn_toLp
 have yI (r:ℝ) (hr:0<r) (u:L2):‖J7 r hr u‖=‖u‖:=by
  rw[<-sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),<-real_inner_self_eq_norm_sq,<-real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def];simp only[real_inner_self_eq_norm_sq];have hh:(∫p,‖J7 r hr u p‖^2)=∫p,r^4*‖u (r•p)‖^2:=by
   apply integral_congr_ae;filter_upwards [J8 r hr u]with p hp;rw[hp,v2,norm_smul,Real.norm_of_nonneg (sq_nonneg r),mul_pow,<-pow_mul]
  rw[hh,integral_const_mul,Measure.integral_comp_smul_of_nonneg volume (λx=>‖u x‖^2) r (hR:=hr.le),smul_eq_mul,show Module.finrank ℝ Engel=4 by simp[Engel]];field_simp
 {toFun:=J7 a ha
  invFun:=J7 a⁻¹ (inv_pos.mpr ha)
  map_add':=λu v=>by
   have hq:=Measure.quasiMeasurePreserving_smul (volume:Measure Engel) ha.ne';apply Lp.ext;filter_upwards [J8 a ha (u+v),J8 a ha u,J8 a ha v,Lp.coeFn_add (J7 a ha u) (J7 a ha v),hq.ae (Lp.coeFn_add u v)]with x h1 h2 h3 h4 h5;simp only[h1,h4,Pi.add_apply,h2,h3,v2,h5,smul_add]
  map_smul':=λc u=>by
   have hq:=Measure.quasiMeasurePreserving_smul (volume:Measure Engel) ha.ne';apply Lp.ext;filter_upwards [J8 a ha (c•u),J8 a ha u,Lp.coeFn_smul c (J7 a ha u),hq.ae (Lp.coeFn_smul c u)]with x h1 h2 h3 h4;rw[RingHom.id_apply,h1,h3,Pi.smul_apply,h2,v2,v2,h4,Pi.smul_apply];rw[smul_comm]
  left_inv:=λu=>by
   have hq:=Measure.quasiMeasurePreserving_smul (volume:Measure Engel) (inv_pos.mpr ha).ne';apply Lp.ext;filter_upwards [J8 a⁻¹ (inv_pos.mpr ha) (J7 a ha u),hq.ae (J8 a ha u)]with x h1 h2;rw[h1,v2,h2,v2,smul_smul,smul_smul];have v3:a*a⁻¹=1:=mul_inv_cancel₀ ha.ne';have jf:(a⁻¹)^2*a^2=1:=by rw[<-mul_pow,inv_mul_cancel₀ ha.ne',one_pow]
   rw[v3,jf,one_smul,one_smul]
  right_inv:=λu=>by
   have hq:=Measure.quasiMeasurePreserving_smul (volume:Measure Engel) ha.ne';apply Lp.ext;filter_upwards [J8 a ha (J7 a⁻¹ (inv_pos.mpr ha) u),hq.ae (J8 a⁻¹ (inv_pos.mpr ha) u)]with x h1 h2;rw[h1,v2,h2,v2,smul_smul,smul_smul];have v3:a⁻¹*a=1:=inv_mul_cancel₀ ha.ne';have jf:a^2*(a⁻¹)^2=1:=by rw[<-mul_pow,mul_inv_cancel₀ ha.ne',one_pow]
   rw[v3,jf,one_smul,one_smul]
  norm_map':=yI a ha}
lemma nm{a:ℝ}(ha:0<a)(u:L2):(H0 ha u:Engel->ℂ)=ᵐ[volume] v2 a u:=(ds ha u).coeFn_toLp
lemma yJ{a:ℝ}(ha:0<a)(u:L2):((H0 ha).symm u:Engel->ℂ)=ᵐ[volume] v2 a⁻¹ u:=(ds (inv_pos.mpr ha) u).coeFn_toLp
def c5:L2 ≃ₗᵢ[ℂ] L2:=(t5.trans (Lp.fourierTransformₗᵢ b6 ℂ)).trans (t5.symm.trans (H0 (show 0<(2*Real.pi)⁻¹ by positivity)))
lemma nn{h:b6->ℂ} (dt:∀R:ℝ,MemLp ((Metric.closedBall (0:b6) R).indicator h) 2 volume) (fZ:∀f:b6->ℂ,ContDiff ℝ ∞ f->HasCompactSupport f→(∫ξ:b6,starRingEnd ℂ (h ξ)*f ξ)=0):h=ᵐ[volume] 0:=by
 have T9:∀n:ℕ,∀ᵐ ξ ∂volume,ξ∈Metric.closedBall (0:b6) (n+1:ℝ)->h ξ=0:=by
  intro n;let S:Set b6:=Metric.closedBall 0 (n+1:ℝ);have Y3:MeasurableSet S:=Metric.isClosed_closedBall.measurableSet;let w:G9:=(dt (n+1:ℝ)).toLp _;have jg:(w:b6->ℂ)=ᵐ[volume] S.indicator h:=(dt (n+1:ℝ)).coeFn_toLp;let S':Set b6:=Metric.closedBall 0 (n+2:ℝ);let w':G9:=(dt (n+2:ℝ)).toLp _;have yK:(w':b6->ℂ)=ᵐ[volume] S'.indicator h:=(dt (n+2:ℝ)).coeFn_toLp;let χ:ContDiffBump (0:b6):=⟨n+1,n+2,by positivity,by linarith⟩;have yL:∀ξ,ξ∉S'->χ ξ=0:=λξ z2=>by
   apply χ.zero_of_le_dist;simp only[S',Metric.mem_closedBall,not_le]at z2;exact z2.le
  have np:MemLp (λξ:b6=>(χ ξ:ℂ)*w' ξ) 2 volume:=by
   have hm:AEStronglyMeasurable (λξ:b6=>(χ ξ:ℂ)*w' ξ) volume:=(Complex.continuous_ofReal.comp χ.continuous).aestronglyMeasurable.mul (Lp.aestronglyMeasurable w');refine(memLp_two_iff_integrable_sq_norm hm).mpr ?_;have yM:=(memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w')).mp (Lp.memLp w');refine yM.mono' (hm.norm.pow 2) (ae_of_all _ λξ=>?_);rw[Real.norm_of_nonneg (sq_nonneg _),norm_mul,Complex.norm_real,Real.norm_of_nonneg χ.nonneg,mul_pow];have U5:χ ξ^2<=1:=by nlinarith[χ.nonneg (x:=ξ),χ.le_one (x:=ξ)]
   nlinarith[sq_nonneg ‖w' ξ‖]
  let P7:G9:=np.toLp _;have nq:(P7:b6->ℂ)=ᵐ[volume] λξ=>(χ ξ:ℂ)*h ξ:=by
   filter_upwards [np.coeFn_toLp,yK]with ξ h1 h2;rw[h1,h2];by_cases k7:ξ∈S'
   ·simp[k7]
   ·simp[k7,yL ξ k7]
  have yN:P7=0:=by
   have yO:∀u:G9,inner ℂ P7 u=0:=by
    have yP:=Lp.dense_hasCompactSupport_contDiff (E:=b6) (F:=ℂ) (p:=2) (μ:=(volume:Measure b6)) ENNReal.ofNat_ne_top;have yQ:IsClosed {u:G9 | inner ℂ P7 u=0}:=isClosed_eq (continuous_const.inner continuous_id) continuous_const;have h9:{u:G9 | ∃f:b6->ℂ,(u:b6->ℂ)=ᵐ[volume] f∧HasCompactSupport f∧ContDiff ℝ ∞ f}⊆{u:G9 | inner ℂ P7 u=0}:=by
     rintro u ⟨f,yR,v6,x8⟩;change inner ℂ P7 u=0;rw[MeasureTheory.L2.inner_def];have h1:(∫ξ:b6,inner ℂ (P7 ξ) (u ξ))=∫ξ:b6,starRingEnd ℂ (h ξ)*((χ ξ:ℂ)*f ξ):=by
      apply integral_congr_ae;filter_upwards [nq,yR]with ξ jh ji;rw[jh,ji,RCLike.inner_apply',map_mul,Complex.conj_ofReal];ring
     rw[h1];exact fZ _ ((Complex.ofRealCLM.contDiff.comp χ.contDiff).mul x8) v6.mul_left
    have nr:=closure_minimal h9 yQ;rw[yP.closure_eq]at nr;exact λu=>nr (mem_univ u)
   have:=yO P7;exact inner_self_eq_zero.mp this
  have yS:(P7:b6->ℂ)=ᵐ[volume] 0:=by rw[yN];exact Lp.coeFn_zero _ _ _
  filter_upwards [nq,yS]with ξ h1 h2 yT;have jj:χ ξ=1:=χ.one_of_mem_closedBall yT;rw[h1,jj,Complex.ofReal_one,one_mul]at h2;exact h2
 have aL:∀ᵐ ξ ∂volume,∀n:ℕ,ξ∈Metric.closedBall (0:b6) (n+1:ℝ)->h ξ=0:=ae_all_iff.mpr T9;filter_upwards [aL]with ξ z2;obtain⟨n,hn⟩:=exists_nat_gt ‖ξ‖;exact z2 n (by rw[Metric.mem_closedBall,dist_zero_right];linarith)
lemma nt{F:b6->ℂ}(hF:Continuous F)(R:ℝ):MemLp ((Metric.closedBall (0:b6) R).indicator F) 2 volume:=by
 have Y3:MeasurableSet (Metric.closedBall (0:b6) R):=Metric.isClosed_closedBall.measurableSet;have yU:volume (Metric.closedBall (0:b6) R)<⊤:=(isCompact_closedBall _ _).measure_lt_top;obtain⟨M,hM⟩:=(isCompact_closedBall (0:b6) R).exists_bound_of_continuousOn hF.continuousOn;have hm:AEStronglyMeasurable ((Metric.closedBall (0:b6) R).indicator F) volume:=hF.aestronglyMeasurable.indicator Y3;refine(memLp_two_iff_integrable_sq_norm hm).mpr ?_;have hi:Integrable ((Metric.closedBall (0:b6) R).indicator (λ_:b6=>(max M 0)^2)) volume:=(integrable_indicator_iff Y3).mpr (integrableOn_const yU.ne);refine hi.mono' (hm.norm.pow 2) (ae_of_all _ λx=>?_);rw[Real.norm_of_nonneg (sq_nonneg _)];by_cases hx:x∈Metric.closedBall (0:b6) R
 ·rw[indicator_of_mem hx,indicator_of_mem hx];exact pow_le_pow_left₀ (norm_nonneg _) ((hM x hx).trans (le_max_left _ _)) 2
 ·rw[indicator_of_notMem hx,indicator_of_notMem hx,norm_zero,zero_pow (by decide:2≠0)]
lemma nv(v:G9){f:b6->ℂ}(hf:MemLp f 2 volume):Integrable (λx:b6=>starRingEnd ℂ (v x)*f x) volume:=by
 have h1:Integrable (λx:b6=>inner ℂ (v x) ((hf.toLp f:b6->ℂ) x)) volume:=MeasureTheory.L2.integrable_inner v (hf.toLp f);refine h1.congr ?_;filter_upwards [hf.coeFn_toLp]with x hx;rw[hx,RCLike.inner_apply']
lemma yV(g:SchwartzMap b6 ℂ):(Lp.fourierTransformₗᵢ b6 ℂ) (g.toLp 2 volume)=(𝓕 g).toLp 2 volume:=SchwartzMap.toLp_fourier_eq g
lemma yW(u:G9)(hu:Integrable (u:b6->ℂ) volume):(Lp.fourierTransformₗᵢ b6 ℂ u:b6->ℂ)=ᵐ[volume] λξ:b6=>∫x:b6,Real.fourierChar (-(inner ℝ x ξ))•u x:=by
 let F_int (ξ:b6):ℂ:=∫x:b6,Real.fourierChar (-(inner ℝ x ξ))•u x;have U6:Continuous F_int:=VectorFourier.fourierIntegral_continuous (L:=innerₗ b6) Real.continuous_fourierChar (innerSL ℝ).continuous₂ hu;have h1:∀f:b6->ℂ,ContDiff ℝ ∞ f->HasCompactSupport f→(∫ξ:b6,starRingEnd ℂ ((Lp.fourierTransformₗᵢ b6 ℂ u:b6->ℂ) ξ-F_int ξ)*f ξ)=0:=by
  intro f x8 v6;let fS:SchwartzMap b6 ℂ:=v6.toSchwartzMap x8;have jk:inner ℂ (Lp.fourierTransformₗᵢ b6 ℂ u) (fS.toLp 2 volume)=inner ℂ u ((𝓕⁻ fS).toLp 2 volume):=by
   have h3:=yV (𝓕⁻ fS);rw[FourierTransform.fourier_fourierInv_eq]at h3;have h:=(Lp.fourierTransformₗᵢ b6 ℂ).inner_map_map u ((𝓕⁻ fS).toLp 2 volume);rw[h3]at h;exact h
  have G7:Integrable (Function.uncurry λx ξ:b6=>
   starRingEnd ℂ (u x)*(Real.fourierChar (inner ℝ x ξ)•fS ξ))
   (volume.prod volume):=by
   have cC:AEStronglyMeasurable (Function.uncurry λx ξ:b6=>
    starRingEnd ℂ (u x)*(Real.fourierChar (inner ℝ x ξ)•fS ξ))
    (volume.prod volume):=by
    have jl:AEStronglyMeasurable (λp:b6×b6=>starRingEnd ℂ (u p.1)) (volume.prod volume):=(continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).comp_fst
    have jm:Continuous (λp:b6×b6=>
     Real.fourierChar (inner ℝ p.1 p.2)•fS p.2):=
     (Real.continuous_fourierChar.comp continuous_inner).smul (fS.continuous.comp continuous_snd)
    exact jl.mul jm.aestronglyMeasurable
   exact(hu.norm.mul_prod fS.integrable.norm).mono' cC (ae_of_all _ λp=>by
    simp only[Function.uncurry,norm_mul,RCLike.norm_conj,Circle.norm_smul];exact le_rfl)
  have cD:inner ℂ u ((𝓕⁻ fS).toLp 2 volume)=∫ξ:b6,starRingEnd ℂ (F_int ξ)*f ξ:=by
   rw[MeasureTheory.L2.inner_def];have cE:(∫x:b6,inner ℂ (u x) (((𝓕⁻ fS).toLp 2 volume) x))=∫x:b6,∫ξ:b6,starRingEnd ℂ (u x)*(Real.fourierChar (inner ℝ x ξ)•fS ξ):=by
    apply integral_congr_ae;filter_upwards [(𝓕⁻ fS).coeFn_toLp 2 volume]with x hx;rw[hx,RCLike.inner_apply'];rw[SchwartzMap.fourierInv_coe,Real.fourierInv_eq,<-integral_const_mul];refine integral_congr_ae (ae_of_all _ λξ=>?_);dsimp only;rw[real_inner_comm]
   rw[cE,integral_integral_swap G7];refine integral_congr_ae (ae_of_all _ λξ=>?_);dsimp only;have cF:starRingEnd ℂ (F_int ξ)=∫x:b6,Real.fourierChar (inner ℝ x ξ)•starRingEnd ℂ (u x):=by
    unfold F_int;rw[<-integral_conj];refine integral_congr_ae (ae_of_all _ λx=>?_);dsimp only;rw[Circle.smul_def,Circle.smul_def,smul_eq_mul,smul_eq_mul,map_mul];congr 1;rw[Real.fourierChar_apply,Real.fourierChar_apply,<-Complex.exp_conj];congr 1;simp[Complex.conj_I,map_ofNat]
   rw[cF,<-integral_mul_const];refine integral_congr_ae (ae_of_all _ λx=>?_);dsimp only;rw[Circle.smul_def,Circle.smul_def,smul_eq_mul,smul_eq_mul];have:fS ξ=f ξ:=rfl;rw[this];ring
  have jn:inner ℂ (Lp.fourierTransformₗᵢ b6 ℂ u) (fS.toLp 2 volume)=∫ξ:b6,starRingEnd ℂ ((Lp.fourierTransformₗᵢ b6 ℂ u:b6->ℂ) ξ)*f ξ:=by
   rw[MeasureTheory.L2.inner_def];apply integral_congr_ae;filter_upwards [fS.coeFn_toLp 2 volume]with ξ z2;rw[z2,RCLike.inner_apply'];rfl
  have heq:(∫ξ:b6,starRingEnd ℂ ((Lp.fourierTransformₗᵢ b6 ℂ u:b6->ℂ) ξ)*f ξ)=∫ξ:b6,starRingEnd ℂ (F_int ξ)*f ξ:=by
   rw[<-jn,jk,cD]
  have z7:Integrable (λξ:b6=>starRingEnd ℂ ((Lp.fourierTransformₗᵢ b6 ℂ u:b6->ℂ) ξ)*f ξ) volume:=nv (Lp.fourierTransformₗᵢ b6 ℂ u) (x8.continuous.memLp_of_hasCompactSupport v6);have x6:Integrable (λξ:b6=>starRingEnd ℂ (F_int ξ)*f ξ) volume:=((continuous_star.comp U6).mul x8.continuous).integrable_of_hasCompactSupport v6.mul_left;have h9:(λξ:b6=>starRingEnd ℂ ((Lp.fourierTransformₗᵢ b6 ℂ u:b6->ℂ) ξ-F_int ξ)*f ξ)=λξ=>starRingEnd ℂ ((Lp.fourierTransformₗᵢ b6 ℂ u:b6->ℂ) ξ)*f ξ-starRingEnd ℂ (F_int ξ)*f ξ:=by
   funext ξ;simp[map_sub,sub_mul]
  rw[h9,integral_sub z7 x6,heq,sub_self]
 have w6:=nn (h:=λξ=>(Lp.fourierTransformₗᵢ b6 ℂ u:b6->ℂ) ξ-F_int ξ) (λR=>by
   have Y3:MeasurableSet (Metric.closedBall (0:b6) R):=Metric.isClosed_closedBall.measurableSet;have t9:MemLp ((Metric.closedBall (0:b6) R).indicator (Lp.fourierTransformₗᵢ b6 ℂ u:b6->ℂ)) 2 volume:=(Lp.memLp _).indicator Y3;have al:MemLp ((Metric.closedBall (0:b6) R).indicator F_int) 2 volume:=nt U6 R;have h9:(Metric.closedBall (0:b6) R).indicator (λξ=>(Lp.fourierTransformₗᵢ b6 ℂ u:b6->ℂ) ξ-F_int ξ)=(Metric.closedBall (0:b6) R).indicator (Lp.fourierTransformₗᵢ b6 ℂ u:b6->ℂ)-(Metric.closedBall (0:b6) R).indicator F_int:=by
    funext ξ;by_cases k7:ξ∈Metric.closedBall (0:b6) R<;>simp[k7]
   rw[h9];exact t9.sub al)
  h1
 filter_upwards [w6]with ξ z2;exact sub_eq_zero.mp z2
lemma yX(u:G9)(hu:Integrable (u:b6->ℂ) volume):((Lp.fourierTransformₗᵢ b6 ℂ).symm u:b6->ℂ)=ᵐ[volume] λx:b6=>∫ξ:b6,Real.fourierChar (inner ℝ x ξ)•u ξ:=by
 let F_int (x:b6):ℂ:=∫ξ:b6,Real.fourierChar (inner ℝ x ξ)•u ξ;have U6:Continuous F_int:=by
  have yY:Continuous (λw:b6=>
   VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ b6) (u:b6->ℂ) w):=
   VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hu
  exact(yY.comp continuous_neg).congr λx=>by
   change(∫ξ:b6,Real.fourierChar (-(inner ℝ ξ (-x)))•u ξ)=_;refine integral_congr_ae (ae_of_all _ λξ=>?_);dsimp only;rw[inner_neg_right,neg_neg,real_inner_comm]
 have h1:∀f:b6->ℂ,ContDiff ℝ ∞ f->HasCompactSupport f→(∫x:b6,starRingEnd ℂ (((Lp.fourierTransformₗᵢ b6 ℂ).symm u:b6->ℂ) x-F_int x)*f x)=0:=by
  intro f x8 v6;let fS:SchwartzMap b6 ℂ:=v6.toSchwartzMap x8;have jk:inner ℂ ((Lp.fourierTransformₗᵢ b6 ℂ).symm u) (fS.toLp 2 volume)=inner ℂ u ((𝓕 fS).toLp 2 volume):=by
   have h:=(Lp.fourierTransformₗᵢ b6 ℂ).inner_map_map ((Lp.fourierTransformₗᵢ b6 ℂ).symm u) (fS.toLp 2 volume);have h2:(Lp.fourierTransformₗᵢ b6 ℂ) ((Lp.fourierTransformₗᵢ b6 ℂ).symm u)=u:=(Lp.fourierTransformₗᵢ b6 ℂ).apply_symm_apply u;have h3:(Lp.fourierTransformₗᵢ b6 ℂ) (fS.toLp 2 volume)=(𝓕 fS).toLp 2 volume:=SchwartzMap.toLp_fourier_eq fS;rw[h2,h3]at h;exact h.symm
  have G7:Integrable (Function.uncurry λξ x:b6=>
   starRingEnd ℂ (u ξ)*(Real.fourierChar (-(inner ℝ x ξ))•fS x))
   (volume.prod volume):=by
   have cC:AEStronglyMeasurable (Function.uncurry λξ x:b6=>
    starRingEnd ℂ (u ξ)*(Real.fourierChar (-(inner ℝ x ξ))•fS x))
    (volume.prod volume):=by
    have jl:AEStronglyMeasurable (λp:b6×b6=>starRingEnd ℂ (u p.1)) (volume.prod volume):=(continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).comp_fst
    have jm:Continuous (λp:b6×b6=>
     Real.fourierChar (-(inner ℝ p.2 p.1))•fS p.2):=
     (Real.continuous_fourierChar.comp (continuous_inner.comp (continuous_snd.prodMk continuous_fst)).neg).smul (fS.continuous.comp continuous_snd)
    exact jl.mul jm.aestronglyMeasurable
   exact(hu.norm.mul_prod fS.integrable.norm).mono' cC (ae_of_all _ λp=>by
    simp only[Function.uncurry,norm_mul,RCLike.norm_conj,Circle.norm_smul];exact le_rfl)
  have cD:inner ℂ u ((𝓕 fS).toLp 2 volume)=∫x:b6,starRingEnd ℂ (F_int x)*f x:=by
   rw[MeasureTheory.L2.inner_def];have cE:(∫ξ:b6,inner ℂ (u ξ) (((𝓕 fS).toLp 2 volume) ξ))=∫ξ:b6,∫x:b6,starRingEnd ℂ (u ξ)*(Real.fourierChar (-(inner ℝ x ξ))•fS x):=by
    apply integral_congr_ae;filter_upwards [(𝓕 fS).coeFn_toLp 2 volume]with ξ z2;rw[z2,RCLike.inner_apply'];change starRingEnd ℂ (u ξ)*(∫x:b6,Real.fourierChar (-(inner ℝ x ξ))•fS x)=_;rw[<-integral_const_mul]
   rw[cE,integral_integral_swap G7];refine integral_congr_ae (ae_of_all _ λx=>?_);dsimp only;have cF:starRingEnd ℂ (F_int x)=∫ξ:b6,Real.fourierChar (-(inner ℝ x ξ))•starRingEnd ℂ (u ξ):=by
    unfold F_int;rw[<-integral_conj];refine integral_congr_ae (ae_of_all _ λξ=>?_);dsimp only;rw[Circle.smul_def,Circle.smul_def,smul_eq_mul,smul_eq_mul,map_mul];congr 1;rw[Real.fourierChar_apply,Real.fourierChar_apply,<-Complex.exp_conj];congr 1;simp[Complex.conj_I,map_ofNat]
   rw[cF,<-integral_mul_const];refine integral_congr_ae (ae_of_all _ λξ=>?_);dsimp only;rw[Circle.smul_def,Circle.smul_def,smul_eq_mul,smul_eq_mul];have:fS x=f x:=rfl;rw[this];ring
  have jn:inner ℂ ((Lp.fourierTransformₗᵢ b6 ℂ).symm u) (fS.toLp 2 volume)=∫x:b6,starRingEnd ℂ (((Lp.fourierTransformₗᵢ b6 ℂ).symm u:b6->ℂ) x)*f x:=by
   rw[MeasureTheory.L2.inner_def];apply integral_congr_ae;filter_upwards [fS.coeFn_toLp 2 volume]with x hx;rw[hx,RCLike.inner_apply'];rfl
  have heq:(∫x:b6,starRingEnd ℂ (((Lp.fourierTransformₗᵢ b6 ℂ).symm u:b6->ℂ) x)*f x)=∫x:b6,starRingEnd ℂ (F_int x)*f x:=by
   rw[<-jn,jk,cD]
  have z7:Integrable (λx:b6=>starRingEnd ℂ (((Lp.fourierTransformₗᵢ b6 ℂ).symm u:b6->ℂ) x)*f x) volume:=nv ((Lp.fourierTransformₗᵢ b6 ℂ).symm u) (x8.continuous.memLp_of_hasCompactSupport v6);have x6:Integrable (λx:b6=>starRingEnd ℂ (F_int x)*f x) volume:=((continuous_star.comp U6).mul x8.continuous).integrable_of_hasCompactSupport v6.mul_left;have h9:(λx:b6=>starRingEnd ℂ (((Lp.fourierTransformₗᵢ b6 ℂ).symm u:b6->ℂ) x-F_int x)*f x)=λx=>starRingEnd ℂ (((Lp.fourierTransformₗᵢ b6 ℂ).symm u:b6->ℂ) x)*f x-starRingEnd ℂ (F_int x)*f x:=by
   funext x;simp[map_sub,sub_mul]
  rw[h9,integral_sub z7 x6,heq,sub_self]
 have w6:=nn (h:=λx=>((Lp.fourierTransformₗᵢ b6 ℂ).symm u:b6->ℂ) x-F_int x) (λR=>by
   have Y3:MeasurableSet (Metric.closedBall (0:b6) R):=Metric.isClosed_closedBall.measurableSet;have t9:MemLp ((Metric.closedBall (0:b6) R).indicator ((Lp.fourierTransformₗᵢ b6 ℂ).symm u:b6->ℂ)) 2 volume:=(Lp.memLp _).indicator Y3;have al:MemLp ((Metric.closedBall (0:b6) R).indicator F_int) 2 volume:=nt U6 R;have h9:(Metric.closedBall (0:b6) R).indicator (λx=>((Lp.fourierTransformₗᵢ b6 ℂ).symm u:b6->ℂ) x-F_int x)=(Metric.closedBall (0:b6) R).indicator ((Lp.fourierTransformₗᵢ b6 ℂ).symm u:b6->ℂ)-(Metric.closedBall (0:b6) R).indicator F_int:=by
    funext x;by_cases k7:x∈Metric.closedBall (0:b6) R<;>simp[k7]
   rw[h9];exact t9.sub al)
  h1
 filter_upwards [w6]with x hx;exact sub_eq_zero.mp hx
lemma yZ(x p:Engel):(Real.fourierChar (-(inner ℝ (m3 x) (m3 ((2*Real.pi)⁻¹•p)))):ℂ)=Complex.exp (Complex.I*((-(∑i:Fin 4,p i*x i):ℝ):ℂ)):=by
 rw[Real.fourierChar_apply];congr 1;have jo:inner ℝ (m3 x) (m3 ((2*Real.pi)⁻¹•p))=(2*Real.pi)⁻¹*∑i:Fin 4,p i*x i:=by
  rw[EuclideanSpace.inner_eq_star_dotProduct];simp only[dotProduct,star_trivial,Finset.mul_sum];refine Finset.sum_congr rfl λi _=>?_;change((2*Real.pi)⁻¹*p i)*x i=(2*Real.pi)⁻¹*(p i*x i);ring
 rw[jo];have H1:(2*Real.pi:ℂ)≠0:=by
  exact_mod_cast (show(2*Real.pi:ℝ)≠0 by positivity)
 push_cast;field_simp[H1]
lemma jp(u:L2)(hu:Integrable (u:Engel->ℂ) volume):(c5 u:Engel->ℂ)=ᵐ[volume] λp=>((2*Real.pi)^2:ℝ)⁻¹• ∫x:Engel,Complex.exp (Complex.I*((-(∑i:Fin 4,p i*x i):ℝ):ℂ))*u x:=by
 have ya:Integrable (t5 u:b6->ℂ) volume:=((v1.integrable_comp_emb ai.symm.measurableEmbedding).mpr hu).congr (Lp.coeFn_compMeasurePreserving u v1).symm;have h1:=nm (show 0<(2*Real.pi)⁻¹ by positivity) (t5.symm (Lp.fourierTransformₗᵢ b6 ℂ (t5 u)));have h2:=Lp.coeFn_compMeasurePreserving (Lp.fourierTransformₗᵢ b6 ℂ (t5 u)) x7;have h3:=yW (t5 u) ya;have J9:=Measure.quasiMeasurePreserving_smul (volume:Measure Engel) (show((2*Real.pi)⁻¹:ℝ)≠0 by positivity);have P8:=x7.quasiMeasurePreserving;filter_upwards [h1,J9.ae h2,J9.ae (P8.ae h3)]with p j3 k0 m7;rw[show(c5 u:Engel->ℂ) p=(H0 (show 0<(2*Real.pi)⁻¹ by positivity) (t5.symm (Lp.fourierTransformₗᵢ b6 ℂ (t5 u))):Engel->ℂ) p from rfl,j3,v2];change((2*Real.pi)⁻¹^2:ℝ)•(Lp.compMeasurePreserving m3 x7 (Lp.fourierTransformₗᵢ b6 ℂ (t5 u)):Engel->ℂ) ((2*Real.pi)⁻¹•p)=_;rw[k0,Function.comp_apply,m7];have p2:((2*Real.pi)⁻¹:ℝ)^2=((2*Real.pi)^2:ℝ)⁻¹:=inv_pow _ 2;rw[p2];congr 1;rw[<-x7.integral_comp' (f:=ai) (g:=λx:b6=>
  Real.fourierChar (-(inner ℝ x (m3 ((2*Real.pi)⁻¹•p))))•(t5 u) x)]
 refine integral_congr_ae ?_;filter_upwards [x7.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving u v1)]with x hx;change Real.fourierChar (-(inner ℝ (m3 x) (m3 ((2*Real.pi)⁻¹•p))))•(t5 u) (m3 x)=_;have E1:(t5 u) (m3 x)=u x:=hx;rw[E1,Circle.smul_def,smul_eq_mul,yZ]
lemma jq(v:L2)(hv:Integrable (v:Engel->ℂ) volume):(c5.symm v:Engel->ℂ)=ᵐ[volume] λx=>((2*Real.pi)^2:ℝ)⁻¹• ∫p:Engel,Complex.exp (Complex.I*((∑i:Fin 4,x i*p i:ℝ):ℂ))*v p:=by
 let w:L2:=(H0 (show 0<(2*Real.pi)⁻¹ by positivity)).symm v;have jg:(w:Engel->ℂ)=ᵐ[volume] λξ=>((2*Real.pi)^2:ℝ)•v ((2*Real.pi)•ξ):=by
  filter_upwards [yJ (show 0<(2*Real.pi)⁻¹ by positivity) v]with ξ z2;change((H0 (show 0<(2*Real.pi)⁻¹ by positivity)).symm v:Engel->ℂ) ξ=_;simpa[v2,inv_inv]using z2
 have yb:Integrable (w:Engel->ℂ) volume:=((hv.comp_smul (show(2*Real.pi:ℝ)≠0 by positivity)).smul ((2*Real.pi)^2:ℝ)).congr jg.symm;have yc:Integrable (t5 w:b6->ℂ) volume:=((v1.integrable_comp_emb ai.symm.measurableEmbedding).mpr yb).congr (Lp.coeFn_compMeasurePreserving w v1).symm;have h1:(c5.symm v:Engel->ℂ)=ᵐ[volume] (λx=>((Lp.fourierTransformₗᵢ b6 ℂ).symm (t5 w):b6->ℂ) (m3 x)):=Lp.coeFn_compMeasurePreserving ((Lp.fourierTransformₗᵢ b6 ℂ).symm (t5 w)) x7;have h2:=x7.quasiMeasurePreserving.ae (yX (t5 w) yc);filter_upwards [h1,h2]with x J3 N4;rw[J3,N4];rw[<-x7.integral_comp' (f:=ai) (g:=λξ:b6=>
  Real.fourierChar (inner ℝ (m3 x) ξ)•(t5 w) ξ)]
 have h9:(∫ξ:Engel,Real.fourierChar (inner ℝ (m3 x) (m3 ξ))•(t5 w) (m3 ξ))=∫ξ:Engel,Real.fourierChar (inner ℝ (m3 x) (m3 ξ))•(((2*Real.pi)^2:ℝ)•v ((2*Real.pi)•ξ)):=by
  apply integral_congr_ae;filter_upwards [x7.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving w v1),jg]with ξ jh ji;have yd:(t5 w) (m3 ξ)=w ξ:=jh;rw[yd,ji]
 change(∫ξ:Engel,Real.fourierChar (inner ℝ (m3 x) (m3 ξ))•(t5 w) (m3 ξ))=_;rw[h9];have cG:=Measure.integral_comp_smul_of_nonneg (volume:Measure Engel) (λp=>Complex.exp (Complex.I*((∑i:Fin 4,x i*p i:ℝ):ℂ))*v p) (2*Real.pi) (hR:=by positivity);rw[show Module.finrank ℝ Engel=4 by simp[Engel]]at cG;have ye:(λξ:Engel=>Real.fourierChar (inner ℝ (m3 x) (m3 ξ))•(((2*Real.pi)^2:ℝ)•v ((2*Real.pi)•ξ)))=λξ=>((2*Real.pi)^2:ℝ)•(Complex.exp (Complex.I*((∑i:Fin 4,x i*((2*Real.pi)•ξ) i:ℝ):ℂ))*v ((2*Real.pi)•ξ)):=by
  funext ξ;rw[smul_comm,Circle.smul_def,smul_eq_mul];congr 2;rw[Real.fourierChar_apply];congr 1;have jo:inner ℝ (m3 x) (m3 ξ)=∑i:Fin 4,x i*ξ i:=by
   rw[EuclideanSpace.inner_eq_star_dotProduct];simp only[dotProduct,star_trivial,m3];refine Finset.sum_congr rfl λi _=>mul_comm _ _
  rw[jo];simp only[Pi.smul_apply,smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,Finset.sum_mul];refine Finset.sum_congr rfl λi _=>by push_cast;ring
 rw[ye,integral_smul,cG,smul_smul];congr 1;have H1:(2*Real.pi:ℝ)≠0:=by positivity
 field_simp[H1]
end c8
namespace c8
def a8 (i:Fin 4) (f:Engel->ℂ) (x:Engel):ℂ:=fderiv ℝ f x (Pi.single i 1)
lemma j8(i:Fin 4){f:Engel->ℂ}(hf:ContDiff ℝ ∞ f):ContDiff ℝ ∞ (a8 i f):=(hf.fderiv_right (by simp)).clm_apply contDiff_const
lemma l7(i:Fin 4){f:Engel->ℂ}(hc:HasCompactSupport f):HasCompactSupport (a8 i f):=by
 apply(hc.fderiv ℝ).mono';intro x hx;apply subset_closure;exact λh=>hx (by simp[a8,h])
lemma jr(i:Fin 4)(z:Engel){f:Engel->ℂ} (hf:ContDiff ℝ ∞ f)(hc:HasCompactSupport f):Complex.I*(z i:ℂ)*(∫p:Engel,Complex.exp (Complex.I*((∑j:Fin 4,z j*p j:ℝ):ℂ))*f p)=-(∫p:Engel,Complex.exp (Complex.I*((∑j:Fin 4,z j*p j:ℝ):ℂ))*a8 i f p):=by
 let g (p:Engel):ℂ:=Complex.exp (Complex.I*((∑j:Fin 4,z j*p j:ℝ):ℂ));let L:Engel→L[ℝ] ℝ:=LinearMap.toContinuousLinearMap
  {toFun:=λv:Engel=>∑j:Fin 4,z j*v j
   map_add':=λa b=>by simp[mul_add,Finset.sum_add_distrib]
   map_smul':=λc a=>by
    simp only[Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum];refine Finset.sum_congr rfl λ_ _=>by ring}
 have cH:∀p,HasFDerivAt g (ContinuousLinearMap.smulRight L (Complex.I*g p)) p:=by
  intro p;have h1:HasFDerivAt (λx:Engel=>Complex.I*((∑j:Fin 4,z j*x j:ℝ):ℂ)) ((Complex.I:ℂ)•(Complex.ofRealCLM.comp L)) p:=by
   have G4:=(Complex.ofRealCLM.hasFDerivAt.comp p L.hasFDerivAt).const_mul Complex.I;exact G4.congr_fderiv (ContinuousLinearMap.ext λv=>by simp[L])
  have h2:=(Complex.hasDerivAt_exp _).comp_hasFDerivAt p h1;exact h2.congr_fderiv (ContinuousLinearMap.ext λv=>by simp[g,L,Complex.real_smul];ring)
 have cI (p:Engel):fderiv ℝ g p (Pi.single i 1)=Complex.I*(z i:ℂ)*g p:=by
  rw[(cH p).fderiv];simp only[ContinuousLinearMap.smulRight_apply,L,LinearMap.coe_toContinuousLinearMap',LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,Complex.real_smul];ring
 have Y4:Continuous g:=by unfold g;fun_prop
 have z7:Integrable (λp=>fderiv ℝ g p (Pi.single i 1)*f p) volume:=by
  simp_rw[cI];exact(((continuous_const.mul Y4).mul hf.continuous)).integrable_of_hasCompactSupport hc.mul_left
 have x6:Integrable (λp=>g p*fderiv ℝ f p (Pi.single i 1)) volume:=(Y4.mul (j8 i hf).continuous).integrable_of_hasCompactSupport (l7 i hc).mul_left;have U4:Integrable (λp=>g p*f p) volume:=(Y4.mul hf.continuous).integrable_of_hasCompactSupport hc.mul_left;have h:=integral_bilinear_fderiv_right_eq_neg_left_of_integrable (B:=ContinuousLinearMap.mul ℝ ℂ) (f:=g) (g:=f) (v:=Pi.single i 1) z7 x6 U4 (λp _=>(cH p).differentiableAt) (λp _=>hf.differentiable (by simp) p);simp only[ContinuousLinearMap.mul_apply',cI]at h;have hmul:(∫p:Engel,Complex.I*(z i:ℂ)*g p*f p)=Complex.I*(z i:ℂ)*∫p:Engel,g p*f p:=by
  rw[<-integral_const_mul];refine integral_congr_ae (ae_of_all _ λp=>?_);ring
 rw[hmul]at h;have h':(∫p:Engel,Complex.exp (Complex.I*((∑j:Fin 4,z j*p j:ℝ):ℂ))*a8 i f p)=-(Complex.I*(z i:ℂ)*∫p:Engel,Complex.exp (Complex.I*((∑j:Fin 4,z j*p j:ℝ):ℂ))*f p):=h;linear_combination h'
lemma yf(i:Fin 4)(p:Engel){f:Engel->ℂ} (hf:ContDiff ℝ ∞ f)(hc:HasCompactSupport f):(∫x:Engel,Complex.exp (Complex.I*((-(∑j:Fin 4,p j*x j):ℝ):ℂ))*a8 i f x)=Complex.I*(p i:ℂ)*(∫x:Engel,Complex.exp (Complex.I*((-(∑j:Fin 4,p j*x j):ℝ):ℂ))*f x):=by
 have h:=jr i (-p) hf hc;have E8:∀x:Engel,(∑j:Fin 4,(-p) j*x j)=-(∑j:Fin 4,p j*x j):=λx=>by
  simp[Finset.sum_neg_distrib]
 simp_rw[E8,Pi.neg_apply,Complex.ofReal_neg]at h;simp_rw[Complex.ofReal_neg];linear_combination h
lemma dv(i:Fin 4){f:Engel->ℂ}(hf:ContDiff ℝ ∞ f)(hc:HasCompactSupport f):(c5 ((j8 i hf).continuous.memLp_of_hasCompactSupport (l7 i hc) |>.toLp _):Engel->ℂ)=ᵐ[volume] λp=>Complex.I*(p i:ℂ)*(c5 (hf.continuous.memLp_of_hasCompactSupport hc |>.toLp _):Engel->ℂ) p:=by
 let u:L2:=(hf.continuous.memLp_of_hasCompactSupport hc).toLp f;let du:L2:=((j8 i hf).continuous.memLp_of_hasCompactSupport (l7 i hc)).toLp (a8 i f);have Y5:(u:Engel->ℂ)=ᵐ[volume] f:=MemLp.coeFn_toLp _;have nw:(du:Engel->ℂ)=ᵐ[volume] a8 i f:=MemLp.coeFn_toLp _;have yg:Integrable (u:Engel->ℂ) volume:=(hf.continuous.integrable_of_hasCompactSupport hc).congr Y5.symm;have yh:Integrable (du:Engel->ℂ) volume:=((j8 i hf).continuous.integrable_of_hasCompactSupport (l7 i hc)).congr nw.symm;filter_upwards [jp u yg,jp du yh]with p j3 k0;rw[j3,k0];have cJ:(∫x:Engel,Complex.exp (Complex.I*((-(∑j:Fin 4,p j*x j):ℝ):ℂ))*u x)=∫x:Engel,Complex.exp (Complex.I*((-(∑j:Fin 4,p j*x j):ℝ):ℂ))*f x:=integral_congr_ae (Y5.mono λx hx=>by dsimp only;rw[hx]);have cK:(∫x:Engel,Complex.exp (Complex.I*((-(∑j:Fin 4,p j*x j):ℝ):ℂ))*du x)=∫x:Engel,Complex.exp (Complex.I*((-(∑j:Fin 4,p j*x j):ℝ):ℂ))*a8 i f x:=integral_congr_ae (nw.mono λx hx=>by dsimp only;rw[hx]);rw[cJ,cK,yf i p hf hc,Complex.real_smul,Complex.real_smul];ring
lemma E9{m:Engel->ℂ}(hm:Measurable m){C:ℝ}(_hC:0<=C)(hb:∀p,‖m p‖<=C) (u:L2):MemLp (λp=>m p*u p) 2 volume:=by
 have U7:AEStronglyMeasurable (λp=>m p*u p) volume:=hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u);refine(memLp_two_iff_integrable_sq_norm U7).mpr ?_;have js:=(memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u);refine(js.const_mul (C^2)).mono' (U7.norm.pow 2) (ae_of_all _ λp=>?_);rw[Real.norm_of_nonneg (sq_nonneg _),norm_mul,mul_pow];exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb p) 2) (sq_nonneg _)
def cL (m:Engel->ℂ) (hm:Measurable m) (C:ℝ) (hC:0<=C) (hb:∀p,‖m p‖<=C):L2→L[ℂ] L2:=LinearMap.mkContinuous
  {toFun:=λu=>(E9 hm hC hb u).toLp _
   map_add':=λu v=>by
    apply Lp.ext;filter_upwards [(E9 hm hC hb (u+v)).coeFn_toLp,Lp.coeFn_add ((E9 hm hC hb u).toLp _) ((E9 hm hC hb v).toLp _),(E9 hm hC hb u).coeFn_toLp,(E9 hm hC hb v).coeFn_toLp,Lp.coeFn_add u v]with p h1 h2 h3 h4 h5;simp only[h1,h2,Pi.add_apply,h3,h4,h5,mul_add]
   map_smul':=λc u=>by
    apply Lp.ext;filter_upwards [(E9 hm hC hb (c•u)).coeFn_toLp,Lp.coeFn_smul c ((E9 hm hC hb u).toLp _),(E9 hm hC hb u).coeFn_toLp,Lp.coeFn_smul c u]with p h1 h2 h3 h4;rw[RingHom.id_apply,h1,h2,Pi.smul_apply,h3,h4,Pi.smul_apply,smul_eq_mul,smul_eq_mul];ring}
  C (λu=>by
   change ‖(E9 hm hC hb u).toLp _‖<=C*‖u‖;apply Lp.norm_le_mul_norm_of_ae_le_mul;filter_upwards [(E9 hm hC hb u).coeFn_toLp]with p hp;rw[hp,norm_mul];exact mul_le_mul_of_nonneg_right (hb p) (norm_nonneg _))
lemma nx{m:Engel->ℂ}{hm:Measurable m}{C:ℝ}{hC:0<=C}{hb:∀p,‖m p‖<=C}(u:L2):(cL m hm C hC hb u:Engel->ℂ)=ᵐ[volume] λp=>m p*u p:=(E9 hm hC hb u).coeFn_toLp
def jt (m:Engel->ℂ) (hm:Measurable m) (C:ℝ) (hC:0<=C) (hb:∀p,‖m p‖<=C):L2→L[ℂ] L2:=c5.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp ((cL m hm C hC hb).comp c5.toContinuousLinearEquiv.toContinuousLinearMap)
lemma yi{m:Engel->ℂ}{hm:Measurable m}{C:ℝ}{hC:0<=C} {hb:∀p,‖m p‖<=C}(u:L2):(c5 (jt m hm C hC hb u):Engel->ℂ)=ᵐ[volume] λp=>m p*c5 u p:=by
 have heq:c5 (jt m hm C hC hb u)=cL m hm C hC hb (c5 u):=by
  change c5 (c5.symm (cL m hm C hC hb (c5 u)))=_;exact c5.apply_symm_apply _
 rw[heq];exact nx (c5 u)
def s4 (p:Engel):ℝ:=(1+p 0^2+p 1^2)⁻¹
lemma cM(p:Engel):0<s4 p:=by
 unfold s4;positivity
lemma ju(p:Engel):s4 p<=1:=by
 unfold s4;exact inv_le_one_of_one_le₀ (by nlinarith[sq_nonneg (p 0),sq_nonneg (p 1)])
lemma jv:ContDiff ℝ ∞ s4:=by
 unfold s4;refine ContDiff.inv (by fun_prop) (λp=>by positivity)
def w7:L2→L[ℂ] L2:=jt (λp=>(s4 p:ℂ)) (Complex.continuous_ofReal.comp jv.continuous).measurable 1 zero_le_one (λp=>by
   rw[Complex.norm_real,Real.norm_of_nonneg (cM p).le];exact ju p)
lemma cN(u:L2):(c5 (w7 u):Engel->ℂ)=ᵐ[volume] λp=>(s4 p:ℂ)*c5 u p:=yi u
lemma yj:0<=w7:=by
 rw[ContinuousLinearMap.nonneg_iff_isPositive,ContinuousLinearMap.isPositive_iff_complex];intro u;have h1:inner ℂ (w7 u) u=((∫p:Engel,s4 p*‖c5 u p‖^2:ℝ):ℂ):=by
  rw[<-c5.inner_map_map (w7 u) u,MeasureTheory.L2.inner_def];have h2:(∫p:Engel,inner ℂ (c5 (w7 u) p) (c5 u p))=∫p:Engel,((s4 p*‖c5 u p‖^2:ℝ):ℂ):=by
   apply integral_congr_ae;filter_upwards [cN u]with p hp;rw[hp,RCLike.inner_apply',map_mul,Complex.conj_ofReal,mul_assoc,mul_comm (starRingEnd ℂ (c5 u p)),Complex.mul_conj,Complex.normSq_eq_norm_sq];push_cast;rfl
  rw[h2,integral_complex_ofReal]
 rw[h1,RCLike.re_to_complex,Complex.ofReal_re];exact⟨rfl,integral_nonneg λp=>mul_nonneg (cM p).le (sq_nonneg _)⟩
lemma yk:‖w7‖<=1:=by
 apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one;intro u;rw[one_mul,<-c5.norm_map (w7 u),<-c5.norm_map u];apply Lp.norm_le_norm_of_ae_le;filter_upwards [cN u]with p hp;rw[hp,norm_mul,Complex.norm_real,Real.norm_of_nonneg (cM p).le];exact mul_le_of_le_one_left (norm_nonneg _) (ju p)
lemma yl:Function.Injective w7:=by
 intro u v ym;have h0:w7 (u-v)=0:=by rw[map_sub,ym,sub_self]
 have h1:c5 (w7 (u-v))=0:=by rw[h0,map_zero]
 have h2:(c5 (w7 (u-v)):Engel->ℂ)=ᵐ[volume] 0:=by rw[h1];exact Lp.coeFn_zero _ _ _
 have h3:(c5 (u-v):Engel->ℂ)=ᵐ[volume] 0:=by
  filter_upwards [cN (u-v),h2]with p j3 k0;rw[j3]at k0;have B7:(s4 p:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (cM p).ne';exact(mul_eq_zero.mp k0).resolve_left B7
 have h4:c5 (u-v)=0:=Lp.ext (h3.trans (Lp.coeFn_zero _ _ _).symm);exact sub_eq_zero.mp (c5.injective (by rw[h4,map_zero]))
lemma yo{f:Engel->ℂ}(hf:ContDiff ℝ ∞ f)(hc:HasCompactSupport f):
 let u:L2:=((hf.add (((j8 0 (j8 0 hf)).add (j8 1 (j8 1 hf))).neg)).continuous.memLp_of_hasCompactSupport (hc.add (((l7 0 (l7 0 hc)).add (l7 1 (l7 1 hc))).neg))).toLp _
 (w7 u:Engel->ℂ)=ᵐ[volume] f:=by
 intro u;let C5:L2:=(hf.continuous.memLp_of_hasCompactSupport hc).toLp f;have h0:=dv 0 (j8 0 hf) (l7 0 hc);have yq:=dv 0 hf hc;have h1:=dv 1 (j8 1 hf) (l7 1 hc);have t9:=dv 1 hf hc;let Y6:L2:=((j8 0 (j8 0 hf)).continuous.memLp_of_hasCompactSupport (l7 0 (l7 0 hc))).toLp _;let Y7:L2:=((j8 1 (j8 1 hf)).continuous.memLp_of_hasCompactSupport (l7 1 (l7 1 hc))).toLp _
 have jw:u=C5-(Y6+Y7):=by
  have Y5:(u:Engel->ℂ)=ᵐ[volume] λx=>f x+-(a8 0 (a8 0 f) x+a8 1 (a8 1 f) x):=((hf.add (((j8 0 (j8 0 hf)).add (j8 1 (j8 1 hf))).neg)).continuous.memLp_of_hasCompactSupport (hc.add (((l7 0 (l7 0 hc)).add (l7 1 (l7 1 hc))).neg))).coeFn_toLp
  apply Lp.ext;filter_upwards [Y5,Lp.coeFn_sub C5 (Y6+Y7),Lp.coeFn_add Y6 Y7,(hf.continuous.memLp_of_hasCompactSupport hc).coeFn_toLp,((j8 0 (j8 0 hf)).continuous.memLp_of_hasCompactSupport (l7 0 (l7 0 hc))).coeFn_toLp,((j8 1 (j8 1 hf)).continuous.memLp_of_hasCompactSupport (l7 1 (l7 1 hc))).coeFn_toLp]with x J3 N4 jx yr ys yt;rw[J3,N4,Pi.sub_apply,jx,Pi.add_apply,yr,ys,yt];ring
 have yu:c5 (w7 u)=c5 C5:=by
  apply Lp.ext;have yv:c5 u=c5 C5-(c5 Y6+c5 Y7):=by rw[jw,map_sub,map_add]
  have yw:(c5 u:Engel->ℂ)=ᵐ[volume] λp=>c5 C5 p-(c5 Y6 p+c5 Y7 p):=by
   rw[yv];filter_upwards [Lp.coeFn_sub (c5 C5) (c5 Y6+c5 Y7),Lp.coeFn_add (c5 Y6) (c5 Y7)]with p j3 k0;rw[j3,Pi.sub_apply,k0,Pi.add_apply]
  filter_upwards [cN u,yw,h0,yq,h1,t9]with p j3 k0 Y8 yx B9 yy;rw[j3,k0,Y8,yx,B9,yy];have v3:(s4 p:ℂ)*(1+(p 0:ℂ)^2+(p 1:ℂ)^2)=1:=by
   unfold s4;have B7:(1+p 0^2+p 1^2:ℝ)≠0:=by positivity
   exact_mod_cast inv_mul_cancel₀ B7
  have aA0:c5 C5 p-(Complex.I*(p 0:ℂ)*(Complex.I*(p 0:ℂ)*c5 C5 p)+Complex.I*(p 1:ℂ)*(Complex.I*(p 1:ℂ)*c5 C5 p))=(1+(p 0:ℂ)^2+(p 1:ℂ)^2)*c5 C5 p:=by
   linear_combination-(p 0:ℂ)^2*c5 C5 p*Complex.I_sq-(p 1:ℂ)^2*c5 C5 p*Complex.I_sq
  rw[aA0,<-mul_assoc,v3,one_mul]
 have heq:w7 u=C5:=c5.injective yu;rw[heq];exact(hf.continuous.memLp_of_hasCompactSupport hc).coeFn_toLp
end c8
open OMA.S_arxiv_2610_08976
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff ENNReal Topology Real
noncomputable section
namespace a5
def a8 (i:Fin 4) (f:Engel->ℂ) (x:Engel):ℂ:=fderiv ℝ f x (Pi.single i 1)
def d9 (i:Fin 4):ℕ→(Engel->ℂ)→(Engel->ℂ)
 | 0,f=>f
 | n+1,f=>a8 i (d9 i n f)
lemma j8(i:Fin 4){f:Engel->ℂ}(hf:ContDiff ℝ ∞ f):ContDiff ℝ ∞ (a8 i f):=(hf.fderiv_right (by simp)).clm_apply contDiff_const
lemma am(i:Fin 4)(n:ℕ){f:Engel->ℂ}(hf:ContDiff ℝ ∞ f):ContDiff ℝ ∞ (d9 i n f):=by
 induction n with
 | zero=>exact hf
 | succ m ih=>exact j8 i ih
lemma ny(i:Fin 4)(f:Engel->ℂ):tsupport (a8 i f)⊆tsupport f:=by
 refine closure_minimal ?_ (isClosed_tsupport f);intro x hx
 by_contra hn
 exact hx (by simp[a8,fderiv_of_notMem_tsupport ℝ hn])
lemma nz(i:Fin 4)(n:ℕ)(f:Engel->ℂ):tsupport (d9 i n f)⊆tsupport f:=by
 induction n with
 | zero=>exact Subset.rfl
 | succ m ih=>exact(ny i _).trans ih
lemma l7(i:Fin 4){f:Engel->ℂ}(hc:HasCompactSupport f):HasCompactSupport (a8 i f):=hc.of_isClosed_subset (isClosed_tsupport _) (ny i f)
lemma aA1(i:Fin 4)(n:ℕ){f:Engel->ℂ}(hc:HasCompactSupport f):HasCompactSupport (d9 i n f):=hc.of_isClosed_subset (isClosed_tsupport _) (nz i n f)
def c0 (z:Engel):ℝ:=∏i:Fin 4,(1+z i^2)⁻¹
lemma jy(z:Engel):0<c0 z:=by
 unfold c0;exact Finset.prod_pos λi _=>by positivity
lemma n2(z:Engel):0<=c0 z:=(jy z).le
lemma pA(z:Engel):c0 z<=1:=by
 unfold c0;exact Finset.prod_le_one (λi _=>by positivity) (λi _=>inv_le_one_of_one_le₀ (by nlinarith[sq_nonneg (z i)]))
lemma F0:Continuous c0:=by
 unfold c0;refine continuous_finsetProd _ λi _=>?_;exact(continuous_const.add ((continuous_apply i).pow 2)).inv₀ λz=>
  ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg (z i)))
lemma ao:Integrable c0 volume:=by
 unfold c0;exact Integrable.fintype_prod (f:=λ(_:Fin 4) (x:ℝ)=>(1+x^2)⁻¹) λ_=>integrable_inv_one_add_sq
lemma cO:MemLp c0 2 volume:=by
 apply(memLp_two_iff_integrable_sq_norm F0.aestronglyMeasurable).mpr;refine ao.mono' (F0.norm.pow 2).aestronglyMeasurable (ae_of_all _ λz=>?_);rw[Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (n2 z)];nlinarith[n2 z,pA z]
lemma jz(z:Engel):(1+‖z‖)⁻¹^8<=c0 z:=by
 have h1:∀i:Fin 4,(1+‖z‖)⁻¹^2<=(1+z i^2)⁻¹:=by
  intro i;rw[inv_pow];refine inv_anti₀ (by positivity) ?_;have hi: |z i|<=‖z‖:=by rw[<-Real.norm_eq_abs];exact norm_le_pi_norm z i
  have p2:z i^2<=‖z‖^2:=by nlinarith[abs_nonneg (z i),sq_abs (z i)]
  nlinarith[norm_nonneg z]
 have G7:∏_i:Fin 4,(1+‖z‖)⁻¹^2<=∏i:Fin 4,(1+z i^2)⁻¹:=Finset.prod_le_prod (λ_ _=>by positivity) (λi _=>h1 i);simpa[c0,<-pow_mul]using G7
lemma jr(i:Fin 4)(z:Engel){f:Engel->ℂ} (hf:ContDiff ℝ ∞ f)(hc:HasCompactSupport f):Complex.I*(z i:ℂ)*(∫p:Engel,Complex.exp (Complex.I*((∑j:Fin 4,z j*p j:ℝ):ℂ))*f p)=-(∫p:Engel,Complex.exp (Complex.I*((∑j:Fin 4,z j*p j:ℝ):ℂ))*a8 i f p):=by
 let g (p:Engel):ℂ:=Complex.exp (Complex.I*((∑j:Fin 4,z j*p j:ℝ):ℂ));let L:Engel→L[ℝ] ℝ:=LinearMap.toContinuousLinearMap
  {toFun:=λv:Engel=>∑j:Fin 4,z j*v j
   map_add':=λa b=>by simp[mul_add,Finset.sum_add_distrib]
   map_smul':=λc a=>by
    simp only[Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum];refine Finset.sum_congr rfl λ_ _=>by ring}
 have cH:∀p,HasFDerivAt g (ContinuousLinearMap.smulRight L (Complex.I*g p)) p:=by
  intro p;have h1:HasFDerivAt (λx:Engel=>Complex.I*((∑j:Fin 4,z j*x j:ℝ):ℂ)) ((Complex.I:ℂ)•(Complex.ofRealCLM.comp L)) p:=by
   have G4:=(Complex.ofRealCLM.hasFDerivAt.comp p L.hasFDerivAt).const_mul Complex.I;exact G4.congr_fderiv (ContinuousLinearMap.ext λv=>by simp[L])
  have h2:=(Complex.hasDerivAt_exp _).comp_hasFDerivAt p h1;exact h2.congr_fderiv (ContinuousLinearMap.ext λv=>by simp[g,L,Complex.real_smul];ring)
 have cI (p:Engel):fderiv ℝ g p (Pi.single i 1)=Complex.I*(z i:ℂ)*g p:=by
  rw[(cH p).fderiv];simp only[ContinuousLinearMap.smulRight_apply,L,LinearMap.coe_toContinuousLinearMap',LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,Complex.real_smul];ring
 have Y4:Continuous g:=by unfold g;fun_prop
 have z7:Integrable (λp=>fderiv ℝ g p (Pi.single i 1)*f p) volume:=by
  simp_rw[cI];exact((continuous_const.mul Y4).mul hf.continuous).integrable_of_hasCompactSupport hc.mul_left
 have x6:Integrable (λp=>g p*fderiv ℝ f p (Pi.single i 1)) volume:=(Y4.mul (j8 i hf).continuous).integrable_of_hasCompactSupport (l7 i hc).mul_left;have U4:Integrable (λp=>g p*f p) volume:=(Y4.mul hf.continuous).integrable_of_hasCompactSupport hc.mul_left;have h:=integral_bilinear_fderiv_right_eq_neg_left_of_integrable (B:=ContinuousLinearMap.mul ℝ ℂ) (f:=g) (g:=f) (v:=Pi.single i 1) z7 x6 U4 (λp _=>(cH p).differentiableAt) (λp _=>hf.differentiable (by simp) p);simp only[ContinuousLinearMap.mul_apply',cI]at h;have hmul:(∫p:Engel,Complex.I*(z i:ℂ)*g p*f p)=Complex.I*(z i:ℂ)*∫p:Engel,g p*f p:=by
  rw[<-integral_const_mul];refine integral_congr_ae (ae_of_all _ λp=>by ring)
 rw[hmul]at h;have h':(∫p:Engel,Complex.exp (Complex.I*((∑j:Fin 4,z j*p j:ℝ):ℂ))*a8 i f p)=-(Complex.I*(z i:ℂ)*∫p:Engel,Complex.exp (Complex.I*((∑j:Fin 4,z j*p j:ℝ):ℂ))*f p):=h;linear_combination h'
lemma pB(i:Fin 4)(n:ℕ)(z:Engel){f:Engel->ℂ} (hf:ContDiff ℝ ∞ f)(hc:HasCompactSupport f):(Complex.I*(z i:ℂ))^n*(∫p:Engel,Complex.exp (Complex.I*((∑j:Fin 4,z j*p j:ℝ):ℂ))*f p)=(-1:ℂ)^n*(∫p:Engel,Complex.exp (Complex.I*((∑j:Fin 4,z j*p j:ℝ):ℂ))*d9 i n f p):=by
 induction n with
 | zero=>simp[d9]
 | succ m ih=>
  rw[pow_succ',mul_assoc,ih,mul_left_comm,jr i z (am i m hf) (aA1 i m hc)];simp[d9,pow_succ]
lemma aA2(N:ℕ){f:Engel->ℂ}(hf:ContDiff ℝ ∞ f)(hc:HasCompactSupport f)(z:Engel):(1+‖z‖)^N*‖∫p:Engel,Complex.exp (Complex.I*((∑j:Fin 4,z j*p j:ℝ):ℂ))*f p‖<=2^N*((∫p:Engel,‖f p‖)+∑i:Fin 4,∫p:Engel,‖d9 i N f p‖):=by
 let Y9:=∫p:Engel,Complex.exp (Complex.I*((∑j:Fin 4,z j*p j:ℝ):ℂ))*f p;have h0:‖Y9‖<=∫p:Engel,‖f p‖:=by
  refine(norm_integral_le_integral_norm _).trans_eq ?_;refine integral_congr_ae (ae_of_all _ λp=>?_);dsimp only;rw[norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul]
 have hi (i:Fin 4): |z i|^N*‖Y9‖<=∫p:Engel,‖d9 i N f p‖:=by
  have hpow:=congrArg norm (pB i N z hf hc);simp only[norm_mul,norm_pow,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,norm_neg,norm_one,one_pow]at hpow;rw[hpow];refine(norm_integral_le_integral_norm _).trans_eq ?_;refine integral_congr_ae (ae_of_all _ λp=>?_);dsimp only;rw[norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul]
 have aA3:‖z‖^N*‖Y9‖<=∑i:Fin 4,∫p:Engel,‖d9 i N f p‖:=by
  obtain⟨i₀,_,aA4⟩:=Finset.exists_mem_eq_sup' Finset.univ_nonempty (λi:Fin 4=>‖z i‖₊);have bk:‖z‖=|z i₀|:=by
   rw[Pi.norm_def,<-Real.norm_eq_abs];have aA5:(Finset.univ.sup λi:Fin 4=>‖z i‖₊)=‖z i₀‖₊ :=le_antisymm (Finset.sup_le λj _=>by
      rw[<-aA4];exact Finset.le_sup' (λi:Fin 4=>‖z i‖₊) (Finset.mem_univ j))
     (Finset.le_sup (f:=λi:Fin 4=>‖z i‖₊) (Finset.mem_univ i₀))
   rw[aA5,coe_nnnorm]
  rw[bk];exact(hi i₀).trans (Finset.single_le_sum (f:=λj=>∫p:Engel,‖d9 j N f p‖) (λj _=>integral_nonneg λ_=>norm_nonneg _) (Finset.mem_univ i₀))
 have aA6:(1+‖z‖)^N<=2^N*(1+‖z‖^N):=by
  rcases le_total 1 ‖z‖ with e5 | e5
  ·have h1:1+‖z‖<=2*‖z‖:=by linarith
   calc(1+‖z‖)^N<=(2*‖z‖)^N:=pow_le_pow_left₀ (by positivity) h1 N
    _=2^N*‖z‖^N:=mul_pow 2 ‖z‖ N
    _<=2^N*(1+‖z‖^N):=by
     have:(0:ℝ)<=2^N:=by positivity
     nlinarith
  ·have h1:1+‖z‖<=2:=by linarith
   calc(1+‖z‖)^N<=2^N:=pow_le_pow_left₀ (by positivity) h1 N
    _=2^N*1:=(mul_one _).symm
    _<=2^N*(1+‖z‖^N):=by
     have:(0:ℝ)<=2^N:=by positivity
     have:(0:ℝ)<=‖z‖^N:=by positivity
     nlinarith
 calc
  (1+‖z‖)^N*‖Y9‖
  <=2^N*(1+‖z‖^N)*‖Y9‖:=mul_le_mul_of_nonneg_right aA6 (norm_nonneg _)
  _=2^N*(‖Y9‖+‖z‖^N*‖Y9‖):=by ring
  _<=2^N*((∫p:Engel,‖f p‖)+∑i:Fin 4,∫p:Engel,‖d9 i N f p‖):=mul_le_mul_of_nonneg_left (add_le_add h0 aA3) (by positivity)
lemma kA(N:ℕ){f:Engel->ℂ}(hf:ContDiff ℝ ∞ f)(hc:HasCompactSupport f)(z:Engel):‖∫p:Engel,Complex.exp (Complex.I*((∑j:Fin 4,z j*p j:ℝ):ℂ))*f p‖<=(2^N*((∫p:Engel,‖f p‖)+∑i:Fin 4,∫p:Engel,‖d9 i N f p‖))*(1+‖z‖)⁻¹^N:=by
 have j7:0<(1+‖z‖)^N:=by positivity
 rw[inv_pow,<-div_eq_mul_inv,le_div_iff₀' j7];exact aA2 N hf hc z
lemma cP{f:Engel->ℂ}(hf:ContDiff ℝ ∞ f)(hc:HasCompactSupport f)(z:Engel):‖∫p:Engel,Complex.exp (Complex.I*((∑j:Fin 4,z j*p j:ℝ):ℂ))*f p‖<=(2^8*((∫p:Engel,‖f p‖)+∑i:Fin 4,∫p:Engel,‖d9 i 8 f p‖))*c0 z:=by
 refine(kA 8 hf hc z).trans ?_;refine mul_le_mul_of_nonneg_left (jz z) ?_;have h1:0<=∫p:Engel,‖f p‖:=integral_nonneg λ_=>norm_nonneg _
 have h2:0<=∑i:Fin 4,∫p:Engel,‖d9 i 8 f p‖:=Finset.sum_nonneg λ_ _=>integral_nonneg λ_=>norm_nonneg _
 positivity
section aA7
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
omit [CompleteSpace V] in
lemma q5{F:Engel×Engel->V}(hF:ContDiff ℝ ∞ F)(j4:HasCompactSupport F)(q:Engel):MemLp (λp=>F (q,p)) 2 volume:=by
 have q7:Continuous (λp=>F (q,p)):=hF.continuous.comp (continuous_const.prodMk continuous_id);have hcomp:HasCompactSupport (λp=>F (q,p)):=by
  refine IsCompact.of_isClosed_subset (j4.image continuous_snd) (isClosed_tsupport _) ?_;refine closure_minimal ?_ (j4.image continuous_snd).isClosed;intro p hp;exact⟨(q,p),subset_closure hp,rfl⟩
 exact q7.memLp_of_hasCompactSupport hcomp
def d7 {F:Engel×Engel->V} (hF:ContDiff ℝ ∞ F) (j4:HasCompactSupport F) (q:Engel):Lp V 2 (volume:Measure Engel):=(q5 hF j4 q).toLp (λp=>F (q,p))
private def x9 (V:Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (u:Lp (Engel→L[ℝ] V) 2 (volume:Measure Engel)) (v:Engel):Lp V 2 (volume:Measure Engel):=((ContinuousLinearMap.apply ℝ V v).comp_memLp u).toLp (λp=>u p v)
private lemma B0(V:Type*)[NormedAddCommGroup V][NormedSpace ℝ V] (u:Lp (Engel→L[ℝ] V) 2 (volume:Measure Engel))(v:Engel):(x9 V u v:Engel->V)=ᵐ[volume] λp=>u p v:=((ContinuousLinearMap.apply ℝ V v).comp_memLp u).coeFn_toLp
private def aA8 (V:Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (u:Lp (Engel→L[ℝ] V) 2 (volume:Measure Engel)):Engel→L[ℝ] Lp V 2 (volume:Measure Engel):=LinearMap.mkContinuous
  {toFun:=x9 V u
   map_add':=λv w=>by
    apply Lp.ext;filter_upwards [B0 V u (v+w),Lp.coeFn_add (x9 V u v) (x9 V u w),B0 V u v,B0 V u w]with p h1 h2 h3 h4;rw[h1,h2,Pi.add_apply,h3,h4,map_add]
   map_smul':=λc v=>by
    apply Lp.ext;filter_upwards [B0 V u (c•v),Lp.coeFn_smul c (x9 V u v),B0 V u v]with p h1 h2 h3;rw[RingHom.id_apply,h1,h2,Pi.smul_apply,h3,map_smul]}
  ‖u‖ (λv=>by
   change ‖x9 V u v‖<=‖u‖*‖v‖;rw[mul_comm];apply Lp.norm_le_mul_norm_of_ae_le_mul;filter_upwards [B0 V u v]with p hp;rw[hp,mul_comm];exact ContinuousLinearMap.le_opNorm (u p) v)
def U8 (V:Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]:Lp (Engel→L[ℝ] V) 2 (volume:Measure Engel)→L[ℝ] (Engel→L[ℝ] Lp V 2 (volume:Measure Engel)):=LinearMap.mkContinuous
  {toFun:=aA8 V
   map_add':=λu w=>by
    refine ContinuousLinearMap.ext λv=>Lp.ext ?_;change(x9 V (u+w) v:Engel->V)=ᵐ[volume] (x9 V u v+x9 V w v:Lp V 2 volume);filter_upwards [B0 V (u+w) v,Lp.coeFn_add (x9 V u v) (x9 V w v),B0 V u v,B0 V w v,Lp.coeFn_add u w]with p h1 h2 h3 h4 h5;rw[h1,h2,Pi.add_apply,h3,h4,h5,Pi.add_apply,add_apply]
   map_smul':=λc u=>by
    refine ContinuousLinearMap.ext λv=>Lp.ext ?_;change(x9 V (c•u) v:Engel->V)=ᵐ[volume] (c•x9 V u v:Lp V 2 volume);filter_upwards [B0 V (c•u) v,Lp.coeFn_smul c (x9 V u v),B0 V u v,Lp.coeFn_smul c u]with p h1 h2 h3 h4;rw[h1,h2,Pi.smul_apply,h3,h4,Pi.smul_apply,smul_apply]}
  1 (λu=>by
   rw[one_mul];refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) λv=>?_;change ‖x9 V u v‖<=‖u‖*‖v‖;rw[mul_comm];apply Lp.norm_le_mul_norm_of_ae_le_mul;filter_upwards [B0 V u v]with p hp;rw[hp,mul_comm];exact ContinuousLinearMap.le_opNorm (u p) v)
lemma aA9(V:Type*)[NormedAddCommGroup V][NormedSpace ℝ V] (u:Lp (Engel→L[ℝ] V) 2 (volume:Measure Engel))(v:Engel):(U8 V u v:Engel->V)=ᵐ[volume] λp=>u p v:=B0 V u v
def d1 (F:Engel×Engel->V) (qp:Engel×Engel):Engel→L[ℝ] V:=(fderiv ℝ F qp).comp (ContinuousLinearMap.inl ℝ Engel Engel)
omit [CompleteSpace V] in
lemma C6{F:Engel×Engel->V}(hF:ContDiff ℝ ∞ F):ContDiff ℝ ∞ (d1 F):=((ContinuousLinearMap.compL ℝ Engel (Engel×Engel) V).flip (ContinuousLinearMap.inl ℝ Engel Engel)).contDiff.comp (hF.fderiv_right (by simp))
omit [CompleteSpace V] in
lemma F1{F:Engel×Engel->V}(j4:HasCompactSupport F):HasCompactSupport (d1 F):=by
 refine IsCompact.of_isClosed_subset j4 (isClosed_tsupport _) ?_;refine closure_minimal ?_ (isClosed_tsupport F);intro x hx
 by_contra hn
 exact hx (by simp[d1,fderiv_of_notMem_tsupport ℝ hn])
lemma eA{F:Engel×Engel->V}(hF:ContDiff ℝ ∞ F)(j4:HasCompactSupport F) (j9:Engel):HasFDerivAt (d7 hF j4) (U8 V (d7 (C6 hF) (F1 j4) j9)) j9:=by
 let K:Set Engel:=Prod.snd '' tsupport F;have E7:IsCompact K:=j4.image continuous_snd;obtain⟨R,hR⟩:=E7.isBounded.subset_closedBall (0:Engel);let B:Set Engel:=closedBall 0 (max R 1);have kB:MeasurableSet B:=isClosed_closedBall.measurableSet;have C7:volume B<⊤:=(isCompact_closedBall _ _).measure_lt_top;have B1:∀q p,p∉B->F (q,p)=0∧d1 F (q,p)=0:=by
  intro q p hp;have hnot:(q,p)∉tsupport F:=λh=>
   hp (closedBall_subset_closedBall (le_max_left R 1) (hR ⟨(q,p),h,rfl⟩))
  exact⟨image_eq_zero_of_notMem_tsupport hnot,by simp[d1,fderiv_of_notMem_tsupport ℝ hnot]⟩
 have cQ:0<Real.sqrt (volume.real B):=by
  apply Real.sqrt_pos.mpr;exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 (by positivity)).ne' C7.ne
 rw[hasFDerivAt_iff_isLittleO_nhds_zero];rw[Asymptotics.isLittleO_iff];intro ε hε;let ε':ℝ:=ε/Real.sqrt (volume.real B);have kC:0<ε':=div_pos hε cQ;have U9:UniformContinuousOn (d1 F) (closedBall j9 1×ˢ B):=((isCompact_closedBall j9 1).prod (isCompact_closedBall _ _)).uniformContinuousOn_of_continuous (C6 hF).continuous.continuousOn;rw[Metric.uniformContinuousOn_iff]at U9;obtain⟨δ,z4,aB0⟩:=U9 ε' kC;filter_upwards [Metric.ball_mem_nhds (0:Engel) (lt_min z4 zero_lt_one)]with h hh;rw[mem_ball,dist_zero_right]at hh;have kD:‖h‖<δ:=lt_of_lt_of_le hh (min_le_left _ _);have ah1:‖h‖<1:=lt_of_lt_of_le hh (min_le_right _ _);have aq:∀p:Engel,‖F (j9+h,p)-F (j9,p)-d1 F (j9,p) h‖<=B.indicator (λ_=>ε'*‖h‖) p:=by
  intro p;by_cases hp:p∈B
  ·rw[indicator_of_mem hp];let g (t:ℝ):V:=F (j9+t•h,p)-t•d1 F (j9,p) h;have N9:∀t∈Icc (0:ℝ) 1,HasDerivWithinAt g ((d1 F (j9+t•h,p)-d1 F (j9,p)) h) (Icc 0 1) t:=by
    intro t _;have Z0:HasDerivAt (λs:ℝ=>(j9+s•h,p)) (h,(0:Engel)) t:=by
     have h1:HasDerivAt (λs:ℝ=>j9+s•h) h t:=by
      simpa using((hasDerivAt_id t).smul_const h).const_add j9
     exact h1.prodMk (hasDerivAt_const t p)
    have hF1:HasDerivAt (λs:ℝ=>F (j9+s•h,p)) (d1 F (j9+t•h,p) h) t:=(hF.differentiable (by simp) (j9+t•h,p)).hasFDerivAt.comp_hasDerivAt t Z0;have hF2:HasDerivAt (λs:ℝ=>s•d1 F (j9,p) h) (d1 F (j9,p) h) t:=by
     simpa using(hasDerivAt_id t).smul_const (d1 F (j9,p) h)
    exact(hF1.sub hF2).hasDerivWithinAt
   have H2:∀t∈Icc (0:ℝ) 1,‖(d1 F (j9+t•h,p)-d1 F (j9,p)) h‖<=ε'*‖h‖:=by
    intro t ht;refine(ContinuousLinearMap.le_opNorm _ h).trans ?_;refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h);have F2:(j9+t•h,p)∈closedBall j9 1×ˢ B:=by
     refine⟨?_,hp⟩;rw[mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1];nlinarith[ht.2,norm_nonneg h]
    have kE:(j9,p)∈closedBall j9 1×ˢ B:=⟨mem_closedBall_self zero_le_one,hp⟩;have B8:dist (j9+t•h,p) (j9,p)<δ:=by
     rw[Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1];have:t*‖h‖<=‖h‖:=by nlinarith[ht.2,norm_nonneg h]
     exact this.trans_lt kD
    rw[<-dist_eq_norm];exact(aB0 _ F2 _ kE B8).le
   have C8:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le N9 H2 (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one);simpa[g,sub_right_comm]using C8
  ·rw[indicator_of_notMem hp,(B1 (j9+h) p hp).1,(B1 j9 p hp).1,(B1 j9 p hp).2];simp
 let kF:Lp ℝ 2 (volume:Measure Engel):=indicatorConstLp 2 kB C7.ne (ε'*‖h‖);have aB3:‖d7 hF j4 (j9+h)-d7 hF j4 j9-U8 V (d7 (C6 hF) (F1 j4) j9) h‖<=‖kF‖:=by
  apply Lp.norm_le_norm_of_ae_le;filter_upwards [Lp.coeFn_sub (d7 hF j4 (j9+h)-d7 hF j4 j9) (U8 V (d7 (C6 hF) (F1 j4) j9) h),Lp.coeFn_sub (d7 hF j4 (j9+h)) (d7 hF j4 j9),(q5 hF j4 (j9+h)).coeFn_toLp,(q5 hF j4 j9).coeFn_toLp,B0 V (d7 (C6 hF) (F1 j4) j9) h,(q5 (C6 hF) (F1 j4) j9).coeFn_toLp,indicatorConstLp_coeFn (p:=2) (hs:=kB) (hμs:=C7.ne) (c:=ε'*‖h‖)]with p j3 k0 m7 H4 P9 Q2 Q3;rw[j3,Pi.sub_apply,k0,Pi.sub_apply];change ‖((q5 hF j4 (j9+h)).toLp _:Engel->V) p-((q5 hF j4 j9).toLp _:Engel->V) p-(x9 V (d7 (C6 hF) (F1 j4) j9) h:Engel->V) p‖<=‖(indicatorConstLp 2 kB C7.ne (ε'*‖h‖):Engel->ℝ) p‖;rw[m7,H4,P9];unfold d7;rw[Q2,Q3];refine(aq p).trans ?_;rw[Real.norm_of_nonneg (indicator_nonneg (λ_ _=>by positivity) p)]
 refine aB3.trans ?_;have aB4:‖kF‖=ε'*‖h‖*Real.sqrt (volume.real B):=by
  unfold kF;rw[norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top,Real.norm_of_nonneg (by positivity),ENNReal.toReal_ofNat,<-Real.sqrt_eq_rpow]
 rw[aB4];unfold ε';have:ε/Real.sqrt (volume.real B)*‖h‖*Real.sqrt (volume.real B)=ε*‖h‖:=by
  field_simp[cQ.ne']
 exact this.le
lemma aB5(n:ℕ):∀ {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {F:Engel×Engel->V} (hF:ContDiff ℝ ∞ F) (j4:HasCompactSupport F),ContDiff ℝ n (d7 hF j4):=by
 induction n with
 | zero=>
  intro V _ _ _ F hF j4;rw[Nat.cast_zero,contDiff_zero];exact continuous_iff_continuousAt.mpr λq=>(eA hF j4 q).continuousAt
 | succ m ih=>
  intro V _ _ _ F hF j4;rw[Nat.cast_succ,contDiff_succ_iff_fderiv];refine⟨λq=>(eA hF j4 q).differentiableAt,by simp,?_⟩;have heq:fderiv ℝ (d7 hF j4)=λq=>U8 V (d7 (C6 hF) (F1 j4) q):=funext λq=>(eA hF j4 q).fderiv
  rw[heq];exact(U8 V).contDiff.of_le le_top |>.comp (ih (C6 hF) (F1 j4))
lemma aB6{F:Engel×Engel->V}(hF:ContDiff ℝ ∞ F)(j4:HasCompactSupport F):ContDiff ℝ ∞ (d7 hF j4):=contDiff_infty.mpr λn=>aB5 n hF j4
end aA7
end a5
open OMA.S_arxiv_2610_08976
open Filter MeasureTheory Set Metric
open scoped ContDiff Topology Real
noncomputable section
namespace c6
def Z1:ContDiffBump (3/2:ℝ):=⟨1/8,1/4,by norm_num,by norm_num⟩
def l0 (y:ℝ):ℂ:=if 1/4<=y then(Z1 (y⁻¹-1):ℂ)else 0
lemma eB(y:ℝ)(hy:y<=4/11):l0 y=0:=by
 unfold l0
 split_ifs with h
 ·have j7:0<y:=by linarith
  have v3:11/4<=y⁻¹:=by
   rw[le_inv_comm₀ (by norm_num) j7];linarith
  have B8:1/4<=dist (y⁻¹-1) (3/2):=by
   rw[Real.dist_eq,abs_of_nonneg (by linarith)];linarith
  simp[Z1.zero_of_le_dist B8]
 ·rfl
lemma kG(y:ℝ)(hy:4/9<=y):l0 y=0:=by
 unfold l0
 split_ifs with h
 ·have j7:0<y:=by linarith
  have v3:y⁻¹<=9/4:=by
   rw[inv_le_comm₀ j7 (by norm_num)];linarith
  have B8:1/4<=dist (y⁻¹-1) (3/2):=by
   rw[Real.dist_eq,abs_of_nonpos (by linarith)];linarith
  simp[Z1.zero_of_le_dist B8]
 ·rfl
lemma cR:ContDiff ℝ ∞ l0:=by
 rw[contDiff_iff_contDiffAt];intro y;by_cases hy:y<1/3
 ·have w6:l0=ᶠ[𝓝 y] λ_=>0:=by
   filter_upwards [gt_mem_nhds hy]with x hx;exact eB x (by linarith)
  exact contDiffAt_const.congr_of_eventuallyEq w6
 ·push Not at hy
  have j7:1/4<y:=by linarith
  have heq:l0=ᶠ[𝓝 y] λx=>(Z1 (x⁻¹-1):ℂ):=by
   filter_upwards [lt_mem_nhds j7]with x hx;simp only[l0,if_pos hx.le]
  have v3:ContDiffAt ℝ ∞ (λx:ℝ=>x⁻¹-1) y:=(contDiffAt_id.inv (show y≠0 by linarith)).sub contDiffAt_const;exact(Complex.ofRealCLM.contDiff.contDiffAt.comp _ (Z1.contDiff.contDiffAt.comp _ v3)).congr_of_eventuallyEq heq
lemma aB7(m:ℕ){y:ℝ}(hy:y<1/3):iteratedDeriv m l0 y=0:=by
 have w6:l0=ᶠ[𝓝 y] λ_=>0:=by
  filter_upwards [gt_mem_nhds hy]with x hx;exact eB x (by linarith)
 rw[w6.iteratedDeriv_eq m];simp
lemma aB8(m:ℕ){y:ℝ}(hy:1/2<y):iteratedDeriv m l0 y=0:=by
 have w6:l0=ᶠ[𝓝 y] λ_=>0:=by
  filter_upwards [lt_mem_nhds hy]with x hx;exact kG x (by linarith)
 rw[w6.iteratedDeriv_eq m];simp
def H5 (y:ℝ):ℂ:=l0 (y-Int.floor y)
lemma pC:Function.Periodic H5 1:=by
 intro y;unfold H5;have aB9:Int.floor (y+1)=Int.floor y+1:=Int.floor_add_one y;rw[aB9];push_cast;ring_nf
lemma pD{y:ℝ}(h0:0<=y)(h1:y<1):H5 y=l0 y:=by
 unfold H5;have hf:Int.floor y=0:=Int.floor_eq_zero_iff.mpr ⟨h0,h1⟩;simp[hf]
lemma pE{y:ℝ}(h0:0<=y)(h1:y<=1):H5 y=l0 y:=by
 rcases eq_or_lt_of_le h1 with rfl | q8
 ·rw[show(1:ℝ)=0+1 by ring,pC 0,pD le_rfl zero_lt_one,zero_add,eB 0 (by norm_num),kG 1 (by norm_num)]
 ·exact pD h0 q8
lemma aC0:Continuous H5:=by
 rw[continuous_iff_continuousAt];intro y;let k:ℤ:=Int.floor y;by_cases aC1:y-(k:ℝ)<1/3
 ·have kH:(k:ℝ)-1/3<y:=by
   have:=Int.floor_le y;linarith
  have kI:y<(k:ℝ)+1/3:=by linarith
  have z3:H5=ᶠ[𝓝 y] λ_=>0:=by
   filter_upwards [Ioo_mem_nhds kH kI]with x hx;unfold H5;by_cases pF:(k:ℝ)<=x
   ·have H6:Int.floor x=k:=Int.floor_eq_iff.mpr ⟨pF,by linarith[hx.2]⟩;rw[H6];exact eB _ (by linarith[hx.2])
   ·push Not at pF
    have H6:Int.floor x=k-1:=Int.floor_eq_iff.mpr ⟨by push_cast;linarith[hx.1],by push_cast;linarith⟩;rw[H6];exact kG _ (by push_cast;linarith[hx.1])
  exact continuousAt_const.congr z3.symm
 ·push Not at aC1
  have kH:(k:ℝ)<y:=by linarith
  have kI:y<(k:ℝ)+1:=Int.lt_floor_add_one y
  have z3:H5=ᶠ[𝓝 y] λx=>l0 (x-(k:ℝ)):=by
   filter_upwards [Ioo_mem_nhds kH kI]with x hx;unfold H5;have H6:Int.floor x=k:=Int.floor_eq_iff.mpr ⟨hx.1.le,hx.2⟩;rw[H6]
  exact(cR.continuous.comp (continuous_id.sub continuous_const)).continuousAt.congr z3.symm
instance ah2:Fact ((0:ℝ)<1):=⟨zero_lt_one⟩
def eC:C(AddCircle (1:ℝ),ℂ):=⟨pC.lift,aC0.quotient_liftOn' _⟩
lemma pG(y:ℝ):eC (y:AddCircle (1:ℝ))=H5 y:=rfl
lemma aC2(m:ℕ){n:ℤ}(hn:n≠0):fourierCoeffOn (a:=(0:ℝ)) (b:=1) zero_lt_one l0 n=(1/(2*Real.pi*Complex.I*n))^m*fourierCoeffOn (a:=(0:ℝ)) (b:=1) zero_lt_one (iteratedDeriv m l0) n:=by
 induction m with
 | zero=>simp
 | succ k ih=>
  have q7:Continuous (iteratedDeriv k l0):=cR.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top);have P5:Differentiable ℝ (iteratedDeriv k l0):=cR.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k));have aC3:Continuous (iteratedDeriv (k+1) l0):=cR.continuous_iteratedDeriv (k+1) (WithTop.coe_le_coe.mpr le_top)
  have aZ:=fourierCoeffOn_of_hasDeriv_right (a:=(0:ℝ)) (b:=1) zero_lt_one (f:=iteratedDeriv k l0) (f':=iteratedDeriv (k+1) l0) hn q7.continuousOn (λx _=>by
    rw[iteratedDeriv_succ];exact(P5 x).hasDerivAt.hasDerivWithinAt)
   (aC3.intervalIntegrable 0 1)
  rw[aB8 k (y:=1) (by norm_num),aB7 k (y:=0) (by norm_num)]at aZ;simp only[sub_self,mul_zero,zero_sub,Complex.ofReal_one,Complex.ofReal_zero,sub_zero,one_mul]at aZ;rw[ih,aZ,pow_succ]
  have B7:(2*Real.pi*Complex.I*(n:ℂ))≠0:=by
   refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hn);exact Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp[B7]
lemma aC4(n:ℤ):fourierCoeff eC n=fourierCoeffOn (a:=(0:ℝ)) (b:=1) zero_lt_one l0 n:=by
 rw[fourierCoeff_eq_intervalIntegral _ _ 0,fourierCoeffOn_eq_integral];simp only[zero_add,sub_zero,one_div,inv_one,one_smul];refine intervalIntegral.integral_congr λx hx=>?_;rw[uIcc_of_le zero_le_one]at hx;rw[pG,pE hx.1 hx.2];simp only[fourier_coe_apply,sub_zero]
lemma aC5:∃c:ℤ->ℂ,Summable (λn:ℤ=>‖c n‖*(1+|(n:ℝ)|)^14)∧ ∀y∈Icc (0:ℝ) 1,HasSum (λn:ℤ=>c n*Complex.exp (2*Real.pi*Complex.I*n*y)) (l0 y):=by
 let c:ℤ->ℂ:=fourierCoeff eC;have bW:∃M:ℝ,0<=M∧ ∀n:ℤ,n≠0→‖c n‖<=M/|(n:ℝ)|^16:=by
  have q7:Continuous (iteratedDeriv 16 l0):=cR.continuous_iteratedDeriv 16 (WithTop.coe_le_coe.mpr le_top);obtain⟨B,hB⟩:=(isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn q7.continuousOn;let M:ℝ:=(max B 0)/(2*Real.pi)^16;refine⟨M,by unfold M;positivity,λn hn=>?_⟩;have h1:=aC4 n;rw[aC2 16 hn]at h1;change ‖fourierCoeff eC n‖<=_;rw[h1,norm_mul,norm_pow,norm_div,norm_one];have aC6:‖(2*Real.pi*Complex.I*(n:ℂ))‖=2*Real.pi*|(n:ℝ)|:=by
   rw[norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,Complex.norm_intCast]
  rw[aC6,div_pow,one_pow,mul_pow];have kJ:‖fourierCoeffOn zero_lt_one (iteratedDeriv 16 l0) n‖<=max B 0:=by
   rw[fourierCoeffOn_eq_integral];simp only[sub_zero,one_div,inv_one,one_smul];have h:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1) (f:=λx:ℝ=>fourier (-n) (x:AddCircle (1:ℝ))•iteratedDeriv 16 l0 x) (C:=max B 0) (λx hx=>by
     rw[uIoc_of_le zero_le_one]at hx;rw[smul_eq_mul,norm_mul];have eD:‖fourier (-n) (x:AddCircle (1:ℝ))‖=1:=by
      rw[fourier_coe_apply];have C9:2*Real.pi*Complex.I*((-n:ℤ):ℂ)*(x:ℂ)/(1:ℝ)=((2*Real.pi*((-n:ℤ):ℝ)*x:ℝ):ℂ)*Complex.I:=by push_cast;ring
      rw[C9,Complex.norm_exp_ofReal_mul_I]
     rw[eD,one_mul];exact(hB x ⟨hx.1.le,hx.2⟩).trans (le_max_left _ _))
   simpa using h
  calc
   1/((2*Real.pi)^16*|(n:ℝ)|^16)*
   ‖fourierCoeffOn zero_lt_one (iteratedDeriv 16 l0) n‖
   <=1/((2*Real.pi)^16*|(n:ℝ)|^16)*max B 0:=mul_le_mul_of_nonneg_left kJ (by positivity)
   _=M/|(n:ℝ)|^16:=by unfold M;ring
 obtain⟨M,hM,Q4⟩:=bW;have pH:Summable (λn:ℤ=>‖c n‖*(1+|(n:ℝ)|)^14):=by
  have pI:Summable (λk:ℕ=>((k:ℝ)^2)⁻¹):=by
   simp[Real.summable_nat_pow_inv]
  have hint:Summable (λn:ℤ=>((n:ℝ)^2)⁻¹):=by
   rw[summable_int_iff_summable_nat_and_neg];refine⟨pI,?_⟩;simp[pI]
  have cS:Summable (λn:ℤ=>(2^14*M)*((n:ℝ)^2)⁻¹):=hint.mul_left _;refine Summable.of_nonneg_of_le (λ_=>by positivity) ?_ (cS.add (summable_of_ne_finset_zero (s:={0}) (f:=λn:ℤ=>if n=0 then ‖c 0‖ else 0) (λn hn=>if_neg (by simpa using hn))));intro n;by_cases hn:n=0
  ·subst hn;simp
  ·have ah3:(1:ℝ)<=|(n:ℝ)|:=by exact_mod_cast Int.one_le_abs hn
   have pJ:(1+|(n:ℝ)|)^14<=(2*|(n:ℝ)|)^14:=pow_le_pow_left₀ (by positivity) (by linarith) 14;rw[mul_pow]at pJ;have j7:0< |(n:ℝ)|:=by linarith
   simp only[if_neg hn,add_zero]
   calc
    ‖c n‖*(1+|(n:ℝ)|)^14
    <=(M/|(n:ℝ)|^16)*(2^14*|(n:ℝ)|^14):=mul_le_mul (Q4 n hn) pJ (by positivity) (by positivity)
    _=(2^14*M)*((n:ℝ)^2)⁻¹:=by
     rw[<-sq_abs (n:ℝ)];field_simp[j7.ne']
 have aC7:Summable c:=by
  refine Summable.of_norm ?_;exact pH.of_nonneg_of_le (λ_=>norm_nonneg _) (λn=>
   le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by linarith[abs_nonneg (n:ℝ)])))
 refine⟨c,pH,λy hy=>?_⟩;have aq:=has_pointwise_sum_fourier_series_of_summable aC7 (y:AddCircle (1:ℝ));rw[pG,pE hy.1 hy.2]at aq;refine aq.congr_fun λn=>?_;simp[c,smul_eq_mul,div_one]
end c6
namespace c6
def p6 (i:Fin 4) (F:Engel×Engel->ℂ) (qp:Engel×Engel):ℂ:=fderiv ℝ F qp (0,Pi.single i 1)
def d4 (i:Fin 4):ℕ→(Engel×Engel->ℂ)→(Engel×Engel->ℂ)
 | 0,F=>F
 | n+1,F=>p6 i (d4 i n F)
lemma V0(i:Fin 4){F:Engel×Engel->ℂ}(hF:ContDiff ℝ ∞ F):ContDiff ℝ ∞ (p6 i F):=(hF.fderiv_right (by simp)).clm_apply contDiff_const
lemma ar(i:Fin 4)(F:Engel×Engel->ℂ):tsupport (p6 i F)⊆tsupport F:=by
 refine closure_minimal ?_ (isClosed_tsupport F);intro x hx
 by_contra hn
 exact hx (by simp[p6,fderiv_of_notMem_tsupport ℝ hn])
lemma aC8(i:Fin 4){F G:Engel×Engel->ℂ} (hF:ContDiff ℝ ∞ F)(hG:ContDiff ℝ ∞ G)(qp:Engel×Engel):p6 i (λz=>F z*G z) qp=p6 i F qp*G qp+F qp*p6 i G qp:=by
 have h1:=(hF.differentiable (by simp) qp).hasFDerivAt;have h2:=(hG.differentiable (by simp) qp).hasFDerivAt;have hm:HasFDerivAt (λz=>F z*G z) (F qp•fderiv ℝ G qp+G qp•fderiv ℝ F qp) qp:=h1.mul h2;change fderiv ℝ (λz=>F z*G z) qp (0,Pi.single i 1)=_;rw[hm.fderiv];simp only[add_apply,smul_apply,smul_eq_mul,p6];ring
lemma aC9(i:Fin 4)(σ:ℝ){ρ:Engel×Engel->ℝ}(K5:ContDiff ℝ ∞ ρ) (qp:Engel×Engel):p6 i (λz=>Complex.exp (2*Real.pi*Complex.I*σ*ρ z)) qp=2*Real.pi*Complex.I*σ*(fderiv ℝ ρ qp (0,Pi.single i 1):ℂ)*Complex.exp (2*Real.pi*Complex.I*σ*ρ qp):=by
 have h1:=(K5.differentiable (by simp) qp).hasFDerivAt;have h2:=((Complex.ofRealCLM.hasFDerivAt.comp qp h1).const_mul (2*Real.pi*Complex.I*σ));have h3:HasFDerivAt (λz=>Complex.exp (2*Real.pi*Complex.I*σ*ρ z)) _ qp:=(Complex.hasDerivAt_exp _).comp_hasFDerivAt qp h2;change fderiv ℝ (λz=>Complex.exp (2*Real.pi*Complex.I*σ*ρ z)) qp (0,Pi.single i 1)=_;rw[h3.fderiv];simp only[smul_apply,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,smul_eq_mul];ring
lemma pK(i:Fin 4){ι:Type*}(s:Finset ι){F:ι->Engel×Engel->ℂ} (hF:∀r∈s,ContDiff ℝ ∞ (F r))(qp:Engel×Engel):p6 i (λz=>∑r∈s,F r z) qp=∑r∈s,p6 i (F r) qp:=by
 have hd:HasFDerivAt (λz=>∑r∈s,F r z) (∑r∈s,fderiv ℝ (F r) qp) qp:=HasFDerivAt.fun_sum λr hr=>((hF r hr).differentiable (by simp) qp).hasFDerivAt
 change fderiv ℝ (λz=>∑r∈s,F r z) qp (0,Pi.single i 1)=_;rw[hd.fderiv];simp[p6]
lemma pL(i:Fin 4)(c:ℂ){F:Engel×Engel->ℂ}(hF:ContDiff ℝ ∞ F) (qp:Engel×Engel):p6 i (λz=>c*F z) qp=c*p6 i F qp:=by
 have hd:=((hF.differentiable (by simp) qp).hasFDerivAt).const_mul c;change fderiv ℝ (λz=>c*F z) qp (0,Pi.single i 1)=_;rw[hd.fderiv];simp[p6]
lemma pM(i:Fin 4)(k:ℕ) {F:Engel×Engel->ℂ}(hF:ContDiff ℝ ∞ F) {ρ:Engel×Engel->ℝ}(K5:ContDiff ℝ ∞ ρ):∃g:Fin (k+1)->Engel×Engel->ℂ,(∀r,ContDiff ℝ ∞ (g r)∧tsupport (g r)⊆tsupport F)∧ ∀(σ:ℝ) (qp:Engel×Engel),d4 i k (λz=>F z*Complex.exp (2*Real.pi*Complex.I*σ*ρ z)) qp=Complex.exp (2*Real.pi*Complex.I*σ*ρ qp)*∑r:Fin (k+1),(σ:ℂ)^r.val*g r qp:=by
 let cT (qp:Engel×Engel):ℂ:=2*Real.pi*Complex.I*(fderiv ℝ ρ qp (0,Pi.single i 1):ℂ);have aD0:ContDiff ℝ ∞ cT:=contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((K5.fderiv_right (by simp)).clm_apply contDiff_const))
 induction k with
 | zero=>
  refine⟨λ_=>F,λ_=>⟨hF,Subset.rfl⟩,λσ qp=>?_⟩;simp[d4,mul_comm]
 | succ m ih=>
  obtain⟨g,hg,heq⟩:=ih
  let g':Fin (m+2)->Engel×Engel->ℂ:=λr qp=>
   (if h1:r.val<m+1 then p6 i (g ⟨r.val,h1⟩) qp else 0)+
   (if h2:0<r.val then cT qp*g ⟨r.val-1,by omega⟩ qp else 0)
  have hg':∀r,ContDiff ℝ ∞ (g' r)∧tsupport (g' r)⊆tsupport F:=by
   intro r;constructor
   ·unfold g';refine ContDiff.add ?_ ?_
    ·split_ifs with h1
     ·exact V0 i (hg ⟨r.val,h1⟩).1
     ·exact contDiff_const
    ·split_ifs with h2
     ·exact aD0.mul (hg ⟨r.val-1,by omega⟩).1
     ·exact contDiff_const
   ·refine closure_minimal ?_ (isClosed_tsupport F);intro qp Q5
    by_contra hnot
    apply Q5;change g' r qp=0;unfold g'
    have pN:∀h1:r.val<m+1,p6 i (g ⟨r.val,h1⟩) qp=0:=λh1=>
     image_eq_zero_of_notMem_tsupport λh=>
      hnot ((hg ⟨r.val,h1⟩).2 (ar i _ h))
    have pO:∀h2:0<r.val,g ⟨r.val-1,by omega⟩ qp=0:=λh2=>
     image_eq_zero_of_notMem_tsupport λh=>hnot ((hg ⟨r.val-1,by omega⟩).2 h)
    split_ifs with h1 h2 h2
    ·simp[pN h1,pO h2]
    ·simp[pN h1]
    ·simp[pO h2]
    ·simp
  refine⟨g',hg',λσ qp=>?_⟩;change p6 i (d4 i m (λz=>F z*Complex.exp (2*Real.pi*Complex.I*σ*ρ z))) qp=_;have q9:d4 i m (λz=>F z*Complex.exp (2*Real.pi*Complex.I*σ*ρ z))=λz=>Complex.exp (2*Real.pi*Complex.I*σ*ρ z)*∑r:Fin (m+1),(σ:ℂ)^r.val*g r z:=funext λz=>heq σ z
  rw[q9];have eE:ContDiff ℝ ∞ (λz=>Complex.exp (2*Real.pi*Complex.I*σ*ρ z)):=(contDiff_const.mul (Complex.ofRealCLM.contDiff.comp K5)).cexp;have aD1:ContDiff ℝ ∞ (λz=>∑r:Fin (m+1),(σ:ℂ)^r.val*g r z):=ContDiff.sum λr _=>contDiff_const.mul (hg r).1
  rw[aC8 i eE aD1 qp,aC9 i σ K5 qp,pK i Finset.univ (λr _=>contDiff_const.mul (hg r).1) qp];have aD2:∀r:Fin (m+1),p6 i (λz=>(σ:ℂ)^r.val*g r z) qp=(σ:ℂ)^r.val*p6 i (g r) qp:=λr=>pL i _ (hg r).1 qp
  simp_rw[aD2]
  have kK:2*Real.pi*Complex.I*(σ:ℂ)*(fderiv ℝ ρ qp (0,Pi.single i 1):ℂ)*Complex.exp (2*Real.pi*Complex.I*σ*ρ qp)*(∑r:Fin (m+1),(σ:ℂ)^r.val*g r qp)+Complex.exp (2*Real.pi*Complex.I*σ*ρ qp)*(∑r:Fin (m+1),(σ:ℂ)^r.val*p6 i (g r) qp)=Complex.exp (2*Real.pi*Complex.I*σ*ρ qp)*((∑r:Fin (m+1),(σ:ℂ)^r.val*p6 i (g r) qp)+(∑r:Fin (m+1),(σ:ℂ)^(r.val+1)*(cT qp*g r qp))):=by
   rw[mul_add,add_comm];congr 1;rw[Finset.mul_sum,Finset.mul_sum];refine Finset.sum_congr rfl λr _=>?_;simp only[cT,pow_succ];ring
  rw[kK];congr 1
  have P6:(∑r:Fin (m+2),(σ:ℂ)^r.val*g' r qp)=(∑r:Fin (m+2),(σ:ℂ)^r.val*(if h1:r.val<m+1 then p6 i (g ⟨r.val,h1⟩) qp else 0))+(∑r:Fin (m+2),(σ:ℂ)^r.val*(if h2:0<r.val then cT qp*g ⟨r.val-1,by omega⟩ qp else 0)):=by
   simp_rw[g',mul_add,Finset.sum_add_distrib]
  rw[P6];congr 1
  ·symm;rw[Fin.sum_univ_castSucc];simp only[Fin.val_last,lt_self_iff_false,↓reduceDIte,mul_zero,add_zero];refine Finset.sum_congr rfl λr _=>?_;simp only[Fin.val_castSucc,dif_pos r.isLt]
  ·symm;rw[Fin.sum_univ_succ];simp only[Fin.val_zero,lt_self_iff_false,↓reduceDIte,mul_zero,zero_add];refine Finset.sum_congr rfl λr _=>?_;simp only[Fin.val_succ,dif_pos (Nat.succ_pos r.val),Nat.add_sub_cancel]
lemma aD3(i:Fin 4)(k:ℕ) {F:Engel×Engel->ℂ}(hF:ContDiff ℝ ∞ F)(j4:HasCompactSupport F) {ρ:Engel×Engel->ℝ}(K5:ContDiff ℝ ∞ ρ):∃C:ℝ,0<=C∧ ∀(σ:ℝ) (qp:Engel×Engel),‖d4 i k (λz=>F z*Complex.exp (2*Real.pi*Complex.I*σ*ρ z)) qp‖<=C*(1+|σ|)^k:=by
 obtain⟨g,hg,heq⟩:=pM i k hF K5;have H2:∀r:Fin (k+1),∃M:ℝ,0<=M∧ ∀qp,‖g r qp‖<=M:=by
  intro r;have hcomp:HasCompactSupport (g r):=j4.of_isClosed_subset (isClosed_tsupport _) (hg r).2;obtain⟨M,hM⟩:=hcomp.exists_bound_of_continuous (hg r).1.continuous;exact⟨max M 0,le_max_right _ _,λqp=>(hM qp).trans (le_max_left _ _)⟩
 choose M hM Q4 using H2;refine⟨∑r:Fin (k+1),M r,Finset.sum_nonneg λr _=>hM r,λσ qp=>?_⟩;rw[heq σ qp,norm_mul];have kL:‖Complex.exp (2*Real.pi*Complex.I*σ*ρ qp)‖=1:=by
  have h:2*Real.pi*Complex.I*(σ:ℂ)*(ρ qp:ℂ)=((2*Real.pi*σ*ρ qp:ℝ):ℂ)*Complex.I:=by push_cast;ring
  rw[h,Complex.norm_exp_ofReal_mul_I]
 rw[kL,one_mul,Finset.sum_mul];refine(norm_sum_le _ _).trans (Finset.sum_le_sum λr _=>?_);rw[norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs];have hpow: |σ|^r.val<=(1+|σ|)^k:=by
  calc |σ|^r.val<=(1+|σ|)^r.val:=pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
   _<=(1+|σ|)^k:=pow_le_pow_right₀ (by linarith[abs_nonneg σ]) (Nat.le_of_lt_succ r.isLt)
 exact mul_le_mul hpow (Q4 r qp) (norm_nonneg _) (by positivity) |>.trans_eq (mul_comm _ _)
end c6
open OMA.S_arxiv_2610_08976
open Filter MeasureTheory Set Metric
open scoped ContDiff Topology Real
noncomputable section
namespace d3
def s5 (x:Engel) (rIn rOut:ℝ) (n7:0<rIn) (n8:rIn<rOut) (y:Engel):ℝ:=∏i:Fin 4,(⟨rIn,rOut,n7,n8⟩:ContDiffBump (x i)) (y i)
lemma V1(x:Engel)(rIn rOut:ℝ)(n7:0<rIn)(n8:rIn<rOut):ContDiff ℝ ∞ (s5 x rIn rOut n7 n8):=by
 have h1:∀i:Fin 4,ContDiff ℝ ∞ (λy:Engel=>
  (⟨rIn,rOut,n7,n8⟩:ContDiffBump (x i)) (y i)):=λi=>
  (⟨rIn,rOut,n7,n8⟩:ContDiffBump (x i)).contDiff.comp (contDiff_apply ℝ ℝ i)
 have heq:s5 x rIn rOut n7 n8=λy=>
  (⟨rIn,rOut,n7,n8⟩:ContDiffBump (x 0)) (y 0)*
  ((⟨rIn,rOut,n7,n8⟩:ContDiffBump (x 1)) (y 1)*
  ((⟨rIn,rOut,n7,n8⟩:ContDiffBump (x 2)) (y 2)*(⟨rIn,rOut,n7,n8⟩:ContDiffBump (x 3)) (y 3))):=by
  funext y;simp[s5,Fin.prod_univ_four,mul_assoc]
 rw[heq];exact(h1 0).mul ((h1 1).mul ((h1 2).mul (h1 3)))
lemma kM(x:Engel)(rIn rOut:ℝ)(n7:0<rIn)(n8:rIn<rOut)(y:Engel):0<=s5 x rIn rOut n7 n8 y:=Finset.prod_nonneg λi _=>(⟨rIn,rOut,n7,n8⟩:ContDiffBump (x i)).nonneg
lemma kN(x:Engel)(rIn rOut:ℝ)(n7:0<rIn)(n8:rIn<rOut)(y:Engel):s5 x rIn rOut n7 n8 y<=1:=Finset.prod_le_one (λi _=>(⟨rIn,rOut,n7,n8⟩:ContDiffBump (x i)).nonneg) (λi _=>(⟨rIn,rOut,n7,n8⟩:ContDiffBump (x i)).le_one)
lemma au(x:Engel)(rIn rOut:ℝ)(n7:0<rIn)(n8:rIn<rOut) {y:Engel}(hy:y∈closedBall x rIn):s5 x rIn rOut n7 n8 y=1:=by
 unfold s5;apply Finset.prod_eq_one;intro i _;apply ContDiffBump.one_of_mem_closedBall;rw[mem_closedBall,Real.dist_eq];rw[mem_closedBall,dist_eq_norm]at hy;exact(norm_le_pi_norm (y-x) i).trans hy
lemma av(x:Engel)(rIn rOut:ℝ)(n7:0<rIn)(n8:rIn<rOut) {y:Engel}(hy:y∉ball x rOut):s5 x rIn rOut n7 n8 y=0:=by
 rw[mem_ball,dist_eq_norm,not_lt]at hy;have hex:∃i:Fin 4,rOut<=|y i-x i|:=by
  by_contra h
  push Not at h
  have q8:‖y-x‖<rOut:=(pi_norm_lt_iff (by linarith)).mpr λi=>by
   simpa[Real.norm_eq_abs]using h i
  linarith
 obtain⟨i,hi⟩:=hex;unfold s5;refine Finset.prod_eq_zero (Finset.mem_univ i) ?_;apply ContDiffBump.zero_of_le_dist;rw[Real.dist_eq];exact hi
lemma aD5(x:Engel)(rIn rOut:ℝ)(n7:0<rIn)(n8:rIn<rOut):tsupport (s5 x rIn rOut n7 n8)⊆closedBall x rOut:=by
 refine closure_minimal ?_ isClosed_closedBall;intro y hy
 by_contra hn
 apply hy;exact av x rIn rOut n7 n8 λhb=>hn (ball_subset_closedBall hb)
lemma pP(x:Engel)(rIn rOut:ℝ)(n7:0<rIn)(n8:rIn<rOut):HasCompactSupport (s5 x rIn rOut n7 n8):=(isCompact_closedBall x rOut).of_isClosed_subset (isClosed_tsupport _) (aD5 x rIn rOut n7 n8)
def cU:Engel->ℝ:=s5 0 1 2 zero_lt_one (by norm_num)
def j2 (R:ℝ) (x:Engel):ℂ:=(cU (R⁻¹•x):ℂ)
lemma Z2(R:ℝ):ContDiff ℝ ∞ (j2 R):=Complex.ofRealCLM.contDiff.comp ((V1 0 1 2 zero_lt_one (by norm_num)).comp (contDiff_id.const_smul R⁻¹))
lemma pQ{R:ℝ}(hR:0<R):HasCompactSupport (j2 R):=by
 have h1:HasCompactSupport (λx:Engel=>cU (R⁻¹•x)):=(pP 0 1 2 zero_lt_one (by norm_num)).comp_smul (inv_ne_zero hR.ne');exact h1.comp_left Complex.ofReal_zero
lemma eF(R:ℝ)(x:Engel):‖j2 R x‖<=1:=by
 unfold j2 cU;rw[Complex.norm_real,Real.norm_of_nonneg (kM _ _ _ _ _ _)];exact kN _ _ _ _ _ _
lemma eG{R:ℝ}(hR:0<R){x:Engel}(hx:‖x‖<=R):j2 R x=1:=by
 unfold j2 cU;rw[au]
 ·simp
 ·rw[mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le)];exact(inv_mul_le_iff₀ hR).mpr (by linarith)
lemma pR:∃C:ℝ,0<=C∧(∀(R:ℝ),1<=R→∀(i:Fin 4) (x:Engel),‖fderiv ℝ (j2 R) x (Pi.single i 1)‖<=C/R)∧(∀(R:ℝ),1<=R→∀(i j:Fin 4) (x:Engel),‖fderiv ℝ (λy=>fderiv ℝ (j2 R) y (Pi.single j 1)) x (Pi.single i 1)‖<=C/R^2):=by
 let u:Engel->ℂ:=λy=>(cU y:ℂ)
 have eH:ContDiff ℝ ∞ u:=Complex.ofRealCLM.contDiff.comp (V1 0 1 2 zero_lt_one (by norm_num));have pS:HasCompactSupport u:=(pP 0 1 2 zero_lt_one (by norm_num)).comp_left Complex.ofReal_zero;have h1:∀i:Fin 4,∃M:ℝ,0<=M∧ ∀y:Engel,‖fderiv ℝ u y (Pi.single i 1)‖<=M:=by
  intro i;have p5:ContDiff ℝ ∞ (λy=>fderiv ℝ u y (Pi.single i 1)):=(eH.fderiv_right (by simp)).clm_apply contDiff_const;have hcs:HasCompactSupport (λy=>fderiv ℝ u y (Pi.single i 1)):=by
   refine(pS.fderiv ℝ).mono' λy hy=>subset_closure λh=>hy (by simp[h])
  obtain⟨M,hM⟩:=hcs.exists_bound_of_continuous p5.continuous;exact⟨max M 0,le_max_right _ _,λy=>(hM y).trans (le_max_left _ _)⟩
 have h2:∀i j:Fin 4,∃M:ℝ,0<=M∧ ∀y:Engel,‖fderiv ℝ (λz=>fderiv ℝ u z (Pi.single j 1)) y (Pi.single i 1)‖<=M:=by
  intro i j;have cV:ContDiff ℝ ∞ (λz=>fderiv ℝ u z (Pi.single j 1)):=(eH.fderiv_right (by simp)).clm_apply contDiff_const;have aD7:HasCompactSupport (λz=>fderiv ℝ u z (Pi.single j 1)):=by
   refine(pS.fderiv ℝ).mono' λy hy=>subset_closure λh=>hy (by simp[h])
  have kO:ContDiff ℝ ∞ (λy=>fderiv ℝ (λz=>fderiv ℝ u z (Pi.single j 1)) y (Pi.single i 1)):=(cV.fderiv_right (by simp)).clm_apply contDiff_const;have aD8:HasCompactSupport (λy=>fderiv ℝ (λz=>fderiv ℝ u z (Pi.single j 1)) y (Pi.single i 1)):=by
   refine(aD7.fderiv ℝ).mono' λy hy=>subset_closure λh=>hy (by simp[h])
  obtain⟨M,hM⟩:=aD8.exists_bound_of_continuous kO.continuous;exact⟨max M 0,le_max_right _ _,λy=>(hM y).trans (le_max_left _ _)⟩
 choose M1 F3 aw using h1;choose M2 D2 ax using h2;let C:ℝ:=(∑i:Fin 4,M1 i)+∑i:Fin 4,∑j:Fin 4,M2 i j;have hC:0<=C:=by
  unfold C;exact add_nonneg (Finset.sum_nonneg λi _=>F3 i) (Finset.sum_nonneg λi _=>Finset.sum_nonneg λj _=>D2 i j)
 have eD:∀(R:ℝ) (i:Fin 4) (x:Engel),fderiv ℝ (j2 R) x (Pi.single i 1)=R⁻¹•fderiv ℝ u (R⁻¹•x) (Pi.single i 1):=by
  intro R i x;have hd:HasFDerivAt (j2 R) ((fderiv ℝ u (R⁻¹•x)).comp (R⁻¹•ContinuousLinearMap.id ℝ Engel)) x:=((eH.differentiable (by simp) (R⁻¹•x)).hasFDerivAt).comp x ((hasFDerivAt_id x).const_smul R⁻¹);rw[hd.fderiv];simp
 have hf2:∀(R:ℝ) (i j:Fin 4) (x:Engel),fderiv ℝ (λy=>fderiv ℝ (j2 R) y (Pi.single j 1)) x (Pi.single i 1)=(R⁻¹^2)•fderiv ℝ (λz=>fderiv ℝ u z (Pi.single j 1)) (R⁻¹•x) (Pi.single i 1):=by
  intro R i j x;have q9:(λy=>fderiv ℝ (j2 R) y (Pi.single j 1))=λy=>R⁻¹•fderiv ℝ u (R⁻¹•y) (Pi.single j 1):=funext λy=>eD R j y
  rw[q9];have cV:ContDiff ℝ ∞ (λz=>fderiv ℝ u z (Pi.single j 1)):=(eH.fderiv_right (by simp)).clm_apply contDiff_const;have hd:HasFDerivAt (λy=>R⁻¹•fderiv ℝ u (R⁻¹•y) (Pi.single j 1)) (R⁻¹•((fderiv ℝ (λz=>fderiv ℝ u z (Pi.single j 1)) (R⁻¹•x)).comp (R⁻¹•ContinuousLinearMap.id ℝ Engel))) x:=(((cV.differentiable (by simp) (R⁻¹•x)).hasFDerivAt).comp x ((hasFDerivAt_id x).const_smul R⁻¹)).const_smul R⁻¹;rw[hd.fderiv];simp[smul_smul,sq]
 refine⟨C,hC,λR hR i x=>?_,λR hR i j x=>?_⟩
 ·rw[eD R i x,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),inv_mul_eq_div];refine div_le_div_of_nonneg_right ?_ (by linarith);refine(aw i _).trans ?_;have e5:M1 i<=∑l:Fin 4,M1 l:=Finset.single_le_sum (λl _=>F3 l) (Finset.mem_univ i);have D3:0<=∑l:Fin 4,∑m:Fin 4,M2 l m:=Finset.sum_nonneg λl _=>Finset.sum_nonneg λm _=>D2 l m
  unfold C;linarith
 ·rw[hf2 R i j x,norm_smul,Real.norm_of_nonneg (sq_nonneg R⁻¹),inv_pow,inv_mul_eq_div];refine div_le_div_of_nonneg_right ?_ (by positivity);refine(ax i j _).trans ?_;have U5:M2 i j<=∑m:Fin 4,M2 i m:=Finset.single_le_sum (λm _=>D2 i m) (Finset.mem_univ j);have kP:∑m:Fin 4,M2 i m<=∑l:Fin 4,∑m:Fin 4,M2 l m:=Finset.single_le_sum (λl _=>Finset.sum_nonneg λm _=>D2 l m) (Finset.mem_univ i);have D3:0<=∑l:Fin 4,M1 l:=Finset.sum_nonneg λl _=>F3 l
  unfold C;linarith
end d3
open OMA.S_arxiv_2610_08976
open Filter MeasureTheory Set Metric
open scoped ContDiff Topology Real
noncomputable section
namespace k9
def n9 (p y:Engel):ℂ:=Complex.exp (Complex.I*((-(∑i:Fin 4,p i*y i):ℝ):ℂ))
lemma aE0(p y:Engel):‖n9 p y‖=1:=by
 unfold n9;rw[mul_comm];exact Complex.norm_exp_ofReal_mul_I _
def z8 (y:Engel):Engel→L[ℝ] ℝ:=LinearMap.toContinuousLinearMap
  {toFun:=λv:Engel=>-(∑i:Fin 4,v i*y i)
   map_add':=λa b=>by simp only[Pi.add_apply,add_mul,Finset.sum_add_distrib,neg_add]
   map_smul':=λc a=>by
    simp only[Pi.smul_apply,smul_eq_mul,RingHom.id_apply];rw[mul_neg,Finset.mul_sum];congr 1;refine Finset.sum_congr rfl λ_ _=>by ring}
lemma pT(p y:Engel):HasFDerivAt (λq:Engel=>n9 q y) (ContinuousLinearMap.smulRight (z8 y) (Complex.I*n9 p y)) p:=by
 have h1:HasFDerivAt (λq:Engel=>Complex.I*((-(∑i:Fin 4,q i*y i):ℝ):ℂ)) ((Complex.I:ℂ)•(Complex.ofRealCLM.comp (z8 y))) p:=by
  have hc:=(Complex.ofRealCLM.hasFDerivAt.comp p (z8 y).hasFDerivAt).const_mul Complex.I;exact hc.congr_fderiv (ContinuousLinearMap.ext λv=>by simp[z8])
 have h2:=(Complex.hasDerivAt_exp _).comp_hasFDerivAt p h1;refine h2.congr_fderiv (ContinuousLinearMap.ext λv=>?_);simp[n9,z8,Complex.real_smul];ring
section aE1
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
def F4 (S:Set Engel) (g:Engel->V) (p:Engel):V:=∫y in S,n9 p y•g y
def D4 (g:Engel->V) (y:Engel):Engel→L[ℝ] V:=ContinuousLinearMap.smulRight (z8 y) (Complex.I•g y)
lemma kQ:Continuous z8:=by
 let B:Engel→L[ℝ] (Engel→L[ℝ] ℝ):=LinearMap.toContinuousLinearMap
  {toFun:=z8
   map_add':=λah4 ah5=>ContinuousLinearMap.ext λv=>by
    simp only[z8,LinearMap.coe_toContinuousLinearMap',LinearMap.coe_mk,AddHom.coe_mk,add_apply,Pi.add_apply,mul_add,Finset.sum_add_distrib,neg_add]
   map_smul':=λc y=>ContinuousLinearMap.ext λv=>by
    simp only[z8,LinearMap.coe_toContinuousLinearMap',LinearMap.coe_mk,AddHom.coe_mk,smul_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply];rw[mul_neg,Finset.mul_sum];congr 1;refine Finset.sum_congr rfl λ_ _=>by ring}
 exact B.continuous
omit [CompleteSpace V] in
lemma eI{S:Set Engel}(hS:IsCompact S){g:Engel->V}(hg:Continuous g)(p₀:Engel):HasFDerivAt (F4 S g) (F4 S (D4 g) p₀) p₀:=by
 let μ:Measure Engel:=volume.restrict S;have:IsFiniteMeasure μ:=⟨by simp[μ,hS.measure_lt_top]⟩;obtain⟨R,hR⟩:=hS.isBounded.subset_closedBall (0:Engel);have hR':∀y∈S,‖y‖<=max R 0:=λy hy=>by
  have:=hR hy;rw[mem_closedBall,dist_zero_right]at this;exact this.trans (le_max_left _ _)
 obtain⟨M,hM⟩:=hS.exists_bound_of_continuousOn hg.continuousOn;have Z3:∀y∈S,‖g y‖<=max M 0:=λy hy=>(hM y hy).trans (le_max_left _ _)
 let F (p y:Engel):V:=n9 p y•g y;let F' (p y:Engel):Engel→L[ℝ] V:=n9 p y•D4 g y;have U6:∀p,Continuous (F p):=λp=>
  (show Continuous (λy=>n9 p y) by unfold n9;fun_prop).smul hg
 have dn:Continuous (F' p₀):=by
  have h1:Continuous (λy:Engel=>n9 p₀ y):=by unfold n9;fun_prop
  have h2:Continuous (D4 g):=(ContinuousLinearMap.smulRightL ℝ Engel V).continuous₂.comp (kQ.prodMk (continuous_const.smul hg));exact h1.smul h2
 have bW:∀y∈S,∀p,‖F' p y‖<=4*max R 0*max M 0:=by
  intro y hy p;rw[norm_smul,aE0,one_mul];refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) λv=>?_;change ‖(-(∑i:Fin 4,v i*y i))•(Complex.I•g y)‖<=_;rw[norm_smul,norm_smul,Complex.norm_I,one_mul,Real.norm_eq_abs,abs_neg];have hsum: |∑i:Fin 4,v i*y i|<=4*max R 0*‖v‖:=by
   refine(Finset.abs_sum_le_sum_abs _ _).trans ?_
   calc
    ∑i:Fin 4,|v i*y i|
    <=∑_i:Fin 4,‖v‖*max R 0:=Finset.sum_le_sum λi _=>by
     have hv: |v i|<=‖v‖:=by rw[<-Real.norm_eq_abs];exact norm_le_pi_norm v i
     have hyi: |y i|<=max R 0:=(by rw[<-Real.norm_eq_abs];exact norm_le_pi_norm y i: |y i|<=‖y‖).trans (hR' y hy)
     rw[abs_mul];exact mul_le_mul hv hyi (abs_nonneg _) (norm_nonneg _)
    _=4*max R 0*‖v‖:=by simp;ring
  calc
   |∑i:Fin 4,v i*y i| *‖g y‖
   <=(4*max R 0*‖v‖)*max M 0:=mul_le_mul hsum (Z3 y hy) (norm_nonneg _) (by positivity)
   _=4*max R 0*max M 0*‖v‖:=by ring
 have P5:∀y p,HasFDerivAt (λq=>F q y) (F' p y) p:=by
  intro y p;have hd:=(pT p y).smul_const (g y);refine hd.congr_fderiv (ContinuousLinearMap.ext λv=>?_);change((-(∑i:Fin 4,v i*y i))•(Complex.I*n9 p y))•g y=n9 p y•((-(∑i:Fin 4,v i*y i))•(Complex.I•g y));rw[Complex.real_smul,<-Complex.coe_smul (-(∑i:Fin 4,v i*y i)) (Complex.I•g y),smul_smul,smul_smul];congr 1;ring
 exact hasFDerivAt_integral_of_dominated_of_fderiv_le (μ:=μ) (s:=univ) univ_mem (Eventually.of_forall λp=>(U6 p).aestronglyMeasurable) ((U6 p₀).continuousOn.integrableOn_compact hS) dn.aestronglyMeasurable (ae_restrict_of_forall_mem hS.measurableSet λy hy p _=>bW y hy p) (integrable_const _) (ae_of_all _ λy p _=>P5 y p)
lemma aE4(n:ℕ):∀ {V:Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {S:Set Engel} (_hS:IsCompact S) {g:Engel->V} (_hg:Continuous g),ContDiff ℝ n (F4 S g):=by
 induction n with
 | zero=>
  intro V _ _ _ S hS g hg;rw[Nat.cast_zero,contDiff_zero];exact continuous_iff_continuousAt.mpr λp=>(eI hS hg p).continuousAt
 | succ m ih=>
  intro V _ _ _ S hS g hg;rw[Nat.cast_succ,contDiff_succ_iff_fderiv];refine⟨λp=>(eI hS hg p).differentiableAt,by simp,?_⟩;have heq:fderiv ℝ (F4 S g)=F4 S (D4 g):=funext λp=>(eI hS hg p).fderiv
  rw[heq];have q7:Continuous (D4 g):=(ContinuousLinearMap.smulRightL ℝ Engel V).continuous₂.comp (kQ.prodMk (continuous_const.smul hg));exact ih hS q7
lemma pU{S:Set Engel}(hS:IsCompact S){g:Engel->V}(hg:Continuous g):ContDiff ℝ ∞ (F4 S g):=contDiff_infty.mpr λn=>aE4 n hS hg
end aE1
end k9
open OMA.S_arxiv_2610_08976 bQ dB
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff ENNReal Topology Real
noncomputable section
namespace pV
def t6:b5 where
 T:=c8.w7
 nonneg:=c8.yj
 bound:=c8.yk
 inj:=c8.yl
lemma cW(p:Engel):c8.s4 p∈X:=⟨(c8.cM p).le,c8.ju p⟩
def n3 (f:CX):L2→L[ℂ] L2:=c8.cL (λp=>(f ⟨c8.s4 p,cW p⟩:ℂ)) (Complex.continuous_ofReal.comp (f.continuous.comp (c8.jv.continuous.subtype_mk cW))).measurable ‖f‖ (norm_nonneg f) (λp=>by
   rw[Complex.norm_real];exact ContinuousMap.norm_coe_le_norm f _)
lemma z9(f:CX)(u:L2):(n3 f u:Engel->ℂ)=ᵐ[volume] λp=>(f ⟨c8.s4 p,cW p⟩:ℂ)*u p:=c8.nx u
lemma aE5(f:CX)(u:L2):‖n3 f u‖<=‖f‖*‖u‖:=by
 apply Lp.norm_le_mul_norm_of_ae_le_mul;filter_upwards [z9 f u]with p hp;rw[hp,norm_mul,Complex.norm_real];exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f _) (norm_nonneg _)
lemma aE6(u:L2):n3 1 u=u:=by
 apply Lp.ext;filter_upwards [z9 1 u]with p hp;simpa using hp
lemma aE7(u:L2):n3 b5.n1 (c8.c5 u)=c8.c5 (c8.w7 u):=by
 apply Lp.ext;filter_upwards [z9 b5.n1 (c8.c5 u),c8.cN u]with p j3 k0;rw[j3,k0];rfl
lemma aE8(f g:CX)(u:L2):n3 (f+g) u=n3 f u+n3 g u:=by
 apply Lp.ext;filter_upwards [z9 (f+g) u,Lp.coeFn_add (n3 f u) (n3 g u),z9 f u,z9 g u]with p h1 h2 h3 h4;rw[h1,h2,Pi.add_apply,h3,h4];change((f _+g _:ℝ):ℂ)*u p=_;push_cast;ring
lemma aE9(f g:CX)(u:L2):n3 (f-g) u=n3 f u-n3 g u:=by
 apply Lp.ext;filter_upwards [z9 (f-g) u,Lp.coeFn_sub (n3 f u) (n3 g u),z9 f u,z9 g u]with p h1 h2 h3 h4;rw[h1,h2,Pi.sub_apply,h3,h4];change((f _-g _:ℝ):ℂ)*u p=_;push_cast;ring
lemma aF0(f g:CX)(u:L2):n3 (f*g) u=n3 f (n3 g u):=by
 apply Lp.ext;filter_upwards [z9 (f*g) u,z9 f (n3 g u),z9 g u]with p h1 h2 h3;rw[h1,h2,h3];change((f _*g _:ℝ):ℂ)*u p=_;push_cast;ring
lemma aF1(c:ℝ)(f:CX)(u:L2):n3 (c•f) u=(c:ℂ)•n3 f u:=by
 apply Lp.ext;filter_upwards [z9 (c•f) u,Lp.coeFn_smul (c:ℂ) (n3 f u),z9 f u]with p h1 h2 h3;rw[h1,h2,Pi.smul_apply,h3];change((c*f _:ℝ):ℂ)*u p=(c:ℂ)*_;push_cast;ring
lemma aF2(f:CX)(u:L2):c8.c5 (t6.act f u)=n3 f (c8.c5 u):=by
 let H7 (g:CX):Prop:=∀v:L2,c8.c5 (t6.act g v)=n3 g (c8.c5 v);have h1:H7 1:=λv=>by
  rw[map_one,ContinuousLinearMap.one_apply,aE6]
 have hc:H7 b5.n1:=λv=>by
  rw[t6.N5];exact(aE7 v).symm
 have Z4:∀ {g h},H7 g->H7 h->H7 (g+h):=λhg hh v=>by
  rw[map_add,add_apply,map_add,hg v,hh v,aE8]
 have hmul:∀ {g h},H7 g->H7 h->H7 (g*h):=fun{g h} hg hh v=>by
  rw[map_mul,ContinuousLinearMap.mul_apply,hg (t6.act h v),hh v,aF0]
 have hsmul:∀(a:ℝ) {g},H7 g->H7 (a•g):=λa {g} hg v=>by
  rw[map_smul,smul_apply,aF1,<-hg v];exact(congrArg c8.c5 (Complex.coe_smul a (t6.act g v)).symm).trans (map_smul c8.c5 (a:ℂ) (t6.act g v))
 have kR:∀P:Polynomial ℝ,H7 (P.toContinuousMapOn X):=by
  intro P;refine Polynomial.induction_on P ?_ ?_ ?_
  ·intro a;have heq:(Polynomial.C a).toContinuousMapOn X=a•(1:CX):=ContinuousMap.ext λx=>by simp
   rw[heq];exact hsmul a h1
  ·intro p q hp hq;have heq:(p+q).toContinuousMapOn X=p.toContinuousMapOn X+q.toContinuousMapOn X:=ContinuousMap.ext λx=>by simp
   rw[heq];exact Z4 hp hq
  ·intro n a hn;have heq:(Polynomial.C a*Polynomial.X^(n+1)).toContinuousMapOn X=(Polynomial.C a*Polynomial.X^n).toContinuousMapOn X*b5.n1:=ContinuousMap.ext λx=>by
     simp[b5.n1,pow_succ,mul_assoc]
   rw[heq];exact hmul hn hc
 apply sub_eq_zero.mp;apply norm_le_zero_iff.mp;refine le_of_forall_pos_le_add λε hε=>?_;rw[zero_add];let δ:ℝ:=ε/(2*(‖u‖+1));have z4:0<δ:=by unfold δ;positivity
 obtain⟨P,hP⟩:=exists_polynomial_near_continuousMap 0 1 f δ z4;let g:CX:=P.toContinuousMapOn X;have bk:‖f-g‖<δ:=by
  simpa[g,X,norm_sub_rev]using hP
 have h9:c8.c5 (t6.act f u)-n3 f (c8.c5 u)=c8.c5 (t6.act (f-g) u)-n3 (f-g) (c8.c5 u):=by
  rw[map_sub,sub_apply,map_sub,aE9,kR P u];abel
 rw[h9];have U5:‖c8.c5 (t6.act (f-g) u)‖<=‖f-g‖*‖u‖:=by
  rw[c8.c5.norm_map];exact t6.dM (f-g) u
 have kP:‖n3 (f-g) (c8.c5 u)‖<=‖f-g‖*‖u‖:=by
  simpa[c8.c5.norm_map]using aE5 (f-g) (c8.c5 u)
 have e5:‖c8.c5 (t6.act (f-g) u)-n3 (f-g) (c8.c5 u)‖<=2*‖f-g‖*‖u‖:=by
  have:=norm_sub_le (c8.c5 (t6.act (f-g) u)) (n3 (f-g) (c8.c5 u));linarith
 refine e5.trans ?_;have t9:2*‖f-g‖*‖u‖<=2*δ*(‖u‖+1):=by
  have D3:0<=‖f-g‖:=norm_nonneg _;nlinarith[norm_nonneg u]
 have al:2*δ*(‖u‖+1)=ε:=by
  unfold δ;have B7:‖u‖+1≠0:=by positivity
  field_simp[B7]
 linarith
lemma aF3(f:CX)(u:L2):(c8.c5 (t6.act f u):Engel->ℂ)=ᵐ[volume] λp=>(f ⟨c8.s4 p,cW p⟩:ℂ)*c8.c5 u p:=by
 rw[aF2];exact z9 f (c8.c5 u)
lemma aF4(p:Engel):b5.p9 ⟨c8.s4 p,cW p⟩=k6 (p 0^2+p 1^2):=by
 change k6 ((max (1+p 0^2+p 1^2)⁻¹ (1/4))⁻¹-1)=k6 (p 0^2+p 1^2);set E:ℝ:=p 0^2+p 1^2;have hE:0<=E:=by positivity
 by_cases h:E<=3
 ·have Y2:(1:ℝ)/4<=(1+E)⁻¹:=by
   rw[le_inv_comm₀ (by norm_num) (by linarith)];linarith
  rw[show 1+p 0^2+p 1^2=1+E by ring,max_eq_left Y2,inv_inv,add_sub_cancel_left]
 ·push Not at h
  have q8:(1+E)⁻¹<1/4:=by
   rw[inv_lt_comm₀ (by linarith) (by norm_num)];linarith
  rw[show 1+p 0^2+p 1^2=1+E by ring,max_eq_right q8.le]
  have h1:k6 ((1/4:ℝ)⁻¹-1)=0:=by
   apply k6.zero_of_le_dist;change(1/4:ℝ)<=dist _ _;rw[Real.dist_eq];norm_num
  have h2:k6 E=0:=by
   apply k6.zero_of_le_dist;change(1/4:ℝ)<=dist _ _;rw[Real.dist_eq,abs_of_nonneg (by linarith)];linarith
  rw[h1,h2]
lemma pW(j:ℕ):Integrable (f5 j:Engel->ℂ) volume:=by
 have he:(f5 j:Engel->ℂ)=ᵐ[volume] (l9 j).indicator (λ_=>(((volume.real (l9 j))⁻¹:ℝ):ℂ)):=indicatorConstLp_coeFn (hs:=show MeasurableSet (l9 j) from measurableSet_closedBall) (hμs:=(W6 j).ne);exact(integrable_indicator_iff measurableSet_closedBall |>.mpr (integrableOn_const (W6 j).ne)).congr he.symm
lemma aF5(j:ℕ):(c8.c5 (f5 j):Engel->ℂ)=ᵐ[volume] λp=>((2*Real.pi)^2:ℝ)⁻¹•k1.q3 j p:=by
 filter_upwards [c8.jp (f5 j) (pW j)]with p hp;rw[hp,<-k1.me j p]
 rfl
lemma aF6(j:ℕ):(c8.c5 (t6.act b5.p9 (f5 j)):Engel->ℂ)=ᵐ[volume] λp=>(k6 (p 0^2+p 1^2):ℂ)*(((2*Real.pi)^2:ℝ)⁻¹•k1.q3 j p):=by
 filter_upwards [aF3 b5.p9 (f5 j),aF5 j]with p j3 k0;rw[j3,k0,aF4]
lemma kS{ψ:Engel->ℂ}(J4:ContDiff ℝ ∞ ψ) (F5:HasCompactSupport ψ):
 let F:Engel->ℂ:=λx=>
  ((2*Real.pi)^2:ℝ)⁻¹• ∫p:Engel,Complex.exp (Complex.I*((∑l:Fin 4,x l*p l:ℝ):ℂ))*ψ p
 ContDiff ℝ ∞ F∧
 ∀(i:Fin 4) (x:Engel),a5.a8 i F x=((2*Real.pi)^2:ℝ)⁻¹• ∫p:Engel,Complex.exp (Complex.I*((∑l:Fin 4,x l*p l:ℝ):ℂ))*(Complex.I*(p i:ℂ)*ψ p):=by
 intro F;obtain⟨R,hR⟩:=F5.isBounded.subset_closedBall (0:Engel);let S:Set Engel:=closedBall 0 R;have hS:IsCompact S:=isCompact_closedBall 0 R
 have pX:F=λx=>((2*Real.pi)^2:ℝ)⁻¹•k9.F4 S ψ (-x):=by
  funext x;change((2*Real.pi)^2:ℝ)⁻¹•_=_;congr 1;rw[k9.F4,<-setIntegral_eq_integral_of_forall_compl_eq_zero]
  ·refine setIntegral_congr_fun measurableSet_closedBall λp _=>?_;simp only[k9.n9,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,neg_neg,smul_eq_mul]
  ·intro p hp;have hnot:p∉tsupport ψ:=λh=>hp (hR h)
   rw[image_eq_zero_of_notMem_tsupport hnot,mul_zero]
 refine⟨?_,?_⟩
 ·rw[pX];exact((k9.pU hS J4.continuous).comp contDiff_neg).const_smul _
 ·intro i x;have s7:HasFDerivAt F (((2*Real.pi)^2:ℝ)⁻¹•((k9.F4 S (k9.D4 ψ) (-x)).comp (-ContinuousLinearMap.id ℝ Engel))) x:=by
   rw[pX];exact((k9.eI hS J4.continuous (-x)).comp x (hasFDerivAt_id x).neg).const_smul (((2*Real.pi)^2:ℝ)⁻¹)
  rw[a5.a8,s7.fderiv];simp only[smul_apply,ContinuousLinearMap.comp_apply,neg_apply,ContinuousLinearMap.id_apply];congr 1;have heval:(k9.F4 S (k9.D4 ψ) (-x)) (-(Pi.single i 1))=∫p in S,(k9.n9 (-x) p•k9.D4 ψ p) (-(Pi.single i 1)):=by
   let ev:(Engel→L[ℝ] ℂ)→L[ℝ] ℂ:=ContinuousLinearMap.apply ℝ ℂ (-(Pi.single i 1));have hint:IntegrableOn (λp=>k9.n9 (-x) p•k9.D4 ψ p) S volume:=by
    have hc:Continuous (λp=>k9.n9 (-x) p•k9.D4 ψ p):=by
     have h1:Continuous (λp=>k9.n9 (-x) p):=by
      unfold k9.n9;fun_prop
     have h2:Continuous (k9.D4 ψ):=(ContinuousLinearMap.smulRightL ℝ Engel ℂ).continuous₂.comp (k9.kQ.prodMk ((continuous_const (y:=Complex.I)).mul J4.continuous));exact h1.smul h2
    exact hc.continuousOn.integrableOn_compact hS
   exact(ev.integral_comp_comm hint).symm
  rw[heval];have aF7:(∫p in S,(k9.n9 (-x) p•k9.D4 ψ p) (-(Pi.single i 1)))=∫p in S,Complex.exp (Complex.I*((∑l:Fin 4,x l*p l:ℝ):ℂ))*(Complex.I*(p i:ℂ)*ψ p):=by
   refine setIntegral_congr_fun measurableSet_closedBall λp _=>?_;simp only[k9.n9,k9.D4,k9.z8,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,neg_neg,smul_apply,ContinuousLinearMap.smulRight_apply,LinearMap.coe_toContinuousLinearMap',LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul,Complex.real_smul,Pi.single_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte];ring
  rw[aF7];exact setIntegral_eq_integral_of_forall_compl_eq_zero λp hp=>by
   have hnot:p∉tsupport ψ:=λh=>hp (hR h)
   rw[image_eq_zero_of_notMem_tsupport hnot,mul_zero,mul_zero]
lemma cX{g:ℕ->Engel->ℂ}{g₀:Engel->ℂ}{u:ℕ->L2}{ay:L2} (hu:∀n,(u n:Engel->ℂ)=ᵐ[volume] g n) (pY:(ay:Engel->ℂ)=ᵐ[volume] g₀) (aF8:∀x,Tendsto (λn=>g n x) atTop (𝓝 (g₀ x))) {bound:Engel->ℝ}(aF9:Integrable (λx=>bound x^2) volume) (cS:∀n x,‖g n x-g₀ x‖<=bound x):Tendsto u atTop (𝓝 ay):=by
 rw[tendsto_iff_norm_sub_tendsto_zero];have p2:Tendsto (λn=>‖u n-ay‖^2) atTop (𝓝 0):=by
  have heq:(λn=>‖u n-ay‖^2)=λn=>∫x,‖g n x-g₀ x‖^2:=by
   funext n;rw[k2.G1];apply integral_congr_ae;filter_upwards [Lp.coeFn_sub (u n) ay,hu n,pY]with x J3 N4 jx;rw[J3,Pi.sub_apply,N4,jx]
  rw[heq];have h0:(0:ℝ)=∫_x:Engel,(0:ℝ):=by simp
  rw[h0];refine tendsto_integral_of_dominated_convergence (λx=>bound x^2) ?_ aF9 ?_ ?_
  ·intro n;have h1:AEStronglyMeasurable (λx=>g n x-g₀ x) volume:=((Lp.aestronglyMeasurable (u n)).congr (hu n)).sub ((Lp.aestronglyMeasurable ay).congr pY);exact h1.norm.pow 2
  ·intro n;exact ae_of_all _ λx=>by
    rw[Real.norm_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (norm_nonneg _) (cS n x) 2
  ·exact ae_of_all _ λx=>by
    have h1:=((aF8 x).sub_const (g₀ x)).norm.pow 2;simpa using h1
 simpa[Real.sqrt_sq (norm_nonneg _)]using p2.sqrt
lemma K6(i:Fin 4){f g:Engel->ℂ}(hf:ContDiff ℝ ∞ f)(hg:ContDiff ℝ ∞ g) (x:Engel):a5.a8 i (λy=>f y*g y) x=a5.a8 i f x*g x+f x*a5.a8 i g x:=by
 have h1:=(hf.differentiable (by simp) x).hasFDerivAt;have h2:=(hg.differentiable (by simp) x).hasFDerivAt;have hm:HasFDerivAt (λy=>f y*g y) (f x•fderiv ℝ g x+g x•fderiv ℝ f x) x:=h1.mul h2;change fderiv ℝ (λy=>f y*g y) x (Pi.single i 1)=_;rw[hm.fderiv];simp only[add_apply,smul_apply,smul_eq_mul,a5.a8];ring
lemma eJ(i j:Fin 4){f g:Engel->ℂ}(hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g)(x:Engel):a5.a8 i (a5.a8 j (λy=>f y*g y)) x=a5.a8 i (a5.a8 j f) x*g x+a5.a8 j f x*a5.a8 i g x+a5.a8 i f x*a5.a8 j g x+f x*a5.a8 i (a5.a8 j g) x:=by
 have q9:a5.a8 j (λy=>f y*g y)=λy=>a5.a8 j f y*g y+f y*a5.a8 j g y:=funext λy=>K6 j hf hg y
 rw[q9];have cV:ContDiff ℝ ∞ (λy=>a5.a8 j f y*g y):=(a5.j8 j hf).mul hg;have kO:ContDiff ℝ ∞ (λy=>f y*a5.a8 j g y):=hf.mul (a5.j8 j hg);have Z4:a5.a8 i (λy=>a5.a8 j f y*g y+f y*a5.a8 j g y) x=a5.a8 i (λy=>a5.a8 j f y*g y) x+a5.a8 i (λy=>f y*a5.a8 j g y) x:=by
  have hd:HasFDerivAt (λy=>a5.a8 j f y*g y+f y*a5.a8 j g y) _ x:=(cV.differentiable (by simp) x).hasFDerivAt.add (kO.differentiable (by simp) x).hasFDerivAt;change fderiv ℝ _ x (Pi.single i 1)=_;rw[hd.fderiv];rfl
 rw[Z4,K6 i (a5.j8 j hf) hg x,K6 i hf (a5.j8 j hg) x];ring
lemma kT{R:ℝ}(hR:0<R)(i:Fin 4){x:Engel}(hx:‖x‖<R):a5.a8 i (d3.j2 R) x=0:=by
 have z3:d3.j2 R=ᶠ[𝓝 x] λ_=>(1:ℂ):=by
  filter_upwards [Metric.isOpen_ball.mem_nhds (show x∈ball 0 R by simpa[dist_zero_right]using hx)]with y hy;rw[mem_ball,dist_zero_right]at hy;exact d3.eG hR hy.le
 rw[a5.a8,z3.fderiv_eq];simp
lemma pZ{R:ℝ}(hR:0<R)(i j:Fin 4){x:Engel}(hx:‖x‖<R):a5.a8 i (a5.a8 j (d3.j2 R)) x=0:=by
 have z3:a5.a8 j (d3.j2 R)=ᶠ[𝓝 x] λ_=>(0:ℂ):=by
  filter_upwards [Metric.isOpen_ball.mem_nhds (show x∈ball 0 R by simpa[dist_zero_right]using hx)]with y hy;rw[mem_ball,dist_zero_right]at hy;exact kT hR j hy
 rw[a5.a8,z3.fderiv_eq];simp
lemma bA(f:Engel->ℂ)(x:Engel):b5.n6 f 0 x=-(a5.a8 0 (a5.a8 0 f) x+a5.a8 1 (a5.a8 1 f) x):=by
 unfold b5.n6 field vx b5.G3;have h1:(λy:Engel=>(Pi.single (1:Fin 4) (1:ℝ):Engel)+(0*y 0)•Pi.single (2:Fin 4) 1+((0*y 0)^2/2)•Pi.single (3:Fin 4) 1)=λ_=>Pi.single (1:Fin 4) 1:=by
  funext y;simp
 simp only[zero_mul,zero_smul,add_zero,zero_pow (by decide:2≠0),zero_div]
 rfl
lemma aG0:Dense {u:L2 | t6.bm u}:=by
 have aG1:∀f:Engel->ℂ,ContDiff ℝ ∞ f->HasCompactSupport f→∃u:L2,t6.bm u∧(u:Engel->ℂ)=ᵐ[volume] f+b5.n6 f 0:=by
  intro f hf hc;have hm:MemLp (λx=>f x+-(a5.a8 0 (a5.a8 0 f) x+a5.a8 1 (a5.a8 1 f) x)) 2 volume:=(hf.add (((a5.j8 0 (a5.j8 0 hf)).add (a5.j8 1 (a5.j8 1 hf))).neg)).continuous.memLp_of_hasCompactSupport (hc.add (((a5.l7 0 (a5.l7 0 hc)).add (a5.l7 1 (a5.l7 1 hc))).neg));let u:L2:=hm.toLp _;have Y5:(u:Engel->ℂ)=ᵐ[volume] f+b5.n6 f 0:=by
   filter_upwards [hm.coeFn_toLp]with x hx;rw[hx,Pi.add_apply,bA]
  have hT:(t6.T u:Engel->ℂ)=ᵐ[volume] f:=by
   have aG2:=c8.yo hf hc;have dJ:MemLp (λx=>f x+-(c8.a8 0 (c8.a8 0 f) x+c8.a8 1 (c8.a8 1 f) x)) 2 volume:=(hf.add (((c8.j8 0 (c8.j8 0 hf)).add (c8.j8 1 (c8.j8 1 hf))).neg)).continuous.memLp_of_hasCompactSupport (hc.add (((c8.l7 0 (c8.l7 0 hc)).add (c8.l7 1 (c8.l7 1 hc))).neg));have jw:u=dJ.toLp _:=by
    apply Lp.ext;filter_upwards [hm.coeFn_toLp,dJ.coeFn_toLp]with x J3 N4;rw[J3,N4];rfl
   change(c8.w7 u:Engel->ℂ)=ᵐ[volume] f;rw[jw];exact aG2
  exact⟨u,⟨f,hf,hc,hT,Y5⟩,Y5⟩
 have aG3:=Lp.dense_hasCompactSupport_contDiff (E:=Engel) (F:=ℂ) (p:=2) (μ:=(volume:Measure Engel)) ENNReal.ofNat_ne_top;intro w;rw[Metric.mem_closure_iff];intro ε hε;obtain⟨v,⟨φ,pa,pb,pc⟩,B8⟩:=Metric.mem_closure_iff.mp (aG3 (c8.c5 w)) (ε/2) (by positivity);let w0:L2:=c8.c5.symm v;have ah6:dist w w0<ε/2:=by
  rw[dist_eq_norm,<-c8.c5.norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply];simpa[dist_eq_norm]using B8
 let ψ:Engel->ℂ:=λp=>(c8.s4 p:ℂ)*φ p
 have K7:ContDiff ℝ ∞ ψ:=(Complex.ofRealCLM.contDiff.comp c8.jv).mul pc;have F5:HasCompactSupport ψ:=pb.mul_left;let f:Engel->ℂ:=λx=>
  ((2*Real.pi)^2:ℝ)⁻¹• ∫p:Engel,Complex.exp (Complex.I*((∑l:Fin 4,x l*p l:ℝ):ℂ))*ψ p
 obtain⟨x8,s7⟩:=kS K7 F5;have kU:∀(i j:Fin 4) (x:Engel),a5.a8 i (a5.a8 j f) x=((2*Real.pi)^2:ℝ)⁻¹• ∫p:Engel,Complex.exp (Complex.I*((∑l:Fin 4,x l*p l:ℝ):ℂ))*(Complex.I*(p i:ℂ)*(Complex.I*(p j:ℂ)*ψ p)):=by
  intro i j x;have aG4:ContDiff ℝ ∞ (λp:Engel=>Complex.I*(p j:ℂ)*ψ p):=(contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ j))).mul K7;have aG5:HasCompactSupport (λp:Engel=>Complex.I*(p j:ℂ)*ψ p):=F5.mul_left;have q9:a5.a8 j f=λy=>
   ((2*Real.pi)^2:ℝ)⁻¹• ∫p:Engel,Complex.exp (Complex.I*((∑l:Fin 4,y l*p l:ℝ):ℂ))*(Complex.I*(p j:ℂ)*ψ p):=funext λy=>s7 j y
  rw[q9];exact(kS aG4 aG5).2 i x
 have aG6:(w0:Engel->ℂ)=ᵐ[volume] λx=>f x+b5.n6 f 0 x:=by
  have aG7:Integrable (v:Engel->ℂ) volume:=(pc.continuous.integrable_of_hasCompactSupport pb).congr pa.symm;filter_upwards [c8.jq v aG7]with x hx;rw[hx,bA,kU 0 0 x,kU 1 1 x];have af:Integrable (λp:Engel=>Complex.exp (Complex.I*((∑l:Fin 4,x l*p l:ℝ):ℂ))*ψ p) volume:=((show Continuous (λp:Engel=>Complex.exp (Complex.I*((∑l:Fin 4,x l*p l:ℝ):ℂ))) by fun_prop).mul K7.continuous).integrable_of_hasCompactSupport F5.mul_left;have eK:Integrable (λp:Engel=>Complex.exp (Complex.I*((∑l:Fin 4,x l*p l:ℝ):ℂ))*(Complex.I*(p 0:ℂ)*(Complex.I*(p 0:ℂ)*ψ p))) volume:=((show Continuous (λp:Engel=>Complex.exp (Complex.I*((∑l:Fin 4,x l*p l:ℝ):ℂ))) by fun_prop).mul ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply 0))).mul ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply 0))).mul K7.continuous))).integrable_of_hasCompactSupport ((F5.mul_left).mul_left).mul_left;have pd:Integrable (λp:Engel=>Complex.exp (Complex.I*((∑l:Fin 4,x l*p l:ℝ):ℂ))*(Complex.I*(p 1:ℂ)*(Complex.I*(p 1:ℂ)*ψ p))) volume:=((show Continuous (λp:Engel=>Complex.exp (Complex.I*((∑l:Fin 4,x l*p l:ℝ):ℂ))) by fun_prop).mul ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply 1))).mul ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply 1))).mul K7.continuous))).integrable_of_hasCompactSupport ((F5.mul_left).mul_left).mul_left;have dm:f x+-((((2*Real.pi)^2:ℝ)⁻¹• ∫p:Engel,Complex.exp (Complex.I*((∑l:Fin 4,x l*p l:ℝ):ℂ))*(Complex.I*(p 0:ℂ)*(Complex.I*(p 0:ℂ)*ψ p)))+(((2*Real.pi)^2:ℝ)⁻¹• ∫p:Engel,Complex.exp (Complex.I*((∑l:Fin 4,x l*p l:ℝ):ℂ))*(Complex.I*(p 1:ℂ)*(Complex.I*(p 1:ℂ)*ψ p))))=((2*Real.pi)^2:ℝ)⁻¹• ∫p:Engel,Complex.exp (Complex.I*((∑l:Fin 4,x l*p l:ℝ):ℂ))*φ p:=by
   dsimp only[f];rw[<-smul_add,<-smul_neg,<-smul_add];congr 1;have aG8:Integrable (λp:Engel=>
    -(Complex.exp (Complex.I*((∑l:Fin 4,x l*p l:ℝ):ℂ))*(Complex.I*(p 0:ℂ)*(Complex.I*(p 0:ℂ)*ψ p))+Complex.exp (Complex.I*((∑l:Fin 4,x l*p l:ℝ):ℂ))*(Complex.I*(p 1:ℂ)*(Complex.I*(p 1:ℂ)*ψ p)))) volume:=(eK.add pd).neg
   rw[<-integral_add eK pd,<-integral_neg,<-integral_add af aG8];refine integral_congr_ae (ae_of_all _ λp=>?_);have v3:(1+(p 0:ℂ)^2+(p 1:ℂ)^2)*(c8.s4 p:ℂ)=1:=by
    unfold c8.s4;have B7:(1+p 0^2+p 1^2:ℝ)≠0:=by positivity
    exact_mod_cast mul_inv_cancel₀ B7
   dsimp only[ψ];linear_combination-Complex.exp (Complex.I*((∑l:Fin 4,x l*p l:ℝ):ℂ))*((p 0:ℂ)^2+(p 1:ℂ)^2)*(c8.s4 p:ℂ)*φ p*Complex.I_sq+Complex.exp (Complex.I*((∑l:Fin 4,x l*p l:ℝ):ℂ))*φ p*v3
  rw[dm];congr 1;refine integral_congr_ae (pa.mono λp hp=>by dsimp only;rw[hp])
 have aG9:∃M:ℝ,0<=M∧ ∀x,‖f x‖<=M*a5.c0 x:=by
  refine⟨((2*Real.pi)^2:ℝ)⁻¹*(2^8*((∫p,‖ψ p‖)+∑i,∫p,‖a5.d9 i 8 ψ p‖)),by
    have:0<=∫p,‖ψ p‖:=integral_nonneg λ_=>norm_nonneg _
    have:0<=∑i:Fin 4,∫p,‖a5.d9 i 8 ψ p‖:=Finset.sum_nonneg λ_ _=>integral_nonneg λ_=>norm_nonneg _
    positivity,λx=>?_⟩
  rw[norm_smul,Real.norm_of_nonneg (by positivity),mul_assoc];exact mul_le_mul_of_nonneg_left (a5.cP K7 F5 x) (by positivity)
 have aH0:∀i:Fin 4,∃M:ℝ,0<=M∧ ∀x,‖a5.a8 i f x‖<=M*a5.c0 x:=by
  intro i;have hs:ContDiff ℝ ∞ (λp:Engel=>Complex.I*(p i:ℂ)*ψ p):=(contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i))).mul K7;have hc:HasCompactSupport (λp:Engel=>Complex.I*(p i:ℂ)*ψ p):=F5.mul_left;refine⟨((2*Real.pi)^2:ℝ)⁻¹*(2^8*((∫p,‖Complex.I*(p i:ℂ)*ψ p‖)+∑l,∫p,‖a5.d9 l 8 (λp=>Complex.I*(p i:ℂ)*ψ p) p‖)),by
    have:0<=∫p,‖Complex.I*(p i:ℂ)*ψ p‖:=integral_nonneg λ_=>norm_nonneg _
    have:0<=∑l:Fin 4,∫p,‖a5.d9 l 8 (λp=>Complex.I*(p i:ℂ)*ψ p) p‖:=Finset.sum_nonneg λ_ _=>integral_nonneg λ_=>norm_nonneg _
    positivity,λx=>?_⟩
  rw[s7 i x,norm_smul,Real.norm_of_nonneg (by positivity),mul_assoc];exact mul_le_mul_of_nonneg_left (a5.cP hs hc x) (by positivity)
 have aH1:∀i j:Fin 4,∃M:ℝ,0<=M∧ ∀x,‖a5.a8 i (a5.a8 j f) x‖<=M*a5.c0 x:=by
  intro i j;have hs:ContDiff ℝ ∞ (λp:Engel=>Complex.I*(p i:ℂ)*(Complex.I*(p j:ℂ)*ψ p)):=(contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i))).mul ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ j))).mul K7);have hc:HasCompactSupport (λp:Engel=>Complex.I*(p i:ℂ)*(Complex.I*(p j:ℂ)*ψ p)):=(F5.mul_left).mul_left;refine⟨((2*Real.pi)^2:ℝ)⁻¹*(2^8*((∫p,‖Complex.I*(p i:ℂ)*(Complex.I*(p j:ℂ)*ψ p)‖)+∑l,∫p,‖a5.d9 l 8 (λp=>Complex.I*(p i:ℂ)*(Complex.I*(p j:ℂ)*ψ p)) p‖)),by
    have:0<=∫p,‖Complex.I*(p i:ℂ)*(Complex.I*(p j:ℂ)*ψ p)‖:=integral_nonneg λ_=>norm_nonneg _
    have:0<=∑l:Fin 4,∫p,‖a5.d9 l 8 (λp=>Complex.I*(p i:ℂ)*(Complex.I*(p j:ℂ)*ψ p)) p‖:=Finset.sum_nonneg λ_ _=>integral_nonneg λ_=>norm_nonneg _
    positivity,λx=>?_⟩
  rw[kU i j x,norm_smul,Real.norm_of_nonneg (by positivity),mul_assoc];exact mul_le_mul_of_nonneg_left (a5.cP hs hc x) (by positivity)
 obtain⟨M0,V2,cY⟩:=aG9;choose M1 F3 aw using aH0;choose M2 D2 ax using aH1;obtain⟨D5,D6,cZ,kV⟩:=d3.pR;let fn (n:ℕ) (x:Engel):ℂ:=d3.j2 (n+1:ℝ) x*f x;have u4 (n:ℕ):ContDiff ℝ ∞ (fn n):=(d3.Z2 _).mul x8;have w8 (n:ℕ):HasCompactSupport (fn n):=(d3.pQ (by positivity:(0:ℝ)<n+1)).mul_right;have aH2 (n:ℕ):=aG1 (fn n) (u4 n) (w8 n);choose un aH3 aH4 using aH2;let w9:ℝ:=max M0 (max (M1 0+M1 1) (M2 0 0+M2 1 1));have aH5:0<=w9:=le_trans V2 (le_max_left _ _);let K:ℝ:=2*(1+2*(1+D5)*4)*w9;have hK:0<=K:=by unfold K;positivity
 have eL:Tendsto un atTop (𝓝 w0):=by
  refine cX (bound:=λx=>K*a5.c0 x) aH4 aG6 ?_ (((memLp_two_iff_integrable_sq_norm a5.F0.aestronglyMeasurable).mp a5.cO).const_mul (K^2) |>.congr (ae_of_all _ λx=>by
     dsimp only;rw[mul_pow,Real.norm_of_nonneg (a5.n2 x)];unfold K;ring))
   ?_
  ·intro x;have z3:∀ᶠ n:ℕ in atTop,fn n x+b5.n6 (fn n) 0 x=f x+b5.n6 f 0 x:=by
    obtain⟨N,hN⟩:=exists_nat_gt ‖x‖;filter_upwards [eventually_ge_atTop N]with n hn;have q8:‖x‖<(n+1:ℝ):=by
     have:(N:ℝ)<=(n:ℝ):=by exact_mod_cast hn
     linarith
    have j7:(0:ℝ)<n+1:=by positivity
    rw[bA,bA];dsimp only[fn];rw[d3.eG j7 q8.le,one_mul,eJ 0 0 (d3.Z2 _) x8 x,eJ 1 1 (d3.Z2 _) x8 x,d3.eG j7 q8.le,kT j7 0 q8,kT j7 1 q8,pZ j7 0 0 q8,pZ j7 1 1 q8];ring
   exact tendsto_const_nhds.congr' (z3.mono λn hn=>hn.symm)
  ·intro n x;have hR:(1:ℝ)<=n+1:=by linarith[Nat.cast_nonneg (α:=ℝ) n]
   have j7:(0:ℝ)<n+1:=by linarith
   have pe:‖d3.j2 (n+1:ℝ) x‖<=1:=d3.eF _ x;have jj (i:Fin 4):‖a5.a8 i (d3.j2 (n+1:ℝ)) x‖<=D5:=(cZ (n+1:ℝ) hR i x).trans (div_le_self D6 hR);have aH6 (i j:Fin 4):‖a5.a8 i (a5.a8 j (d3.j2 (n+1:ℝ))) x‖<=D5:=(kV (n+1:ℝ) hR i j x).trans (div_le_self D6 (by nlinarith));have pg:‖f x‖<=w9*a5.c0 x:=(cY x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (a5.n2 x));have aH7:‖a5.a8 0 f x‖<=w9*a5.c0 x:=(aw 0 x).trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (F3 1)).trans ((le_max_left _ _).trans (le_max_right _ _))) (a5.n2 x));have aH8:‖a5.a8 1 f x‖<=w9*a5.c0 x:=(aw 1 x).trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (F3 0)).trans ((le_max_left _ _).trans (le_max_right _ _))) (a5.n2 x));have aH9:‖a5.a8 0 (a5.a8 0 f) x‖<=w9*a5.c0 x:=(ax 0 0 x).trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (D2 1 1)).trans ((le_max_right _ _).trans (le_max_right _ _))) (a5.n2 x));have aI0:‖a5.a8 1 (a5.a8 1 f) x‖<=w9*a5.c0 x:=(ax 1 1 x).trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (D2 0 0)).trans ((le_max_right _ _).trans (le_max_right _ _))) (a5.n2 x))
   have ph (i:Fin 4) (z7:‖a5.a8 i f x‖<=w9*a5.c0 x) (x6:‖a5.a8 i (a5.a8 i f) x‖<=w9*a5.c0 x):‖a5.a8 i (a5.a8 i (fn n)) x‖<=(1+3*D5)*w9*a5.c0 x:=by
    dsimp only[fn];rw[eJ i i (d3.Z2 _) x8 x];have b1:‖a5.a8 i (a5.a8 i (d3.j2 (n+1:ℝ))) x*f x‖<=D5*(w9*a5.c0 x):=by
     rw[norm_mul];exact mul_le_mul (aH6 i i) pg (norm_nonneg _) D6
    have b2:‖a5.a8 i (d3.j2 (n+1:ℝ)) x*a5.a8 i f x‖<=D5*(w9*a5.c0 x):=by
     rw[norm_mul];exact mul_le_mul (jj i) z7 (norm_nonneg _) D6
    have b3:‖d3.j2 (n+1:ℝ) x*a5.a8 i (a5.a8 i f) x‖<=1*(w9*a5.c0 x):=by
     rw[norm_mul];exact mul_le_mul pe x6 (norm_nonneg _) zero_le_one
    have t1:=norm_add_le (a5.a8 i (a5.a8 i (d3.j2 (n+1:ℝ))) x*f x+a5.a8 i (d3.j2 (n+1:ℝ)) x*a5.a8 i f x+a5.a8 i (d3.j2 (n+1:ℝ)) x*a5.a8 i f x) (d3.j2 (n+1:ℝ) x*a5.a8 i (a5.a8 i f) x);have t2:=norm_add_le (a5.a8 i (a5.a8 i (d3.j2 (n+1:ℝ))) x*f x+a5.a8 i (d3.j2 (n+1:ℝ)) x*a5.a8 i f x) (a5.a8 i (d3.j2 (n+1:ℝ)) x*a5.a8 i f x);have t3:=norm_add_le (a5.a8 i (a5.a8 i (d3.j2 (n+1:ℝ))) x*f x) (a5.a8 i (d3.j2 (n+1:ℝ)) x*a5.a8 i f x);linarith
   have ah7:‖fn n x+b5.n6 (fn n) 0 x‖<=(3+6*D5)*w9*a5.c0 x:=by
    rw[bA];have b0:‖fn n x‖<=w9*a5.c0 x:=by
     dsimp only[fn];rw[norm_mul];exact(mul_le_mul pe pg (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have t1:=norm_add_le (fn n x) (-(a5.a8 0 (a5.a8 0 (fn n)) x+a5.a8 1 (a5.a8 1 (fn n)) x));rw[norm_neg]at t1;have t2:=norm_add_le (a5.a8 0 (a5.a8 0 (fn n)) x) (a5.a8 1 (a5.a8 1 (fn n)) x);linarith[ph 0 aH7 aH9,ph 1 aH8 aI0]
   have ah8:‖f x+b5.n6 f 0 x‖<=3*w9*a5.c0 x:=by
    rw[bA];have t1:=norm_add_le (f x) (-(a5.a8 0 (a5.a8 0 f) x+a5.a8 1 (a5.a8 1 f) x));rw[norm_neg]at t1;have t2:=norm_add_le (a5.a8 0 (a5.a8 0 f) x) (a5.a8 1 (a5.a8 1 f) x);linarith
   have h9:=norm_sub_le (fn n x+b5.n6 (fn n) 0 x) (f x+b5.n6 f 0 x);have D3:0<=w9*a5.c0 x:=mul_nonneg aH5 (a5.n2 x);change ‖fn n x+b5.n6 (fn n) 0 x-(f x+b5.n6 f 0 x)‖<=K*a5.c0 x;unfold K;nlinarith
 obtain⟨N,hN⟩:=(Metric.tendsto_nhds.mp eL (ε/2) (by positivity)).exists;exact⟨un N,aH3 N,(dist_triangle w w0 (un N)).trans_lt (by rw[dist_comm w0 (un N)];linarith)⟩
lemma pj:ContDiff ℝ ∞ (λx:Engel=>x 0^2/2):=((contDiff_apply ℝ ℝ 0).pow 2).div_const 2
lemma V3:ContDiff ℝ ∞ (λqp:a6.a7=>
 a6.b9 (qp.2 1) (qp.2 2) (qp.2 3) (qp.1 0)):=by
 unfold a6.b9;exact(((contDiff_apply ℝ ℝ 1).comp contDiff_snd).add (((contDiff_apply ℝ ℝ 0).comp contDiff_fst).mul ((contDiff_apply ℝ ℝ 2).comp contDiff_snd))).add (((((contDiff_apply ℝ ℝ 0).comp contDiff_fst).pow 2).mul ((contDiff_apply ℝ ℝ 3).comp contDiff_snd)).div_const 2)
lemma V4:ContDiff ℝ ∞ a6.j0:=(((contDiff_apply ℝ ℝ 0).comp contDiff_snd).pow 2).add (V3.pow 2)
lemma kW:ContDiff ℝ ∞ (λqp:a6.a7=>qp.1 0^2/2):=pj.comp contDiff_fst
lemma eM:ContDiff ℝ ∞ (λqp:a6.a7=>qp.2 2+qp.1 0*qp.2 3):=((contDiff_apply ℝ ℝ 2).comp contDiff_snd).add (((contDiff_apply ℝ ℝ 0).comp contDiff_fst).mul ((contDiff_apply ℝ ℝ 3).comp contDiff_snd))
lemma eN:ContDiff ℝ ∞ (λqp:a6.a7=>qp.2 3^2/4):=(((contDiff_apply ℝ ℝ 3).comp contDiff_snd).pow 2).div_const 4
lemma eO(i:Fin 4)(n:ℕ){a:a6.a7->ℂ}(ha:ContDiff ℝ ∞ a) (q p:Engel):a5.d9 i n (λp'=>a (q,p')) p=c6.d4 i n a (q,p):=by
 induction n generalizing p with
 | zero=>rfl
 | succ m ih=>
  have q9:a5.d9 i m (λp'=>a (q,p'))=λp'=>c6.d4 i m a (q,p'):=funext ih
  change a5.a8 i (a5.d9 i m (λp'=>a (q,p'))) p=_;rw[q9]
  have p5:ContDiff ℝ ∞ (c6.d4 i m a):=by
   clear ih q9 p
   induction m with
   | zero=>exact ha
   | succ k ihk=>exact c6.V0 i ihk
  have hd:HasFDerivAt (λp'=>c6.d4 i m a (q,p')) ((fderiv ℝ (c6.d4 i m a) (q,p)).comp (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ Engel))) p:=(p5.differentiable (by simp) (q,p)).hasFDerivAt.comp p ((hasFDerivAt_const q p).prodMk (hasFDerivAt_id p));rw[a5.a8,hd.fderiv];rfl
lemma eP{f:Engel->ℂ}(hf:ContDiff ℝ ∞ f)(x:Engel):horizontalY f x=a5.a8 1 f x+(x 0:ℂ)*a5.a8 2 f x+((x 0^2/2:ℝ):ℂ)*a5.a8 3 f x:=by
 unfold horizontalY a5.a8;have hd:=(hf.differentiable (by simp) x).hasFDerivAt;rw[map_add,map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul]
lemma pk{f:Engel->ℂ}(hf:ContDiff ℝ ∞ f)(x:Engel):horizontalY (horizontalY f) x=a5.a8 1 (a5.a8 1 f) x+(x 0:ℂ)*(a5.a8 1 (a5.a8 2 f) x+a5.a8 2 (a5.a8 1 f) x)+((x 0^2/2:ℝ):ℂ)*(a5.a8 1 (a5.a8 3 f) x+a5.a8 3 (a5.a8 1 f) x)+((x 0^2:ℝ):ℂ)*a5.a8 2 (a5.a8 2 f) x+((x 0^3/2:ℝ):ℂ)*(a5.a8 2 (a5.a8 3 f) x+a5.a8 3 (a5.a8 2 f) x)+((x 0^4/4:ℝ):ℂ)*a5.a8 3 (a5.a8 3 f) x:=by
 have aI1:ContDiff ℝ ∞ (horizontalY f):=p8 A8.1 hf;rw[eP aI1 x];have q9:horizontalY f=λy=>
  a5.a8 1 f y+(y 0:ℂ)*a5.a8 2 f y+((y 0^2/2:ℝ):ℂ)*a5.a8 3 f y:=funext λy=>eP hf y
 have pl (i:Fin 4) (hi:i≠0) (y:Engel):a5.a8 i (λz:Engel=>(z 0:ℂ)) y=0:=by
  have hd:HasFDerivAt (λz:Engel=>(z 0:ℂ)) (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R:=ℝ) (φ:=λ_:Fin 4=>ℝ) (0:Fin 4))) y:=Complex.ofRealCLM.hasFDerivAt.comp y (ContinuousLinearMap.proj (R:=ℝ) (φ:=λ_:Fin 4=>ℝ) (0:Fin 4)).hasFDerivAt;rw[a5.a8,hd.fderiv];simp[Pi.single_eq_of_ne hi.symm]
 have aI2 (i:Fin 4) (hi:i≠0) (y:Engel):a5.a8 i (λz:Engel=>((z 0^2/2:ℝ):ℂ)) y=0:=by
  have eQ:ContDiff ℝ ∞ (λz:Engel=>(z 0:ℂ)):=Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 0);have aI3:(λz:Engel=>((z 0^2/2:ℝ):ℂ))=λz=>((1/2:ℝ):ℂ)*((z 0:ℂ)*(z 0:ℂ)):=by
   funext z;push_cast;ring
  rw[aI3,K6 i contDiff_const (eQ.mul eQ) y,K6 i eQ eQ y,pl i hi y];simp[a5.a8]
 have kX (i:Fin 4) (hi:i≠0):a5.a8 i (horizontalY f) x=a5.a8 i (a5.a8 1 f) x+(x 0:ℂ)*a5.a8 i (a5.a8 2 f) x+((x 0^2/2:ℝ):ℂ)*a5.a8 i (a5.a8 3 f) x:=by
  rw[q9];have pm:ContDiff ℝ ∞ (λy:Engel=>(y 0:ℂ)):=Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 0);have pn:ContDiff ℝ ∞ (λy:Engel=>((y 0^2/2:ℝ):ℂ)):=Complex.ofRealCLM.contDiff.comp pj;have h1:ContDiff ℝ ∞ (a5.a8 1 f):=a5.j8 1 hf;have h2:ContDiff ℝ ∞ (λy:Engel=>(y 0:ℂ)*a5.a8 2 f y):=pm.mul (a5.j8 2 hf);have h3:ContDiff ℝ ∞ (λy:Engel=>((y 0^2/2:ℝ):ℂ)*a5.a8 3 f y):=pn.mul (a5.j8 3 hf);have hd:HasFDerivAt (λy=>a5.a8 1 f y+(y 0:ℂ)*a5.a8 2 f y+((y 0^2/2:ℝ):ℂ)*a5.a8 3 f y) _ x:=((h1.differentiable (by simp) x).hasFDerivAt.add (h2.differentiable (by simp) x).hasFDerivAt).add (h3.differentiable (by simp) x).hasFDerivAt;change fderiv ℝ _ x (Pi.single i 1)=_;rw[hd.fderiv];change a5.a8 i (a5.a8 1 f) x+a5.a8 i (λy=>(y 0:ℂ)*a5.a8 2 f y) x+a5.a8 i (λy=>((y 0^2/2:ℝ):ℂ)*a5.a8 3 f y) x=_;rw[K6 i pm (a5.j8 2 hf) x,K6 i pn (a5.j8 3 hf) x,pl i hi x,aI2 i hi x];ring
 rw[kX 1 (by decide),kX 2 (by decide),kX 3 (by decide)];push_cast;ring
lemma po(x:Engel):(1+‖x‖)^4*(1+‖x‖)⁻¹^12<=a5.c0 x:=by
 have j7:0<1+‖x‖:=by positivity
 have heq:(1+‖x‖)^4*(1+‖x‖)⁻¹^12=(1+‖x‖)⁻¹^8:=by
  rw[inv_pow,inv_pow];field_simp[j7.ne']
 rw[heq];exact a5.jz x
lemma aI4(x:Engel)(i:Fin 4): |x i|<=1+‖x‖:=by
 have hi: |x i|<=‖x‖:=by rw[<-Real.norm_eq_abs];exact norm_le_pi_norm x i
 linarith
lemma aI5{f:Engel->ℂ}(hf:ContDiff ℝ ∞ f){M:ℝ}(hM:0<=M) (h0:∀x,‖f x‖<=M*(1+‖x‖)⁻¹^12) (h1:∀i x,‖a5.a8 i f x‖<=M*(1+‖x‖)⁻¹^12) (h2:∀i j x,‖a5.a8 i (a5.a8 j f) x‖<=M*(1+‖x‖)⁻¹^12) {u v:L2}(hu:(u:Engel->ℂ)=ᵐ[volume] f) (hv:(v:Engel->ℂ)=ᵐ[volume] s3 f):
 X4 u v:=by
 have Z5 (x:Engel):(1+‖x‖)⁻¹^12<=a5.c0 x:=by
  refine le_trans ?_ (po x);exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith[norm_nonneg x]))
 have V5 (k:ℕ) (hk:k<=4) (x:Engel):
  |x 0|^k*(1+‖x‖)⁻¹^12<=a5.c0 x:=by
  refine le_trans ?_ (po x);refine mul_le_mul_of_nonneg_right ?_ (by positivity);exact(pow_le_pow_left₀ (abs_nonneg _) (aI4 x 0) k).trans (pow_le_pow_right₀ (by linarith[norm_nonneg x]) hk)
 have pp:∀ {g:Engel->ℂ} {B:ℝ},Continuous g→ 0<=B→(∀x,‖g x‖<=B*a5.c0 x)->MemLp g 2 volume:=fun{g} {B} hg hB H2=>by
  refine(memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr ?_;have cK:=(memLp_two_iff_integrable_sq_norm a5.F0.aestronglyMeasurable).mp a5.cO;refine(cK.const_mul (B^2)).mono' (hg.norm.pow 2).aestronglyMeasurable (ae_of_all _ λx=>?_);rw[Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (a5.n2 x),<-mul_pow];exact pow_le_pow_left₀ (norm_nonneg _) (H2 x) 2
 have pq:∀x,‖horizontalX f x‖<=M*a5.c0 x:=λx=>
  (h1 0 x).trans (mul_le_mul_of_nonneg_left (Z5 x) hM)
 have ps:∀x,‖horizontalY f x‖<=3*M*a5.c0 x:=λx=>by
  rw[eP hf x];have t1:=norm_add_le (a5.a8 1 f x+(x 0:ℂ)*a5.a8 2 f x) (((x 0^2/2:ℝ):ℂ)*a5.a8 3 f x);have t2:=norm_add_le (a5.a8 1 f x) ((x 0:ℂ)*a5.a8 2 f x);have b1:‖a5.a8 1 f x‖<=M*a5.c0 x:=(h1 1 x).trans (mul_le_mul_of_nonneg_left (Z5 x) hM);have b2:‖(x 0:ℂ)*a5.a8 2 f x‖<=M*a5.c0 x:=by
   rw[norm_mul,Complex.norm_real,Real.norm_eq_abs];refine(mul_le_mul_of_nonneg_left (h1 2 x) (abs_nonneg _)).trans ?_;have:=V5 1 (by decide) x;rw[pow_one]at this;nlinarith
  have b3:‖((x 0^2/2:ℝ):ℂ)*a5.a8 3 f x‖<=M*a5.c0 x:=by
   rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)];refine(mul_le_mul_of_nonneg_left (h1 3 x) (by positivity)).trans ?_;have p2:=V5 2 (by decide) x;rw[sq_abs]at p2;have kY:x 0^2/2*(1+‖x‖)⁻¹^12<=a5.c0 x:=by
    linarith[show 0<=x 0^2*(1+‖x‖)⁻¹^12 by positivity]
   have hmul:=mul_le_mul_of_nonneg_left kY hM;linarith
  linarith
 have pu:MemLp (horizontalX f) 2 volume:=pp (p8 x5.1 hf).continuous hM pq;have pv:MemLp (horizontalY f) 2 volume:=pp (p8 A8.1 hf).continuous (by positivity) ps;let a:L2:=pu.toLp _;let b:L2:=pv.toLp _;obtain⟨D5,D6,cZ,kV⟩:=d3.pR;let fn (n:ℕ) (x:Engel):ℂ:=d3.j2 (n+1:ℝ) x*f x;have u4 (n:ℕ):ContDiff ℝ ∞ (fn n):=(d3.Z2 _).mul hf;have w8 (n:ℕ):HasCompactSupport (fn n):=(d3.pQ (by positivity:(0:ℝ)<n+1)).mul_right;let un (n:ℕ):L2:=((u4 n).continuous.memLp_of_hasCompactSupport (w8 n)).toLp _;let an (n:ℕ):L2:=((p8 x5.1 (u4 n)).continuous.memLp_of_hasCompactSupport (u9 vx (w8 n))).toLp _;let bn (n:ℕ):L2:=((p8 A8.1 (u4 n)).continuous.memLp_of_hasCompactSupport (u9 vy (w8 n))).toLp _;let vn (n:ℕ):L2:=((((p8 x5.1 (p8 x5.1 (u4 n))).add (p8 A8.1 (p8 A8.1 (u4 n)))).neg).continuous.memLp_of_hasCompactSupport (((u9 vx (u9 vx (w8 n))).add (u9 vy (u9 vy (w8 n)))).neg)).toLp _;let M':ℝ:=(1+3*D5)*M;have Z3:0<=M':=by unfold M';positivity
 have aI6 (n:ℕ) (x:Engel):‖fn n x‖<=M'*(1+‖x‖)⁻¹^12:=by
  dsimp only[fn];rw[norm_mul];have e5:=mul_le_mul (d3.eF (n+1:ℝ) x) (h0 x) (norm_nonneg _) zero_le_one;have D3:0<=M*(1+‖x‖)⁻¹^12:=by positivity
  unfold M';nlinarith
 have eR (n:ℕ) (i:Fin 4) (x:Engel):‖a5.a8 i (fn n) x‖<=M'*(1+‖x‖)⁻¹^12:=by
  have hR:(1:ℝ)<=n+1:=by linarith[Nat.cast_nonneg (α:=ℝ) n]
  dsimp only[fn];rw[K6 i (d3.Z2 _) hf x];have b1:‖a5.a8 i (d3.j2 (n+1:ℝ)) x*f x‖<=D5*(M*(1+‖x‖)⁻¹^12):=by
   rw[norm_mul];exact mul_le_mul ((cZ _ hR i x).trans (div_le_self D6 hR)) (h0 x) (norm_nonneg _) D6
  have b2:‖d3.j2 (n+1:ℝ) x*a5.a8 i f x‖<=1*(M*(1+‖x‖)⁻¹^12):=by
   rw[norm_mul];exact mul_le_mul (d3.eF _ x) (h1 i x) (norm_nonneg _) zero_le_one
  have t:=norm_add_le (a5.a8 i (d3.j2 (n+1:ℝ)) x*f x) (d3.j2 (n+1:ℝ) x*a5.a8 i f x);have D3:0<=M*(1+‖x‖)⁻¹^12:=by positivity
  unfold M';nlinarith
 have aI7 (n:ℕ) (i j:Fin 4) (x:Engel):‖a5.a8 i (a5.a8 j (fn n)) x‖<=M'*(1+‖x‖)⁻¹^12:=by
  have hR:(1:ℝ)<=n+1:=by linarith[Nat.cast_nonneg (α:=ℝ) n]
  dsimp only[fn];rw[eJ i j (d3.Z2 _) hf x];have b1:‖a5.a8 i (a5.a8 j (d3.j2 (n+1:ℝ))) x*f x‖<=D5*(M*(1+‖x‖)⁻¹^12):=by
   rw[norm_mul];exact mul_le_mul ((kV _ hR i j x).trans (div_le_self D6 (by nlinarith))) (h0 x) (norm_nonneg _) D6
  have b2:‖a5.a8 j (d3.j2 (n+1:ℝ)) x*a5.a8 i f x‖<=D5*(M*(1+‖x‖)⁻¹^12):=by
   rw[norm_mul];exact mul_le_mul ((cZ _ hR j x).trans (div_le_self D6 hR)) (h1 i x) (norm_nonneg _) D6
  have b3:‖a5.a8 i (d3.j2 (n+1:ℝ)) x*a5.a8 j f x‖<=D5*(M*(1+‖x‖)⁻¹^12):=by
   rw[norm_mul];exact mul_le_mul ((cZ _ hR i x).trans (div_le_self D6 hR)) (h1 j x) (norm_nonneg _) D6
  have b4:‖d3.j2 (n+1:ℝ) x*a5.a8 i (a5.a8 j f) x‖<=1*(M*(1+‖x‖)⁻¹^12):=by
   rw[norm_mul];exact mul_le_mul (d3.eF _ x) (h2 i j x) (norm_nonneg _) zero_le_one
  have t1:=norm_add_le (a5.a8 i (a5.a8 j (d3.j2 (n+1:ℝ))) x*f x+a5.a8 j (d3.j2 (n+1:ℝ)) x*a5.a8 i f x+a5.a8 i (d3.j2 (n+1:ℝ)) x*a5.a8 j f x) (d3.j2 (n+1:ℝ) x*a5.a8 i (a5.a8 j f) x);have t2:=norm_add_le (a5.a8 i (a5.a8 j (d3.j2 (n+1:ℝ))) x*f x+a5.a8 j (d3.j2 (n+1:ℝ)) x*a5.a8 i f x) (a5.a8 i (d3.j2 (n+1:ℝ)) x*a5.a8 j f x);have t3:=norm_add_le (a5.a8 i (a5.a8 j (d3.j2 (n+1:ℝ))) x*f x) (a5.a8 j (d3.j2 (n+1:ℝ)) x*a5.a8 i f x);unfold M';linarith
 have pw:∀ {g:Engel->ℂ} {B:ℝ},ContDiff ℝ ∞ g→ 0<=B→(∀i j x,‖a5.a8 i (a5.a8 j g) x‖<=B*(1+‖x‖)⁻¹^12)→∀x,‖s3 g x‖<=10*B*a5.c0 x:=by
  intro g B hg hB px x;unfold s3;rw[norm_neg];have N4:‖horizontalX (horizontalX g) x‖<=B*a5.c0 x:=(px 0 0 x).trans (mul_le_mul_of_nonneg_left (Z5 x) hB);have hy2:‖horizontalY (horizontalY g) x‖<=9*B*a5.c0 x:=by
   rw[pk hg x];have b (i j:Fin 4) (k:ℕ) (hk:k<=4):
    |x 0|^k*‖a5.a8 i (a5.a8 j g) x‖<=B*a5.c0 x:=by
    refine(mul_le_mul_of_nonneg_left (px i j x) (by positivity)).trans ?_;have:=V5 k hk x;nlinarith
   have kZ:‖a5.a8 1 (a5.a8 1 g) x‖<=B*a5.c0 x:=by
    simpa using b 1 1 0 (by decide)
   have h01:‖(x 0:ℂ)*(a5.a8 1 (a5.a8 2 g) x+a5.a8 2 (a5.a8 1 g) x)‖<=2*B*a5.c0 x:=by
    rw[norm_mul,Complex.norm_real,Real.norm_eq_abs];have t:=mul_le_mul_of_nonneg_left (norm_add_le (a5.a8 1 (a5.a8 2 g) x) (a5.a8 2 (a5.a8 1 g) x)) (abs_nonneg (x 0));have b1:=b 1 2 1 (by decide);have b2:=b 2 1 1 (by decide);rw[pow_one]at b1 b2;linarith
   have h02:‖((x 0^2/2:ℝ):ℂ)*(a5.a8 1 (a5.a8 3 g) x+a5.a8 3 (a5.a8 1 g) x)‖<=B*a5.c0 x:=by
    rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)];have t:=mul_le_mul_of_nonneg_left (norm_add_le (a5.a8 1 (a5.a8 3 g) x) (a5.a8 3 (a5.a8 1 g) x)) (show 0<=x 0^2/2 by positivity);have b1:=b 1 3 2 (by decide);have b2:=b 3 1 2 (by decide);rw[sq_abs]at b1 b2;linarith
   have h03:‖((x 0^2:ℝ):ℂ)*a5.a8 2 (a5.a8 2 g) x‖<=B*a5.c0 x:=by
    rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)];have b1:=b 2 2 2 (by decide);rw[sq_abs]at b1;exact b1
   have h04:‖((x 0^3/2:ℝ):ℂ)*(a5.a8 2 (a5.a8 3 g) x+a5.a8 3 (a5.a8 2 g) x)‖<=2*B*a5.c0 x:=by
    rw[norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,show |(2:ℝ)|=2 by norm_num,abs_pow];have t:=mul_le_mul_of_nonneg_left (norm_add_le (a5.a8 2 (a5.a8 3 g) x) (a5.a8 3 (a5.a8 2 g) x)) (by positivity:0<=|x 0|^3/2);have b1:=b 2 3 3 (by decide);have b2:=b 3 2 3 (by decide);linarith[mul_nonneg hB (a5.n2 x)]
   have h05:‖((x 0^4/4:ℝ):ℂ)*a5.a8 3 (a5.a8 3 g) x‖<=B*a5.c0 x:=by
    rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)];have b1:=b 3 3 4 (by decide);have h4: |x 0|^4=x 0^4:=by
     calc |x 0|^4=(|x 0|^2)^2:=by ring
      _=(x 0^2)^2:=by rw[sq_abs]
      _=x 0^4:=by ring
    rw[h4]at b1;linarith[mul_nonneg hB (a5.n2 x)]
   refine(norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le kZ h01) h02) h03) h04) h05).trans ?_;linarith[mul_nonneg hB (a5.n2 x)]
  exact(norm_add_le _ _).trans (by linarith)
 have eS:∀x:Engel,∀ᶠ n:ℕ in atTop,fn n x=f x∧horizontalX (fn n) x=horizontalX f x∧horizontalY (fn n) x=horizontalY f x∧s3 (fn n) x=s3 f x:=by
  intro x;obtain⟨N,hN⟩:=exists_nat_gt ‖x‖;filter_upwards [eventually_ge_atTop N]with n hn;have q8:‖x‖<(n+1:ℝ):=by
   have:(N:ℝ)<=(n:ℝ):=by exact_mod_cast hn
   linarith
  have j7:(0:ℝ)<n+1:=by positivity
  have z3:fn n=ᶠ[𝓝 x] f:=by
   filter_upwards [Metric.isOpen_ball.mem_nhds (show x∈ball 0 (n+1:ℝ) by
    simpa[dist_zero_right]using q8)]with y hy
   rw[mem_ball,dist_zero_right]at hy;dsimp only[fn];rw[d3.eG j7 hy.le,one_mul]
  have hX:horizontalX (fn n)=ᶠ[𝓝 x] horizontalX f:=by
   filter_upwards [z3.eventuallyEq_nhds]with y hy;unfold horizontalX;rw[hy.fderiv_eq]
  have hY:horizontalY (fn n)=ᶠ[𝓝 x] horizontalY f:=by
   filter_upwards [z3.eventuallyEq_nhds]with y hy;unfold horizontalY;rw[hy.fderiv_eq]
  refine⟨z3.eq_of_nhds,hX.eq_of_nhds,hY.eq_of_nhds,?_⟩;unfold s3;rw[show horizontalX (horizontalX (fn n)) x=horizontalX (horizontalX f) x by
   unfold horizontalX at hX ⊢;rw[hX.fderiv_eq],
   show horizontalY (horizontalY (fn n)) x=horizontalY (horizontalY f) x by
    unfold horizontalY at hY ⊢;rw[hY.fderiv_eq]]
 have aJ3:Integrable (λx=>a5.c0 x^2) volume:=by
  simpa[Real.norm_of_nonneg (a5.n2 _)]using(memLp_two_iff_integrable_sq_norm a5.F0.aestronglyMeasurable).mp a5.cO
 have eT (C:ℝ) (hC:0<=C):Integrable (λx=>(C*a5.c0 x)^2) volume:=by
  simpa[mul_pow]using aJ3.const_mul (C^2)
 have aJ4:Tendsto un atTop (𝓝 u):=cX (λn=>MemLp.coeFn_toLp _) hu (λx=>tendsto_const_nhds.congr' ((eS x).mono λn hn=>hn.1.symm)) (eT (M'+M) (by positivity)) (λn x=>(norm_sub_le _ _).trans (by
    have b1:=(aI6 n x).trans (mul_le_mul_of_nonneg_left (Z5 x) Z3);have b2:=(h0 x).trans (mul_le_mul_of_nonneg_left (Z5 x) hM);linarith))
 have py:Tendsto an atTop (𝓝 a):=cX (λn=>MemLp.coeFn_toLp _) pu.coeFn_toLp (λx=>tendsto_const_nhds.congr' ((eS x).mono λn hn=>hn.2.1.symm)) (eT (M'+M) (by positivity)) (λn x=>by
    change ‖a5.a8 0 (fn n) x-horizontalX f x‖<=_;refine(norm_sub_le _ _).trans ?_;have b1:=(eR n 0 x).trans (mul_le_mul_of_nonneg_left (Z5 x) Z3);have b2:=pq x;linarith)
 have pz:Tendsto bn atTop (𝓝 b):=cX (λn=>MemLp.coeFn_toLp _) pv.coeFn_toLp (λx=>tendsto_const_nhds.congr' ((eS x).mono λn hn=>hn.2.2.1.symm)) (eT (3*(M'+M)) (by positivity)) (λn x=>by
    change ‖horizontalY (fn n) x-horizontalY f x‖<=_;refine(norm_sub_le _ _).trans ?_;have hYn:‖horizontalY (fn n) x‖<=3*M'*a5.c0 x:=by
     rw[eP (u4 n) x];have t1:=norm_add_le (a5.a8 1 (fn n) x+(x 0:ℂ)*a5.a8 2 (fn n) x) (((x 0^2/2:ℝ):ℂ)*a5.a8 3 (fn n) x);have t2:=norm_add_le (a5.a8 1 (fn n) x) ((x 0:ℂ)*a5.a8 2 (fn n) x);have b1:=(eR n 1 x).trans (mul_le_mul_of_nonneg_left (Z5 x) Z3);have b2:‖(x 0:ℂ)*a5.a8 2 (fn n) x‖<=M'*a5.c0 x:=by
      rw[norm_mul,Complex.norm_real,Real.norm_eq_abs];refine(mul_le_mul_of_nonneg_left (eR n 2 x) (abs_nonneg _)).trans ?_;have:=V5 1 (by decide) x;rw[pow_one]at this;nlinarith
     have b3:‖((x 0^2/2:ℝ):ℂ)*a5.a8 3 (fn n) x‖<=M'*a5.c0 x:=by
      rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)];refine(mul_le_mul_of_nonneg_left (eR n 3 x) (by positivity)).trans ?_;have p2:=V5 2 (by decide) x;rw[sq_abs]at p2;have kY:x 0^2/2*(1+‖x‖)⁻¹^12<=a5.c0 x:=by
       linarith[show 0<=x 0^2*(1+‖x‖)⁻¹^12 by positivity]
      have hmul:=mul_le_mul_of_nonneg_left kY Z3;linarith
     linarith
    linarith[ps x])
 have aJ5:Tendsto vn atTop (𝓝 v):=cX (λn=>MemLp.coeFn_toLp _) hv (λx=>tendsto_const_nhds.congr' ((eS x).mono λn hn=>hn.2.2.2.symm)) (eT (10*(M'+M)) (by positivity)) (λn x=>by
    change ‖s3 (fn n) x-s3 f x‖<=_;refine(norm_sub_le _ _).trans ?_;have b1:=pw (u4 n) Z3 (aI7 n) x;have b2:=pw hf hM h2 x;linarith)
 refine⟨a,b,?_,?_⟩
 ·have k7 (n:ℕ):(un n,an n,bn n)∈horizontalGraph:=subset_closure ⟨fn n,u4 n,w8 n,((u4 n).continuous.memLp_of_hasCompactSupport (w8 n)).coeFn_toLp,((p8 x5.1 (u4 n)).continuous.memLp_of_hasCompactSupport (u9 vx (w8 n))).coeFn_toLp,((p8 A8.1 (u4 n)).continuous.memLp_of_hasCompactSupport (u9 vy (w8 n))).coeFn_toLp⟩;exact isClosed_closure.mem_of_tendsto (aJ4.prodMk_nhds (py.prodMk_nhds pz)) (Eventually.of_forall k7)
 ·intro q hq;have ea (n:ℕ):(an n:Engel->ℂ)=ᵐ[volume] horizontalX (fn n):=((p8 x5.1 (u4 n)).continuous.memLp_of_hasCompactSupport (u9 vx (w8 n))).coeFn_toLp;have eb (n:ℕ):(bn n:Engel->ℂ)=ᵐ[volume] horizontalY (fn n):=((p8 A8.1 (u4 n)).continuous.memLp_of_hasCompactSupport (u9 vy (w8 n))).coeFn_toLp;have ev (n:ℕ):(vn n:Engel->ℂ)=ᵐ[volume] s3 (fn n):=((((p8 x5.1 (p8 x5.1 (u4 n))).add (p8 A8.1 (p8 A8.1 (u4 n)))).neg).continuous.memLp_of_hasCompactSupport (((u9 vx (u9 vx (w8 n))).add (u9 vy (u9 vy (w8 n)))).neg)).coeFn_toLp;have heq (n:ℕ):inner ℂ (an n) q.2.1+inner ℂ (bn n) q.2.2=inner ℂ (vn n) q.1:=by
   have hr:=dN (u4 n) (w8 n) (ea n) (eb n) (ev n) q hq;have hi:=dN (u4 n) (w8 n) (ea n) (eb n) (ev n) (Complex.I•q) (A5.smul_mem _ hq);simp only[b5.bh,Prod.smul_fst,Prod.smul_snd,inner_smul_right,Complex.I_mul_re]at hr hi;exact Complex.ext hr (by rw[Complex.add_im];linarith only[hi])
  have aJ6:Tendsto (λn=>inner ℂ (an n) q.2.1+inner ℂ (bn n) q.2.2) atTop (𝓝 (inner ℂ a q.2.1+inner ℂ b q.2.2)):=(py.inner tendsto_const_nhds).add (pz.inner tendsto_const_nhds);have aJ7:Tendsto (λn=>inner ℂ (vn n) q.1) atTop (𝓝 (inner ℂ v q.1)):=aJ5.inner tendsto_const_nhds;exact tendsto_nhds_unique aJ6 (aJ7.congr λn=>(heq n).symm)
def d5 (L:ℝ) (a:a6.a7->ℂ) (q r:Engel):ℂ:=((2*Real.pi)^4:ℝ)⁻¹•(L^4:ℝ)• ∫p:Engel,Complex.exp (Complex.I*((L*∑i:Fin 4,(q i-r i)*p i:ℝ):ℂ))*a (q,p)
def u0 (L:ℝ) (a:a6.a7->ℂ) (q r:Engel):ℂ:=((2*Real.pi)^4:ℝ)⁻¹•(L^4:ℝ)• ∫p:Engel,Complex.exp (Complex.I*((L*∑i:Fin 4,(r i-q i)*p i:ℝ):ℂ))*starRingEnd ℂ (a (q,p))
lemma Z6(L:ℝ)(a:a6.a7->ℂ)(q r:Engel):starRingEnd ℂ (u0 L a q r)=d5 L a q r:=by
 unfold u0 d5;rw[Complex.real_smul,Complex.real_smul,Complex.real_smul,Complex.real_smul,map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,<-integral_conj];congr 2;refine integral_congr_ae (ae_of_all _ λp=>?_);dsimp only;rw[map_mul,RingHomCompTriple.comp_apply,RingHom.id_apply];congr 1;rw[<-Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal];congr 1;have E6:-(L*∑i:Fin 4,(r i-q i)*p i)=L*∑i:Fin 4,(q i-r i)*p i:=by
  rw[<-mul_neg,<-Finset.sum_neg_distrib];congr 1;refine Finset.sum_congr rfl λi _=>by ring
 rw[<-E6];push_cast;ring
def s0 (L:ℝ) (a:a6.a7->ℂ) (qp:a6.a7):ℂ:=Complex.exp (Complex.I*((-(L*∑i:Fin 4,qp.1 i*qp.2 i):ℝ):ℂ))*starRingEnd ℂ (a qp)
lemma e7(L:ℝ){a:a6.a7->ℂ}(ha:ContDiff ℝ ∞ a):ContDiff ℝ ∞ (s0 L a):=by
 unfold s0;have G8:ContDiff ℝ ∞ (λqp:a6.a7=>
  Complex.exp (Complex.I*((-(L*∑i:Fin 4,qp.1 i*qp.2 i):ℝ):ℂ))):=by
  have hsum:ContDiff ℝ ∞ (λqp:a6.a7=>∑i:Fin 4,qp.1 i*qp.2 i):=ContDiff.sum λi _=>
    ((contDiff_apply ℝ ℝ i).comp contDiff_fst).mul ((contDiff_apply ℝ ℝ i).comp contDiff_snd)
  exact(contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hsum.const_smul L).neg)).cexp
 exact G8.mul (Complex.conjCLE.contDiff.comp ha)
lemma d8(L:ℝ){a:a6.a7->ℂ}(a9:HasCompactSupport a):HasCompactSupport (s0 L a):=by
 unfold s0;exact(a9.comp_left (map_zero (starRingEnd ℂ))).mul_left
def Q6 {L:ℝ} (hL:0<L):L2→L[ℝ] L2:=(((2*Real.pi)^2:ℝ)⁻¹*L^2:ℝ)•((c8.H0 hL).toContinuousLinearEquiv.toContinuousLinearMap.comp c8.c5.symm.toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ
lemma ka{L:ℝ}(hL:0<L)(v:L2):‖Q6 hL v‖=((2*Real.pi)^2:ℝ)⁻¹*L^2*‖v‖:=by
 unfold Q6;rw[smul_apply,norm_smul,Real.norm_of_nonneg (by positivity)];change _*‖c8.H0 hL (c8.c5.symm v)‖=_;rw[(c8.H0 hL).norm_map,c8.c5.symm.norm_map]
def c9 {L:ℝ} (hL:0<L) {a:a6.a7->ℂ} (ha:ContDiff ℝ ∞ a) (a9:HasCompactSupport a) (q:Engel):L2:=Q6 hL (a5.d7 (e7 L ha) (d8 L a9) q)
lemma u5{L:ℝ}(hL:0<L){a:a6.a7->ℂ} (ha:ContDiff ℝ ∞ a)(a9:HasCompactSupport a)(q:Engel):(c9 hL ha a9 q:Engel->ℂ)=ᵐ[volume] u0 L a q:=by
 let sl:L2:=a5.d7 (e7 L ha) (d8 L a9) q;have qA:(sl:Engel->ℂ)=ᵐ[volume] λp=>s0 L a (q,p):=(a5.q5 (e7 L ha) (d8 L a9) q).coeFn_toLp
 have aJ8:Integrable (sl:Engel->ℂ) volume:=by
  have hc:HasCompactSupport (λp=>s0 L a (q,p)):=by
   refine IsCompact.of_isClosed_subset ((d8 L a9).image continuous_snd) (isClosed_tsupport _) (closure_minimal (λp hp=>⟨(q,p),subset_closure hp,rfl⟩) ((d8 L a9).image continuous_snd).isClosed)
  have q7:Continuous (λp=>s0 L a (q,p)):=(e7 L ha).continuous.comp (continuous_const.prodMk continuous_id);exact(q7.integrable_of_hasCompactSupport hc).congr qA.symm
 have h1:=Lp.coeFn_smul (((2*Real.pi)^2:ℝ)⁻¹*L^2:ℝ) (c8.H0 hL (c8.c5.symm sl));have h2:=c8.nm hL (c8.c5.symm sl);have hq:=Measure.quasiMeasurePreserving_smul (volume:Measure Engel) hL.ne';have h3:=hq.ae (c8.jq sl aJ8);filter_upwards [h1,h2,h3]with r Z7 Z8 hr3;change((((2*Real.pi)^2:ℝ)⁻¹*L^2:ℝ)•c8.H0 hL (c8.c5.symm sl):L2) r=_;rw[Z7,Pi.smul_apply,Z8,c8.v2,hr3];have hint:(∫p:Engel,Complex.exp (Complex.I*((∑i:Fin 4,(L•r) i*p i:ℝ):ℂ))*sl p)=∫p:Engel,Complex.exp (Complex.I*((L*∑i:Fin 4,(r i-q i)*p i:ℝ):ℂ))*starRingEnd ℂ (a (q,p)):=by
  refine integral_congr_ae (qA.mono λp hp=>?_);have aR:sl p=s0 L a (q,p):=hp;dsimp only;rw[aR,s0,<-mul_assoc,<-Complex.exp_add];congr 2;have hsum:(∑i:Fin 4,(L•r) i*p i)+-(L*∑i:Fin 4,q i*p i)=L*∑i:Fin 4,(r i-q i)*p i:=by
   simp only[Pi.smul_apply,smul_eq_mul,Finset.mul_sum,<-Finset.sum_neg_distrib,<-Finset.sum_add_distrib];refine Finset.sum_congr rfl λi _=>by ring
  rw[<-mul_add,<-Complex.ofReal_add,hsum]
 rw[hint];unfold u0;rw[smul_smul,smul_smul,smul_smul];congr 1;have H1:(2*Real.pi:ℝ)≠0:=by positivity
 field_simp[H1]
lemma A1{L:ℝ}(hL:0<L){a:a6.a7->ℂ} (ha:ContDiff ℝ ∞ a)(a9:HasCompactSupport a):ContDiff ℝ ∞ (c9 hL ha a9):=(Q6 hL).contDiff.comp (a5.aB6 (e7 L ha) (d8 L a9))
lemma aK0{L:ℝ}(hL:0<L){a:a6.a7->ℂ} (ha:ContDiff ℝ ∞ a)(a9:HasCompactSupport a):tsupport (c9 hL ha a9)⊆Prod.fst '' tsupport a:=by
 refine closure_minimal ?_ (a9.image continuous_fst).isClosed;intro q hq
 by_contra hnot
 apply hq;change c9 hL ha a9 q=0;have w6:a5.d7 (e7 L ha) (d8 L a9) q=0:=by
  apply Lp.ext;filter_upwards [(a5.q5 (e7 L ha) (d8 L a9) q).coeFn_toLp,Lp.coeFn_zero ℂ 2 (volume:Measure Engel)]with p j3 k0;unfold a5.d7;rw[j3,k0,Pi.zero_apply,s0];have aK1:(q,p)∉tsupport a:=λh=>hnot ⟨(q,p),h,rfl⟩
  rw[image_eq_zero_of_notMem_tsupport aK1,map_zero,mul_zero]
 rw[c9,w6,map_zero]
lemma Q7{L:ℝ}(hL:0<L){a:a6.a7->ℂ} (ha:ContDiff ℝ ∞ a)(a9:HasCompactSupport a):HasCompactSupport (c9 hL ha a9):=(a9.image continuous_fst).of_isClosed_subset (isClosed_tsupport _) (aK0 hL ha a9)
def m4 {L:ℝ} (hL:0<L) {a:a6.a7->ℂ} (ha:ContDiff ℝ ∞ a) (a9:HasCompactSupport a):k2.y9:=((A1 hL ha a9).continuous.memLp_of_hasCompactSupport (Q7 hL ha a9)).toLp _
lemma K9{L:ℝ}(hL:0<L){a:a6.a7->ℂ} (ha:ContDiff ℝ ∞ a)(a9:HasCompactSupport a):(m4 hL ha a9:Engel->L2)=ᵐ[volume] c9 hL ha a9:=((A1 hL ha a9).continuous.memLp_of_hasCompactSupport (Q7 hL ha a9)).coeFn_toLp
def f9 {L:ℝ} (hL:0<L) {a:a6.a7->ℂ} (ha:ContDiff ℝ ∞ a) (a9:HasCompactSupport a):v5:=k2.op (m4 hL ha a9)
lemma Q8{L:ℝ}(hL:0<L){a:a6.a7->ℂ} (ha:ContDiff ℝ ∞ a)(a9:HasCompactSupport a)(u:L2):(f9 hL ha a9 u:Engel->ℂ)=ᵐ[volume] λq=>inner ℂ (c9 hL ha a9 q) u:=(k2.ms (K9 hL ha a9) (A1 hL ha a9) (Q7 hL ha a9) u).2.2
lemma D7{L:ℝ}(hL:0<L){a:a6.a7->ℂ} (ha:ContDiff ℝ ∞ a)(a9:HasCompactSupport a)(q:Engel)(u:L2):inner ℂ (c9 hL ha a9 q) u=∫r:Engel,d5 L a q r*u r:=by
 rw[MeasureTheory.L2.inner_def];refine integral_congr_ae ?_;filter_upwards [u5 hL ha a9 q]with r hr;rw[hr,RCLike.inner_apply',Z6]
lemma aK2{L:ℝ}(hL:0<L){a b:a6.a7->ℂ} (ha:ContDiff ℝ ∞ a)(a9:HasCompactSupport a) (hb:ContDiff ℝ ∞ b)(m5:HasCompactSupport b)(q:Engel):c9 hL (ha.add hb) (a9.add m5) q=c9 hL ha a9 q+c9 hL hb m5 q:=by
 apply Lp.ext;filter_upwards [u5 hL (ha.add hb) (a9.add m5) q,Lp.coeFn_add (c9 hL ha a9 q) (c9 hL hb m5 q),u5 hL ha a9 q,u5 hL hb m5 q]with r h1 h2 h3 h4;rw[h1,h2,Pi.add_apply,h3,h4];unfold u0;rw[<-smul_add,<-smul_add];congr 2;have hint (g:a6.a7->ℂ) (hg:ContDiff ℝ ∞ g) (l4:HasCompactSupport g):Integrable (λp:Engel=>Complex.exp (Complex.I*((L*∑i:Fin 4,(r i-q i)*p i:ℝ):ℂ))*starRingEnd ℂ (g (q,p))) volume:=by
  have hcomp:HasCompactSupport (λp:Engel=>starRingEnd ℂ (g (q,p))):=by
   refine IsCompact.of_isClosed_subset (l4.image continuous_snd) (isClosed_tsupport _) (closure_minimal (λp hp=>⟨(q,p),subset_closure λhz=>hp (by simp[hz]),rfl⟩) (l4.image continuous_snd).isClosed)
  have q7:Continuous (λp:Engel=>
   Complex.exp (Complex.I*((L*∑i:Fin 4,(r i-q i)*p i:ℝ):ℂ))*
   starRingEnd ℂ (g (q,p))):=
   (by fun_prop:Continuous λp:Engel=>
    Complex.exp (Complex.I*((L*∑i:Fin 4,(r i-q i)*p i:ℝ):ℂ))).mul
    (continuous_star.comp (hg.continuous.comp (continuous_const.prodMk continuous_id)))
  exact q7.integrable_of_hasCompactSupport hcomp.mul_left
 rw[<-integral_add (hint a ha a9) (hint b hb m5)];refine integral_congr_ae (ae_of_all _ λp=>?_);dsimp only[Pi.add_apply];rw[map_add,mul_add]
lemma qB{L:ℝ}(hL:0<L)(c:ℂ){a:a6.a7->ℂ} (ha:ContDiff ℝ ∞ a)(a9:HasCompactSupport a) (hb:ContDiff ℝ ∞ (λqp=>c*a qp))(m5:HasCompactSupport (λqp=>c*a qp)) (q:Engel):c9 hL hb m5 q=(starRingEnd ℂ c)•c9 hL ha a9 q:=by
 apply Lp.ext;filter_upwards [u5 hL hb m5 q,Lp.coeFn_smul (starRingEnd ℂ c) (c9 hL ha a9 q),u5 hL ha a9 q]with r h1 h2 h3;rw[h1,h2,Pi.smul_apply,h3];unfold u0;rw[smul_eq_mul,Complex.real_smul,Complex.real_smul,Complex.real_smul,Complex.real_smul,mul_left_comm (starRingEnd ℂ c),mul_left_comm (starRingEnd ℂ c),<-integral_const_mul (starRingEnd ℂ c)];congr 2;refine integral_congr_ae (ae_of_all _ λp=>?_);dsimp only;rw[map_mul];ring
def dQ (i:Fin 4) (a:a6.a7->ℂ) (qp:a6.a7):ℂ:=fderiv ℝ a qp (Pi.single i 1,0)
lemma Q9(i:Fin 4){a:a6.a7->ℂ}(ha:ContDiff ℝ ∞ a):ContDiff ℝ ∞ (dQ i a):=(ha.fderiv_right (by simp)).clm_apply contDiff_const
lemma ca(i:Fin 4)(a:a6.a7->ℂ):tsupport (dQ i a)⊆tsupport a:=by
 refine closure_minimal ?_ (isClosed_tsupport a);intro x hx
 by_contra hn
 exact hx (by simp[dQ,fderiv_of_notMem_tsupport ℝ hn])
lemma cb(i:Fin 4){a:a6.a7->ℂ}(a9:HasCompactSupport a):HasCompactSupport (dQ i a):=a9.of_isClosed_subset (isClosed_tsupport _) (ca i a)
def bB (L:ℝ) (i:Fin 4) (a:a6.a7->ℂ) (qp:a6.a7):ℂ:=Complex.I*(L:ℂ)*(qp.2 i:ℂ)*a qp+dQ i a qp
lemma M3(L:ℝ)(i:Fin 4){a:a6.a7->ℂ}(ha:ContDiff ℝ ∞ a):ContDiff ℝ ∞ (bB L i a):=((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ i).comp contDiff_snd))).mul ha).add (Q9 i ha)
lemma M4(L:ℝ)(i:Fin 4){a:a6.a7->ℂ}(a9:HasCompactSupport a):HasCompactSupport (bB L i a):=a9.mul_left.add (cb i a9)
lemma cd{L:ℝ}(hL:0<L)(i:Fin 4){a:a6.a7->ℂ} (ha:ContDiff ℝ ∞ a)(a9:HasCompactSupport a)(q:Engel):fderiv ℝ (c9 hL ha a9) q (Pi.single i 1)=c9 hL (M3 L i ha) (M4 L i a9) q:=by
 have hd:HasFDerivAt (c9 hL ha a9) ((Q6 hL).comp (a5.U8 ℂ (a5.d7 (a5.C6 (e7 L ha)) (a5.F1 (d8 L a9)) q))) q:=(Q6 hL).hasFDerivAt.comp q (a5.eA (e7 L ha) (d8 L a9) q);rw[hd.fderiv];change Q6 hL (a5.U8 ℂ (a5.d7 (a5.C6 (e7 L ha)) (a5.F1 (d8 L a9)) q) (Pi.single i 1))=_;unfold c9;congr 1;apply Lp.ext;have h1:=a5.aA9 ℂ (a5.d7 (a5.C6 (e7 L ha)) (a5.F1 (d8 L a9)) q) (Pi.single i 1);have h2:=(a5.q5 (a5.C6 (e7 L ha)) (a5.F1 (d8 L a9)) q).coeFn_toLp;have h3:=(a5.q5 (e7 L (M3 L i ha)) (d8 L (M4 L i a9)) q).coeFn_toLp;filter_upwards [h1,h2,h3]with p j3 k0 m7;rw[j3];unfold a5.d7;rw[k0,m7];change fderiv ℝ (s0 L a) (q,p) (Pi.single i 1,0)=s0 L (bB L i a) (q,p);have qC:ContDiff ℝ ∞ (λqp:a6.a7=>
  Complex.exp (Complex.I*((-(L*∑l:Fin 4,qp.1 l*qp.2 l):ℝ):ℂ))):=by
  have hsum:ContDiff ℝ ∞ (λqp:a6.a7=>∑l:Fin 4,qp.1 l*qp.2 l):=ContDiff.sum λl _=>
    ((contDiff_apply ℝ ℝ l).comp contDiff_fst).mul ((contDiff_apply ℝ ℝ l).comp contDiff_snd)
  exact(contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hsum.const_smul L).neg)).cexp
 have aK3:ContDiff ℝ ∞ (λqp:a6.a7=>starRingEnd ℂ (a qp)):=Complex.conjCLE.contDiff.comp ha;have aK4:HasFDerivAt (s0 L a) (Complex.exp (Complex.I*((-(L*∑l:Fin 4,q l*p l):ℝ):ℂ))•fderiv ℝ (λqp=>starRingEnd ℂ (a qp)) (q,p)+starRingEnd ℂ (a (q,p))•fderiv ℝ (λqp=>Complex.exp (Complex.I*((-(L*∑l:Fin 4,qp.1 l*qp.2 l):ℝ):ℂ))) (q,p)) (q,p):=(qC.differentiable (by simp) (q,p)).hasFDerivAt.mul (aK3.differentiable (by simp) (q,p)).hasFDerivAt;rw[aK4.fderiv];simp only[add_apply,smul_apply,smul_eq_mul];have aK5:fderiv ℝ (λqp=>starRingEnd ℂ (a qp)) (q,p) (Pi.single i 1,0)=starRingEnd ℂ (dQ i a (q,p)):=by
  have B9:=Complex.conjCLE.hasFDerivAt.comp (q,p) (ha.differentiable (by simp) (q,p)).hasFDerivAt;rw[show(λqp=>starRingEnd ℂ (a qp))= ⇑Complex.conjCLE∘ a from rfl,B9.fderiv];rfl
 have aK6:fderiv ℝ (λqp:a6.a7=>
  Complex.exp (Complex.I*((-(L*∑l:Fin 4,qp.1 l*qp.2 l):ℝ):ℂ))) (q,p) (Pi.single i 1,0)=
  (-Complex.I*(L:ℂ)*(p i:ℂ))*Complex.exp (Complex.I*((-(L*∑l:Fin 4,q l*p l):ℝ):ℂ)):=by
  let g1 (q':Engel):ℂ:=Complex.exp (Complex.I*((-(L*∑l:Fin 4,q' l*p l):ℝ):ℂ))
  have hcomp:HasFDerivAt g1 ((fderiv ℝ (λqp:a6.a7=>
    Complex.exp (Complex.I*((-(L*∑l:Fin 4,qp.1 l*qp.2 l):ℝ):ℂ))) (q,p)).comp
    (ContinuousLinearMap.inl ℝ Engel Engel)) q:=by
   have h0:=HasFDerivAt.comp (f:=λe:Engel=>(e,p)) q (qC.differentiable (by simp) (q,p)).hasFDerivAt (hasFDerivAt_prodMk_left q p);exact h0
  have aK7:HasFDerivAt g1 (ContinuousLinearMap.smulRight (L•k9.z8 p) (Complex.I*g1 q)) q:=by
   have heq:g1=λq'=>k9.n9 (L•q') p:=by
    funext q';unfold g1 k9.n9;congr 3;simp only[Pi.smul_apply,smul_eq_mul,Finset.mul_sum];congr 1;refine Finset.sum_congr rfl λl _=>by ring
   rw[heq];have B9:=(k9.pT (L•q) p).comp q ((hasFDerivAt_id q).const_smul L);refine B9.congr_fderiv (ContinuousLinearMap.ext λv=>?_);change k9.z8 p (L•v)•(Complex.I*k9.n9 (L•q) p)=(L•k9.z8 p v)•(Complex.I*k9.n9 (L•q) p);rw[map_smul]
  have aK8:=hcomp.unique aK7;have qD:=DFunLike.congr_fun aK8 (Pi.single i 1);simp only[ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,ContinuousLinearMap.smulRight_apply,smul_apply,k9.z8,LinearMap.coe_toContinuousLinearMap',LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,smul_eq_mul,Complex.real_smul,g1]at qD;rw[qD];push_cast;ring
 rw[aK5,aK6,s0];dsimp only[bB];rw[map_add,map_mul,map_mul,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.conj_ofReal];ring
lemma kb{f:Engel->L2}(hf:ContDiff ℝ ∞ f)(u:L2)(q v:Engel):fderiv ℝ (λy=>inner ℂ (f y) u) q v=inner ℂ (fderiv ℝ f q v) u:=by
 let Φ:L2→L[ℝ] ℂ:=LinearMap.mkContinuous
  {toFun:=λw=>inner ℂ w u
   map_add':=λw1 w2=>inner_add_left w1 w2 u
   map_smul':=λr w=>by
    change inner ℂ (r•w) u=r•inner ℂ w u;rw[<-algebraMap_smul ℂ r w,inner_smul_left];change starRingEnd ℂ (r:ℂ)*inner ℂ w u=r•inner ℂ w u;rw[Complex.conj_ofReal,Complex.real_smul]}
  ‖u‖ (λw=>by simpa[mul_comm]using norm_inner_le_norm w u)
 have hd:HasFDerivAt (λy=>inner ℂ (f y) u) (Φ.comp (fderiv ℝ f q)) q:=Φ.hasFDerivAt.comp q (hf.differentiable (by simp) q).hasFDerivAt;rw[hd.fderiv]
 rfl
def D8 (L:ℝ) (a:a6.a7->ℂ) (qp:a6.a7):ℂ:=Complex.I*(L:ℂ)*(qp.2 0:ℂ)*a qp+dQ 0 a qp
def s6 (L:ℝ) (a:a6.a7->ℂ) (qp:a6.a7):ℂ:=Complex.I*(L:ℂ)*(a6.b9 (qp.2 1) (qp.2 2) (qp.2 3) (qp.1 0):ℂ)*a qp+(dQ 1 a qp+(qp.1 0:ℂ)*dQ 2 a qp+((qp.1 0^2/2:ℝ):ℂ)*dQ 3 a qp)
def V6 (L:ℝ) (a:a6.a7->ℂ) (qp:a6.a7):ℂ:=-(D8 L (D8 L a) qp+s6 L (s6 L a) qp)
lemma V7(L:ℝ){a:a6.a7->ℂ}(ha:ContDiff ℝ ∞ a):ContDiff ℝ ∞ (D8 L a):=M3 L 0 ha
lemma V8(L:ℝ){a:a6.a7->ℂ}(a9:HasCompactSupport a):HasCompactSupport (D8 L a):=M4 L 0 a9
lemma V9(L:ℝ){a:a6.a7->ℂ}(ha:ContDiff ℝ ∞ a):ContDiff ℝ ∞ (s6 L a):=by
 have kR:ContDiff ℝ ∞ (λqp:a6.a7=>
  (a6.b9 (qp.2 1) (qp.2 2) (qp.2 3) (qp.1 0):ℂ)):=
  Complex.ofRealCLM.contDiff.comp V3
 have J6:ContDiff ℝ ∞ (λqp:a6.a7=>(qp.1 0:ℂ)):=Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ 0).comp contDiff_fst);have eU:ContDiff ℝ ∞ (λqp:a6.a7=>((qp.1 0^2/2:ℝ):ℂ)):=Complex.ofRealCLM.contDiff.comp kW;exact((contDiff_const.mul kR).mul ha).add (((Q9 1 ha).add (J6.mul (Q9 2 ha))).add (eU.mul (Q9 3 ha)))
lemma W0(L:ℝ){a:a6.a7->ℂ}(a9:HasCompactSupport a):HasCompactSupport (s6 L a):=a9.mul_left.add (((cb 1 a9).add (cb 2 a9).mul_left).add (cb 3 a9).mul_left)
lemma bC(L:ℝ){a:a6.a7->ℂ}(ha:ContDiff ℝ ∞ a):ContDiff ℝ ∞ (V6 L a):=((V7 L (V7 L ha)).add (V9 L (V9 L ha))).neg
lemma bD(L:ℝ){a:a6.a7->ℂ}(a9:HasCompactSupport a):HasCompactSupport (V6 L a):=((V8 L (V8 L a9)).add (W0 L (W0 L a9))).neg
lemma qE{L:ℝ}(hL:0<L){a:a6.a7->ℂ} (ha:ContDiff ℝ ∞ a)(a9:HasCompactSupport a)(u:L2)(q:Engel):horizontalX (λy=>inner ℂ (c9 hL ha a9 y) u) q=inner ℂ (c9 hL (V7 L ha) (V8 L a9) q) u:=by
 unfold horizontalX;rw[kb (A1 hL ha a9) u q (Pi.single 0 1),cd hL 0 ha a9 q]
 rfl
lemma qF{L:ℝ}(hL:0<L){a:a6.a7->ℂ} (ha:ContDiff ℝ ∞ a)(a9:HasCompactSupport a)(u:L2)(q:Engel):horizontalY (λy=>inner ℂ (c9 hL ha a9 y) u) q=inner ℂ (c9 hL (V9 L ha) (W0 L a9) q) u:=by
 unfold horizontalY;rw[kb (A1 hL ha a9) u q _,map_add,map_add,map_smul,map_smul,cd hL 1 ha a9 q,cd hL 2 ha a9 q,cd hL 3 ha a9 q];rw[inner_add_left,inner_add_left,<-algebraMap_smul ℂ (q 0),<-algebraMap_smul ℂ (q 0^2/2),inner_smul_left,inner_smul_left];change inner ℂ _ u+starRingEnd ℂ (q 0:ℂ)*inner ℂ _ u+starRingEnd ℂ ((q 0^2/2:ℝ):ℂ)*inner ℂ _ u=_;rw[Complex.conj_ofReal,Complex.conj_ofReal];rw[D7,D7,D7,D7];rw[<-integral_const_mul,<-integral_const_mul];have hint (g:a6.a7->ℂ) (hg:ContDiff ℝ ∞ g) (l4:HasCompactSupport g):Integrable (λr:Engel=>d5 L g q r*u r) volume:=by
  have hi:=MeasureTheory.L2.integrable_inner (𝕜:=ℂ) (c9 hL hg l4 q) u;refine hi.congr ?_;filter_upwards [u5 hL hg l4 q]with r hr;rw[hr,RCLike.inner_apply',Z6]
 have z7:=hint _ (M3 L 1 ha) (M4 L 1 a9);have x6:=(hint _ (M3 L 2 ha) (M4 L 2 a9)).const_mul (q 0:ℂ);have U4:=(hint _ (M3 L 3 ha) (M4 L 3 a9)).const_mul ((q 0^2/2:ℝ):ℂ);rw[<-integral_add z7 x6,<-integral_add (z7.fun_add x6) U4];refine integral_congr_ae (ae_of_all _ λr=>?_);dsimp only;rw[<-mul_assoc,<-mul_assoc,<-add_mul,<-add_mul];congr 1;unfold d5;rw[Complex.real_smul,Complex.real_smul,Complex.real_smul,Complex.real_smul,Complex.real_smul,Complex.real_smul,Complex.real_smul,Complex.real_smul];have l8 (g:a6.a7->ℂ) (hg:ContDiff ℝ ∞ g) (l4:HasCompactSupport g):Integrable (λp:Engel=>Complex.exp (Complex.I*((L*∑i:Fin 4,(q i-r i)*p i:ℝ):ℂ))*g (q,p)) volume:=by
  have hcomp:HasCompactSupport (λp:Engel=>g (q,p)):=by
   refine IsCompact.of_isClosed_subset (l4.image continuous_snd) (isClosed_tsupport _) (closure_minimal (λp hp=>⟨(q,p),subset_closure hp,rfl⟩) (l4.image continuous_snd).isClosed)
  exact((by fun_prop:Continuous λp:Engel=>
   Complex.exp (Complex.I*((L*∑i:Fin 4,(q i-r i)*p i:ℝ):ℂ))).mul
   (hg.continuous.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
   hcomp.mul_left
 have j3:=l8 _ (M3 L 1 ha) (M4 L 1 a9);have k0:=l8 _ (M3 L 2 ha) (M4 L 2 a9);have m7:=l8 _ (M3 L 3 ha) (M4 L 3 a9);have w3:∀(c1 c2:ℂ) (I1 I2 I3:ℂ),c1*(c2*I1)+(q 0:ℂ)*(c1*(c2*I2))+((q 0^2/2:ℝ):ℂ)*(c1*(c2*I3))=c1*(c2*(I1+(q 0:ℂ)*I2+((q 0^2/2:ℝ):ℂ)*I3)):=λ_ _ _ _ _=>by ring
 rw[w3,<-integral_const_mul,<-integral_const_mul,<-integral_add j3 (k0.const_mul _),<-integral_add (j3.fun_add (k0.const_mul _)) (m7.const_mul _)];congr 2;refine integral_congr_ae (ae_of_all _ λp=>?_);dsimp only[s6,bB,a6.b9];push_cast;ring
lemma aK9{L:ℝ}(hL:0<L){a:a6.a7->ℂ} (ha:ContDiff ℝ ∞ a)(a9:HasCompactSupport a)(u:L2)(q:Engel):s3 (λy=>inner ℂ (c9 hL ha a9 y) u) q=inner ℂ (c9 hL (bC L ha) (bD L a9) q) u:=by
 unfold s3;have hx:horizontalX (λy=>inner ℂ (c9 hL ha a9 y) u)=λy=>inner ℂ (c9 hL (V7 L ha) (V8 L a9) y) u:=funext λy=>qE hL ha a9 u y
 have hy:horizontalY (λy=>inner ℂ (c9 hL ha a9 y) u)=λy=>inner ℂ (c9 hL (V9 L ha) (W0 L a9) y) u:=funext λy=>qF hL ha a9 u y
 rw[hx,hy,qE,qF,<-inner_add_left,<-inner_neg_left];congr 1;rw[<-aK2];have heq:c9 hL (bC L ha) (bD L a9) q=(starRingEnd ℂ (-1:ℂ))•c9 hL ((V7 L (V7 L ha)).add (V9 L (V9 L ha))) ((V8 L (V8 L a9)).add (W0 L (W0 L a9))) q:=by
  have q9:V6 L a=λqp=>(-1:ℂ)*(D8 L (D8 L a) qp+s6 L (s6 L a) qp):=by
   funext qp;simp[V6]
  have qG:ContDiff ℝ ∞ (λqp=>(-1:ℂ)*(D8 L (D8 L a) qp+s6 L (s6 L a) qp)):=q9▸bC L ha;have hc':HasCompactSupport (λqp=>(-1:ℂ)*(D8 L (D8 L a) qp+s6 L (s6 L a) qp)):=q9▸bD L a9;have hcm:=qB hL (-1:ℂ) ((V7 L (V7 L ha)).add (V9 L (V9 L ha))) ((V8 L (V8 L a9)).add (W0 L (W0 L a9))) qG hc' q;rw[<-hcm];apply Lp.ext;filter_upwards [u5 hL (bC L ha) (bD L a9) q,u5 hL qG hc' q]with r Z7 Z8;rw[Z7,Z8,q9]
 rw[heq];simp
def F6 (a:a6.a7->ℂ) (qp:a6.a7):ℂ:=-(dQ 0 (dQ 0 a) qp+(dQ 1 (λz=>dQ 1 a z+(z.1 0:ℂ)*dQ 2 a z+((z.1 0^2/2:ℝ):ℂ)*dQ 3 a z) qp+(qp.1 0:ℂ)*dQ 2 (λz=>dQ 1 a z+(z.1 0:ℂ)*dQ 2 a z+((z.1 0^2/2:ℝ):ℂ)*dQ 3 a z) qp+((qp.1 0^2/2:ℝ):ℂ)*dQ 3 (λz=>dQ 1 a z+(z.1 0:ℂ)*dQ 2 a z+((z.1 0^2/2:ℝ):ℂ)*dQ 3 a z) qp))
lemma aL1(L:ℝ){a:a6.a7->ℂ}(ha:ContDiff ℝ ∞ a) (qp:a6.a7):V6 L a qp=((L^2*a6.j0 qp:ℝ):ℂ)*a qp-2*Complex.I*(L:ℂ)*((qp.2 0:ℂ)*dQ 0 a qp+(a6.b9 (qp.2 1) (qp.2 2) (qp.2 3) (qp.1 0):ℂ)*(dQ 1 a qp+(qp.1 0:ℂ)*dQ 2 a qp+((qp.1 0^2/2:ℝ):ℂ)*dQ 3 a qp))+
  F6 a qp:=by
 have eV:∀(i:Fin 4) {f g:a6.a7->ℂ},ContDiff ℝ ∞ f->ContDiff ℝ ∞ g→∀z,dQ i (λw=>f w*g w) z=dQ i f z*g z+f z*dQ i g z:=by
  intro i f g hf hg z;have hm:HasFDerivAt (λw=>f w*g w) (f z•fderiv ℝ g z+g z•fderiv ℝ f z) z:=(hf.differentiable (by simp) z).hasFDerivAt.mul (hg.differentiable (by simp) z).hasFDerivAt;change fderiv ℝ (λw=>f w*g w) z (Pi.single i 1,0)=_;rw[hm.fderiv];simp only[add_apply,smul_apply,smul_eq_mul,dQ];ring
 have qH:∀(i:Fin 4) {f g:a6.a7->ℂ},ContDiff ℝ ∞ f->ContDiff ℝ ∞ g→∀z,dQ i (λw=>f w+g w) z=dQ i f z+dQ i g z:=by
  intro i f g hf hg z;have hm:HasFDerivAt (λw=>f w+g w) (fderiv ℝ f z+fderiv ℝ g z) z:=(hf.differentiable (by simp) z).hasFDerivAt.add (hg.differentiable (by simp) z).hasFDerivAt;change fderiv ℝ (λw=>f w+g w) z (Pi.single i 1,0)=_;rw[hm.fderiv];rfl
 have aL2:dQ 0 (λz:a6.a7=>(z.2 0:ℂ)) qp=0:=by
  have hd:HasFDerivAt (λz:a6.a7=>(z.2 0:ℂ)) (Complex.ofRealCLM.comp ((ContinuousLinearMap.proj (R:=ℝ) (φ:=λ_:Fin 4=>ℝ) (0:Fin 4)).comp (ContinuousLinearMap.snd ℝ Engel Engel))) qp:=Complex.ofRealCLM.hasFDerivAt.comp qp ((ContinuousLinearMap.proj (R:=ℝ) (φ:=λ_:Fin 4=>ℝ) (0:Fin 4)).hasFDerivAt.comp qp (ContinuousLinearMap.snd ℝ Engel Engel).hasFDerivAt);rw[dQ,hd.fderiv];simp
 have aL3 (i:Fin 4) (hi:i≠0):dQ i (λz:a6.a7=>
   (a6.b9 (z.2 1) (z.2 2) (z.2 3) (z.1 0):ℂ)) qp=0:=by
  let e_i:Engel:=Pi.single i 1
  have kc:(λt:ℝ=>(a6.b9 (qp.2 1) (qp.2 2) (qp.2 3) ((qp.1+t•e_i) 0):ℂ))=λ_=>(a6.b9 (qp.2 1) (qp.2 2) (qp.2 3) (qp.1 0):ℂ):=by
   funext t;simp[e_i,Pi.single_eq_of_ne hi.symm]
  have p5:ContDiff ℝ ∞ (λz:a6.a7=>
   (a6.b9 (z.2 1) (z.2 2) (z.2 3) (z.1 0):ℂ)):=
   Complex.ofRealCLM.contDiff.comp V3
  have Z0:HasDerivAt (λt:ℝ=>(qp.1+t•e_i,qp.2)) (e_i,0) 0:=by
   simpa using(((hasDerivAt_id (0:ℝ)).smul_const e_i).const_add qp.1).prodMk (hasDerivAt_const 0 qp.2)
  have h1:HasDerivAt (λt:ℝ=>(a6.b9 (qp.2 1) (qp.2 2) (qp.2 3) ((qp.1+t•e_i) 0):ℂ)) (fderiv ℝ (λz:a6.a7=>
    (a6.b9 (z.2 1) (z.2 2) (z.2 3) (z.1 0):ℂ)) qp (e_i,0)) 0:=by
   have h0:(qp.1+(0:ℝ)•e_i,qp.2)=qp:=by simp
   have s7:=(p5.differentiable (by simp) qp).hasFDerivAt;rw[<-h0]at s7;have hc:=s7.comp_hasDerivAt (0:ℝ) Z0;rw[h0]at hc;exact hc.congr_of_eventuallyEq (Eventually.of_forall λ_=>rfl)
  have h2:HasDerivAt (λt:ℝ=>(a6.b9 (qp.2 1) (qp.2 2) (qp.2 3) ((qp.1+t•e_i) 0):ℂ)) 0 0:=by
   rw[kc];exact hasDerivAt_const 0 _
  exact h1.unique h2
 have qI:ContDiff ℝ ∞ (λz:a6.a7=>
  (a6.b9 (z.2 1) (z.2 2) (z.2 3) (z.1 0):ℂ)):=
  Complex.ofRealCLM.contDiff.comp V3
 have aL4:ContDiff ℝ ∞ (λz:a6.a7=>
  dQ 1 a z+(z.1 0:ℂ)*dQ 2 a z+((z.1 0^2/2:ℝ):ℂ)*dQ 3 a z):=
  ((Q9 1 ha).add ((Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ 0).comp contDiff_fst)).mul (Q9 2 ha))).add ((Complex.ofRealCLM.contDiff.comp kW).mul (Q9 3 ha))
 have hX2:D8 L (D8 L a) qp=-(L:ℂ)^2*(qp.2 0:ℂ)^2*a qp+2*Complex.I*(L:ℂ)*(qp.2 0:ℂ)*dQ 0 a qp+dQ 0 (dQ 0 a) qp:=by
  have qJ:ContDiff ℝ ∞ (λz:a6.a7=>(z.2 0:ℂ)):=Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ 0).comp contDiff_snd);have qK:ContDiff ℝ ∞ (λz:a6.a7=>Complex.I*(L:ℂ)*(z.2 0:ℂ)):=contDiff_const.mul qJ;unfold D8;rw[qH 0 (qK.mul ha) (Q9 0 ha) qp,eV 0 qK ha qp,eV 0 (f:=λ_=>Complex.I*(L:ℂ)) contDiff_const qJ qp,aL2];have z5:dQ 0 (λ_:a6.a7=>Complex.I*(L:ℂ)) qp=0:=by
   simp[dQ]
  rw[z5];linear_combination (L:ℂ)^2*(qp.2 0:ℂ)^2*a qp*Complex.I_sq
 have kd (i:Fin 4) (hi:i≠0):dQ i (s6 L a) qp=Complex.I*(L:ℂ)*(a6.b9 (qp.2 1) (qp.2 2) (qp.2 3) (qp.1 0):ℂ)*dQ i a qp+dQ i (λz=>dQ 1 a z+(z.1 0:ℂ)*dQ 2 a z+((z.1 0^2/2:ℝ):ℂ)*dQ 3 a z) qp:=by
  have qL:ContDiff ℝ ∞ (λz:a6.a7=>
   Complex.I*(L:ℂ)*(a6.b9 (z.2 1) (z.2 2) (z.2 3) (z.1 0):ℂ)):=
   contDiff_const.mul qI
  unfold s6;rw[qH i (qL.mul ha) aL4 qp,eV i qL ha qp,eV i (f:=λ_=>Complex.I*(L:ℂ)) contDiff_const qI qp,aL3 i hi];have z5:dQ i (λ_:a6.a7=>Complex.I*(L:ℂ)) qp=0:=by simp[dQ]
  rw[z5];ring
 have hY2:s6 L (s6 L a) qp=-(L:ℂ)^2*(a6.b9 (qp.2 1) (qp.2 2) (qp.2 3) (qp.1 0):ℂ)^2*a qp+2*Complex.I*(L:ℂ)*(a6.b9 (qp.2 1) (qp.2 2) (qp.2 3) (qp.1 0):ℂ)*(dQ 1 a qp+(qp.1 0:ℂ)*dQ 2 a qp+((qp.1 0^2/2:ℝ):ℂ)*dQ 3 a qp)+(dQ 1 (λz=>dQ 1 a z+(z.1 0:ℂ)*dQ 2 a z+((z.1 0^2/2:ℝ):ℂ)*dQ 3 a z) qp+(qp.1 0:ℂ)*dQ 2 (λz=>dQ 1 a z+(z.1 0:ℂ)*dQ 2 a z+((z.1 0^2/2:ℝ):ℂ)*dQ 3 a z) qp+((qp.1 0^2/2:ℝ):ℂ)*dQ 3 (λz=>dQ 1 a z+(z.1 0:ℂ)*dQ 2 a z+((z.1 0^2/2:ℝ):ℂ)*dQ 3 a z) qp):=by
  have hs:s6 L (s6 L a) qp=Complex.I*(L:ℂ)*(a6.b9 (qp.2 1) (qp.2 2) (qp.2 3) (qp.1 0):ℂ)*s6 L a qp+(dQ 1 (s6 L a) qp+(qp.1 0:ℂ)*dQ 2 (s6 L a) qp+((qp.1 0^2/2:ℝ):ℂ)*dQ 3 (s6 L a) qp):=rfl;rw[hs,kd 1 (by decide),kd 2 (by decide),kd 3 (by decide)];dsimp only[s6];linear_combination (L:ℂ)^2*(a6.b9 (qp.2 1) (qp.2 2) (qp.2 3) (qp.1 0):ℂ)^2*a qp*Complex.I_sq
 unfold V6 F6 a6.j0;rw[hX2,hY2];push_cast;ring
def B2 (L:ℝ) (a:a6.a7->ℂ) (q r:Engel):ℂ:=((2*Real.pi)^4:ℝ)⁻¹•(L^4:ℝ)• ∫p:Engel,Complex.exp (Complex.I*((L*∑i:Fin 4,(r i-q i)*p i:ℝ):ℂ))*(((L^2*a6.j0 (r,p):ℝ):ℂ)*starRingEnd ℂ (a (q,p)))
lemma qM(L:ℝ){a:a6.a7->ℂ} (ha:ContDiff ℝ ∞ a)(a9:HasCompactSupport a)(q:Engel):ContDiff ℝ ∞ (u0 L a q)∧ ∀(i:Fin 4) (r:Engel),a5.a8 i (u0 L a q) r=((2*Real.pi)^4:ℝ)⁻¹•(L^4:ℝ)• ∫p:Engel,Complex.exp (Complex.I*((L*∑l:Fin 4,(r l-q l)*p l:ℝ):ℂ))*(Complex.I*(L:ℂ)*(p i:ℂ)*starRingEnd ℂ (a (q,p))):=by
 let ψ:Engel->ℂ:=λp=>s0 L a (q,p)
 have K7:ContDiff ℝ ∞ ψ:=(e7 L ha).comp (contDiff_const.prodMk contDiff_id);have F5:HasCompactSupport ψ:=by
  refine IsCompact.of_isClosed_subset ((d8 L a9).image continuous_snd) (isClosed_tsupport _) (closure_minimal (λp hp=>⟨(q,p),subset_closure hp,rfl⟩) ((d8 L a9).image continuous_snd).isClosed)
 let F:Engel->ℂ:=λx=>
  ((2*Real.pi)^2:ℝ)⁻¹• ∫p:Engel,Complex.exp (Complex.I*((∑l:Fin 4,x l*p l:ℝ):ℂ))*ψ p
 obtain⟨qN,hFd⟩:=kS K7 F5;have heq:u0 L a q=λr=>(((2*Real.pi)^2:ℝ)⁻¹*L^4:ℝ)•F (L•r):=by
  funext r;unfold u0 F;rw[smul_smul,smul_smul];have ke:((2*Real.pi)^4:ℝ)⁻¹*L^4=((2*Real.pi)^2:ℝ)⁻¹*L^4*((2*Real.pi)^2:ℝ)⁻¹:=by
   have H1:(2*Real.pi:ℝ)≠0:=by positivity
   field_simp[H1]
  rw[ke];congr 1;refine integral_congr_ae (ae_of_all _ λp=>?_);dsimp only[ψ,s0];rw[<-mul_assoc,<-Complex.exp_add];congr 2;have hsum:(∑l:Fin 4,(L•r) l*p l)+-(L*∑l:Fin 4,q l*p l)=L*∑l:Fin 4,(r l-q l)*p l:=by
   simp only[Pi.smul_apply,smul_eq_mul,Finset.mul_sum,<-Finset.sum_neg_distrib,<-Finset.sum_add_distrib];refine Finset.sum_congr rfl λl _=>by ring
  rw[<-mul_add,<-Complex.ofReal_add,hsum]
 refine⟨by rw[heq];exact(qN.comp (contDiff_id.const_smul L)).const_smul _,λi r=>?_⟩;have hd:HasFDerivAt (u0 L a q) ((((2*Real.pi)^2:ℝ)⁻¹*L^4:ℝ)•((fderiv ℝ F (L•r)).comp (L•ContinuousLinearMap.id ℝ Engel))) r:=by
  rw[heq];have hcomp:HasFDerivAt (λr'=>F (L•r')) ((fderiv ℝ F (L•r)).comp (L•ContinuousLinearMap.id ℝ Engel)) r:=((qN.differentiable (by simp) (L•r)).hasFDerivAt).comp r ((hasFDerivAt_id r).const_smul L);exact hcomp.const_smul (((2*Real.pi)^2:ℝ)⁻¹*L^4:ℝ)
 rw[a5.a8,hd.fderiv];simp only[smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_smul];change(((2*Real.pi)^2:ℝ)⁻¹*L^4:ℝ)•(L•a5.a8 i F (L•r))=_;rw[hFd i (L•r),smul_smul,smul_smul,smul_smul,Complex.real_smul,Complex.real_smul];have ke:(((((2*Real.pi)^2:ℝ)⁻¹*L^4*L*((2*Real.pi)^2:ℝ)⁻¹:ℝ)):ℂ)=((((2*Real.pi)^4:ℝ)⁻¹*L^4:ℝ):ℂ)*(L:ℂ):=by
  have H1:(2*Real.pi:ℝ)≠0:=by positivity
  push_cast;field_simp[H1]
 rw[ke,mul_assoc,<-integral_const_mul];congr 1;refine integral_congr_ae (ae_of_all _ λp=>?_);dsimp only[ψ,s0];have hsum:(∑l:Fin 4,(L•r) l*p l)+-(L*∑l:Fin 4,q l*p l)=L*∑l:Fin 4,(r l-q l)*p l:=by
  simp only[Pi.smul_apply,smul_eq_mul,Finset.mul_sum,<-Finset.sum_neg_distrib,<-Finset.sum_add_distrib];refine Finset.sum_congr rfl λl _=>by ring
 have G8:Complex.exp (Complex.I*((∑l:Fin 4,(L•r) l*p l:ℝ):ℂ))*Complex.exp (Complex.I*((-(L*∑l:Fin 4,q l*p l):ℝ):ℂ))=Complex.exp (Complex.I*((L*∑l:Fin 4,(r l-q l)*p l:ℝ):ℂ)):=by
  rw[<-Complex.exp_add,<-mul_add,<-Complex.ofReal_add,hsum]
 linear_combination (Complex.I*(L:ℂ)*(p i:ℂ)*starRingEnd ℂ (a (q,p)))*G8
lemma qO(L:ℝ){a:a6.a7->ℂ} (ha:ContDiff ℝ ∞ a)(a9:HasCompactSupport a)(q:Engel):ContDiff ℝ ∞ (u0 L a q)∧(∀(i:Fin 4) (r:Engel),a5.a8 i (u0 L a q) r=((2*Real.pi)^4:ℝ)⁻¹•(L^4:ℝ)• ∫p:Engel,Complex.exp (Complex.I*((L*∑l:Fin 4,(r l-q l)*p l:ℝ):ℂ))*(Complex.I*(L:ℂ)*(p i:ℂ)*starRingEnd ℂ (a (q,p))))∧(∀(i j:Fin 4) (r:Engel),a5.a8 i (a5.a8 j (u0 L a q)) r=((2*Real.pi)^4:ℝ)⁻¹•(L^4:ℝ)• ∫p:Engel,Complex.exp (Complex.I*((L*∑l:Fin 4,(r l-q l)*p l:ℝ):ℂ))*(Complex.I*(L:ℂ)*(p i:ℂ)*(Complex.I*(L:ℂ)*(p j:ℂ)*starRingEnd ℂ (a (q,p))))):=by
 obtain⟨p5,eW⟩:=qM L ha a9 q;refine⟨p5,eW,λi j r=>?_⟩;let aj:a6.a7->ℂ:=λqp=>(-Complex.I*(L:ℂ)*(qp.2 j:ℂ))*a qp
 have aL8:ContDiff ℝ ∞ aj:=(contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ j).comp contDiff_snd))).mul ha;have aL9:HasCompactSupport aj:=a9.mul_left;have q9:a5.a8 j (u0 L a q)=u0 L aj q:=by
  funext r';rw[eW j r'];unfold u0 aj;congr 2;refine integral_congr_ae (ae_of_all _ λp=>?_);dsimp only;rw[map_mul,map_mul,map_mul,map_neg,Complex.conj_I,neg_neg,Complex.conj_ofReal,Complex.conj_ofReal]
 rw[q9,(qM L aL8 aL9 q).2 i r];congr 2;refine integral_congr_ae (ae_of_all _ λp=>?_);dsimp only[aj];rw[map_mul,map_mul,map_mul,map_neg,Complex.conj_I,neg_neg,Complex.conj_ofReal,Complex.conj_ofReal]
lemma aM0(L:ℝ){a:a6.a7->ℂ} (ha:ContDiff ℝ ∞ a)(a9:HasCompactSupport a)(q r:Engel):s3 (u0 L a q) r=B2 L a q r:=by
 obtain⟨p5,_,kg⟩:=qO L ha a9 q;unfold s3 B2;rw[show horizontalX (horizontalX (u0 L a q)) r=a5.a8 0 (a5.a8 0 (u0 L a q)) r from rfl,pk p5 r];simp_rw[kg];have l8 (i j:Fin 4):Integrable (λp:Engel=>
  Complex.exp (Complex.I*((L*∑l:Fin 4,(r l-q l)*p l:ℝ):ℂ))*(Complex.I*(L:ℂ)*(p i:ℂ)*(Complex.I*(L:ℂ)*(p j:ℂ)*starRingEnd ℂ (a (q,p))))) volume:=by
  have hcomp:HasCompactSupport (λp:Engel=>starRingEnd ℂ (a (q,p))):=by
   refine IsCompact.of_isClosed_subset (a9.image continuous_snd) (isClosed_tsupport _) (closure_minimal (λp hp=>⟨(q,p),subset_closure λhz=>hp (by simp[hz]),rfl⟩) (a9.image continuous_snd).isClosed)
  have q7:Continuous (λp:Engel=>
   Complex.exp (Complex.I*((L*∑l:Fin 4,(r l-q l)*p l:ℝ):ℂ))*
   (Complex.I*(L:ℂ)*(p i:ℂ)*(Complex.I*(L:ℂ)*(p j:ℂ)*starRingEnd ℂ (a (q,p))))):=
   (by fun_prop:Continuous λp:Engel=>
    Complex.exp (Complex.I*((L*∑l:Fin 4,(r l-q l)*p l:ℝ):ℂ))).mul
    ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i))).mul ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))).mul (continuous_star.comp (ha.continuous.comp (continuous_const.prodMk continuous_id)))))
  exact q7.integrable_of_hasCompactSupport ((hcomp.mul_left).mul_left).mul_left
 let c:ℂ:=(((2*Real.pi)^4:ℝ)⁻¹*L^4:ℝ);have P4 (z:ℂ):((2*Real.pi)^4:ℝ)⁻¹•(L^4:ℝ)•z=c*z:=by
  rw[smul_smul,Complex.real_smul]
 simp_rw[P4];have kK:∀(qP qQ qR qS qT qU qV qW qX qY:ℂ),-(c*qP+(c*qQ+(r 0:ℂ)*(c*qR+c*qS)+((r 0^2/2:ℝ):ℂ)*(c*qT+c*qU)+((r 0^2:ℝ):ℂ)*(c*qV)+((r 0^3/2:ℝ):ℂ)*(c*qW+c*qX)+((r 0^4/4:ℝ):ℂ)*(c*qY)))=c*(-(qP+(qQ+(r 0:ℂ)*(qR+qS)+((r 0^2/2:ℝ):ℂ)*(qT+qU)+((r 0^2:ℝ):ℂ)*qV+((r 0^3/2:ℝ):ℂ)*(qW+qX)+((r 0^4/4:ℝ):ℂ)*qY))):=by intros;ring
 rw[kK];congr 1;rw[<-integral_add (l8 1 2) (l8 2 1),<-integral_const_mul,<-integral_add (l8 1 3) (l8 3 1),<-integral_const_mul,<-integral_const_mul,<-integral_add (l8 2 3) (l8 3 2),<-integral_const_mul,<-integral_const_mul];have qZ:=(l8 1 1).fun_add (((l8 1 2).fun_add (l8 2 1)).const_mul (r 0:ℂ));have qa:=qZ.fun_add (((l8 1 3).fun_add (l8 3 1)).const_mul ((r 0^2/2:ℝ):ℂ));have qb:=qa.fun_add ((l8 2 2).const_mul ((r 0^2:ℝ):ℂ));have qd:=qb.fun_add (((l8 2 3).fun_add (l8 3 2)).const_mul ((r 0^3/2:ℝ):ℂ));have hA5:=qd.fun_add ((l8 3 3).const_mul ((r 0^4/4:ℝ):ℂ));rw[<-integral_add (l8 1 1) (((l8 1 2).fun_add (l8 2 1)).const_mul _),<-integral_add qZ (((l8 1 3).fun_add (l8 3 1)).const_mul _),<-integral_add qa ((l8 2 2).const_mul _),<-integral_add qb (((l8 2 3).fun_add (l8 3 2)).const_mul _),<-integral_add qd ((l8 3 3).const_mul _),<-integral_add (l8 0 0) hA5,<-integral_neg];refine integral_congr_ae (ae_of_all _ λp=>?_);dsimp only[a6.j0,a6.b9];generalize Complex.exp (Complex.I*((L*∑l:Fin 4,(r l-q l)*p l:ℝ):ℂ))=E;push_cast;linear_combination-E*(L:ℂ)^2*((p 0:ℂ)^2+((p 1:ℂ)+(r 0:ℂ)*(p 2:ℂ)+(r 0:ℂ)^2*(p 3:ℂ)/2)^2)*starRingEnd ℂ (a (q,p))*Complex.I_sq
def k5 (m:ℕ) (a:a6.a7->ℂ) (qp:a6.a7):ℂ:=
 let P:=a6.b9 (qp.2 1) (qp.2 2) (qp.2 3) (qp.1 0);let Q:=qp.2 2+qp.1 0*qp.2 3
 match m with
 | 1=>((2*P*Q:ℝ):ℂ)*c6.d4 0 1 a qp
 | 2=>((Q^2+qp.2 3*P:ℝ):ℂ)*c6.d4 0 2 a qp
 | 3=>((qp.2 3*Q:ℝ):ℂ)*c6.d4 0 3 a qp
 | 4=>((qp.2 3^2/4:ℝ):ℂ)*c6.d4 0 4 a qp
 | _=>0
lemma p7(m:ℕ){a:a6.a7->ℂ}(ha:ContDiff ℝ ∞ a):ContDiff ℝ ∞ (k5 m a):=by
 have R0 (n:ℕ):ContDiff ℝ ∞ (c6.d4 0 n a):=by
  induction n with
  | zero=>exact ha
  | succ k ih=>exact c6.V0 0 ih
 have hP:=V3;have hQ:=eM
 match m with
 | 1=>exact(Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul hP).mul hQ)).mul (R0 1)
 | 2=>exact(Complex.ofRealCLM.contDiff.comp ((hQ.pow 2).add (((contDiff_apply ℝ ℝ 3).comp contDiff_snd).mul hP))).mul (R0 2)
 | 3=>exact(Complex.ofRealCLM.contDiff.comp (((contDiff_apply ℝ ℝ 3).comp contDiff_snd).mul hQ)).mul (R0 3)
 | 4=>exact(Complex.ofRealCLM.contDiff.comp eN).mul (R0 4)
 | 0=>exact contDiff_const
 | n+5=>exact contDiff_const
lemma kh(m:ℕ)(a:a6.a7->ℂ):tsupport (k5 m a)⊆tsupport a:=by
 have R0 (n:ℕ):tsupport (c6.d4 0 n a)⊆tsupport a:=by
  induction n with
  | zero=>exact Subset.rfl
  | succ k ih=>exact(c6.ar 0 _).trans ih
 refine closure_minimal ?_ (isClosed_tsupport a);intro qp Q5
 by_contra hnot
 apply Q5
 match m with
 | 1=>simp[k5,image_eq_zero_of_notMem_tsupport (λh=>hnot (R0 1 h))]
 | 2=>simp[k5,image_eq_zero_of_notMem_tsupport (λh=>hnot (R0 2 h))]
 | 3=>simp[k5,image_eq_zero_of_notMem_tsupport (λh=>hnot (R0 3 h))]
 | 4=>simp[k5,image_eq_zero_of_notMem_tsupport (λh=>hnot (R0 4 h))]
 | 0=>simp[k5]
 | n+5=>simp[k5]
lemma q2(m:ℕ){a:a6.a7->ℂ}(a9:HasCompactSupport a):HasCompactSupport (k5 m a):=a9.of_isClosed_subset (isClosed_tsupport _) (kh m a)
lemma eX{L:ℝ}(hL:0<L)(m:ℕ)(q r:Engel) {g:Engel->ℂ}(hg:ContDiff ℝ ∞ g)(l4:HasCompactSupport g):((r 0-q 0:ℝ):ℂ)^m*(∫p:Engel,Complex.exp (Complex.I*((L*∑i:Fin 4,(q i-r i)*p i:ℝ):ℂ))*g p)=(-Complex.I/(L:ℂ))^m*(∫p:Engel,Complex.exp (Complex.I*((L*∑i:Fin 4,(q i-r i)*p i:ℝ):ℂ))*a5.d9 0 m g p):=by
 have E8:∀(f:Engel->ℂ),(∫p:Engel,Complex.exp (Complex.I*((L*∑i:Fin 4,(q i-r i)*p i:ℝ):ℂ))*f p)=∫p:Engel,Complex.exp (Complex.I*((∑i:Fin 4,(L•(q-r)) i*p i:ℝ):ℂ))*f p:=by
  intro f;refine integral_congr_ae (ae_of_all _ λp=>?_);dsimp only;congr 3;apply congrArg Complex.ofReal;simp only[Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Finset.mul_sum];refine Finset.sum_congr rfl λi _=>by ring
 rw[E8 g,E8 (a5.d9 0 m g)];have aM2:=a5.pB 0 m (L•(q-r)) hg l4;have ki:((r 0-q 0:ℝ):ℂ)=(Complex.I/(L:ℂ))*(Complex.I*(((L•(q-r)) 0:ℝ):ℂ)):=by
  simp only[Pi.smul_apply,Pi.sub_apply,smul_eq_mul];have B3:(L:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hL.ne';push_cast;rw[div_mul_eq_mul_div,<-mul_assoc,Complex.I_mul_I];field_simp[B3];ring
 rw[ki,mul_pow,mul_assoc,aM2,<-mul_assoc,<-mul_pow];congr 2;ring
lemma kj{L:ℝ}(hL:0<L){a:a6.a7->ℂ} (ha:ContDiff ℝ ∞ a)(a9:HasCompactSupport a)(q r:Engel):starRingEnd ℂ (B2 L a q r)=d5 L (λqp=>((L^2*a6.j0 qp:ℝ):ℂ)*a qp) q r+(-Complex.I*(L:ℂ))*d5 L (k5 1 a) q r+(-1:ℂ)*d5 L (k5 2 a) q r+(Complex.I/(L:ℂ))*d5 L (k5 3 a) q r+((1:ℂ)/(L:ℂ)^2)*d5 L (k5 4 a) q r:=by
 have cF:starRingEnd ℂ (B2 L a q r)=((2*Real.pi)^4:ℝ)⁻¹•(L^4:ℝ)• ∫p:Engel,Complex.exp (Complex.I*((L*∑i:Fin 4,(q i-r i)*p i:ℝ):ℂ))*(((L^2*a6.j0 (r,p):ℝ):ℂ)*a (q,p)):=by
  unfold B2;rw[Complex.real_smul,Complex.real_smul,Complex.real_smul,Complex.real_smul,map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,<-integral_conj];congr 2;refine integral_congr_ae (ae_of_all _ λp=>?_);dsimp only;rw[map_mul,map_mul,Complex.conj_ofReal,RingHomCompTriple.comp_apply,RingHom.id_apply];congr 1;rw[<-Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal];congr 1;have E6:-(L*∑i:Fin 4,(r i-q i)*p i)=L*∑i:Fin 4,(q i-r i)*p i:=by
   rw[<-mul_neg,<-Finset.sum_neg_distrib];congr 1;refine Finset.sum_congr rfl λi _=>by ring
  rw[<-E6];push_cast;ring
 rw[cF];have aM3 (p:Engel):a6.j0 (r,p)=a6.j0 (q,p)+2*a6.b9 (p 1) (p 2) (p 3) (q 0)*(p 2+q 0*p 3)*(r 0-q 0)+((p 2+q 0*p 3)^2+p 3*a6.b9 (p 1) (p 2) (p 3) (q 0))*(r 0-q 0)^2+p 3*(p 2+q 0*p 3)*(r 0-q 0)^3+p 3^2/4*(r 0-q 0)^4:=by
  have hq:=k1.wV (p 1) (p 2) (p 3) (q 0) (r 0-q 0);rw[add_sub_cancel]at hq;unfold a6.j0 a6.b9;unfold k1.b9 at hq;linarith
 have R1:HasCompactSupport (λp:Engel=>a (q,p)):=by
  refine IsCompact.of_isClosed_subset (a9.image continuous_snd) (isClosed_tsupport _) (closure_minimal (λp hp=>⟨(q,p),subset_closure hp,rfl⟩) (a9.image continuous_snd).isClosed)
 have R2:ContDiff ℝ ∞ (λp:Engel=>a (q,p)):=ha.comp (contDiff_const.prodMk contDiff_id);have eY:∀(m:ℕ) {c:Engel->ℂ},ContDiff ℝ ∞ c→(∀p:Engel,∀t:ℝ,c (Function.update p 0 t)=c p)→∀p:Engel,a5.d9 0 m (λp'=>c p'*a (q,p')) p=c p*c6.d4 0 m a (q,p):=by
  intro m c hc aM4;have aM5:∀p,a5.a8 0 c p=0:=λp=>by
   let e0:Engel:=Pi.single 0 1;have kc:(λt:ℝ=>c (p+t•e0))=λ_=>c p:=by
    funext t;have heq:p+t•e0=Function.update p 0 (p 0+t):=by
     ext i;fin_cases i<;>simp[e0]
    rw[heq,aM4]
   have Z0:HasDerivAt (λt:ℝ=>p+t•e0) e0 0:=by
    simpa using((hasDerivAt_id (0:ℝ)).smul_const e0).const_add p
   have h1:HasDerivAt (λt:ℝ=>c (p+t•e0)) (fderiv ℝ c p e0) 0:=by
    have h0:p+(0:ℝ)•e0=p:=by simp
    have s7:=(hc.differentiable (by simp) p).hasFDerivAt;rw[<-h0]at s7;have hc':=s7.comp_hasDerivAt (0:ℝ) Z0;rw[h0]at hc';exact hc'.congr_of_eventuallyEq (Eventually.of_forall λ_=>rfl)
   have h2:HasDerivAt (λt:ℝ=>c (p+t•e0)) 0 0:=by
    rw[kc];exact hasDerivAt_const 0 _
   exact h1.unique h2
  induction m with
  | zero=>intro p;rfl
  | succ k ih=>
   intro p;have q9:a5.d9 0 k (λp'=>c p'*a (q,p'))=λp'=>c p'*c6.d4 0 k a (q,p'):=funext ih
   change a5.a8 0 (a5.d9 0 k (λp'=>c p'*a (q,p'))) p=_;rw[q9]
   have qe:ContDiff ℝ ∞ (c6.d4 0 k a):=by
    clear ih q9
    induction k with
    | zero=>exact ha
    | succ l ihl=>exact c6.V0 0 ihl
   have aM6:ContDiff ℝ ∞ (λp':Engel=>c6.d4 0 k a (q,p')):=qe.comp (contDiff_const.prodMk contDiff_id);rw[K6 0 hc aM6 p,aM5 p,zero_mul,zero_add];congr 1;have hd:HasFDerivAt (λp'=>c6.d4 0 k a (q,p')) ((fderiv ℝ (c6.d4 0 k a) (q,p)).comp (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ Engel))) p:=(qe.differentiable (by simp) (q,p)).hasFDerivAt.comp p ((hasFDerivAt_const q p).prodMk (hasFDerivAt_id p));rw[a5.a8,hd.fderiv];rfl
 let c1 (p:Engel):ℂ:=((2*a6.b9 (p 1) (p 2) (p 3) (q 0)*(p 2+q 0*p 3):ℝ):ℂ);let c2 (p:Engel):ℂ:=(((p 2+q 0*p 3)^2+p 3*a6.b9 (p 1) (p 2) (p 3) (q 0):ℝ):ℂ);let c3 (p:Engel):ℂ:=((p 3*(p 2+q 0*p 3):ℝ):ℂ);let c4 (p:Engel):ℂ:=((p 3^2/4:ℝ):ℂ);have qf:ContDiff ℝ ∞ (λp:Engel=>a6.b9 (p 1) (p 2) (p 3) (q 0)):=V3.comp (contDiff_const.prodMk contDiff_id);have kk:ContDiff ℝ ∞ (λp:Engel=>p 2+q 0*p 3):=eM.comp (contDiff_const.prodMk contDiff_id);have kl:ContDiff ℝ ∞ c1:=Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul qf).mul kk);have km:ContDiff ℝ ∞ c2:=Complex.ofRealCLM.contDiff.comp ((kk.pow 2).add ((contDiff_apply ℝ ℝ 3).mul qf));have kn:ContDiff ℝ ∞ c3:=Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ 3).mul kk);have ko:ContDiff ℝ ∞ c4:=Complex.ofRealCLM.contDiff.comp (eN.comp ((contDiff_const (c:=q)).prodMk contDiff_id));have ce (g:Engel->ℂ) (hg:Continuous g) (l4:HasCompactSupport g):Integrable (λp:Engel=>Complex.exp (Complex.I*((L*∑i:Fin 4,(q i-r i)*p i:ℝ):ℂ))*g p) volume:=((by fun_prop:Continuous λp:Engel=>
   Complex.exp (Complex.I*((L*∑i:Fin 4,(q i-r i)*p i:ℝ):ℂ))).mul hg).integrable_of_hasCompactSupport
   l4.mul_left
 let d:ℂ:=((r 0-q 0:ℝ):ℂ);have P6:(∫p:Engel,Complex.exp (Complex.I*((L*∑i:Fin 4,(q i-r i)*p i:ℝ):ℂ))*(((L^2*a6.j0 (r,p):ℝ):ℂ)*a (q,p)))=(∫p:Engel,Complex.exp (Complex.I*((L*∑i:Fin 4,(q i-r i)*p i:ℝ):ℂ))*(((L^2*a6.j0 (q,p):ℝ):ℂ)*a (q,p)))+(L:ℂ)^2*d^1*(∫p:Engel,Complex.exp (Complex.I*((L*∑i:Fin 4,(q i-r i)*p i:ℝ):ℂ))*(c1 p*a (q,p)))+(L:ℂ)^2*d^2*(∫p:Engel,Complex.exp (Complex.I*((L*∑i:Fin 4,(q i-r i)*p i:ℝ):ℂ))*(c2 p*a (q,p)))+(L:ℂ)^2*d^3*(∫p:Engel,Complex.exp (Complex.I*((L*∑i:Fin 4,(q i-r i)*p i:ℝ):ℂ))*(c3 p*a (q,p)))+(L:ℂ)^2*d^4*(∫p:Engel,Complex.exp (Complex.I*((L*∑i:Fin 4,(q i-r i)*p i:ℝ):ℂ))*(c4 p*a (q,p))):=by
  have h0:=ce (λp=>((L^2*a6.j0 (q,p):ℝ):ℂ)*a (q,p)) ((Complex.continuous_ofReal.comp (continuous_const.mul (V4.continuous.comp (continuous_const.prodMk continuous_id)))).mul R2.continuous) R1.mul_left;have h1:=(ce (λp=>c1 p*a (q,p)) (kl.continuous.mul R2.continuous) R1.mul_left).const_mul ((L:ℂ)^2*d^1);have h2:=(ce (λp=>c2 p*a (q,p)) (km.continuous.mul R2.continuous) R1.mul_left).const_mul ((L:ℂ)^2*d^2);have h3:=(ce (λp=>c3 p*a (q,p)) (kn.continuous.mul R2.continuous) R1.mul_left).const_mul ((L:ℂ)^2*d^3);have h4:=(ce (λp=>c4 p*a (q,p)) (ko.continuous.mul R2.continuous) R1.mul_left).const_mul ((L:ℂ)^2*d^4);rw[<-integral_const_mul,<-integral_const_mul,<-integral_const_mul,<-integral_const_mul,<-integral_add h0 h1,<-integral_add (h0.fun_add h1) h2,<-integral_add ((h0.fun_add h1).fun_add h2) h3,<-integral_add (((h0.fun_add h1).fun_add h2).fun_add h3) h4];refine integral_congr_ae (ae_of_all _ λp=>?_);dsimp only[d,c1,c2,c3,c4];rw[aM3 p];push_cast;ring
 rw[P6];have qg:=eX hL 1 q r (kl.mul R2) R1.mul_left;have qh:=eX hL 2 q r (km.mul R2) R1.mul_left;have qi:=eX hL 3 q r (kn.mul R2) R1.mul_left;have qj:=eX hL 4 q r (ko.mul R2) R1.mul_left;simp_rw[eY 1 kl (λp t=>by simp[c1,a6.b9]),eY 2 km (λp t=>by simp[c2,a6.b9]),eY 3 kn (λp t=>by simp[c3]),eY 4 ko (λp t=>by simp[c4])]at qg qh qi qj;rw[mul_assoc ((L:ℂ)^2) (d^1),qg,mul_assoc ((L:ℂ)^2) (d^2),qh,mul_assoc ((L:ℂ)^2) (d^3),qi,mul_assoc ((L:ℂ)^2) (d^4),qj];unfold d5;simp only[Complex.real_smul,k5,c1,c2,c3,c4];have B3:(L:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hL.ne';have j3:(L:ℂ)^2*(-Complex.I/(L:ℂ))^1=-Complex.I*(L:ℂ):=by
  field_simp[B3]
 have k0:(L:ℂ)^2*(-Complex.I/(L:ℂ))^2=-1:=by
  rw[div_pow,neg_sq,Complex.I_sq];field_simp[B3]
 have m7:(L:ℂ)^2*(-Complex.I/(L:ℂ))^3=Complex.I/(L:ℂ):=by
  rw[div_pow,show(-Complex.I)^3=Complex.I by linear_combination-Complex.I*Complex.I_sq];field_simp[B3]
 have H4:(L:ℂ)^2*(-Complex.I/(L:ℂ))^4=1/(L:ℂ)^2:=by
  rw[div_pow,show(-Complex.I)^4=1 by linear_combination (Complex.I^2-1)*Complex.I_sq];field_simp[B3]
 rw[<-mul_assoc ((L:ℂ)^2),j3,<-mul_assoc ((L:ℂ)^2),k0,<-mul_assoc ((L:ℂ)^2),m7,<-mul_assoc ((L:ℂ)^2),H4];ring
def B4 {L:ℝ} (hL:0<L) {a:a6.a7->ℂ} (ha:ContDiff ℝ ∞ a) (a9:HasCompactSupport a) (q:Engel):L2:=c9 hL ((Complex.ofRealCLM.contDiff.comp ((contDiff_const (c:=L^2)).mul V4)).mul ha) a9.mul_left q+(Complex.I*(L:ℂ))•c9 hL (p7 1 ha) (q2 1 a9) q+(-1:ℂ)•c9 hL (p7 2 ha) (q2 2 a9) q+(-Complex.I/(L:ℂ))•c9 hL (p7 3 ha) (q2 3 a9) q+((1:ℂ)/(L:ℂ)^2)•c9 hL (p7 4 ha) (q2 4 a9) q
lemma eZ{L:ℝ}(hL:0<L){a:a6.a7->ℂ} (ha:ContDiff ℝ ∞ a)(a9:HasCompactSupport a)(q:Engel):(B4 hL ha a9 q:Engel->ℂ)=ᵐ[volume] B2 L a q:=by
 unfold B4;filter_upwards [Lp.coeFn_add _ (((1:ℂ)/(L:ℂ)^2)•c9 hL (p7 4 ha) (q2 4 a9) q),Lp.coeFn_add _ ((-Complex.I/(L:ℂ))•c9 hL (p7 3 ha) (q2 3 a9) q),Lp.coeFn_add _ ((-1:ℂ)•c9 hL (p7 2 ha) (q2 2 a9) q),Lp.coeFn_add _ ((Complex.I*(L:ℂ))•c9 hL (p7 1 ha) (q2 1 a9) q),Lp.coeFn_smul (Complex.I*(L:ℂ)) (c9 hL (p7 1 ha) (q2 1 a9) q),Lp.coeFn_smul (-1:ℂ) (c9 hL (p7 2 ha) (q2 2 a9) q),Lp.coeFn_smul (-Complex.I/(L:ℂ)) (c9 hL (p7 3 ha) (q2 3 a9) q),Lp.coeFn_smul ((1:ℂ)/(L:ℂ)^2) (c9 hL (p7 4 ha) (q2 4 a9) q),u5 hL _ a9.mul_left q,u5 hL (p7 1 ha) (q2 1 a9) q,u5 hL (p7 2 ha) (q2 2 a9) q,u5 hL (p7 3 ha) (q2 3 a9) q,u5 hL (p7 4 ha) (q2 4 a9) q]with r ha1 ha2 ha3 ha4 hs1 W1 W2 hs4 h0 h1 h2 h3 h4;rw[ha1,Pi.add_apply,ha2,Pi.add_apply,ha3,Pi.add_apply,ha4,Pi.add_apply,hs1,W1,W2,hs4,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,h0,h1,h2,h3,h4];apply(starRingEnd ℂ).injective;rw[kj hL ha a9 q r];simp only[smul_eq_mul,map_add,map_mul,map_div₀,map_neg,map_one,map_pow,Complex.conj_I,Complex.conj_ofReal,Z6];have he:d5 L (λqp=>((L^2*a6.j0 qp:ℝ):ℂ)*a qp) q r=d5 L ((⇑Complex.ofRealCLM∘ λx=>L^2*a6.j0 x)*a) q r:=rfl;linear_combination-he
lemma qk{L:ℝ}(hL:0<L){a:a6.a7->ℂ} (ha:ContDiff ℝ ∞ a)(a9:HasCompactSupport a)(q:Engel):X4 (c9 hL ha a9 q) (B4 hL ha a9 q):=by
 obtain⟨p5,eW,kg⟩:=qO L ha a9 q;have aN3:∀r:Engel,(1+‖L•(r-q)‖)⁻¹^12<=(((1+‖q‖)*max 1 L⁻¹)^12)*(1+‖r‖)⁻¹^12:=by
  intro r;have h1:1+‖r‖<=(1+‖q‖)*(1+‖r-q‖):=by
   have kp:‖r‖<=‖r-q‖+‖q‖:=by
    simpa[sub_add_cancel]using norm_add_le (r-q) q
   nlinarith[norm_nonneg q,norm_nonneg (r-q)]
  have h2:1+‖r-q‖<=max 1 L⁻¹*(1+‖L•(r-q)‖):=by
   rw[norm_smul,Real.norm_of_nonneg hL.le];have ai1:1<=max 1 L⁻¹:=le_max_left _ _;have hmul:L⁻¹*(L*‖r-q‖)=‖r-q‖:=by field_simp[hL.ne']
   have kP:‖r-q‖<=max 1 L⁻¹*(L*‖r-q‖):=by
    exact hmul.symm.le.trans (mul_le_mul_of_nonneg_right (le_max_right 1 L⁻¹) (by positivity))
   linarith
  have dm:1+‖r‖<=((1+‖q‖)*max 1 L⁻¹)*(1+‖L•(r-q)‖):=by
   have:0<=1+‖q‖:=by positivity
   nlinarith
  have aN4:0<1+‖r‖:=by positivity
  have jJ:0<1+‖L•(r-q)‖:=by positivity
  have ai2:0<(1+‖q‖)*max 1 L⁻¹:=by positivity
  have v3:(1+‖L•(r-q)‖)⁻¹<=((1+‖q‖)*max 1 L⁻¹)*(1+‖r‖)⁻¹:=by
   rw[inv_le_iff_one_le_mul₀ jJ,mul_comm,<-mul_assoc,<-div_eq_mul_inv,le_div_iff₀ aN4];linarith
  simpa[mul_pow]using pow_le_pow_left₀ (by positivity) v3 12
 have kq:∀ {g:Engel->ℂ},ContDiff ℝ ∞ g->HasCompactSupport g→∃M:ℝ,0<=M∧ ∀r:Engel,‖((2*Real.pi)^4:ℝ)⁻¹•(L^4:ℝ)• ∫p:Engel,Complex.exp (Complex.I*((L*∑l:Fin 4,(r l-q l)*p l:ℝ):ℂ))*g p‖<=M*(1+‖r‖)⁻¹^12:=by
  intro g hg l4;let A0:ℝ:=((2*Real.pi)^4:ℝ)⁻¹*L^4*(2^12*((∫p,‖g p‖)+∑l:Fin 4,∫p,‖a5.d9 l 12 g p‖));have hA0:0<=A0:=by
   unfold A0;have:0<=∫p,‖g p‖:=integral_nonneg λ_=>norm_nonneg _
   have:0<=∑l:Fin 4,∫p,‖a5.d9 l 12 g p‖:=Finset.sum_nonneg λ_ _=>integral_nonneg λ_=>norm_nonneg _
   positivity
  refine⟨A0*((1+‖q‖)*max 1 L⁻¹)^12,by positivity,λr=>?_⟩;rw[norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)];have E8:(λp:Engel=>Complex.exp (Complex.I*((L*∑l:Fin 4,(r l-q l)*p l:ℝ):ℂ))*g p)=λp=>Complex.exp (Complex.I*((∑l:Fin 4,(L•(r-q)) l*p l:ℝ):ℂ))*g p:=by
   funext p;congr 3;apply congrArg Complex.ofReal;simp only[Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Finset.mul_sum];refine Finset.sum_congr rfl λ_ _=>by ring
  rw[E8];have hd:=a5.kA 12 hg l4 (L•(r-q));have U5:((2*Real.pi)^4:ℝ)⁻¹*(L^4*‖∫p:Engel,Complex.exp (Complex.I*((∑l:Fin 4,(L•(r-q)) l*p l:ℝ):ℂ))*g p‖)<=A0*(1+‖L•(r-q)‖)⁻¹^12:=by
   unfold A0;have h1:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by positivity:0<=L^4)) (by positivity:0<=((2*Real.pi)^4:ℝ)⁻¹);linarith
  exact U5.trans ((mul_le_mul_of_nonneg_left (aN3 r) hA0).trans_eq (by ring))
 have M5:ContDiff ℝ ∞ (λp:Engel=>starRingEnd ℂ (a (q,p))):=Complex.conjCLE.contDiff.comp (ha.comp (contDiff_const.prodMk contDiff_id));have l4:HasCompactSupport (λp:Engel=>starRingEnd ℂ (a (q,p))):=by
  refine IsCompact.of_isClosed_subset (a9.image continuous_snd) (isClosed_tsupport _) (closure_minimal (λp hp=>⟨(q,p),subset_closure λhz=>hp (by simp[hz]),rfl⟩) (a9.image continuous_snd).isClosed)
 obtain⟨M0,V2,cY⟩:=kq M5 l4;have G4 (i:Fin 4):ContDiff ℝ ∞ (λp:Engel=>Complex.I*(L:ℂ)*(p i:ℂ)):=contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i));have aN6 (i:Fin 4):=kq (g:=λp:Engel=>Complex.I*(L:ℂ)*(p i:ℂ)*starRingEnd ℂ (a (q,p))) ((G4 i).mul M5) l4.mul_left;choose M1 F3 aw using aN6;have aN7 (i j:Fin 4):=kq (g:=λp:Engel=>Complex.I*(L:ℂ)*(p i:ℂ)*(Complex.I*(L:ℂ)*(p j:ℂ)*starRingEnd ℂ (a (q,p)))) ((G4 i).mul ((G4 j).mul M5)) (l4.mul_left).mul_left;choose M2 D2 ax using aN7;let M:ℝ:=M0+(∑i:Fin 4,M1 i)+∑i:Fin 4,∑j:Fin 4,M2 i j;have hM:0<=M:=by
  unfold M;exact add_nonneg (add_nonneg V2 (Finset.sum_nonneg λi _=>F3 i)) (Finset.sum_nonneg λi _=>Finset.sum_nonneg λj _=>D2 i j)
 refine aI5 p5 hM ?_ ?_ ?_ (u5 hL ha a9 q) ?_
 ·intro r;refine(cY r).trans (mul_le_mul_of_nonneg_right ?_ (by positivity));have aN8:0<=∑i:Fin 4,M1 i:=Finset.sum_nonneg λi _=>F3 i
  have aN9:0<=∑i:Fin 4,∑j:Fin 4,M2 i j:=Finset.sum_nonneg λi _=>Finset.sum_nonneg λj _=>D2 i j
  unfold M;linarith
 ·intro i r;rw[eW i r];refine(aw i r).trans (mul_le_mul_of_nonneg_right ?_ (by positivity));have e5:=Finset.single_le_sum (λl _=>F3 l) (Finset.mem_univ i);have aN9:0<=∑l:Fin 4,∑m:Fin 4,M2 l m:=Finset.sum_nonneg λl _=>Finset.sum_nonneg λm _=>D2 l m
  unfold M;linarith
 ·intro i j r;rw[kg i j r];refine(ax i j r).trans (mul_le_mul_of_nonneg_right ?_ (by positivity));have U5:=Finset.single_le_sum (λm _=>D2 i m) (Finset.mem_univ j);have kP:=Finset.single_le_sum (f:=λl=>∑m:Fin 4,M2 l m) (λl _=>Finset.sum_nonneg λm _=>D2 l m) (Finset.mem_univ i);have aN8:0<=∑l:Fin 4,M1 l:=Finset.sum_nonneg λl _=>F3 l
  unfold M;linarith
 ·filter_upwards [eZ hL ha a9 q]with r hr;rw[hr,aM0 L ha a9 q r]
lemma ql{d:a6.a7->ℂ}(hd:ContDiff ℝ ∞ d)(t:ℝ) (qp:a6.a7):
 let a (s:ℝ) (z:a6.a7):ℂ:=d (a6.b8 (1-s) z)
 HasDerivAt (λs=>a s qp) (-(fderiv ℝ (a t) qp (a6.vf qp))) t:=by
 intro a
 have h1:HasDerivAt (λs=>a s qp) (-(fderiv ℝ d (a6.b8 (1-t) qp) (a6.vf (a6.b8 (1-t) qp)))) t:=by
  have h9:HasDerivAt (λs:ℝ=>1-s) (-1) t:=(hasDerivAt_id t).const_sub (1:ℝ);have H6:=HasDerivAt.scomp t (a6.C0 (1-t) qp) h9;have hc:=(hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t H6;have hc':HasDerivAt (λs=>a s qp) ((fderiv ℝ d (a6.b8 (1-t) qp)) ((-1:ℝ)•a6.vf (a6.b8 (1-t) qp))) t:=hc.congr_of_eventuallyEq (Eventually.of_forall λ_=>rfl);refine hc'.congr_deriv ?_;rw[neg_one_smul,map_neg]
 have aO0:fderiv ℝ (a t) qp (a6.vf qp)=fderiv ℝ d (a6.b8 (1-t) qp) (a6.vf (a6.b8 (1-t) qp)):=by
  have cE:HasDerivAt (λr:ℝ=>a t (a6.b8 r qp)) (fderiv ℝ (a t) qp (a6.vf qp)) 0:=by
   have aO1:ContDiff ℝ ∞ (a t):=hd.comp (a6.w5.comp (contDiff_const.prodMk contDiff_id));have aO2:HasDerivAt (λr:ℝ=>a6.b8 r qp) (a6.vf qp) (0:ℝ):=by
    simpa[a6.w4]using a6.C0 0 qp
   have s7:=(aO1.differentiable (by simp) qp).hasFDerivAt;rw[<-a6.w4 qp]at s7;have hc:=s7.comp_hasDerivAt (0:ℝ) aO2;rw[a6.w4 qp]at hc;exact hc.congr_of_eventuallyEq (Eventually.of_forall λ_=>rfl)
  have cD:HasDerivAt (λr:ℝ=>a t (a6.b8 r qp)) (fderiv ℝ d (a6.b8 (1-t) qp) (a6.vf (a6.b8 (1-t) qp))) 0:=by
   have heq:(λr:ℝ=>a t (a6.b8 r qp))=λr=>d (a6.b8 ((1-t)+r) qp):=by
    funext r;dsimp only[a];rw[a6.jW]
   rw[heq];have Z4:HasDerivAt (λr:ℝ=>(1-t)+r) 1 (0:ℝ):=(hasDerivAt_id (0:ℝ)).const_add (1-t);have H6:HasDerivAt (λr:ℝ=>a6.b8 ((1-t)+r) qp) (a6.vf (a6.b8 (1-t) qp)) 0:=by
    have h:=HasDerivAt.scomp (0:ℝ) (a6.C0 ((1-t)+0) qp) Z4;rw[add_zero,one_smul]at h;exact h
   have s7:HasFDerivAt d (fderiv ℝ d (a6.b8 (1-t) qp)) (a6.b8 ((1-t)+0) qp):=by
    rw[add_zero];exact(hd.differentiable (by simp) (a6.b8 (1-t) qp)).hasFDerivAt
   exact HasFDerivAt.comp_hasDerivAt (f:=λr:ℝ=>a6.b8 ((1-t)+r) qp) (0:ℝ) s7 H6
  exact cE.unique cD
 rw[aO0];exact h1
lemma aO3{a:a6.a7->ℂ}(ha:ContDiff ℝ ∞ a) (qp:a6.a7):fderiv ℝ a qp (a6.vf qp)=(-2*(qp.2 0:ℂ))*dQ 0 a qp+(-2*(a6.b9 (qp.2 1) (qp.2 2) (qp.2 3) (qp.1 0):ℂ))*(dQ 1 a qp+(qp.1 0:ℂ)*dQ 2 a qp+((qp.1 0^2/2:ℝ):ℂ)*dQ 3 a qp)+
  k5 1 a qp:=by
 let P:=a6.b9 (qp.2 1) (qp.2 2) (qp.2 3) (qp.1 0)
 have hv:a6.vf qp=((-2*qp.2 0)•(Pi.single 0 1,(0:Engel))+(-2*P)•(Pi.single 1 1,(0:Engel))+(-2*P*qp.1 0)•(Pi.single 2 1,(0:Engel))+(-P*qp.1 0^2)•(Pi.single 3 1,(0:Engel)))+(2*P*(qp.2 2+qp.1 0*qp.2 3))•((0:Engel),Pi.single 0 1):=by
  ext i
  ·fin_cases i<;>simp[a6.vf,P]<;>ring
  ·fin_cases i<;>simp[a6.vf,P]
 rw[hv,map_add,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,map_smul];simp only[Complex.real_smul,k5,c6.d4,c6.p6,dQ,P];push_cast;ring
lemma aO4{L:ℝ}(hL:0<L) {d:a6.a7->ℂ}(hd:ContDiff ℝ ∞ d)(e8:HasCompactSupport d) (b7:ℝ)(F7:b7∈Icc (0:ℝ) 1):
 let a (t:ℝ) (z:a6.a7):ℂ:=d (a6.b8 (1-t) z);let da (t:ℝ) (z:a6.a7):ℂ:=-(fderiv ℝ (a t) z (a6.vf z));let ha (t:ℝ):ContDiff ℝ ∞ (a t):=hd.comp (a6.w5.comp (contDiff_const.prodMk contDiff_id))
 let a9 (t:ℝ):HasCompactSupport (a t):=by
  refine IsCompact.of_isClosed_subset (e8.image (a6.w5.continuous.comp ((continuous_const (y:=-(1-t))).prodMk continuous_id))) (isClosed_tsupport _) (closure_minimal (λz hz=>?_) (e8.image (a6.w5.continuous.comp ((continuous_const (y:=-(1-t))).prodMk continuous_id))).isClosed);refine⟨a6.b8 (1-t) z,subset_closure hz,?_⟩;change a6.b8 (-(1-t)) (a6.b8 (1-t) z)=z;exact a6.ab _ _
 let m8 (t:ℝ):ContDiff ℝ ∞ (da t):=(((ha t).fderiv_right (by simp)).clm_apply a6.E5).neg
 let m9 (t:ℝ):HasCompactSupport (da t):=by
  refine(a9 t).of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport _));intro z hz
  by_contra hn
  exact hz (by simp[da,fderiv_of_notMem_tsupport ℝ hn])
 HasDerivAt (λt=>m4 hL (ha t) (a9 t)) (m4 hL (m8 b7) (m9 b7)) b7:=by
 intro a da ha a9 m8 m9
 classical
 let qm:Set a6.a7:=(Function.uncurry a6.b8) '' (Icc (-2:ℝ) 2×ˢ tsupport d);have E7:IsCompact qm:=((isCompact_Icc.prod e8).image a6.w5.continuous);obtain⟨Rq,bE⟩:=(E7.image continuous_fst).isBounded.subset_closedBall (0:Engel);obtain⟨Rp,cf⟩:=(E7.image continuous_snd).isBounded.subset_closedBall (0:Engel);let Bq:Set Engel:=closedBall 0 (max Rq 1);let Bp:Set Engel:=closedBall 0 (max Rp 1);have R3:volume Bq<⊤:=(isCompact_closedBall _ _).measure_lt_top;have R4:volume Bp<⊤:=(isCompact_closedBall _ _).measure_lt_top
 have ec:∀t∈Icc (-1:ℝ) 2,∀z:a6.a7,z.1∉Bq∨z.2∉Bp->a t z=0∧da t z=0:=by
  intro t ht z hnot;have qn:z∉tsupport (a t):=by
   intro k7;have h9:tsupport (a t)⊆qm:=by
    refine closure_minimal ?_ E7.isClosed;intro w hw;refine⟨(t-1,a6.b8 (1-t) w),⟨⟨by linarith[ht.1],by linarith[ht.2]⟩,subset_closure hw⟩,?_⟩;change a6.b8 (t-1) (a6.b8 (1-t) w)=w;rw[show t-1=-(1-t) by ring];exact a6.ab _ _
   have hK:=h9 k7;rcases hnot with hq | hp
   ·exact hq (closedBall_subset_closedBall (le_max_left Rq 1) (bE ⟨z,hK,rfl⟩))
   ·exact hp (closedBall_subset_closedBall (le_max_left Rp 1) (cf ⟨z,hK,rfl⟩))
  exact⟨image_eq_zero_of_notMem_tsupport qn,by simp[da,fderiv_of_notMem_tsupport ℝ qn]⟩
 have aO5:Continuous (Function.uncurry da):=by
  have ai3:ContDiff ℝ ∞ (λp:ℝ×a6.a7=>d (a6.b8 (1-p.1) p.2)):=hd.comp (a6.w5.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd));have heq:Function.uncurry da=λp:ℝ×a6.a7=>
   -(fderiv ℝ d (a6.b8 (1-p.1) p.2) (a6.vf (a6.b8 (1-p.1) p.2))):=by
   funext ⟨t,z⟩;have h1:=ql hd t z
   have h2:HasDerivAt (λs=>a s z) (-(fderiv ℝ d (a6.b8 (1-t) z) (a6.vf (a6.b8 (1-t) z)))) t:=by
    have h9:HasDerivAt (λs:ℝ=>1-s) (-1) t:=(hasDerivAt_id t).const_sub (1:ℝ);have H6:=HasDerivAt.scomp t (a6.C0 (1-t) z) h9;have hc:=(hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t H6;have hc':HasDerivAt (λs=>a s z) ((fderiv ℝ d (a6.b8 (1-t) z)) ((-1:ℝ)•a6.vf (a6.b8 (1-t) z))) t:=hc.congr_of_eventuallyEq (Eventually.of_forall λ_=>rfl);refine hc'.congr_deriv ?_;rw[neg_one_smul,map_neg]
   exact h1.unique h2
  rw[heq];have hcomp:ContDiff ℝ ∞ (λp:ℝ×a6.a7=>a6.b8 (1-p.1) p.2):=a6.w5.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd);exact(((hd.fderiv_right (by simp)).comp hcomp).clm_apply (a6.E5.comp hcomp)).neg.continuous
 have cQ:0<((2*Real.pi)^2:ℝ)⁻¹*L^2*Real.sqrt (volume.real Bp)*Real.sqrt (volume.real Bq):=by
  have h1:0<Real.sqrt (volume.real Bp):=Real.sqrt_pos.mpr (ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 (by positivity)).ne' R4.ne);have h2:0<Real.sqrt (volume.real Bq):=Real.sqrt_pos.mpr (ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 (by positivity)).ne' R3.ne);positivity
 rw[hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff];intro ε hε;let ε':ℝ:=ε/(((2*Real.pi)^2:ℝ)⁻¹*L^2*Real.sqrt (volume.real Bp)*Real.sqrt (volume.real Bq));have kC:0<ε':=div_pos hε cQ;have U9:UniformContinuousOn (Function.uncurry da) (Icc (-1:ℝ) 2×ˢ (Bq×ˢ Bp)):=(isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).uniformContinuousOn_of_continuous aO5.continuousOn;rw[Metric.uniformContinuousOn_iff]at U9;obtain⟨δ,z4,aO6⟩:=U9 ε' kC;filter_upwards [Metric.ball_mem_nhds (0:ℝ) (lt_min z4 (by norm_num:(0:ℝ)<1/2))]with h hh;rw[mem_ball,dist_zero_right,Real.norm_eq_abs]at hh;have kD: |h| <δ:=lt_of_lt_of_le hh (min_le_left _ _)
 have bF: |h| <1/2:=lt_of_lt_of_le hh (min_le_right _ _)
 have aO7 (q p:Engel):‖a (b7+h) (q,p)-a b7 (q,p)-h•da b7 (q,p)‖<=(if q∈Bq∧p∈Bp then ε'*|h| else 0):=by
  by_cases k7:q∈Bq∧p∈Bp
  ·rw[if_pos k7];let g (s:ℝ):ℂ:=a (b7+s) (q,p)-s•da b7 (q,p);have N9:∀s∈uIcc 0 h,HasDerivAt g (da (b7+s) (q,p)-da b7 (q,p)) s:=λs _=>by
    have h0:HasDerivAt (λr=>a r (q,p)) (da (b7+s) (q,p)) (b7+s):=ql hd (b7+s) (q,p);have h1:=h0.scomp s ((hasDerivAt_id s).const_add b7);have h2:=(hasDerivAt_id s).smul_const (da b7 (q,p));rw[one_smul]at h1 h2;exact h1.sub h2
   have H2:∀s∈uIcc 0 h,‖da (b7+s) (q,p)-da b7 (q,p)‖<=ε':=λs hs=>by
    have kr: |s|<=|h|:=by
     rw[uIcc]at hs;rcases le_total 0 h with e5 | e5
     ·rw[min_eq_left e5,max_eq_right e5]at hs;rw[abs_of_nonneg hs.1,abs_of_nonneg e5];exact hs.2
     ·rw[min_eq_right e5,max_eq_left e5]at hs;rw[abs_of_nonpos hs.2,abs_of_nonpos e5];linarith[hs.1]
    have F2:(b7+s,(q,p))∈Icc (-1:ℝ) 2×ˢ (Bq×ˢ Bp):=⟨⟨by linarith[F7.1,(abs_le.mp (kr.trans bF.le)).1],by linarith[F7.2,(abs_le.mp (kr.trans bF.le)).2]⟩,k7⟩;have kE:(b7,(q,p))∈Icc (-1:ℝ) 2×ˢ (Bq×ˢ Bp):=⟨⟨by linarith[F7.1],by linarith[F7.2]⟩,k7⟩;have aO8:dist (b7+s,(q,p)) (b7,(q,p))<δ:=by
     rw[Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Real.dist_eq,add_sub_cancel_left];exact kr.trans_lt kD
    rw[<-dist_eq_norm];exact(aO6 _ F2 _ kE aO8).le
   have C8:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (λs hs=>(N9 s hs).hasDerivWithinAt) H2 (convex_uIcc 0 h) left_mem_uIcc right_mem_uIcc;have he:a (b7+h) (q,p)-a b7 (q,p)-h•da b7 (q,p)=g h-g 0:=by
    simp only[g,add_zero,zero_smul,sub_zero];abel
   rw[he];simpa[Real.norm_eq_abs]using C8
  ·rw[if_neg k7];have qo:q∉Bq∨p∉Bp:=by tauto
   have h1:=ec (b7+h) ⟨by linarith[F7.1,(abs_le.mp bF.le).1],by linarith[F7.2,(abs_le.mp bF.le).2]⟩ (q,p) qo;have h2:=ec b7 ⟨by linarith[F7.1],by linarith[F7.2]⟩ (q,p) qo;rw[h1.1,h2.1,h2.2];simp
 have ks (q:Engel):‖c9 hL (ha (b7+h)) (a9 (b7+h)) q-c9 hL (ha b7) (a9 b7) q-h•c9 hL (m8 b7) (m9 b7) q‖<=Bq.indicator (λ_=>((2*Real.pi)^2:ℝ)⁻¹*L^2*(ε'*|h|)*Real.sqrt (volume.real Bp)) q:=by
  have w3:c9 hL (ha (b7+h)) (a9 (b7+h)) q-c9 hL (ha b7) (a9 b7) q-h•c9 hL (m8 b7) (m9 b7) q=Q6 hL (a5.d7 (e7 L (ha (b7+h))) (d8 L (a9 (b7+h))) q-a5.d7 (e7 L (ha b7)) (d8 L (a9 b7)) q-h•a5.d7 (e7 L (m8 b7)) (d8 L (m9 b7)) q):=by
   simp[c9,map_sub,map_smul]
  rw[w3,ka];by_cases hq:q∈Bq
  ·rw[indicator_of_mem hq];let H8:Lp ℝ 2 (volume:Measure Engel):=indicatorConstLp 2 measurableSet_closedBall R4.ne (ε'*|h|);have ch:‖a5.d7 (e7 L (ha (b7+h))) (d8 L (a9 (b7+h))) q-a5.d7 (e7 L (ha b7)) (d8 L (a9 b7)) q-h•a5.d7 (e7 L (m8 b7)) (d8 L (m9 b7)) q‖<=‖H8‖:=by
    apply Lp.norm_le_norm_of_ae_le;filter_upwards [Lp.coeFn_sub _ (h•a5.d7 (e7 L (m8 b7)) (d8 L (m9 b7)) q),Lp.coeFn_sub (a5.d7 (e7 L (ha (b7+h))) (d8 L (a9 (b7+h))) q) (a5.d7 (e7 L (ha b7)) (d8 L (a9 b7)) q),Lp.coeFn_smul h (a5.d7 (e7 L (m8 b7)) (d8 L (m9 b7)) q),(a5.q5 (e7 L (ha (b7+h))) (d8 L (a9 (b7+h))) q).coeFn_toLp,(a5.q5 (e7 L (ha b7)) (d8 L (a9 b7)) q).coeFn_toLp,(a5.q5 (e7 L (m8 b7)) (d8 L (m9 b7)) q).coeFn_toLp,indicatorConstLp_coeFn (p:=2) (hs:=measurableSet_closedBall) (hμs:=R4.ne) (c:=ε'*|h|)]with p j3 k0 m7 H4 P9 Q2 Q3;rw[j3,Pi.sub_apply,k0,Pi.sub_apply,m7,Pi.smul_apply];unfold a5.d7;rw[H4,P9,Q2,Q3];unfold s0;have R5:Complex.exp (Complex.I*((-(L*∑i:Fin 4,q i*p i):ℝ):ℂ))*starRingEnd ℂ (a (b7+h) (q,p))-Complex.exp (Complex.I*((-(L*∑i:Fin 4,q i*p i):ℝ):ℂ))*starRingEnd ℂ (a b7 (q,p))-h•(Complex.exp (Complex.I*((-(L*∑i:Fin 4,q i*p i):ℝ):ℂ))*starRingEnd ℂ (da b7 (q,p)))=Complex.exp (Complex.I*((-(L*∑i:Fin 4,q i*p i):ℝ):ℂ))*starRingEnd ℂ (a (b7+h) (q,p)-a b7 (q,p)-h•da b7 (q,p)):=by
     rw[map_sub,map_sub,Complex.real_smul,Complex.real_smul,map_mul,Complex.conj_ofReal];ring
    rw[R5,norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul,RCLike.norm_conj];have e5:=aO7 q p;by_cases hp:p∈Bp
    ·rw[if_pos ⟨hq,hp⟩]at e5;rw[indicator_of_mem hp,Real.norm_of_nonneg (by positivity)];exact e5
    ·rw[if_neg (λh'=>hp h'.2)]at e5;rw[indicator_of_notMem hp,norm_zero];exact e5
   have cj:‖H8‖=ε'*|h| *Real.sqrt (volume.real Bp):=by
    unfold H8;rw[norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top,Real.norm_of_nonneg (by positivity),ENNReal.toReal_ofNat,<-Real.sqrt_eq_rpow]
   refine(mul_le_mul_of_nonneg_left ch (by positivity)).trans ?_;rw[cj];ring_nf;exact le_rfl
  ·rw[indicator_of_notMem hq];have w6:a5.d7 (e7 L (ha (b7+h))) (d8 L (a9 (b7+h))) q-a5.d7 (e7 L (ha b7)) (d8 L (a9 b7)) q-h•a5.d7 (e7 L (m8 b7)) (d8 L (m9 b7)) q=0:=by
    apply Lp.ext;filter_upwards [Lp.coeFn_sub _ (h•a5.d7 (e7 L (m8 b7)) (d8 L (m9 b7)) q),Lp.coeFn_sub (a5.d7 (e7 L (ha (b7+h))) (d8 L (a9 (b7+h))) q) (a5.d7 (e7 L (ha b7)) (d8 L (a9 b7)) q),Lp.coeFn_smul h (a5.d7 (e7 L (m8 b7)) (d8 L (m9 b7)) q),(a5.q5 (e7 L (ha (b7+h))) (d8 L (a9 (b7+h))) q).coeFn_toLp,(a5.q5 (e7 L (ha b7)) (d8 L (a9 b7)) q).coeFn_toLp,(a5.q5 (e7 L (m8 b7)) (d8 L (m9 b7)) q).coeFn_toLp,Lp.coeFn_zero ℂ 2 (volume:Measure Engel)]with p j3 k0 m7 H4 P9 Q2 Q3;rw[j3,Pi.sub_apply,k0,Pi.sub_apply,m7,Pi.smul_apply];unfold a5.d7;rw[H4,P9,Q2,Q3,Pi.zero_apply];have h1:=ec (b7+h) ⟨by linarith[F7.1,(abs_le.mp bF.le).1],by linarith[F7.2,(abs_le.mp bF.le).2]⟩ (q,p) (Or.inl hq);have h2:=ec b7 ⟨by linarith[F7.1],by linarith[F7.2]⟩ (q,p) (Or.inl hq);simp[s0,h1.1,h2.1,h2.2]
   rw[w6,norm_zero,mul_zero]
 let M6:Lp ℝ 2 (volume:Measure Engel):=indicatorConstLp 2 measurableSet_closedBall R3.ne (((2*Real.pi)^2:ℝ)⁻¹*L^2*(ε'*|h|)*Real.sqrt (volume.real Bp))
 have kt:‖m4 hL (ha (b7+h)) (a9 (b7+h))-m4 hL (ha b7) (a9 b7)-h•m4 hL (m8 b7) (m9 b7)‖<=‖M6‖:=by
  apply Lp.norm_le_norm_of_ae_le;filter_upwards [Lp.coeFn_sub _ (h•m4 hL (m8 b7) (m9 b7)),Lp.coeFn_sub (m4 hL (ha (b7+h)) (a9 (b7+h))) (m4 hL (ha b7) (a9 b7)),Lp.coeFn_smul h (m4 hL (m8 b7) (m9 b7)),K9 hL (ha (b7+h)) (a9 (b7+h)),K9 hL (ha b7) (a9 b7),K9 hL (m8 b7) (m9 b7),indicatorConstLp_coeFn (p:=2) (hs:=measurableSet_closedBall) (hμs:=R3.ne) (c:=((2*Real.pi)^2:ℝ)⁻¹*L^2*(ε'*|h|)*Real.sqrt (volume.real Bp))]with q J9 P8 ck ku kv kw kx;rw[J9,Pi.sub_apply,P8,Pi.sub_apply,ck,Pi.smul_apply,ku,kv,kw,kx];refine(ks q).trans ?_;rw[Real.norm_of_nonneg (indicator_nonneg (λ_ _=>by positivity) q)]
 refine kt.trans ?_
 have ky:‖M6‖=((2*Real.pi)^2:ℝ)⁻¹*L^2*(ε'*|h|)*Real.sqrt (volume.real Bp)*Real.sqrt (volume.real Bq):=by
  unfold M6;rw[norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top,Real.norm_of_nonneg (by positivity),ENNReal.toReal_ofNat,<-Real.sqrt_eq_rpow]
 rw[ky,Real.norm_eq_abs]
 have aO9:((2*Real.pi)^2:ℝ)⁻¹*L^2*(ε'*|h|)*Real.sqrt (volume.real Bp)*Real.sqrt (volume.real Bq)=ε*|h|:=by
  have hc:ε'*(((2*Real.pi)^2:ℝ)⁻¹*L^2*Real.sqrt (volume.real Bp)*Real.sqrt (volume.real Bq))=ε:=div_mul_cancel₀ _ cQ.ne';linear_combination |h| *hc
 rw[aO9]
lemma cm(i:Fin 4)(n:ℕ){g:ℝ->a6.a7->ℂ} (hg:ContDiff ℝ ∞ (Function.uncurry g)):ContDiff ℝ ∞ (λp:ℝ×a6.a7=>c6.d4 i n (g p.1) p.2):=by
 induction n with
 | zero=>exact hg
 | succ m ih=>
  have heq:(λp:ℝ×a6.a7=>c6.d4 i (m+1) (g p.1) p.2)=λp=>fderiv ℝ (λp':ℝ×a6.a7=>c6.d4 i m (g p'.1) p'.2) p (0,(0,Pi.single i 1)):=by
   funext ⟨t,qp⟩;have hcomp:HasFDerivAt (λz=>c6.d4 i m (g t) z) ((fderiv ℝ (λp':ℝ×a6.a7=>c6.d4 i m (g p'.1) p'.2) (t,qp)).comp (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ a6.a7))) qp:=(ih.differentiable (by simp) (t,qp)).hasFDerivAt.comp qp ((hasFDerivAt_const t qp).prodMk (hasFDerivAt_id qp));change fderiv ℝ (λz=>c6.d4 i m (g t) z) qp (0,Pi.single i 1)=_;rw[hcomp.fderiv];rfl
  rw[heq];exact(ih.fderiv_right (by simp)).clm_apply contDiff_const
lemma qq{g:ℝ->a6.a7->ℂ} (hg:ContDiff ℝ ∞ (Function.uncurry g)) {K:Set a6.a7}(hK:IsCompact K) (aQ:∀t∈Icc (0:ℝ) 1,tsupport (g t)⊆K):∃C:ℝ,0<C∧ ∀(L:ℝ) (hL:0<L) (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (q r:Engel),‖d5 L (g t) q r‖<=C*L^4*a5.c0 (L•(q-r)):=by
 obtain⟨R,hR⟩:=(hK.image continuous_snd).isBounded.subset_closedBall (0:Engel);let B:Set Engel:=closedBall 0 (max R 1);have C7:volume B<⊤:=(isCompact_closedBall _ _).measure_lt_top;have B1:∀t∈Icc (0:ℝ) 1,∀(q p:Engel),p∉B->g t (q,p)=0:=λt ht q p hp=>by
  apply image_eq_zero_of_notMem_tsupport;intro k7;exact hp (closedBall_subset_closedBall (le_max_left R 1) (hR ⟨(q,p),aQ t ht k7,rfl⟩))
 have qr:IsCompact (Icc (0:ℝ) 1×ˢ K):=isCompact_Icc.prod hK;obtain⟨M0,V2⟩:=qr.exists_bound_of_continuousOn hg.continuous.continuousOn;have qs:∀(i:Fin 4) (n:ℕ),ContDiff ℝ ∞ (λp:ℝ×a6.a7=>c6.d4 i n (g p.1) p.2):=λi n=>cm i n hg
 have ed:∀i:Fin 4,∃M:ℝ,0<=M∧ ∀t∈Icc (0:ℝ) 1,∀qp:a6.a7,‖c6.d4 i 8 (g t) qp‖<=M:=by
  intro i;obtain⟨M,hM⟩:=qr.exists_bound_of_continuousOn (qs i 8).continuous.continuousOn;refine⟨max M 0,le_max_right _ _,λt ht qp=>?_⟩;by_cases k7:qp∈K
  ·exact(hM (t,qp) ⟨ht,k7⟩).trans (le_max_left _ _)
  ·have Z9:tsupport (c6.d4 i 8 (g t))⊆K:=by
    have:∀n,tsupport (c6.d4 i n (g t))⊆tsupport (g t):=λn=>by
     induction n with
     | zero=>exact Subset.rfl
     | succ m ih=>exact(c6.ar i _).trans ih
    exact(this 8).trans (aQ t ht)
   have hz:c6.d4 i 8 (g t) qp=0:=image_eq_zero_of_notMem_tsupport (λh=>k7 (Z9 h));rw[hz,norm_zero];exact le_max_right _ _
 choose M8 aP0 kz using ed;let C:ℝ:=((2*Real.pi)^4:ℝ)⁻¹*(2^8*(volume.real B*(max M0 0+∑i:Fin 4,M8 i)))+1;refine⟨C,by unfold C;have:0<=∑i:Fin 4,M8 i:=Finset.sum_nonneg λi _=>aP0 i;positivity,λL hL t ht q r=>?_⟩;have qt:ContDiff ℝ ∞ (g t):=hg.comp (contDiff_const.prodMk contDiff_id);have cn:ContDiff ℝ ∞ (λp:Engel=>g t (q,p)):=qt.comp (contDiff_const.prodMk contDiff_id);have hqc:HasCompactSupport (λp:Engel=>g t (q,p)):=(isCompact_closedBall (0:Engel) (max R 1)).of_isClosed_subset (isClosed_tsupport _) (closure_minimal (λp hp=>by_contra λhn=>hp (B1 t ht q p hn)) isClosed_closedBall);have lA (i:Fin 4) (n:ℕ) (p:Engel):a5.d9 i n (λp'=>g t (q,p')) p=c6.d4 i n (g t) (q,p):=eO i n qt q p;unfold d5;rw[norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)];have E8:(λp:Engel=>Complex.exp (Complex.I*((L*∑i:Fin 4,(q i-r i)*p i:ℝ):ℂ))*g t (q,p))=λp=>Complex.exp (Complex.I*((∑i:Fin 4,(L•(q-r)) i*p i:ℝ):ℂ))*g t (q,p):=by
  funext p;congr 3;apply congrArg Complex.ofReal;simp only[Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Finset.mul_sum];refine Finset.sum_congr rfl λ_ _=>by ring
 rw[E8];have bG:=a5.cP cn hqc (L•(q-r));have kJ:(∫p:Engel,‖g t (q,p)‖)+∑i:Fin 4,∫p:Engel,‖a5.d9 i 8 (λp'=>g t (q,p')) p‖<=volume.real B*(max M0 0+∑i:Fin 4,M8 i):=by
  have qu:(∫p:Engel,‖g t (q,p)‖)<=volume.real B*max M0 0:=by
   rw[<-setIntegral_eq_integral_of_forall_compl_eq_zero (s:=B) (λp hp=>by rw[B1 t ht q p hp,norm_zero])];have hi:IntegrableOn (λp=>‖g t (q,p)‖) B volume:=(cn.continuous.norm).continuousOn.integrableOn_compact (isCompact_closedBall 0 (max R 1));refine(setIntegral_mono_on (g:=λ_=>max M0 0) hi (integrableOn_const C7.ne) measurableSet_closedBall (λp _=>by
     by_cases hm:(q,p)∈K
     ·exact(V2 (t,(q,p)) ⟨ht,hm⟩).trans (le_max_left _ _)
     ·rw[image_eq_zero_of_notMem_tsupport (λh=>hm (aQ t ht h)),norm_zero];exact le_max_right _ _)).trans_eq ?_
   rw[setIntegral_const,smul_eq_mul]
  have hbi (i:Fin 4):(∫p:Engel,‖a5.d9 i 8 (λp'=>g t (q,p')) p‖)<=volume.real B*M8 i:=by
   simp_rw[lA i 8];have Z9:∀p,p∉B->c6.d4 i 8 (g t) (q,p)=0:=λp hp=>by
    apply image_eq_zero_of_notMem_tsupport;intro k7;have h9:tsupport (c6.d4 i 8 (g t))⊆K:=by
     have:∀n,tsupport (c6.d4 i n (g t))⊆tsupport (g t):=λn=>by
      induction n with
      | zero=>exact Subset.rfl
      | succ m ih=>exact(c6.ar i _).trans ih
     exact(this 8).trans (aQ t ht)
    exact hp (closedBall_subset_closedBall (le_max_left R 1) (hR ⟨(q,p),h9 k7,rfl⟩))
   rw[<-setIntegral_eq_integral_of_forall_compl_eq_zero (s:=B) (λp hp=>by rw[Z9 p hp,norm_zero])];have hi:IntegrableOn (λp=>‖c6.d4 i 8 (g t) (q,p)‖) B volume:=(((qs i 8).continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm).continuousOn.integrableOn_compact (isCompact_closedBall _ _);refine(setIntegral_mono_on hi (integrableOn_const C7.ne) measurableSet_closedBall (λp _=>kz i t ht (q,p))).trans_eq ?_;rw[setIntegral_const,smul_eq_mul]
  rw[mul_add,Finset.mul_sum];exact add_le_add qu (Finset.sum_le_sum λi _=>hbi i)
 refine(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bG (by positivity)) (by positivity)).trans ?_;have h1:((2*Real.pi)^4:ℝ)⁻¹*(L^4*(2^8*((∫p:Engel,‖g t (q,p)‖)+∑i:Fin 4,∫p:Engel,‖a5.d9 i 8 (λp'=>g t (q,p')) p‖)*a5.c0 (L•(q-r))))<=((2*Real.pi)^4:ℝ)⁻¹*(L^4*(2^8*(volume.real B*(max M0 0+∑i:Fin 4,M8 i))*a5.c0 (L•(q-r)))):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left kJ (by positivity)) (a5.n2 _)) (by positivity)) (by positivity);refine h1.trans ?_;have D3:0<=L^4*a5.c0 (L•(q-r)):=mul_nonneg (by positivity) (a5.n2 _);unfold C;nlinarith
lemma W3(i:Fin 4){g:ℝ->a6.a7->ℂ}(hg:ContDiff ℝ ∞ (Function.uncurry g)):ContDiff ℝ ∞ (λp:ℝ×a6.a7=>dQ i (g p.1) p.2):=by
 have heq:(λp:ℝ×a6.a7=>dQ i (g p.1) p.2)=λp=>fderiv ℝ (Function.uncurry g) p (0,(Pi.single i 1,0)):=by
  funext ⟨t,qp⟩;have hcomp:HasFDerivAt (g t) ((fderiv ℝ (Function.uncurry g) (t,qp)).comp (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ a6.a7))) qp:=(hg.differentiable (by simp) (t,qp)).hasFDerivAt.comp qp ((hasFDerivAt_const t qp).prodMk (hasFDerivAt_id qp));change fderiv ℝ (g t) qp (Pi.single i 1,0)=_;rw[hcomp.fderiv];rfl
 rw[heq];exact(hg.fderiv_right (by simp)).clm_apply contDiff_const
lemma qv{a:ℝ->a6.a7->ℂ}(ha:ContDiff ℝ ∞ (Function.uncurry a)):ContDiff ℝ ∞ (Function.uncurry λt=>F6 (a t)):=by
 have J6:ContDiff ℝ ∞ (λp:ℝ×a6.a7=>(p.2.1 0:ℂ)):=Complex.ofRealCLM.contDiff.comp (((contDiff_apply ℝ ℝ 0).comp contDiff_fst).comp contDiff_snd);have eU:ContDiff ℝ ∞ (λp:ℝ×a6.a7=>((p.2.1 0^2/2:ℝ):ℂ)):=Complex.ofRealCLM.contDiff.comp (kW.comp contDiff_snd);have lB:ContDiff ℝ ∞ (Function.uncurry λt qp=>
  dQ 1 (a t) qp+(qp.1 0:ℂ)*dQ 2 (a t) qp+((qp.1 0^2/2:ℝ):ℂ)*dQ 3 (a t) qp):=
  ((W3 1 ha).add (J6.mul (W3 2 ha))).add (eU.mul (W3 3 ha))
 exact((W3 0 (g:=λt=>dQ 0 (a t)) (W3 0 ha)).add (((W3 1 lB).add (J6.mul (W3 2 lB))).add (eU.mul (W3 3 lB)))).neg
lemma aP2(a:a6.a7->ℂ):tsupport (F6 a)⊆tsupport a:=by
 refine closure_minimal ?_ (isClosed_tsupport _);intro qp Q5
 by_contra qw
 apply Q5;obtain⟨Y,hY⟩:∃Y:a6.a7->ℂ,Y=λz=>dQ 1 a z+(z.1 0:ℂ)*dQ 2 a z+((z.1 0^2/2:ℝ):ℂ)*dQ 3 a z:=⟨_,rfl⟩;have aP3:tsupport Y⊆tsupport a:=by
  refine closure_minimal ?_ (isClosed_tsupport _);intro z hz;by_contra hnz;have h (i:Fin 4):dQ i a z=0:=image_eq_zero_of_notMem_tsupport (λh=>hnz (ca i _ h));exact hz (by rw[hY];simp only[h,mul_zero,add_zero])
 have kZ:dQ 0 (dQ 0 a) qp=0:=image_eq_zero_of_notMem_tsupport (λh=>qw (ca 0 _ (ca 0 _ h)));have hy (i:Fin 4):dQ i Y qp=0:=image_eq_zero_of_notMem_tsupport (λh=>qw (aP3 (ca i _ h)));simp only[F6,<-hY,kZ,hy,mul_zero,add_zero,neg_zero]
lemma aP5(m:ℕ){a:ℝ->a6.a7->ℂ}(ha:ContDiff ℝ ∞ (Function.uncurry a)):ContDiff ℝ ∞ (Function.uncurry λt=>k5 m (a t)):=by
 have hP:ContDiff ℝ ∞ (λp:ℝ×a6.a7=>
  a6.b9 (p.2.2 1) (p.2.2 2) (p.2.2 3) (p.2.1 0)):=
  V3.comp contDiff_snd
 have hQ:ContDiff ℝ ∞ (λp:ℝ×a6.a7=>p.2.2 2+p.2.1 0*p.2.2 3):=eM.comp contDiff_snd;have m7:ContDiff ℝ ∞ (λp:ℝ×a6.a7=>p.2.2 3):=((contDiff_apply ℝ ℝ 3).comp contDiff_snd).comp contDiff_snd
 match m with
 | 1=>exact(Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul hP).mul hQ)).mul (cm 0 1 ha)
 | 2=>exact(Complex.ofRealCLM.contDiff.comp ((hQ.pow 2).add (m7.mul hP))).mul (cm 0 2 ha)
 | 3=>exact(Complex.ofRealCLM.contDiff.comp (m7.mul hQ)).mul (cm 0 3 ha)
 | 4=>exact(Complex.ofRealCLM.contDiff.comp (eN.comp contDiff_snd)).mul (cm 0 4 ha)
 | 0=>exact contDiff_const
 | n+5=>exact contDiff_const
lemma aP6{f0 f1 f2 f3 f4:Engel->L2}(c1 c2 c3 c4:ℂ) (h0:ContDiff ℝ ∞ f0)(F8:HasCompactSupport f0)(h1:ContDiff ℝ ∞ f1)(u6:HasCompactSupport f1) (h2:ContDiff ℝ ∞ f2)(aA:HasCompactSupport f2)(h3:ContDiff ℝ ∞ f3)(aB:HasCompactSupport f3) (h4:ContDiff ℝ ∞ f4)(aC:HasCompactSupport f4):ContDiff ℝ ∞ (λq=>f0 q+c1•f1 q+c2•f2 q+c3•f3 q+c4•f4 q)∧HasCompactSupport (λq=>f0 q+c1•f1 q+c2•f2 q+c3•f3 q+c4•f4 q):=⟨(((h0.add (h1.const_smul c1)).add (h2.const_smul c2)).add (h3.const_smul c3)).add (h4.const_smul c4),(((F8.add (u6.smul_left (f:=λ_=>c1))).add (aA.smul_left (f:=λ_=>c2))).add (aB.smul_left (f:=λ_=>c3))).add (aC.smul_left (f:=λ_=>c4))⟩
lemma aP7{L:ℝ}(hL:0<L){a:a6.a7->ℂ} (ha:ContDiff ℝ ∞ a)(a9:HasCompactSupport a):∃G:k2.y9,(G:Engel->L2)=ᵐ[volume] B4 hL ha a9:=by
 have hH:ContDiff ℝ ∞ (λqp=>((L^2*a6.j0 qp:ℝ):ℂ)*a qp):=(Complex.ofRealCLM.contDiff.comp ((contDiff_const (c:=L^2)).mul V4)).mul ha;have h:ContDiff ℝ ∞ (B4 hL ha a9)∧HasCompactSupport (B4 hL ha a9):=aP6 (Complex.I*(L:ℂ)) (-1) (-Complex.I/(L:ℂ)) ((1:ℂ)/(L:ℂ)^2) (A1 hL hH a9.mul_left) (Q7 hL hH a9.mul_left) (A1 hL (p7 1 ha) (q2 1 a9)) (Q7 hL (p7 1 ha) (q2 1 a9)) (A1 hL (p7 2 ha) (q2 2 a9)) (Q7 hL (p7 2 ha) (q2 2 a9)) (A1 hL (p7 3 ha) (q2 3 a9)) (Q7 hL (p7 3 ha) (q2 3 a9)) (A1 hL (p7 4 ha) (q2 4 a9)) (Q7 hL (p7 4 ha) (q2 4 a9));obtain⟨p5,hcomp⟩:=h;generalize B4 hL ha a9=f at p5 hcomp ⊢;have k7:MemLp f 2 volume:=p5.continuous.memLp_of_hasCompactSupport hcomp;exact⟨k7.toLp f,k7.coeFn_toLp⟩
lemma bH{L:ℝ}(hL:0<L){g:a6.a7->ℂ}(hg:ContDiff ℝ ∞ g) (l4:HasCompactSupport g)(q:Engel)(u:L2):Integrable (λr=>d5 L g q r*u r) volume:=by
 refine(MeasureTheory.L2.integrable_inner (𝕜:=ℂ) (c9 hL hg l4 q) u).congr ?_;filter_upwards [u5 hL hg l4 q]with r hr;rw[hr,RCLike.inner_apply',Z6]
lemma ee(L:ℝ){g:a6.a7->ℂ}(hg:ContDiff ℝ ∞ g) (l4:HasCompactSupport g)(q r:Engel):Integrable (λp:Engel=>Complex.exp (Complex.I*((L*∑i:Fin 4,(q i-r i)*p i:ℝ):ℂ))*g (q,p)) volume:=by
 have aD:HasCompactSupport (λp:Engel=>g (q,p)):=(l4.image continuous_snd).of_isClosed_subset (isClosed_tsupport _) (closure_minimal (λp hp=>⟨(q,p),subset_closure hp,rfl⟩) (l4.image continuous_snd).isClosed);have hc:Continuous λp:Engel=>Complex.exp (Complex.I*((L*∑i:Fin 4,(q i-r i)*p i:ℝ):ℂ)):=by
  fun_prop
 exact(hc.mul (hg.continuous.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport aD.mul_left
lemma qx(L:ℝ)(c1 c2 c3 c4:ℂ){F f1 f2 f3 f4:a6.a7->ℂ} (h1:ContDiff ℝ ∞ f1)(u6:HasCompactSupport f1)(h2:ContDiff ℝ ∞ f2)(aA:HasCompactSupport f2) (h3:ContDiff ℝ ∞ f3)(aB:HasCompactSupport f3)(h4:ContDiff ℝ ∞ f4)(aC:HasCompactSupport f4) (q:Engel)(hF:∀p,F (q,p)=c1*f1 (q,p)+c2*f2 (q,p)+c3*f3 (q,p)+c4*f4 (q,p))(r:Engel):d5 L F q r=c1*d5 L f1 q r+c2*d5 L f2 q r+c3*d5 L f3 q r+c4*d5 L f4 q r:=by
 unfold d5;have i1:=ee L h1 u6 q r;have i2:=ee L h2 aA q r;have i3:=ee L h3 aB q r;have i4:=ee L h4 aC q r;obtain⟨E,hE⟩:∃E:Engel->ℂ,E=λp=>Complex.exp (Complex.I*((L*∑i:Fin 4,(q i-r i)*p i:ℝ):ℂ)):=⟨_,rfl⟩;have hEp (p:Engel):Complex.exp (Complex.I*((L*∑i:Fin 4,(q i-r i)*p i:ℝ):ℂ))=E p:=by rw[hE]
 simp only[hEp]at i1 i2 i3 i4 ⊢;have e2:Integrable (λp=>c1*(E p*f1 (q,p))+c2*(E p*f2 (q,p))) volume:=(i1.const_mul c1).add (i2.const_mul c2);have e3:Integrable (λp=>c1*(E p*f1 (q,p))+c2*(E p*f2 (q,p))+c3*(E p*f3 (q,p))) volume:=e2.add (i3.const_mul c3);have h:(∫p,E p*F (q,p))=c1*(∫p,E p*f1 (q,p))+c2*(∫p,E p*f2 (q,p))+c3*(∫p,E p*f3 (q,p))+c4*∫p,E p*f4 (q,p):=by
  rw[<-integral_const_mul,<-integral_const_mul,<-integral_const_mul,<-integral_const_mul,<-integral_add (i1.const_mul c1) (i2.const_mul c2),<-integral_add e2 (i3.const_mul c3),<-integral_add e3 (i4.const_mul c4)];refine integral_congr_ae (ae_of_all _ λp=>?_);simp only[hF];ring
 rw[h];simp only[Complex.real_smul];ring
lemma qy{L:ℝ}(hL:0<L)(c1 c2 c3 c4:ℂ){F f1 f2 f3 f4:a6.a7->ℂ} (h:ContDiff ℝ ∞ F)(hc:HasCompactSupport F) (h1:ContDiff ℝ ∞ f1)(u6:HasCompactSupport f1)(h2:ContDiff ℝ ∞ f2)(aA:HasCompactSupport f2) (h3:ContDiff ℝ ∞ f3)(aB:HasCompactSupport f3)(h4:ContDiff ℝ ∞ f4)(aC:HasCompactSupport f4) (q:Engel)(hF:∀p,F (q,p)=c1*f1 (q,p)+c2*f2 (q,p)+c3*f3 (q,p)+c4*f4 (q,p))(u:L2):inner ℂ (c9 hL h hc q) u=c1*inner ℂ (c9 hL h1 u6 q) u+c2*inner ℂ (c9 hL h2 aA q) u+c3*inner ℂ (c9 hL h3 aB q) u+c4*inner ℂ (c9 hL h4 aC q) u:=by
 have i1:=(bH hL h1 u6 q u).const_mul c1;have i2:=(bH hL h2 aA q u).const_mul c2;have i3:=(bH hL h3 aB q u).const_mul c3;have i4:=(bH hL h4 aC q u).const_mul c4;have e2:Integrable (λr=>c1*(d5 L f1 q r*u r)+c2*(d5 L f2 q r*u r)) volume:=i1.add i2;have e3:Integrable (λr=>c1*(d5 L f1 q r*u r)+c2*(d5 L f2 q r*u r)+c3*(d5 L f3 q r*u r)) volume:=e2.add i3;simp only[D7];rw[<-integral_const_mul,<-integral_const_mul,<-integral_const_mul,<-integral_const_mul,<-integral_add i1 i2,<-integral_add e2 i3,<-integral_add e3 i4];refine integral_congr_ae (ae_of_all _ λr=>?_);simp only[qx L c1 c2 c3 c4 h1 u6 h2 aA h3 aB h4 aC q hF r];ring
lemma aP9(L:ℝ){a:a6.a7->ℂ}(ha:ContDiff ℝ ∞ a)(qp:a6.a7):V6 L a qp=1*(((L^2*a6.j0 qp:ℝ):ℂ)*a qp)+-(Complex.I*(L:ℂ))*-(fderiv ℝ a qp (a6.vf qp))+-(Complex.I*(L:ℂ))*k5 1 a qp+1*F6 a qp:=by
 rw[aL1 L ha qp,aO3 ha qp];ring
lemma aQ0{l KD KH K1 K2 K3 K4 KR Kl U:ℂ}(hl:l≠0) (h:Kl=1*KH+-(Complex.I*l)*KD+-(Complex.I*l)*K1+1*KR):KD*U+(Complex.I/l)*((KH+(-Complex.I*l)*K1+(-1:ℂ)*K2+(Complex.I/l)*K3+((1:ℂ)/l^2)*K4)*U-Kl*U)=((Complex.I/l)*(-KR-K2)+(-1/l^2)*K3+(Complex.I/l^3)*K4)*U:=by
 have hk:(Complex.I/l)*(Complex.I*l)=-1:=by
  rw[div_mul_eq_mul_div,div_eq_iff hl];linear_combination l*Complex.I_sq
 have hi:(Complex.I/l)*(Complex.I/l)=-1/l^2:=by
  rw[div_mul_div_comm,Complex.I_mul_I,sq]
 have hj:(Complex.I/l)*((1:ℂ)/l^2)=Complex.I/l^3:=by
  rw[div_mul_div_comm,mul_one,<-pow_succ']
 rw[h];linear_combination KD*U*hk+K3*U*hi+K4*U*hj
lemma aQ1{L e CL C2 C3 C4:ℝ}{KR K2 K3 K4:ℂ}(co:1<=L)(he:0<=e) (h3:0<C3)(h4:0<C4)(bL:‖KR‖<=CL*L^4*e)(b2:‖K2‖<=C2*L^4*e) (b3:‖K3‖<=C3*L^4*e)(b4:‖K4‖<=C4*L^4*e):‖(Complex.I/(L:ℂ))*(-KR-K2)+(-1/(L:ℂ)^2)*K3+(Complex.I/(L:ℂ)^3)*K4‖<=L^3*((CL+C2+C3+C4)*e):=by
 have hL:0<L:=by linarith
 have t1:‖(Complex.I/(L:ℂ))*(-KR-K2)‖<=(CL+C2)*L^3*e:=by
  rw[norm_mul,norm_div,Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg hL.le,div_mul_eq_mul_div,one_mul,div_le_iff₀ hL];have:=norm_sub_le (-KR) K2;rw[norm_neg]at this;linarith
 have t3:‖(-1/(L:ℂ)^2)*K3‖<=C3*L^3*e:=by
  rw[norm_mul,norm_div,norm_neg,norm_one,norm_pow,Complex.norm_real,Real.norm_of_nonneg hL.le,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)];have:=mul_le_mul_of_nonneg_left co (by positivity:0<=C3*e*L^4);linarith
 have t4:‖(Complex.I/(L:ℂ)^3)*K4‖<=C4*L^3*e:=by
  rw[norm_mul,norm_div,Complex.norm_I,norm_pow,Complex.norm_real,Real.norm_of_nonneg hL.le,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)];have:=mul_le_mul_of_nonneg_left (one_le_pow₀ co:1<=L^2) (by positivity:0<=C4*e*L^4);linarith
 refine(norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_);linarith
lemma aQ2{Z:Engel->ℝ}(hZ:Continuous Z)(h0:∀z,0<=Z z)(h1:∀z,Z z<=1) (hi:Integrable Z volume){L:ℝ}(hL:0<L)(q:Engel)(u:L2):Integrable (λr=>Z (L•(q-r))*‖u r‖) volume:=by
 have hc:Continuous λr=>Z (L•(q-r)):=hZ.comp (by fun_prop)
 have bl:Integrable (λr=>Z (L•(q-r))) volume:=((integrable_comp_smul_iff volume Z hL.ne').mpr hi).comp_sub_left q;have h2:MemLp (λr=>Z (L•(q-r))) 2 volume:=(memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr (bl.mono' (hc.norm.pow 2).aestronglyMeasurable (ae_of_all _ λr=>by
    rw[norm_pow,norm_norm,Real.norm_of_nonneg (h0 _)];nlinarith[h0 (L•(q-r)),h1 (L•(q-r))]))
 exact h2.integrable_mul (Lp.memLp u).norm
lemma aQ3{L:ℝ}(hL:0<L)(C:ℝ)(q:Engel)(u:L2):Integrable (λr=>k2.z1 (λz=>C*a5.c0 z) L q r*‖u r‖) volume:=by
 refine((aQ2 a5.F0 a5.n2 a5.pA a5.ao hL q u).const_mul (L^3*C)).congr (ae_of_all _ λr=>?_);simp only[k2.z1];ring
lemma aQ4{L:ℝ}(hL:0<L)(co:1<=L){a:a6.a7->ℂ} (ha:ContDiff ℝ ∞ a)(a9:HasCompactSupport a) (m8:ContDiff ℝ ∞ (λz=>-(fderiv ℝ a z (a6.vf z)))) (m9:HasCompactSupport (λz=>-(fderiv ℝ a z (a6.vf z)))) (hr:ContDiff ℝ ∞ (F6 a)) (lC:HasCompactSupport (F6 a)) {CL C2 C3 C4:ℝ} (h3:0<C3) (h4:0<C4) (q:Engel) (bL:∀r,‖d5 L (F6 a) q r‖<=CL*L^4*a5.c0 (L•(q-r))) (b2:∀r,‖d5 L (k5 2 a) q r‖<=C2*L^4*a5.c0 (L•(q-r))) (b3:∀r,‖d5 L (k5 3 a) q r‖<=C3*L^4*a5.c0 (L•(q-r))) (b4:∀r,‖d5 L (k5 4 a) q r‖<=C4*L^4*a5.c0 (L•(q-r))) (u:L2):‖inner ℂ (c9 hL m8 m9 q) u+(Complex.I/(L:ℂ))*(inner ℂ (B4 hL ha a9 q) u-inner ℂ (c9 hL (bC L ha) (bD L a9) q) u)‖<=∫r,k2.z1 (λz=>(CL+C2+C3+C4)*a5.c0 z) L q r*‖u r‖:=by
 have hH:ContDiff ℝ ∞ (λqp=>((L^2*a6.j0 qp:ℝ):ℂ)*a qp):=(Complex.ofRealCLM.contDiff.comp ((contDiff_const (c:=L^2)).mul V4)).mul ha;have U7:(λr=>starRingEnd ℂ (B2 L a q r)*u r)=ᵐ[volume] λr=>inner ℂ (B4 hL ha a9 q r) (u r):=by
  filter_upwards [eZ hL ha a9 q]with r hr;rw[hr,RCLike.inner_apply']
 have lD:inner ℂ (B4 hL ha a9 q) u=∫r,starRingEnd ℂ (B2 L a q r)*u r:=by
  rw[MeasureTheory.L2.inner_def];exact(integral_congr_ae U7).symm
 have bI:Integrable (λr=>starRingEnd ℂ (B2 L a q r)*u r) volume:=(MeasureTheory.L2.integrable_inner (𝕜:=ℂ) (B4 hL ha a9 q) u).congr U7.symm;have hiD:=bH hL m8 m9 q u;have qz:=bH hL (bC L ha) (bD L a9) q u;have aQ6:Integrable (λr=>(Complex.I/(L:ℂ))*(starRingEnd ℂ (B2 L a q r)*u r-d5 L (V6 L a) q r*u r)) volume:=(bI.sub qz).const_mul _;rw[D7,lD,D7,<-integral_sub bI qz,<-integral_const_mul,<-integral_add hiD aQ6];refine norm_integral_le_of_norm_le (aQ3 hL _ q u) (ae_of_all _ λr=>?_);rw[kj hL ha a9 q r,aQ0 (Complex.ofReal_ne_zero.mpr hL.ne') (qx L 1 _ _ 1 hH a9.mul_left m8 m9 (p7 1 ha) (q2 1 a9) hr lC q (λp=>aP9 L ha (q,p)) r),norm_mul];exact mul_le_mul_of_nonneg_right (aQ1 co (a5.n2 _) h3 h4 (bL r) (b2 r) (b3 r) (b4 r)) (norm_nonneg _)
lemma aQ7{A:b5}(hg:p4 A){a:ℝ->a6.a7->ℂ} (hu:ContDiff ℝ ∞ (Function.uncurry a)){K:Set a6.a7}(hK:IsCompact K) (hs:∀t∈Icc (0:ℝ) 1,tsupport (a t)⊆K)(ha:∀t,ContDiff ℝ ∞ (a t)) (a9:∀t,HasCompactSupport (a t)) (m8:∀t,ContDiff ℝ ∞ (λz=>-(fderiv ℝ (a t) z (a6.vf z)))) (m9:∀t,HasCompactSupport (λz=>-(fderiv ℝ (a t) z (a6.vf z)))) (aQ8:∀(L:ℝ) (hL:0<L),∀t∈Icc (0:ℝ) 1,HasDerivAt (λs=>m4 hL (ha s) (a9 s)) (m4 hL (m8 t) (m9 t)) t):A.t8 (λk t=>f9 (show(0:ℝ)<4^k by positivity) (ha t) (a9 t)):=by
 have sA (t:ℝ):tsupport (F6 (a t))⊆tsupport (a t):=aP2 (a t);have hr (t:ℝ):ContDiff ℝ ∞ (F6 (a t)):=(qv hu).comp (contDiff_const.prodMk contDiff_id);have lC (t:ℝ):HasCompactSupport (F6 (a t)):=(a9 t).of_isClosed_subset (isClosed_tsupport _) (sA t);obtain⟨CL,hCL,aQ9⟩:=qq (qv hu) hK (λt ht=>(sA t).trans (hs t ht));have lE (m:ℕ):=qq (aP5 m hu) hK (λt ht=>(kh m (a t)).trans (hs t ht));obtain⟨C2,lF,lG⟩:=lE 2;obtain⟨C3,sB,lH⟩:=lE 3;obtain⟨C4,sC,lI⟩:=lE 4;have sD:0<CL+C2+C3+C4:=by linarith
 have aR0:0< ∫z:Engel,a5.c0 z:=integral_pos_of_integrable_nonneg_nonzero a5.F0 a5.ao a5.n2 (a5.jy 0).ne';have hp (k:ℕ):(0:ℝ)<4^k:=by positivity
 choose G sE using λ(k:ℕ) (t:ℝ)=>aP7 (hp k) (ha t) (a9 t);refine k2.vz (K:=λk t=>m4 (hp k) (ha t) (a9 t)) (D:=λk t=>m4 (hp k) (m8 t) (m9 t)) (G:=G) (f:=λk t=>c9 (hp k) (ha t) (a9 t)) hg (mul_pos sD aR0) ?_;refine Eventually.of_forall λk t ht=>?_;have hL:=hp k;refine⟨aQ8 _ hL t ht,K9 hL (ha t) (a9 t),A1 hL (ha t) (a9 t),Q7 hL (ha t) (a9 t),?_,k2.z1 (λz=>(CL+C2+C3+C4)*a5.c0 z) (4^k),?_,λu=>?_⟩
 ·filter_upwards [sE k t]with q hq;rw[hq];exact qk hL (ha t) (a9 t) q
 ·have hs:=k2.mx (Z:=λz=>(CL+C2+C3+C4)*a5.c0 z) (continuous_const.mul a5.F0) (λz=>mul_nonneg sD.le (a5.n2 z)) (a5.ao.const_mul _) hL;rwa [integral_const_mul]at hs
 ·filter_upwards [K9 hL (m8 t) (m9 t),sE k t]with q hqD hqG;show ‖inner ℂ ((m4 hL (m8 t) (m9 t):Engel->L2) q) u+(Complex.I/((4^k:ℝ):ℂ))*(inner ℂ ((G k t:Engel->L2) q) u-s3 (λy=>inner ℂ (c9 hL (ha t) (a9 t) y) u) q)‖<=_;rw[hqD,hqG,aK9 hL (ha t) (a9 t) u q];exact aQ4 hL (one_le_pow₀ (by norm_num)) (ha t) (a9 t) (m8 t) (m9 t) (hr t) (lC t) sB sC q (aQ9 _ hL t ht q) (lG _ hL t ht q) (lH _ hL t ht q) (lI _ hL t ht q) u
lemma aR3{A:b5}(hg:p4 A) {d:a6.a7->ℂ}(hd:ContDiff ℝ ∞ d)(e8:HasCompactSupport d):
 let a (t:ℝ) (z:a6.a7):ℂ:=d (a6.b8 (1-t) z);let ha (t:ℝ):ContDiff ℝ ∞ (a t):=hd.comp (a6.w5.comp (contDiff_const.prodMk contDiff_id))
 let a9 (t:ℝ):HasCompactSupport (a t):=by
  refine IsCompact.of_isClosed_subset (e8.image (a6.w5.continuous.comp ((continuous_const (y:=-(1-t))).prodMk continuous_id))) (isClosed_tsupport _) (closure_minimal (λz hz=>?_) (e8.image (a6.w5.continuous.comp ((continuous_const (y:=-(1-t))).prodMk continuous_id))).isClosed);refine⟨a6.b8 (1-t) z,subset_closure hz,?_⟩;change a6.b8 (-(1-t)) (a6.b8 (1-t) z)=z;exact a6.ab _ _
 A.t8 (λk t=>f9 (show(0:ℝ)<4^k by positivity) (ha t) (a9 t)):=by
 intro a ha a9;have m8 (t:ℝ):ContDiff ℝ ∞ (λz=>-(fderiv ℝ (a t) z (a6.vf z))):=(((ha t).fderiv_right (by simp)).clm_apply a6.E5).neg
 have m9 (t:ℝ):HasCompactSupport (λz=>-(fderiv ℝ (a t) z (a6.vf z))):=by
  refine(a9 t).of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport _));intro z hz;by_contra hn;exact hz (by simp[fderiv_of_notMem_tsupport ℝ hn])
 have E7:IsCompact ((Function.uncurry a6.b8) '' (Icc (-2:ℝ) 2×ˢ tsupport d)):=(isCompact_Icc.prod e8).image a6.w5.continuous;refine aQ7 hg (a:=a) (hd.comp (a6.w5.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd))) E7 (λt ht=>closure_minimal ?_ E7.isClosed) ha a9 m8 m9 (λL hL t ht=>aO4 hL hd e8 t ht);intro z hz;refine⟨(t-1,a6.b8 (1-t) z),⟨⟨by linarith[ht.1],by linarith[ht.2]⟩,subset_closure hz⟩,?_⟩;change a6.b8 (t-1) (a6.b8 (1-t) z)=z;rw[show t-1=-(1-t) by ring];exact a6.ab _ _
lemma aR4{A:b5}{Q0 Q1:b5.E3} (h0:A.t8 Q0)(h1:A.t8 Q1):A.t8 (λk t=>Q0 k t+(((4:ℝ)^k:ℂ)⁻¹)•Q1 k t):=by
 obtain⟨M0,D0,V2,he0⟩:=h0;obtain⟨M1,D1,F3,cJ⟩:=h1;refine⟨M0+M1,λk t=>D0 k t+(((4:ℝ)^k:ℂ)⁻¹)•D1 k t,by linarith,?_⟩;filter_upwards [he0,cJ]with k sF sG;have hLk:(0:ℝ)<4^k:=by positivity
 have aR6:(1:ℝ)<=4^k:=one_le_pow₀ (by norm_num);have dX:(((4:ℝ)^k:ℂ)⁻¹)=algebraMap ℝ ℂ (((4:ℝ)^k)⁻¹):=by simp
 refine⟨λt ht=>?_,λt ht a b hab=>?_⟩
 ·have Y8:=sF.1 t ht;have B9:=sG.1 t ht;have Z4:(λs=>(Q0 k s+(((4:ℝ)^k:ℂ)⁻¹)•Q1 k s).restrictScalars ℝ)=λs=>(Q0 k s).restrictScalars ℝ+(((4:ℝ)^k)⁻¹:ℝ)•(Q1 k s).restrictScalars ℝ:=by
   funext s;refine ContinuousLinearMap.ext λu=>?_;change Q0 k s u+(((4:ℝ)^k:ℂ)⁻¹)•Q1 k s u=Q0 k s u+(((4:ℝ)^k)⁻¹:ℝ)•Q1 k s u;rw[dX,algebraMap_smul]
  rw[Z4];have aR7:(D0 k t+(((4:ℝ)^k:ℂ)⁻¹)•D1 k t).restrictScalars ℝ=(D0 k t).restrictScalars ℝ+(((4:ℝ)^k)⁻¹:ℝ)•(D1 k t).restrictScalars ℝ:=by
   refine ContinuousLinearMap.ext λu=>?_;change D0 k t u+(((4:ℝ)^k:ℂ)⁻¹)•D1 k t u=D0 k t u+(((4:ℝ)^k)⁻¹:ℝ)•D1 k t u;rw[dX,algebraMap_smul]
  rw[aR7];exact Y8.add (B9.const_smul (((4:ℝ)^k)⁻¹:ℝ))
 ·obtain⟨d0,Y8,qu⟩:=sF.2 t ht a b hab;obtain⟨d1,B9,di⟩:=sG.2 t ht a b hab;refine⟨d0+(((4:ℝ)^k:ℂ)⁻¹)•d1,?_,?_⟩
  ·simp only[add_apply,smul_apply];rw[b5.p3,show Q0 k t a+(((4:ℝ)^k:ℂ)⁻¹)•Q1 k t a+(d0+(((4:ℝ)^k:ℂ)⁻¹)•d1)=(Q0 k t a+d0)+(((4:ℝ)^k:ℂ)⁻¹)•(Q1 k t a+d1) by module,map_add,map_smul,map_add,map_smul,show A.T (A.T (Q0 k t a+d0))=Q0 k t a from Y8,show A.T (A.T (Q1 k t a+d1))=Q1 k t a from B9]
  ·simp only[add_apply,smul_apply];have cp:D0 k t a+(((4:ℝ)^k:ℂ)⁻¹)•D1 k t a+(Complex.I/(((4:ℝ)^k:ℝ):ℂ))•(Q0 k t b+(((4:ℝ)^k:ℂ)⁻¹)•Q1 k t b-(d0+(((4:ℝ)^k:ℂ)⁻¹)•d1))=(D0 k t a+(Complex.I/(((4:ℝ)^k:ℝ):ℂ))•(Q0 k t b-d0))+(((4:ℝ)^k:ℂ)⁻¹)•(D1 k t a+(Complex.I/(((4:ℝ)^k:ℝ):ℂ))•(Q1 k t b-d1)):=by
    module
   rw[cp];refine(norm_add_le _ _).trans ?_;rw[norm_smul,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg (by norm_num:(0:ℝ)<=4)];have t9:((4:ℝ)^k)⁻¹*‖D1 k t a+(Complex.I/(((4:ℝ)^k:ℝ):ℂ))•(Q1 k t b-d1)‖<=M1/(4:ℝ)^k*‖a‖:=by
    refine(mul_le_mul_of_nonneg_left di (by positivity)).trans ?_;exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ aR6)
   rw[add_div,add_mul];linarith
end pV
open OMA.S_arxiv_2610_08976 bQ dB
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff ENNReal Topology Real
noncomputable section
namespace sH
open pV
def j6 (qp:a6.a7):ℝ:=(1+a6.j0 qp)⁻¹
lemma sI(qp:a6.a7):0<j6 qp:=by
 unfold j6;exact inv_pos.mpr (by linarith[a6.X7 qp])
lemma sJ(qp:a6.a7):j6 qp<=1:=by
 unfold j6;exact inv_le_one_of_one_le₀ (by linarith[a6.X7 qp])
lemma H9:ContDiff ℝ ∞ j6:=(contDiff_const.add V4).inv (λqp=>ne_of_gt (by linarith[a6.X7 qp]))
lemma sK(x:ℝ):c6.Z1 x=k6 x:=rfl
lemma aR8(qp:a6.a7):c6.l0 (j6 qp)=(k6 (a6.j0 qp):ℂ):=by
 unfold c6.l0 j6;set E:ℝ:=a6.j0 qp;have hE:0<=E:=a6.X7 qp;by_cases h:E<=3
 ·have Y2:(1:ℝ)/4<=(1+E)⁻¹:=by
   rw[le_inv_comm₀ (by norm_num) (by linarith)];linarith
  rw[if_pos Y2,inv_inv,add_sub_cancel_left,sK]
 ·push Not at h
  have q8:(1+E)⁻¹<1/4:=by
   rw[inv_lt_comm₀ (by linarith) (by norm_num)];linarith
  rw[if_neg (not_le.mpr q8)]
  have h0:k6 E=0:=by
   apply k6.zero_of_le_dist;change(1/4:ℝ)<=dist _ _;rw[Real.dist_eq,abs_of_nonneg (by linarith)];linarith
  simp[h0]
lemma aR9(x:X):c6.l0 x.val=(b5.p9 x:ℂ):=by
 unfold c6.l0 b5.p9;change(if 1/4<=x.val then(c6.Z1 (x.val⁻¹-1):ℂ)else 0)=(k6 ((max x.val (1/4))⁻¹-1):ℂ);by_cases h:1/4<=x.val
 ·rw[if_pos h,max_eq_left h,sK]
 ·rw[if_neg h,max_eq_right (not_le.mp h).le];have h0:k6 ((1/4:ℝ)⁻¹-1)=0:=by
   apply k6.zero_of_le_dist;change(1/4:ℝ)<=dist _ _;rw[Real.dist_eq];norm_num
  rw[h0];simp
lemma aS0(t:ℝ):‖Complex.exp (Complex.I*(t:ℂ))-1‖<=|t|:=by
 have hd:∀s:ℝ,HasDerivAt (λr:ℝ=>Complex.exp (Complex.I*(r:ℂ))) (Complex.exp (Complex.I*(s:ℂ))*Complex.I) s:=λs=>
  (Complex.hasDerivAt_exp (Complex.I*(s:ℂ))).comp s (by simpa using(Complex.ofRealCLM.hasDerivAt (x:=s)).const_mul Complex.I)
 have hb:∀s∈uIcc 0 t,‖Complex.exp (Complex.I*(s:ℂ))*Complex.I‖<=1:=λs _=>by
  rw[norm_mul,Complex.norm_exp_I_mul_ofReal,Complex.norm_I,mul_one]
 have C8:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (λs _=>(hd s).hasDerivWithinAt) hb (convex_uIcc 0 t) left_mem_uIcc right_mem_uIcc;simpa[Real.norm_eq_abs]using C8
lemma sL(θ:ℝ):‖Complex.exp (Complex.I*(θ:ℂ))-1-Complex.I*(θ:ℂ)‖<=θ^2:=by
 let g (t:ℝ):ℂ:=Complex.exp (Complex.I*(t:ℂ))-1-Complex.I*(t:ℂ);have N9:∀t:ℝ,HasDerivAt g (Complex.I*(Complex.exp (Complex.I*(t:ℂ))-1)) t:=by
  intro t;have h1:HasDerivAt (λs:ℝ=>Complex.I*(s:ℂ)) Complex.I t:=by
   simpa using(Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul Complex.I
  have h2:HasDerivAt (λs:ℝ=>Complex.exp (Complex.I*(s:ℂ))) (Complex.exp (Complex.I*(t:ℂ))*Complex.I) t:=(Complex.hasDerivAt_exp (Complex.I*(t:ℂ))).comp t h1;have h3:=(h2.sub (hasDerivAt_const t (1:ℂ))).sub h1;refine h3.congr_deriv ?_;ring
 have H2:∀t∈uIcc 0 θ,‖Complex.I*(Complex.exp (Complex.I*(t:ℂ))-1)‖<=|θ|:=by
  intro t ht;rw[norm_mul,Complex.norm_I,one_mul];refine(aS0 t).trans ?_;rw[uIcc]at ht;rcases le_total 0 θ with e5 | e5
  ·rw[min_eq_left e5,max_eq_right e5]at ht;rw[abs_of_nonneg ht.1,abs_of_nonneg e5];exact ht.2
  ·rw[min_eq_right e5,max_eq_left e5]at ht;rw[abs_of_nonpos ht.2,abs_of_nonpos e5];linarith[ht.1]
 have C8:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (λt _=>(N9 t).hasDerivWithinAt) H2 (convex_uIcc 0 θ) left_mem_uIcc right_mem_uIcc;simp only[g,Complex.ofReal_zero,mul_zero,Complex.exp_zero,sub_self,sub_zero,Real.norm_eq_abs,<-sq,sq_abs]at C8;exact C8
lemma aS1(i:Fin 4)(n:ℕ)(c:ℂ){F:a6.a7->ℂ} (hF:ContDiff ℝ ∞ F)(qp:a6.a7):c6.d4 i n (λz=>c*F z) qp=c*c6.d4 i n F qp:=by
 induction n generalizing qp with
 | zero=>rfl
 | succ m ih=>
  have p5:ContDiff ℝ ∞ (c6.d4 i m F):=by
   clear ih qp
   induction m with
   | zero=>exact hF
   | succ k ihk=>exact c6.V0 i ihk
  change c6.p6 i (c6.d4 i m (λz=>c*F z)) qp=_;rw[show c6.d4 i m (λz=>c*F z)=λz=>c*c6.d4 i m F z from funext ih];exact c6.pL i c p5 qp
lemma aS2(i:Fin 4)(n:ℕ){ι:Type*}(s:Finset ι){F:ι->a6.a7->ℂ} (hF:∀r∈s,ContDiff ℝ ∞ (F r))(qp:a6.a7):c6.d4 i n (λz=>∑r∈s,F r z) qp=∑r∈s,c6.d4 i n (F r) qp:=by
 induction n generalizing qp with
 | zero=>rfl
 | succ m ih=>
  have p5 (r:ι) (hr:r∈s):ContDiff ℝ ∞ (c6.d4 i m (F r)):=by
   clear ih qp
   induction m with
   | zero=>exact hF r hr
   | succ k ihk=>exact c6.V0 i ihk
  change c6.p6 i (c6.d4 i m (λz=>∑r∈s,F r z)) qp=_;rw[show c6.d4 i m (λz=>∑r∈s,F r z)=λz=>∑r∈s,c6.d4 i m (F r) z from funext ih];exact c6.pK i s p5 qp
lemma ef(m:ℕ)(F2:1<=m)(hm4:m<=4) {F:a6.a7->ℂ}(hF:ContDiff ℝ ∞ F)(j4:HasCompactSupport F):∃C:ℝ,0<=C∧ ∀(L:ℝ) (hL:0<L) (σ:ℝ) (q r:Engel),‖d5 L (k5 m (λz=>F z*Complex.exp (2*Real.pi*Complex.I*σ*j6 z))) q r‖<=C*(1+|σ|)^12*L^4*a5.c0 (L•(q-r)):=by
 obtain⟨R,hR⟩:=(j4.image continuous_snd).isBounded.subset_closedBall (0:Engel);let B:Set Engel:=closedBall 0 (max R 1);have C7:volume B<⊤:=(isCompact_closedBall _ _).measure_lt_top;obtain⟨g,hg,heq⟩:=c6.pM 0 m hF H9;let coeff (qp:a6.a7):ℂ:=
  let P:=a6.b9 (qp.2 1) (qp.2 2) (qp.2 3) (qp.1 0);let Q:=qp.2 2+qp.1 0*qp.2 3
  match m with
  | 1=>((2*P*Q:ℝ):ℂ)
  | 2=>((Q^2+qp.2 3*P:ℝ):ℂ)
  | 3=>((qp.2 3*Q:ℝ):ℂ)
  | 4=>((qp.2 3^2/4:ℝ):ℂ)
  | _=>0
 have aS3:ContDiff ℝ ∞ coeff:=by
  have hP:=V3;have hQ:=eM;have m7:ContDiff ℝ ∞ (λqp:a6.a7=>qp.2 3):=(contDiff_apply ℝ ℝ 3).comp contDiff_snd;unfold coeff
  match m with
  | 1=>exact Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul hP).mul hQ)
  | 2=>exact Complex.ofRealCLM.contDiff.comp ((hQ.pow 2).add (m7.mul hP))
  | 3=>exact Complex.ofRealCLM.contDiff.comp (m7.mul hQ)
  | 4=>exact Complex.ofRealCLM.contDiff.comp eN
  | 0=>exact contDiff_const
  | n+5=>exact contDiff_const
 let cg (r:Fin (m+1)) (qp:a6.a7):ℂ:=coeff qp*g r qp;have eg (r:Fin (m+1)):ContDiff ℝ ∞ (cg r):=aS3.mul (hg r).1;have aS4 (r:Fin (m+1)):tsupport (cg r)⊆tsupport F:=by
  refine closure_minimal ?_ (isClosed_tsupport F);intro qp Q5
  by_contra hn
  apply Q5;simp[cg,image_eq_zero_of_notMem_tsupport (λh=>hn ((hg r).2 h))]
 have sM (r:Fin (m+1)):HasCompactSupport (cg r):=j4.of_isClosed_subset (isClosed_tsupport _) (aS4 r);have sN (σ:ℝ):k5 m (λz=>F z*Complex.exp (2*Real.pi*Complex.I*σ*j6 z))=λqp=>∑r:Fin (m+1),(σ:ℂ)^r.val*(cg r qp*Complex.exp (2*Real.pi*Complex.I*σ*j6 qp)):=by
  funext qp;have h1:k5 m (λz=>F z*Complex.exp (2*Real.pi*Complex.I*σ*j6 z)) qp=coeff qp*c6.d4 0 m (λz=>F z*Complex.exp (2*Real.pi*Complex.I*σ*j6 z)) qp:=by
   unfold k5 coeff
   rcases m with _ | _ | _ | _ | _ | _<;>first | omega | rfl
  rw[h1,heq σ qp,Finset.mul_sum,Finset.mul_sum];refine Finset.sum_congr rfl λr _=>by dsimp only[cg];ring
 have h0b:∀r:Fin (m+1),∃M:ℝ,0<=M∧ ∀qp,‖cg r qp‖<=M:=λr=>by
  obtain⟨M,hM⟩:=(sM r).exists_bound_of_continuous (eg r).continuous;exact⟨max M 0,le_max_right _ _,λqp=>(hM qp).trans (le_max_left _ _)⟩
 choose M0 V2 cY using h0b;have h8b (i:Fin 4) (r:Fin (m+1)):=c6.aD3 i 8 (eg r) (sM r) H9;choose M8 ed kz using h8b;let K0:ℝ:=∑r:Fin (m+1),M0 r;let K8:ℝ:=∑i:Fin 4,∑r:Fin (m+1),M8 i r;have hK0:0<=K0:=Finset.sum_nonneg λr _=>V2 r
 have hK8:0<=K8:=Finset.sum_nonneg λi _=>Finset.sum_nonneg λr _=>ed i r
 let C:ℝ:=((2*Real.pi)^4:ℝ)⁻¹*(2^8*(volume.real B*(K0+K8)));refine⟨C,by unfold C;positivity,λL hL σ q r=>?_⟩;let n4:a6.a7->ℂ:=k5 m (λz=>F z*Complex.exp (2*Real.pi*Complex.I*σ*j6 z));have lJ:ContDiff ℝ ∞ n4:=p7 m (hF.mul ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp H9)).cexp));have sO:tsupport n4⊆tsupport F:=(kh m _).trans (closure_minimal (λz hz=>subset_closure λh=>hz (by simp[h])) (isClosed_tsupport F));have B1:∀p:Engel,p∉B->n4 (q,p)=0:=λp hp=>
  image_eq_zero_of_notMem_tsupport λh=>
   hp (closedBall_subset_closedBall (le_max_left R 1) (hR ⟨(q,p),sO h,rfl⟩))
 have cn:ContDiff ℝ ∞ (λp:Engel=>n4 (q,p)):=lJ.comp (contDiff_const.prodMk contDiff_id);have hqc:HasCompactSupport (λp:Engel=>n4 (q,p)):=(isCompact_closedBall (0:Engel) (max R 1)).of_isClosed_subset (isClosed_tsupport _) (closure_minimal (λp hp=>by_contra λhn=>hp (B1 p hn)) isClosed_closedBall);have lA (i:Fin 4) (n:ℕ) (p:Engel):a5.d9 i n (λp'=>n4 (q,p')) p=c6.d4 i n n4 (q,p):=eO i n lJ q p;have kL (qp:a6.a7):‖Complex.exp (2*Real.pi*Complex.I*σ*j6 qp)‖=1:=by
  have C9:2*Real.pi*Complex.I*(σ:ℂ)*(j6 qp:ℂ)=((2*Real.pi*σ*j6 qp:ℝ):ℂ)*Complex.I:=by push_cast;ring
  rw[C9,Complex.norm_exp_ofReal_mul_I]
 have V5 (r':Fin (m+1)): |σ|^r'.val<=(1+|σ|)^m:=(pow_le_pow_left₀ (abs_nonneg _) (by linarith) _).trans (pow_le_pow_right₀ (by linarith[abs_nonneg σ]) (Nat.le_of_lt_succ r'.isLt))
 have aS7 (p:Engel):‖n4 (q,p)‖<=K0*(1+|σ|)^12:=by
  have hse:=congrFun (sN σ) (q,p);dsimp only[n4];rw[hse];refine(norm_sum_le _ _).trans ?_
  calc
   ∑r':Fin (m+1),‖(σ:ℂ)^r'.val*(cg r' (q,p)*Complex.exp (2*Real.pi*Complex.I*σ*j6 (q,p)))‖
   <=∑r':Fin (m+1),(1+|σ|)^12*M0 r':=Finset.sum_le_sum λr' _=>by
    rw[norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,kL,mul_one];have aS9: |σ|^r'.val<=(1+|σ|)^12:=(V5 r').trans (pow_le_pow_right₀ (by linarith[abs_nonneg σ]) (by omega))
    exact mul_le_mul aS9 (cY r' (q,p)) (norm_nonneg _) (by positivity)
   _=K0*(1+|σ|)^12:=by rw[<-Finset.mul_sum];unfold K0;ring
 have aT0 (i:Fin 4) (p:Engel):‖c6.d4 i 8 n4 (q,p)‖<=(∑r':Fin (m+1),M8 i r')*(1+|σ|)^12:=by
  change ‖c6.d4 i 8 n4 (q,p)‖<=_;have eE:ContDiff ℝ ∞ (λz:a6.a7=>
   Complex.exp (2*Real.pi*Complex.I*σ*j6 z)):=
   (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp H9)).cexp
  rw[show n4=λqp=>∑r':Fin (m+1),(σ:ℂ)^r'.val*(cg r' qp*Complex.exp (2*Real.pi*Complex.I*σ*j6 qp)) from sN σ,aS2 i 8 Finset.univ (λr' _=>contDiff_const.mul ((eg r').mul eE)) (q,p)];refine(norm_sum_le _ _).trans ?_
  calc
   ∑r':Fin (m+1),‖c6.d4 i 8 (λz=>(σ:ℂ)^r'.val*
   (cg r' z*Complex.exp (2*Real.pi*Complex.I*σ*j6 z))) (q,p)‖
   <=∑r':Fin (m+1),(M8 i r'*(1+|σ|)^12):=Finset.sum_le_sum λr' _=>by
    rw[aS1 i 8 _ ((eg r').mul eE) (q,p),norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs];have h1:=mul_le_mul (V5 r') (kz i r' σ (q,p)) (norm_nonneg _) (by positivity);refine h1.trans ?_;have hmul:(1+|σ|)^m*(M8 i r'*(1+|σ|)^8)=M8 i r'*(1+|σ|)^(m+8):=by
     rw[pow_add];ring
    rw[hmul];exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith[abs_nonneg σ]) (by omega)) (ed i r')
   _=(∑r':Fin (m+1),M8 i r')*(1+|σ|)^12:=by rw[<-Finset.sum_mul]
 unfold d5;rw[norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)];have E8:(λp:Engel=>Complex.exp (Complex.I*((L*∑i:Fin 4,(q i-r i)*p i:ℝ):ℂ))*n4 (q,p))=λp=>Complex.exp (Complex.I*((∑i:Fin 4,(L•(q-r)) i*p i:ℝ):ℂ))*n4 (q,p):=by
  funext p;congr 3;apply congrArg Complex.ofReal;simp only[Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Finset.mul_sum];refine Finset.sum_congr rfl λ_ _=>by ring
 change((2*Real.pi)^4:ℝ)⁻¹*(L^4*‖∫p:Engel,Complex.exp (Complex.I*((L*∑i:Fin 4,(q i-r i)*p i:ℝ):ℂ))*n4 (q,p)‖)<=_;rw[E8];have bG:=a5.cP cn hqc (L•(q-r));have eK:(∫p:Engel,‖n4 (q,p)‖)<=volume.real B*(K0*(1+|σ|)^12):=by
  rw[<-setIntegral_eq_integral_of_forall_compl_eq_zero (s:=B) (λp hp=>by rw[B1 p hp,norm_zero])];refine(setIntegral_mono_on (cn.continuous.norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _)) (integrableOn_const C7.ne) measurableSet_closedBall (λp _=>aS7 p)).trans_eq ?_;rw[setIntegral_const,smul_eq_mul]
 have aT1 (i:Fin 4):(∫p:Engel,‖a5.d9 i 8 (λp'=>n4 (q,p')) p‖)<=volume.real B*((∑r':Fin (m+1),M8 i r')*(1+|σ|)^12):=by
  simp_rw[lA i 8];have Z9:∀p,p∉B->c6.d4 i 8 n4 (q,p)=0:=λp hp=>by
   apply image_eq_zero_of_notMem_tsupport;intro k7;have h9:tsupport (c6.d4 i 8 n4)⊆tsupport n4:=by
    have:∀n,tsupport (c6.d4 i n n4)⊆tsupport n4:=λn=>by
     induction n with
     | zero=>exact Subset.rfl
     | succ k ih=>exact(c6.ar i _).trans ih
    exact this 8
   exact hp (closedBall_subset_closedBall (le_max_left R 1) (hR ⟨(q,p),sO (h9 k7),rfl⟩))
  rw[<-setIntegral_eq_integral_of_forall_compl_eq_zero (s:=B) (λp hp=>by rw[Z9 p hp,norm_zero])];have aT2:ContDiff ℝ ∞ (c6.d4 i 8 n4):=by
   have:∀n,ContDiff ℝ ∞ (c6.d4 i n n4):=λn=>by
    induction n with
    | zero=>exact lJ
    | succ k ih=>exact c6.V0 i ih
   exact this 8
  refine(setIntegral_mono_on ((aT2.continuous.comp (continuous_const.prodMk continuous_id)).norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _)) (integrableOn_const C7.ne) measurableSet_closedBall (λp _=>aT0 i p)).trans_eq ?_;rw[setIntegral_const,smul_eq_mul]
 have aT3:(∫p:Engel,‖n4 (q,p)‖)+∑i:Fin 4,∫p:Engel,‖a5.d9 i 8 (λp'=>n4 (q,p')) p‖<=volume.real B*(K0+K8)*(1+|σ|)^12:=by
  have hs:=Finset.sum_le_sum λi (_:i∈Finset.univ)=>aT1 i
  rw[<-Finset.mul_sum,<-Finset.sum_mul]at hs;have v8:=add_le_add eK hs;refine v8.trans_eq ?_;unfold K8;ring
 refine(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bG (by positivity)) (by positivity)).trans ?_
 calc
  ((2*Real.pi)^4:ℝ)⁻¹*(L^4*(2^8*((∫p:Engel,‖n4 (q,p)‖)+
  ∑i:Fin 4,∫p:Engel,‖a5.d9 i 8 (λp'=>n4 (q,p')) p‖)*
  a5.c0 (L•(q-r))))
  <=((2*Real.pi)^4:ℝ)⁻¹*(L^4*(2^8*(volume.real B*(K0+K8)*(1+|σ|)^12)*a5.c0 (L•(q-r)))):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left aT3 (by positivity)) (a5.n2 _)) (by positivity)) (by positivity)
  _=C*(1+|σ|)^12*L^4*a5.c0 (L•(q-r)):=by unfold C;ring
lemma aT4{L:ℝ}(hL:0<L)(c:ℝ)(q:Engel)(u:L2):Integrable (λr=>k2.z1 (λx=>c*a5.c0 x) L q r*‖u r‖) volume:=by
 have h1:MemLp (λx:Engel=>a5.c0 (L•x)) 2 volume:=by
  refine(memLp_two_iff_integrable_sq_norm (a5.F0.comp (continuous_const_smul L)).aestronglyMeasurable).mpr ?_;exact((memLp_two_iff_integrable_sq_norm a5.F0.aestronglyMeasurable).mp a5.cO).comp_smul hL.ne'
 have h2:MemLp (λr:Engel=>a5.c0 (L•(q-r))) 2 volume:=h1.comp_measurePreserving (Measure.measurePreserving_sub_left (volume:Measure Engel) q);have h3:MemLp (λr=>k2.z1 (λx=>c*a5.c0 x) L q r) 2 volume:=by
  rw[show(λr=>k2.z1 (λx=>c*a5.c0 x) L q r)=λr=>(L^3*c)*a5.c0 (L•(q-r)) from funext λr=>by unfold k2.z1;ring];exact h2.const_mul (L^3*c)
 exact h3.integrable_mul (Lp.memLp u).norm
set_option maxHeartbeats 1000000 in
lemma aT5{A:b5}(hg:p4 A) {a:a6.a7->ℂ}(ha:ContDiff ℝ ∞ a)(a9:HasCompactSupport a):∃q6:ℝ,0<q6∧ ∀(k:ℕ) (σ:ℝ) (z:L2),
  let l3 (qp:a6.a7):ℂ:=a qp*Complex.exp (2*Real.pi*Complex.I*σ*j6 qp);let l1 (qp:a6.a7):ℂ:=l3 qp*(j6 qp:ℂ);let e9:ContDiff ℝ ∞ l3:=ha.mul ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp H9)).cexp);let f7:HasCompactSupport l3:=a9.mul_right;let p0:ContDiff ℝ ∞ l1:=e9.mul (Complex.ofRealCLM.contDiff.comp H9);let p1:HasCompactSupport l1:=f7.mul_right
  ‖f9 (show(0:ℝ)<4^k by positivity) p0 p1 z-f9 (show(0:ℝ)<4^k by positivity) e9 f7 (A.n5 k z)‖<=(q6*(1+|σ|)^12/(4:ℝ)^k)*‖z‖:=by
 let F (qp:a6.a7):ℂ:=a qp*(j6 qp:ℂ);have hF:ContDiff ℝ ∞ F:=ha.mul (Complex.ofRealCLM.contDiff.comp H9);have j4:HasCompactSupport F:=a9.mul_right;obtain⟨C1,hC1,aT6⟩:=ef 1 (by decide) (by decide) hF j4;obtain⟨C2,lF,lG⟩:=ef 2 (by decide) (by decide) hF j4;obtain⟨C3,sB,lH⟩:=ef 3 (by decide) (by decide) hF j4;obtain⟨C4,sC,lI⟩:=ef 4 (by decide) (by decide) hF j4;have aT7:0< ∫x:Engel,a5.c0 x:=integral_pos_of_integrable_nonneg_nonzero a5.F0 a5.ao a5.n2 (a5.jy 0).ne';let M7:ℝ:=C1+C2+C3+C4+1;have aT8:0<M7:=by unfold M7;linarith
 let q6:ℝ:=M7*∫x:Engel,a5.c0 x;refine⟨q6,mul_pos aT8 aT7,λk σ z=>?_⟩;intro l3 l1 e9 f7 p0 p1;let L:ℝ:=(4:ℝ)^k;have hL:0<L:=by unfold L;positivity
 have co:1<=L:=one_le_pow₀ (by norm_num);let u:L2:=A.n5 k z;have cS:A.p3 u ((b5.base k)⁻¹•(z-u)):=A.mf k z
 have aT9:(b5.base k)⁻¹=L^2:=by
  rw[b5.base,inv_pow,inv_inv]
 have aU0:0<q6*(1+|σ|)^12/L:=by positivity
 rw[<-sq_le_sq₀ (norm_nonneg _) (by positivity),k2.G1]
 have aU1:k2.dO (k2.z1 (λx=>(M7*(1+|σ|)^12)*a5.c0 x) L) (q6*(1+|σ|)^12/L):=by
  have hs:=k2.mx (Z:=λx=>(M7*(1+|σ|)^12)*a5.c0 x) (continuous_const.mul a5.F0) (λx=>mul_nonneg (by positivity) (a5.n2 x)) (a5.ao.const_mul _) hL;rw[integral_const_mul]at hs;have heq:M7*(1+|σ|)^12*(∫x:Engel,a5.c0 x)/L=q6*(1+|σ|)^12/L:=by
   unfold q6;ring
  rwa [heq]at hs
 have aU2:=k2.mv aU0 aU1 u (λq=>((f9 hL p0 p1 z-f9 hL e9 f7 u:L2):Engel->ℂ) q) ?_
 ·refine aU2.trans ?_;exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (A.fj k z) (by positivity)) 2
 ·filter_upwards [Lp.coeFn_sub (f9 hL p0 p1 z) (f9 hL e9 f7 u),Q8 hL p0 p1 z,Q8 hL e9 f7 u]with q J9 P8 ck;rw[J9,Pi.sub_apply,P8,ck];have sP:=b5.fa ((hg.fl _ _).mpr (qk hL p0 p1 q)) cS;rw[aT9,show L^2•(z-u)=((L^2:ℝ):ℂ)•(z-u) from(algebraMap_smul ℂ (L^2) (z-u)).symm,inner_smul_right,inner_sub_right]at sP;have sQ:((L^2:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (by positivity);have ki:inner ℂ (c9 hL p0 p1 q) z=inner ℂ (c9 hL p0 p1 q) u+(((L^2:ℝ):ℂ)⁻¹)*inner ℂ (B4 hL p0 p1 q) u:=by
   apply mul_left_cancel₀ sQ;rw[mul_add,<-mul_assoc,mul_inv_cancel₀ sQ,one_mul];linear_combination sP
  rw[ki];rw[D7 hL p0 p1 q u,D7 hL e9 f7 q u];have lD:inner ℂ (B4 hL p0 p1 q) u=∫r,starRingEnd ℂ (B2 L l1 q r)*u r:=by
   rw[MeasureTheory.L2.inner_def];refine integral_congr_ae ?_;filter_upwards [eZ hL p0 p1 q]with r hr;rw[hr,RCLike.inner_apply']
  rw[lD];have lK:Integrable (λr=>d5 L l1 q r*u r) volume:=by
   refine(MeasureTheory.L2.integrable_inner (c9 hL p0 p1 q) u).congr ?_;filter_upwards [u5 hL p0 p1 q]with r hr;rw[hr,RCLike.inner_apply',Z6]
  have sR:Integrable (λr=>d5 L l3 q r*u r) volume:=by
   refine(MeasureTheory.L2.integrable_inner (c9 hL e9 f7 q) u).congr ?_;filter_upwards [u5 hL e9 f7 q]with r hr;rw[hr,RCLike.inner_apply',Z6]
  have bI:Integrable (λr=>starRingEnd ℂ (B2 L l1 q r)*u r) volume:=by
   refine(MeasureTheory.L2.integrable_inner (B4 hL p0 p1 q) u).congr ?_;filter_upwards [eZ hL p0 p1 q]with r hr;rw[hr,RCLike.inner_apply']
  rw[<-integral_const_mul,<-integral_add lK (bI.const_mul _),<-integral_sub (lK.fun_add (bI.const_mul _)) sR];have aU3:∀r:Engel,d5 L l1 q r*u r+(((L^2:ℝ):ℂ)⁻¹)*(starRingEnd ℂ (B2 L l1 q r)*u r)-d5 L l3 q r*u r=((-Complex.I/(L:ℂ))*d5 L (k5 1 l1) q r+(-1/(L:ℂ)^2)*d5 L (k5 2 l1) q r+(Complex.I/(L:ℂ)^3)*d5 L (k5 3 l1) q r+(1/(L:ℂ)^4)*d5 L (k5 4 l1) q r)*u r:=by
   intro r;rw[kj hL p0 p1 q r];have aU4:d5 L l1 q r+(((L^2:ℝ):ℂ)⁻¹)*d5 L (λqp=>((L^2*a6.j0 qp:ℝ):ℂ)*l1 qp) q r=
    d5 L l3 q r:=by
    unfold d5
    have l8 (g:a6.a7->ℂ) (M5:ContDiff ℝ ∞ g) (l4:HasCompactSupport g):Integrable (λp:Engel=>Complex.exp (Complex.I*((L*∑i:Fin 4,(q i-r i)*p i:ℝ):ℂ))*g (q,p)) volume:=by
     have aD:HasCompactSupport (λp:Engel=>g (q,p)):=(l4.image continuous_snd).of_isClosed_subset (isClosed_tsupport _) (closure_minimal (λp hp=>⟨(q,p),subset_closure hp,rfl⟩) (l4.image continuous_snd).isClosed);exact((by fun_prop:Continuous λp:Engel=>
      Complex.exp (Complex.I*((L*∑i:Fin 4,(q i-r i)*p i:ℝ):ℂ))).mul
      (M5.continuous.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport aD.mul_left
    have j3:=l8 l1 p0 p1;have k0:=l8 (λqp=>((L^2*a6.j0 qp:ℝ):ℂ)*l1 qp) ((Complex.ofRealCLM.contDiff.comp ((contDiff_const (c:=L^2)).mul V4)).mul p0) p1.mul_left;let c:ℂ:=(((2*Real.pi)^4:ℝ)⁻¹*L^4:ℝ)
    have P4 (w:ℂ):((2*Real.pi)^4:ℝ)⁻¹•(L^4:ℝ)•w=c*w:=by
     rw[smul_smul,Complex.real_smul]
    simp_rw[P4];rw[<-mul_assoc,mul_comm (((L^2:ℝ):ℂ)⁻¹) c,mul_assoc c,<-mul_add];congr 1;rw[<-integral_const_mul,<-integral_add j3 (k0.const_mul _)];refine integral_congr_ae (ae_of_all _ λp=>?_);dsimp only[l1,j6]
    have B7:(1+(a6.j0 (q,p):ℂ))≠0:=by
     have h:=(show 0<1+a6.j0 (q,p) by linarith[a6.X7 (q,p)]).ne';exact_mod_cast h
    have B3:(L:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hL.ne';push_cast;field_simp
    first | done | ring
   have B3:(L:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hL.ne';have G4:(((L^2:ℝ):ℂ)⁻¹)*(-Complex.I*(L:ℂ))=-Complex.I/(L:ℂ):=by
    push_cast;field_simp[B3]
   have fw:(((L^2:ℝ):ℂ)⁻¹)*(-1:ℂ)=-1/(L:ℂ)^2:=by
    push_cast;field_simp[B3]
   have hc3:(((L^2:ℝ):ℂ)⁻¹)*(Complex.I/(L:ℂ))=Complex.I/(L:ℂ)^3:=by
    push_cast;field_simp[B3]
   have hc4:(((L^2:ℝ):ℂ)⁻¹)*((1:ℂ)/(L:ℂ)^2)=1/(L:ℂ)^4:=by
    push_cast;field_simp[B3]
   linear_combination aU4*u r+d5 L (k5 1 l1) q r*u r*G4+d5 L (k5 2 l1) q r*u r*fw+d5 L (k5 3 l1) q r*u r*hc3+d5 L (k5 4 l1) q r*u r*hc4
  have eh:l1=λz=>F z*Complex.exp (2*Real.pi*Complex.I*σ*j6 z):=by
   funext qp;dsimp only[l1,l3,F];ring
  have aU7:∀r:Engel,‖d5 L l1 q r*u r+(((L^2:ℝ):ℂ)⁻¹)*(starRingEnd ℂ (B2 L l1 q r)*u r)-d5 L l3 q r*u r‖<=k2.z1 (λx=>(M7*(1+|σ|)^12)*a5.c0 x) L q r*‖u r‖:=by
   intro r;rw[aU3 r,norm_mul];refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _);have b1:‖d5 L (k5 1 l1) q r‖<=C1*(1+|σ|)^12*L^4*a5.c0 (L•(q-r)):=by
    rw[eh];exact aT6 L hL σ q r
   have b2:‖d5 L (k5 2 l1) q r‖<=C2*(1+|σ|)^12*L^4*a5.c0 (L•(q-r)):=by
    rw[eh];exact lG L hL σ q r
   have b3:‖d5 L (k5 3 l1) q r‖<=C3*(1+|σ|)^12*L^4*a5.c0 (L•(q-r)):=by
    rw[eh];exact lH L hL σ q r
   have b4:‖d5 L (k5 4 l1) q r‖<=C4*(1+|σ|)^12*L^4*a5.c0 (L•(q-r)):=by
    rw[eh];exact lI L hL σ q r
   have cJ:‖(-Complex.I/(L:ℂ))*d5 L (k5 1 l1) q r‖<=C1*(1+|σ|)^12*L^3*a5.c0 (L•(q-r)):=by
    rw[norm_mul,norm_div,norm_neg,Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg hL.le];refine(mul_le_mul_of_nonneg_left b1 (by positivity)).trans_eq ?_;field_simp[hL.ne']
   have cK:‖(-1/(L:ℂ)^2)*d5 L (k5 2 l1) q r‖<=C2*(1+|σ|)^12*L^3*a5.c0 (L•(q-r)):=by
    rw[norm_mul,norm_div,norm_neg,norm_one,norm_pow,Complex.norm_real,Real.norm_of_nonneg hL.le];refine(mul_le_mul_of_nonneg_left b2 (by positivity)).trans ?_;have h1:1/L^2*(C2*(1+|σ|)^12*L^4*a5.c0 (L•(q-r)))=C2*(1+|σ|)^12*L^2*a5.c0 (L•(q-r)):=by field_simp[hL.ne']
    rw[h1];have:L^2<=L^3:=by nlinarith
    have D3:0<=C2*(1+|σ|)^12*a5.c0 (L•(q-r)):=mul_nonneg (by positivity) (a5.n2 _);nlinarith
   have he3:‖(Complex.I/(L:ℂ)^3)*d5 L (k5 3 l1) q r‖<=C3*(1+|σ|)^12*L^3*a5.c0 (L•(q-r)):=by
    rw[norm_mul,norm_div,Complex.norm_I,norm_pow,Complex.norm_real,Real.norm_of_nonneg hL.le];refine(mul_le_mul_of_nonneg_left b3 (by positivity)).trans ?_;have h1:1/L^3*(C3*(1+|σ|)^12*L^4*a5.c0 (L•(q-r)))=C3*(1+|σ|)^12*L*a5.c0 (L•(q-r)):=by field_simp[hL.ne']
    rw[h1];have:L<=L^3:=by nlinarith
    have D3:0<=C3*(1+|σ|)^12*a5.c0 (L•(q-r)):=mul_nonneg (by positivity) (a5.n2 _);nlinarith
   have he4:‖(1/(L:ℂ)^4)*d5 L (k5 4 l1) q r‖<=C4*(1+|σ|)^12*L^3*a5.c0 (L•(q-r)):=by
    rw[norm_mul,norm_div,norm_one,norm_pow,Complex.norm_real,Real.norm_of_nonneg hL.le];refine(mul_le_mul_of_nonneg_left b4 (by positivity)).trans ?_;have h1:1/L^4*(C4*(1+|σ|)^12*L^4*a5.c0 (L•(q-r)))=C4*(1+|σ|)^12*1*a5.c0 (L•(q-r)):=by field_simp[hL.ne']
    rw[h1];have:1<=L^3:=by nlinarith
    have D3:0<=C4*(1+|σ|)^12*a5.c0 (L•(q-r)):=mul_nonneg (by positivity) (a5.n2 _);nlinarith
   have D3:0<=(1+|σ|)^12*L^3*a5.c0 (L•(q-r)):=mul_nonneg (by positivity) (a5.n2 _);refine(norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le cJ cK) he3) he4).trans ?_;unfold k2.z1 M7;linarith
  have aV0:Integrable (λr=>k2.z1 (λx=>(M7*(1+|σ|)^12)*a5.c0 x) L q r*‖u r‖) volume:=aT4 hL (M7*(1+|σ|)^12) q u;exact(norm_integral_le_integral_norm _).trans (integral_mono_ae ((lK.add (bI.const_mul _)).sub sR).norm aV0 (ae_of_all _ aU7))
def k4 (τ:ℝ) (k:ℕ):b5.l2 where
 toFun x:=Complex.exp (2*Real.pi*Complex.I*τ*b5.l6 k x)
 continuous_toFun:=by
  have hc:Continuous (λx:X=>b5.l6 k x):=(b5.l6 k).continuous;fun_prop
lemma sS(A:b5)(τ:ℝ)(k:ℕ)(u:L2):‖A.d2 (k4 τ k) u‖=‖u‖:=by
 rw[<-sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),A.X0];have h1:(∫x,‖k4 τ k x‖^2 ∂A.μ u)=∫x,(1:ℝ) ∂A.μ u:=by
  refine integral_congr_ae (ae_of_all _ λx=>?_);change ‖Complex.exp (2*Real.pi*Complex.I*τ*b5.l6 k x)‖^2=1;have C9:2*Real.pi*Complex.I*(τ:ℂ)*(b5.l6 k x:ℂ)=((2*Real.pi*τ*b5.l6 k x:ℝ):ℂ)*Complex.I:=by push_cast;ring
  rw[C9,Complex.norm_exp_ofReal_mul_I,one_pow]
 rw[h1];have h0:=A.X0 (1:b5.l2) u;have aE:A.d2 (1:b5.l2) u=u:=by
  unfold b5.d2;have hr:b5.m6 (1:b5.l2)=1:=ContinuousMap.ext λ_=>rfl
  have hi:b5.m2 (1:b5.l2)=0:=ContinuousMap.ext λ_=>rfl
  rw[hr,hi,map_one,map_zero,smul_zero,add_zero,ContinuousLinearMap.one_apply]
 rw[aE]at h0;simpa using h0.symm
lemma sT(A:b5)(k:ℕ)(u:L2):A.d2 (k4 0 k) u=u:=by
 have heq:k4 0 k=1:=ContinuousMap.ext λx=>by simp[k4]
 rw[heq];unfold b5.d2;have hr:b5.m6 (1:b5.l2)=1:=ContinuousMap.ext λ_=>rfl
 have hi:b5.m2 (1:b5.l2)=0:=ContinuousMap.ext λ_=>rfl
 rw[hr,hi,map_one,map_zero,smul_zero,add_zero,ContinuousLinearMap.one_apply]
lemma aV1(A:b5)(τ₁ τ₂:ℝ)(k:ℕ)(u:L2):A.d2 (k4 (τ₁+τ₂) k) u=A.d2 (k4 τ₁ k) (A.d2 (k4 τ₂ k) u):=by
 rw[<-A.aP];congr 2;refine ContinuousMap.ext λx=>?_;change Complex.exp _=Complex.exp _*Complex.exp _;rw[<-Complex.exp_add];congr 1;push_cast;ring
lemma sU(A:b5)(f:b5.l2)(u:L2):‖A.d2 f u‖<=‖f‖*‖u‖:=by
 rw[<-sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,A.X0];have h1:=A.X0 (1:b5.l2) u;have aE:A.d2 (1:b5.l2) u=u:=by
  unfold b5.d2;have hr:b5.m6 (1:b5.l2)=1:=ContinuousMap.ext λ_=>rfl
  have hi:b5.m2 (1:b5.l2)=0:=ContinuousMap.ext λ_=>rfl
  rw[hr,hi,map_one,map_zero,smul_zero,add_zero,ContinuousLinearMap.one_apply]
 rw[aE]at h1;have t9:‖u‖^2=∫_x,(1:ℝ) ∂A.μ u:=by simpa using h1
 rw[t9,<-integral_const_mul];refine integral_mono ?_ ?_ λx=>?_
 ·exact(f.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
 ·exact(continuous_const:Continuous λ_:X=>‖f‖^2*(1:ℝ)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
 ·rw[mul_one];exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm f x) 2
lemma lL(A:b5)(f g:b5.l2)(u:L2):A.d2 (f-g) u=A.d2 f u-A.d2 g u:=by
 unfold b5.d2;have hr:b5.m6 (f-g)=b5.m6 f-b5.m6 g:=ContinuousMap.ext λ_=>rfl
 have hi:b5.m2 (f-g)=b5.m2 f-b5.m2 g:=ContinuousMap.ext λ_=>rfl
 rw[hr,hi,map_sub,map_sub];simp only[add_apply,sub_apply,smul_apply,smul_sub];abel
lemma aV2(A:b5)(f g:b5.l2)(u:L2):A.d2 (f+g) u=A.d2 f u+A.d2 g u:=by
 unfold b5.d2;have hr:b5.m6 (f+g)=b5.m6 f+b5.m6 g:=ContinuousMap.ext λ_=>rfl
 have hi:b5.m2 (f+g)=b5.m2 f+b5.m2 g:=ContinuousMap.ext λ_=>rfl
 rw[hr,hi,map_add,map_add];simp only[add_apply,smul_apply,smul_add];abel
lemma lM(A:b5)(c:ℂ)(f:b5.l2)(u:L2):A.d2 (c•f) u=c•A.d2 f u:=by
 have heq:c•f=ContinuousMap.const X c*f:=ContinuousMap.ext λ_=>rfl
 rw[heq,A.aP];unfold b5.d2;have hr:b5.m6 (ContinuousMap.const X c)=c.re•1:=ContinuousMap.ext λ_=>by simp[b5.m6]
 have hi:b5.m2 (ContinuousMap.const X c)=c.im•1:=ContinuousMap.ext λ_=>by simp[b5.m2]
 rw[hr,hi,map_smul,map_smul,map_one];simp only[add_apply,smul_apply,one_apply_eq_self];rw[<-algebraMap_smul ℂ c.re,<-algebraMap_smul ℂ c.im,smul_smul,<-add_smul];congr 1;change(c.re:ℂ)+Complex.I*(c.im:ℂ)=c;rw[mul_comm Complex.I];exact Complex.re_add_im c
lemma sV(A:b5)(f:CX)(u:L2):A.d2 ⟨λx=>(f x:ℂ),Complex.continuous_ofReal.comp f.continuous⟩ u=A.act f u:=by
 unfold b5.d2;have hr:b5.m6 ⟨λx=>(f x:ℂ),Complex.continuous_ofReal.comp f.continuous⟩=f:=ContinuousMap.ext λ_=>rfl
 have hi:b5.m2 ⟨λx=>(f x:ℂ),Complex.continuous_ofReal.comp f.continuous⟩=0:=ContinuousMap.ext λ_=>rfl
 rw[hr,hi,map_zero,smul_zero,add_zero]
lemma aV3(A:b5)(k:ℕ)(u:L2)(τ:ℝ):HasDerivAt (λs=>A.d2 (k4 (-s) k) u) ((-2*Real.pi*Complex.I)•A.n5 k (A.d2 (k4 (-τ) k) u)) τ:=by
 rw[hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff];intro ε hε;filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show 0<ε/((2*Real.pi)^2*(‖u‖+1)) by positivity)]with h hh;rw[mem_ball,dist_zero_right,Real.norm_eq_abs]at hh;let rC:b5.l2:=⟨λx=>(b5.l6 k x:ℂ),Complex.continuous_ofReal.comp (b5.l6 k).continuous⟩;have aV4:A.n5 k (A.d2 (k4 (-τ) k) u)=A.d2 (rC*k4 (-τ) k) u:=by
  rw[A.aP,sV,b5.n5]
 let aF:b5.l2:=k4 (-(τ+h)) k-k4 (-τ) k-(h:ℂ)•((-2*Real.pi*Complex.I)•(rC*k4 (-τ) k));have cq:A.d2 (k4 (-(τ+h)) k) u-A.d2 (k4 (-τ) k) u-h•((-2*Real.pi*Complex.I)•A.n5 k (A.d2 (k4 (-τ) k) u))=A.d2 aF u:=by
  rw[aV4,<-algebraMap_smul ℂ h];unfold aF;rw[lL,lL,lM,lM];rfl
 rw[cq];refine(sU A aF u).trans ?_;have aV5:‖aF‖<=(2*Real.pi)^2*h^2:=by
  refine(ContinuousMap.norm_le _ (by positivity)).mpr λx=>?_;let r:ℝ:=b5.l6 k x;have ah:0<=r:=(b5.dL k x).1;have Z7:r<=1:=(b5.dL k x).2;have R5:aF x=k4 (-τ) k x*(Complex.exp (Complex.I*((-2*Real.pi*h*r:ℝ):ℂ))-1-Complex.I*((-2*Real.pi*h*r:ℝ):ℂ)):=by
   dsimp only[aF,k4,rC,r];simp only[ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,ContinuousMap.coe_mk,smul_eq_mul];have G8:Complex.exp (2*Real.pi*Complex.I* ↑(-(τ+h))* ↑(b5.l6 k x))=Complex.exp (2*Real.pi*Complex.I* ↑(-τ)* ↑(b5.l6 k x))*Complex.exp (Complex.I*((-2*Real.pi*h*b5.l6 k x:ℝ):ℂ)):=by
    rw[<-Complex.exp_add];congr 1;push_cast;ring
   rw[G8];push_cast;ring
  rw[R5,norm_mul];have lN:‖k4 (-τ) k x‖=1:=by
   change ‖Complex.exp (2*Real.pi*Complex.I* ↑(-τ)* ↑(b5.l6 k x))‖=1;have C9:2*Real.pi*Complex.I* ↑(-τ)* ↑(b5.l6 k x)=((2*Real.pi*(-τ)*b5.l6 k x:ℝ):ℂ)*Complex.I:=by push_cast;ring
   rw[C9,Complex.norm_exp_ofReal_mul_I]
  rw[lN,one_mul];refine(sL (-2*Real.pi*h*r)).trans ?_;have Z8:r^2<=1:=by nlinarith
  have p2:(-2*Real.pi*h*r)^2=(2*Real.pi)^2*h^2*r^2:=by ring
  rw[p2];exact mul_le_of_le_one_right (by positivity) Z8
 have h1:‖aF‖*‖u‖<=((2*Real.pi)^2*|h| *(‖u‖+1))*|h|:=by
  have h2:(2*Real.pi)^2*h^2*‖u‖<=((2*Real.pi)^2*|h| *(‖u‖+1))*|h|:=by
   rw[<-sq_abs h];have:0<=(2*Real.pi)^2*|h|^2:=by positivity
   nlinarith[norm_nonneg u]
  exact(mul_le_mul_of_nonneg_right aV5 (norm_nonneg u)).trans h2
 refine h1.trans ?_;rw[Real.norm_eq_abs];have lO:(2*Real.pi)^2*|h| *(‖u‖+1)<=ε:=by
  have j7:0<(2*Real.pi)^2*(‖u‖+1):=by positivity
  have:=(lt_div_iff₀ j7).mp hh;linarith
 exact mul_le_mul_of_nonneg_right lO (abs_nonneg h)
lemma aV6{L:ℝ}(hL:0<L) {a:a6.a7->ℂ}(ha:ContDiff ℝ ∞ a)(a9:HasCompactSupport a)(c7:ℝ):
 let l3 (σ:ℝ) (qp:a6.a7):ℂ:=a qp*Complex.exp (2*Real.pi*Complex.I*σ*j6 qp);let D9 (σ:ℝ) (qp:a6.a7):ℂ:=(2*Real.pi*Complex.I)*(l3 σ qp*(j6 qp:ℂ));let e9 (σ:ℝ):ContDiff ℝ ∞ (l3 σ):=ha.mul ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp H9)).cexp);let f7 (σ:ℝ):HasCompactSupport (l3 σ):=a9.mul_right;let s1 (σ:ℝ):ContDiff ℝ ∞ (D9 σ):=contDiff_const.mul ((e9 σ).mul (Complex.ofRealCLM.contDiff.comp H9));let s2 (σ:ℝ):HasCompactSupport (D9 σ):=((f7 σ).mul_right).mul_left
 HasDerivAt (λσ=>m4 hL (e9 σ) (f7 σ)) (m4 hL (s1 c7) (s2 c7)) c7:=by
 intro l3 D9 e9 f7 s1 s2
 classical
 obtain⟨Rq,bE⟩:=(a9.image continuous_fst).isBounded.subset_closedBall (0:Engel);obtain⟨Rp,cf⟩:=(a9.image continuous_snd).isBounded.subset_closedBall (0:Engel);let Bq:Set Engel:=closedBall 0 (max Rq 1);let Bp:Set Engel:=closedBall 0 (max Rp 1);have R3:volume Bq<⊤:=(isCompact_closedBall _ _).measure_lt_top;have R4:volume Bp<⊤:=(isCompact_closedBall _ _).measure_lt_top;obtain⟨Ma,lP⟩:=a9.exists_bound_of_continuous ha.continuous;let y1:ℝ:=max Ma 0;have aV7:0<=y1:=le_max_right _ _;let K:ℝ:=((2*Real.pi)^2:ℝ)⁻¹*L^2*(y1*(2*Real.pi)^2)*Real.sqrt (volume.real Bp)*Real.sqrt (volume.real Bq);rw[hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff];intro ε hε;filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show 0<ε/(K+1) by positivity)]with h hh;rw[mem_ball,dist_zero_right,Real.norm_eq_abs]at hh
 have aq (q p:Engel):‖l3 (c7+h) (q,p)-l3 c7 (q,p)-h•D9 c7 (q,p)‖<=(if q∈Bq∧p∈Bp then y1*(2*Real.pi)^2*h^2 else 0):=by
  by_cases k7:q∈Bq∧p∈Bp
  ·rw[if_pos k7];have R5:l3 (c7+h) (q,p)-l3 c7 (q,p)-h•D9 c7 (q,p)=a (q,p)*Complex.exp (2*Real.pi*Complex.I*c7*j6 (q,p))*(Complex.exp (Complex.I*((2*Real.pi*h*j6 (q,p):ℝ):ℂ))-1-Complex.I*((2*Real.pi*h*j6 (q,p):ℝ):ℂ)):=by
    dsimp only[l3,D9];rw[Complex.real_smul];have G8:Complex.exp (2*Real.pi*Complex.I* ↑(c7+h)* ↑(j6 (q,p)))=Complex.exp (2*Real.pi*Complex.I* ↑c7* ↑(j6 (q,p)))*Complex.exp (Complex.I*((2*Real.pi*h*j6 (q,p):ℝ):ℂ)):=by
     rw[<-Complex.exp_add];congr 1;push_cast;ring
    rw[G8];push_cast;ring
   rw[R5,norm_mul,norm_mul];have lN:‖Complex.exp (2*Real.pi*Complex.I* ↑c7* ↑(j6 (q,p)))‖=1:=by
    have C9:2*Real.pi*Complex.I* ↑c7* ↑(j6 (q,p))=((2*Real.pi*c7*j6 (q,p):ℝ):ℂ)*Complex.I:=by push_cast;ring
    rw[C9,Complex.norm_exp_ofReal_mul_I]
   rw[lN,mul_one];have aV8:‖Complex.exp (Complex.I*((2*Real.pi*h*j6 (q,p):ℝ):ℂ))-1-Complex.I*((2*Real.pi*h*j6 (q,p):ℝ):ℂ)‖<=(2*Real.pi)^2*h^2:=by
    refine(sL (2*Real.pi*h*j6 (q,p))).trans ?_;have Z8:j6 (q,p)^2<=1:=by nlinarith[sI (q,p),sJ (q,p)]
    rw[show(2*Real.pi*h*j6 (q,p))^2=(2*Real.pi)^2*h^2*j6 (q,p)^2 by ring];exact mul_le_of_le_one_right (by positivity) Z8
   exact(mul_le_mul ((lP (q,p)).trans (le_max_left _ _)) aV8 (norm_nonneg _) aV7).trans_eq (by ring)
  ·rw[if_neg k7];have hnot:(q,p)∉tsupport a:=λhm=>by
    apply k7;exact⟨closedBall_subset_closedBall (le_max_left Rq 1) (bE ⟨(q,p),hm,rfl⟩),closedBall_subset_closedBall (le_max_left Rp 1) (cf ⟨(q,p),hm,rfl⟩)⟩
   have R6:a (q,p)=0:=image_eq_zero_of_notMem_tsupport hnot;simp[l3,D9,R6]
 have ks (q:Engel):‖c9 hL (e9 (c7+h)) (f7 (c7+h)) q-c9 hL (e9 c7) (f7 c7) q-h•c9 hL (s1 c7) (s2 c7) q‖<=Bq.indicator (λ_=>((2*Real.pi)^2:ℝ)⁻¹*L^2*(y1*(2*Real.pi)^2*h^2)*Real.sqrt (volume.real Bp)) q:=by
  have w3:c9 hL (e9 (c7+h)) (f7 (c7+h)) q-c9 hL (e9 c7) (f7 c7) q-h•c9 hL (s1 c7) (s2 c7) q=Q6 hL (a5.d7 (e7 L (e9 (c7+h))) (d8 L (f7 (c7+h))) q-a5.d7 (e7 L (e9 c7)) (d8 L (f7 c7)) q-h•a5.d7 (e7 L (s1 c7)) (d8 L (s2 c7)) q):=by
   simp[c9,map_sub,map_smul]
  rw[w3,ka];by_cases hq:q∈Bq
  ·rw[indicator_of_mem hq];let H8:Lp ℝ 2 (volume:Measure Engel):=indicatorConstLp 2 measurableSet_closedBall R4.ne (y1*(2*Real.pi)^2*h^2);have ch:‖a5.d7 (e7 L (e9 (c7+h))) (d8 L (f7 (c7+h))) q-a5.d7 (e7 L (e9 c7)) (d8 L (f7 c7)) q-h•a5.d7 (e7 L (s1 c7)) (d8 L (s2 c7)) q‖<=‖H8‖:=by
    apply Lp.norm_le_norm_of_ae_le;filter_upwards [Lp.coeFn_sub _ (h•a5.d7 (e7 L (s1 c7)) (d8 L (s2 c7)) q),Lp.coeFn_sub (a5.d7 (e7 L (e9 (c7+h))) (d8 L (f7 (c7+h))) q) (a5.d7 (e7 L (e9 c7)) (d8 L (f7 c7)) q),Lp.coeFn_smul h (a5.d7 (e7 L (s1 c7)) (d8 L (s2 c7)) q),(a5.q5 (e7 L (e9 (c7+h))) (d8 L (f7 (c7+h))) q).coeFn_toLp,(a5.q5 (e7 L (e9 c7)) (d8 L (f7 c7)) q).coeFn_toLp,(a5.q5 (e7 L (s1 c7)) (d8 L (s2 c7)) q).coeFn_toLp,indicatorConstLp_coeFn (p:=2) (hs:=measurableSet_closedBall) (hμs:=R4.ne) (c:=y1*(2*Real.pi)^2*h^2)]with p j3 k0 m7 H4 P9 Q2 Q3;rw[j3,Pi.sub_apply,k0,Pi.sub_apply,m7,Pi.smul_apply];unfold a5.d7;rw[H4,P9,Q2,Q3];unfold s0;have R5:Complex.exp (Complex.I*((-(L*∑i:Fin 4,q i*p i):ℝ):ℂ))*starRingEnd ℂ (l3 (c7+h) (q,p))-Complex.exp (Complex.I*((-(L*∑i:Fin 4,q i*p i):ℝ):ℂ))*starRingEnd ℂ (l3 c7 (q,p))-h•(Complex.exp (Complex.I*((-(L*∑i:Fin 4,q i*p i):ℝ):ℂ))*starRingEnd ℂ (D9 c7 (q,p)))=Complex.exp (Complex.I*((-(L*∑i:Fin 4,q i*p i):ℝ):ℂ))*starRingEnd ℂ (l3 (c7+h) (q,p)-l3 c7 (q,p)-h•D9 c7 (q,p)):=by
     rw[map_sub,map_sub,Complex.real_smul,Complex.real_smul,map_mul (starRingEnd ℂ) (h:ℂ),Complex.conj_ofReal];ring
    rw[R5,norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul,RCLike.norm_conj];have e5:=aq q p;by_cases hp:p∈Bp
    ·rw[if_pos ⟨hq,hp⟩]at e5;rw[indicator_of_mem hp,Real.norm_of_nonneg (by positivity)];exact e5
    ·rw[if_neg (λh'=>hp h'.2)]at e5;rw[indicator_of_notMem hp,norm_zero];exact e5
   have cj:‖H8‖=y1*(2*Real.pi)^2*h^2*Real.sqrt (volume.real Bp):=by
    unfold H8;rw[norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top,Real.norm_of_nonneg (by positivity),ENNReal.toReal_ofNat,<-Real.sqrt_eq_rpow]
   refine(mul_le_mul_of_nonneg_left ch (by positivity)).trans ?_;rw[cj];ring_nf;exact le_rfl
  ·rw[indicator_of_notMem hq];have w6:a5.d7 (e7 L (e9 (c7+h))) (d8 L (f7 (c7+h))) q-a5.d7 (e7 L (e9 c7)) (d8 L (f7 c7)) q-h•a5.d7 (e7 L (s1 c7)) (d8 L (s2 c7)) q=0:=by
    apply Lp.ext;filter_upwards [Lp.coeFn_sub _ (h•a5.d7 (e7 L (s1 c7)) (d8 L (s2 c7)) q),Lp.coeFn_sub (a5.d7 (e7 L (e9 (c7+h))) (d8 L (f7 (c7+h))) q) (a5.d7 (e7 L (e9 c7)) (d8 L (f7 c7)) q),Lp.coeFn_smul h (a5.d7 (e7 L (s1 c7)) (d8 L (s2 c7)) q),(a5.q5 (e7 L (e9 (c7+h))) (d8 L (f7 (c7+h))) q).coeFn_toLp,(a5.q5 (e7 L (e9 c7)) (d8 L (f7 c7)) q).coeFn_toLp,(a5.q5 (e7 L (s1 c7)) (d8 L (s2 c7)) q).coeFn_toLp,Lp.coeFn_zero ℂ 2 (volume:Measure Engel)]with p j3 k0 m7 H4 P9 Q2 Q3;rw[j3,Pi.sub_apply,k0,Pi.sub_apply,m7,Pi.smul_apply];unfold a5.d7;rw[H4,P9,Q2,Q3,Pi.zero_apply];have hnot:(q,p)∉tsupport a:=λhm=>
     hq (closedBall_subset_closedBall (le_max_left Rq 1) (bE ⟨(q,p),hm,rfl⟩))
    have R6:a (q,p)=0:=image_eq_zero_of_notMem_tsupport hnot;simp[s0,l3,D9,R6]
   rw[w6,norm_zero,mul_zero]
 let M6:Lp ℝ 2 (volume:Measure Engel):=indicatorConstLp 2 measurableSet_closedBall R3.ne (((2*Real.pi)^2:ℝ)⁻¹*L^2*(y1*(2*Real.pi)^2*h^2)*Real.sqrt (volume.real Bp))
 have kt:‖m4 hL (e9 (c7+h)) (f7 (c7+h))-m4 hL (e9 c7) (f7 c7)-h•m4 hL (s1 c7) (s2 c7)‖<=‖M6‖:=by
  apply Lp.norm_le_norm_of_ae_le;filter_upwards [Lp.coeFn_sub _ (h•m4 hL (s1 c7) (s2 c7)),Lp.coeFn_sub (m4 hL (e9 (c7+h)) (f7 (c7+h))) (m4 hL (e9 c7) (f7 c7)),Lp.coeFn_smul h (m4 hL (s1 c7) (s2 c7)),K9 hL (e9 (c7+h)) (f7 (c7+h)),K9 hL (e9 c7) (f7 c7),K9 hL (s1 c7) (s2 c7),indicatorConstLp_coeFn (p:=2) (hs:=measurableSet_closedBall) (hμs:=R3.ne) (c:=((2*Real.pi)^2:ℝ)⁻¹*L^2*(y1*(2*Real.pi)^2*h^2)*Real.sqrt (volume.real Bp))]with q J9 P8 ck ku kv kw kx;rw[J9,Pi.sub_apply,P8,Pi.sub_apply,ck,Pi.smul_apply,ku,kv,kw,kx];refine(ks q).trans ?_;rw[Real.norm_of_nonneg (indicator_nonneg (λ_ _=>by positivity) q)]
 refine kt.trans ?_
 have ky:‖M6‖=K*h^2:=by
  unfold M6 K;rw[norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top,Real.norm_of_nonneg (by positivity),ENNReal.toReal_ofNat,<-Real.sqrt_eq_rpow];ring
 rw[ky,Real.norm_eq_abs,<-sq_abs h,sq,<-mul_assoc];have aj0:0<=K:=by unfold K;positivity
 have lO:K*|h|<=ε:=by
  have:=(lt_div_iff₀ (show 0<K+1 by linarith)).mp hh;nlinarith[abs_nonneg h]
 exact mul_le_mul_of_nonneg_right lO (abs_nonneg h)
lemma aV9{A:b5}(hg:p4 A) {a:a6.a7->ℂ}(ha:ContDiff ℝ ∞ a)(a9:HasCompactSupport a):∃W4:ℝ,0<=W4∧ ∀(k:ℕ) (v:L2),
  let hL:(0:ℝ)<4^k:=by positivity
  let b (qp:a6.a7):ℂ:=a qp*(k6 (a6.j0 qp):ℂ);let hb:ContDiff ℝ ∞ b:=ha.mul (Complex.ofRealCLM.contDiff.comp (k6.contDiff.comp V4));let m5:HasCompactSupport b:=a9.mul_right
  ‖f9 hL ha a9 (A.act (b5.l5 k b5.p9) v)-f9 hL hb m5 v‖<=(W4/(4:ℝ)^k)*‖v‖:=by
 obtain⟨q6,aW0,bi⟩:=aT5 hg ha a9;obtain⟨c,sW,aW1⟩:=c6.aC5
 have sX:Summable (λn:ℤ=>‖c n‖*(2*Real.pi*q6*(1+|(n:ℝ)|)^13)):=by
  have h1:=sW.mul_left (2*Real.pi*q6);refine h1.of_nonneg_of_le (λ_=>by positivity) (λn=>?_);have Y2:(1:ℝ)<=1+|(n:ℝ)|:=by linarith[abs_nonneg (n:ℝ)]
  have hpow:(1+|(n:ℝ)|)^13<=(1+|(n:ℝ)|)^14:=pow_le_pow_right₀ Y2 (by decide);have:2*Real.pi*q6*(‖c n‖*(1+|(n:ℝ)|)^13)<=2*Real.pi*q6*(‖c n‖*(1+|(n:ℝ)|)^14):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)) (by positivity);linarith
 have lQ:Summable (λn:ℤ=>‖c n‖):=sW.of_nonneg_of_le (λ_=>norm_nonneg _) (λn=>
   le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by linarith[abs_nonneg (n:ℝ)])))
 let W4:ℝ:=∑' n:ℤ,‖c n‖*(2*Real.pi*q6*(1+|(n:ℝ)|)^13);refine⟨W4,tsum_nonneg λ_=>by positivity,λk v=>?_⟩;intro hL b hb m5;let l3 (σ:ℝ) (qp:a6.a7):ℂ:=a qp*Complex.exp (2*Real.pi*Complex.I*σ*j6 qp);have e9 (σ:ℝ):ContDiff ℝ ∞ (l3 σ):=ha.mul ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp H9)).cexp);have f7 (σ:ℝ):HasCompactSupport (l3 σ):=a9.mul_right
 have sY (n:ℤ):‖f9 hL ha a9 (A.d2 (k4 (n:ℝ) k) v)-f9 hL (e9 (n:ℝ)) (f7 (n:ℝ)) v‖<=(2*Real.pi*q6*(1+|(n:ℝ)|)^13/(4:ℝ)^k)*‖v‖:=by
  let u:L2:=A.d2 (k4 (n:ℝ) k) v;have aW2:‖u‖=‖v‖:=sS A (n:ℝ) k v;let γ (σ:ℝ):L2:=f9 hL (e9 σ) (f7 σ) (A.d2 (k4 (-σ) k) u);let l1 (σ:ℝ) (qp:a6.a7):ℂ:=l3 σ qp*(j6 qp:ℂ);let D9 (σ:ℝ) (qp:a6.a7):ℂ:=(2*Real.pi*Complex.I)*l1 σ qp;have p0 (σ:ℝ):ContDiff ℝ ∞ (l1 σ):=(e9 σ).mul (Complex.ofRealCLM.contDiff.comp H9);have p1 (σ:ℝ):HasCompactSupport (l1 σ):=(f7 σ).mul_right;have s1 (σ:ℝ):ContDiff ℝ ∞ (D9 σ):=contDiff_const.mul (p0 σ);have s2 (σ:ℝ):HasCompactSupport (D9 σ):=(p1 σ).mul_left;have aW3 (σ:ℝ):HasDerivAt γ ((2*Real.pi*Complex.I)•(f9 hL (p0 σ) (p1 σ) (A.d2 (k4 (-σ) k) u)-f9 hL (e9 σ) (f7 σ) (A.n5 k (A.d2 (k4 (-σ) k) u)))) σ:=by
   have aW4:HasDerivAt (λs=>(f9 hL (e9 s) (f7 s)).restrictScalars ℝ) ((f9 hL (s1 σ) (s2 σ)).restrictScalars ℝ) σ:=k2.mr.hasFDerivAt.comp_hasDerivAt σ (aV6 hL ha a9 σ);have aW5:=aV3 A k u σ;have G7:=aW4.clm_apply aW5;refine G7.congr_deriv ?_;change f9 hL (s1 σ) (s2 σ) (A.d2 (k4 (-σ) k) u)+f9 hL (e9 σ) (f7 σ) ((-2*Real.pi*Complex.I)•A.n5 k (A.d2 (k4 (-σ) k) u))=_;have lR:f9 hL (s1 σ) (s2 σ) (A.d2 (k4 (-σ) k) u)=(2*Real.pi*Complex.I)•f9 hL (p0 σ) (p1 σ) (A.d2 (k4 (-σ) k) u):=by
    apply Lp.ext;filter_upwards [Q8 hL (s1 σ) (s2 σ) _,Lp.coeFn_smul (2*Real.pi*Complex.I) (f9 hL (p0 σ) (p1 σ) _),Q8 hL (p0 σ) (p1 σ) _]with q h1 h2 h3;rw[h1,h2,Pi.smul_apply,h3,qB hL (2*Real.pi*Complex.I) (p0 σ) (p1 σ) (s1 σ) (s2 σ) q,inner_smul_left,RingHomCompTriple.comp_apply,RingHom.id_apply,smul_eq_mul]
   rw[lR,map_smul,smul_sub];have E6:(-2*Real.pi*Complex.I)•f9 hL (e9 σ) (f7 σ) (A.n5 k (A.d2 (k4 (-σ) k) u))=-((2*Real.pi*Complex.I)•f9 hL (e9 σ) (f7 σ) (A.n5 k (A.d2 (k4 (-σ) k) u))):=by
    rw[show(-2*Real.pi*Complex.I:ℂ)=-(2*Real.pi*Complex.I) by ring,neg_smul]
   rw[E6,sub_eq_add_neg]
  have aW6:∀σ∈uIcc (0:ℝ) (n:ℝ),‖(2*Real.pi*Complex.I)•(f9 hL (p0 σ) (p1 σ) (A.d2 (k4 (-σ) k) u)-f9 hL (e9 σ) (f7 σ) (A.n5 k (A.d2 (k4 (-σ) k) u)))‖<=(2*Real.pi*q6*(1+|(n:ℝ)|)^12/(4:ℝ)^k)*‖v‖:=by
   intro σ hσ;have aj1: |σ|<=|(n:ℝ)|:=by
    rw[uIcc]at hσ;rcases le_total (0:ℝ) (n:ℝ)with e5 | e5
    ·rw[min_eq_left e5,max_eq_right e5]at hσ;rw[abs_of_nonneg hσ.1,abs_of_nonneg e5];exact hσ.2
    ·rw[min_eq_right e5,max_eq_left e5]at hσ;rw[abs_of_nonpos hσ.2,abs_of_nonpos e5];linarith[hσ.1]
   rw[norm_smul,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le];have hc:=bi k σ (A.d2 (k4 (-σ) k) u);rw[sS,aW2]at hc;refine(mul_le_mul_of_nonneg_left hc (by positivity)).trans ?_;have hpow:(1+|σ|)^12<=(1+|(n:ℝ)|)^12:=pow_le_pow_left₀ (by positivity) (by linarith) 12;have h1:q6*(1+|σ|)^12/(4:ℝ)^k<=q6*(1+|(n:ℝ)|)^12/(4:ℝ)^k:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow aW0.le) (by positivity);have h2:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (norm_nonneg v)) (show 0<=2*Real.pi by positivity);exact h2.trans_eq (by ring)
  have C8:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (λσ _=>(aW3 σ).hasDerivWithinAt) aW6 (convex_uIcc 0 (n:ℝ)) left_mem_uIcc right_mem_uIcc;have jY:γ 0=f9 hL ha a9 (A.d2 (k4 (n:ℝ) k) v):=by
   dsimp only[γ];rw[neg_zero,sT];have hq (f:a6.a7->ℂ) (hf:ContDiff ℝ ∞ f) (v6:HasCompactSupport f) (h:a=f):f9 hL hf v6=f9 hL ha a9:=by subst h;rfl
   exact congrArg (λT:v5=>T u) (hq (l3 0) (e9 0) (f7 0) (by funext qp;simp[l3]))
  have aW7:γ (n:ℝ)=f9 hL (e9 (n:ℝ)) (f7 (n:ℝ)) v:=by
   dsimp only[γ,u];rw[<-aV1,neg_add_cancel,sT]
  rw[aW7,jY,norm_sub_rev]at C8;refine C8.trans ?_;rw[sub_zero,Real.norm_eq_abs];have U5: |(n:ℝ)|<=1+|(n:ℝ)|:=by linarith
  have aW8:(1+|(n:ℝ)|)^12*|(n:ℝ)|<=(1+|(n:ℝ)|)^13:=by
   rw[pow_succ];exact mul_le_mul_of_nonneg_left U5 (by positivity)
  have D3:0<=2*Real.pi*q6/(4:ℝ)^k*‖v‖:=by positivity
  have cp:2*Real.pi*q6*(1+|(n:ℝ)|)^12/(4:ℝ)^k*‖v‖*|(n:ℝ)|=(2*Real.pi*q6/(4:ℝ)^k*‖v‖)*((1+|(n:ℝ)|)^12*|(n:ℝ)|):=by ring
  have aW9:2*Real.pi*q6*(1+|(n:ℝ)|)^13/(4:ℝ)^k*‖v‖=(2*Real.pi*q6/(4:ℝ)^k*‖v‖)*(1+|(n:ℝ)|)^13:=by ring
  rw[cp,aW9];exact mul_le_mul_of_nonneg_left aW8 D3
 have U9:∀ε>0,∃s₀:Finset ℤ,∀s:Finset ℤ,s₀⊆s→∀y∈Icc (0:ℝ) 1,‖(∑n∈s,c n*Complex.exp (2*Real.pi*Complex.I*n*y))-c6.l0 y‖<=ε:=by
  intro ε hε;obtain⟨s₀,cr⟩:=summable_iff_vanishing_norm.mp lQ ε hε;refine⟨s₀,λs hs y hy=>?_⟩;have aX0:=aW1 y hy;have P5:HasSum (λn:ℤ=>if n∈s then 0 else c n*Complex.exp (2*Real.pi*Complex.I*n*y)) (c6.l0 y- ∑n∈s,c n*Complex.exp (2*Real.pi*Complex.I*n*y)):=by
   have aX1:HasSum (λn:ℤ=>if n∈s then c n*Complex.exp (2*Real.pi*Complex.I*n*y)else 0) (∑n∈s,c n*Complex.exp (2*Real.pi*Complex.I*n*y)):=by
    have h:=hasSum_sum_of_ne_finset_zero (s:=s) (L:= .unconditional ℤ) (f:=λn:ℤ=>if n∈s then c n*Complex.exp (2*Real.pi*Complex.I*n*y)else 0) (λn hn=>if_neg hn);simpa only[Finset.sum_ite_mem,Finset.inter_self]using h
   refine(aX0.sub aX1).congr_fun λn=>?_;by_cases hn:n∈s<;>simp[hn]
  have sZ:Summable (λn:ℤ=>‖if n∈s then(0:ℂ)else c n*Complex.exp (2*Real.pi*Complex.I*n*y)‖):=by
   refine lQ.of_nonneg_of_le (λ_=>norm_nonneg _) (λn=>?_);by_cases hn:n∈s
   ·simp[hn]
   ·simp only[if_neg hn,norm_mul];have h1:‖Complex.exp (2*Real.pi*Complex.I*n*y)‖=1:=by
     have C9:2*Real.pi*Complex.I*(n:ℂ)*(y:ℂ)=((2*Real.pi*(n:ℝ)*y:ℝ):ℂ)*Complex.I:=by push_cast;ring
     rw[C9,Complex.norm_exp_ofReal_mul_I]
    rw[h1,mul_one]
  rw[norm_sub_rev,<-P5.tsum_eq];refine(norm_tsum_le_tsum_norm sZ).trans ?_
  have sb:Summable (λn:ℤ=>if n∈s then(0:ℝ)else ‖c n‖):=lQ.of_nonneg_of_le (λn=>by split_ifs<;>positivity) (λn=>by split_ifs<;>simp)
  have aX2:(∑' n:ℤ,‖if n∈s then(0:ℂ)else c n*Complex.exp (2*Real.pi*Complex.I*n*y)‖)<=∑' n:ℤ,if n∈s then(0:ℝ)else ‖c n‖:=by
   refine Summable.tsum_le_tsum (λn=>?_) sZ sb;by_cases hn:n∈s
   ·simp[hn]
   ·simp only[if_neg hn,norm_mul];have h1:‖Complex.exp (2*Real.pi*Complex.I*n*y)‖=1:=by
     have C9:2*Real.pi*Complex.I*(n:ℂ)*(y:ℂ)=((2*Real.pi*(n:ℝ)*y:ℝ):ℂ)*Complex.I:=by push_cast;ring
     rw[C9,Complex.norm_exp_ofReal_mul_I]
    rw[h1,mul_one]
  refine aX2.trans ?_;refine le_of_tendsto sb.hasSum (Eventually.of_forall λt=>?_);have aX3:Disjoint (t \ s) s₀:=by
   rw[Finset.disjoint_left];intro n hn1 hn2;exact(Finset.mem_sdiff.mp hn1).2 (hs hn2)
  have aX6:(∑n∈t,if n∈s then(0:ℝ)else ‖c n‖)=∑n∈t \ s,‖c n‖:=by
   rw[Finset.sdiff_eq_filter,Finset.sum_filter];exact Finset.sum_congr rfl λn _=>by by_cases h:n∈s<;>simp[h]
  rw[aX6];have bG:=cr (t \ s) aX3;rw[Real.norm_of_nonneg (Finset.sum_nonneg λ_ _=>norm_nonneg _)]at bG;exact bG.le
 have aX7:HasSum (λn:ℤ=>c n•f9 hL ha a9 (A.d2 (k4 (n:ℝ) k) v)) (f9 hL ha a9 (A.act (b5.l5 k b5.p9) v)):=by
  have aX8:HasSum (λn:ℤ=>c n•A.d2 (k4 (n:ℝ) k) v) (A.act (b5.l5 k b5.p9) v):=by
   rw[HasSum,Metric.tendsto_nhds];intro ε hε;obtain⟨s₀,cr⟩:=U9 (ε/(2*(‖v‖+1))) (by positivity);filter_upwards [Filter.mem_atTop s₀]with s hs;rw[dist_eq_norm];let gC:b5.l2:=(∑n∈s,c n•k4 (n:ℝ) k)-⟨λx=>(b5.l5 k b5.p9 x:ℂ),Complex.continuous_ofReal.comp (b5.l5 k b5.p9).continuous⟩;have cq:(∑n∈s,c n•A.d2 (k4 (n:ℝ) k) v)-A.act (b5.l5 k b5.p9) v=A.d2 gC v:=by
    unfold gC;rw[lL,sV];congr 1;refine Finset.induction_on s ?_ ?_
    ·simp only[Finset.sum_empty];have h0:A.d2 (0:b5.l2) v=0:=by
      unfold b5.d2;have hr:b5.m6 (0:b5.l2)=0:=ContinuousMap.ext λ_=>rfl
      have hi:b5.m2 (0:b5.l2)=0:=ContinuousMap.ext λ_=>rfl
      rw[hr,hi,map_zero,smul_zero,add_zero,ContinuousLinearMap.zero_apply]
     exact h0.symm
    ·intro n t cs iht;rw[Finset.sum_insert cs,Finset.sum_insert cs,aV2,lM,iht]
   rw[cq];refine(sU A gC v).trans_lt ?_;have aX9:‖gC‖<=ε/(2*(‖v‖+1)):=by
    refine(ContinuousMap.norm_le _ (by positivity)).mpr λx=>?_;have aY0:gC x=(∑n∈s,c n*Complex.exp (2*Real.pi*Complex.I*n*b5.l6 k x))-c6.l0 (b5.l6 k x):=by
     dsimp only[gC,k4];simp only[ContinuousMap.sub_apply,ContinuousMap.coe_sum,Finset.sum_apply,ContinuousMap.smul_apply,ContinuousMap.coe_mk,smul_eq_mul];congr 1;exact(aR9 (b5.fk k x)).symm
    rw[aY0];exact cr s hs (b5.l6 k x) (b5.dL k x)
   have h1:‖gC‖*‖v‖<=ε/(2*(‖v‖+1))*‖v‖:=mul_le_mul_of_nonneg_right aX9 (norm_nonneg v);have h2:ε/(2*(‖v‖+1))*‖v‖<ε:=by
    have j7:0<2*(‖v‖+1):=by positivity
    rw[div_mul_eq_mul_div,div_lt_iff₀ j7];nlinarith[norm_nonneg v]
   exact h1.trans_lt h2
  have q7:=(f9 hL ha a9).continuous;simpa only[Function.comp_def,map_smul]using aX8.map (f9 hL ha a9) q7
 have aY1:HasSum (λn:ℤ=>c n•f9 hL (e9 (n:ℝ)) (f7 (n:ℝ)) v) (f9 hL hb m5 v):=by
  obtain⟨Rq,bE⟩:=(a9.image continuous_fst).isBounded.subset_closedBall (0:Engel);obtain⟨Rp,cf⟩:=(a9.image continuous_snd).isBounded.subset_closedBall (0:Engel);let Bq:Set Engel:=closedBall 0 (max Rq 1);let Bp:Set Engel:=closedBall 0 (max Rp 1);have R3:volume Bq<⊤:=(isCompact_closedBall _ _).measure_lt_top;have R4:volume Bp<⊤:=(isCompact_closedBall _ _).measure_lt_top;obtain⟨Ma,lP⟩:=a9.exists_bound_of_continuous ha.continuous;let y1:ℝ:=max Ma 0;let B5:ℝ:=((2*Real.pi)^2:ℝ)⁻¹*((4:ℝ)^k)^2*y1*Real.sqrt (volume.real Bp)*Real.sqrt (volume.real Bq);have aj2:0<=B5:=by unfold B5;positivity
  rw[HasSum,Metric.tendsto_nhds];intro ε hε;obtain⟨s₀,cr⟩:=U9 (ε/(2*(B5+1)*(‖v‖+1))) (by positivity);filter_upwards [Filter.mem_atTop s₀]with s hs;rw[dist_eq_norm];let W5 (qp:a6.a7):ℂ:=(∑n∈s,c n*l3 (n:ℝ) qp)-b qp;have A2:ContDiff ℝ ∞ W5:=(ContDiff.sum (s:=s) λ(n:ℤ) _=>contDiff_const.mul (e9 (n:ℝ))).sub hb;have A3:HasCompactSupport W5:=HasCompactSupport.intro a9.isCompact λqp hn=>by
    have R6:a qp=0:=image_eq_zero_of_notMem_tsupport hn;simp[W5,l3,b,R6]
  have cq:(∑n∈s,c n•f9 hL (e9 (n:ℝ)) (f7 (n:ℝ)) v)-f9 hL hb m5 v=
   f9 hL A2 A3 v:=by
   apply Lp.ext
   have aY2:((∑n∈s,c n•f9 hL (e9 (n:ℝ)) (f7 (n:ℝ)) v:L2):Engel->ℂ)=ᵐ[volume] λq=>∑n∈s,c n*inner ℂ (c9 hL (e9 (n:ℝ)) (f7 (n:ℝ)) q) v:=by
    refine Finset.induction_on s ?_ ?_
    ·simp only[Finset.sum_empty];exact Lp.coeFn_zero ℂ 2 (volume:Measure Engel)
    ·intro n t cs iht;rw[Finset.sum_insert cs];filter_upwards [Lp.coeFn_add (c n•f9 hL (e9 (n:ℝ)) (f7 (n:ℝ)) v) _,Lp.coeFn_smul (c n) (f9 hL (e9 (n:ℝ)) (f7 (n:ℝ)) v),Q8 hL (e9 (n:ℝ)) (f7 (n:ℝ)) v,iht]with q h1 h2 h3 h4;rw[h1,Pi.add_apply,h2,Pi.smul_apply,h3,h4,smul_eq_mul,Finset.sum_insert cs]
   filter_upwards [Lp.coeFn_sub _ (f9 hL hb m5 v),aY2,Q8 hL hb m5 v,Q8 hL A2 A3 v]with q h1 h2 h3 h4;rw[h1,Pi.sub_apply,h2,h3,h4];rw[D7 hL A2 A3 q v,D7 hL hb m5 q v];simp_rw[D7 hL (e9 _) (f7 _) q v]
   have hi (g:a6.a7->ℂ) (M5:ContDiff ℝ ∞ g) (l4:HasCompactSupport g):Integrable (λr=>d5 ((4:ℝ)^k) g q r*v r) volume:=by
    refine(MeasureTheory.L2.integrable_inner (c9 hL M5 l4 q) v).congr ?_;filter_upwards [u5 hL M5 l4 q]with r hr;rw[hr,RCLike.inner_apply',Z6]
   simp_rw[<-integral_const_mul];rw[<-integral_finset_sum s (λn _=>(hi _ (e9 (n:ℝ)) (f7 (n:ℝ))).const_mul (c n)),<-integral_sub (integrable_finset_sum s (λn _=>(hi _ (e9 (n:ℝ)) (f7 (n:ℝ))).const_mul (c n))) (hi b hb m5)];refine integral_congr_ae (ae_of_all _ λr=>?_);dsimp only;simp only[<-mul_assoc];rw[<-Finset.sum_mul,<-sub_mul];congr 1;unfold d5;let sc:ℂ:=(((2*Real.pi)^4:ℝ)⁻¹*((4:ℝ)^k)^4:ℝ)
   have P4 (w:ℂ):((2*Real.pi)^4:ℝ)⁻¹•(((4:ℝ)^k)^4:ℝ)•w=sc*w:=by
    rw[smul_smul,Complex.real_smul]
   have lR (J:ℤ->ℂ):(∑i∈s,c i*(sc*J i))=sc*∑i∈s,c i*J i:=by
    rw[Finset.mul_sum];exact Finset.sum_congr rfl λi _=>by ring
   simp only[P4];rw[lR,<-mul_sub];congr 1
   have lS (g:a6.a7->ℂ) (M5:ContDiff ℝ ∞ g) (l4:HasCompactSupport g):Integrable (λp:Engel=>Complex.exp (Complex.I*(((4:ℝ)^k*∑i:Fin 4,(q i-r i)*p i:ℝ):ℂ))*g (q,p)) volume:=by
    have aD:HasCompactSupport (λp:Engel=>g (q,p)):=(l4.image continuous_snd).of_isClosed_subset (isClosed_tsupport _) (closure_minimal (λp hp=>⟨(q,p),subset_closure hp,rfl⟩) (l4.image continuous_snd).isClosed);exact((by fun_prop:Continuous λp:Engel=>
     Complex.exp (Complex.I*(((4:ℝ)^k*∑i:Fin 4,(q i-r i)*p i:ℝ):ℂ))).mul
     (M5.continuous.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport aD.mul_left
   simp_rw[<-integral_const_mul];rw[<-integral_finset_sum s (λn _=>(lS _ (e9 (n:ℝ)) (f7 (n:ℝ))).const_mul (c n)),<-integral_sub (integrable_finset_sum s (λn _=>(lS _ (e9 (n:ℝ)) (f7 (n:ℝ))).const_mul (c n))) (lS b hb m5)];refine integral_congr_ae (ae_of_all _ λp=>?_);dsimp only[W5];rw[mul_sub,Finset.mul_sum s];congr 1;refine Finset.sum_congr rfl λn _=>by ring
  rw[cq];have aY3:‖f9 hL A2 A3 v‖<=‖m4 hL A2 A3‖*‖v‖:=by
   unfold f9;have:=k2.mq (m4 hL A2 A3);rw[one_mul]at this;exact(k2.op (m4 hL A2 A3)).restrictScalars ℝ |>.le_of_opNorm_le this v
  refine aY3.trans_lt ?_;let M9:ℝ:=ε/(2*(B5+1)*(‖v‖+1));have aj3:0<M9:=by unfold M9;positivity
  have aY4:‖m4 hL A2 A3‖<=B5*M9:=by
   let M6:Lp ℝ 2 (volume:Measure Engel):=indicatorConstLp 2 measurableSet_closedBall R3.ne (((2*Real.pi)^2:ℝ)⁻¹*((4:ℝ)^k)^2*(y1*M9)*Real.sqrt (volume.real Bp));have e5:‖m4 hL A2 A3‖<=‖M6‖:=by
    apply Lp.norm_le_norm_of_ae_le;filter_upwards [K9 hL A2 A3,indicatorConstLp_coeFn (p:=2) (hs:=measurableSet_closedBall) (hμs:=R3.ne) (c:=((2*Real.pi)^2:ℝ)⁻¹*((4:ℝ)^k)^2*(y1*M9)*Real.sqrt (volume.real Bp))]with q J9 P8;rw[J9,P8,c9,ka];by_cases hq:q∈Bq
    ·rw[indicator_of_mem hq,Real.norm_of_nonneg (by positivity)];let H8:Lp ℝ 2 (volume:Measure Engel):=indicatorConstLp 2 measurableSet_closedBall R4.ne (y1*M9);have ch:‖a5.d7 (e7 ((4:ℝ)^k) A2) (d8 ((4:ℝ)^k) A3) q‖<=‖H8‖:=by
      apply Lp.norm_le_norm_of_ae_le;filter_upwards [(a5.q5 (e7 ((4:ℝ)^k) A2) (d8 ((4:ℝ)^k) A3) q).coeFn_toLp,indicatorConstLp_coeFn (p:=2) (hs:=measurableSet_closedBall) (hμs:=R4.ne) (c:=y1*M9)]with p j3 k0;unfold a5.d7;rw[j3,k0,s0,norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul,RCLike.norm_conj];by_cases hp:p∈Bp
      ·rw[indicator_of_mem hp,Real.norm_of_nonneg (by positivity)];have R5:W5 (q,p)=a (q,p)*((∑n∈s,c n*Complex.exp (2*Real.pi*Complex.I*n*j6 (q,p)))-c6.l0 (j6 (q,p))):=by
        dsimp only[W5,l3,b];rw[aR8,mul_sub,Finset.mul_sum];congr 1;exact Finset.sum_congr rfl λn _=>by push_cast;ring
       rw[R5,norm_mul];exact mul_le_mul ((lP (q,p)).trans (le_max_left _ _)) (cr s hs (j6 (q,p)) ⟨(sI _).le,sJ _⟩) (norm_nonneg _) (le_max_right _ _)
      ·rw[indicator_of_notMem hp,norm_zero];have hnot:(q,p)∉tsupport a:=λhm=>
        hp (closedBall_subset_closedBall (le_max_left Rp 1) (cf ⟨(q,p),hm,rfl⟩))
       have R6:a (q,p)=0:=image_eq_zero_of_notMem_tsupport hnot;simp[W5,l3,b,R6]
     have cj:‖H8‖=y1*M9*Real.sqrt (volume.real Bp):=by
      unfold H8;rw[norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top,Real.norm_of_nonneg (by positivity),ENNReal.toReal_ofNat,<-Real.sqrt_eq_rpow]
     refine(mul_le_mul_of_nonneg_left ch (by positivity)).trans_eq ?_;rw[cj];ring
    ·rw[indicator_of_notMem hq,norm_zero];have hz:a5.d7 (e7 ((4:ℝ)^k) A2) (d8 ((4:ℝ)^k) A3) q=0:=by
      apply Lp.ext;filter_upwards [(a5.q5 (e7 ((4:ℝ)^k) A2) (d8 ((4:ℝ)^k) A3) q).coeFn_toLp,Lp.coeFn_zero ℂ 2 (volume:Measure Engel)]with p j3 k0;unfold a5.d7;rw[j3,k0,Pi.zero_apply];have hnot:(q,p)∉tsupport a:=λhm=>
       hq (closedBall_subset_closedBall (le_max_left Rq 1) (bE ⟨(q,p),hm,rfl⟩))
      have R6:a (q,p)=0:=image_eq_zero_of_notMem_tsupport hnot;simp[s0,W5,l3,b,R6]
     rw[hz,norm_zero,mul_zero]
   refine e5.trans ?_;unfold M6 B5;rw[norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top,Real.norm_of_nonneg (by positivity),ENNReal.toReal_ofNat,<-Real.sqrt_eq_rpow];ring_nf;exact le_rfl
  have h1:‖m4 hL A2 A3‖*‖v‖<=B5*M9*‖v‖:=mul_le_mul_of_nonneg_right aY4 (norm_nonneg v);refine h1.trans_lt ?_;have j7:0<2*(B5+1)*(‖v‖+1):=by positivity
  unfold M9;have q8:B5*‖v‖<2*(B5+1)*(‖v‖+1):=by nlinarith[norm_nonneg v]
  calc
   B5*(ε/(2*(B5+1)*(‖v‖+1)))*‖v‖
   =ε*(B5*‖v‖/(2*(B5+1)*(‖v‖+1))):=by ring
   _<ε*1:=mul_lt_mul_of_pos_left ((div_lt_one j7).mpr q8) hε
   _=ε:=mul_one ε
 have aY5:=aX7.sub aY1
 have se:Summable (λn:ℤ=>‖c n•f9 hL ha a9 (A.d2 (k4 (n:ℝ) k) v)-c n•f9 hL (e9 (n:ℝ)) (f7 (n:ℝ)) v‖):=by
  refine(sX.mul_right (‖v‖/(4:ℝ)^k)).of_nonneg_of_le (λ_=>norm_nonneg _) (λn=>?_);rw[<-smul_sub,norm_smul];refine(mul_le_mul_of_nonneg_left (sY n) (norm_nonneg _)).trans_eq ?_;ring
 rw[<-aY5.tsum_eq];refine(norm_tsum_le_tsum_norm se).trans ?_
 have aY6:(∑' n:ℤ,‖c n•f9 hL ha a9 (A.d2 (k4 (n:ℝ) k) v)-c n•f9 hL (e9 (n:ℝ)) (f7 (n:ℝ)) v‖)<=∑' n:ℤ,(‖c n‖*(2*Real.pi*q6*(1+|(n:ℝ)|)^13))*(‖v‖/(4:ℝ)^k):=Summable.tsum_le_tsum (λn=>by
   rw[<-smul_sub,norm_smul];exact(mul_le_mul_of_nonneg_left (sY n) (norm_nonneg _)).trans_eq (by ring))
   se (sX.mul_right _)
 refine aY6.trans ?_;rw[tsum_mul_right];exact(show W4*(‖v‖/(4:ℝ)^k)=W4/(4:ℝ)^k*‖v‖ by ring).le
lemma lU(i:Fin 4)(k:ℕ)(f:Engel->ℂ):a5.d9 i (k+1) f=a5.d9 i k (a5.a8 i f):=by
 induction k with
 | zero=>rfl
 | succ m ih=>
  change a5.a8 i (a5.d9 i (m+1) f)=a5.a8 i (a5.d9 i m (a5.a8 i f));rw[ih]
lemma sf(i:Fin 4)(k:ℕ){f g:Engel->ℂ}(hf:ContDiff ℝ ∞ f)(hg:ContDiff ℝ ∞ g):a5.d9 i k (λx=>f x+g x)=λx=>a5.d9 i k f x+a5.d9 i k g x:=by
 induction k with
 | zero=>rfl
 | succ m ih=>
  funext x;change a5.a8 i (a5.d9 i m (λy=>f y+g y)) x=_;rw[ih];have hd:HasFDerivAt (λy=>a5.d9 i m f y+a5.d9 i m g y) _ x:=((a5.am i m hf).differentiable (by simp) x).hasFDerivAt.add ((a5.am i m hg).differentiable (by simp) x).hasFDerivAt;change fderiv ℝ _ x (Pi.single i 1)=_;rw[hd.fderiv];rfl
lemma aY7(i:Fin 4)(k:ℕ){S:Set Engel}:∀ {f g:Engel->ℂ},ContDiff ℝ ∞ f->ContDiff ℝ ∞ g→∀ {A B:ℝ},0<=A→ 0<=B→(∀r≤k,∀x∈S,‖a5.d9 i r f x‖<=A)→(∀r≤k,∀x∈S,‖a5.d9 i r g x‖<=B)→∀x∈S,‖a5.d9 i k (λy=>f y*g y) x‖<=2^k*A*B:=by
 induction k with
 | zero=>
  intro f g _ _ A B hA hB ei ej x hx;simp only[a5.d9,pow_zero,one_mul,norm_mul];exact mul_le_mul (ei 0 le_rfl x hx) (ej 0 le_rfl x hx) (norm_nonneg _) hA
 | succ m ih=>
  intro f g hf hg A B hA hB ei ej x hx;rw[lU];have q9:a5.a8 i (λy=>f y*g y)=λy=>a5.a8 i f y*g y+f y*a5.a8 i g y:=funext λy=>K6 i hf hg y
  rw[q9,sf i m ((a5.j8 i hf).mul hg) (hf.mul (a5.j8 i hg))];dsimp only;have h1:=ih (a5.j8 i hf) hg hA hB (λr hr y hy=>by rw[<-lU];exact ei (r+1) (by omega) y hy) (λr hr y hy=>ej r (by omega) y hy) x hx;have h2:=ih hf (a5.j8 i hg) hA hB (λr hr y hy=>ei r (by omega) y hy) (λr hr y hy=>by rw[<-lU];exact ej (r+1) (by omega) y hy) x hx;refine(norm_add_le _ _).trans ?_;rw[pow_succ];linarith
lemma bJ(j:ℕ):ContDiff ℝ ∞ (k1.q3 j):=by
 have heq:k1.q3 j=λp=>(volume.real (l9 j))⁻¹•k9.F4 (l9 j) (λ_=>(1:ℂ)) p:=by
  funext p;unfold k1.q3 k9.F4;congr 1;refine setIntegral_congr_fun measurableSet_closedBall λy _=>?_;simp[k1.G0,k9.n9]
 rw[heq];exact(k9.pU (isCompact_closedBall _ _) continuous_const).const_smul _
lemma aY8{A:b5}(hg:p4 A)(j:ℕ) {a:a6.a7->ℂ}(ha:ContDiff ℝ ∞ a)(a9:HasCompactSupport a):
 let N0 (p:Engel):ℂ:=a (0,p)*(k6 (p 0^2+p 1^2):ℂ)*(((2*Real.pi)^2:ℝ)⁻¹•k1.q3 j p);have ek:ContDiff ℝ ∞ N0:=((ha.comp (contDiff_const.prodMk contDiff_id)).mul (Complex.ofRealCLM.contDiff.comp (k6.contDiff.comp (((contDiff_apply ℝ ℝ 0).pow 2).add ((contDiff_apply ℝ ℝ 1).pow 2))))).mul ((bJ j).const_smul _)
 have el:HasCompactSupport N0:=by
  have aY9:HasCompactSupport (λp:Engel=>a (0,p)):=(a9.image continuous_snd).of_isClosed_subset (isClosed_tsupport _) (closure_minimal (λp hp=>⟨(0,p),subset_closure hp,rfl⟩) (a9.image continuous_snd).isClosed);exact(aY9.mul_right).mul_right
 let g:L2:=c8.c5.symm ((ek.continuous.memLp_of_hasCompactSupport el).toLp N0)
 ∃M:ℝ,b5.E4 (λk=>f9 (show(0:ℝ)<4^k by positivity) ha a9 (A.e6 j k 0)) g M:=by
 intro N0 ek el g;let b (qp:a6.a7):ℂ:=a qp*(k6 (a6.j0 qp):ℂ);have hb:ContDiff ℝ ∞ b:=ha.mul (Complex.ofRealCLM.contDiff.comp (k6.contDiff.comp V4));have m5:HasCompactSupport b:=a9.mul_right;obtain⟨W4,aj4,bi⟩:=aV9 hg ha a9;have bK:MemLp N0 2 volume:=ek.continuous.memLp_of_hasCompactSupport el;have aZ0:Integrable (bK.toLp N0:Engel->ℂ) volume:=(ek.continuous.integrable_of_hasCompactSupport el).congr bK.coeFn_toLp.symm;let eo (x:Engel):ℂ:=((2*Real.pi)^4:ℝ)⁻¹• ∫p:Engel,Complex.exp (Complex.I*((∑i:Fin 4,x i*p i:ℝ):ℂ))*(b (0,p)*k1.q3 j p)
 have aZ1:(g:Engel->ℂ)=ᵐ[volume] eo:=by
  filter_upwards [c8.jq (bK.toLp N0) aZ0]with x hx;change(c8.c5.symm (bK.toLp N0):Engel->ℂ) x=eo x;rw[hx];have heq:(∫p:Engel,Complex.exp (Complex.I*((∑i:Fin 4,x i*p i:ℝ):ℂ))*(bK.toLp N0:Engel->ℂ) p)=((2*Real.pi)^2:ℝ)⁻¹• ∫p:Engel,Complex.exp (Complex.I*((∑i:Fin 4,x i*p i:ℝ):ℂ))*(b (0,p)*k1.q3 j p):=by
   rw[<-integral_smul];refine integral_congr_ae (bK.coeFn_toLp.mono λp hp=>?_);dsimp only;rw[hp];dsimp only[N0,b,a6.j0,a6.b9];simp only[Pi.zero_apply,zero_mul,add_zero,zero_pow (by decide:2≠0),zero_div,Complex.real_smul];ring
  rw[heq,smul_smul];unfold eo;congr 1;have H1:(2*Real.pi:ℝ)≠0:=by positivity
  field_simp[H1]
 obtain⟨R,hR⟩:=(m5.image continuous_snd).isBounded.subset_closedBall (0:Engel);let B:Set Engel:=closedBall 0 (max R 1);have aG:IsCompact B:=isCompact_closedBall _ _;have C7:volume B<⊤:=aG.measure_lt_top
 have B1:∀q p:Engel,p∉B->b (q,p)=0:=λq p hp=>
  image_eq_zero_of_notMem_tsupport λhm=>
   hp (closedBall_subset_closedBall (le_max_left R 1) (hR ⟨(q,p),hm,rfl⟩))
 have aZ2:∃Mb:ℝ,0<=Mb∧ ∀(i:Fin 4) (r:ℕ),r<=9→∀(q p:Engel),‖c6.d4 i r b (q,p)-c6.d4 i r b (0,p)‖<=Mb*‖q‖:=by
  have h1:∀(i:Fin 4) (r:ℕ),∃M:ℝ,0<=M∧ ∀(q p:Engel),‖c6.d4 i r b (q,p)-c6.d4 i r b (0,p)‖<=M*‖q‖:=by
   intro i r;have p5:ContDiff ℝ ∞ (c6.d4 i r b):=by
    induction r with
    | zero=>exact hb
    | succ m ih=>exact c6.V0 i ih
   have Z9:tsupport (c6.d4 i r b)⊆tsupport b:=by
    clear p5
    induction r with
    | zero=>exact Subset.rfl
    | succ m ih=>exact(c6.ar i _).trans ih
   have hcomp:HasCompactSupport (c6.d4 i r b):=m5.of_isClosed_subset (isClosed_tsupport _) Z9;obtain⟨M,hM⟩:=(hcomp.fderiv ℝ).exists_bound_of_continuous (p5.continuous_fderiv (by simp));refine⟨max M 0,le_max_right _ _,λq p=>?_⟩;let γ (s:ℝ):ℂ:=c6.d4 i r b (s•q,p);have N9:∀s∈Icc (0:ℝ) 1,HasDerivWithinAt γ (fderiv ℝ (c6.d4 i r b) (s•q,p) (q,0)) (Icc 0 1) s:=λs _=>by
    have Z0:HasDerivAt (λt:ℝ=>(t•q,p)) (q,(0:Engel)) s:=(show HasDerivAt (λt:ℝ=>t•q) q s by simpa using(hasDerivAt_id s).smul_const q).prodMk (hasDerivAt_const s p);exact((p5.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s Z0).hasDerivWithinAt
   have H2:∀s∈Icc (0:ℝ) 1,‖fderiv ℝ (c6.d4 i r b) (s•q,p) (q,0)‖<=max M 0*‖q‖:=λs _=>by
    refine(ContinuousLinearMap.le_opNorm _ (q,(0:Engel))).trans ?_;have hqn:‖(q,(0:Engel))‖=‖q‖:=by simp[Prod.norm_def]
    rw[hqn];exact mul_le_mul_of_nonneg_right ((hM _).trans (le_max_left _ _)) (norm_nonneg q)
   have C8:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le N9 H2 (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one);simpa[γ]using C8
  choose M hM Q4 using h1;refine⟨∑i:Fin 4,∑r∈Finset.range 10,M i r,Finset.sum_nonneg λi _=>Finset.sum_nonneg λr _=>hM i r,λi r hr q p=>?_⟩;refine(Q4 i r q p).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg q));have t9:M i r<=∑r'∈Finset.range 10,M i r':=Finset.single_le_sum (λr' _=>hM i r') (Finset.mem_range.mpr (by omega));have al:(∑r'∈Finset.range 10,M i r')<=∑i':Fin 4,∑r'∈Finset.range 10,M i' r':=Finset.single_le_sum (λi' _=>Finset.sum_nonneg λr' _=>hM i' r') (Finset.mem_univ i);linarith
 obtain⟨Mb,Q4,sg⟩:=aZ2
 have aZ4:∃x1:ℝ,0<=x1∧ ∀(i:Fin 4) (r:ℕ),r<=9→∀p∈B,‖a5.d9 i r (k1.q3 j) p‖<=x1:=by
  have h1 (i:Fin 4) (r:ℕ):∃M:ℝ,0<=M∧ ∀p∈B,‖a5.d9 i r (k1.q3 j) p‖<=M:=by
   obtain⟨M,hM⟩:=aG.exists_bound_of_continuousOn (a5.am i r (bJ j)).continuous.continuousOn;exact⟨max M 0,le_max_right _ _,λp hp=>(hM p hp).trans (le_max_left _ _)⟩
  choose M hM Q4 using h1;refine⟨∑i:Fin 4,∑r∈Finset.range 10,M i r,Finset.sum_nonneg λi _=>Finset.sum_nonneg λr _=>hM i r,λi r hr p hp=>?_⟩;refine(Q4 i r p hp).trans ?_;have t9:M i r<=∑r'∈Finset.range 10,M i r':=Finset.single_le_sum (λr' _=>hM i r') (Finset.mem_range.mpr (by omega));have al:(∑r'∈Finset.range 10,M i r')<=∑i':Fin 4,∑r'∈Finset.range 10,M i' r':=Finset.single_le_sum (λi' _=>Finset.sum_nonneg λr' _=>hM i' r') (Finset.mem_univ i);linarith
 obtain⟨x1,aZ5,sh⟩:=aZ4;let C2:ℝ:=((2*Real.pi)^4:ℝ)⁻¹*(2^9*(volume.real B*(Mb*x1+4*(2^9*(Mb*x1)))));have lF:0<=C2:=by unfold C2;positivity
 let Z (x:Engel):ℂ:=((C2*a5.c0 x:ℝ):ℂ)
 have si:MemLp Z 2 volume:=by
  have h1:MemLp (λx=>C2*a5.c0 x) 2 volume:=a5.cO.const_mul C2;exact Complex.ofRealCLM.comp_memLp' h1
 let ρ:L2:=si.toLp Z
 have aZ6:b5.E4 (λk=>f9 (show(0:ℝ)<4^k by positivity) hb m5 (b5.j1 k (f5 j))) g ‖ρ‖:=by
  refine b5.wT aZ1 si.coeFn_toLp ?_;filter_upwards with k;let L:ℝ:=(4:ℝ)^k;have hL:0<L:=by unfold L;positivity
  filter_upwards [Q8 hL hb m5 (b5.j1 k (f5 j))]with q hq;rw[hq,D7 hL hb m5 q (b5.j1 k (f5 j))];have aZ7:(∫r:Engel,d5 L b q r*b5.j1 k (f5 j) r)=((2*Real.pi)^4:ℝ)⁻¹•(L^2:ℝ)• ∫p:Engel,Complex.exp (Complex.I*((∑i:Fin 4,(L•q) i*p i:ℝ):ℂ))*(b (q,p)*k1.q3 j p):=by
   have aZ8:(∫r:Engel,d5 L b q r*b5.j1 k (f5 j) r)=∫r:Engel,d5 L b q r*((L^2:ℝ)•f5 j (L•r)):=by
    refine integral_congr_ae ?_;filter_upwards [b5.P2 k (f5 j)]with r hr;change d5 L b q r*(b5.G2 k (f5 j):Engel->ℂ) r=_;rw[hr];rfl
   rw[aZ8];have cG:=Measure.integral_comp_smul_of_nonneg (volume:Measure Engel) (λy=>d5 L b q (L⁻¹•y)*((L^2:ℝ)•f5 j y)) L (hR:=hL.le);rw[show Module.finrank ℝ Engel=4 by simp[Engel]]at cG;have h9:(λr:Engel=>d5 L b q r*((L^2:ℝ)•f5 j (L•r)))=λr=>d5 L b q (L⁻¹•(L•r))*((L^2:ℝ)•f5 j (L•r)):=by
    funext r;rw[inv_smul_smul₀ hL.ne']
   rw[h9,cG];have G7:Integrable (Function.uncurry λy p:Engel=>
    Complex.exp (Complex.I*((∑i:Fin 4,((L•q) i-y i)*p i:ℝ):ℂ))*b (q,p)*f5 j y) (volume.prod volume):=by
    have aZ9:HasCompactSupport (λp:Engel=>b (q,p)):=aG.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (λp hp=>by_contra λhn=>hp (B1 q p hn)) isClosed_closedBall);have aa0:Integrable (λp:Engel=>b (q,p)) volume:=(hb.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport aZ9
    have cC:AEStronglyMeasurable (Function.uncurry λy p:Engel=>
     Complex.exp (Complex.I*((∑i:Fin 4,((L•q) i-y i)*p i:ℝ):ℂ))*b (q,p)*f5 j y) (volume.prod volume):=by
     have h1:Continuous (λyp:Engel×Engel=>
      Complex.exp (Complex.I*((∑i:Fin 4,((L•q) i-yp.1 i)*yp.2 i:ℝ):ℂ))*b (q,yp.2)):=
      (show Continuous λyp:Engel×Engel=>
       Complex.exp (Complex.I*((∑i:Fin 4,((L•q) i-yp.1 i)*yp.2 i:ℝ):ℂ)) by fun_prop).mul (hb.continuous.comp (continuous_const.prodMk continuous_snd))
     exact h1.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable (f5 j)).comp_fst)
    exact((pW j).norm.mul_prod aa0.norm).mono' cC (ae_of_all _ λyp=>by
     dsimp only[Function.uncurry];rw[norm_mul,norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul,mul_comm])
   have aa1:(∫y:Engel,d5 L b q (L⁻¹•y)*((L^2:ℝ)•f5 j y))=((2*Real.pi)^4:ℝ)⁻¹•(L^6:ℝ)• ∫y:Engel,∫p:Engel,Complex.exp (Complex.I*((∑i:Fin 4,((L•q) i-y i)*p i:ℝ):ℂ))*b (q,p)*f5 j y:=by
    rw[<-integral_smul,<-integral_smul];refine integral_congr_ae (ae_of_all _ λy=>?_);dsimp only;unfold d5;have h6:(((L^6:ℝ):ℂ))=((L^4:ℝ):ℂ)*((L^2:ℝ):ℂ):=by push_cast;ring
    have E8 (p:Engel):L*∑i:Fin 4,(q i-(L⁻¹•y) i)*p i=∑i:Fin 4,((L•q) i-y i)*p i:=by
     rw[Finset.mul_sum];refine Finset.sum_congr rfl λi _=>?_;simp only[Pi.smul_apply,smul_eq_mul];linear_combination (-(y i*p i))*mul_inv_cancel₀ hL.ne'
    have hI:(∫p:Engel,Complex.exp (Complex.I*((∑i:Fin 4,((L•q) i-y i)*p i:ℝ):ℂ))*b (q,p)*f5 j y)=(∫p:Engel,Complex.exp (Complex.I*((L*∑i:Fin 4,(q i-(L⁻¹•y) i)*p i:ℝ):ℂ))*b (q,p))*f5 j y:=by
     rw[<-integral_mul_const];simp only[E8]
    rw[hI];simp only[Complex.real_smul];rw[h6];ring
   rw[aa1,integral_integral_swap G7,smul_smul,smul_smul];have hsc:(L^4)⁻¹*((2*Real.pi)^4:ℝ)⁻¹*L^6=((2*Real.pi)^4:ℝ)⁻¹*L^2:=by
    field_simp[hL.ne']
   rw[hsc,<-smul_smul];congr 2;refine integral_congr_ae (ae_of_all _ λp=>?_);dsimp only;rw[<-k1.me j p,<-integral_const_mul,<-integral_const_mul];refine integral_congr_ae (ae_of_all _ λy=>?_);dsimp only[k1.G0];have G8:Complex.I*((∑i:Fin 4,(L•q) i*p i:ℝ):ℂ)+Complex.I*((-(∑i:Fin 4,p i*y i):ℝ):ℂ)=Complex.I*((∑i:Fin 4,((L•q) i-y i)*p i:ℝ):ℂ):=by
    rw[<-mul_add,<-Complex.ofReal_add];congr 2;rw[<-Finset.sum_neg_distrib,<-Finset.sum_add_distrib];refine Finset.sum_congr rfl λi _=>by ring
   rw[<-G8,Complex.exp_add];ring
  rw[aZ7];dsimp only[b5.v0,eo];rw[smul_comm (L^2:ℝ) (((2*Real.pi)^4:ℝ)⁻¹:ℝ),<-smul_sub,<-smul_sub];have sj (q':Engel):Integrable (λp:Engel=>
   Complex.exp (Complex.I*((∑i:Fin 4,(L•q) i*p i:ℝ):ℂ))*(b (q',p)*k1.q3 j p)) volume:=by
   have aD:HasCompactSupport (λp:Engel=>b (q',p)):=aG.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (λp hp=>by_contra λhn=>hp (B1 q' p hn)) isClosed_closedBall);exact((by fun_prop:Continuous λp:Engel=>
    Complex.exp (Complex.I*((∑i:Fin 4,(L•q) i*p i:ℝ):ℂ))).mul
    ((hb.continuous.comp (continuous_const.prodMk continuous_id)).mul (bJ j).continuous)).integrable_of_hasCompactSupport (aD.mul_right).mul_left
  rw[<-integral_sub (sj q) (sj 0)];let y2 (p:Engel):ℂ:=(b (q,p)-b (0,p))*k1.q3 j p;have lV:(∫p:Engel,(Complex.exp (Complex.I*((∑i:Fin 4,(L•q) i*p i:ℝ):ℂ))*(b (q,p)*k1.q3 j p)-Complex.exp (Complex.I*((∑i:Fin 4,(L•q) i*p i:ℝ):ℂ))*(b (0,p)*k1.q3 j p)))=∫p:Engel,Complex.exp (Complex.I*((∑i:Fin 4,(L•q) i*p i:ℝ):ℂ))*y2 p:=by
   refine integral_congr_ae (ae_of_all _ λp=>by dsimp only[y2];ring)
  rw[lV,norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)];have J0 (q':Engel):ContDiff ℝ ∞ (λp':Engel=>b (q',p')):=hb.comp (contDiff_const.prodMk contDiff_id);have lW:ContDiff ℝ ∞ y2:=((J0 q).sub (J0 0)).mul (bJ j);have lX:∀p,p∉B->y2 p=0:=λp hp=>by
   simp[y2,B1 q p hp,B1 0 p hp]
  have aa3:HasCompactSupport y2:=aG.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (λp hp=>by_contra λhn=>hp (lX p hn)) isClosed_closedBall);have aa4:=a5.kA 9 lW aa3 (L•q);have aa5 (i:Fin 4) (r:ℕ) (p:Engel):a5.d9 i r (λp'=>b (q,p')-b (0,p')) p=c6.d4 i r b (q,p)-c6.d4 i r b (0,p):=by
   have E6:∀(n:ℕ) (g:Engel->ℂ),ContDiff ℝ ∞ g->a5.d9 i n (λx=>-g x)=λx=>-a5.d9 i n g x:=by
    intro n g hg
    induction n with
    | zero=>rfl
    | succ m ih=>
     funext x;change a5.a8 i (a5.d9 i m (λy=>-g y)) x=_;rw[ih];have hd:HasFDerivAt (λy=>-a5.d9 i m g y) _ x:=((a5.am i m hg).differentiable (by simp) x).hasFDerivAt.neg;change fderiv ℝ _ x (Pi.single i 1)=_;rw[hd.fderiv];rfl
   have aa6:(λp'=>b (q,p')-b (0,p'))=λp'=>b (q,p')+(-b (0,p')):=by
    funext p';ring
   rw[aa6,sf i r (f:=λp'=>b (q,p')) (g:=λp'=>-b (0,p')) (J0 q) (J0 0).neg];dsimp only;rw[E6 r (λx=>b (0,x)) (J0 0)];dsimp only;rw[eO i r hb q p,eO i r hb 0 p,sub_eq_add_neg]
  have aj5:(∫p:Engel,‖y2 p‖)<=volume.real B*(Mb*x1)*‖q‖:=by
   rw[<-setIntegral_eq_integral_of_forall_compl_eq_zero (s:=B) (λp hp=>by rw[lX p hp,norm_zero])];refine(setIntegral_mono_on (g:=λ_=>Mb*x1*‖q‖) (lW.continuous.norm.continuousOn.integrableOn_compact aG) (integrableOn_const C7.ne) measurableSet_closedBall (λp hp=>?_)).trans_eq ?_
   ·dsimp only[y2];rw[norm_mul];have h1:‖b (q,p)-b (0,p)‖<=Mb*‖q‖:=sg 0 0 (by decide) q p;have h2:‖k1.q3 j p‖<=x1:=sh 0 0 (by decide) p hp;exact(mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
   ·rw[setIntegral_const,smul_eq_mul];ring
  have aa7 (i:Fin 4):(∫p:Engel,‖a5.d9 i 9 y2 p‖)<=volume.real B*(2^9*(Mb*x1))*‖q‖:=by
   have aa8:∀p,p∉B->a5.d9 i 9 y2 p=0:=λp hp=>
    image_eq_zero_of_notMem_tsupport λhm=>hp (by
     have h9:tsupport (a5.d9 i 9 y2)⊆B:=(a5.nz i 9 y2).trans (closure_minimal (λx hx=>by_contra λhn=>hx (lX x hn)) isClosed_closedBall);exact h9 hm)
   rw[<-setIntegral_eq_integral_of_forall_compl_eq_zero (s:=B) (λp hp=>by rw[aa8 p hp,norm_zero])];refine(setIntegral_mono_on (g:=λ_=>2^9*(Mb*x1)*‖q‖) ((a5.am i 9 lW).continuous.norm.continuousOn.integrableOn_compact aG) (integrableOn_const C7.ne) measurableSet_closedBall (λp hp=>?_)).trans_eq ?_
   ·change _<=2^9*(Mb*x1)*‖q‖;have e5:=aY7 i 9 (S:=B) (f:=λp'=>b (q,p')-b (0,p')) ((J0 q).sub (J0 0)) (bJ j) (mul_nonneg Q4 (norm_nonneg q)) aZ5 (λr hr x _=>by rw[aa5 i r x];exact sg i r hr q x) (λr hr x hx=>sh i r hr x hx) p hp;exact e5.trans_eq (by ring)
   ·rw[setIntegral_const,smul_eq_mul];ring
  have aa9:(∫p:Engel,‖y2 p‖)+∑i:Fin 4,∫p:Engel,‖a5.d9 i 9 y2 p‖<=volume.real B*(Mb*x1+4*(2^9*(Mb*x1)))*‖q‖:=by
   have hs:=Finset.sum_le_sum λi (_:i∈Finset.univ)=>aa7 i
   simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]at hs;linarith
  have ab0:‖L•q‖*(1+‖L•q‖)⁻¹^9<=a5.c0 (L•q):=by
   have j7:0<1+‖L•q‖:=by positivity
   have h1:‖L•q‖*(1+‖L•q‖)⁻¹^9<=(1+‖L•q‖)*(1+‖L•q‖)⁻¹^9:=mul_le_mul_of_nonneg_right (by linarith) (by positivity);have h2:(1+‖L•q‖)*(1+‖L•q‖)⁻¹^9=(1+‖L•q‖)⁻¹^8:=by
    rw[inv_pow,inv_pow];field_simp[j7.ne']
   rw[h2]at h1;exact h1.trans (a5.jz (L•q))
  have ab1:‖Z (L•q)‖=C2*a5.c0 (L•q):=by
   dsimp only[Z];rw[Complex.norm_real,Real.norm_of_nonneg (mul_nonneg lF (a5.n2 _))]
  rw[ab1];refine(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left aa4 (by positivity)) (by positivity)).trans ?_;have ab2:((2*Real.pi)^4:ℝ)⁻¹*(L^2*(2^9*((∫p:Engel,‖y2 p‖)+∑i:Fin 4,∫p:Engel,‖a5.d9 i 9 y2 p‖)*(1+‖L•q‖)⁻¹^9))<=((2*Real.pi)^4:ℝ)⁻¹*(L^2*(2^9*(volume.real B*(Mb*x1+4*(2^9*(Mb*x1)))*‖q‖)*(1+‖L•q‖)⁻¹^9)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left aa9 (by positivity)) (by positivity)) (by positivity)) (by positivity);refine ab2.trans ?_;have cp:((2*Real.pi)^4:ℝ)⁻¹*(L^2*(2^9*(volume.real B*(Mb*x1+4*(2^9*(Mb*x1)))*‖q‖)*(1+‖L•q‖)⁻¹^9))=L*C2*(‖L•q‖*(1+‖L•q‖)⁻¹^9):=by
   rw[norm_smul,Real.norm_of_nonneg hL.le];unfold C2;ring
  rw[cp];exact(mul_le_mul_of_nonneg_left ab0 (by positivity:0<=L*C2)).trans_eq (mul_assoc L C2 _)
 refine⟨‖ρ‖+W4*‖f5 j‖,?_⟩;filter_upwards [aZ6]with k hk;rw[b5.nB];have h1:=bi k (b5.j1 k (f5 j));rw[(b5.j1 k).norm_map]at h1;have kp:=norm_sub_le (f9 (show(0:ℝ)<4^k by positivity) ha a9 (A.act (b5.l5 k b5.p9) (b5.j1 k (f5 j)))-f9 (show(0:ℝ)<4^k by positivity) hb m5 (b5.j1 k (f5 j))) (b5.j1 k g-f9 (show(0:ℝ)<4^k by positivity) hb m5 (b5.j1 k (f5 j)));have lV:(f9 (show(0:ℝ)<4^k by positivity) ha a9 (A.act (b5.l5 k b5.p9) (b5.j1 k (f5 j)))-f9 (show(0:ℝ)<4^k by positivity) hb m5 (b5.j1 k (f5 j)))-(b5.j1 k g-f9 (show(0:ℝ)<4^k by positivity) hb m5 (b5.j1 k (f5 j)))=f9 (show(0:ℝ)<4^k by positivity) ha a9 (A.act (b5.l5 k b5.p9) (b5.j1 k (f5 j)))-b5.j1 k g:=by abel
 rw[lV,norm_sub_rev (b5.j1 k g)]at kp;rw[add_div,mul_div_right_comm];linarith
lemma bO(p:Engel)(t:ℝ)(i:Fin 4):HasDerivAt (λs=>(a6.b8 s (0,p)).1 i) ((a6.vf (a6.b8 t (0,p))).1 i) t∧HasDerivAt (λs=>(a6.b8 s (0,p)).2 i) ((a6.vf (a6.b8 t (0,p))).2 i) t:=⟨hasDerivAt_pi.mp (a6.C0 t (0,p)).fst i,hasDerivAt_pi.mp (a6.C0 t (0,p)).snd i⟩
lemma ct(p:Engel)(t:ℝ)(i:Fin 4)(hi:i≠0):(a6.b8 t (0,p)).2 i=p i:=by
 have hd (s:ℝ):HasDerivAt (λr=>(a6.b8 r (0,p)).2 i) 0 s:=by
  have hz:(a6.vf (a6.b8 s (0,p))).2 i=0:=by
   fin_cases i<;>simp_all [a6.vf]
  exact(bO p s i).2.congr_deriv hz
 have hc:=is_const_of_deriv_eq_zero (λs=>(hd s).differentiableAt) (λs=>(hd s).deriv) t 0;simpa[a6.w4]using hc
lemma ep(p:Engel)(t:ℝ):a6.b9 ((a6.b8 t (0,p)).2 1) ((a6.b8 t (0,p)).2 2) ((a6.b8 t (0,p)).2 3) ((a6.b8 t (0,p)).1 0)=k1.b9 (p 1) (p 2) (p 3) ((a6.b8 t (0,p)).1 0):=by
 rw[ct p t 1 (by decide),ct p t 2 (by decide),ct p t 3 (by decide)]
 rfl
def lY (p:Engel):k1.Ray (p 1) (p 2) (p 3) where
 x t:=(a6.b8 t (0,p)).1 0
 y t:=(a6.b8 t (0,p)).1 1
 z t:=(a6.b8 t (0,p)).1 2
 w t:=(a6.b8 t (0,p)).1 3
 ξ t:=(a6.b8 t (0,p)).2 0
 x0:=by simp[a6.w4]
 y0:=by simp[a6.w4]
 z0:=by simp[a6.w4]
 w0:=by simp[a6.w4]
 dx t:=(bO p t 0).1.congr_deriv rfl
 dy t:=(bO p t 1).1.congr_deriv (by
  show _=-2*k1.b9 (p 1) (p 2) (p 3) ((a6.b8 t (0,p)).1 0);rw[<-ep];rfl)
 dz t:=(bO p t 2).1.congr_deriv (by
  show _=-2*k1.b9 (p 1) (p 2) (p 3) ((a6.b8 t (0,p)).1 0)*(a6.b8 t (0,p)).1 0;rw[<-ep];rfl)
 dw t:=(bO p t 3).1.congr_deriv (by
  show-a6.b9 ((a6.b8 t (0,p)).2 1) ((a6.b8 t (0,p)).2 2) ((a6.b8 t (0,p)).2 3) ((a6.b8 t (0,p)).1 0)*((a6.b8 t (0,p)).1 0)^2=-2*k1.b9 (p 1) (p 2) (p 3) ((a6.b8 t (0,p)).1 0)*((a6.b8 t (0,p)).1 0)^2/2;rw[ep];ring)
 dξ t:=(bO p t 0).2.congr_deriv (by
  show 2*a6.b9 ((a6.b8 t (0,p)).2 1) ((a6.b8 t (0,p)).2 2) ((a6.b8 t (0,p)).2 3) ((a6.b8 t (0,p)).1 0)*((a6.b8 t (0,p)).2 2+(a6.b8 t (0,p)).1 0*(a6.b8 t (0,p)).2 3)=2*k1.b9 (p 1) (p 2) (p 3) ((a6.b8 t (0,p)).1 0)*(p 2+(a6.b8 t (0,p)).1 0*p 3);rw[ep,ct p t 2 (by decide),ct p t 3 (by decide)])
lemma sm(p:Engel):k1.endpoint (lY p)=a6.q1 p:=by
 ext i;fin_cases i<;>rfl
def J1 (d:a6.a7->ℂ) (t:ℝ) (z:a6.a7):ℂ:=d (a6.b8 (1-t) z)
lemma cu{d:a6.a7->ℂ}(hd:ContDiff ℝ ∞ d)(t:ℝ):ContDiff ℝ ∞ (J1 d t):=hd.comp (a6.w5.comp (contDiff_const.prodMk contDiff_id))
lemma cv{d:a6.a7->ℂ}(e8:HasCompactSupport d)(t:ℝ):HasCompactSupport (J1 d t):=by
 have hc:=e8.image (a6.w5.continuous.comp ((continuous_const (y:=-(1-t))).prodMk continuous_id));refine hc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (λz hz=>?_) hc.isClosed);exact⟨a6.b8 (1-t) z,subset_closure hz,a6.ab _ _⟩
lemma ab3(d:a6.a7->ℂ):J1 d 1=d:=by
 funext z;simp[J1,a6.w4]
lemma lZ(d:a6.a7->ℂ)(z:a6.a7):J1 d 0 z=d (a6.b8 1 z):=by rw[J1,sub_zero]
lemma ab4:∃(rB r0 D0 ρ:ℝ) (f8:Engel->Engel),0<rB∧0<r0∧0<D0∧rB+2*r0<ρ∧ContDiffOn ℝ ∞ f8 (ball a6.k8 ρ)∧(∀q∈closedBall a6.k8 (rB+2*r0),a6.q1 (f8 q)=q∧
  |((f8 q 0)^2+(f8 q 1)^2)-3/2| <1/8∧(∑i:Fin 4,|f8 q i|)<=3∧
  |(fderiv ℝ a6.q1 (f8 q)).det|<=D0)∧
 ∀q∈closedBall a6.k8 (rB+2*r0),∀p:Engel,p 0^2+p 1^2<=2->a6.q1 p=q->p=f8 q:=by
 obtain⟨la,ld,D0,f8,ag,ab5,ab6,N1,ab7,ab8,jd,er,ab9⟩:=a6.yA
 have ac0:1<2*a6.d6:=by
  have p2:(1:ℝ)<(2*a6.d6)^2:=by
   rw[mul_pow,a6.nc];norm_num
  nlinarith[a6.jX]
 have ac1:![-(2*a6.d6)/2,0,0,0]=a6.j5:=by
  rw[show-(2*a6.d6)/2=-a6.d6 by ring];rfl
 have ac2:![(2*a6.d6),0,0,0]=a6.k8:=rfl;have sn:=k1.wW lY (λp=>by simp[lY,a6.w4]) (by simp_rw[sm];exact a6.U2.continuous) ac0 ab7 (by rw[ac1];exact ab8);rw[ac2,Metric.eventually_nhds_iff]at sn;obtain⟨cw,aj6,ac3⟩:=sn;obtain⟨rB,cA,aj7,aj8⟩:∃rB:ℝ,0<rB∧rB<=la∧rB<=cw/8:=⟨min la (cw/8),lt_min ab5 (by linarith),min_le_left _ _,min_le_right _ _⟩;obtain⟨r0,ah,aj9,ak0⟩:∃r0:ℝ,0<r0∧r0<=ld∧r0<=cw/8:=⟨min ld (cw/8),lt_min ab6 (by linarith),min_le_left _ _,min_le_right _ _⟩;refine⟨rB,r0,D0,la+3*ld,f8,cA,ah,N1,by linarith,jd,λq hq=>?_,?_⟩
 ·exact(er q (closedBall_subset_closedBall (by linarith) hq)).2
 ·intro q hq p hE sr;have B8:dist q a6.k8<cw:=(mem_closedBall.mp hq).trans_lt (by linarith);have hpU:p∈ag:=ac3 B8 p hE (by rw[sm];exact sr);rw[<-sr,ab9 p hpU]
lemma ac5(v:L2){ε:ℝ}(hε:0<ε):∃R:ℝ,3<R∧ ∀(h0:0<R) (h1:R<R+1),(∫p:Engel,(1-d3.s5 0 R (R+1) h0 h1 p)^2*‖v p‖^2)<ε:=by
 have hp (n:ℕ):(0:ℝ)<n+4:=by positivity
 have hq (n:ℕ):(n+4:ℝ)<n+4+1:=lt_add_one _;have eL:Tendsto (λn:ℕ=>
  ∫p:Engel,(1-d3.s5 0 (n+4:ℝ) (n+4+1) (hp n) (hq n) p)^2*‖v p‖^2)
  atTop (𝓝 (∫_p:Engel,(0:ℝ))):=by
  have js:=(memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v);refine tendsto_integral_of_dominated_convergence (λp=>‖v p‖^2) (λn=>?_) js (λn=>?_) ?_
  ·exact(((continuous_const.sub (d3.V1 _ _ _ _ _).continuous).pow 2).aestronglyMeasurable).mul ((Lp.aestronglyMeasurable v).norm.pow 2)
  ·refine ae_of_all _ λp=>?_;have D3:=d3.kM 0 (n+4:ℝ) (n+4+1) (hp n) (hq n) p;have U5:=d3.kN 0 (n+4:ℝ) (n+4+1) (hp n) (hq n) p;rw[Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))];exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  ·refine ae_of_all _ λp=>tendsto_const_nhds.congr' ?_;obtain⟨N,hN⟩:=exists_nat_gt ‖p‖;filter_upwards [eventually_ge_atTop N]with n hn;have e5:‖p‖<=(n+4:ℝ):=by
    have:(N:ℝ)<=(n:ℝ):=by exact_mod_cast hn
    linarith
   rw[d3.au 0 (n+4:ℝ) (n+4+1) (hp n) (hq n) (by rw[mem_closedBall,dist_zero_right];exact e5)];simp
 rw[integral_zero]at eL;obtain⟨N,hN⟩:=(eL.eventually (gt_mem_nhds hε)).exists;exact⟨(N+4:ℝ),by linarith[Nat.cast_nonneg (α:=ℝ) N],λ_ _=>hN⟩
lemma ac6{R:ℝ}(hR:0<R):∃d:a6.a7->ℂ,ContDiff ℝ ∞ d∧HasCompactSupport d∧ ∀p,d (a6.b8 1 (0,p))=(d3.s5 0 R (R+1) hR (lt_add_one R) p:ℂ):=by
 obtain⟨bq,J0⟩:∃f:Engel->ℝ,f=d3.s5 0 1 2 zero_lt_one (by norm_num):=⟨_,rfl⟩;obtain⟨bp,lf⟩:∃f:Engel->ℝ,f=d3.s5 0 R (R+1) hR (lt_add_one R):=⟨_,rfl⟩;have Y8:ContDiff ℝ ∞ (λqp:a6.a7=>(bq qp.1:ℂ)*(bp qp.2:ℂ)):=by
  rw[J0,lf];exact(Complex.ofRealCLM.contDiff.comp ((d3.V1 _ _ _ _ _).comp contDiff_fst)).mul (Complex.ofRealCLM.contDiff.comp ((d3.V1 _ _ _ _ _).comp contDiff_snd))
 have ac7:HasCompactSupport (λqp:a6.a7=>(bq qp.1:ℂ)*(bp qp.2:ℂ)):=by
  have hcomp:IsCompact (closedBall (0:Engel) 2×ˢ closedBall (0:Engel) (R+1)):=(isCompact_closedBall _ _).prod (isCompact_closedBall _ _);refine hcomp.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hcomp.isClosed);intro qp Q5
  by_contra hn
  apply Q5;show(bq qp.1:ℂ)*(bp qp.2:ℂ)=0;by_cases h1:qp.1∈closedBall (0:Engel) 2
  ·rw[lf,d3.av 0 R (R+1) hR (lt_add_one R) (λhb=>hn ⟨h1,ball_subset_closedBall hb⟩)];simp
  ·rw[J0,d3.av 0 1 2 zero_lt_one (by norm_num) (λhb=>h1 (ball_subset_closedBall hb))];simp
 refine⟨_,cu Y8 2,cv ac7 2,λp=>?_⟩;rw[J1,show(1:ℝ)-2=-1 by norm_num,a6.ab,<-lf];show(bq 0:ℂ)*(bp p:ℂ)=_;rw[J0,d3.au 0 1 2 zero_lt_one (by norm_num) (mem_closedBall_self zero_le_one)];simp
def N2 (a:a6.a7->ℂ) (j:ℕ) (p:Engel):ℂ:=a (0,p)*(k6 (p 0^2+p 1^2):ℂ)*(((2*Real.pi)^2:ℝ)⁻¹•k1.q3 j p)
lemma ac8{a:a6.a7->ℂ}(ha:ContDiff ℝ ∞ a)(a9:HasCompactSupport a)(j:ℕ):ContDiff ℝ ∞ (N2 a j)∧HasCompactSupport (N2 a j):=by
 have h:HasCompactSupport (λp:Engel=>a (0,p)):=(a9.image continuous_snd).of_isClosed_subset (isClosed_tsupport _) (closure_minimal (λp hp=>⟨(0,p),subset_closure hp,rfl⟩) (a9.image continuous_snd).isClosed);exact⟨((ha.comp (contDiff_const.prodMk contDiff_id)).mul (Complex.ofRealCLM.contDiff.comp (k6.contDiff.comp (((contDiff_apply ℝ ℝ 0).pow 2).add ((contDiff_apply ℝ ℝ 1).pow 2))))).mul ((bJ j).const_smul _),(h.mul_right).mul_right⟩
def y3 {d:a6.a7->ℂ} (hd:ContDiff ℝ ∞ d) (e8:HasCompactSupport d):b5.E3:=λk t=>f9 (show(0:ℝ)<4^k by positivity) (cu hd t) (cv e8 t)
lemma cx{A:b5}(hg:p4 A){d:a6.a7->ℂ}(hd:ContDiff ℝ ∞ d) (e8:HasCompactSupport d):A.t8 (y3 hd e8):=aR3 hg hd e8
lemma ac9{L:ℝ}(hL:0<L){a b:a6.a7->ℂ}(h:a=b)(ha:ContDiff ℝ ∞ a) (a9:HasCompactSupport a)(hb:ContDiff ℝ ∞ b)(m5:HasCompactSupport b)(q:Engel):c9 hL ha a9 q=c9 hL hb m5 q:=by subst h;rfl
lemma bP{d:a6.a7->ℂ}(hd:ContDiff ℝ ∞ d)(e8:HasCompactSupport d)(k:ℕ)(u:L2):(y3 hd e8 k 1 u:Engel->ℂ)=ᵐ[volume] λq=>inner ℂ (c9 (show(0:ℝ)<4^k by positivity) hd e8 q) u:=by
 have h:=Q8 (show(0:ℝ)<4^k by positivity) (cu hd 1) (cv e8 1) u;refine h.trans (Eventually.of_forall λq=>?_);exact congrArg (λv:L2=>(inner ℂ v u:ℂ)) (ac9 _ (ab3 d) _ _ hd e8 q)
lemma et{A:b5}(hg:p4 A)(j:ℕ){d:a6.a7->ℂ}(hd:ContDiff ℝ ∞ d) (e8:HasCompactSupport d):∃g:L2,(c8.c5 g:Engel->ℂ)=ᵐ[volume] N2 (J1 d 0) j∧ ∃M,b5.E4 (λk=>y3 hd e8 k 0 (A.e6 j k 0)) g M:=by
 obtain⟨M,h⟩:=aY8 hg j (cu hd 0) (cv e8 0);refine⟨_,?_,M,h⟩;rw[LinearIsometryEquiv.apply_symm_apply];exact MemLp.coeFn_toLp _
lemma ss{g:L2}{f:Engel->ℂ}(h:(c8.c5 g:Engel->ℂ)=ᵐ[volume] f):‖g‖^2=∫p,‖f p‖^2:=by
 rw[<-c8.c5.norm_map,k2.G1];exact integral_congr_ae (h.mono λp hp=>by simp only[hp])
lemma ad0{A:b5}(hg:p4 A)(j:ℕ){d:a6.a7->ℂ} (hd:ContDiff ℝ ∞ d)(e8:HasCompactSupport d){R:ℝ}(h0:0<R)(h1:R<R+1) (Y0:∀p,d (a6.b8 1 (0,p))=(d3.s5 0 R (R+1) h0 h1 p:ℂ)){ε:ℝ} (ht:(∫p:Engel,(1-d3.s5 0 R (R+1) h0 h1 p)^2*‖c8.c5 (t6.act b5.p9 (f5 j)) p‖^2)<ε):∃b:ℝ,b^2<ε∧Tendsto (λk=>‖A.e6 j k 0-y3 hd e8 k 0 (A.e6 j k 0)‖) atTop (𝓝 b):=by
 obtain⟨g,cy,M,hp⟩:=et hg j hd e8;refine⟨‖t6.act b5.p9 (f5 j)-g‖,lt_of_eq_of_lt ?_ ht,b5.wU hg aG0 hp⟩;generalize d3.s5 0 R (R+1) h0 h1=φ at Y0 ⊢;have U7:=aF6 j;generalize t6.act b5.p9 (f5 j)=v at U7 ⊢;rw[<-c8.c5.norm_map,map_sub,k2.G1];refine integral_congr_ae ?_;filter_upwards [Lp.coeFn_sub (c8.c5 v) (c8.c5 g),cy,U7]with p e1 e2 e3;have e4:N2 (J1 d 0) j p=(φ p:ℂ)*c8.c5 v p:=by
  rw[e3,N2,lZ,Y0];ring
 rw[e1,Pi.sub_apply,e2,e4];generalize (c8.c5 v:Engel->ℂ) p=y;rw[show y-(φ p:ℂ)*y=((1-φ p:ℝ):ℂ)*y by push_cast;ring,norm_mul,Complex.norm_real,mul_pow,Real.norm_eq_abs,sq_abs]
lemma ad1(z:ℂ):‖((2*Real.pi)^2:ℝ)⁻¹•z‖^2=((2*Real.pi)^4:ℝ)⁻¹*‖z‖^2:=by
 have h:(((2*Real.pi)^2:ℝ)⁻¹)^2=((2*Real.pi)^4:ℝ)⁻¹:=by ring
 rw[norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,h]
lemma ad2{a:a6.a7->ℂ}(j:ℕ){p:Engel}(ha:a (0,p)=1) (hp: |(p 0^2+p 1^2)-3/2| <1/8):‖N2 a j p‖^2=((2*Real.pi)^4:ℝ)⁻¹*‖k1.q3 j p‖^2:=by
 have hb:k6 (p 0^2+p 1^2)=1:=by
  apply k6.one_of_mem_closedBall;rw[mem_closedBall,Real.dist_eq];show _<=(1/8:ℝ);exact hp.le
 rw[N2,ha,hb,Complex.ofReal_one,one_mul,one_mul,ad1]
lemma ad3{Q f8:Engel->Engel}{D0 c m s:ℝ}{x:Engel}(hs:0<s) (q7:ContinuousOn f8 (closedBall x (s/2)))(hQ:∀p,HasFDerivAt Q (fderiv ℝ Q p) p) (hc:∀q∈closedBall x (s/2),Q (f8 q)=q∧(∑i:Fin 4,|f8 q i|)<=3∧|(fderiv ℝ Q (f8 q)).det|<=D0) (N1:0<=D0)(aH:8192*D0*c^2<m)(j:ℕ){f:Engel->ℂ}(hf:Continuous f) (v6:HasCompactSupport f) (key:∀q∈closedBall x (s/2),m*‖k1.q3 j (f8 q)‖^2<=‖f (f8 q)‖^2):volume.real (closedBall x s)*(128*c^2)< ∫p,‖f p‖^2:=by
 have x8:HasCompactSupport (λp=>‖f p‖^2):=by
  refine v6.mono λp hp h=>hp ?_;show ‖f p‖^2=0;rw[h];simp
 have hint:Integrable (λp=>‖f p‖^2) volume:=(hf.norm.pow 2).integrable_of_hasCompactSupport x8;have hP:IsCompact (f8 '' closedBall x (s/2)):=(isCompact_closedBall _ _).image_of_continuousOn q7;have h1:closedBall x (s/2)⊆Q '' (f8 '' closedBall x (s/2)):=λq hq=>⟨f8 q,⟨q,hq,rfl⟩,(hc q hq).1⟩
 have h2:∀p∈f8 '' closedBall x (s/2),|(fderiv ℝ Q p).det|<=D0:=by
  rintro p ⟨q,hq,rfl⟩;exact(hc q hq).2.2
 have h3:∀p∈f8 '' closedBall x (s/2),∑i,|p i|<=3:=by
  rintro p ⟨q,hq,rfl⟩;exact(hc q hq).2.1
 have h4:∀p∈f8 '' closedBall x (s/2),m*‖k1.q3 j p‖^2<=‖f p‖^2:=by
  rintro p ⟨q,hq,rfl⟩;exact key q hq
 exact k1.vc (Q:=Q) (Q':=fderiv ℝ Q) hP hs h1 (λp _=>hQ p) N1 h2 h3 aH j hint (λ_=>sq_nonneg _) h4
lemma ad4{f8:Engel->Engel}{D0 c s:ℝ}{x:Engel}(hs:0<s) (q7:ContinuousOn f8 (closedBall x (s/2))) (hc:∀q∈closedBall x (s/2),a6.q1 (f8 q)=q∧
  |((f8 q 0)^2+(f8 q 1)^2)-3/2| <1/8∧(∑i:Fin 4,|f8 q i|)<=3∧
  |(fderiv ℝ a6.q1 (f8 q)).det|<=D0)
 (N1:0<=D0)(aH:8192*D0*c^2<((2*Real.pi)^4:ℝ)⁻¹)(j:ℕ)
 {d:a6.a7->ℂ}(hd:ContDiff ℝ ∞ d)(e8:HasCompactSupport d)
 (aE:∀q∈closedBall x (s/2),d (a6.b8 1 (0,f8 q))=1):
 volume.real (closedBall x s)*(128*c^2)< ∫p,‖N2 (J1 d 0) j p‖^2:=by
 have hi:=ac8 (cu hd 0) (cv e8 0) j;exact ad3 (Q:=a6.q1) hs q7 (λp=>(a6.U2.differentiable (by simp) p).hasFDerivAt) (λq hq=>⟨(hc q hq).1,(hc q hq).2.2⟩) N1 aH j hi.1.continuous hi.2 (λq hq=>(ad2 j (by rw[lZ];exact aE q hq) (hc q hq).2.1).ge)
def eu (A:b5) (j:ℕ) {d:a6.a7->ℂ} (hd:ContDiff ℝ ∞ d) (e8:HasCompactSupport d):b5.J5:=λk q=>inner ℂ (c9 (show(0:ℝ)<4^k by positivity) hd e8 q) (A.e6 j k 1)
lemma ad5{A:b5}(hg:p4 A)(j:ℕ){d:a6.a7->ℂ} (hd:ContDiff ℝ ∞ d)(e8:HasCompactSupport d){f8:Engel->Engel}{D0 c s:ℝ}{x:Engel}(hs:0<s) (q7:ContinuousOn f8 (closedBall x (s/2))) (hc:∀q∈closedBall x (s/2),a6.q1 (f8 q)=q∧
  |((f8 q 0)^2+(f8 q 1)^2)-3/2| <1/8∧(∑i:Fin 4,|f8 q i|)<=3∧
  |(fderiv ℝ a6.q1 (f8 q)).det|<=D0)
 (N1:0<=D0)(aH:8192*D0*c^2<((2*Real.pi)^4:ℝ)⁻¹)
 (aE:∀q∈closedBall x (s/2),d (a6.b8 1 (0,f8 q))=1):
 ∃(Q:b5.E3) (b:ℝ),A.t8 Q∧volume.real (closedBall x s)*(128*c^2)<b^2∧Tendsto (λk=>‖Q k 0 (A.e6 j k 0)‖) atTop (𝓝 b)∧ ∀ᶠ k in atTop,∀ᵐ y ∂volume,‖Q k 1 (A.e6 j k 1) y‖<=(closedBall x s).indicator (λy=>‖eu A j hd e8 k y‖) y:=by
 have W1:0<s/2:=by linarith
 have W2:s/2<s:=by linarith
 have su:=d3.V1 x (s/2) s W1 W2;have sv:=d3.kM x (s/2) s W1 W2;have sw:=d3.kN x (s/2) s W1 W2
 have sx:=λ(y:Engel) (hy:y∈closedBall x (s/2))=>
  d3.au x (s/2) s W1 W2 hy
 have sy:=λ(y:Engel) (hy:y∉ball x s)=>d3.av x (s/2) s W1 W2 hy
 generalize d3.s5 x (s/2) s W1 W2=φ at su sv sw sx sy;have hB:ContDiff ℝ ∞ (λqp:a6.a7=>(φ qp.1:ℂ)*d qp):=(Complex.ofRealCLM.contDiff.comp (su.comp contDiff_fst)).mul hd;have aI:HasCompactSupport (λqp:a6.a7=>(φ qp.1:ℂ)*d qp):=e8.mul_left;obtain⟨g,cy,M,hp⟩:=et hg j hB aI;refine⟨y3 hB aI,‖g‖,cx hg hB aI,?_,hp.nF,Eventually.of_forall λk=>?_⟩
 ·rw[ss cy];refine ad4 hs q7 hc N1 aH j hB aI λq hq=>?_;show(φ (a6.q1 (f8 q)):ℂ)*d (a6.b8 1 (0,f8 q))=1;rw[(hc q hq).1,sx q hq,aE q hq];simp
 ·filter_upwards [bP hB aI k (A.e6 j k 1)]with y hy;have he:inner ℂ (c9 (show(0:ℝ)<4^k by positivity) hB aI y) (A.e6 j k 1)=(φ y:ℂ)*eu A j hd e8 k y:=by
   rw[qy _ (φ y:ℂ) 0 0 0 hB aI hd e8 hd e8 hd e8 hd e8 y (λp=>by simp)];simp only[zero_mul,add_zero];rfl
  rw[hy,he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sv y)];by_cases lg:y∈closedBall x s
  ·rw[indicator_of_mem lg];exact mul_le_of_le_one_left (norm_nonneg _) (sw y)
  ·rw[indicator_of_notMem lg,sy y (λhb=>lg (ball_subset_closedBall hb)),zero_mul]
lemma ad6{f8:Engel->Engel}{ρ r1 r2:ℝ}(v3:ContDiffOn ℝ ∞ f8 (ball a6.k8 ρ)) (h1:0<r1)(jF:r1<r2)(h2:r2<ρ)(i:Fin 4):ContDiff ℝ ∞ (λq:Engel=>d3.s5 a6.k8 r1 r2 h1 jF q*(a6.b8 1 (0,f8 q)).2 i):=by
 rw[contDiff_iff_contDiffAt];intro q;by_cases hq:q∈ball a6.k8 ρ
 ·have ad7:ContDiffAt ℝ ∞ f8 q:=(v3 q hq).contDiffAt (isOpen_ball.mem_nhds hq);have p5:ContDiff ℝ ∞ (λp:Engel=>(a6.b8 1 (0,p)).2 i):=((contDiff_apply ℝ ℝ i).comp contDiff_snd).comp (a6.w5.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)));exact(d3.V1 _ _ _ _ _).contDiffAt.mul (p5.contDiffAt.comp q ad7)
 ·have ad8:r2<dist q a6.k8:=by
   rw[mem_ball,not_lt]at hq;linarith
  refine(contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_;filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds ad8]with y hy;have hnot:y∉ball a6.k8 r2:=by
   rw[mem_ball,not_lt];exact le_of_lt hy
  rw[d3.av _ _ _ _ _ hnot,zero_mul]
lemma ad9{L:ℝ}(hL:0<L){d m0 m1:a6.a7->ℂ}(hd:ContDiff ℝ ∞ d) (e8:HasCompactSupport d)(i:Fin 4)(R7:ContDiff ℝ ∞ m0)(tA:HasCompactSupport m0) (F2:ContDiff ℝ ∞ m1)(lh:HasCompactSupport m1){θ Pt:Engel->ℝ} (e0:∀z,m0 z=((θ z.1*z.2 i-θ z.1*Pt z.1:ℝ):ℂ)*d z) (e1:∀z,m1 z=-Complex.I*(θ z.1:ℂ)*dQ i d z)(q:Engel)(ew:θ q=1)(u:L2):fderiv ℝ (λy=>inner ℂ (c9 hL hd e8 y) u) q (Pi.single i 1)-((L*Pt q:ℝ):ℂ)*Complex.I*inner ℂ (c9 hL hd e8 q) u=(L:ℂ)*Complex.I*(inner ℂ (c9 hL R7 tA q) u+(L:ℂ)⁻¹*inner ℂ (c9 hL F2 lh q) u):=by
 rw[kb (A1 hL hd e8) u q (Pi.single i 1),cd hL i hd e8 q,qy hL (((L*Pt q:ℝ):ℂ)*Complex.I) ((L:ℂ)*Complex.I) Complex.I 0 (M3 L i hd) (M4 L i e8) hd e8 R7 tA F2 lh hd e8 q (λp=>by
    rw[e0,e1];simp only[bB,ew];push_cast;linear_combination (dQ i d (q,p))*Complex.I_sq) u]
 have B3:(L:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hL.ne';generalize (inner ℂ (c9 hL F2 lh q) u:ℂ)=I1;linear_combination-(Complex.I*I1)*mul_inv_cancel₀ B3
lemma ae0{A:b5}(hg:p4 A)(j:ℕ){d:a6.a7->ℂ} (hd:ContDiff ℝ ∞ d)(e8:HasCompactSupport d){b:ℝ} (hl:Tendsto (λk=>‖A.e6 j k 0-y3 hd e8 k 0 (A.e6 j k 0)‖) atTop (𝓝 b)) {f8:Engel->Engel}{rB r0:ℝ}{θ:Engel->ℝ}(ew:ContDiff ℝ ∞ θ) (ae1:∀q∈closedBall a6.k8 (rB+r0),θ q=1) (ae2:∀q,q∉closedBall a6.k8 (rB+2*r0)->θ q=0) (tB:∀i:Fin 4,ContDiff ℝ ∞ (λq:Engel=>θ q*(a6.b8 1 (0,f8 q)).2 i)) (G5:∀q∈closedBall a6.k8 (rB+2*r0),∀p:Engel,p 0^2+p 1^2<=2->a6.q1 p=q->p=f8 q):A.dI j (closedBall a6.k8 rB) (eu A j hd e8) r0:=by
 obtain⟨Pt,tC⟩:∃Pt:Fin 4->Engel->ℝ,∀i q,Pt i q=(a6.b8 1 (0,f8 q)).2 i:=⟨_,λ_ _=>rfl⟩;simp only[<-tC]at tB;obtain⟨m0,R7⟩:∃m0:Fin 4->a6.a7->ℂ,∀i z,m0 i z=((θ z.1*z.2 i-θ z.1*Pt i z.1:ℝ):ℂ)*d z:=⟨_,λ_ _=>rfl⟩;obtain⟨m1,F2⟩:∃m1:Fin 4->a6.a7->ℂ,∀i z,m1 i z=-Complex.I*(θ z.1:ℂ)*dQ i d z:=⟨_,λ_ _=>rfl⟩;have N3 (i:Fin 4):ContDiff ℝ ∞ (m0 i):=by
  rw[funext (R7 i)];exact(Complex.ofRealCLM.contDiff.comp (((ew.comp contDiff_fst).mul ((contDiff_apply ℝ ℝ i).comp contDiff_snd)).sub ((tB i).comp contDiff_fst))).mul hd
 have F8 (i:Fin 4):HasCompactSupport (m0 i):=by
  rw[funext (R7 i)];exact e8.mul_left
 have J2 (i:Fin 4):ContDiff ℝ ∞ (m1 i):=by
  rw[funext (F2 i)];exact(contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (ew.comp contDiff_fst))).mul (Q9 i hd)
 have u6 (i:Fin 4):HasCompactSupport (m1 i):=by
  rw[funext (F2 i)];exact(cb i e8).mul_left
 have hz (i:Fin 4) (p:Engel):N2 (J1 (m0 i) 0) j p=0:=by
  rw[N2,lZ];by_cases tD:k6 (p 0^2+p 1^2)=0
  ·rw[tD];simp
  ·have hE2:p 0^2+p 1^2<=2:=by
    by_contra aY
    push Not at aY
    apply tD;apply k6.zero_of_le_dist;show(1/4:ℝ)<=dist _ _;rw[Real.dist_eq,abs_of_nonneg (by linarith)];linarith
   have h:m0 i (a6.b8 1 (0,p))=0:=by
    rw[R7];by_cases hq:(a6.b8 1 (0,p)).1∈closedBall a6.k8 (rB+2*r0)
    ·rw[tC,<-G5 _ hq p hE2 rfl];simp
    ·rw[ae2 _ hq];simp
   rw[h];simp
 have ja (i:Fin 4):∃C:ℝ,0<=C∧ ∀ᶠ k in atTop,‖(y3 (N3 i) (F8 i) k 0+(((4:ℝ)^k:ℂ)⁻¹)•y3 (J2 i) (u6 i) k 0) (A.e6 j k 0)‖<=C/(4:ℝ)^k:=by
  obtain⟨g,cy,M,hp⟩:=et hg j (N3 i) (F8 i);have hg0:g=0:=by
   have h:=ss cy;simp only[hz]at h;simpa using h
  rw[hg0]at hp;obtain⟨g1,_,M1,j3⟩:=et hg j (J2 i) (u6 i);refine⟨max M 0+(‖g1‖+1),add_nonneg (le_max_right _ _) (by positivity),?_⟩;filter_upwards [hp.vanish,j3.nF.eventually (gt_mem_nhds (lt_add_one ‖g1‖))]with k a0 a1;show ‖y3 (N3 i) (F8 i) k 0 (A.e6 j k 0)+(((4:ℝ)^k:ℂ)⁻¹)•y3 (J2 i) (u6 i) k 0 (A.e6 j k 0)‖<=_;refine(norm_add_le _ _).trans ?_;rw[norm_smul,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg (by norm_num:(0:ℝ)<=4),inv_mul_eq_div,add_div];exact add_le_add (a0.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))) (div_le_div_of_nonneg_right a1.le (by positivity))
 choose C hC hCb using ja;refine b5.wS (C:=∑i,C i) (cx hg hd e8) hl (λk=>bP hd e8 k _) (λi k t=>y3 (N3 i) (F8 i) k t+(((4:ℝ)^k:ℂ)⁻¹)•y3 (J2 i) (u6 i) k t) (λi=>aR4 (cx hg (N3 i) (F8 i)) (cx hg (J2 i) (u6 i))) (λi=>(hCb i).mono λk hk=>hk.trans (div_le_div_of_nonneg_right (Finset.single_le_sum (λl _=>hC l) (Finset.mem_univ i)) (by positivity))) (Eventually.of_forall λk=>?_);have hL:(0:ℝ)<4^k:=by positivity
 refine⟨((A1 hL hd e8).inner ℂ contDiff_const).differentiable (by simp),λi q=>inner ℂ (c9 hL (N3 i) (F8 i) q) (A.e6 j k 1)+(((4:ℝ)^k:ℝ):ℂ)⁻¹*inner ℂ (c9 hL (J2 i) (u6 i) q) (A.e6 j k 1),λi=>?_,λi=>?_,λx hx z T2 i=>?_⟩
 ·have a3:=bP (N3 i) (F8 i) k (A.e6 j k 1);have a4:=bP (J2 i) (u6 i) k (A.e6 j k 1);have a1:=Lp.coeFn_add (y3 (N3 i) (F8 i) k 1 (A.e6 j k 1)) ((((4:ℝ)^k:ℂ)⁻¹)•y3 (J2 i) (u6 i) k 1 (A.e6 j k 1));have a2:=Lp.coeFn_smul (((4:ℝ)^k:ℂ)⁻¹) (y3 (J2 i) (u6 i) k 1 (A.e6 j k 1));filter_upwards [a1,a2,a3,a4]with q b1 b2 b3 b4;refine b1.trans ?_;rw[Pi.add_apply,b2,Pi.smul_apply,b3,b4,smul_eq_mul,Complex.ofReal_pow]
 ·exact((A1 hL (N3 i) (F8 i)).continuous.inner continuous_const).add (continuous_const.mul ((A1 hL (J2 i) (u6 i)).continuous.inner continuous_const))
 ·refine⟨4^k*Pt i (x+z),ad9 hL hd e8 i (N3 i) (F8 i) (J2 i) (u6 i) (R7 i) (F2 i) (x+z) (ae1 _ ?_) _⟩;rw[mem_closedBall]at hx ⊢;have kp:=dist_triangle (x+z) x a6.k8;have hzx:dist (x+z) x=‖z‖:=by rw[dist_eq_norm,add_sub_cancel_left]
  linarith
lemma ae6(A:b5)(_hA:A.bc)(hg:p4 A):∃(B:Set Engel) (c:ℝ),IsCompact B∧0<volume.real B∧0<c∧ ∀j:ℕ,A.fi j B c:=by
 obtain⟨rB,r0,D0,ρ,f8,cA,ah,N1,K5,v3,er,G5⟩:=ab4;have R7:0<((2*Real.pi)^4:ℝ)⁻¹:=by positivity
 obtain⟨c,hc,aH⟩:∃c:ℝ,0<c∧8192*D0*c^2<((2*Real.pi)^4:ℝ)⁻¹:=by
  generalize ((2*Real.pi)^4:ℝ)⁻¹=m at R7 ⊢;refine⟨Real.sqrt (m/(16384*D0)),Real.sqrt_pos.mpr (by positivity),?_⟩;rw[Real.sq_sqrt (by positivity)];have heq:8192*D0*(m/(16384*D0))=m/2:=by
   have B7:D0≠0:=N1.ne';field_simp;norm_num
  linarith
 refine⟨closedBall a6.k8 rB,c,isCompact_closedBall _ _,ENNReal.toReal_pos (Metric.measure_closedBall_pos volume a6.k8 cA).ne' (isCompact_closedBall _ _).measure_lt_top.ne,hc,λj ε hε=>?_⟩;obtain⟨R,hR3,hR⟩:=ac5 (c8.c5 (t6.act b5.p9 (f5 j))) hε;have tE:0<R:=by linarith
 obtain⟨d,hd,e8,Y0⟩:=ac6 tE;obtain⟨b,hb,hl⟩:=ad0 hg j hd e8 tE (lt_add_one R) Y0 (hR _ _);have Z7:0<rB+r0:=by linarith
 have tF:rB+r0<rB+2*r0:=by linarith
 refine⟨eu A j hd e8,r0,ah,b5.wP (cx hg hd e8) hb hl (Eventually.of_forall λk=>bP hd e8 k _),b5.wR (W:=λk=>y3 hd e8 k 1 (A.e6 j k 1)) (λk=>bP hd e8 k _) λx hx s hs hsr=>?_,ae0 hg j hd e8 hl (d3.V1 a6.k8 (rB+r0) (rB+2*r0) Z7 tF) (λq hq=>d3.au _ _ _ _ _ hq) (λq hq=>d3.av _ _ _ _ _ λh=>hq (ball_subset_closedBall h)) (λi=>ad6 v3 Z7 tF K5 i) G5⟩;have h9:closedBall x (s/2)⊆closedBall a6.k8 (rB+2*r0):=by
  intro q hq;rw[mem_closedBall]at hx hq ⊢;have:=dist_triangle q x a6.k8;linarith
 refine ad5 hg j hd e8 hs (v3.continuousOn.mono λq hq=>mem_ball.mpr ((mem_closedBall.mp (h9 hq)).trans_lt K5)) (λq hq=>er q (h9 hq)) N1.le aH λq hq=>?_;have e5:‖f8 q‖<=R:=by
  have ak4:‖f8 q‖<=3:=(pi_norm_le_iff_of_nonneg (by norm_num)).mpr λi=>by
   rw[Real.norm_eq_abs];exact(Finset.single_le_sum (λl _=>abs_nonneg (f8 q l)) (Finset.mem_univ i)).trans (er q (h9 hq)).2.2.1
  linarith
 rw[Y0,d3.au 0 R (R+1) _ _ (by rw[mem_closedBall,dist_zero_right];exact e5)];simp
end sH
open OMA.S_arxiv_2610_08976 in
theorem OMA.disproof:¬(type_of% @OMA.S_arxiv_2610_08976.main):=wb sH.ae6
