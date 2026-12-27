import FormalConjectures.ErdosProblems.«654»
open _root_ renaming Continuous->IV,Dist.dist->Do,Finset->Fg,MeasurableSet->Ms,MeasurableSpace->Ma,
 MeasureTheory.ProbabilityMeasure.le_liminf_measure_open_of_tendsto->Mu,OnePoint->On,
 OnePoint.some->Oe,SecondCountableTopology->Se,congrArg->AP,continuous_fst->IZ,continuous_snd->I3,
 measurable_fst->IY,measurable_snd->I1,mul_le_mul_of_nonneg_left->AE,
 mul_le_mul_of_nonneg_right->H3,mul_nonneg->IR,nsmul_eq_mul->IX,Metric.closedBall->IU,
 Nat.cast_nonneg->GE,Set.InjOn->I0
open Filter renaming Tendsto->Te,atTop->AB
open Finset renaming card_le_card->CO,filter_subset->H4,mem_filter->rq,mem_product->If,
 sum_add_distrib->IW,sum_congr->Co,sum_le_sum->AC,sum_le_sum_of_subset_of_nonneg->I5
open MeasureTheory renaming IsFiniteMeasure->I4,Measure->Me,ProbabilityMeasure->Pr,
 measure_ne_top->I2
/-
Credit: @GusEllerm
This file is a port, not a new proof: the mathematics and the Lean proof are the work of the people named here.
Question: Paul Erdős.
Proof: the Solved Conjectures project, https://github.com/1337isnot1337/solved-conjectures (Cinna Davis, https://itsdavis.com, and
OpenAI Codex; the argument for arbitrary collinearity was found by Codex in the WadeDavis research session). Lean formalization
by Cinna Davis: lean/Conjectures/ErdosPinnedDistance*.lean at commit 22e8e8ad5f4983c021c93b12064fa26b7173b377, MIT License (below).
The project says that the proof has had no external refereeing.
One-file port to Lean 4.33.1, which this file starts from: @vincentmele,
integrations/mission-proofs/live/erdos-pinned-distance-average.lean in the same repository and commit (Prove2Me submission
8c10a38d-fa53-4620-a51b-c00af01ea020), Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0.
Crossing lemma for x-monotone arcs (the namespaces called Crossing): HongJin He, https://github.com/hongjin-he/erdos-lean, commit
efede9693a3192e324bc092e5510f16a2aff1804, ErdosLean/Erdos956Upper/Defs.lean and Parts/ArcOrder, PlanarBound, SubsetAverage and
CrossingLemma.lean, Apache License 2.0, as adapted by the Solved Conjectures project. From its NOTICE file:
  erdos-lean
  Copyright 2026 HongJin HE
  The Erdős Problem 956 upper-bound files (ErdosLean/Erdos956Upper/) do not include material from
  third-party code. They reuse the statement file ErdosLean/Erdos956/Statement.lean of this
  repository. The proof follows the published argument of P. Erdős and J. Pach (Combinatorica 10
  (1990), 261-269) via the crossing lemma.
Changes in this file: only the needed declarations are kept, comments are removed, names and layout are shortened, and
sections are merged. The end of the file, which goes from the mean gap to the statement of Erdős Problem 654 (ii), is new.

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
noncomputable section
section
open MeasureTheory
lemma mj{α:Type*}{s:Set α}{l:Filter α}:
  s=ᶠ[l] Set.univ↔s∈l:=Filter.eventuallyEq_univ
lemma MeasureTheory.fX{α:Type*}[Ma α]{μ:Me α}
  (f:α→ENNReal){s:Set α}(hs:Ms s):
  (μ.withDensity f).real s=(∫⁻a in s,f a∂μ).toReal:=by
 rw[Measure.real,withDensity_apply f hs]
lemma ProbabilityTheory.HasLaw.p3{Ω 𝓧:Type*}[Ma Ω]
  [Ma 𝓧]{X:Ω→𝓧}{μ:Me 𝓧}{P:Me Ω}{E:Type*}
  [NormedAddCommGroup E](hX:ProbabilityTheory.HasLaw X μ P){f:𝓧→E}
  (hf:Integrable f μ):Integrable (f∘X) P:=by
 rw[←hX.map_eq]at hf
 exact hf.comp_aemeasurable hX.aemeasurable
namespace MeasureTheory.ProbabilityMeasure
variable{Ω zc:Type*}[Ma Ω][Ma zc]
def e9(ν:Pr Ω)(f:Ω→zc)
  (hf:AEMeasurable f (ν:Me Ω):=by
    first
    | assumption
    | fun_prop
    | (apply Measurable.aemeasurable;fun_prop)
    | (apply IV.aemeasurable;fun_prop)):Pr zc:=
 ν.map hf
lemma b1[TopologicalSpace Ω][OpensMeasurableSpace Ω][TopologicalSpace zc]
  [BorelSpace zc]{f:Ω→zc}(uP:IV f):
  IV (fun ν:Pr Ω=>ν.e9 f uP.measurable.aemeasurable):=
 continuous_map uP
end MeasureTheory.ProbabilityMeasure
end
namespace gU
section
open Classical Finset
lemma i3{α β:Type*}(I:Fg α)(J:Fg β)
  (cn:α→β→Prop){L:ℕ}(FY:∀i∈I,(J.filter (cn i)).card≤L)
  (a:α→ℝ)(mass:∑i∈I,a i≤1)(hn:∀i∈I,0≤a i){u:ℝ}(hu:0≤u):
  (∑i∈I,∑j∈J,if cn i j then u*a i else 0)≤L*u:=by
 have pa (i) (hi:i∈I):(∑j∈J,if cn i j then u*a i else 0)≤(L*u)*a i:=by
  rw[←sum_filter,sum_const,IX,mul_assoc]
  exact H3 (Nat.cast_le.mpr (FY i hi)) (IR hu (hn i hi))
 have h:=AC pa
 rw[←mul_sum]at h
 exact h.trans ((AE mass (IR (GE _) hu)).trans_eq (mul_one _))
lemma pV{α:Type*}(I:Fg α)(a:α→ℝ)(mass:∑i∈I,a i≤1)
  (hn:∀i∈I,0≤a i)(u:ℝ):
  ((I.filter (fun i=>u≤a i)).card:ℝ)*u≤1:=by
 let H:=I.filter (fun i=>u≤a i)
 have h:=AC (s:=H) (fun i hi=>(rq.mp hi).2)
 rw[sum_const,IX]at h
 exact h.trans ((I5 (H4 ..) (fun i hi _=>hn i hi)).trans mass)
lemma fY{α β:Type*}(I:Fg α)(J:Fg β)
  (cn:α→β→Prop){L:ℕ}(xF:∀i∈I,(J.filter (cn i)).card≤L)
  (xG:∀j∈J,(I.filter (fun i=>cn i j)).card≤L)
  (a:α→ℝ)(b:β→ℝ)(c:α→β→ℝ){δ u:ℝ}(qt:0<δ)(hu:0<u)
  (n5:8*(L:ℝ)*u≤δ)
  (ha:∀i∈I,0≤a i)(hb:∀j∈J,0≤b j)
  (w7:∑i∈I,a i≤1)(w8:∑j∈J,b j≤1)
  (EM:∀i∈I,∀j∈J,c i j≤a i*b j)
  (support:∀i∈I,∀j∈J,¬cn i j→c i j=0)
  (es:δ≤∑i∈I,∑j∈J,c i j):
  ∃i∈I,∃j∈J,cn i j∧u≤a i∧u≤b j∧δ*u^2/2≤c i j:=by
 let A:=I.filter (fun i=>u≤a i)
 let B:=J.filter (fun j=>u≤b j)
 let v:=δ*u^2/2
 have hA:(A.card:ℝ)*u≤1:=pV I a w7 ha u
 have hB:(B.card:ℝ)*u≤1:=pV J b w8 hb u
 have hv:0<v:=by dsimp[v];positivity
 by_contra! no
 have pt (i) (hi:i∈I) (j) (hj:j∈J):c i j≤
   ((if cn i j then u*a i else 0)+(if cn i j then u*b j else 0))+
   (if i∈A∧j∈B then v else 0):=by
  have hz:0≤(if i∈A∧j∈B then v else 0):=by split<;>simp[hv.le]
  by_cases he:cn i j
  ·simp only[he,ite_true]
   by_cases B0:i∈A
   ·by_cases B1:j∈B
    ·have hl:=no i hi j hj he (rq.mp B0).2 (rq.mp B1).2
     change c i j<v at hl
     simp only[B0,B1,and_self,ite_true]
     linarith[IR hu.le (ha i hi),IR hu.le (hb j hj)]
    ·have dq:b j<u:=lt_of_not_ge (fun h=>B1 (rq.mpr ⟨hj,h⟩))
     nlinarith only[hz,EM i hi j hj,AE dq.le (ha i hi),IR hu.le (hb j hj)]
   ·have dq:a i<u:=lt_of_not_ge (fun h=>B0 (rq.mpr ⟨hi,h⟩))
    nlinarith only[hz,EM i hi j hj,H3 dq.le (hb j hj),IR hu.le (ha i hi)]
  ·simp only[he,ite_false,add_zero,zero_add,support i hi j hj he]
   exact hz
 have h:=AC fun i hi=>AC (pt i hi)
 simp only[IW]at h
 have tU:=i3 I J cn xF a w7 ha hu.le
 have sC:(∑i∈I,∑j∈J,if cn i j then u*b j else 0)≤L*u:=by
  rw[sum_comm]
  exact i3 J I (fun j i=>cn i j) xG b w8 hb hu.le
 have zm (i):(∑j∈J,if i∈A∧j∈B then v else 0)=if i∈A then(B.card:ℝ)*v else 0:=by
  by_cases hi:i∈A
  ·have he:J.filter (fun j=>j∈B)=B:=by ext;simp[B]
   simp only[hi,true_and,ite_true,←sum_filter,he,sum_const,IX]
  ·simp[hi]
 have xH:(∑i∈I,∑j∈J,if i∈A∧j∈B then v else 0)≤δ/2:=by
  simp_rw[zm]
  have eq:I.filter (fun i=>i∈A)=A:=by ext;simp[A]
  rw[←sum_filter,eq,sum_const,IX]
  have ab:=mul_le_mul hA hB (IR (GE _) hu.le) zero_le_one
  dsimp[v]
  nlinarith only[AE ab qt.le]
 linarith only[h,tU,sC,xH,es,n5,qt]
lemma ff(S:Fg ℕ)(i d:ℕ):
  (S.filter (fun j=>i≤j+d∧j≤ i+d)).card≤2*d+1:=by
 have hs:S.filter (fun j=>i≤j+d∧j≤ i+d)⊆Icc (i-d) (i+d):=by
  intro j hj
  obtain⟨_,a6,bt⟩:=rq.mp hj
  exact mem_Icc.mpr ⟨by omega,bt⟩
 apply(CO hs).trans
 rw[Nat.card_Icc]
 omega
lemma eZ{m n A d:ℕ}(hA:A≤2^d)
  (h:m≤A*n):Nat.log 2 m≤Nat.log 2 n+d:=by
 have uh:n<2^(Nat.log 2 n+1):=Nat.lt_pow_succ_log_self Nat.one_lt_two n
 have hm:m<2^((Nat.log 2 n+d)+1):=by
  calc
   _≤A*n:=h
   _≤2^d*n:=Nat.mul_le_mul_right _ hA
   _<2^d*2^(Nat.log 2 n+1):=Nat.mul_lt_mul_of_pos_left uh (by positivity)
   _=_:=by rw[←pow_add];congr 1;omega
 have FZ:=(Nat.log_lt_of_lt_pow' (b:=2) (by omega:Nat.log 2 n+d+1≠0) hm)
 omega
def bH{ι:Type*}(I:Fg ι)(size:ι→ℕ)(g:ℕ):=
 I.filter (fun i=>Nat.log 2 (size i)=g)
set_option maxHeartbeats 600000 in
lemma k0{ι:Type*}(I:Fg ι)(size:ι→ℕ)(w:ι→ι→ℝ)
  {N δ u:ℝ}(hN:0<N)(qt:0<δ)(hu:0<u){A d:ℕ}(hA:A≤2^d)
  (n5:8*(2*(d:ℝ)+1)*u≤δ)(mass:∑i∈I,(size i:ℝ)≤N)
  (bound:∀i∈I,∀j∈I,w i j≤(size i:ℝ)*size j)
  (support:∀i∈I,∀j∈I,¬(size i≤A*size j∧size j≤A*size i)→w i j=0)
  (es:δ*N^2≤∑i∈I,∑j∈I,w i j):
  ∃g h:ℕ,g≤h+d∧h≤g+d∧
   u*N≤∑i∈bH I size g,(size i:ℝ)∧
   u*N≤∑j∈bH I size h,(size j:ℝ)∧
   δ*u^2/2*N^2≤∑i∈bH I size g,∑j∈bH I size h,w i j:=by
 let B2:=fun i=>Nat.log 2 (size i)
 let K:=I.image B2
 let G:=bH I size
 let m:=fun g=>∑i∈G g,(size i:ℝ)
 let H:=fun g h=>∑i∈G g,∑j∈G h,w i j
 let cn:=fun g h=>g≤h+d∧h≤g+d
 have qz (f:ι→ℝ):∑g∈K,∑i∈G g,f i=∑i∈I,f i:=
  sum_fiberwise_of_maps_to (g:=B2) (t:=K) (fun i hi=>mem_image_of_mem B2 hi) f
 have uQ:(∑g∈K,∑h∈K,H g h)=∑i∈I,∑j∈I,w i j:=by
  have pa g:(∑h∈K,H g h)=∑i∈G g,∑j∈I,w i j:=by
   dsimp only[H]
   rw[sum_comm]
   exact Co rfl fun i _=>qz (w i)
  simp_rw[pa]
  exact qz _
 have hm:(∑g∈K,m g/N)≤1:=by
  rw[←sum_div,div_le_one hN]
  exact(qz _).trans_le mass
 have uR (g) (_:g∈K):0≤ m g/N:=div_nonneg (sum_nonneg fun _ _=>GE _) hN.le
 have fZ (g) (_:g∈K) (h) (_:h∈K):H g h/N^2≤ m g/N*(m h/N):=by
  have dE:H g h≤ m g*m h:=by
   dsimp only[H,m]
   rw[sum_mul]
   apply AC
   intro i hi
   rw[mul_sum]
   exact AC fun j hj=>bound i (rq.mp hi).1 j (rq.mp hj).1
  rw[div_mul_div_comm,←sq]
  exact div_le_div_of_nonneg_right dE (sq_nonneg N)
 have rO (g) (_:g∈K) (h) (_:h∈K) (nf:¬cn g h):H g h/N^2=0:=by
  apply div_eq_zero_iff.mpr (Or.inl ?_)
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  obtain⟨hi,eg⟩:=rq.mp hi
  obtain⟨hj,eh⟩:=rq.mp hj
  apply support _ hi _ hj
  rintro⟨a6,bt⟩
  apply nf
  rw[←eg,←eh]
  exact⟨eZ hA a6,eZ hA bt⟩
 have xI:δ≤∑g∈K,∑h∈K,H g h/N^2:=by
  simp only[←sum_div,uQ]
  exact(le_div_iff₀ (sq_pos_of_pos hN)).mpr es
 have xJ (g) (_:g∈K):(K.filter (cn g)).card≤2*d+1:=ff K g d
 have B3 (h) (_:h∈K):(K.filter (fun g=>cn g h)).card≤2*d+1:=by
  simpa only[cn,and_comm]using ff K h d
 obtain⟨g,_,h,_,ne,mg,mh,gh⟩:=fY K K cn
  (fun g hg=>by convert xJ g hg using 1;congr 1;ext;simp)
  (fun h hh=>by convert B3 h hh using 1;congr 1;ext;simp)
  (fun g=>m g/N) (fun g=>m g/N) (fun g h=>H g h/N^2) qt hu (by exact_mod_cast n5)
  uR uR hm hm fZ rO xI
 exact⟨g,h,ne.1,ne.2,(le_div_iff₀ hN).mp mg,(le_div_iff₀ hN).mp mh,
  (le_div_iff₀ (sq_pos_of_pos hN)).mp gh⟩
lemma pb{ι α:Type*}(I:Fg ι)(C:Fg α)(N:ι→Fg α)
  (hN:∀i∈I,N i⊆C):
  (∑i∈I,(N i).card)^2≤C.card*∑p∈I×ˢ I,((N p.1)∩(N p.2)).card:=by
 let n:=fun z=>(I.filter (fun i=>z∈N i)).card
 have xJ (i:ι) (hi:i∈I):C.bipartiteAbove (fun j z=>z∈N j) i=N i:=by
  ext z
  rw[mem_bipartiteAbove]
  exact and_iff_right_of_imp (fun h=>hN i hi h)
 have xK:∑i∈I,(N i).card=∑z∈C,n z:=by
  calc
   _=∑i∈I,(C.bipartiteAbove (fun j z=>z∈N j) i).card:=Co rfl fun i hi=>AP card (xJ i hi).symm
   _=_:=sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun j z=>z∈N j)
 let both:=fun(p:ι×ι) z=>z∈N p.1∧z∈N p.2
 have wc (p) (hp:p∈I×ˢ I):C.bipartiteAbove both p=N p.1∩N p.2:=by
  ext z
  simp only[mem_bipartiteAbove,both,mem_inter]
  exact and_iff_right_of_imp (fun h=>hN _ (If.mp hp).1 h.1)
 have wd z:(I×ˢ I).bipartiteBelow both z=
   (I.filter (fun i=>z∈N i))×ˢ (I.filter (fun i=>z∈N i)):=by
  ext p
  simp only[mem_bipartiteBelow,both,rq,If]
  tauto
 have we:(∑p∈I×ˢ I,((N p.1)∩(N p.2)).card)=∑z∈C,(n z)^2:=by
  calc
   _=∑p∈I×ˢ I,(C.bipartiteAbove both p).card:=Co rfl fun p hp=>AP card (wc p hp).symm
   _=∑z∈C,((I×ˢ I).bipartiteBelow both z).card:=sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow both
   _=_:=Co rfl fun z _=>by rw[wd,card_product,sq]
 rw[xK,we]
 simpa using sum_mul_sq_le_sq_mul_sq (R:=ℕ) C 1 n
lemma ke{ι κ α:Type*}(I:Fg ι)(J:Fg κ)(S:κ→Fg α)
  (X:ι→κ→Fg α)(hX:∀i∈I,∀j∈J,X i j⊆S j):
  (∑i∈I,∑j∈J,(X i j).card)^2≤
    (∑j∈J,(S j).card)*∑p∈I×ˢ I,∑j∈J,((X p.1 j)∩(X p.2 j)).card:=by
 let _:DecidableEq (Σ _:κ,α):=Classical.decEq _
 let C:=J.sigma S
 let N:=fun i=>J.sigma (X i)
 have F0 (i) (hi:i∈I):N i⊆C:=fun z hz=>by
  obtain⟨hj,hz⟩:=mem_sigma.mp hz
  exact mem_sigma.mpr ⟨hj,hX i hi z.1 hj hz⟩
 have h:=pb I C N F0
 have inter (i k:ι):N i∩N k=J.sigma (fun j=>X i j∩X k j):=by
  ext z
  simp[N,and_assoc,and_left_comm]
 have he:(∑p∈I×ˢ I,(N p.1∩N p.2).card)=∑p∈I×ˢ I,∑j∈J,(X p.1 j∩X p.2 j).card:=by
  apply Co rfl
  intro p _
  rw[inter,card_sigma]
 calc
  _≤C.card*∑p∈I×ˢ I,(N p.1∩N p.2).card:=by simpa only[card_sigma,N]using h
  _=_:=by rw[he];simp[C,card_sigma]
lemma f2{ι κ α:Type*}{I:Fg ι}{J:Fg κ}
  (hi:I.Nonempty)(hj:J.Nonempty)(S:κ→Fg α)(X:ι→κ→Fg α)
  (hX:∀i∈I,∀j∈J,X i j⊆S j){T k:ℝ}(hT:0<T)(hk:1≤k)
  (qA:∀j∈J,((S j).card:ℝ)≤T)
  (es:T*I.card*J.card≤k*∑i∈I,∑j∈J,((X i j).card:ℝ))
  (F:Fg (ι×ι))(w9:4*k^2*F.card≤(I.card:ℝ)^2):
  ∃u∈I×ˢ I,u∉F∧(J.card:ℝ)≤4*k^2*((J.filter (fun j=>
   T≤4*k^2*((X u.1 j∩X u.2 j).card:ℝ))).card:ℝ):=by
 let c:=4*k^2
 let j1:=I×ˢ I
 let n:=fun(u:ι×ι) j=>((X u.1 j∩X u.2 j).card:ℝ)
 let m:=∑i∈I,∑j∈J,((X i j).card:ℝ)
 let g:=fun u=>J.filter (fun j=>T≤c*n u j)
 let v:=fun u=>∑j∈J,n u j
 let V:=∑u∈j1,v u
 have hp:0<(I.card:ℝ):=by exact_mod_cast hi.card_pos
 have hq:0<(J.card:ℝ):=by exact_mod_cast hj.card_pos
 have hc:0<c:=by dsimp[c];positivity
 have hV:0≤V:=by dsimp[V,v,n];positivity
 have pc:(∑j∈J,((S j).card:ℝ))≤(J.card:ℝ)*T:=by
  simpa using AC qA
 have F1:m^2≤(∑j∈J,((S j).card:ℝ))*V:=by
  dsimp[m,V,v,j1,n]
  exact_mod_cast ke I J S X hX
 have xL:T*(I.card:ℝ)^2*J.card≤k^2*V:=by
  apply(mul_le_mul_iff_left₀ (mul_pos hT hq)).mp
  change T*I.card*J.card≤k*m at es
  have hs:=pow_le_pow_left₀ (show(0:ℝ)≤T*I.card*J.card by positivity) es 2
  have hh:=F1.trans (H3 pc hV)
  nlinarith only[hs,AE hh (sq_nonneg k)]
 have iJ (u:ι×ι) (hu:u∈j1) (j) (h:j∈J):n u j≤T:=by
  have sE:=(inter_subset_left:X u.1 j∩X u.2 j⊆X u.1 j).trans (hX _ (If.mp hu).1 _ h)
  exact(Nat.cast_le.mpr (CO sE)).trans (qA j h)
 by_contra! none
 have pa (u) (hu:u∈j1) (hF:u∉F):c*v u≤2*J.card*T:=by
  have pt (j) (qu:j∈J):c*n u j≤T+(if j∈g u then c*T else 0):=by
   by_cases hg:j∈g u
   ·rw[if_pos hg]
    linarith[AE (iJ u hu j qu) hc.le]
   ·rw[if_neg hg,add_zero]
    exact le_of_lt (lt_of_not_ge (fun ht=>hg (rq.mpr ⟨qu,ht⟩)))
  have h:=AC pt
  have hg:J.filter (fun j=>j∈g u)=g u:=by ext j;simp[g]
  rw[←mul_sum,IW,←sum_filter,hg]at h
  have hn:c*((g u).card:ℝ)<J.card:=none u hu hF
  dsimp[v]
  simp only[sum_const,IX]at h
  nlinarith only[h,H3 hn.le hT.le]
 have pd (u) (hu:u∈j1):
   c*v u≤2*J.card*T+(if u∈F then c*J.card*T else 0):=by
  by_cases hf:u∈F
  ·rw[if_pos hf]
   have h:v u≤J.card*T:=by simpa[v]using AC (iJ u hu)
   nlinarith only[AE h hc.le,IR hq.le hT.le]
  ·simpa[hf]using pa u hu hf
 have h:=AC pd
 rw[←mul_sum,IW]at h
 have ui:(j1.card:ℝ)=(I.card:ℝ)^2:=by simp[j1,sq]
 have FF:j1.filter (fun u=>u∈F)⊆F:=fun u hu=>(rq.mp hu).2
 have hF:((j1.filter (fun u=>u∈F)).card:ℝ)≤(F.card:ℝ):=by
  exact_mod_cast CO FF
 rw[←sum_filter]at h
 simp only[sum_const,IX,ui]at h
 change c*V≤_ at h
 change c*F.card≤(I.card:ℝ)^2 at w9
 have gk:0<T*(I.card:ℝ)^2*J.card:=by positivity
 have EN:=H3 hF (show 0≤c*J.card*T by positivity)
 have zn:=H3 w9 (show 0≤(J.card:ℝ)*T by positivity)
 dsimp[c]at h EN zn
 nlinarith only[h,EN,zn,xL,gk]
end
section
open Classical Finset
open scoped Pointwise
def bP{α β:Type*}(B:Fg β)(r:α→β→Prop)(x z:α):=
 B.filter (fun y=>r x y∧r z y)
lemma p4{α β:Type*}{A:Fg α}{B:Fg β}
  (ha:A.Nonempty)(hb:B.Nonempty)(r:α→β→Prop){k:ℝ}(hk:1≤k)
  (es:(A.card:ℝ)*B.card≤k*∑y∈B,((A.filter (fun x=>r x y)).card:ℝ)):
  ∃S⊆A,∃W⊆S,
   (A.card:ℝ)≤2*k*S.card∧(S.card:ℝ)≤2*W.card∧
   ∀x∈W,∀y∈W,
    (S.card:ℝ)≤2*((S.filter (fun z=>
      (B.card:ℝ)≤64*k^2*(bP B r x z).card∧
      (B.card:ℝ)≤64*k^2*(bP B r y z).card)).card:ℝ):=by
 let K:=64*k^2
 let iK:=fun x z=>K*(bP B r x z).card<B.card
 let D:=(A×ˢ A).filter (fun q=>iK q.1 q.2)
 let has:=fun(q:α×α) y=>r q.1 y∧r q.2 y
 let N:=fun y=>A.filter (fun x=>r x y)
 let d:=fun y=>(D.filter (fun q=>has q y)).card
 have hK:0<K:=by dsimp[K];positivity
 have EO:(0:ℝ)<A.card:=by exact_mod_cast ha.card_pos
 have hD:(D.card:ℝ)≤(A.card:ℝ)^2:=by
  have h:=CO (H4 (fun q:α×α=>iK q.1 q.2) (A×ˢ A))
  rw[card_product,←sq]at h
  exact_mod_cast h
 have ew:(∑y∈B,(d y:ℝ))=∑q∈D,((bP B r q.1 q.2).card:ℝ):=by
  exact_mod_cast(sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
   (s:=D) (t:=B) has).symm
 have xM:K*∑y∈B,(d y:ℝ)≤B.card*(A.card:ℝ)^2:=by
  rw[ew,mul_sum]
  calc
   _≤∑_q∈D,(B.card:ℝ):=AC fun q hq=>((rq.mp hq).2:iK q.1 q.2).le
   _≤_:=by simpa[mul_comm]using AE hD (GE B.card)
 have uQ:(∑y∈B,((A.card:ℝ)^2+K*d y))≤
   ∑y∈B,2*k*A.card*(N y).card:=by
  rw[IW,←mul_sum,←mul_sum]
  simp only[sum_const,IX]
  have h:=AE es (le_of_lt EO)
  dsimp[N]
  nlinarith only[xM,h]
 obtain⟨v,_,hv⟩:=exists_le_of_sum_le hb uQ
 let S:=N v
 have hS:S⊆A:=H4 ..
 have EP:(A.card:ℝ)≤2*k*S.card:=by
  change _≤2*k*(N v).card
  nlinarith only[hv,EO,IR hK.le (GE (d v))]
 have B4:0<(S.card:ℝ):=by by_contra! h;nlinarith[mul_nonpos_of_nonneg_of_nonpos (show 0≤2*k by linarith) h]
 have ml:16*(d v:ℝ)≤(S.card:ℝ)^2:=by
  change(A.card:ℝ)^2+64*k^2*d v≤2*k*A.card*S.card at hv
  have h1:=H3 EP (show 0≤2*k*S.card by positivity)
  have sF:0<k^2:=by positivity
  by_contra! hn
  nlinarith only[hv,h1,mul_lt_mul_of_pos_left hn sF,sq_nonneg (A.card:ℝ)]
 let i4:=fun x=>(S.filter (iK x)).card
 have uS:∑x∈S,i4 x=d v:=by
  have tw:(S×ˢ S).filter (fun q=>iK q.1 q.2)=D.filter (fun q=>has q v):=by
   ext q
   simp only[S,N,D,has,rq,If]
   tauto
  conv_rhs=>
   rw[←show((S×ˢ S).filter (fun q=>iK q.1 q.2)).card=d v from AP card tw,
    card_eq_sum_ones,sum_filter,sum_product]
  apply Co rfl
  intro x _
  rw[show i4 x=(S.filter (iK x)).card from rfl,card_eq_sum_ones,sum_filter]
 let W:=S.filter (fun x=>4*(i4 x:ℝ)≤S.card)
 have hW:W⊆S:=H4 ..
 have xN:((S\W).card:ℝ)=(S.card:ℝ)-W.card:=by
  rw[card_sdiff_of_subset hW,Nat.cast_sub (CO hW)]
 have xO:(S.card:ℝ)≤2*W.card:=by
  have h1:((S\W).card:ℝ)*S.card≤4*∑x∈S\W,(i4 x:ℝ):=by
   rw[mul_sum,←IX,←sum_const]
   exact AC fun x hx=>le_of_lt (lt_of_not_ge (fun h=>
    (mem_sdiff.mp hx).2 (rq.mpr ⟨(mem_sdiff.mp hx).1,h⟩)))
  have h2:(∑x∈S\W,(i4 x:ℝ))≤d v:=by
   rw[←uS,Nat.cast_sum]
   exact I5 sdiff_subset (fun _ _ _=>by positivity)
  rw[xN]at h1
  by_contra! hn
  nlinarith only[h1,h2,ml,mul_lt_mul_of_pos_right hn B4,sq_nonneg (S.card:ℝ)]
 refine⟨S,hS,W,hW,EP,xO,?_⟩
 intro x hx y hy
 let T:=S.filter (fun z=>¬iK x z∧¬iK y z)
 have hT:T⊆S:=H4 ..
 have uj:S\T⊆S.filter (iK x)∪S.filter (iK y):=by
  intro z hz
  obtain⟨hz,hn⟩:=mem_sdiff.mp hz
  simp only[T,rq,hz,true_and,not_and,not_not]at hn
  by_cases h:iK x z
  ·exact mem_union_left _ (rq.mpr ⟨hz,h⟩)
  ·exact mem_union_right _ (rq.mpr ⟨hz,hn h⟩)
 have hc:=(CO uj).trans (card_union_le _ _)
 have hs:(S.card:ℝ)-T.card≤ i4 x+i4 y:=by
  rw[card_sdiff_of_subset hT]at hc
  rw[←Nat.cast_sub (CO hT)]
  exact_mod_cast(show S.card-T.card≤ i4 x+i4 y from hc)
 have sG:=(rq.mp hx).2
 have uT:=(rq.mp hy).2
 change 4*(i4 x:ℝ)≤S.card at sG
 change 4*(i4 y:ℝ)≤S.card at uT
 have tx:(S.card:ℝ)≤2*T.card:=by linarith
 simpa[T,iK,K]using tx
def kD(q:(ℝ×ℝ)×ℝ×ℝ):=(q.1.1-q.1.2+q.2.1-q.2.2)/2
lemma mm(B T:Fg ℝ)(x y:ℝ)(d:ℝ)(hd:x-y=d):
  (∑z∈T,(bP B (fun a b=>2*a-b∈B) x z).card*
    (bP B (fun a b=>2*a-b∈B) y z).card)≤
    (((B×ˢ B)×ˢ (B×ˢ B)).filter (fun q=>kD q=d)).card:=by
 let gS z:=(bP B (fun a b=>2*a-b∈B) x z)×ˢ
  (bP B (fun a b=>2*a-b∈B) y z)
 let f:(Σ _:ℝ,ℝ×ℝ)→(ℝ×ℝ)×ℝ×ℝ:=fun⟨z,a,b⟩=>
  ((2*x-a,2*z-a),2*z-b,2*y-b)
 have xP:Set.MapsTo f (T.sigma gS) (((B×ˢ B)×ˢ (B×ˢ B)).filter (fun q=>kD q=d)):=by
  rintro⟨z,a,b⟩ h
  obtain⟨_,ha,hb⟩:=(show z∈T∧a∈bP B _ x z∧b∈bP B _ y z by
   simpa only[mem_coe,mem_sigma,gS,If]using h)
  simp only[bP,rq]at ha hb
  obtain⟨_,sH,F2⟩:=ha
  obtain⟨_,B5,F3⟩:=hb
  exact rq.mpr ⟨mk_mem_product (mk_mem_product sH F2) (mk_mem_product F3 B5),by
   dsimp[kD,f];linarith⟩
 have n6:Function.Injective f:=by
  rintro⟨z,a,b⟩ ⟨Z,A,C⟩ h
  simp only[f,Prod.mk.injEq]at h
  obtain⟨⟨a6,bt⟩,fh,ru⟩:=h
  have wg:a=A:=by linarith
  have zo:z=Z:=by linarith
  have zq:b=C:=by linarith
  subst A;subst Z;subst C
  rfl
 simpa only[card_sigma,gS,card_product]using card_le_card_of_injOn f xP n6.injOn
lemma i5{A B:Fg ℝ}(ha:A.Nonempty)(hb:B.Nonempty)
  {k:ℝ}(hk:1≤k)(es:(A.card:ℝ)*B.card≤
   k*∑b∈B,((A.filter (fun x=>2*x-b∈B)).card:ℝ)):
  ∃W⊆A,(A.card:ℝ)≤4*k*W.card∧
   (A.card:ℝ)*(W-W).card≤4*k*(64*k^2)^2*(B.card:ℝ)^2:=by
 let r:=fun(x b:ℝ)=>2*x-b∈B
 let K:=64*k^2
 let F:=fun d=>(((B×ˢ B)×ˢ (B×ˢ B)).filter (fun q=>kD q=d)).card
 obtain⟨S,hS,W,hW,B6,F4,wh⟩:=p4 ha hb r hk (by
  convert es using 1
  congr 1
  apply Co rfl
  intro y _
  congr 2
  ext x
  simp[r])
 refine⟨W,hW.trans hS,?_,?_⟩
 ·nlinarith[AE F4 (show 0≤2*k by linarith)]
 have hK:0<K:=by dsimp[K];positivity
 have hks:0≤k:=by linarith
 have pe (d:ℝ) (hd:d∈W-W):
   (S.card:ℝ)*(B.card:ℝ)^2≤2*K^2*(F d:ℝ):=by
  obtain⟨x,hx,y,hy,rZ⟩:=mem_sub.mp hd
  let T:=S.filter (fun z=>(B.card:ℝ)≤K*(bP B r x z).card∧
   (B.card:ℝ)≤K*(bP B r y z).card)
  have hT:(S.card:ℝ)≤2*T.card:=wh x hx y hy
  let ro:=fun z=>(bP B r x z).card*(bP B r y z).card
  have product (z:ℝ) (hz:z∈T):(B.card:ℝ)^2≤K^2*(ro z:ℝ):=by
   obtain⟨_,Bw,zr⟩:=rq.mp hz
   have h:=mul_le_mul Bw zr (GE _) (Bw.trans' (GE _))
   dsimp[ro]
   push_cast
   nlinarith only[h]
  have dU:=AC product
  rw[sum_const,IX,←mul_sum]at dU
  have tz:(∑z∈T,(ro z:ℝ))≤F d:=by
   exact_mod_cast mm B T x y d rZ
  nlinarith only[H3 hT (sq_nonneg (B.card:ℝ)),
   dU,AE tz (sq_nonneg K)]
 have pc:∑d∈W-W,(F d:ℝ)≤(B.card:ℝ)^4:=by
  have h:=CO (H4 (fun q=>kD q∈W-W) ((B×ˢ B)×ˢ (B×ˢ B)))
  rw[←sum_card_fiberwise_eq_card_filter _ _ kD,card_product,card_product]at h
  norm_cast
  convert h using 1;ring
 have h:=AC pe
 rw[sum_const,IX,←mul_sum]at h
 have F5:0<(B.card:ℝ)^2:=by exact sq_pos_of_pos (by exact_mod_cast hb.card_pos)
 apply(mul_le_mul_iff_left₀ F5).mp
 change _≤(4*k*K^2*(B.card:ℝ)^2)*_
 have B7:=h.trans (AE pc (show 0≤2*K^2 by positivity))
 have uU:=H3 B6
  (show 0≤((W-W).card:ℝ)*(B.card:ℝ)^2 by positivity)
 nlinarith only[uU,AE B7 (show 0≤2*k by positivity)]
lemma gA{A B:Fg ℝ}(ha:A.Nonempty)(hb:B.Nonempty)
  {k l:ℝ}(hk:1≤k)(fN:(B.card:ℝ)≤l*A.card)
  (es:(A.card:ℝ)*B.card≤k*∑b∈B,((A.filter (fun x=>2*x-b∈B)).card:ℝ)):
  ∃W⊆A,(A.card:ℝ)≤4*k*W.card∧
   ((W+W).card:ℝ)≤(16*k^2*(64*k^2)^2*l^2)^2*W.card:=by
 obtain⟨W,F6,uV,uW⟩:=i5 ha hb hk es
 refine⟨W,F6,uV,?_⟩
 have tU:(0:ℝ)<A.card:=by exact_mod_cast ha.card_pos
 have F7:(0:ℝ)<W.card:=by
  by_contra! h
  have hz:(W.card:ℝ)=0:=le_antisymm h (GE _)
  rw[hz,mul_zero]at uV
  linarith
 let c:=4*k*(64*k^2)^2
 have hc:0≤c:=by dsimp[c];positivity
 have hd:((W-W).card:ℝ)≤16*k^2*(64*k^2)^2*l^2*W.card:=by
  apply(mul_le_mul_iff_right₀ tU).mp
  calc
   _≤c*(B.card:ℝ)^2:=uW
   _≤c*(l*A.card)^2:=by gcongr
   _=A.card*((c*l^2)*A.card):=by ring
   _≤A.card*((c*l^2)*(4*k*W.card)):=by gcongr
   _=_:=by dsimp[c];ring
 have hr:((W+W).card:ℝ)*W.card≤((W-W).card:ℝ)^2:=by
  rw[sq]
  exact_mod_cast ruzsa_triangle_inequality_add_sub_sub W W W
 apply(mul_le_mul_iff_left₀ F7).mp
 calc
  _≤((W-W).card:ℝ)^2:=hr
  _≤(16*k^2*(64*k^2)^2*l^2*W.card)^2:=by gcongr
  _=_:=by ring
def ay(B:Fg ℝ)(u:ℝ):=B.filter (fun b=>2*u-b∈B∧2*u-b≠b)
def dV(B:Fg ℝ)(N k:ℝ):Fg ℝ:=
 ((B+B).image (·/2)).filter (fun u=>N≤2*k*(ay B u).card)
def eQ(A B:Fg ℝ)(a o N k:ℝ):Fg ℝ:=
 A.filter (fun x=>a≠0∧o+a*x∈dV B N k)
lemma e5(B M:Fg ℝ):
  ∑u∈M,(ay B u).card≤B.card^2:=by
 let f:(Σ _:ℝ,ℝ)→ℝ×ℝ:=fun q=>(q.2,2*q.1-q.2)
 have map:Set.MapsTo f (M.sigma (ay B)) ((B×ˢ B:Fg (ℝ×ℝ)):Set (ℝ×ℝ)):=by
  intro q hq
  obtain⟨_,h⟩:=mem_sigma.mp hq
  obtain⟨hb,sC,_⟩:=rq.mp h
  exact mk_mem_product hb sC
 have inj:Function.Injective f:=by
  rintro⟨u,b⟩ ⟨v,c⟩ h
  obtain⟨rfl,h⟩:=Prod.mk.inj h
  have e:u=v:=by linarith
  subst v;rfl
 simpa only[card_sigma,card_product,sq]using card_le_card_of_injOn f map inj.injOn
lemma k1{N k:ℝ}(hN:0<N)(hk:0≤k)(B:Fg ℝ)
  (hs:(B.card:ℝ)≤N):((dV B N k).card:ℝ)≤2*k*N:=by
 let M:=dV B N k
 have low (u) (hu:u∈M):N≤2*k*(ay B u).card:=(rq.mp hu).2
 have high:(∑u∈M,((ay B u).card:ℝ))≤(B.card:ℝ)^2:=by
  exact_mod_cast e5 B M
 have h:=AC low
 rw[sum_const,IX,←mul_sum]at h
 apply(mul_le_mul_iff_left₀ hN).mp
 calc
  _≤2*k*∑u∈M,((ay B u).card:ℝ):=h
  _≤2*k*(B.card:ℝ)^2:=by gcongr
  _≤2*k*N^2:=by gcongr
  _=2*k*N*N:=by ring
lemma nm{B:Fg ℝ}{u N k:ℝ}(hN:0<N)
  (h:N≤2*k*(ay B u).card):u∈dV B N k:=by
 have gk:0<(ay B u).card:=by
  by_contra! hz
  have he:(ay B u).card=0:=by omega
  simp[he]at h
  linarith
 obtain⟨b,hb⟩:=card_pos.mp gk
 obtain⟨hb,sC,_⟩:=rq.mp hb
 exact rq.mpr ⟨mem_image.mpr ⟨_,add_mem_add hb sC,by ring⟩,h⟩
def dg{ι κ:Type*}(I:Fg ι)(J:Fg κ)
  (A:ι→Fg ℝ)(B:κ→Fg ℝ)(a o:ι→κ→ℝ):ℝ:=
 ∑i∈I,∑j∈J,∑x∈A i,
  if a i j≠0 then((ay (B j) (o i j+a i j*x)).card:ℝ)else 0
lemma jG{ι κ:Type*}(I:Fg ι)(J:Fg κ)
  (A:ι→Fg ℝ)(B:κ→Fg ℝ)(a o:ι→κ→ℝ){N k:ℝ}
  (hN:0<N)(hk:0<k)(hA:∀i∈I,((A i).card:ℝ)≤N)
  (hB:∀j∈J,((B j).card:ℝ)≤N)
  (wj:N^2*I.card*J.card≤k*dg I J A B a o):
  N*I.card*J.card≤2*k*∑i∈I,∑j∈J,
   ((eQ (A i) (B j) (a i j) (o i j) N k).card:ℝ):=by
 let E:=fun i j=>eQ (A i) (B j) (a i j) (o i j) N k
 let c:=fun i j x=>((ay (B j) (o i j+a i j*x)).card:ℝ)
 let ro:=fun i j x=>if a i j≠0 then c i j x else 0
 have uX (i) (_:i∈I) (j) (hj:j∈J) (x) (hx:x∈A i):
   2*k*ro i j x≤N+(if x∈E i j then 2*k*N else 0):=by
  have wk:c i j x≤N:=(Nat.cast_le.mpr (CO (H4 ..))).trans (hB j hj)
  by_cases ha:a i j=0
  ·simp only[ro,ha,ne_eq,not_true_eq_false,ite_false,mul_zero]
   split<;>positivity
  by_cases hr:N≤2*k*c i j x
  ·have he:x∈E i j:=rq.mpr ⟨hx,ha,nm hN hr⟩
   rw[show ro i j x=c i j x from if_pos ha,if_pos he]
   linarith[AE wk (show 0≤2*k by positivity)]
  ·have he:x∉E i j:=fun h=>hr (rq.mp (rq.mp h).2.2).2
   rw[show ro i j x=c i j x from if_pos ha,if_neg he,add_zero]
   exact le_of_lt (lt_of_not_ge hr)
 have pd (i) (hi:i∈I) (j) (hj:j∈J):
   2*k*(∑x∈A i,ro i j x)≤N^2+2*k*N*(E i j).card:=by
  have h:=AC (uX i hi j hj)
  have hc:(A i).filter (fun x=>x∈E i j)=E i j:=by ext x;simp[E,eQ]
  rw[←mul_sum,IW]at h
  conv_rhs at h=>rw[←sum_filter,hc]
  simp only[sum_const,IX]at h
  nlinarith only[h,H3 (hA i hi) hN.le]
 have h:=AC (fun i hi=>AC (pd i hi))
 simp only[←mul_sum,IW,sum_const,IX]at h
 change N^2*I.card*J.card≤k*(∑i∈I,∑j∈J,∑x∈A i,ro i j x)at wj
 apply(mul_le_mul_iff_left₀ hN).mp
 change(N*I.card*J.card)*N≤(2*k*∑i∈I,∑j∈J,((E i j).card:ℝ))*N
 nlinarith only[h,wj]
lemma nq{α:Type*}(A:Fg α)
  (k2:Fg α→Prop)(empty:k2 ∅)(cy:Fg α→ℝ)
  (pj:∀R,0≤cy R)
  (uY:∀R⊆A,∀W⊆R,cy R=cy (R\W)+cy W)
  {d e:ℝ}(hd:0<d)
  (r0:∀R⊆A,e<cy R→∃W⊆R,k2 W∧d≤W.card):
  ∃W⊆A,k2 W∧d*cy A≤d*e+A.card*cy W:=by
 let cZ:=A.powerset.filter k2
 have bO:cZ.Nonempty:=⟨∅,rq.mpr ⟨mem_powerset.mpr (empty_subset _),empty⟩⟩
 obtain⟨W,hW,iJ⟩:=exists_max_image cZ cy bO
 refine⟨W,mem_powerset.mp (rq.mp hW).1,(rq.mp hW).2,?_⟩
 have bound (n:ℕ) (R:Fg α) (hR:R⊆A) (hn:R.card=n):
   d*cy R≤d*e+R.card*cy W:=by
  induction n using Nat.strong_induction_on generalizing R with
  | h n ih=>
   by_cases hs:cy R≤e
   ·linarith[AE hs hd.le,IR (GE R.card) (pj W)]
   obtain⟨U,hU,hg,hu⟩:=r0 R hR (lt_of_not_ge hs)
   have huc:0<U.card:=by exact_mod_cast(hd.trans_le hu)
   have tz:=card_sdiff_add_card_eq_card hU
   have zs:=ih (R\U).card (by omega) (R\U) (sdiff_subset.trans hR) rfl
   have hM:cy U≤cy W:=iJ U (rq.mpr ⟨mem_powerset.mpr (hU.trans hR),hg⟩)
   have tv:((R\U).card:ℝ)+U.card=R.card:=by exact_mod_cast tz
   rw[uY R hR U hU]
   nlinarith only[zs,AE hM hd.le,
    H3 hu (pj W),
    AP (fun x:ℝ=>x*cy W) tv]
 exact bound A.card A Subset.rfl rfl
lemma du(A:Fg ℝ){a:ℝ}(h:a≠0)(o:ℝ):
  ((A.image (fun x=>o+a*x))+(A.image (fun x=>o+a*x))).card=(A+A).card:=by
 have he:A.image (fun x=>o+a*x)+A.image (fun x=>o+a*x)=
   (A+A).image (fun u=>2*o+a*u):=by
  ext z
  constructor
  ·intro hz
   obtain⟨p,hp,q,hq,rfl⟩:=mem_add.mp hz
   obtain⟨x,hx,rfl⟩:=mem_image.mp hp
   obtain⟨y,hy,rfl⟩:=mem_image.mp hq
   exact mem_image.mpr ⟨x+y,add_mem_add hx hy,by ring⟩
  ·intro hz
   obtain⟨p,hp,rfl⟩:=mem_image.mp hz
   obtain⟨x,hx,y,hy,rfl⟩:=mem_add.mp hp
   refine mem_add.mpr ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,?_⟩
   ring
 rw[he,card_image_of_injective]
 exact fun _ _ eq=>(mul_right_inj' h).mp (add_left_cancel eq)
lemma qB{a:ℝ}(ha:a≠0)(o:ℝ):
  Function.Injective (fun x=>o+a*x):=
 fun _ _ e=>(mul_right_inj' ha).mp (add_left_cancel e)
lemma k3(R B:Fg ℝ)(hR:R.Nonempty)(hB:B.Nonempty)
  {a:ℝ}(ha:a≠0)(o:ℝ){k l:ℝ}(hk:1≤k)(hs:(B.card:ℝ)≤l*R.card)
  (es:(R.card:ℝ)*B.card≤k*∑b∈B,
    (((R.image (fun x=>o+a*x)).filter (fun u=>2*u-b∈B)).card:ℝ)):
  ∃W⊆R,(R.card:ℝ)≤4*k*W.card∧((W+W).card:ℝ)≤
   (16*k^2*(64*k^2)^2*l^2)^2*W.card:=by
 let f:=fun x=>o+a*x
 have n6:=qB ha o
 have H:=card_image_of_injective R n6
 obtain⟨U,hU,hc,hu⟩:=gA (hR.image f) hB hk
  (by rwa[show(R.image f).card=R.card from H]) (by rwa[show(R.image f).card=R.card from H])
 let W:=R.filter (fun x=>f x∈U)
 have im:W.image f=U:=by
  ext u
  constructor
  ·rintro h
   obtain⟨v,hv,rfl⟩:=mem_image.mp h
   exact(rq.mp hv).2
  ·intro h
   obtain⟨v,hv,rfl⟩:=mem_image.mp (hU h)
   exact mem_image_of_mem _ (rq.mpr ⟨hv,h⟩)
 have Wc:U.card=W.card:=im▸card_image_of_injective W n6
 refine⟨W,H4 ..,?_,?_⟩
 ·rwa[←Wc,←H]
 ·rwa[←du W ha o,←Wc,show W.image (fun x=>o+a*x)=U from im]
lemma pk(U B:Fg ℝ)(k:ℝ)
  (pe:∀u∈U,(B.card:ℝ)≤k*((B.filter (fun b=>2*u-b∈B)).card:ℝ)):
  (U.card:ℝ)*B.card≤k*∑b∈B,((U.filter (fun u=>2*u-b∈B)).card:ℝ):=by
 have j2:(∑u∈U,(B.filter (fun b=>2*u-b∈B)).card)=
   ∑b∈B,(U.filter (fun u=>2*u-b∈B)).card:=by
  convert sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
   (s:=U) (t:=B) (fun u b=>2*u-b∈B)using 1
  all_goals apply Co rfl;intro _ _;congr 1
 have h:=AC pe
 rw[sum_const,IX,←mul_sum,←Nat.cast_sum,j2,Nat.cast_sum]at h
 exact h
set_option maxHeartbeats 700000 in
lemma gV{ι:Type*}(A:Fg ℝ)(J:Fg ι)
  (E B:ι→Fg ℝ)(a o:ι→ℝ){t k l:ℝ}(ht:0<t)(hk:1≤k)
  (hl:0≤l)(ha:∀j∈J,(E j).Nonempty→a j≠0)
  (hb:∀j∈J,(B j).Nonempty)(hs:∀j∈J,((B j).card:ℝ)≤l*t)
  (B8:∀j∈J,∀x∈E j,((B j).card:ℝ)≤k*
    (((B j).filter (fun b=>2*(o j+a j*x)-b∈B j)).card:ℝ)):
  ∃W⊆A,((W+W).card:ℝ)≤(16*k^2*(64*k^2)^2*l^2)^2*W.card∧
   t*(∑j∈J,((A∩E j).card:ℝ))≤t*(J.card*t)+
    4*k*A.card*(∑j∈J,((W∩E j).card:ℝ)):=by
 let C:=(16*k^2*(64*k^2)^2*l^2)^2
 let cy:=fun(R:Fg ℝ)=>∑j∈J,((R∩E j).card:ℝ)
 let k2:=fun(W:Fg ℝ)=>((W+W).card:ℝ)≤C*W.card
 have c1:0<4*k:=by linarith
 have add (R:Fg ℝ) (_:R⊆A) (W:Fg ℝ) (hW:W⊆R):
   cy R=cy (R\W)+cy W:=by
  simp only[cy,←IW]
  apply Co rfl
  intro j _
  have he:(R∩E j)\(W∩E j)=(R\W)∩E j:=by ext;simp;tauto
  have v3:W∩E j⊆R∩E j:=inter_subset_inter_right hW
  have h:=card_sdiff_add_card_eq_card v3
  rw[he]at h
  exact_mod_cast h.symm
 have r0 (R:Fg ℝ) (_:R⊆A) (he:J.card*t<cy R):
   ∃W⊆R,k2 W∧t/(4*k)≤W.card:=by
  have hx:∃j∈J,t<((R∩E j).card:ℝ):=by
   by_contra! hn
   exact he.not_ge (by simpa[cy]using AC hn)
  obtain⟨j,hj,xQ⟩:=hx
  let D:=R∩E j
  have hD:D.Nonempty:=card_pos.mp (by exact_mod_cast ht.trans xQ)
  have tU:=ha j hj (hD.mono inter_subset_right)
  have B9:((B j).card:ℝ)≤l*D.card:=(hs j hj).trans (AE xQ.le hl)
  let f:=fun x=>o j+a j*x
  have p5 (u) (hu:u∈D.image f):((B j).card:ℝ)≤
    k*(((B j).filter (fun b=>2*u-b∈B j)).card:ℝ):=by
   obtain⟨x,hx,rfl⟩:=mem_image.mp hu
   exact B8 j hj x (mem_inter.mp hx).2
  have uk:=pk (D.image f) (B j) k p5
  rw[card_image_of_injective D (qB tU (o j))]at uk
  obtain⟨W,hW,fN,hd⟩:=k3 D (B j) hD (hb j hj) tU (o j) hk B9 uk
  exact⟨W,hW.trans inter_subset_left,hd,(div_le_iff₀ c1).mpr (by dsimp[D]at fN;linarith only[xQ,fN])⟩
 have xR:k2 ∅:=by change(((∅:Fg ℝ)+∅).card:ℝ)≤C*(∅:Fg ℝ).card;simp
 obtain⟨W,hW,hg,pj⟩:=nq A k2 xR cy
  (fun _=>sum_nonneg fun _ _=>GE _) add (div_pos ht c1) r0
 refine⟨W,hW,hg,?_⟩
 change t*cy A≤t*(J.card*t)+4*k*A.card*cy W
 have hc:=AE pj c1.le
 field_simp[c1.ne']at hc
 nlinarith only[hc]
end
namespace ao
open Classical Finset
lemma kE{α:Type*}(F D:Fg α)(m:ℕ)
  (hF:F.card=2*m)(hm:14≤ m)(hD:D⊆F)(hd:D.card≤7):
  (F.powersetCard m).card≤4^7*((F.powersetCard m).filter (D⊆·)).card:=by
 classical
 let d:=D.card
 have Ca:d≤ m:=by dsimp[d];omega
 rw[card_filter_powersetCard_subset D F m hD Ca,card_powersetCard,hF]
 change(2*m).choose m≤4^7*(2*m-d).choose (m-d)
 have h1:=(2*m).descFactorial_le_pow d
 have h2:=m.pow_sub_le_descFactorial d
 have h3:2*m≤4*(m+1-d):=by dsimp[d];omega
 have h4:=Nat.pow_le_pow_left h3 d
 rw[mul_pow 4]at h4
 have h5:(2*m).choose d≤4^7*m.choose d:=by
  apply le_of_mul_le_mul_left (a:=d.factorial) _ (Nat.factorial_pos d)
  rw[←Nat.descFactorial_eq_factorial_mul_choose,mul_left_comm,←Nat.descFactorial_eq_factorial_mul_choose]
  exact h1.trans (h4.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hd) h2))
 apply le_of_mul_le_mul_right (a:=m.choose d) _ (Nat.choose_pos Ca)
 rw[Nat.choose_mul Ca]
 calc
  _≤(4^7*m.choose d)*(2*m-d).choose (m-d):=Nat.mul_le_mul_right _ h5
  _=_:=by ac_rfl
lemma k4(m k:ℕ){b:ℝ}(hb:0≤b)(sC:b≤1):
  b^k*(1-b)^m≤(k.factorial:ℝ)/((m:ℝ)+1)^k:=by
 have zt:
   b^k*(1-b)^m*(m+k).choose k≤(b+(1-b))^(m+k):=by
  rw[add_pow]
  have h:=single_le_sum (s:=range (m+k+1))
   (f:=fun i=>b^i*(1-b)^(m+k-i)*((m+k).choose i:ℝ))
   (fun _ _=>by positivity) (mem_range.mpr (by omega:k< m+k+1))
  simpa using h
 have hc:=Nat.pow_le_choose (α:=ℝ) k (m+k)
 rw[show m+k+1-k=m+1 by omega]at hc
 push_cast at hc
 apply(le_div_iff₀ (by positivity)).mpr
 have hf:(0:ℝ)<k.factorial:=by exact_mod_cast Nat.factorial_pos k
 have hh:=AE ((div_le_iff₀ hf).mp hc) (by positivity:0≤b^k*(1-b)^m)
 have xS:b^k*(1-b)^m*(m+k).choose k≤1:=by simpa using zt
 calc
  _≤_:=hh
  _=(b^k*(1-b)^m*(m+k).choose k)*k.factorial:=by ring
  _≤_:=by simpa using H3 xS hf.le
lemma oB{a n:ℕ}(ha:a≤n)(m:ℕ):
  a.choose m*n^m≤n.choose m*a^m:=by
 induction m with
 | zero=>simp
 | succ m ih=>
  by_cases hma:a≤ m
  ·rw[Nat.choose_eq_zero_of_lt (by omega:a< m+1)]
   simp
  have F8:m≤a:=by omega
  have Bx:=F8.trans ha
  have dh:(a-m)*n≤(n-m)*a:=by
   rw[Nat.sub_mul,Nat.sub_mul]
   have hm:=Nat.mul_le_mul_left m ha
   rw[mul_comm n a]
   omega
  apply le_of_mul_le_mul_right (a:=m+1) _ (by omega)
  calc
   _=(a.choose (m+1)*(m+1))*(n^m*n):=by rw[pow_succ];ac_rfl
   _=(a.choose m*n^m)*((a-m)*n):=by rw[Nat.choose_succ_right_eq];ac_rfl
   _≤(n.choose m*a^m)*((n-m)*a):=Nat.mul_le_mul ih dh
   _=(n.choose (m+1)*(m+1))*(a^m*a):=by rw[Nat.choose_succ_right_eq];ac_rfl
   _=_:=by rw[pow_succ];ac_rfl
lemma kg{α δ:Type*}(F:Fg α)(m:ℕ)(hF:F.card=2*m)
  (hm:14≤ m)(cZ:Fg α→Fg δ)(dv:δ→Fg α)
  (gB:∀d∈cZ F,Disjoint F (dv d))
  (mn:∀d∈cZ F,∃D⊆F,D.card≤7∧
    ∀R∈F.powersetCard m,D⊆R→d∈cZ R)
  (w:δ→ℝ)(hw:∀d,0≤w d):
  ((F.powersetCard m).card : ℝ) * ∑ d ∈ cZ F, w d ≤
    4^7*∑R∈F.powersetCard m,∑d∈(cZ R).filter (fun d=>Disjoint F (dv d)),w d:=by
 classical
 let H:=F.powersetCard m
 let i6 (R:Fg α) (d:δ):ℝ:=
  if d∈cZ R∧Disjoint F (dv d)then w d else 0
 have hd (d:δ) (hd:d∈cZ F):
   (H.card:ℝ)*w d≤4^7*∑R∈H,i6 R d:=by
  obtain⟨D,F9,hD,hp⟩:=mn d hd
  have hc:(H.card:ℝ)≤4^7*((H.filter (D⊆·)).card:ℝ):=by
   exact_mod_cast kE F D m hF hm F9 hD
  have dU:∑R∈H.filter (D⊆·),i6 R d=((H.filter (D⊆·)).card:ℝ)*w d:=by
   rw[←IX,←sum_const]
   apply Co rfl
   intro R hR
   obtain⟨hR,zu⟩:=rq.mp hR
   simp[i6,hp R hR zu,gB d hd]
  calc
   _≤(4^7*((H.filter (D⊆·)).card:ℝ))*w d:=H3 hc (hw d)
   _=4^7*∑R∈H.filter (D⊆·),i6 R d:=by rw[dU,mul_assoc]
   _≤_:=by
    apply AE _ (by positivity)
    exact I5 (H4 ..) fun _ _ _=>by
     dsimp[i6];split<;>simp[hw]
 rw[mul_sum]
 calc
  _≤∑d∈cZ F,4^7*∑R∈H,i6 R d:=AC hd
  _=4^7*∑R∈H,∑d∈cZ F,i6 R d:=by rw[←mul_sum,sum_comm]
  _≤_:=by
   gcongr with R hR
   rw[←sum_filter]
   apply I5
   ·intro d hd
    exact rq.mpr (rq.mp hd).2
   ·intro d _ _
    exact hw d
lemma p6{α:Type*}(P R B:Fg α)(m:ℕ)
  (hR:R⊆P)(hB:B⊆P)(hd:Disjoint R B)(hm:R.card=m):
  ((P.powersetCard (2*m)).filter (fun F => R ⊆ F ∧ Disjoint F B)).card =
    (P.card-m-B.card).choose m:=by
 have Ga:R⊆P\B:=by
  intro x hx
  exact mem_sdiff.mpr ⟨hR hx,Finset.disjoint_left.mp hd hx⟩
 have he:(P.powersetCard (2*m)).filter (fun F=>R⊆F∧Disjoint F B)=
   ((P\B).powersetCard (2*m)).filter (R⊆·):=by
  ext F
  simp only[rq,mem_powersetCard]
  constructor
  ·rintro⟨⟨hf,hc⟩,hr,hd⟩
   exact⟨⟨fun x hx=>mem_sdiff.mpr ⟨hf hx,Finset.disjoint_left.mp hd hx⟩,hc⟩,hr⟩
  ·rintro⟨⟨hf,hc⟩,hr⟩
   exact⟨⟨fun _ hx=>(mem_sdiff.mp (hf hx)).1,hc⟩,hr,
    Finset.disjoint_left.mpr (fun _ hx=>(mem_sdiff.mp (hf hx)).2)⟩
 rw[he,card_filter_powersetCard_subset _ _ _ Ga (by omega),card_sdiff_of_subset hB,hm]
 congr 1<;>omega
lemma oC (n m b k:ℕ)(hm:0< m)(zv:2*m≤n)(hb:b≤n-m):
  ((n-m-b).choose m : ℝ)*((b:ℝ)/n)^k ≤
    ((n-m).choose m:ℝ)*(k.factorial/((m:ℝ)+1)^k):=by
 have hn:0<n:=by omega
 have Bx:0<n-m:=by omega
 have hy:=oB (a:=n-m-b) (n:=n-m) (Nat.sub_le _ _) m
 have hc:(((n-m-b).choose m:ℕ):ℝ)*((n-m:ℕ):ℝ)^m≤
   (((n-m).choose m:ℕ):ℝ)*((n-m-b:ℕ):ℝ)^m:=by exact_mod_cast hy
 have zw:0<((n-m:ℕ):ℝ):=by exact_mod_cast Bx
 have iB:(0:ℝ)<n:=by exact_mod_cast hn
 have Cc:(((n-m-b:ℕ):ℝ)/((n-m:ℕ):ℝ))≤1-(b:ℝ)/n:=by
  rw[Nat.cast_sub hb,Nat.cast_sub (by omega:m≤n)]
  have zx:0<(n:ℝ)-m:=by rw[←Nat.cast_sub (by omega:m≤n)];exact zw
  field_simp[iB.ne',zx.ne']
  nlinarith[IR (GE (α:=ℝ) b) (GE (α:=ℝ) m)]
 have rP:(((n-m-b).choose m:ℕ):ℝ)≤((n-m).choose m:ℝ)*(1-(b:ℝ)/n)^m:=by
  calc
   _≤((n-m).choose m:ℝ)*(((n-m-b:ℕ):ℝ)/((n-m:ℕ):ℝ))^m:=by
    rwa[div_pow,←mul_div_assoc,le_div_iff₀ (pow_pos zw _)]
   _≤_:=by gcongr
 have nO:(b:ℝ)/n≤1:=by
  apply(div_le_one iB).mpr;exact_mod_cast(by omega:b≤n)
 calc
  _≤(((n-m).choose m:ℝ)*(1-(b:ℝ)/n)^m)*((b:ℝ)/n)^k:=
   H3 rP (by positivity)
  _=((n-m).choose m:ℝ)*(((b:ℝ)/n)^k*(1-(b:ℝ)/n)^m):=by ring
  _≤_:=AE (k4 m k (by positivity) nO) (by positivity)
lemma n7{α δ:Type*}(P:Fg α)(m k:ℕ)(hm:14≤ m)
  (hn:2*m≤P.card)(cZ:Fg α→Fg δ)(dv:δ→Fg α)
  (xb:∀d,dv d⊆P)
  (gB:∀F⊆P,∀d∈cZ F,Disjoint F (dv d))
  (mn:∀F∈P.powersetCard (2*m),∀d∈cZ F,∃D⊆F,D.card≤7∧
    ∀R∈F.powersetCard m,D⊆R→d∈cZ R):
  (∑F∈P.powersetCard (2*m),∑d∈cZ F,((dv d).card/(P.card:ℝ))^k)/
    (P.card.choose (2*m))≤
    (4^7*k.factorial/((m:ℝ)+1)^k)*
    ((∑R∈P.powersetCard m,((cZ R).card:ℝ))/P.card.choose m):=by
 let fs:=P.powersetCard (2*m)
 let rs:=P.powersetCard m
 let w (d:δ):=((dv d).card/(P.card:ℝ))^k
 let W (F R:Fg α):=∑d∈(cZ R).filter (fun d=>Disjoint F (dv d)),w d
 have By (F:Fg α) (hf:F∈fs):F⊆P∧F.card=2*m:=mem_powersetCard.mp hf
 have dh (F:Fg α) (hf:F∈fs):
   F.powersetCard m=rs.filter (·⊆F):=by
  ext R
  simp only[rs,rq,mem_powersetCard]
  exact⟨fun⟨zd,Cd⟩=>⟨⟨zd.trans (By F hf).1,Cd⟩,zd⟩,
   fun⟨⟨_,Cd⟩,zd⟩=>⟨zd,Cd⟩⟩
 have zy (F:Fg α) (hf:F∈fs):
   ((2*m).choose m : ℝ)*(∑ d ∈ cZ F,w d) ≤
     4^7*∑R∈rs,if R⊆F then W F R else 0:=by
  have H:=kg F m (By F hf).2 hm cZ dv
   (gB F (By F hf).1) (mn F hf) w (fun d=>by dsimp[w];positivity)
  rw[card_powersetCard,(By F hf).2,dh F hf,sum_filter]at H
  exact H
 have uZ (R:Fg α) (hr:R∈rs):
   ∑F∈fs,(if R⊆F then W F R else 0)≤
    ((P.card-m).choose m:ℝ)*(k.factorial/((m:ℝ)+1)^k)*(cZ R).card:=by
  obtain⟨uJ,ER⟩:=mem_powersetCard.mp hr
  have Ce (F:Fg α):(if R⊆F then W F R else 0)=
    ∑d∈cZ R,if R⊆F∧Disjoint F (dv d)then w d else 0:=by
   by_cases zd:R⊆F<;>simp[W,sum_filter,zd]
  simp_rw[Ce]
  rw[sum_comm]
  rw[←nsmul_eq_mul',←sum_const]
  apply AC
  intro d hd
  rw[←sum_filter,sum_const,IX]
  have xc:=gB R uJ d hd
  have hb:(dv d).card≤P.card-m:=by
   have hc:=CO (show dv d⊆P\R from fun x hx=>
    mem_sdiff.mpr ⟨xb d hx,Finset.disjoint_left.mp xc.symm hx⟩)
   rwa[card_sdiff_of_subset uJ,ER]at hc
  rw[show(fs.filter fun F=>R⊆F∧Disjoint F (dv d)).card=_ from
   p6 P R (dv d) m uJ (xb d) xc ER]
  exact oC _ _ _ _ (by omega) hn hb
 have wj:
   ((2*m).choose m : ℝ)*(∑ F ∈ fs, ∑ d ∈ cZ F,w d) ≤
     4^7*(((P.card-m).choose m:ℝ)*(k.factorial/((m:ℝ)+1)^k)*
      ∑R∈rs,((cZ R).card:ℝ)):=by
  rw[mul_sum]
  calc
   _≤∑F∈fs,4^7*∑R∈rs,if R⊆F then W F R else 0:=AC zy
   _=4^7*∑R∈rs,∑F∈fs,if R⊆F then W F R else 0:=by rw[←mul_sum,sum_comm]
   _≤_:=by
    apply AE _ (by positivity)
    rw[mul_sum]
    exact AC uZ
 have tw:((P.card.choose (2*m):ℕ):ℝ)*((2*m).choose m:ℝ)=
   (P.card.choose m:ℝ)*((P.card-m).choose m:ℝ):=by
  exact_mod_cast(by simpa[two_mul]using
   (Nat.choose_mul (n:=P.card) (k:=2*m) (s:=m) (by omega)))
 have rQ:(0:ℝ)<P.card.choose (2*m):=by exact_mod_cast Nat.choose_pos hn
 have Bx:(0:ℝ)<P.card.choose m:=by exact_mod_cast Nat.choose_pos (by omega:m≤P.card)
 have hp:(0:ℝ)<(P.card-m).choose m:=by exact_mod_cast Nat.choose_pos (by omega:m≤P.card-m)
 change(∑F∈fs,∑d∈cZ F,w d)/_≤_*((∑R∈rs,((cZ R).card:ℝ))/_)
 rw[←mul_div_assoc,div_le_div_iff₀ rQ Bx]
 apply le_of_mul_le_mul_right (a:=((P.card-m).choose m:ℝ)) _ hp
 calc
  _=(((2*m).choose m:ℝ)*(∑F∈fs,∑d∈cZ F,w d))*(P.card.choose (2*m):ℝ):=by
   rw[mul_assoc,←tw];ring
  _≤_:=(H3 wj rQ.le).trans_eq (by ring)
end ao
section
open Classical Filter MeasureTheory Metric Set
open scoped ENNReal Topology
lemma sI{X:Type*}[MetricSpace X][Ma X][BorelSpace X]
  [Se X]{μ:Pr X}{s:ℕ→Pr X}
  (h:Te s AB (𝓝 μ))(z:X){ε:ℝ}(he:0<ε):
  ∃r:ℝ,0<r∧r<ε∧∀ᶠ n in AB,
   (μ:Me X).real {z}-ε≤(s n:Me X).real (IU z r)∧
   (s n:Me X).real (IU z (3*r))≤(μ:Me X).real {z}+ε:=by
 let m:=(μ:Me X).real {z}
 have hm:0≤ m:=ENNReal.toReal_nonneg
 have qC:ENNReal.ofReal m=(μ:Me X) {z}:=
  ENNReal.ofReal_toReal (I2 _ _)
 have hu:(μ:Me X) {z}<ENNReal.ofReal (m+ε):=by
  rw[←qC];exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hm |>.mpr (by linarith)
 obtain⟨U,hz,hU,Cf⟩:=({z}:Set X).exists_isOpen_lt_of_lt _ hu
 obtain⟨t,ht,dh⟩:=Metric.isOpen_iff.mp hU z (hz (mem_singleton z))
 let r:=min (ε/2) (t/4)
 have hr:0<r:=lt_min (by positivity) (by positivity)
 have sJ:r<ε:=lt_of_le_of_lt (min_le_left ..) (by linarith)
 have h3:3*r<t:=by dsimp[r];linarith[min_le_right (ε/2) (t/4)]
 have wm:IU z (3*r)⊆U:=fun _ hy=>dh (mem_ball.mpr ((mem_closedBall.mp hy).trans_lt h3))
 have u0:=eventually_lt_of_limsup_lt ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h
  (isClosed_closedBall (x:=z) (ε:=3*r))).trans_lt ((measure_mono wm).trans_lt Cf))
 have j3:∀ᶠ n in AB,m-ε≤(s n:Me X).real (IU z r):=by
  by_cases xT:0< m-ε
  ·have rv:ENNReal.ofReal (m-ε)<(μ:Me X) {z}:=by
    rw[←qC];exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg xT.le |>.mpr (by linarith)
   have hl:=eventually_lt_of_lt_liminf (rv.trans_le ((measure_mono
    (singleton_subset_iff.mpr (mem_ball_self hr))).trans
    (Mu h (isOpen_ball (x:=z) (ε:=r)))))
   filter_upwards [hl]with n hn
   have h':=ENNReal.toReal_mono (I2 _ _) (hn.le.trans (measure_mono ball_subset_closedBall))
   rw[ENNReal.toReal_ofReal xT.le]at h'
   exact h'
  ·exact Eventually.of_forall fun _=>(le_of_not_gt xT).trans ENNReal.toReal_nonneg
 refine⟨r,hr,sJ,?_⟩
 filter_upwards [j3,u0]with n hn iB
 have rR:=ENNReal.toReal_mono ENNReal.ofReal_ne_top iB.le
 rw[ENNReal.toReal_ofReal (add_nonneg hm he.le)]at rR
 exact⟨hn,rR⟩
lemma kh{X:Type*}[MetricSpace X][Ma X][BorelSpace X]
  [Se X]{μ:Pr X}{s:ℕ→Pr X}
  (h:Te s AB (𝓝 μ))(z:X):
  ∃(φ:ℕ→ℕ) (r:ℕ→ℝ),StrictMono φ∧(∀n,0<r n)∧Te r AB (𝓝 0)∧
   Te (fun n=>(s (φ n):Me X).real (IU z (r n))) AB (𝓝 ((μ:Me X).real {z}))∧
   Te (fun n=>(s (φ n):Me X).real (IU z (3*r n))) AB (𝓝 ((μ:Me X).real {z})):=by
 let ε (k:ℕ):=1/((k:ℝ)+1)
 have he (k:ℕ):0<ε k:=by dsimp[ε];positivity
 choose r hr hs H using fun k=>sI h z (he k)
 choose N hN using fun k=>eventually_atTop.mp (H k)
 let φ:ℕ→ℕ:=fun n=>n+∑i∈Finset.range (n+1),N i
 have gl:StrictMono φ:=strictMono_nat_of_lt_succ fun n=>by
  dsimp[φ];rw[Finset.sum_range_succ (n:=n+1)];omega
 have hn (k:ℕ):N k≤φ k:=by
  dsimp[φ];rw[Finset.sum_range_succ];omega
 have e0:Te ε AB (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
 have lo:Te (fun k=>(μ:Me X).real {z}-ε k) AB (𝓝 ((μ:Me X).real {z})):=by
  simpa using(tendsto_const_nhds (x:=(μ:Me X).real {z})).sub e0
 have hi:Te (fun k=>(μ:Me X).real {z}+ε k) AB (𝓝 ((μ:Me X).real {z})):=by
  simpa using(tendsto_const_nhds (x:=(μ:Me X).real {z})).add e0
 have zz (k:ℕ):(s (φ k):Me X).real (IU z (r k))≤
   (s (φ k):Me X).real (IU z (3*r k)):=
  measureReal_mono (closedBall_subset_closedBall (by linarith[hr k]))
 refine⟨φ,r,gl,hr,squeeze_zero (fun k=>(hr k).le) (fun k=>(hs k).le) e0,?_,?_⟩
 ·exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi (fun k=>(hN k _ (hn k)).1)
   (fun k=>(zz k).trans (hN k _ (hn k)).2)
 ·exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
   (fun k=>(hN k _ (hn k)).1.trans (zz k)) (fun k=>(hN k _ (hn k)).2)
end
section
open Classical Finset
open scoped BigOperators Pointwise
lemma rx{a b x y:ℝ}(dE:a<b)(hx:0<x)(hy:0<y):
  a*(x+y)<a*x+b*y∧a*x+b*y<b*(x+y):=by
 constructor
 ·nlinarith[mul_pos (sub_pos.mpr dE) hy]
 ·nlinarith[mul_pos (sub_pos.mpr dE) hx]
lemma qD{a b x y u v:ℝ}(dE:a≠b)
  (gn:x+y=u+v)(a6:a*x+b*y=a*u+b*v):x=u∧y=v:=by
 have h:(a-b)*(x-u)=0:=by
  linear_combination a6-b*gn
 have e:=sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr dE))
 exact⟨e,by linarith⟩
lemma k5{k:ℕ}(fj:Fin (k+1)→ℝ)(zA:StrictMono fj)
  (B:Fin (k+1)→Fg ℝ)(U V:Fg ℝ)
  (hB:∀i,∀x∈B i,0<x∧x∈U∧fj i*x∈V):
  ∑i:Fin k,(B i.castSucc).card*(B i.succ).card≤(U+U).card*(V+V).card:=by
 let gS (i:Fin k):=B i.castSucc×ˢ B i.succ
 let F (q:Σ _:Fin k,ℝ×ℝ):ℝ×ℝ:=
  (q.2.1+q.2.2,fj q.1.castSucc*q.2.1+fj q.1.succ*q.2.2)
 have u1 (q:Σ _:Fin k,ℝ×ℝ) (hq:q∈univ.sigma gS):
   0<(F q).1∧fj q.1.castSucc*(F q).1<(F q).2∧
    (F q).2<fj q.1.succ*(F q).1:=by
  obtain⟨hx,hy⟩:=If.mp (mem_sigma.mp hq).2
  obtain⟨ES,_⟩:=hB _ _ hx
  obtain⟨hyp,_⟩:=hB _ _ hy
  exact⟨add_pos ES hyp,rx (zA q.1.castSucc_lt_succ) ES hyp⟩
 have xU (q r:Σ _:Fin k,ℝ×ℝ) (hq:q∈univ.sigma gS) (hr:r∈univ.sigma gS)
   (Gb:q.1<r.1):F q≠F r:=by
  intro e
  obtain⟨hx,_,hy⟩:=u1 q hq
  have pl:q.1.succ≤r.1.castSucc:=by exact Gb
  have hl:=H3 (zA.monotone pl) hx.le
  rw[e]at hy hl
  exact(u1 r hr).2.1.not_ge (hy.trans_le hl).le
 have xP:Set.MapsTo F (univ.sigma gS) (((U+U)×ˢ (V+V):Fg (ℝ×ℝ)):Set (ℝ×ℝ)):=by
  intro q hq
  obtain⟨hx,hy⟩:=If.mp (mem_sigma.mp hq).2
  obtain⟨_,zB,Gc⟩:=hB _ _ hx
  obtain⟨_,Gd,zC⟩:=hB _ _ hy
  exact If.mpr ⟨add_mem_add zB Gd,add_mem_add Gc zC⟩
 have n6:I0 F (univ.sigma gS):=by
  rintro⟨i,x,y⟩ hq ⟨j,u,v⟩ hr h
  have ry:i=j:=by
   rcases lt_trichotomy i j with qv | he | Cg
   ·exact False.elim (xU _ _ hq hr qv h)
   ·exact he
   ·exact False.elim (xU _ _ hr hq Cg h.symm)
  subst j
  have gn:=AP Prod.fst h
  have a6:=AP Prod.snd h
  obtain⟨rfl,rfl⟩:=qD (zA i.castSucc_lt_succ).ne gn a6
  rfl
 simpa only[card_sigma,gS,card_product]using card_le_card_of_injOn F xP n6
lemma mo{k t:ℕ}(fj:Fin (k+1)→ℝ)(zA:StrictMono fj)
  (B:Fin (k+1)→Fg ℝ)(U V:Fg ℝ)
  (hB:∀i,∀x∈B i,0<x∧x∈U∧fj i*x∈V)
  (ht:∀i,t≤(B i).card):
  k*t^2≤(U+U).card*(V+V).card:=by
 calc
  _=∑_i:Fin k,t*t:=by simp[sq]
  _≤∑i:Fin k,(B i.castSucc).card*(B i.succ).card:=
   AC fun i _=>Nat.mul_le_mul (ht _) (ht _)
  _≤_:=k5 fj zA B U V hB
lemma gW(fG U V:Fg ℝ)(t:ℕ)(xV:ℝ→Fg ℝ)
  (hr:∀s∈fG,∀x∈xV s,0<x∧x∈U∧s*x∈V)
  (ht:∀s∈fG,t≤(xV s).card):
  fG.card*t^2≤t^2+(U+U).card*(V+V).card:=by
 cases h:fG.card with
 | zero=>simp
 | succ k=>
  let f:=fG.orderEmbOfFin h
  have H:=mo f f.strictMono (fun i=>xV (f i)) U V
   (fun i=>hr _ (fG.orderEmbOfFin_mem h i))
   (fun i=>ht _ (fG.orderEmbOfFin_mem h i))
  rw[Nat.succ_mul]
  omega
lemma i7(fG U V:Fg ℝ)(t:ℕ)
  (qE:∀s∈fG,2*t+1≤(U.filter (fun x=>s*x∈V)).card):
  fG.card*t^2≤2*t^2+2*(U+U).card*(V+V).card:=by
 let R:=fun(s:ℝ)=>U.filter (fun x=>s*x∈V)
 let gk:=fun s=>(R s).filter (fun x=>0<x)
 let neg:=fun s=>(R s).filter (fun x=>x<0)
 let S:=fG.filter (fun s=>t≤(gk s).card)
 have u2 (s:ℝ) (_:s∈S) (x:ℝ) (hx:x∈gk s):
   0<x∧x∈U∧s*x∈V:=by
  simpa only[gk,R,rq,and_assoc,and_left_comm,and_comm]using hx
 have hp:=gW S U V t gk u2 (fun _ hs=>(rq.mp hs).2)
 have u3 (s:ℝ) (hs:s∈fG\S):t≤(neg s).card:=by
  obtain⟨hs,hn⟩:=mem_sdiff.mp hs
  have dq:(gk s).card<t:=lt_of_not_ge (fun h=>hn (rq.mpr ⟨hs,h⟩))
  have kF:R s⊆(gk s∪neg s)∪{0}:=by
   intro x hx
   rcases lt_trichotomy 0 x with sG | h | sG
   ·exact mem_union_left _ (mem_union_left _ (rq.mpr ⟨hx,sG⟩))
   ·exact mem_union_right _ (mem_singleton.mpr h.symm)
   ·exact mem_union_left _ (mem_union_right _ (rq.mpr ⟨hx,sG⟩))
  have hc:=(CO kF).trans (card_union_le _ _)
  rw[card_singleton]at hc
  have Ch:=card_union_le (gk s) (neg s)
  have qF:2*t+1≤(R s).card:=qE s hs
  omega
 let po:=fun s=>-(neg s)
 have hn:=gW (fG\S) (-U) (-V) t po (by
  intro s _ x hx
  have sG:-x∈neg s:=by simpa[po]using hx
  obtain⟨⟨hU,hV⟩,ET⟩:=(show(-x∈U∧s*(-x)∈V)∧-x<0 by
   simpa[neg,R]using sG)
  exact⟨by linarith,by simpa using hU,by simpa using hV⟩) (by
   intro s hs
   simpa[po]using u3 s hs)
 have dU (A:Fg ℝ):-A+-A=-(A+A):=by rw[neg_add_rev]
 simp only[dU,card_neg]at hn
 have k6:(fG\S).card+S.card=fG.card:=card_sdiff_add_card_eq_card (H4 ..)
 rw[←k6,add_mul,mul_assoc 2]
 omega
lemma k7{ι:Type*}(J:Fg ι)(U V:Fg ℝ)
  (a b o:ι→ℝ)(t:ℕ)(hb:∀j∈J,b j≠0)
  (um:∀j∈J,2*t+1≤((U.image (fun x=>o j+a j*x))∩
    (V.image (fun y=>o j+b j*y))).card):
  (J.image (fun j=>a j/b j)).card*t^2≤2*t^2+2*(U+U).card*(V+V).card:=by
 apply i7
 intro s hs
 obtain⟨j,hj,rfl⟩:=mem_image.mp hs
 refine(um j hj).trans ?_
 let T:=U.filter (fun x=>a j/b j*x∈V)
 have kF:(U.image (fun x=>o j+a j*x))∩(V.image (fun y=>o j+b j*y))⊆
   T.image (fun x=>o j+a j*x):=by
  intro z hz
  obtain⟨hx,hy⟩:=mem_inter.mp hz
  obtain⟨x,hx,e⟩:=mem_image.mp hx
  obtain⟨y,hy,d⟩:=mem_image.mp hy
  have rZ:a j/b j*x=y:=by
   field_simp[hb j hj]
   linarith
  exact mem_image.mpr ⟨x,rq.mpr ⟨hx,rZ▸hy⟩,e⟩
 exact(CO kF).trans card_image_le
lemma gC{u v w x:ℝ×ℝ}
  (wq:u.1*v.2-u.2*v.1≠0)
  (Ci:v.1*w.1+v.2*w.2≠0)(Cj:v.1*x.1+v.2*x.2≠0)
  (zD:(u.1*w.1+u.2*w.2)/(v.1*w.1+v.2*w.2)=
    (u.1*x.1+u.2*x.2)/(v.1*x.1+v.2*x.2)):
  w.1*x.2-w.2*x.1=0:=by
 have e:=(div_eq_div_iff Ci Cj).mp zD
 have h:(u.1*v.2-u.2*v.1)*(w.1*x.2-w.2*x.1)=0:=by
  linear_combination e
 exact(mul_eq_zero.mp h).resolve_left wq
end
section
open Classical Finset
open scoped Pointwise
lemma mq{ι:Type*}(J:Fg ι)(U V:Fg ℝ)
  (E H:ι→Fg ℝ)(a b o:ι→ℝ)(t:ℕ)
  (hE:∀j∈J,E j⊆U)(hH:∀j∈J,H j⊆V)(hb:∀j∈J,b j≠0)
  (um:∀j∈J,2*t+1≤(((E j).image (fun x=>o j+a j*x))∩
    ((H j).image (fun x=>o j+b j*x))).card)
  (kG:∀j∈J,∀k∈J,a j/b j=a k/b k→∀x∈E j,x∈E k→j=k):
  J.card*(2*t+1)*t^2≤U.card*(2*t^2+2*(U+U).card*(V+V).card):=by
 let tA:=fun j=>a j/b j
 let D:=J.image tA
 have u4:=k7 J U V a b o t hb (fun j hj=>
  (um j hj).trans (CO (inter_subset_inter (image_subset_image (hE j hj))
    (image_subset_image (hH j hj)))))
 change D.card*t^2≤_ at u4
 have pe (j) (hj:j∈J):2*t+1≤(E j).card:=(um j hj).trans
  ((CO inter_subset_left).trans card_image_le)
 let f:(Σ _:ι,ℝ)→ℝ×ℝ:=fun q=>(tA q.1,q.2)
 have map:Set.MapsTo f (J.sigma E) ((D×ˢ U:Fg (ℝ×ℝ)):Set (ℝ×ℝ)):=by
  intro q hq
  obtain⟨hj,hx⟩:=mem_sigma.mp hq
  change(tA q.1,q.2)∈D×ˢ U
  exact If.mpr ⟨mem_image_of_mem _ hj,hE q.1 hj hx⟩
 have inj:I0 f (J.sigma E):=by
  rintro⟨j,x⟩ hx ⟨k,y⟩ hy eq
  obtain⟨hj,hx⟩:=mem_sigma.mp hx
  obtain⟨hk,hy⟩:=mem_sigma.mp hy
  obtain⟨hd,rfl⟩:=Prod.mk.inj eq
  obtain rfl:=kG j hj k hk hd x hx hy
  rfl
 have j2:=card_le_card_of_injOn f map inj
 rw[card_product,card_sigma]at j2
 have low:J.card*(2*t+1)≤∑j∈J,(E j).card:=by simpa using AC pe
 calc
  _≤D.card*U.card*t^2:=Nat.mul_le_mul_right _ (low.trans j2)
  _=U.card*(D.card*t^2):=by ring
  _≤_:=Nat.mul_le_mul_left _ u4
def c6(A:Fg ℝ)(v:ℝ):=A.image (fun x=>-v+1*x)
lemma j4(E:Fg ℝ)(v a o:ℝ):
  (c6 E v).image (fun x=>(o+a*v)+a*x)=E.image (fun x=>o+a*x):=by
 rw[c6,image_image]
 apply image_congr
 intro x _
 dsimp
 ring
set_option maxHeartbeats 800000 in
lemma gD{ι κ:Type*}{I:Fg ι}{J:Fg κ}
  (hi:I.Nonempty)(hj:J.Nonempty)(W:ι→Fg ℝ)(E:ι→κ→Fg ℝ)
  (S:κ→Fg ℝ)(a o:ι→κ→ℝ)(F:Fg (ι×ι)){T k:ℝ}
  (hT:0<T)(hk:1≤k)(hS:∀j∈J,((S j).card:ℝ)≤T)
  (sub:∀i∈I,∀j∈J,E i j⊆W i)
  (wu:∀i∈I,∀j∈J,∀x∈E i j,o i j+a i j*x∈S j)
  (tV:∀i∈I,∀j∈J,(E i j).Nonempty→a i j≠0)
  (es:T*I.card*J.card≤k*∑i∈I,∑j∈J,((E i j).card:ℝ))
  (w9:4*k^2*F.card≤(I.card:ℝ)^2)
  (mr:∀u∈I×ˢ I,u∉F→∃v w:ℝ,∀j∈J,
    o u.1 j+a u.1 j*v=o u.2 j+a u.2 j*w)
  (kG:∀u∈I×ˢ I,u∉F→∀j∈J,∀h∈J,
    a u.2 j≠0→a u.2 h≠0→a u.1 j/a u.2 j=a u.1 h/a u.2 h→∀x∈E u.1 j,x∈E u.1 h→j=h)
  {A D:ℝ}{t:ℕ}(hW:∀i∈I,((W i).card:ℝ)≤A)
  (hD:∀i∈I,((W i+W i).card:ℝ)≤D)
  (ht:4*k^2*(2*t+1)≤T):
  (J.card:ℝ)*(2*t+1)*(t:ℝ)^2≤4*k^2*A*(2*(t:ℝ)^2+2*(D:ℝ)^2):=by
 let X:=fun i j=>(E i j).image (fun x=>o i j+a i j*x)
 have hx (i) (h:i∈I) (j) (h':j∈J):(X i j).card=(E i j).card:=by
  rcases (E i j).eq_empty_or_nonempty with he | he
  ·simp[X,he]
  ·exact card_image_of_injective _ (fun _ _ eq=>(mul_right_inj' (tV i h j h' he)).mp (add_left_cancel eq))
 have hd:T*I.card*J.card≤k*∑i∈I,∑j∈J,((X i j).card:ℝ):=by
  convert es using 1
  congr 1
  exact Co rfl fun i h=>Co rfl fun j qu=>AP Nat.cast (hx i h j qu)
 have hX (i) (h:i∈I) (j) (h':j∈J):X i j⊆S j:=by
  rintro b hb
  obtain⟨x,sG,rfl⟩:=mem_image.mp hb
  exact wu i h j h' x sG
 obtain⟨u,hu,hF,zE⟩:=f2 hi hj S X hX hT hk hS hd F w9
 let G:=J.filter (fun j=>T≤4*k^2*((X u.1 j∩X u.2 j).card:ℝ))
 have hG:(J.card:ℝ)≤4*k^2*G.card:=zE
 have hh (j) (h:j∈G):2*t+1≤(X u.1 j∩X u.2 j).card:=by
  have c1:0<4*k^2:=by positivity
  exact_mod_cast(mul_le_mul_iff_right₀ c1).mp (ht.trans (rq.mp h).2)
 obtain⟨v,w,Ge⟩:=mr u hu hF
 obtain⟨sK,u5⟩:=If.mp hu
 let O:=fun j=>o u.1 j+a u.1 j*v
 let U:=c6 (W u.1) v
 let V:=c6 (W u.2) w
 let rz:=fun j=>c6 (E u.1 j) v
 let rA:=fun j=>c6 (E u.2 j) w
 have a6 (j) (h:j∈G):rz j⊆U:=image_subset_image (sub _ sK _ (rq.mp h).1)
 have bt (j) (h:j∈G):rA j⊆V:=image_subset_image (sub _ u5 _ (rq.mp h).1)
 have uk (j) (h:j∈G):a u.2 j≠0:=by
  apply tV _ u5 _ (rq.mp h).1
  have hp:(X u.1 j∩X u.2 j).Nonempty:=card_pos.mp (by have:=hh j h;omega)
  exact image_nonempty.mp (hp.mono inter_subset_right:(X u.2 j).Nonempty)
 have hf (j) (h:j∈G):
   2*t+1 ≤ ((rz j).image (fun x => O j+a u.1 j*x) ∩
             (rA j).image (fun y=>O j+a u.2 j*y)).card:=by
  change 2*t+1≤((c6 _ v).image (fun x=>(o u.1 j+a u.1 j*v)+a u.1 j*x)∩_).card
  rw[j4]
  change 2*t+1≤(X u.1 j∩(c6 _ w).image (fun y=>(o u.1 j+a u.1 j*v)+a u.2 j*y)).card
  rw[Ge j (rq.mp h).1,j4]
  exact hh j h
 have wv (j) (qu:j∈G) (h) (h':h∈G) (e:a u.1 j/a u.2 j=a u.1 h/a u.2 h)
   (x) (zF:x∈rz j) (Gf:x∈rz h):j=h:=by
  obtain⟨z,hz,ez⟩:=mem_image.mp zF
  obtain⟨y,hy,ey⟩:=mem_image.mp Gf
  have eq:z=y:=by linarith only[ez,ey]
  subst y
  exact kG u hu hF j (rq.mp qu).1 h (rq.mp h').1 (uk j qu) (uk h h') e z hz hy
 have j2:=mq G U V rz rA (a u.1) (a u.2) O t a6 bt uk hf wv
 have Gg:(U+U).card=(W u.1+W u.1).card:=du (W u.1) one_ne_zero (-v)
 have Gh:(V+V).card=(W u.2+W u.2).card:=du (W u.2) one_ne_zero (-w)
 rw[Gg,Gh]at j2
 have hU:(U.card:ℝ)≤A:=(Nat.cast_le.mpr (card_image_le:U.card≤(W u.1).card)).trans (hW _ sK)
 have ro:(G.card:ℝ)*(2*t+1)*(t:ℝ)^2≤U.card*(2*(t:ℝ)^2+2*(W u.1+W u.1).card*(W u.2+W u.2).card):=by exact_mod_cast j2
 have iB:(G.card:ℝ)*(2*t+1)*(t:ℝ)^2≤A*(2*(t:ℝ)^2+2*D^2):=by
  apply ro.trans
  have a6:=hD _ sK
  have bt:=hD _ u5
  have prod:=mul_le_mul a6 bt (GE _) ((GE _).trans a6)
  rw[sq D,mul_assoc 2]
  exact mul_le_mul hU (add_le_add_right (AE prod zero_le_two) _)
   (add_nonneg (by positivity) (IR zero_le_two (IR (GE _) (GE _))))
   ((GE _).trans hU)
 have hq:=H3 hG (show(0:ℝ)≤(2*t+1)*(t:ℝ)^2 by positivity)
 nlinarith only[hq,AE iB (show 0≤4*k^2 by positivity)]
def aK(k:ℝ):=256*k^4
def cK(k:ℝ):=(16*(2*k)^2*(64*(2*k)^2)^2*(4*k)^2)^2
lemma rB{N k p q H Z:ℝ}(hN:0<N)(hk:0<k)
  (hf:N*p*q≤2*k*H)
  (hs:N/(4*k)*H≤p*(N/(4*k)*(q*(N/(4*k))))+8*k*N*Z):
  2*k*N*p*q≤256*k^4*Z:=by
 have nn:(4*k)^2*(N/(4*k)*H)≤(4*k)^2*(p*(N/(4*k)*(q*(N/(4*k))))+8*k*N*Z):=
  AE hs (sq_nonneg _)
 have hh:4*k*N*H≤p*q*N^2+128*k^3*N*Z:=by
  convert nn using 1<;>field_simp;ring
 apply(mul_le_mul_iff_left₀ hN).mp
 nlinarith only[AE hf (show 0≤4*k*N by positivity),
  AE hh (show 0≤2*k by positivity)]
set_option maxHeartbeats 1200000 in
lemma gE{ι κ:Type*}(I:Fg ι)(J:Fg κ)
  (hi:I.Nonempty)(hj:J.Nonempty)(A:ι→Fg ℝ)(B:κ→Fg ℝ)
  (a o:ι→κ→ℝ)(F:Fg (ι×ι)){N k:ℝ}
  (hN:0<N)(hk:1≤k)(hA:∀i∈I,((A i).card:ℝ)≤N)
  (hB:∀j∈J,((B j).card:ℝ)≤N)(bO:∀j∈J,(B j).Nonempty)
  (es:N^2*I.card*J.card≤k*dg I J A B a o)
  (w9:4*(aK k)^2*F.card≤(I.card:ℝ)^2)
  (mr:∀u∈I×ˢ I,u∉F→∃v w:ℝ,∀j∈J,
    o u.1 j+a u.1 j*v=o u.2 j+a u.2 j*w)
  (kG:∀u∈I×ˢ I,u∉F→∀j∈J,∀h∈J,
    a u.2 j≠0→a u.2 h≠0→a u.1 j/a u.2 j=a u.1 h/a u.2 h→
    ∀x∈A u.1,(ay (B j) (o u.1 j+a u.1 j*x)).Nonempty→
     (ay (B h) (o u.1 h+a u.1 h*x)).Nonempty→j=h)
  {t:ℕ}(ht:4*(aK k)^2*(2*t+1)≤2*k*N):
  (J.card:ℝ)*(2*t+1)*(t:ℝ)^2≤
    4*(aK k)^2*N*(2*(t:ℝ)^2+2*(cK k*N)^2):=by
 let S:=fun j=>dV (B j) N k
 let E:=fun i j=>eQ (A i) (B j) (a i j) (o i j) N k
 let cy:=fun i (R:Fg ℝ)=>∑j∈J,((R∩E i j).card:ℝ)
 let d:=N/(4*k)
 have hp:0<k:=by linarith
 have hd:0<d:=div_pos hN (by positivity)
 have Gi:4*k*d=N:=by dsimp[d];field_simp
 have qF:N*I.card*J.card≤2*k*∑i∈I,cy i (A i):=by
  have h:=jG I J A B a o hN hp hA hB es
  have he i j:A i∩E i j=E i j:=inter_eq_right.mpr (H4 ..)
  simpa only[cy,he,E]using h
 have Ck (i:ι):∃W⊆A i,((W+W).card:ℝ)≤cK k*W.card∧
   d*cy i (A i)≤d*(J.card*d)+8*k*(A i).card*cy i W:=by
  apply(gV (A i) J (E i) B (a i) (o i) hd (show 1≤2*k by linarith)
   (show 0≤4*k by linarith) (fun j _ h=> ?_) bO (fun j qu=> ?_)
   (fun j _ x hx=> ?_)).imp
  ·rintro W ⟨hs,hg,he⟩
   exact⟨hs,hg,by dsimp[cy];linarith only[he]⟩
  ·obtain⟨x,hx⟩:=h
   exact(rq.mp hx).2.1
  ·simpa only[Gi]using hB j qu
  ·have qE:=(rq.mp (rq.mp hx).2.2).2
   have dh:ay (B j) (o i j+a i j*x)⊆
     (B j).filter (fun b=>2*(o i j+a i j*x)-b∈B j):=
    fun b hb=>rq.mpr ⟨(rq.mp hb).1,(rq.mp hb).2.1⟩
   exact(hB j ‹j∈J›).trans (qE.trans (AE
    (Nat.cast_le.mpr (CO dh)) (by positivity)))
 choose W hW hD pj using Ck
 let Z:=fun i j=>W i∩E i j
 have dU:d*∑i∈I,cy i (A i)≤I.card*(d*(J.card*d))+(8*k*N)*∑i∈I,cy i (W i):=by
  have pa i (h:i∈I):d*cy i (A i)≤d*(J.card*d)+(8*k*N)*cy i (W i):=by
   apply(pj i).trans
   have hs:0≤cy i (W i):=sum_nonneg fun _ _=>GE _
   exact add_le_add_right (H3
    (AE (hA i h) (by positivity)) hs) _
  have h:=AC pa
  rw[←mul_sum,IW,sum_const,IX,←mul_sum]at h
  exact h
 have u6:2*k*N*I.card*J.card≤aK k*∑i∈I,∑j∈J,((Z i j).card:ℝ):=by
  change 2*k*N*I.card*J.card≤256*k^4*∑i∈I,cy i (W i)
  exact rB hN hp qF dU
 have proj (i) (_:i∈I) (j) (_:j∈J) (x) (hx:x∈Z i j):
   o i j+a i j*x∈S j:=(rq.mp (mem_inter.mp hx).2).2.2
 have nz (i) (_:i∈I) (j) (_:j∈J) (h:(Z i j).Nonempty):a i j≠0:=by
  obtain⟨x,hx⟩:=h
  exact(rq.mp (mem_inter.mp hx).2).2.1
 have tW (i j x) (hx:x∈E i j):(ay (B j) (o i j+a i j*x)).Nonempty:=by
  have h:=(rq.mp (rq.mp hx).2.2).2
  apply card_pos.mp
  by_contra! hn
  have he:=Nat.eq_zero_of_le_zero hn
  rw[he,Nat.cast_zero,mul_zero]at h
  linarith
 exact gD hi hj W Z S a o F (by positivity)
  (show 1≤aK k by dsimp[aK];nlinarith[one_le_pow₀ hk (n:=4)])
  (fun j qu=>k1 hN hp.le (B j) (hB j qu))
  (fun _ _ _ _=>inter_subset_left) proj nz u6 w9 mr
  (fun u hu hf j qu h hh Cl Cm eq x hx hy=>kG u hu hf j qu h hh
    Cl Cm eq x (hW _ (mem_inter.mp hx).1)
     (tW _ _ _ (mem_inter.mp hx).2) (tW _ _ _ (mem_inter.mp hy).2))
  (fun i h=>(Nat.cast_le.mpr (CO (hW i))).trans (hA i h))
  (fun i h=>(hD i).trans (AE
    ((Nat.cast_le.mpr (CO (hW i))).trans (hA i h)) (by dsimp[cK];positivity)))
  ht
end
section
lemma f3{q k K C N:ℝ}(hq:0≤q)
  (hk:1≤k)(hK:1≤K)(hs:16*K^2≤N)
  (all:∀t:ℕ,4*K^2*(2*t+1)≤2*k*N→
    q*(2*t+1)*(t:ℝ)^2≤4*K^2*N*(2*(t:ℝ)^2+2*(C*N)^2)):
  q≤8*K^2*(1+C^2)*(16*K^2)^3:=by
 have Gj:1≤K^2:=one_le_pow₀ hK
 have hN:0<N:=by linarith
 have hd:0<8*K^2:=by positivity
 let t:=⌊N/(8*K^2)⌋₊
 have floor_le:(t:ℝ)≤N/(8*K^2):=Nat.floor_le (by positivity)
 have xW:N/(8*K^2)<(t:ℝ)+1:=Nat.lt_floor_add_one _
 have zG:=(div_lt_iff₀ hd).mp xW
 have u7:=(le_div_iff₀ hd).mp floor_le
 have mv:N≤16*K^2*(t:ℝ):=by nlinarith only[hs,zG]
 have hr:4*K^2*(2*(t:ℝ)+1)≤2*k*N:=by
  nlinarith only[u7,hs,H3 hk hN.le]
 have ht:(t:ℝ)≤N:=by nlinarith only[u7,H3 Gj (GE t)]
 have c1:0<(t:ℝ):=by
  by_contra! hz
  nlinarith only[mv,hN,mul_nonpos_of_nonneg_of_nonpos (show 0≤16*K^2 by positivity) hz]
 have h:=all t hr
 have EU:=pow_le_pow_left₀ hN.le mv 3
 have hts:=pow_le_pow_left₀ (GE t) ht 2
 apply(mul_le_mul_iff_left₀ (pow_pos c1 3)).mp
 calc
  q*(t:ℝ)^3≤q*(2*t+1)*(t:ℝ)^2:=by nlinarith only[IR hq (sq_nonneg (t:ℝ)),IR hq (pow_nonneg c1.le 3)]
  _≤4*K^2*N*(2*(t:ℝ)^2+2*(C*N)^2):=h
  _≤4*K^2*N*(2*N^2+2*(C*N)^2):=by gcongr
  _=8*K^2*(1+C^2)*N^3:=by ring
  _≤8*K^2*(1+C^2)*(16*K^2*(t:ℝ))^3:=by gcongr
  _=(8*K^2*(1+C^2)*(16*K^2)^3)*(t:ℝ)^3:=by ring
end
section
open Classical Finset
def cu{E:Type*}[PseudoMetricSpace E](a:E)(R τ:ℝ)(ψ:ℝ→ℝ)
  (x y:E):ℝ:=
 Real.exp (-(Do x a/R))*ψ (Do x y/(τ*R))
lemma i8{E:Type*}[PseudoMetricSpace E]{a x y:E}
  {R τ:ℝ}(hR:0<R)(v5:0<τ){ψ:ℝ→ℝ}(uK:∀t,0≤ψ t)
  (rO:∀t,1≤t→ψ t=0):
  cu a R τ ψ x y≤Real.exp τ*cu a R τ ψ y x:=by
 unfold cu
 rw[dist_comm y x]
 by_cases zH:Do x y<τ*R
 ·have dh:Do y a/R-Do x a/R≤τ:=by
   rw[←sub_div,div_le_iff₀ hR]
   linarith[dist_triangle_left y a x]
  rw[←mul_assoc,←Real.exp_add]
  exact H3 (Real.exp_le_exp.mpr (by linarith)) (uK _)
 ·rw[rO _ (by rw[le_div_iff₀ (mul_pos v5 hR)];simpa using le_of_not_gt zH)]
  simp
lemma mw{E:Type*}[PseudoMetricSpace E]{a x y z:E}
  {R τ:ℝ}{ψ:ℝ→ℝ}(h:Do x y=Do x z):
  cu a R τ ψ x y=cu a R τ ψ x z:=by simp[cu,h]
section
variable{ι:Type*}(P:Fg ι)
def aq(f:ι→ι→ℝ):ℝ:=∑x∈P,∑y∈P,f x y
def aH(e:ι→ι→Prop)(f:ι→ι→ℝ)(x y:ι):ℝ:=
 if e x y then f x y else 0
lemma kH{f g:ι→ι→ℝ}(h:∀x∈P,∀y∈P,f x y≤g x y):
  aq P f≤aq P g:=
 AC fun x hx=>AC fun y hy=>h x hx y hy
lemma qG(f g:ι→ι→ℝ):
  aq P (fun x y=>f x y+g x y)=aq P f+aq P g:=by
 simp[aq,IW]
lemma u8(c:ℝ)(f:ι→ι→ℝ):
  aq P (fun x y=>c*f x y)=c*aq P f:=by
 simp[aq,mul_sum]
lemma uo(f:ι→ι→ℝ):
  aq P (fun x y=>f y x)=aq P f:=sum_comm
lemma qH{w:ι→ι→ℝ}{L:ℝ}(hw:∀x∈P,∀y∈P,w x y≤L*w y x)
  (e:ι→ι→Prop):
  aq P (aH e w)≤L*aq P (aH (fun x y=>e y x) w):=by
 rw[←uo P (aH (fun x y=>e y x) w),←u8]
 exact kH P fun x hx y hy=>by
  by_cases h:e x y<;>simp[aH,h,hw x hx y hy]
lemma rC{w g:ι→ι→ℝ}(Bz:∀x∈P,∀y∈P,g x y≤w x y)
  (e:ι→ι→Prop):
  aq P (aH e w)≤
   aq P (aH e g)+aq P (fun x y=>w x y-g x y):=by
 rw[←qG]
 exact kH P fun x hx y hy=>by
  by_cases h:e x y<;>simp[aH,h,Bz x hx y hy]
lemma ki{w g m:ι→ι→ℝ}{e:ℝ}{J:Set ι}
  (size:ι→ℕ)(A:ℕ)(hA:1≤A)
  (hm:∀x∈P,∀y∈P,0≤ m x y)
  (EV:∀x∈P,∀y∈P,m x y≤g x y)
  (Bz:∀x∈P,∀y∈P,g x y≤w x y)
  (rO:∀x∈P,∀y∈P,y∉J→m x y=0)
  (nP:∀x∈P,∀y∈P,w x y≤(51/50:ℝ)*w y x)
  (mx:100*e≤aq P g)
  (u9:100*aq P (fun x y=>w x y-g x y)≤aq P g)
  (oD:2*(aq P g-e)≤3*aq P m)
  (va:2*(aq P (aH (fun x _=>x∈J) g)-e)≤
    3*aq P (aH (fun x _=>x∈J) m)):
  aq P g≤20*aq P
   (aH (fun x y=>x∈J∧size y≤A*size x) m):=by
 let lP:=fun x y=>x∈J∧y∈J∧A*size x<size y
 let BA:=fun x y=>lP y x
 have Cn x hx y hy:m x y≤w x y:=(EV x hx y hy).trans (Bz x hx y hy)
 have hw x hx y hy:0≤w x y:=(hm x hx y hy).trans (Cn x hx y hy)
 have hr:=rC P Bz (fun x _=>x∈J)
 have wx:=qH P nP (fun _ y=>y∈J)
 have Gk:aq P m≤aq P (aH (fun _ y=>y∈J) w):=by
  apply kH
  intro x hx y hy
  by_cases h:y∈J
  ·simpa[aH,h]using Cn x hx y hy
  ·simp[aH,h,rO x hx y hy h]
 have Cp:aq P (aH lP w)≤(51/50:ℝ)*aq P (aH BA w):=
  qH P nP lP
 have k6:aq P (aH lP w)+aq P (aH BA w)≤
   aq P (aH (fun x _=>x∈J) w):=by
  rw[←qG]
  apply kH
  intro x hx y hy
  have hax:size x≤A*size x:=Nat.le_mul_of_pos_left _ hA
  have hay:size y≤A*size y:=Nat.le_mul_of_pos_left _ hA
  by_cases hl:lP x y
  ·have v7:x∈J:=hl.1
   have rZ:=hl.2.2
   have hn:¬BA x y:=fun h=>by
    have hyx:=h.2.2
    omega
   simp[aH,hl,hn,v7]
  ·by_cases ht:BA x y
   ·have v7:x∈J:=ht.2.1
    simp[aH,hl,ht,v7]
   ·by_cases v7:x∈J<;>simp[aH,hl,ht,v7,hw x hx y hy]
 have ik:aq P (aH (fun x _=>x∈J) m)≤
   aq P (aH (fun x y=>x∈J∧size y≤A*size x) m)+
   aq P (aH lP w):=by
  rw[←qG]
  apply kH
  intro x hx y hy
  by_cases v7:x∈J
  ·by_cases pl:size y≤A*size x
   ·simp[lP,aH,v7,pl,not_lt_of_ge pl]
   ·by_cases Cq:y∈J
    ·simpa[lP,aH,v7,pl,Cq,lt_of_not_ge pl]using Cn x hx y hy
    ·simp[lP,aH,v7,pl,Cq,rO x hx y hy Cq]
  ·simp[lP,aH,v7]
 have hg:0≤aq P g:=
  sum_nonneg fun x hx=>sum_nonneg fun y hy=>(hm x hx y hy).trans (EV x hx y hy)
 linarith only[hg,hr,wx,Gk,Cp,k6,ik,mx,u9,oD,va]
end
end
namespace ao
open Finset
lemma my{ι:Type*}(S:Fg ι)(a b:ι→ℝ)
  (ha:∀i∈S,0≤a i)(hb:∀i∈S,0≤b i):
  ∑i∈S,(a i)^(2/3:ℝ)*(b i)^(4/3:ℝ)≤
   (∑i∈S,a i)^(2/3:ℝ)*(∑i∈S,(b i)^4)^(1/3:ℝ):=by
 have Gl:(3/2:ℝ).HolderConjugate 3:=Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
 have h:=Real.inner_le_Lp_mul_Lq_of_nonneg S (f:=fun i=>(a i)^(2/3:ℝ))
  (g:=fun i=>(b i)^(4/3:ℝ)) Gl
  (fun i hi=>Real.rpow_nonneg (ha i hi) _) (fun i hi=>Real.rpow_nonneg (hb i hi) _)
 have a6 (i) (hi:i∈S):((a i)^(2/3:ℝ))^(3/2:ℝ)=a i:=by
  rw[←Real.rpow_mul (ha i hi)];norm_num
 have bt (i) (hi:i∈S):((b i)^(4/3:ℝ))^(3:ℝ)=(b i)^4:=by
  rw[←Real.rpow_mul (hb i hi)];norm_num
 simpa only[Co rfl a6,Co rfl bt,show 1/(3/2:ℝ)=2/3 by norm_num]using h
lemma oE{ι:Type*}(S:Fg ι)(hn:S.Nonempty)(f:ι→ℝ)
  (hf:∀i∈S,0≤f i):
  (∑i∈S,(f i)^(1/3:ℝ))/S.card≤((∑i∈S,f i)/S.card)^(1/3:ℝ):=by
 have hc:(0:ℝ)<S.card:=by exact_mod_cast card_pos.mpr hn
 have h:=(Real.concaveOn_rpow (p:=(1/3:ℝ)) (by norm_num) (by norm_num)).le_map_sum
  (t:=S) (w:=fun _=>((S.card:ℝ))⁻¹) (p:=f)
  (fun _ _=>inv_nonneg.mpr hc.le) (by simp[hc.ne']) hf
 simpa only[smul_eq_mul,←mul_sum,div_eq_inv_mul]using h
lemma kj{C a:ℝ}(hC:1≤C)(ha:0≤a)
  (H:1/8≤C*(a^(1/3:ℝ)+a)):(1/(16*C))^3≤a:=by
 have c1:0<C:=by linarith
 have hr:0<1/(16*C):=by positivity
 have sJ:1/(16*C)≤1:=(div_le_one (by positivity)).mpr (by linarith)
 by_contra! h
 have hc:a^(1/3:ℝ)<1/(16*C):=by
  have hh:=Real.rpow_lt_rpow ha h (by norm_num:(0:ℝ)<1/3)
  simpa only[←Real.rpow_natCast_mul hr.le,Nat.cast_ofNat,
   show(3:ℝ)*(1/3)=1 by norm_num,Real.rpow_one]using hh
 have hl:(1/(16*C))^3≤1/(16*C):=by
  calc
   _=(1/(16*C))^2*(1/(16*C)):=by ring
   _≤1*(1/(16*C)):=H3
    ((pow_le_pow_left₀ hr.le sJ 2).trans_eq (by norm_num)) hr.le
   _=_:=one_mul _
 have xX:=(h.trans_le hl)
 have a6:=(lt_div_iff₀ (by positivity:0<16*C)).mp hc
 have bt:=(lt_div_iff₀ (by positivity:0<16*C)).mp xX
 nlinarith
end ao
namespace ao
open Filter MeasureTheory Set
open scoped ENNReal
def av(a p:ℝ):Me ℝ:=
 ENNReal.ofReal (1/p)•volume.restrict (Icc a (a+p))
lemma kI(a:ℝ){p u:ℝ}(hp:0<p)(hu:u∈Icc a (a+p)):
  (av a p).real (Iic u)=(u-a)/p∧
  (av a p).real (Iio u)=(u-a)/p:=by
 have hc:Iic u∩Icc a (a+p)=Icc a u:=by ext x;simp;grind
 have ho:Iio u∩Icc a (a+p)=Ico a u:=by ext x;simp;grind
 simp only[av,measureReal_ennreal_smul_apply,
  ENNReal.toReal_ofReal (by positivity:0≤1/p),measureReal_restrict_apply measurableSet_Iic,
  measureReal_restrict_apply measurableSet_Iio,hc,ho,Real.volume_real_Icc_of_le hu.1]
 have H:volume.real (Ico a u)=u-a:=by
  simp[measureReal_def,Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr hu.1)]
 rw[H]
 constructor<;>ring
lemma p7(a p:ℝ):Icc a (a+p)∈ae (av a p):=by
 rw[mem_ae_iff,av]
 simp[Measure.restrict_apply measurableSet_Icc.compl]
lemma n8{Ω:Type*}[Ma Ω](μ:Me Ω)[IsProbabilityMeasure μ]
  {U V:Ω→ℝ}(hU:Measurable U)(hV:Measurable V){a p:ℝ}(hp:0<p)
  (hu:μ.map U=av a p)
  (pq:∀ᵐ q∂μ.prod μ,(V q.1<V q.2→U q.1≤U q.2)∧(V q.2<V q.1→U q.2≤U q.1))
  (t:ℝ){E:Set Ω}(hE:E=ᵐ[μ] {x | V x=t}):
  let b:=a+p*μ.real {x | V x<t}
  let q:=p*μ.real E
  Icc b (b+q)⊆Icc a (a+p)∧
   (μ.restrict E).map U=ENNReal.ofReal (1/p)•volume.restrict (Icc b (b+q)):=by
 let L:={x | V x<t}
 let F:={x | V x=t}
 let K:={x | V x≤t}
 let b:=a+p*μ.real L
 let q:=p*μ.real E
 let J:=Icc b (b+q)
 have hF:Ms F:=measurableSet_eq_fun hV measurable_const
 have gr:μ.real K=μ.real L+μ.real E:=by
  have hk:K=L∪F:=by ext x;simp[L,F,K,le_iff_lt_or_eq]
  have hd:Disjoint L F:=Set.disjoint_left.mpr (fun x hx hy=>(ne_of_lt hx) hy)
  rw[hk,measureReal_union hd hF,measureReal_congr hE]
 have fZ:μ.real K≤1:=(measureReal_mono (Set.subset_univ K)).trans_eq (by simp)
 have hL:0≤μ.real L:=measureReal_nonneg
 have hq:0≤q:=IR hp.le measureReal_nonneg
 have dh:J⊆Icc a (a+p):=by
  apply Icc_subset_Icc
  ·dsimp[b];linarith[IR hp.le hL]
  ·dsimp[b,q];nlinarith[IR hp.le (sub_nonneg.mpr (gr▸fZ))]
 have vb:∀ᵐ x∂μ,U x∈Icc a (a+p):=by
  apply(mem_ae_map_iff hU.aemeasurable measurableSet_Icc).mp
  rw[hu]
  exact p7 _ _
 have sE:E≤ᵐ[μ] U ⁻¹' J:=by
  filter_upwards [Measure.ae_ae_of_ae_prod pq,vb,hE]with x hx EW Gm
  intro xE
  have EX:V x=t:=cast Gm xE
  have rv:μ.real L≤μ.real (U ⁻¹' Iic (U x)):=by
   apply ENNReal.toReal_mono (I2 _ _) (measure_mono_ae _)
   filter_upwards [hx]with y hy xd
   exact hy.2 (EX▸xd)
  have tX:μ.real (U ⁻¹' Iio (U x))≤μ.real K:=by
   apply ENNReal.toReal_mono (I2 _ _) (measure_mono_ae _)
   filter_upwards [hx]with y hy Gn
   change V y≤t
   by_contra! HH
   exact(not_lt_of_ge (hy.1 (EX▸HH))) Gn
  rw[←map_measureReal_apply hU measurableSet_Iic,hu,(kI a hp EW).1]at rv
  rw[←map_measureReal_apply hU measurableSet_Iio,hu,(kI a hp EW).2,gr]at tX
  change b≤U x∧U x≤b+q
  dsimp[b,q]
  constructor
  ·linarith[(le_div_iff₀ hp).mp rv]
  ·nlinarith[(div_le_iff₀ hp).mp tX]
 have vc:(μ.map U).restrict J=ENNReal.ofReal (1/p)•volume.restrict J:=by
  rw[hu,av,Measure.restrict_smul,Measure.restrict_restrict measurableSet_Icc,
   Set.inter_eq_left.mpr dh]
 have Cr:μ (U ⁻¹' J)=μ E:=by
  apply(measureReal_eq_measureReal_iff (μ:=μ) (ν:=μ)).mp
  rw[←map_measureReal_apply hU measurableSet_Icc]
  have H:=AP (fun ν:Me ℝ=>ν.real Set.univ) vc
  simp only[measureReal_restrict_apply_univ,measureReal_ennreal_smul_apply,
   ENNReal.toReal_ofReal (by positivity:0≤1/p)]at H
  rw[H,Real.volume_real_Icc_of_le (by linarith:b≤b+q)]
  dsimp[q]
  field_simp
  ring
 have uq:μ.restrict E=μ.restrict (U ⁻¹' J):=by
  apply Measure.eq_of_le_of_measure_univ_eq (Measure.restrict_mono_ae sE)
  simpa using Cr.symm
 refine⟨dh,?_⟩
 change(μ.restrict E).map U=ENNReal.ofReal (1/p)•volume.restrict J
 rw[uq,←Measure.restrict_map hU measurableSet_Icc]
 exact vc
lemma mA{Ω:Type*}[Ma Ω](μ:Me Ω)[IsProbabilityMeasure μ]
  {U V:Ω→ℝ}(hU:Measurable U)(hV:Measurable V){a p:ℝ}(hp:0<p)
  (hu:μ.map U=av a p)
  (pq:∀ᵐ q∂μ.prod μ,(V q.1<V q.2→U q.1≤U q.2)∧(V q.2<V q.1→U q.2≤U q.1))
  (t:ℝ){E:Set Ω}(hE:E=ᵐ[μ] {x | V x=t})(hm:0<μ.real E):
  let b:=a+p*μ.real {x | V x<t}
  let q:=p*μ.real E
  Icc b (b+q)⊆Icc a (a+p)∧(ProbabilityTheory.cond μ E).map U=av b q:=by
 obtain⟨dh,he⟩:=n8 μ hU hV hp hu pq t hE
 refine⟨dh,?_⟩
 have hi:(μ E)⁻¹=ENNReal.ofReal (μ.real E)⁻¹:=by
  rw[ENNReal.ofReal_inv_of_pos hm,ofReal_measureReal]
 rw[ProbabilityTheory.cond,Measure.map_smul,he,smul_smul,hi,
  ←ENNReal.ofReal_mul (inv_nonneg.mpr hm.le),av]
 congr 2
 ring
lemma kk{Ω:Type*}[Ma Ω](μ:Me Ω)[IsProbabilityMeasure μ]
  (U V:Fin 2→Ω→ℝ)(hU:∀i,Measurable (U i))(hV:∀i,Measurable (V i))
  (a:Fin 2→ℝ){p:ℝ}(hp:0<p)(hu:∀i,μ.map (U i)=av (a i) p)
  (pq:∀i,∀ᵐ q∂μ.prod μ,(V i q.1<V i q.2→U i q.1≤U i q.2)∧
    (V i q.2<V i q.1→U i q.2≤U i q.1))
  (t:Fin 2→ℝ){E:Set Ω}(hE:∀i,E=ᵐ[μ] {x | V i x=t i})(hm:0<μ.real E):
  ∃b:Fin 2→ℝ,∀i,Icc (b i) (b i+p*μ.real E)⊆Icc (a i) (a i+p)∧
   (ProbabilityTheory.cond μ E).map (U i)=av (b i) (p*μ.real E):=
 ⟨fun i=>a i+p*μ.real {x | V i x<t i},fun i=>
   mA μ (hU i) (hV i) hp (hu i) (pq i) (t i) (hE i) hm⟩
end ao
section
open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
lemma f4{X:Type*}[MetricSpace X][CompactSpace X]
  [Ma X][BorelSpace X](R:Set (X×X))(hR:IsClosed R)
  (di vd:ℕ→Pr X)(ρ:FiniteMeasure X)(δ:ℝ≥0)
  (w:ℕ→Icc (0:ℝ≥0) 1)(hm:∀n,δ≤(w n:ℝ≥0))
  (Go:Te (fun n=>(w n:ℝ≥0)•(di n).toFiniteMeasure+
    (1-(w n:ℝ≥0))•(vd n).toFiniteMeasure) AB (𝓝 ρ))
  (fa:∀n,((di n:Me X).prod (di n:Me X)) Rᶜ=0):
  ∃S:Set X,IsClosed S∧(δ:ℝ≥0∞)≤(ρ:Me X) S∧
   ∀x∈S,∀y∈S,(x,y)∈R:=by
 obtain⟨⟨a,σ,τ⟩,φ,gl,ht⟩:=CompactSpace.tendsto_subseq (fun n=>(w n,di n,vd n))
 have hw:Te (fun n=>(w (φ n):ℝ≥0)) AB (𝓝 (a:ℝ≥0)):=
  (continuous_subtype_val.comp IZ).continuousAt.tendsto.comp ht
 have hc:Te (di∘φ) AB (𝓝 σ):=
  (IZ.comp I3).continuousAt.tendsto.comp ht
 have hr:Te (vd∘φ) AB (𝓝 τ):=
  (I3.comp I3).continuousAt.tendsto.comp ht
 have EY:=(ProbabilityMeasure.toFiniteMeasure_isEmbedding X).continuous.continuousAt.tendsto.comp hc
 have Gp:=(ProbabilityMeasure.toFiniteMeasure_isEmbedding X).continuous.continuousAt.tendsto.comp hr
 have tw:(a:ℝ≥0)•σ.toFiniteMeasure+(1-(a:ℝ≥0))•τ.toFiniteMeasure=ρ:=
  tendsto_nhds_unique ((hw.smul EY).add ((tendsto_const_nhds.sub hw).smul Gp))
   (Go.comp gl.tendsto_atTop)
 have gr:δ≤(a:ℝ≥0):=ge_of_tendsto' hw (fun n=>hm (φ n))
 have hp:Te (fun n=>(di (φ n)).prod (di (φ n))) AB (𝓝 (σ.prod σ)):=
  ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hc.prodMk_nhds hc)
 have xe:=Mu hp hR.isOpen_compl
 change(σ.prod σ:Me (X×X)) Rᶜ≤AB.liminf
  (fun n=>((di (φ n):Me X).prod (di (φ n):Me X)) Rᶜ)at xe
 have Cs:R∈ae ((σ:Me X).prod (σ:Me X)):=by
  change _=0
  simpa[fa]using xe
 have hs:(σ:Me X) (σ:Me X).support=1:=by
  rw[←measure_univ (μ:=(σ:Me X))]
  exact measure_congr (mj.mpr (σ:Me X).support_mem_ae)
 refine⟨(σ:Me X).support,Measure.isClosed_support,?_,?_⟩
 ·rw[←tw,FiniteMeasure.toMeasure_add,Measure.add_apply]
  apply le_add_right
  change(δ:ℝ≥0∞)≤(a:ℝ≥0)•(σ:Me X) (σ:Me X).support
  simpa[hs]using gr
 ·intro x hx y hy
  apply((σ:Me X).prod (σ:Me X)).support_subset_of_isClosed hR Cs
  apply(Measure.mem_support_iff_forall _).mpr
  intro A hA
  obtain⟨U,V,hU,zB,hV,zC,dh⟩:=mem_nhds_prod_iff'.mp hA
  have u:=(Measure.mem_support_iff_forall _).mp hx U (hU.mem_nhds zB)
  have v:=(Measure.mem_support_iff_forall _).mp hy V (hV.mem_nhds zC)
  exact lt_of_lt_of_le (by rw[Measure.prod_prod];exact pos_iff_ne_zero.mpr (mul_ne_zero u.ne' v.ne')) (measure_mono dh)
end
section
open Classical Finset MeasureTheory
open scoped BoundedContinuousFunction ENNReal
def ak{I X:Type*}[Ma X](S:Fg I)(hS:S.Nonempty)
  (g:I→X):Pr X:=
 ⟨(S.card : ℝ≥0∞)⁻¹ • ∑ i ∈ S, Measure.dirac (g i), ⟨by
   rw[Measure.smul_apply,Measure.finsetSum_apply]
   simp[smul_eq_mul]
   exact ENNReal.inv_mul_cancel (by exact_mod_cast card_ne_zero.mpr hS) (by simp)⟩⟩
lemma aZ{I X:Type*}[Ma X][MeasurableSingletonClass X]
  (S:Fg I)(hS:S.Nonempty)(g:I→X)(f:X→ℝ):
  ∫x,f x∂(ak S hS g:Me X)=(∑i∈S,f (g i))/S.card:=by
 change(∫x,f x∂((S.card:ℝ≥0∞)⁻¹•∑i∈S,Measure.dirac (g i)))=_
 rw[integral_smul_measure,integral_finsetSum_measure (fun i _=>integrable_dirac (by simp))]
 simp[div_eq_mul_inv,mul_comm]
lemma dW{I X:Type*}[Ma X][MeasurableSingletonClass X]
  [TopologicalSpace X][BorelSpace X][Se X]
  (S:Fg I)(hS:S.Nonempty)(g:I→X)(f:X×X→ᵇ ℝ):
  ∫z,f z∂((ak S hS g:Me X).prod (ak S hS g:Me X))=
   (∑x∈S,∑y∈S,f (g x,g y))/(S.card:ℝ)^2:=by
 rw[integral_prod (μ:=(ak S hS g:Me X)) (ν:=(ak S hS g:Me X)) f (f.integrable _)]
 rw[aZ]
 simp_rw[aZ S hS g (fun y=>f (_,y))]
 rw[←sum_div]
 ring
lemma bE{I X:Type*}[Ma X](S:Fg I)
  (hS:S.Nonempty)(g:I→X)(B:Set X)(hB:Ms B):
  (ak S hS g:Me X) B=((S.filter (fun i=>g i∈B)).card:ℝ≥0∞)/S.card:=by
 change((S.card:ℝ≥0∞)⁻¹•∑i∈S,Measure.dirac (g i)) B=_
 rw[Measure.smul_apply,Measure.finsetSum_apply]
 simp only[Measure.dirac_apply' _ hB,Set.indicator_apply,Pi.one_apply,smul_eq_mul,
  sum_boole,div_eq_mul_inv]
 rw[mul_comm]
lemma dF{I X:Type*}[Ma X][MeasurableSingletonClass X]
  (S:Fg I)(hS:S.Nonempty)(g:I→X){p:X→Prop}
  (hp:∀i∈S,p (g i)):∀ᵐ x∂(ak S hS g:Me X),p x:=by
 change∀ᵐ x∂((S.card:ℝ≥0∞)⁻¹•∑i∈S,Measure.dirac (g i)),p x
 apply Measure.ae_smul_measure
 rw[ae_finsetSum_measure_iff]
 exact fun i hi=>by simpa using hp i hi
end
namespace ao
open Classical Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology
lemma fO{A X:Type*}[Ma X]{P Q:Fg A}
  (hp:P.Nonempty)(hq:Q.Nonempty)(dh:Q⊆P)(g:A→X):
  ((Q.card:ℝ≥0∞)/P.card)•(ak Q hq g:Me X)≤(ak P hp g:Me X):=by
 apply Measure.le_iff.mpr
 intro B hB
 rw[Measure.smul_apply,bE _ _ _ _ hB,bE _ _ _ _ hB]
 have Gq:(Q.card:ℝ≥0∞)≠0:=by exact_mod_cast card_ne_zero.mpr hq
 rw[smul_eq_mul,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
 calc
  _=((Q.card:ℝ≥0∞)*(Q.card:ℝ≥0∞)⁻¹)*
   (((Q.filter (fun x=>g x∈B)).card:ℝ≥0∞)*(P.card:ℝ≥0∞)⁻¹):=by ac_rfl
  _≤_:=by
   rw[ENNReal.mul_inv_cancel Gq (by simp),one_mul]
   gcongr
lemma il{A X:Type*}[Ma X]{P Q:Fg A}
  (hp:P.Nonempty)(hq:Q.Nonempty)(dh:Q⊆P)(g:A×A→X):
  ((Q.card:ℝ≥0∞)/P.card)^2 • (ak (Q ×ˢ Q) (hq.product hq) g : Me X) ≤
    (ak (P×ˢ P) (hp.product hp) g:Me X):=by
 have H:=fO (hp.product hp) (hq.product hq) (product_subset_product dh dh) g
 have h:((P.card:ℝ≥0∞)^2)⁻¹=((P.card:ℝ≥0∞)⁻¹)^2:=by
  simpa only[ENNReal.rpow_natCast]using(ENNReal.inv_rpow (P.card:ℝ≥0∞) (2:ℕ)).symm
 rw[div_eq_mul_inv,mul_pow,←h]
 simpa[card_product,pow_two,div_eq_mul_inv]using H
lemma gX{X:Type*}[MetricSpace X][CompactSpace X]
  [Ma X][BorelSpace X]{μ ν:Pr X}{sD v8:ℕ→Pr X}
  {c:ℝ≥0}{cs:ℕ→ℝ≥0}(hc:Te cs AB (𝓝 c))
  (xY:Te sD AB (𝓝 μ))(zI:Te v8 AB (𝓝 ν))
  (hd:∀n,(cs n)•(sD n:Me X)≤(v8 n:Me X)):
  c•(μ:Me X)≤(ν:Me X):=by
 let xN (n:ℕ):FiniteMeasure X:=⟨(v8 n:Me X)-cs n•(sD n:Me X),
  isFiniteMeasure_of_le _ Measure.sub_le⟩
 have he (n:ℕ):xN n+cs n•(sD n).toFiniteMeasure=(v8 n).toFiniteMeasure:=by
  apply FiniteMeasure.toMeasure_injective
  exact Measure.sub_add_cancel_of_le (hd n)
 let u:=Ultrafilter.of (AB:Filter ℕ)
 have hK:=isCompact_setOfPred_finiteMeasure_le_of_compactSpace X 1
 have fH:{m:FiniteMeasure X | m.mass≤1}∈(Ultrafilter.map xN u):=by
  change∀ᶠ n in(u:Filter ℕ),(xN n).mass≤1
  apply Filter.Eventually.of_forall
  intro n
  change(((v8 n:Me X)-cs n•(sD n:Me X)) Set.univ).toNNReal≤1
  simpa using ENNReal.toNNReal_mono (I2 (v8 n:Me X) Set.univ)
   (Measure.sub_le (μ:=(v8 n:Me X)) (ν:=cs n•(sD n:Me X)) Set.univ)
 obtain⟨r,_,hr⟩:=hK.ultrafilter_le_nhds' (Ultrafilter.map xN u) fH
 have zJ:Te xN (u:Filter ℕ) (𝓝 r):=hr
 have hu:(u:Filter ℕ)≤AB:=Ultrafilter.of_le _
 have hm:=((ProbabilityMeasure.toFiniteMeasure_isEmbedding X).continuous.continuousAt.tendsto.comp xY).mono_left hu
 have hn:=((ProbabilityMeasure.toFiniteMeasure_isEmbedding X).continuous.continuousAt.tendsto.comp zI).mono_left hu
 have hl:r+c•μ.toFiniteMeasure=ν.toFiniteMeasure:=tendsto_nhds_unique
  (zJ.add ((hc.mono_left hu).smul hm)) (hn.congr (fun n=>(he n).symm))
 have HH:=AP (fun m:FiniteMeasure X=>(m:Me X)) hl
 change(r:Me X)+c•(μ:Me X)=(ν:Me X)at HH
 rw[←HH]
 exact Measure.le_add_left le_rfl
lemma gp{X:Type*}[MetricSpace X][CompactSpace X]
  [Ma X][BorelSpace X]{μ ν:Pr X}{sD v8:ℕ→Pr X}
  {c:ℝ≥0}{cs:ℕ→ℝ≥0}(hc:Te cs AB (𝓝 c))(c1:c≠0)
  (xY:Te sD AB (𝓝 μ))(zI:Te v8 AB (𝓝 ν))
  (hd:∀n,(cs n)•(sD n:Me X)≤(v8 n:Me X)):(μ:Me X)≪(ν:Me X):=by
 intro B hB
 have H:=gX hc xY zI hd B
 rw[hB,Measure.smul_apply,nonpos_iff_eq_zero]at H
 exact(mul_eq_zero.mp H).resolve_left (by exact_mod_cast c1)
end ao
namespace ao
open Classical Filter Finset MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Topology
def cX:Pr ℝ:=⟨av 0 1,⟨by
 simp[av,Real.volume_Icc]⟩⟩
lemma oF:(cX:Me ℝ)=volume.restrict (Ico 0 1):=by
 simp[cX,av,restrict_Ico_eq_restrict_Icc]
lemma uu (n : ℕ) (hn : 0< n) :
  (cX:Me ℝ).map (fun x:ℝ=>⌊x*n⌋₊)=
    (ak (range n) (by exact nonempty_range_iff.mpr hn.ne') id:Me ℕ):=by
 apply Measure.ext_of_singleton
 intro k
 have gk:(0:ℝ)<n:=by exact_mod_cast hn
 have hm:Measurable (fun x:ℝ=>⌊x*n⌋₊):=(measurable_id.mul_const (n:ℝ)).nat_floor
 rw[oF,Measure.map_apply hm (measurableSet_singleton k),
  Measure.restrict_apply (hm (measurableSet_singleton k))]
 rw[bE _ _ _ _ (measurableSet_singleton k)]
 by_cases hk:k<n
 ·have hI:(fun x:ℝ=>⌊x*n⌋₊) ⁻¹' {k}∩Ico 0 1=Ico ((k:ℝ)/n) ((k+1:ℝ)/n):=by
   ext x
   simp only[Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff,Set.mem_Ico]
   constructor
   ·rintro⟨hx,ze,_⟩
    have hf:=(Nat.floor_eq_iff (IR ze gk.le)).mp hx
    exact⟨(div_le_iff₀ gk).mpr hf.1,(lt_div_iff₀ gk).mpr hf.2⟩
   ·rintro⟨hx,hy⟩
    have ze:=(div_nonneg (GE k) gk.le).trans hx
    have sF:(k:ℝ)+1≤n:=by exact_mod_cast hk
    exact⟨(Nat.floor_eq_iff (IR ze gk.le)).mpr
          ⟨(div_le_iff₀ gk).mp hx,(lt_div_iff₀ gk).mp hy⟩,ze,hy.trans_le ((div_le_one gk).mpr sF)⟩
  rw[hI,Real.volume_Ico]
  rw[show((k:ℝ)+1)/n-k/n=1/n by ring,ENNReal.ofReal_div_of_pos gk]
  simp[hk]
 ·have hI:(fun x:ℝ=>⌊x*n⌋₊) ⁻¹' {k}∩Ico 0 1=∅:=by
   apply Set.eq_empty_iff_forall_notMem.mpr
   rintro x ⟨hx,ze,hx1⟩
   have H:(k:ℝ)≤x*n:=(Nat.floor_eq_iff (IR ze gk.le)).mp hx |>.1
   have sF:(n:ℝ)≤k:=by exact_mod_cast Nat.le_of_not_gt hk
   nlinarith
  rw[hI]
  simp[hk]
lemma oG(N:ℕ→ℕ)(hN:∀n,0<N n)(sL:Te N AB AB):
  Te (fun n=>ak (range (N n)) (nonempty_range_iff.mpr (hN n).ne')
   (fun k=>(k:ℝ)/N n)) AB (𝓝 cX):=by
 apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
 intro f
 have he (n:ℕ):(∫x,f (⌊x*(N n)⌋₊/(N n):ℝ)∂(cX:Me ℝ))=
   ∫x,f x∂(ak (range (N n)) (nonempty_range_iff.mpr (hN n).ne')
    (fun k=>(k:ℝ)/N n):Me ℝ):=by
  rw[←integral_map (by fun_prop:AEMeasurable (fun x:ℝ=>⌊x*(N n)⌋₊) _) (f:=fun k:ℕ=>f ((k:ℝ)/N n)) (by fun_prop),
   uu (N n) (hN n),aZ,aZ]
  rfl
 simp_rw[←he]
 apply tendsto_integral_of_dominated_convergence (fun _=> ‖f‖)
 ·intro n
  exact(f.continuous.measurable.comp (((measurable_of_countable (f:=(Nat.cast:ℕ→ℝ))).comp
   (measurable_id.mul_const (N n:ℝ)).nat_floor).div_const _)).aestronglyMeasurable
 ·exact integrable_const _
 ·intro n;exact Eventually.of_forall fun x=>f.norm_coe_le_norm _
 ·rw[oF]
  filter_upwards [ae_restrict_mem (measurableSet_Ico (a:=(0:ℝ)) (b:=1))]with x hx
  exact f.continuous.continuousAt.tendsto.comp
   ((tendsto_nat_floor_mul_div_atTop hx.1).comp (tendsto_natCast_atTop_atTop.comp sL))
end ao
namespace ao
open Classical Filter Finset MeasureTheory
open scoped Topology
def n9{A:Type*}(P:Fg A)(V:A→ℝ)(hV:I0 V P):P≃P.image V:=
 Equiv.ofBijective (fun x:P=>(⟨V x,mem_image_of_mem V x.2⟩:P.image V))
  ⟨fun x y h=>Subtype.ext (hV x.2 y.2 (AP Subtype.val h)),by
    rintro⟨y,hy⟩
    obtain⟨x,hx,rfl⟩:=mem_image.mp hy
    exact⟨⟨x,hx⟩,rfl⟩⟩
def oa{A:Type*}(P:Fg A)(V:A→ℝ)(hV:I0 V P):P≃Fin P.card:=
 (n9 P V hV).trans ((P.image V).orderIsoOfFin (Finset.card_image_of_injOn hV)).symm.toEquiv
def dG{A:Type*}(P:Fg A)(V:A→ℝ)(hV:I0 V P)(x:A):ℝ:=
 if hx:x∈P then(oa P V hV ⟨x,hx⟩:ℕ)/(P.card:ℝ)else 0
lemma dB{A:Type*}(P:Fg A)(V:A→ℝ)(hV:I0 V P)
  {x y:A}(hx:x∈P)(hy:y∈P):dG P V hV x≤dG P V hV y↔V x≤V y:=by
 have hp:0<(P.card:ℝ):=by exact_mod_cast card_pos.mpr ⟨x,hx⟩
 simp only[dG,dif_pos hx,dif_pos hy,div_le_div_iff_of_pos_right hp,Nat.cast_le]
 change((P.image V).orderIsoOfFin _).symm (n9 P V hV ⟨x,hx⟩)≤
  ((P.image V).orderIsoOfFin _).symm (n9 P V hV ⟨y,hy⟩)↔_
 rw[OrderIso.le_iff_le]
 rfl
lemma j5{A:Type*}(P:Fg A)(V:A→ℝ)(hV:I0 V P)
  (x:A):dG P V hV x∈Set.Icc 0 1:=by
 by_cases hx:x∈P
 ·have hp:0<(P.card:ℝ):=by exact_mod_cast card_pos.mpr ⟨x,hx⟩
  simp only[dG,dif_pos hx,Set.mem_Icc]
  refine⟨by positivity,(div_le_one hp).mpr ?_⟩
  exact_mod_cast(oa P V hV ⟨x,hx⟩).isLt.le
 ·simp[dG,hx]
lemma ob{A:Type*}(P:Fg A)(hp:P.Nonempty)(V:A→ℝ)
  (hV:I0 V P):ak P hp (dG P V hV)=
    ak (range P.card) (nonempty_range_iff.mpr (card_ne_zero.mpr hp)) (fun k=>(k:ℝ)/P.card):=by
 apply Subtype.ext
 apply Measure.ext
 intro B hB
 change(ak P hp (dG P V hV):Me ℝ) B=(ak (range P.card) (nonempty_range_iff.mpr (card_ne_zero.mpr hp)) (fun k=>(k:ℝ)/P.card):Me ℝ) B
 rw[bE _ _ _ _ hB,bE _ _ _ _ hB,card_range]
 congr 2
 let g:=oa P V hV
 apply card_bij (fun x h=>(g ⟨x,(rq.mp h).1⟩:ℕ))
 ·intro x h
  have hx:=(rq.mp h).1
  exact rq.mpr ⟨mem_range.mpr (g ⟨x,hx⟩).isLt,by simpa[g,dG,hx]using(rq.mp h).2⟩
 ·intro x hx y hy h
  exact AP Subtype.val (g.injective (Fin.ext h))
 ·intro k hk
  let l:Fin P.card:=⟨k,mem_range.mp (rq.mp hk).1⟩
  let x:=g.symm l
  have hx:x.val∈P.filter (fun z=>dG P V hV z∈B):=rq.mpr ⟨x.2,by
   simp only[dG,dif_pos x.2]
   change((g (g.symm l):ℕ):ℝ)/P.card∈B
   simpa only[Equiv.apply_symm_apply]using(rq.mp hk).2⟩
  exact⟨x.val,hx,AP Fin.val (g.apply_symm_apply l)⟩
lemma kJ{A:Type*}(P:ℕ→Fg A)(hp:∀k,(P k).Nonempty)
  (V:ℕ→A→ℝ)(hV:∀k,I0 (V k) (P k))(hl:Te (fun k=>(P k).card) AB AB):
  Te (fun k=>ak (P k) (hp k) (dG (P k) (V k) (hV k))) AB (𝓝 cX):=by
 simp_rw[ob]
 exact oG _ (fun k=>card_pos.mpr (hp k)) hl
end ao
section
open Classical Filter Finset MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BoundedContinuousFunction Topology
def cL{Ω X:Type*}[Ma X](Z:ℕ→Ω→X)(ω:Ω)(n:ℕ):=
 ak (range (n+1)) (by simp) (fun i=>Z i ω)
lemma mB{X:Type*}[TopologicalSpace X][Ma X]
  [BorelSpace X](μ:Pr X)(f g:X→ᵇ ℝ):
  Do (∫x,f x∂(μ:Me X)) (∫x,g x∂(μ:Me X))≤Do f g:=by
 rw[dist_eq_norm,dist_eq_norm,←integral_sub (f.integrable _) (g.integrable _)]
 exact(f-g).norm_integral_le_norm _
lemma iL{X Ω:Type*}[MetricSpace X][CompactSpace X]
  [Ma X][BorelSpace X][Ma Ω](μ:Pr X)
  (P:Me Ω)[IsProbabilityMeasure P](Z:ℕ→Ω→X)
  (wy:∀i,HasLaw (Z i) (μ:Me X) P)
  (xZ:Pairwise (fun i j=>IndepFun (Z i) (Z j) P)):
  ∀ᵐ ω∂P,Te (cL Z ω) AB (𝓝 μ):=by
 let F (j:ℕ):X→ᵇ ℝ:=BoundedContinuousFunction.mkOfCompact (denseSeq C(X,ℝ) j)
 have test (j:ℕ):∀ᵐ ω∂P,Te (fun n=>∫x,F j x∂(cL Z ω n:Me X))
   AB (𝓝 (∫x,F j x∂(μ:Me X))):=by
  let f:=F j
  have hf:=f.continuous.measurable
  have hi:Integrable (f∘Z 0) P:=(wy 0).p3 (f.integrable _)
  have r2:=strong_law_ae_real (fun i=>f∘Z i) hi
   (fun i j ry=>(xZ ry).comp hf hf)
   (fun i=>((wy i).identDistrib (wy 0)).comp hf)
  filter_upwards [r2]with ω qI
  have hs:=qI.comp (tendsto_add_atTop_nat 1)
  rw[(wy 0).integral_comp hf.aestronglyMeasurable]at hs
  simpa[cL,aZ,Function.comp_def,f]using hs
 filter_upwards [ae_all_iff.mpr test]with ω qI
 apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
 intro f
 apply Metric.tendsto_atTop.mpr
 intro ε he
 obtain⟨j,hj⟩:=(Metric.denseRange_iff.mp (denseRange_denseSeq C(X,ℝ))) f.toContinuousMap (ε/4) (by positivity)
 have hf:Do f (F j)<ε/4:=by
  change Do f.toContinuousMap (denseSeq C(X,ℝ) j)<ε/4
  simpa[dist_comm]using hj
 obtain⟨N,hN⟩:=Metric.tendsto_atTop.mp (qI j) (ε/4) (by positivity)
 refine⟨N,fun n hn=> ?_⟩
 let I (p:Pr X) (g:X→ᵇ ℝ):=∫x,g x∂(p:Me X)
 let p:=cL Z ω n
 have a6:=mB p f (F j)
 have bt:=mB μ (F j) f
 rw[dist_comm (F j) f]at bt
 have fh:=hN n hn
 change Do (I p (F j)) (I μ (F j))<ε/4 at fh
 calc
  _≤Do (I p f) (I p (F j))+Do (I p (F j)) (I μ (F j))+Do (I μ (F j)) (I μ f):=by
   grw [dist_triangle (I p f) (I μ (F j)) (I μ f),dist_triangle (I p f) (I p (F j)) (I μ (F j))]
  _<ε:=by change Do (I p f) (I p (F j))≤_ at a6;change Do (I μ (F j)) (I μ f)≤_ at bt;linarith
end
section
open Classical Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology
lemma gF{Ω:Type*}[Ma Ω](P:Me Ω)
  [IsProbabilityMeasure P]{d:ℝ}(hd:0<d)(f:ℕ→Ω→ℝ)
  (hf:∀n,Measurable (f n))(hb:∀n ω,f n ω∈Set.Icc 0 1)
  (zK:∃ᶠ n in AB,d≤∫ω,f n ω∂P){G:Ω→Prop}
  (hG:∀ᵐ ω∂P,G ω):
  ∃ω,G ω∧∃ᶠ n in AB,d/2≤f n ω:=by
 by_contra! H
 let g (n:ℕ) (ω:Ω):=max 0 (f n ω-d/2)
 have gm (n:ℕ):Measurable (g n):=measurable_const.max ((hf n).sub_const _)
 have gb (n:ℕ) (ω:Ω): ‖g n ω‖ ≤1:=by
  rw[Real.norm_eq_abs,abs_of_nonneg (le_max_left ..)]
  exact max_le (by norm_num) (by linarith[(hb n ω).2])
 have hg:=tendsto_integral_of_dominated_convergence (μ:=P) (F:=g) (f:=fun _=>(0:ℝ))
  (fun _=>(1:ℝ)) (fun n=>(gm n).aestronglyMeasurable) (integrable_const 1)
  (fun n=>Eventually.of_forall (gb n)) (by
    filter_upwards [hG]with ω qI
    apply Tendsto.congr' _ (tendsto_const_nhds (x:=(0:ℝ)))
    filter_upwards [H ω qI]with n hn
    exact(max_eq_left (by linarith:f n ω-d/2≤0)).symm)
 simp only[integral_zero]at hg
 obtain⟨n,a6,bt⟩:=(zK.and_eventually (hg.eventually_lt_const (by linarith:0<d/2))).exists
 have gi:Integrable (g n) P:=(integrable_const (1:ℝ)).mono' (gm n).aestronglyMeasurable
  (Eventually.of_forall (gb n))
 have fi:Integrable (f n) P:=(integrable_const (1:ℝ)).mono' (hf n).aestronglyMeasurable
  (Eventually.of_forall fun ω=>by simpa[Real.norm_eq_abs,abs_of_nonneg (hb n ω).1]using(hb n ω).2)
 have h:=integral_mono (μ:=P) fi ((integrable_const (d/2)).add gi) (fun ω=>by
  change f n ω≤d/2+max 0 (f n ω-d/2)
  linarith[le_max_right 0 (f n ω-d/2)])
 change _≤∫ω,d/2+g n ω∂P at h
 rw[integral_add (integrable_const _) gi]at h
 simp at h
 linarith
end
namespace Crossing
abbrev E:=EuclideanSpace ℝ (Fin 2)
def zf(x y:ℝ):E:= !₂[x,y]
@[simp] lemma sM(x y:ℝ):zf x y 0=x:=rfl
@[simp] lemma tY(x y:ℝ):zf x y 1=y:=rfl
structure j6 where
 l:ℝ
 r:ℝ
 f:ℝ→ℝ
end Crossing
namespace Crossing.j6
def i9(a:j6):Prop:=a.l<a.r∧ContinuousOn a.f (Set.Icc a.l a.r)
def left(a:j6):E:=zf a.l (a.f a.l)
def right(a:j6):E:=zf a.r (a.f a.r)
def j7(a b:j6):Prop:=
 ∃x,x∈Set.Ioo a.l a.r∧x∈Set.Ioo b.l b.r∧a.f x=b.f x
def tB(a:j6)(z:E):Prop:=¬(z 0∈Set.Ioo a.l a.r∧z 1=a.f (z 0))
def ja(a b:j6):Prop:=
 a.left=b.left∨a.left=b.right∨a.right=b.left∨a.right=b.right
end Crossing.j6
namespace Crossing
def a7{ι:Type*}(A:Fg ι)(aJ:ι→j6):Fg (ι×ι):=by
 classical
 exact(A×ˢ A).filter fun q=>q.1≠q.2∧(aJ q.1).j7 (aJ q.2)
def eA{ι:Type*}(A:Fg ι)(aJ:ι→j6):Fg (ι×ι):=by
 classical
 exact(a7 A aJ).filter fun q=>(aJ q.1).ja (aJ q.2)
def eR{ι:Type*}(A:Fg ι)(aJ:ι→j6):Fg (ι×ι):=by
 classical
 exact(a7 A aJ).filter fun q=>¬(aJ q.1).ja (aJ q.2)
end Crossing
namespace Crossing
open Metric
lemma j6.kK{a b:j6}(ha:a.i9)(hb:b.i9)
  (xf:¬a.j7 b){x y:ℝ}(sH:x∈Set.Ioo a.l a.r)(xg:x∈Set.Ioo b.l b.r)
  (zL:y∈Set.Ioo a.l a.r)(B5:y∈Set.Ioo b.l b.r)(qv:a.f x<b.f x):
  a.f y<b.f y:=by
 by_contra Gr
 rw[not_lt]at Gr
 have EZ:Set.uIcc x y⊆Set.Ioo a.l a.r:=Set.OrdConnected.uIcc_subset inferInstance sH zL
 have E0:Set.uIcc x y⊆Set.Ioo b.l b.r:=Set.OrdConnected.uIcc_subset inferInstance xg B5
 have xX:ContinuousOn a.f (Set.uIcc x y):=
  ha.2.mono (EZ.trans Set.Ioo_subset_Icc_self)
 have Ct:ContinuousOn b.f (Set.uIcc x y):=
  hb.2.mono (E0.trans Set.Ioo_subset_Icc_self)
 have hc:ContinuousOn (fun t=>b.f t-a.f t) (Set.uIcc x y):=Ct.sub xX
 have h0:(0:ℝ)∈Set.uIcc ((fun t=>b.f t-a.f t) x) ((fun t=>b.f t-a.f t) y):=by
  simp only
  rw[Set.mem_uIcc]
  right
  constructor<;>linarith
 obtain⟨z,hz,Cu⟩:=intermediate_value_uIcc hc h0
 exact xf ⟨z,EZ hz,E0 hz,by simp only at Cu;linarith⟩
end Crossing
namespace Crossing
open Filter Metric Topology
lemma eB{f:ℝ→ℝ}{l r p:ℝ}(hf:ContinuousOn f (Set.Icc l r))(zM:l≤p)
  (zN:p<r):ContinuousWithinAt f (Set.Ici p) p:=
 (hf p ⟨zM,zN.le⟩).mono_of_mem_nhdsWithin
   (Filter.mem_of_superset (Icc_mem_nhdsGE zN) (Set.Icc_subset_Icc_left zM))
lemma gG{f:ℝ→ℝ}{l r p:ℝ}(hf:ContinuousOn f (Set.Icc l r))(zM:l<p)
  (zN:p≤r):ContinuousWithinAt f (Set.Iic p) p:=
 (hf p ⟨zM.le,zN⟩).mono_of_mem_nhdsWithin
   (Filter.mem_of_superset (Icc_mem_nhdsLE zM) (Set.Icc_subset_Icc_right zN))
lemma fB{g h:ℝ→ℝ}{p x:ℝ}(hg:ContinuousWithinAt g (Set.Ici p) p)
  (hh:ContinuousWithinAt h (Set.Ici p) p)(qv:g p<h p)(Gs:p<x):
  ∃y,p<y∧y<x∧g y<h y:=by
 have h1:∀ᶠ y in 𝓝[≥] p,g y<h y:=Filter.Tendsto.eventually_lt hg hh qv
 have h2:∀ᶠ y in 𝓝[>] p,g y<h y:=
  h1.filter_mono (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
 have h3:∀ᶠ y in 𝓝[>] p,y∈Set.Ioo p x:=Ioo_mem_nhdsGT Gs
 obtain⟨y,hy,uT⟩:=(h2.and h3).exists
 exact⟨y,uT.1,uT.2,hy⟩
lemma jb{g h:ℝ→ℝ}{q x:ℝ}(hg:ContinuousWithinAt g (Set.Iic q) q)
  (hh:ContinuousWithinAt h (Set.Iic q) q)(qv:g q<h q)(Gt:x<q):
  ∃y,x<y∧y<q∧g y<h y:=by
 have h1:∀ᶠ y in 𝓝[≤] q,g y<h y:=Filter.Tendsto.eventually_lt hg hh qv
 have h2:∀ᶠ y in 𝓝[<] q,g y<h y:=
  h1.filter_mono (nhdsWithin_mono _ Set.Iio_subset_Iic_self)
 have h3:∀ᶠ y in 𝓝[<] q,y∈Set.Ioo x q:=Ioo_mem_nhdsLT Gt
 obtain⟨y,hy,uT⟩:=(h2.and h3).exists
 exact⟨y,uT.1,uT.2,hy⟩
lemma qJ{z w:E}(h0:z 0=w 0)(h1:z 1=w 1):z=w:=by
 ext i
 fin_cases i
 ·exact h0
 ·exact h1
lemma oH(a:j6):a.left 0=a.l:=rfl
lemma r3{ι:Type*}(V:Fg E)(A:Fg ι)(aJ:ι→j6)
  (cH:∀i∈A,(aJ i).i9)
  (oc:∀i∈A,(aJ i).left∈V∧(aJ i).right∈V)
  (gB:∀i∈A,∀z∈V,(aJ i).tB z)
  (k8:∀i∈A,∀j∈A,(aJ i).left=(aJ j).left→
    (aJ i).right=(aJ j).right→i=j)
  (xf:∀i∈A,∀j∈A,i≠j→¬(aJ i).j7 (aJ j)):
  A.card≤4*V.card:=by
 classical
 have wz:∀i∈A,∀j∈A,∀x y:ℝ,x∈Set.Ioo (aJ i).l (aJ i).r→
   x∈Set.Ioo (aJ j).l (aJ j).r→y∈Set.Ioo (aJ i).l (aJ i).r→
   y∈Set.Ioo (aJ j).l (aJ j).r→(aJ i).f x<(aJ j).f x→(aJ i).f y<(aJ j).f y:=by
  intro i hi j hj x y Cv zF Gu Gv qv
  by_cases ry:i=j
  ·subst ry;exact absurd qv (lt_irrefl _)
  ·exact j6.kK (cH i hi) (cH j hj) (xf i hi j hj ry)
    Cv zF Gu Gv qv
 have xU:∀i∈A,∀j∈A,i≠j→∀x,x∈Set.Ioo (aJ i).l (aJ i).r→
   x∈Set.Ioo (aJ j).l (aJ j).r→(aJ i).f x<(aJ j).f x∨(aJ j).f x<(aJ i).f x:=by
  intro i hi j hj ry x Cv zF
  exact lt_or_gt_of_ne (fun h=>xf i hi j hj ry ⟨x,Cv,zF,h⟩)
 have Gw:∀i j,(aJ i).left=(aJ j).left→
   (aJ i).l=(aJ j).l∧(aJ i).f (aJ j).l=(aJ j).f (aJ j).l:=by
  intro i j h
  have h0:(aJ i).l=(aJ j).l:=AP (fun p:E=>p 0) h
  have h1:(aJ i).f (aJ i).l=(aJ j).f (aJ j).l:=AP (fun p:E=>p 1) h
  refine⟨h0, ?_⟩
  calc(aJ i).f (aJ j).l=(aJ i).f (aJ i).l:=by rw[h0]
   _=_:=h1
 have Cw:∀u:E,∃x:ℝ,∀j∈A,(aJ j).left=u→x∈Set.Ioo (aJ j).l (aJ j).r:=by
  intro u
  by_cases bO:(A.filter fun j=>(aJ j).left=u).Nonempty
  ·obtain⟨j0,Gx,mv⟩:=(A.filter fun j=>(aJ j).left=u).exists_min_image
    (fun j=>(aJ j).r) bO
   obtain⟨Cx,Cy⟩:=rq.1 Gx
   refine⟨(u 0+(aJ j0).r)/2,fun j hj BB=> ?_⟩
   have hl:(aJ j).l=u 0:=AP (fun p:E=>p 0) BB
   have hl0:(aJ j0).l=u 0:=AP (fun p:E=>p 0) Cy
   have h1:=(cH j0 Cx).1
   have h2:=(cH j hj).1
   have h3:(aJ j0).r≤(aJ j).r:=mv j (rq.2 ⟨hj,BB⟩)
   constructor<;>linarith
  ·exact⟨0,fun j hj BB=>absurd ⟨j,rq.2 ⟨hj,BB⟩⟩ bO⟩
 choose xs zO using Cw
 have wA:∀b∈A,xs (aJ b).left∈Set.Ioo (aJ b).l (aJ b).r:=
  fun b hb=>zO _ b hb rfl
 obtain⟨Up,ve⟩:∃P:ι→ι→Prop,∀b j,P b j↔(j∈A∧(aJ j).left=(aJ b).left∧
   (aJ b).f (xs (aJ b).left)<(aJ j).f (xs (aJ b).left)):=⟨_,fun _ _=>Iff.rfl⟩
 have x0:∀b,∃a,(∃j,Up b j)→Up b a∧
   ∀c,Up b c→(aJ a).f (xs (aJ b).left)≤(aJ c).f (xs (aJ b).left):=by
  intro b
  by_cases h:∃j,Up b j
  ·obtain⟨j,hj⟩:=h
   have bO:(A.filter (Up b)).Nonempty:=
    ⟨j,rq.2 ⟨((ve b j).1 hj).1,hj⟩⟩
   obtain⟨a,ha,mv⟩:=(A.filter (Up b)).exists_min_image
    (fun c=>(aJ c).f (xs (aJ b).left)) bO
   exact⟨a,fun _=>⟨(rq.1 ha).2,
    fun c hc=>mv c (rq.2 ⟨((ve b c).1 hc).1,hc⟩)⟩⟩
  ·exact⟨b,fun h'=>absurd h' h⟩
 choose sc x1 using x0
 have oI:∀b∈A,(∃j,Up b j)→
   sc b∈A∧sc b≠b∧(aJ (sc b)).l=(aJ b).l∧
   (aJ (sc b)).f (aJ b).l=(aJ b).f (aJ b).l∧
   (aJ b).l<(aJ b).r∧(aJ b).l<(aJ (sc b)).r:=by
  intro b hb hT
  obtain⟨qw,uL,qv⟩:=(ve b (sc b)).1 (x1 b hT).1
  obtain⟨h0,h1⟩:=Gw _ _ uL
  refine⟨qw, ?_,h0,h1,(cH b hb).1, ?_⟩
  ·intro h;rw[h]at qv;exact lt_irrefl _ qv
  ·rw[←h0];exact(cH _ qw).1
 have qx:∀b,(∃j,Up b j)→(aJ (sc b)).left=(aJ b).left:=
  fun b hT=>((ve b (sc b)).1 (x1 b hT).1).2.1
 have zP:∀b,(∃j,Up b j)→xs (aJ b).left∈Set.Ioo (aJ (sc b)).l (aJ (sc b)).r:=
  fun b hT=>zO _ _ ((ve b (sc b)).1 (x1 b hT).1).1 (qx b hT)
 have vf:∀b,(∃j,Up b j)→
   (aJ b).f (xs (aJ b).left)<(aJ (sc b)).f (xs (aJ b).left):=
  fun b hT=>((ve b (sc b)).1 (x1 b hT).1).2.2
 have vg:∀b∈A,(∃j,Up b j)→∀x,(aJ b).l<x→x≤(aJ b).r→
   x≤(aJ (sc b)).r→(aJ b).f x≤(aJ (sc b)).f x:=by
  intro b hb hT x h1 h2 h3
  obtain⟨qw,-,uL,-,-,-⟩:=oI b hb hT
  by_contra hh
  rw[not_le]at hh
  obtain⟨y,uM,v9,uN⟩:=jb
   (gG (cH _ qw).2 (by rw[uL];exact h1) h3)
   (gG (cH b hb).2 h1 h2) hh h1
  have:=wz b hb _ qw _ y (wA b hb) (zP b hT) ⟨uM,by linarith⟩
   ⟨by linarith,by linarith⟩ (vf b hT)
  linarith
 have Cu:∀b,∃z:E,(b∈A∧∃j,Up b j)→z∈V∧(aJ b).l<z 0∧
   z 0≤(aJ b).r∧z 0≤(aJ (sc b)).r∧(aJ b).f (z 0)≤z 1∧
   z 1≤(aJ (sc b)).f (z 0)∧
   ∀w∈V,(aJ b).l<w 0→w 0≤(aJ b).r→w 0≤(aJ (sc b)).r→
    (aJ b).f (w 0)≤w 1→w 1≤(aJ (sc b)).f (w 0)→z 0≤w 0:=by
  intro b
  by_cases E1:b∈A∧∃j,Up b j
  ·obtain⟨hb,hT⟩:=E1
   obtain⟨qw,-,uL,-,xh,sN⟩:=oI b hb hT
   have bO:(V.filter (fun w:E=>(aJ b).l<w 0∧w 0≤(aJ b).r∧
     w 0≤(aJ (sc b)).r∧(aJ b).f (w 0)≤w 1∧w 1≤(aJ (sc b)).f (w 0))).Nonempty:=by
    rcases le_total (aJ b).r (aJ (sc b)).r with hr | hr
    ·refine⟨(aJ b).right,rq.2 ⟨(oc b hb).2,xh,le_rfl,hr,le_rfl, ?_⟩⟩
     exact vg b hb hT (aJ b).r xh le_rfl hr
    ·refine⟨(aJ (sc b)).right,
      rq.2 ⟨(oc _ qw).2,sN,hr,le_rfl, ?_,le_rfl⟩⟩
     exact vg b hb hT (aJ (sc b)).r sN hr le_rfl
   obtain⟨z,Gy,qK⟩:=Finset.exists_min_image _ (fun w:E=>w 0) bO
   obtain⟨wB,wC,wD,wE,xi,xj⟩:=rq.1 Gy
   exact⟨z,fun _=>⟨wB,wC,wD,wE,xi,xj,
    fun w hw h1 h2 h3 h4 h5=>qK w (rq.2 ⟨hw,h1,h2,h3,h4,h5⟩)⟩⟩
  ·exact⟨0,fun h=>absurd h E1⟩
 choose z hz using Cu
 have wF:∀b∈A,(∃j,Up b j)→∀c∈A,∀x,(aJ b).l<x→x<z b 0→
   x∈Set.Ioo (aJ c).l (aJ c).r→(aJ b).f x<(aJ c).f x→
   (aJ c).f x<(aJ (sc b)).f x→False:=by
  intro b hb hT c hc x zg Bw tC h1 h2
  obtain⟨qw,-,uL,zQ,xh,sN⟩:=oI b hb hT
  obtain⟨wB,wC,wD,wE,xi,xj,qK⟩:=hz b ⟨hb,hT⟩
  have xg:x∈Set.Ioo (aJ b).l (aJ b).r:=⟨zg,by linarith⟩
  have sH:x∈Set.Ioo (aJ (sc b)).l (aJ (sc b)).r:=⟨by linarith,by linarith⟩
  have x2:=(cH c hc).1
  have zR:=tC.1
  have Cz:=tC.2
  have Gz:=xg.2
  have GA:=sH.2
  rcases lt_or_ge (aJ b).l (aJ c).l with zh | zh
  ·have hA:(aJ b).f (aJ c).l≤(aJ c).f (aJ c).l:=by
    by_contra hh
    rw[not_le]at hh
    obtain⟨y,uM,v9,uN⟩:=fB (eB (cH c hc).2 le_rfl x2)
     (eB (cH b hb).2 zh.le (by linarith)) hh zR
    have:=wz c hc b hb y x ⟨uM,by linarith⟩ ⟨by linarith,by linarith⟩ tC xg uN
    linarith
   have hB:(aJ c).f (aJ c).l≤(aJ (sc b)).f (aJ c).l:=by
    by_contra hh
    rw[not_le]at hh
    obtain⟨y,uM,v9,uN⟩:=fB
     (eB (cH _ qw).2 (by linarith) (by linarith))
     (eB (cH c hc).2 le_rfl x2) hh zR
    have:=wz _ qw c hc y x ⟨by linarith,by linarith⟩ ⟨uM,by linarith⟩ sH tC uN
    linarith
   have hm:z b 0≤(aJ c).l:=qK (aJ c).left (oc c hc).1 zh
    (by rw[oH];linarith) (by rw[oH];linarith) hA hB
   linarith
  ·have CA:(aJ b).l<(aJ c).r:=zg.trans Cz
   rcases lt_trichotomy ((aJ c).f (aJ b).l) ((aJ b).f (aJ b).l)with qv | tw | Cg
   ·obtain⟨y,uM,v9,uN⟩:=fB (eB (cH c hc).2 zh CA)
     (eB (cH b hb).2 le_rfl xh) qv zg
    have:=wz c hc b hb y x ⟨by linarith,by linarith⟩ ⟨uM,by linarith⟩ tC xg uN
    linarith
   ·rcases lt_or_eq_of_le zh with wG | wG
    ·exact gB c hc _ (oc b hb).1 ⟨⟨wG,CA⟩,tw.symm⟩
    ·have vh:(aJ c).left=(aJ b).left:=by
      apply qJ wG
      show(aJ c).f (aJ c).l=(aJ b).f (aJ b).l
      rw[wG]
      exact tw
     have zS:=zO _ c hc vh
     have wH:Up b c:=
      (ve b c).2 ⟨hc,vh,wz b hb c hc x _ xg tC (wA b hb) zS h1⟩
     have pl:=(x1 b hT).2 c wH
     have:=wz c hc (sc b) qw x _ tC sH zS (zP b hT) h2
     linarith
   ·have CB:(aJ (sc b)).f (aJ b).l<(aJ c).f (aJ b).l:=by rw[zQ];exact Cg
    obtain⟨y,uM,v9,uN⟩:=fB
     (eB (cH _ qw).2 uL.le sN) (eB (cH c hc).2 zh CA) CB zg
    have:=wz _ qw c hc y x ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ sH tC uN
    linarith
 have E3:∀b∈A,(∃j,Up b j)→∀c∈A,(aJ c).l<z b 0→z b 0≤(aJ c).r→
   (aJ c).f (z b 0)<(aJ (sc b)).f (z b 0)→∀y,(aJ b).l<y→(aJ c).l<y→
   y<z b 0→(aJ b).f y<(aJ c).f y→False:=by
  intro b hb hT c hc CD CE qv y BC CF zr ps
  obtain⟨qw,-,uL,zQ,xh,sN⟩:=oI b hb hT
  obtain⟨wB,wC,wD,wE,xi,xj,qK⟩:=hz b ⟨hb,hT⟩
  obtain⟨y',uM,v9,uN⟩:=jb (gG (cH c hc).2 CD CE)
   (gG (cH _ qw).2 (by linarith) wE) qv zr
  have:=wz b hb c hc y y' ⟨BC,by linarith⟩ ⟨CF,by linarith⟩ ⟨by linarith,by linarith⟩
   ⟨by linarith,by linarith⟩ ps
  exact wF b hb hT c hc y' (by linarith) v9 ⟨by linarith,by linarith⟩ this uN
 have E4:∀b∈A,(∃j,Up b j)→∀c∈A,(aJ c).l<z b 0→z b 0≤(aJ c).r→
   (aJ b).f (z b 0)<(aJ c).f (z b 0)→∀y,(aJ b).l<y→(aJ c).l<y→
   y<z b 0→(aJ c).f y<(aJ (sc b)).f y→False:=by
  intro b hb hT c hc CD CE qv y BC CF zr xX
  obtain⟨qw,-,uL,zQ,xh,sN⟩:=oI b hb hT
  obtain⟨wB,wC,wD,wE,xi,xj,qK⟩:=hz b ⟨hb,hT⟩
  obtain⟨y',uM,v9,uN⟩:=jb (gG (cH b hb).2 wC wD)
   (gG (cH c hc).2 CD CE) qv zr
  have:=wz c hc _ qw y y' ⟨CF,by linarith⟩ ⟨by linarith,by linarith⟩
   ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ xX
  exact wF b hb hT c hc y' (by linarith) v9 ⟨by linarith,by linarith⟩ uN this
 have BD:∀b∈A,(∃j,Up b j)→z b≠(aJ (sc b)).right→
   z b 1<(aJ (sc b)).f (z b 0):=by
  intro b hb hT bO
  obtain⟨qw,-,uL,zQ,xh,sN⟩:=oI b hb hT
  obtain⟨wB,wC,wD,wE,xi,xj,qK⟩:=hz b ⟨hb,hT⟩
  rcases lt_or_eq_of_le xj with h | h
  ·exact h
  ·exfalso
   rcases lt_or_eq_of_le wE with h' | h'
   ·exact gB _ qw _ wB ⟨⟨by linarith,h'⟩,h⟩
   ·apply bO
    apply qJ h'
    show z b 1=(aJ (sc b)).f (aJ (sc b)).r
    rw[h,h']
 have zi:∀b∈A,(∃j,Up b j)→z b≠(aJ b).right→
   (aJ b).f (z b 0)<z b 1:=by
  intro b hb hT bO
  obtain⟨wB,wC,wD,wE,xi,xj,qK⟩:=hz b ⟨hb,hT⟩
  rcases lt_or_eq_of_le xi with h | h
  ·exact h
  ·exfalso
   rcases lt_or_eq_of_le wD with h' | h'
   ·exact gB b hb _ wB ⟨⟨wC,h'⟩,h.symm⟩
   ·apply bO
    apply qJ h'
    show z b 1=(aJ b).f (aJ b).r
    rw[←h,h']
 have zT:∀b∈A,(∃j,Up b j)→z b=(aJ (sc b)).right→z b≠(aJ b).right:=by
  intro b hb hT h1 h2
  obtain⟨qw,bO,-⟩:=oI b hb hT
  exact bO (k8 _ qw b hb (qx b hT) (h1.symm.trans h2))
 have d1:=Finset.card_filter_add_card_filter_not (s:=A) (fun b=>∃j,Up b j)
 have GB:(A.filter fun b=>∃j,Up b j).card≤(V×ˢ (Finset.univ:Fg Bool)).card:=by
  apply Finset.card_le_card_of_injOn (fun b=>(z b,decide (z b=(aJ (sc b)).right)))
  ·intro b hb
   obtain⟨rS,hT⟩:=rq.1 (Finset.mem_coe.1 hb)
   exact Finset.mem_coe.2 (If.2 ⟨(hz b ⟨rS,hT⟩).1,Finset.mem_univ _⟩)
  ·intro b hb b' sC tw
   obtain⟨rS,hT⟩:=rq.1 (Finset.mem_coe.1 hb)
   obtain⟨nr,uO⟩:=rq.1 (Finset.mem_coe.1 sC)
   simp only[Prod.mk.injEq]at tw
   obtain⟨E5,CI⟩:=tw
   have zU:=decide_eq_decide.1 CI
   obtain⟨qw,-,uL,zQ,xh,sN⟩:=oI b rS hT
   obtain⟨zV,-,GC,GD,GF,E9⟩:=oI b' nr uO
   obtain⟨wB,wC,wD,wE,xi,xj,-⟩:=hz b ⟨rS,hT⟩
   obtain⟨GG,CJ,CK,CL,CM,CN,-⟩:=hz b' ⟨nr,uO⟩
   have e0:z b' 0=z b 0:=by rw[E5]
   have e1:z b' 1=z b 1:=by rw[E5]
   rw[e0,e1]at CM CN
   rw[e0]at CJ CK CL
   by_cases zj:z b=(aJ (sc b)).right
   ·have vi:z b'=(aJ (sc b')).right:=zU.1 zj
    have f0:z b 0=(aJ (sc b)).r:=AP (fun p:E=>p 0) zj
    have f1:z b 1=(aJ (sc b)).f (aJ (sc b)).r:=AP (fun p:E=>p 1) zj
    have Fa:z b' 0=(aJ (sc b')).r:=AP (fun p:E=>p 0) vi
    have Fb:z b' 1=(aJ (sc b')).f (aJ (sc b')).r:=AP (fun p:E=>p 1) vi
    rw[e0]at Fa
    rw[e1]at Fb
    have g1:(aJ (sc b)).f (z b 0)=z b 1:=by rw[f1,f0]
    have g1':(aJ (sc b')).f (z b 0)=z b 1:=by rw[Fb,Fa]
    have hB1:=zi b rS hT (zT b rS hT zj)
    have CP:=zi b' nr uO (zT b' nr uO vi)
    rw[e0,e1]at CP
    have CQ:sc b=sc b':=by
     by_contra bO
     have xd:max (aJ (sc b)).l (aJ (sc b')).l<z b 0:=max_lt (by linarith) (by linarith)
     have uM:max (aJ (sc b)).l (aJ (sc b')).l<(max (aJ (sc b)).l (aJ (sc b')).l+z b 0)/2:=by linarith
     have v9:(max (aJ (sc b)).l (aJ (sc b')).l+z b 0)/2<z b 0:=by linarith
     have GH:=le_max_left (aJ (sc b)).l (aJ (sc b')).l
     have GI:=le_max_right (aJ (sc b)).l (aJ (sc b')).l
     set y:=(max (aJ (sc b)).l (aJ (sc b')).l+z b 0)/2
     rcases xU _ qw _ zV bO y ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
      with h | h
     ·refine E4 b' nr uO (sc b) qw (by linarith) (by linarith) ?_ y (by linarith)
             (by linarith) (by linarith) h
      rw[e0];linarith
     ·exact E4 b rS hT (sc b') zV (by linarith) (by linarith) (by linarith) y
             (by linarith) (by linarith) (by linarith) h
    by_contra bO
    have vj:(aJ b').left=(aJ b).left:=by
     rw[←qx b' uO,←qx b hT,CQ]
    have CR:=wA b rS
    have x3:=zO _ b' nr vj
    rcases xU b rS b' nr bO _ CR x3 with h | h
    ·have wH:Up b b':=(ve b b').2 ⟨nr,vj,h⟩
     have h1:=(x1 b hT).2 b' wH
     have h2:=vf b' uO
     rw[vj,←CQ]at h2
     linarith
    ·have wH:Up b' b:=(ve b' b).2 ⟨rS,vj.symm,by rw[vj];exact h⟩
     have h1:=(x1 b' uO).2 b wH
     have h2:=vf b hT
     rw[vj,←CQ]at h1
     linarith
   ·have vi:z b'≠(aJ (sc b')).right:=fun h=>zj (zU.2 h)
    have hA1:=BD b rS hT zj
    have CS:=BD b' nr uO vi
    rw[e0,e1]at CS
    by_contra bO
    have xd:max (aJ b).l (aJ b').l<z b 0:=max_lt (by linarith) (by linarith)
    have uM:max (aJ b).l (aJ b').l<(max (aJ b).l (aJ b').l+z b 0)/2:=by linarith
    have v9:(max (aJ b).l (aJ b').l+z b 0)/2<z b 0:=by linarith
    have GH:=le_max_left (aJ b).l (aJ b').l
    have GI:=le_max_right (aJ b).l (aJ b').l
    set y:=(max (aJ b).l (aJ b').l+z b 0)/2
    rcases xU b rS b' nr bO y ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
     with h | h
    ·exact E3 b rS hT b' nr (by linarith) (by linarith) (by linarith) y (by linarith)
      (by linarith) (by linarith) h
    ·refine E3 b' nr uO b rS (by linarith) (by linarith) ?_ y (by linarith)
      (by linarith) (by linarith) h
     rw[e0];linarith
 have hNc:(A.filter fun b=>¬∃j,Up b j).card≤V.card:=by
  apply Finset.card_le_card_of_injOn (fun b=>(aJ b).left)
  ·intro b hb
   obtain⟨rS,-⟩:=rq.1 (Finset.mem_coe.1 hb)
   exact Finset.mem_coe.2 (oc b rS).1
  ·intro b hb b' sC tw
   obtain⟨rS,hT⟩:=rq.1 (Finset.mem_coe.1 hb)
   obtain⟨nr,uO⟩:=rq.1 (Finset.mem_coe.1 sC)
   have wI:(aJ b).left=(aJ b').left:=tw
   by_contra bO
   have CR:=wA b rS
   have x3:=zO _ b' nr wI.symm
   rcases xU b rS b' nr bO _ CR x3 with h | h
   ·exact hT ⟨b',(ve b b').2 ⟨nr,wI.symm,h⟩⟩
   ·exact uO ⟨b,(ve b' b).2 ⟨rS,wI,by rw[←wI];exact h⟩⟩
 rw[Finset.card_product,Finset.card_univ,Fintype.card_bool]at GB
 omega
end Crossing
namespace Crossing
open Metric
lemma oJ{α:Type*}[DecidableEq α](V T:Fg α)(hT:T⊆V)(p:ℝ):
  ∑S∈V.powerset,(if T⊆S then p^S.card*(1-p)^(V.card-S.card)else 0)=
   p^T.card:=by
 rw[←Finset.sum_filter]
 have GJ:∑S∈V.powerset.filter (fun S=>T⊆S),p^S.card*(1-p)^(V.card-S.card)
   =∑U∈(V\T).powerset,
     p^(T∪U).card*(1-p)^(V.card-(T∪U).card):=by
  symm
  apply Finset.sum_nbij' (fun U=>T∪U) (fun S=>S\T)
  ·intro U hU
   simp only[rq,Finset.mem_powerset]at hU⊢
   exact⟨Finset.union_subset hT (hU.trans Finset.sdiff_subset),Finset.subset_union_left⟩
  ·intro S hS
   simp only[rq,Finset.mem_powerset]at hS⊢
   exact Finset.sdiff_subset_sdiff hS.1 le_rfl
  ·intro U hU
   simp only[Finset.mem_powerset]at hU
   have hd:Disjoint T U:=by
    rw[Finset.disjoint_iff_ne]
    intro a ha b hb dE
    subst dE
    have:=hU hb
    simp[Finset.mem_sdiff]at this
    exact this.2 ha
   rw[Finset.union_sdiff_left,Finset.sdiff_eq_self_of_disjoint hd.symm]
  ·intro S hS
   simp only[rq,Finset.mem_powerset]at hS
   exact Finset.union_sdiff_of_subset hS.2
  ·intro U hU
   rfl
 rw[GJ]
 have CT:∀U∈(V\T).powerset,
   p^(T∪U).card*(1-p)^(V.card-(T∪U).card)
    =p^T.card*(p^U.card*(1-p)^((V\T).card-U.card)):=by
  intro U hU
  rw[Finset.mem_powerset]at hU
  have hd:Disjoint T U:=by
   rw[Finset.disjoint_iff_ne]
   intro a ha b hb dE
   subst dE
   have:=hU hb
   simp[Finset.mem_sdiff]at this
   exact this.2 ha
  rw[Finset.card_union_of_disjoint hd,Finset.card_sdiff_of_subset hT,pow_add]
  have:V.card-(T.card+U.card)=V.card-T.card-U.card:=by omega
  rw[this];ring
 rw[Co rfl CT,←Finset.mul_sum,Finset.sum_pow_mul_eq_add_pow]
 simp
lemma j6.r4{a b:j6}(h:a.j7 b):b.j7 a:=by
 obtain⟨x,h1,h2,h3⟩:=h
 exact⟨x,h2,h1,h3.symm⟩
lemma j6.qL(a:j6):a.left 0=a.l:=by simp[j6.left]
lemma j6.pW(a:j6):a.right 0=a.r:=by simp[j6.right]
lemma j6.eC{a:j6}(ha:a.i9):a.left≠a.right:=by
 intro h
 have h0:a.left 0=a.right 0:=by rw[h]
 rw[j6.qL,j6.pW]at h0
 exact absurd h0 (ne_of_lt ha.1)
lemma pv{ι:Type*}(W:Fg E)(aJ:ι→j6)(B:Fg ι)
  (cH:∀i∈B,(aJ i).i9)
  (oc:∀i∈B,(aJ i).left∈W∧(aJ i).right∈W)
  (gB:∀i∈B,∀z∈W,(aJ i).tB z)
  (k8:∀i∈B,∀j∈B,(aJ i).left=(aJ j).left→
    (aJ i).right=(aJ j).right→i=j):
  (B.card:ℝ)≤4*W.card+(a7 B aJ).card/2:=by
 classical
 induction B using Finset.strongInduction with
 | H B ih=>
 by_cases xf:∀i∈B,∀j∈B,i≠j→¬(aJ i).j7 (aJ j)
 ·have h:=r3 W B aJ cH oc gB k8 xf
  have h':(B.card:ℝ)≤4*W.card:=by exact_mod_cast h
  have:(0:ℝ)≤(a7 B aJ).card/2:=by positivity
  linarith
 ·push Not at xf
  obtain⟨i,hi,j,hj,ry,x2⟩:=xf
  have dh:B.erase i⊂B:=Finset.erase_ssubset hi
  have fH:∀k∈B.erase i,k∈B:=fun k hk=>Finset.mem_of_mem_erase hk
  have ih':=ih (B.erase i) dh (fun k hk=>cH k (fH k hk))
   (fun k hk=>oc k (fH k hk))
   (fun k hk=>gB k (fH k hk))
   (fun k hk l hl=>k8 k (fH k hk) l (fH l hl))
  have d1:(B.erase i).card+1=B.card:=Finset.card_erase_add_one hi
  have x4:(a7 (B.erase i) aJ).card+2≤(a7 B aJ).card:=by
   have zW:Disjoint (a7 (B.erase i) aJ) {(i,j),(j,i)}:=by
    rw[Finset.disjoint_left]
    intro q hq GK
    simp only[a7,rq,If]at hq
    rcases Finset.mem_insert.1 GK with h | h
    ·subst h;exact(Finset.notMem_erase i B) hq.1.1
    ·have h':=Finset.mem_singleton.1 h
     subst h'
     exact(Finset.notMem_erase i B) hq.1.2
   have vk:({(i,j),(j,i)}:Fg (ι×ι)).card=2:=by
    apply Finset.card_pair
    intro h;exact ry (Prod.mk.inj h).1
   have wJ:a7 (B.erase i) aJ∪{(i,j),(j,i)}⊆a7 B aJ:=by
    intro q hq
    simp only[a7,Finset.mem_union,rq,If,
     Finset.mem_insert,Finset.mem_singleton]at hq⊢
    rcases hq with⟨⟨h1,h2⟩,h3,h4⟩ | rfl | rfl
    ·exact⟨⟨fH _ h1,fH _ h2⟩,h3,h4⟩
    ·exact⟨⟨hi,hj⟩,ry,x2⟩
    ·exact⟨⟨hj,hi⟩,ry.symm,j6.r4 x2⟩
   have:=CO wJ
   rw[Finset.card_union_of_disjoint zW,vk]at this
   exact this
  have GM:((a7 (B.erase i) aJ).card:ℝ)+2≤(a7 B aJ).card:=by
   exact_mod_cast x4
  have uv:((B.erase i).card:ℝ)+1=B.card:=by exact_mod_cast d1
  linarith
lemma eD{α:Type*}[DecidableEq E](V:Fg E)(p:ℝ)(s:Fg α)
  (F:α→Fg E)(hF:∀a∈s,F a⊆V):
  ∑S∈V.powerset,p^S.card*(1-p)^(V.card-S.card)*
    ((s.filter (fun a=>F a⊆S)).card:ℝ)=∑a∈s,p^(F a).card:=by
 calc∑S∈V.powerset,p^S.card*(1-p)^(V.card-S.card)*
       ((s.filter (fun a=>F a⊆S)).card:ℝ)
   =∑S∈V.powerset,∑a∈s,
       (if F a⊆S then p^S.card*(1-p)^(V.card-S.card)else 0):=by
       refine Co rfl fun S _=> ?_
       rw[Finset.natCast_card_filter,Finset.mul_sum]
       refine Co rfl fun a _=> ?_
       split_ifs<;>simp
  _=∑a∈s,∑S∈V.powerset,
       (if F a⊆S then p^S.card*(1-p)^(V.card-S.card)else 0):=
       Finset.sum_comm
  _=∑a∈s,p^(F a).card:=
       Co rfl fun a ha=>oJ V (F a) (hF a ha) p
lemma qM {ι : Type*} (V : Fg E) (A : Fg ι) (aJ : ι → j6)
  (cH:∀i∈A,(aJ i).i9)
  (oc:∀i∈A,(aJ i).left∈V∧(aJ i).right∈V)
  (gB:∀i∈A,∀z∈V,(aJ i).tB z)
  (k8:∀i∈A,∀j∈A,(aJ i).left=(aJ j).left→
    (aJ i).right=(aJ j).right→i=j)
  (wF:(eA A aJ).card≤4*A.card){p:ℝ}(zk:0<p)(hp:p≤1/4):
  (A.card:ℝ)≤8*V.card/p+p^2*(eR A aJ).card:=by
 classical
 have Fc:p≤1:=by linarith
 set w:Fg E→ℝ:=fun S=>p^S.card*(1-p)^(V.card-S.card)with CV
 have hw:∀S,0≤w S:=fun S=>
  IR (pow_nonneg zk.le _) (pow_nonneg (by linarith) _)
 set T:ι→Fg E:=fun i=>{(aJ i).left,(aJ i).right}with CW
 set U:ι×ι→Fg E:=fun q=>
  insert (aJ q.1).left (insert (aJ q.1).right {(aJ q.2).left,(aJ q.2).right})with CX
 set AS:Fg E→Fg ι:=fun S=>A.filter (fun i=>T i⊆S)with BE
 have hS:∀S∈V.powerset,
   ((AS S).card:ℝ)≤4*S.card+(a7 (AS S) aJ).card/2:=by
  intro S hS
  rw[Finset.mem_powerset]at hS
  have fH:∀i∈AS S,i∈A∧T i⊆S:=fun i hi=>rq.1 hi
  apply pv S aJ (AS S)
  ·intro i hi;exact cH i (fH i hi).1
  ·intro i hi
   have h:=(fH i hi).2
   exact⟨h (by simp[T]),h (by simp[T])⟩
  ·intro i hi z hz;exact gB i (fH i hi).1 z (hS hz)
  ·intro i hi j hj;exact k8 i (fH i hi).1 j (fH j hj).1
 have dU:∑S∈V.powerset,w S*(AS S).card≤
   ∑S∈V.powerset,w S*(4*S.card+(a7 (AS S) aJ).card/2):=
  AC fun S CY=>AE (hS S CY) (hw S)
 have CZ:∑S∈V.powerset,w S*(4*S.card+(a7 (AS S) aJ).card/2)=
   4*∑S∈V.powerset,w S*S.card+
    (∑S∈V.powerset,w S*(a7 (AS S) aJ).card)/2:=by
  rw[Finset.mul_sum,Finset.sum_div,←IW]
  refine Co rfl fun S _=> ?_
  ring
 have hL:∑S∈V.powerset,w S*(AS S).card=A.card*p^2:=by
  have:=eD V p A T (fun i hi=>by
   intro x hx
   simp only[T,Finset.mem_insert,Finset.mem_singleton]at hx
   rcases hx with rfl | rfl
   ·exact(oc i hi).1
   ·exact(oc i hi).2)
  rw[this]
  rw[Co rfl (g:=fun _=>p^2)]
  ·simp
  ·intro i hi
   simp only[T]
   rw[Finset.card_pair (j6.eC (cH i hi))]
 have hV:∑S∈V.powerset,w S*S.card=V.card*p:=by
  have:=eD V p V (fun z=>{z}) (fun z hz=>by simpa using hz)
  have hc:∀S∈V.powerset,(V.filter (fun z=>({z}:Fg E)⊆S)).card=S.card:=by
   intro S hS
   rw[Finset.mem_powerset]at hS
   congr 1
   ext z
   simp only[rq,Finset.singleton_subset_iff]
   exact⟨fun h=>h.2,fun h=>⟨hS h,h⟩⟩
  rw[Co rfl (fun S hS=>by rw[hc S hS])]at this
  rw[this]
  simp
 have GN:∀q∈a7 A aJ,U q⊆V:=by
  intro q hq
  simp only[a7,rq,If]at hq
  intro x hx
  simp only[U,Finset.mem_insert,Finset.mem_singleton]at hx
  rcases hx with rfl | rfl | rfl | rfl
  ·exact(oc _ hq.1.1).1
  ·exact(oc _ hq.1.1).2
  ·exact(oc _ hq.1.2).1
  ·exact(oc _ hq.1.2).2
 have GO:∀S∈V.powerset,((a7 (AS S) aJ).card:ℝ)≤
   ((a7 A aJ).filter (fun q=>U q⊆S)).card:=by
  intro S _
  have dh:a7 (AS S) aJ⊆(a7 A aJ).filter (fun q=>U q⊆S):=by
   intro q hq
   simp only[a7,AS,rq,If]at hq⊢
   obtain⟨⟨⟨h1,Fd⟩,⟨h2,Fe⟩⟩,h3,h4⟩:=hq
   refine⟨⟨⟨h1,h2⟩,h3,h4⟩, ?_⟩
   intro x hx
   simp only[U,Finset.mem_insert,Finset.mem_singleton]at hx
   rcases hx with rfl | rfl | rfl | rfl
   ·exact Fd (by simp[T])
   ·exact Fd (by simp[T])
   ·exact Fe (by simp[T])
   ·exact Fe (by simp[T])
  exact_mod_cast CO dh
 have hC:∑S∈V.powerset,w S*(a7 (AS S) aJ).card≤
   ∑q∈a7 A aJ,p^(U q).card:=by
  rw[←eD V p (a7 A aJ) U GN]
  exact AC fun S CY=>AE (GO S CY) (hw S)
 have GQ:∀q∈a7 A aJ,3≤(U q).card:=by
  intro q hq
  simp only[a7,rq,If]at hq
  obtain⟨⟨h1,h2⟩,h3,_⟩:=hq
  set a:=aJ q.1
  set b:=aJ q.2
  have ha:=cH _ h1
  have hb:=cH _ h2
  have dE:a.left≠a.right:=j6.eC ha
  have vj:b.left≠b.right:=j6.eC hb
  have wv:∃x,(x=b.left∨x=b.right)∧x≠a.left∧x≠a.right:=by
   by_cases hl:b.left=a.left∨b.left=a.right
   ·by_cases hr:b.right=a.left∨b.right=a.right
    ·exfalso
     rcases hl with hl | hl<;>rcases hr with hr | hr
     ·exact vj (hl.trans hr.symm)
     ·exact h3 (k8 _ h1 _ h2 hl.symm hr.symm)
     ·have e1:b.left 0=a.right 0:=by rw[hl]
      have e2:b.right 0=a.left 0:=by rw[hr]
      rw[j6.qL,j6.pW]at e1 e2
      linarith[ha.1,hb.1]
     ·exact vj (hl.trans hr.symm)
    ·push Not at hr
     exact⟨b.right,Or.inr rfl,hr.1,hr.2⟩
   ·push Not at hl
    exact⟨b.left,Or.inl rfl,hl.1,hl.2⟩
  obtain⟨x,hx,sH,xg⟩:=wv
  have zX:({x,a.left,a.right}:Fg E)⊆U q:=by
   intro y hy
   simp only[Finset.mem_insert,Finset.mem_singleton]at hy
   simp only[U,Finset.mem_insert,Finset.mem_singleton]
   rcases hy with rfl | rfl | rfl
   ·rcases hx with rfl | rfl
    ·exact Or.inr (Or.inr (Or.inl rfl))
    ·exact Or.inr (Or.inr (Or.inr rfl))
   ·exact Or.inl rfl
   ·exact Or.inr (Or.inl rfl)
  have GR:({x,a.left,a.right}:Fg E).card=3:=by
   rw[Finset.card_insert_of_notMem,Finset.card_pair dE]
   simp only[Finset.mem_insert,Finset.mem_singleton,not_or]
   exact⟨sH,xg⟩
  rw[←GR]
  exact CO zX
 have GS:∀q∈a7 A aJ,¬(aJ q.1).ja (aJ q.2)→4≤(U q).card:=by
  intro q hq BF
  simp only[a7,rq,If]at hq
  obtain⟨⟨h1,h2⟩,_,_⟩:=hq
  simp only[j6.ja,not_or]at BF
  obtain⟨n1,n2,n3,n4⟩:=BF
  have dE:(aJ q.1).left≠(aJ q.1).right:=j6.eC (cH _ h1)
  have vj:(aJ q.2).left≠(aJ q.2).right:=j6.eC (cH _ h2)
  simp only[U]
  rw[Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_pair vj]
  ·simp only[Finset.mem_insert,Finset.mem_singleton,not_or]
   exact⟨n3,n4⟩
  ·simp only[Finset.mem_insert,Finset.mem_singleton,not_or]
   exact⟨dE,n1,n2⟩
 have k6:∑q∈a7 A aJ,p^(U q).card≤
   p^3*(eA A aJ).card+p^4*(eR A aJ).card:=by
  rw[←Finset.sum_filter_add_sum_filter_not (a7 A aJ)
   (fun q=>(aJ q.1).ja (aJ q.2))]
  have e1:(a7 A aJ).filter (fun q=>(aJ q.1).ja (aJ q.2))=
    eA A aJ:=by
   unfold eA;congr 1
  have e2:(a7 A aJ).filter (fun q=>¬(aJ q.1).ja (aJ q.2))=
    eR A aJ:=by
   unfold eR;congr 1
  rw[e1,e2]
  gcongr
  ·calc∑q∈eA A aJ,p^(U q).card≤∑q∈eA A aJ,p^3:=by
         refine AC fun q hq=> ?_
         have C2:q∈a7 A aJ:=by
          rw[←e1]at hq;exact(rq.1 hq).1
         exact pow_le_pow_of_le_one zk.le Fc (GQ q C2)
    _=p^3*(eA A aJ).card:=by simp[mul_comm]
  ·calc∑q∈eR A aJ,p^(U q).card≤∑q∈eR A aJ,p^4:=by
         refine AC fun q hq=> ?_
         rw[←e2]at hq
         obtain⟨C2,BF⟩:=rq.1 hq
         exact pow_le_pow_of_le_one zk.le Fc (GS q C2 BF)
    _=p^4*(eR A aJ).card:=by simp[mul_comm]
 have zY:((eA A aJ).card:ℝ)≤4*A.card:=by exact_mod_cast wF
 set e:ℝ:=(A.card:ℝ)with he
 set v:ℝ:=(V.card:ℝ)with hv
 set Dj:ℝ:=((eR A aJ).card:ℝ)with hDj
 set Ad:ℝ:=((eA A aJ).card:ℝ)with hAd
 have Ff:e*p^2≤4*(v*p)+(p^3*Ad+p^4*Dj)/2:=by
  have:=dU
  rw[CZ,hL,hV]at this
  linarith
 have he0:0≤e:=by positivity
 have hp3:p^3*Ad≤p^3*(4*e):=
  AE zY (pow_nonneg zk.le 3)
 have h2:2*p^3*e≤p^2*e/2:=by
  have:0≤p^2*e:=by positivity
  nlinarith
 have CT:p^2*e≤p^2*(8*v/p+p^2*Dj):=by
  have hq:p^2*(8*v/p)=8*p*v:=by field_simp
  rw[mul_add,hq]
  nlinarith
 exact le_of_mul_le_mul_left CT (by positivity)
end Crossing
namespace j8
open Classical Crossing Finset
abbrev mC:=ℝ×ℝ
abbrev r5:=Σ _:mC,ℝ
def gY(l:mC)(x:ℝ):=l.1*x+l.2
def bY(P:Fg E)(l:mC):=
 (P.filter fun z=>z 1=gY l (z 0)).image fun z=>z 0
lemma oK{z:E}{l:mC}(h:z 1=gY l (z 0)):zf (z 0) (gY l (z 0))=z:=
 PiLp.ext (by intro i;fin_cases i;exact rfl;exact h.symm)
lemma ip{P:Fg E}{l:mC}{u:ℝ}:
  u∈bY P l↔zf u (gY l u)∈P:=by
 constructor
 ·intro h;obtain⟨z,hz,rfl⟩:=mem_image.mp h
  rw[oK (rq.mp hz).2];exact(rq.mp hz).1
 ·intro h;exact mem_image.mpr ⟨_,rq.mpr ⟨h,rfl⟩,rfl⟩
lemma pw(P:Fg E)(l:mC):
  (bY P l).card=(P.filter fun z=>z 1=gY l (z 0)).card:=by
 apply card_image_iff.mpr;intro z hz w hw h
 rw[←oK (rq.mp hz).2,←oK (rq.mp hw).2]
 change z 0=w 0 at h;rw[h]
def k9(S:Fg ℝ)(u:ℝ):=S.filter (u<·)
def fk(S:Fg ℝ):=S.filter fun u=>(k9 S u).Nonempty
def ef(S:Fg ℝ)(u:ℝ):=if h:(k9 S u).Nonempty then(k9 S u).min' h else u
lemma vm{S:Fg ℝ}{u:ℝ}(h:(k9 S u).Nonempty):
  ef S u∈S∧u<ef S u:=by
 simpa only[ef,dif_pos h]using rq.mp ((k9 S u).min'_mem h)
lemma r6{S:Fg ℝ}{u v:ℝ}(hv:v∈S)(vn:u<v):ef S u≤v:=by
 have wK:v∈k9 S u:=rq.mpr ⟨hv,vn⟩
 simp only[ef,dif_pos (show(k9 S u).Nonempty from⟨v,wK⟩)]
 exact min'_le _ _ wK
lemma px(S:Fg ℝ):S.card≤(fk S).card+1:=by
 rcases S.eq_empty_or_nonempty with h | h
 ·simp[h]
 ·have hs:S⊆insert (S.max' h) (fk S):=by
   intro u hu
   rcases (S.le_max' _ hu).eq_or_lt with he | hl
   ·exact mem_insert.mpr (Or.inl he)
   ·exact mem_insert.mpr (Or.inr (rq.mpr ⟨hu,S.max' h,rq.mpr ⟨S.max'_mem _,hl⟩⟩))
  exact(CO hs).trans (card_insert_le ..)
def kL(P:Fg E)(L:Fg mC):Fg r5:=L.sigma fun l=>fk (bY P l)
def aJ(P:Fg E)(e:r5):j6:=⟨e.2,ef (bY P e.1) e.2,gY e.1⟩
lemma sO(P:Fg E)(L:Fg mC):
  ∑l∈L,(bY P l).card≤(kL P L).card+L.card:=by
 calc
  _≤∑l∈L,((fk (bY P l)).card+1):=AC fun l _=>px _
  _=_:=by simp[kL,card_sigma,IW]
lemma fP{P:Fg E}{L:Fg mC}{e:r5}(he:e∈kL P L):
  e.1∈L∧e.2∈bY P e.1∧ef (bY P e.1) e.2∈bY P e.1∧
   e.2<ef (bY P e.1) e.2:=by
 obtain⟨h,h'⟩:=mem_sigma.mp he
 exact⟨h,(rq.mp h').1,vm (rq.mp h').2⟩
lemma mD{l m:mC}{x y:ℝ}(hx:gY l x=gY m x)(hy:gY l y=gY m y)
  (rZ:x≠y):l=m:=by
 unfold gY at hx hy
 have H:(l.1-m.1)*(x-y)=0:=by linear_combination hx-hy
 have hs:=sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr rZ))
 exact Prod.ext hs (by rw[hs]at hx;linarith)
lemma mE{P:Fg E}{L:Fg mC}{a b:r5}
  (ha:a∈kL P L)(hb:b∈kL P L)(hl:a.1=b.1){u:ℝ}
  (hu:u∈Set.Ioo (aJ P a).l (aJ P a).r)(hv:u∈Set.Ioo (aJ P b).l (aJ P b).r):a=b:=by
 obtain⟨l,x⟩:=a;obtain⟨m,y⟩:=b;dsimp at hl;subst m
 change x<u∧u<ef (bY P l) x at hu
 change y<u∧u<ef (bY P l) y at hv
 rcases lt_trichotomy x y with h | h | h
 ·exact False.elim ((hv.1.trans hu.2).not_ge (r6 (fP hb).2.1 h))
 ·subst y;rfl
 ·exact False.elim ((hu.1.trans hv.2).not_ge (r6 (fP ha).2.1 h))
lemma lQ{P:Fg E}{L:Fg mC}{a b:r5}
  (ha:a∈kL P L)(hb:b∈kL P L)(bO:a≠b)(h:(aJ P a).j7 (aJ P b)):a.1≠b.1:=by
 obtain⟨u,hu,hv,_⟩:=h;exact fun hl=>bO (mE ha hb hl hu hv)
lemma mF(P:Fg E)(L:Fg mC):eA (kL P L) (aJ P)=∅:=by
 apply eq_empty_iff_forall_notMem.mpr;intro ab dE
 obtain⟨hA,hs⟩:=rq.mp dE
 simp only[a7,rq]at hA
 obtain⟨ha,bO,h⟩:=hA
 obtain⟨u,hu,hv,he⟩:=h
 have hl:=lQ (If.mp ha).1 (If.mp ha).2 bO ⟨u,hu,hv,he⟩
 rcases hs with h | h | h | h
 all_goals
  have hx:=AP (fun z:E=>z 0) h
  have hy:=AP (fun z:E=>z 1) h
  simp only[j6.left,j6.right,sM,tY]at hx hy
  rw[←hx]at hy
  exact hl (mD he hy (by first | exact hu.1.ne' | exact hu.2.ne))
lemma p8 (P : Fg E) (L : Fg mC) :
  (eR (kL P L) (aJ P)).card≤L.card^2:=by
 let A:=kL P L
 let X:=a7 A (aJ P)
 have BG {ab:r5×r5} (h:ab∈X):ab.1∈A∧ab.2∈A∧ab.1≠ab.2∧(aJ P ab.1).j7 (aJ P ab.2):=by
  simp only[X,a7,rq]at h
  obtain⟨hm,hn,hc⟩:=h;exact⟨(If.mp hm).1,(If.mp hm).2,hn,hc⟩
 calc
  _≤X.card:=CO (H4 ..)
  _≤(L×ˢ L).card:=by
   apply card_le_card_of_injOn (fun ab:r5×r5=>(ab.1.1,ab.2.1))
   ·intro ab h;exact If.mpr ⟨(fP (BG h).1).1,(fP (BG h).2.1).1⟩
   ·intro ab h cd h' he
    obtain⟨ha,hb,bO,hc⟩:=BG h
    obtain⟨hd,hf,_,uv⟩:=BG h'
    obtain⟨u,hu,hv,mG⟩:=hc;obtain⟨v,rR,wK,mH⟩:=uv
    have a6:ab.1.1=cd.1.1:=AP Prod.fst he
    have bt:ab.2.1=cd.2.1:=AP Prod.snd he
    change gY cd.1.1 v=gY cd.2.1 v at mH
    rw[←a6,←bt]at mH
    have vn:u=v:=by
          by_contra hn
          exact lQ ha hb bO ⟨u,hu,hv,mG⟩ (mD mG mH hn)
    subst v
    exact Prod.ext (mE ha hd a6 hu rR) (mE hb hf bt hv wK)
  _=_:=by simp[pow_two]
lemma py(P:Fg E)(L:Fg mC){p:ℝ}(hp:0<p)(vo:p≤1/4):
  ((kL P L).card:ℝ)≤8*P.card/p+p^2*(L.card:ℝ)^2:=by
 let A:=kL P L
 apply(qM P A (aJ P) ?_ ?_ ?_ ?_ ?_ hp vo).trans
 ·gcongr;exact_mod_cast p8 P L
 ·intro a ha;exact⟨(fP ha).2.2.2,by unfold aJ gY;fun_prop⟩
 ·intro a ha;exact⟨ip.mp (fP ha).2.1,ip.mp (fP ha).2.2.1⟩
 ·intro a ha z hz h
  obtain⟨⟨a6,bt⟩,he⟩:=h
  have r7:z 0∈bY P a.1:=ip.mpr ((oK he).symm▸hz)
  exact bt.not_ge (r6 r7 a6)
 ·intro a ha b _ a6 bt
  have gn:=AP (fun z:E=>z 0) a6
  have fh:=AP (fun z:E=>z 1) a6
  have ru:=AP (fun z:E=>z 0) bt
  have tD:=AP (fun z:E=>z 1) bt
  simp only[j6.left,j6.right,sM,tY]at gn fh ru tD
  rw[←gn]at fh;rw[←ru]at tD
  have H:=mD fh tD (fP ha).2.2.2.ne
  obtain⟨l,x⟩:=a;obtain⟨m,y⟩:=b
  change l=m at H;subst m;change x=y at gn;subst y;rfl
 ·rw[show eA A (aJ P)=∅from mF P L];simp
end j8
section
open AffineSubspace Finset
open scoped BigOperators
abbrev af:=EuclideanSpace ℝ (Fin 2)
end
section
open AffineSubspace Classical Finset
open scoped BigOperators
def mI(P:Fg af)(x:af):=(P.erase x).image (Do x)
def j9(P:Fg af)(x:af):=(mI P x).card
def br(P:Fg af)(x:af)(r:ℝ):=
 (P.erase x).filter (fun y=>Do x y=r)
def aB(P:Fg af):Prop:=
 ∀a∈P,∀b∈P,∀c∈P,a≠b→a≠c→b≠c→
  ¬Collinear ℝ ({a,b,c}:Set af)
def ai(P:Fg af):Prop:=
 ∀(c:af) (r:ℝ),(P.filter (fun p=>Do c p=r)).card≤3
lemma jc(P:Fg af)(x:af):
  ∑r∈mI P x,(br P x r).card=(P.erase x).card:=
 (card_eq_sum_card_image (Do x) (P.erase x)).symm
lemma lR(P:Fg af)(x:af)(f:ℝ→ℝ):
  ∑r∈mI P x,((br P x r).card:ℝ)*f r=
   ∑a∈P.erase x,f (Do x a):=by
 calc
  _=∑r∈mI P x,∑a∈br P x r,f (Do x a):=by
   apply Co rfl
   intro r _
   rw[←IX,←sum_const]
   exact Co rfl (fun a ha=>AP f (rq.mp ha).2.symm)
  _=_:=sum_fiberwise_of_maps_to (fun a ha=>mem_image_of_mem (Do x) ha) _
def cI(P:Fg af):ℝ:=∑x∈P,(j9 P x:ℝ)
def cR(P:Fg af):ℝ:=(P.card:ℝ)*(P.card-1:ℝ)
def ah(P:Fg af):ℝ:=
 ∑x∈P,∑a∈P.erase x,if(br P x (Do x a)).card=3 then 0 else 1
lemma p9{P:Fg af}{x:af}(hx:x∈P):
  ((P.erase x).card:ℝ)=(P.card:ℝ)-1:=by
 rw[card_erase_of_mem hx,Nat.cast_sub (card_pos.mpr ⟨x,hx⟩),Nat.cast_one]
lemma la(P:Fg af):
  ∑x∈P,∑r∈mI P x,((br P x r).card:ℝ)=cR P:=by
 calc
  _=∑x∈P,((P.card:ℝ)-1):=by
   apply Co rfl
   intro x hx
   rw[←Nat.cast_sum,jc,p9 hx]
  _=_:=by simp[cR];ring
lemma iC{P:Fg af}(h:ai P)(x:af)(r:ℝ):
  (br P x r).card≤3:=by
 exact(CO (filter_subset_filter _ (erase_subset x P))).trans (h x r)
lemma d2{P:Fg af}(h:ai P):
  ah P≤2*(3*cI P-cR P):=by
 unfold ah
 calc
  _=∑x∈P,∑r∈mI P x,((br P x r).card:ℝ)*
    (if(br P x r).card=3 then 0 else 1):=by
   apply Co rfl
   intro x _
   exact(lR P x (fun r=>if(br P x r).card=3 then 0 else 1)).symm
  _≤∑x∈P,∑r∈mI P x,(6-2*((br P x r).card:ℝ)):=by
   gcongr with x hx r hr
   generalize ht:(br P x r).card=t
   have pl:=ht▸iC h x r
   interval_cases t<;>norm_num
  _=_:=by
   simp_rw[sum_sub_distrib,←mul_sum]
   simp only[sum_const,IX]
   rw[la,←sum_mul]
   change cI P*6-2*cR P=_
   ring
lemma jH(P:Fg af):
  3*cI P-cR P≤2*ah P:=by
 have gr:=la P
 have x5:cI P=∑x∈P,∑_r∈mI P x,(1:ℝ):=by
  simp[cI,j9]
 rw[x5,←gr]
 unfold ah
 conv_rhs=>
  enter [2,2,x]
  rw[←lR P x (fun r=>if(br P x r).card=3 then 0 else 1)]
 simp_rw[mul_sum,←sum_sub_distrib]
 apply AC fun x _=>AC fun r hr=> ?_
 have hp:0<(br P x r).card:=by
  obtain⟨a,ha,rfl⟩:=mem_image.mp hr
  exact card_pos.mpr ⟨a,rq.mpr ⟨ha,rfl⟩⟩
 split
 ·rename_i he
  norm_num[he]
 ·have:(1:ℝ)≤(br P x r).card:=by exact_mod_cast hp
  linarith
end
namespace ao
open Classical Finset Set
def aO(P:Fg af)(u:af):Set af:=
 {x | ∀z∈P,Do x z≤Do x u}
def aX(P:Fg af):Fg af:=
 P.filter (·∈(convexHull ℝ (P:Set af)).extremePoints ℝ)
lemma tZ(x y:af):
  Do x y^2=(x 0-y 0)^2+(x 1-y 1)^2:=by
 rw[EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
 simp[Real.dist_eq]
def ec(u z x:af):=
 2*x 0*(z 0-u 0)+2*x 1*(z 1-u 1)-(z 0^2+z 1^2-u 0^2-u 1^2)
lemma sP(u z x:af):
  ec u z x=Do x u^2-Do x z^2:=by
 rw[tZ,tZ];unfold ec;ring
lemma cB{P:Fg af}{x u:af}
  (hu:u∈P)(hx:x∈aO P u):u∈aX P:=by
 apply rq.mpr ⟨hu,?_⟩
 have dh:convexHull ℝ (P:Set af)⊆IU x (Do x u):=by
  apply convexHull_min _ (convex_closedBall _ _)
  exact fun z hz=>Metric.mem_closedBall.mpr (by rw[dist_comm];exact hx z hz)
 apply inter_extremePoints_subset_extremePoints_of_subset dh
 refine⟨subset_convexHull ℝ _ hu,?_⟩
 rw[StrictConvexSpace.extremePoints_closedBall_eq_sphere]
 exact Metric.mem_sphere.mpr (dist_comm ..)
lemma eS{P:Fg af}{x y a b:af}(ha:a∈P)
  (sH:Do x a=Do x b)(hy:y∈aO P b):
  0≤(y 0-x 0)*(a 0-b 0)+(y 1-x 1)*(a 1-b 1):=by
 have hx:ec b a x=0:=by rw[sP,sH,sub_self]
 have h:0≤ec b a y:=by rw[sP];exact sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (hy a ha) 2)
 unfold ec at hx h
 nlinarith
def fQ(a b c:af):=
 (c 0-b 0)*(a 1-b 1)+(b 0-a 0)*(c 1-b 1)
lemma gs{P:Fg af}{x y a b c:af}
  (ha:a∈P)(hc:c∈P)(dE:a 0<b 0)(ps:b 0<c 0)
  (sH:Do x a=Do x b)(tC:Do x c=Do x b)(hy:y∈aO P b):
  0≤(y 1-x 1)*fQ a b c:=by
 have hA:=eS ha sH hy
 have hC:=eS hc tC hy
 unfold fQ
 nlinarith only[IR (sub_nonneg.mpr ps.le) hA,IR (sub_nonneg.mpr dE.le) hC]
structure fl(P:Fg af)(x b:af)(eE:Bool):Prop where
 oL:x∈aO P b
 rT:∃a∈P,∃c∈P,a 0<b 0∧b 0<c 0∧
  Do x a=Do x b∧Do x c=Do x b∧
  (if eE then 0<fQ a b c else fQ a b c<0)
lemma fl.x6{P:Fg af}{x y b:af}{s:Bool}
  (h:fl P x b s)(h':fl P y b s):x=y:=by
 obtain⟨a,ha,c,hc,dE,ps,sH,tC,C3⟩:=h.rT
 obtain⟨a',tU,c',uv,vq,C4,zL,GU,zZ⟩:=h'.rT
 have H:=gs ha hc dE ps sH tC h'.oL
 have H':=gs tU uv vq C4 zL GU h.oL
 have a6:x 1=y 1:=by
  cases s<;>simp only[Bool.false_eq_true,↓reduceIte]at C3 zZ<;>
   nlinarith[mul_nonneg_iff.mp H,mul_nonneg_iff.mp H']
 have L:=eS ha sH h'.oL
 have R:=eS hc tC h'.oL
 rw[a6,sub_self,zero_mul,add_zero]at L R
 have gn:x 0=y 0:=by
  rcases mul_nonneg_iff.mp L with L | L<;>rcases mul_nonneg_iff.mp R with R | R<;>linarith
 apply PiLp.ext
 intro i
 fin_cases i<;>assumption
lemma qN{P:Fg af}{a b c x:af}
  (ha:a∈P)(hb:b∈P)(hc:c∈P)(dE:a 0<b 0)(ps:b 0<c 0)
  (x7:x∈aO P b):fQ a b c≠0:=by
 intro hz
 have c1:0<c 0-a 0:=by linarith
 have C5:b∈openSegment ℝ a c:=by
  refine⟨(c 0-b 0)/(c 0-a 0),(b 0-a 0)/(c 0-a 0),
   div_pos (sub_pos.mpr ps) c1,div_pos (sub_pos.mpr dE) c1,?_,?_⟩
  ·field_simp;ring
  ·apply PiLp.ext
   intro i
   simp only[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
   fin_cases i
   ·dsimp;field_simp;ring
   ·dsimp;field_simp;unfold fQ at hz;linarith
 have wv:=(rq.mp (cB hb x7)).2
 have he:=wv.2 (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hc) C5
 exact dE.ne (AP (fun z:af=>z 0) he)
def f5(P:Fg af)(x:af):Prop:=
 ∃a∈P,∃b∈P,∃c∈P,a≠b∧b≠c∧a≠c∧
  x∈aO P a∧x∈aO P b∧x∈aO P c
lemma kl{P:Fg af}{x:af}
  (gZ:I0 (fun y:af=>y 0) (P:Set af))(hx:f5 P x):
  ∃b∈aX P,∃s:Bool,fl P x b s:=by
 obtain⟨a,ha,b,hb,c,hc,dE,ps,rp,hA,hB,hC⟩:=hx
 have uw (a b c:af) (ha:a∈P) (hb:b∈P) (hc:c∈P)
   (hl:a 0<b 0) (hr:b 0<c 0) (hA:x∈aO P a)
   (hB:x∈aO P b) (hC:x∈aO P c):
   ∃b∈aX P,∃s:Bool,fl P x b s:=by
  have a6:=(hB _ ha).antisymm (hA _ hb)
  have bt:=(hB _ hc).antisymm (hC _ hb)
  rcases (qN ha hb hc hl hr hB).lt_or_gt with hn | hp
  ·exact⟨b,cB hb hB,false,hB,a,ha,c,hc,hl,hr,a6,bt,hn⟩
  ·exact⟨b,cB hb hB,true,hB,a,ha,c,hc,hl,hr,a6,bt,hp⟩
 have ab:=(gZ.ne ha hb dE).lt_or_gt
 have bc:=(gZ.ne hb hc ps).lt_or_gt
 have ac:=(gZ.ne ha hc rp).lt_or_gt
 dsimp at ab bc ac
 rcases ab with ab | ba<;>rcases bc with bc | cb<;>rcases ac with ac | ca<;>
  first | exact uw _ _ _ ha hb hc ab bc hA hB hC
        | exact uw _ _ _ ha hc hb ac cb hA hC hB
        | exact uw _ _ _ hb ha hc ba ac hB hA hC
        | exact uw _ _ _ hb hc ha bc ca hB hC hA
        | exact uw _ _ _ hc ha hb ca ab hC hA hB
        | exact uw _ _ _ hc hb ha cb ba hC hB hA
lemma oM(P V:Fg af)
  (gZ:I0 (fun y:af=>y 0) (P:Set af))
  (hV:∀x∈V,f5 P x):V.card≤2*(aX P).card:=by
 choose b hb s hs using(fun x:V=>kl gZ (hV x x.property))
 let f:V→((aX P)×Bool):=fun x=>(⟨b x,hb x⟩,s x)
 have C6:Function.Injective f:=by
  intro x y he
  have mG:b x=b y:=AP (fun p:(aX P)×Bool=>(p.1:af)) he
  have mH:s x=s y:=AP Prod.snd he
  apply Subtype.ext
  exact(hs x).x6 (mG.symm▸mH.symm▸hs y)
 simpa[mul_comm]using Fintype.card_le_of_injective f C6
lemma oN(P:Fg af)(s k:ℕ)(hk:3≤k)
  (hs:∀a∈P,∀b∈P,a≠b→
    (P.filter (fun c=>Collinear ℝ ({a,b,c}:Set af))).card≤ s):
  ((P.powersetCard k).filter (fun R => ¬aB R)).card ≤
    P.card^2*s*(P.card-3).choose (k-3):=by
 let F:=P.powersetCard k
 let C (a b:af):=(P.filter (fun c=>Collinear ℝ ({a,b,c}:Set af)))
  |>.filter (fun c=>a≠b∧a≠c∧b≠c)
 let U (a b c:af):=F.filter (fun R=>({a,b,c}:Fg af)⊆R)
 let V (a b:af):=(C a b).biUnion (U a b)
 have ml:F.filter (fun R=>¬aB R)⊆P.biUnion (fun a=>P.biUnion (V a)):=by
  intro R hR
  obtain⟨hR,hN⟩:=rq.mp hR
  have uJ:=(mem_powersetCard.mp hR).1
  unfold aB at hN
  push Not at hN
  obtain⟨a,ha,b,hb,c,hc,dE,rp,ps,sQ⟩:=hN
  refine mem_biUnion.mpr ⟨a,uJ ha,mem_biUnion.mpr ⟨b,uJ hb,mem_biUnion.mpr ⟨c,?_,?_⟩⟩⟩
  ·exact rq.mpr ⟨rq.mpr ⟨uJ hc,sQ⟩,dE,rp,ps⟩
  ·exact rq.mpr ⟨hR,insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))⟩
 have hC (a:af) (ha:a∈P) (b:af) (hb:b∈P):(C a b).card≤ s:=by
  by_cases he:a=b
  ·simp[C,he]
  ·exact(CO (H4 ..)).trans (hs a ha b hb he)
 have hV (a:af) (ha:a∈P) (b:af) (hb:b∈P):
   (V a b).card≤ s*(P.card-3).choose (k-3):=by
  have hU (c:af) (hc:c∈C a b):(U a b c).card=(P.card-3).choose (k-3):=by
   obtain⟨fH,dE,rp,ps⟩:=rq.mp hc
   have C7:=(rq.mp fH).1
   have d1:({a,b,c}:Fg af).card=3:=by simp[dE,rp,ps]
   exact(card_filter_powersetCard_subset {a,b,c} P k
    (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr C7))) (d1▸hk)).trans (by rw[d1])
  calc
   _≤∑c∈C a b,(U a b c).card:=card_biUnion_le
   _=(C a b).card*(P.card-3).choose (k-3):=by rw[Co rfl hU];simp
   _≤_:=Nat.mul_le_mul_right _ (hC a ha b hb)
 calc
  _≤_:=(CO ml).trans card_biUnion_le
  _≤∑a∈P,∑b∈P,(V a b).card:=AC fun _ _=>card_biUnion_le
  _≤∑_a∈P,∑_b∈P,s*(P.card-3).choose (k-3):=
   AC fun a ha=>AC (hV a ha)
  _=_:=by simp;ring
lemma od(P:Fg af)(s k:ℕ)(hk:3≤k)(hn:k≤P.card)
  (hs:∀a∈P,∀b∈P,a≠b→
    (P.filter (fun c=>Collinear ℝ ({a,b,c}:Set af))).card≤ s):
  (((P.powersetCard k).filter (fun R => ¬aB R)).card : ℝ) /
    (P.card.choose k)≤
    ((P.card:ℝ)^2*s*(k.choose 3))/P.card.choose 3:=by
 have h:=oN P s k hk hs
 have hc:((P.card.choose k:ℕ):ℝ)*k.choose 3=
   (P.card.choose 3:ℝ)*(P.card-3).choose (k-3):=by exact_mod_cast Nat.choose_mul hk
 have a6:(0:ℝ)<P.card.choose k:=by exact_mod_cast Nat.choose_pos hn
 have bt:(0:ℝ)<P.card.choose 3:=by exact_mod_cast Nat.choose_pos (hk.trans hn)
 apply(div_le_div_iff₀ a6 bt).mpr
 have h':(((P.powersetCard k).filter (fun R=>¬aB R)).card:ℝ)≤
   (P.card:ℝ)^2*s*(P.card-3).choose (k-3):=by exact_mod_cast h
 calc
  _≤_:=H3 h' bt.le
  _=_:=by linear_combination (-(P.card:ℝ)^2*s)*hc
abbrev C8:=ℝ×ℝ
def aj:Fin 8→C8×C8:=
 ![((1,0),(1,1)),((1,1),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0)),
  ((-1,0),(-1,-1)),((-1,-1),(0,-1)),((0,-1),(1,-1)),((1,-1),(1,0))]
def ch(v:C8)(p:af):=v.1*p 0+v.2*p 1
def bw(aF:af≃ₗ[ℝ] af)(i:Fin 8)(p:af):ℝ×ℝ:=
 (ch (aj i).1 (aF p),-ch (aj i).2 (aF p))
def a4(aF:af≃ₗ[ℝ] af)(i:Fin 8)(p q:af):Prop:=
 bw aF i p≤bw aF i q∨bw aF i q≤bw aF i p
lemma wL(a b:ℝ):∃(i:Fin 8) (r s:ℝ),0≤r∧0≤ s∧
  a=r*(aj i).1.1+s*(aj i).2.1∧
  b=r*(aj i).1.2+s*(aj i).2.2:=by
 rcases le_or_gt 0 a with ha | ha<;>rcases le_or_gt 0 b with hb | hb
 ·rcases le_or_gt b a with h | h
  ·exact⟨0,a-b,b,by linarith,hb,by first | (norm_num[aj];done) | (simp[aj];done) | (simp[aj];ring),by first | (norm_num[aj];done) | (simp[aj];done) | (simp[aj];ring)⟩
  ·exact⟨1,a,b-a,ha,by linarith,by first | (norm_num[aj];done) | (simp[aj];done) | (simp[aj];ring),by first | (norm_num[aj];done) | (simp[aj];done) | (simp[aj];ring)⟩
 ·rcases le_or_gt (-b) a with h | h
  ·exact⟨7,-b,a+b,by linarith,by linarith,by first | (norm_num[aj];done) | (simp[aj];done) | (simp[aj];ring),by first | (norm_num[aj];done) | (simp[aj];done) | (simp[aj];ring)⟩
  ·exact⟨6,-a-b,a,by linarith,ha,by first | (norm_num[aj];done) | (simp[aj];done) | (simp[aj];ring),by first | (norm_num[aj];done) | (simp[aj];done) | (simp[aj];ring)⟩
 ·rcases le_or_gt (-a) b with h | h
  ·exact⟨2,a+b,-a,by linarith,by linarith,by first | (norm_num[aj];done) | (simp[aj];done) | (simp[aj];ring),by first | (norm_num[aj];done) | (simp[aj];done) | (simp[aj];ring)⟩
  ·exact⟨3,b,-a-b,hb,by linarith,by first | (norm_num[aj];done) | (simp[aj];done) | (simp[aj];ring),by first | (norm_num[aj];done) | (simp[aj];done) | (simp[aj];ring)⟩
 ·rcases le_or_gt a b with h | h
  ·exact⟨4,b-a,-b,by linarith,by linarith,by first | (norm_num[aj];done) | (simp[aj];done) | (simp[aj];ring),by first | (norm_num[aj];done) | (simp[aj];done) | (simp[aj];ring)⟩
  ·exact⟨5,-a,a-b,by linarith,by linarith,by first | (norm_num[aj];done) | (simp[aj];done) | (simp[aj];ring),by first | (norm_num[aj];done) | (simp[aj];done) | (simp[aj];ring)⟩
lemma rD(S:Fg af){x:af}(hx:x∈aX S):
  ∃f:af→L[ℝ] ℝ,∀y∈S,y≠x→f y<f x:=by
 have he:=(rq.mp hx).2
 have h:=(convex_convexHull ℝ (S:Set af)).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp he
 have dh:(S.erase x:Set af)⊆convexHull ℝ (S:Set af)\{x}:=by
  intro y hy
  obtain⟨hn,hs⟩:=mem_erase.mp hy
  exact⟨subset_convexHull ℝ _ hs,hn⟩
 have GV:x∉convexHull ℝ (S.erase x:Set af):=fun hx=>h.2 ((convexHull_mono dh) hx)
 obtain⟨f,t,wa,x8⟩:=geometric_hahn_banach_closed_point
  (convex_convexHull ℝ (S.erase x:Set af)) ((S.erase x).finite_toSet.isClosed_convexHull ℝ) GV
 exact⟨f,fun y hy bO=>(wa y (subset_convexHull ℝ _ (mem_erase_of_ne_of_mem bO hy))).trans x8⟩
lemma sR(aF:af≃ₗ[ℝ] af)(f:af→L[ℝ] ℝ):
  ∃a b:ℝ,∀x,f x=a*(aF x) 0+b*(aF x) 1:=by
 let g:=f.toLinearMap.comp aF.symm.toLinearMap
 let e:=EuclideanSpace.basisFun (Fin 2) ℝ
 refine⟨g (e 0),g (e 1),?_⟩
 intro x
 have h:=AP g (e.toBasis.sum_repr (aF x))
 simp only[Fin.sum_univ_two,map_add,map_smul,smul_eq_mul]at h
 change(aF x) 0*g (e 0)+(aF x) 1*g (e 1)=g (aF x)at h
 have hg:g (aF x)=f x:=by simp[g]
 rw[←hg,←h];ring
def dN(S:Fg af)(aF:af≃ₗ[ℝ] af)(i:Fin 8):Fg af:=
 (aX S).filter fun x=>∃r s:ℝ,0≤r∧0≤ s∧∀y∈S,y≠x→
   r*(bw aF i y).1-s*(bw aF i y).2<
   r*(bw aF i x).1-s*(bw aF i x).2
lemma oO(S:Fg af)(aF:af≃ₗ[ℝ] af):
  aX S⊆univ.biUnion (dN S aF):=by
 intro x hx
 obtain⟨f,hf⟩:=rD S hx
 obtain⟨a,b,dE⟩:=sR aF f
 obtain⟨i,r,s,hr,hs,ha,hb⟩:=wL a b
 refine mem_biUnion.mpr ⟨i,mem_univ _,rq.mpr ⟨hx,r,s,hr,hs,?_⟩⟩
 intro y hy bO
 have h:=hf y hy bO
 rw[dE,dE,ha,hb]at h
 dsimp[bw,ch]
 linarith only[h]
lemma mJ(S:Fg af)(aF:af≃ₗ[ℝ] af)(i:Fin 8):
  ∀x∈dN S aF i,∀y∈dN S aF i,a4 aF i x y:=by
 intro x hx y hy
 obtain⟨GW,r,s,hr,hs,hx⟩:=rq.mp hx
 obtain⟨GX,r',s',sJ,v3,hy⟩:=rq.mp hy
 by_cases rZ:x=y
 ·simp[rZ,a4]
 have a6:=hx y (rq.mp GX).1 (Ne.symm rZ)
 have bt:=hy x (rq.mp GW).1 rZ
 change((_≤_)∧(_≤_))∨((_≤_)∧(_≤_))
 by_contra! h
 rcases le_total (bw aF i x).1 (bw aF i y).1 with H | H
 ·have H':=(h.1 H).le
  linarith[AE H hr,AE H' hs]
 ·have H':=(h.2 H).le
  linarith[AE H sJ,AE H' v3]
lemma oe(S:Fg af)(aF:af≃ₗ[ℝ] af):
  (aX S).card≤∑i:Fin 8,(dN S aF i).card:=
 (CO (oO S aF)).trans card_biUnion_le
lemma mK{α:Type*}(S:Fg α)(a b:α→ℝ)
  {C9:ℝ}(z0:∀i∈S,0≤a i*C9+b i):
  ∃D⊆S,D.card≤2∧∀x:ℝ,
   (∀i∈D,0≤a i*x+b i)→∀i∈S,0≤a i*x+b i:=by
 let rU (f g:α→ℝ):
   ∃D⊆S,D.card≤1∧∀x:ℝ,
    (∀i∈D,0≤f i*x+g i)→∀i∈S,0<f i→0≤f i*x+g i:=by
  let gk:=S.filter fun i=>0<f i
  by_cases h:gk.Nonempty
  ·obtain⟨i,hi,iJ⟩:=gk.exists_max_image (fun j=>-g j/f j) h
   obtain⟨GY,Da⟩:=rq.mp hi
   refine⟨{i},singleton_subset_iff.mpr GY,by simp,?_⟩
   intro x hx j hj Fh
   have hh:=iJ j (rq.mpr ⟨hj,Fh⟩)
   have hb:=hx i (mem_singleton_self _)
   have hm:-g i/f i≤x:=(div_le_iff₀ Da).mpr (by linarith)
   linarith[(div_le_iff₀ Fh).mp (hh.trans hm)]
  ·exact⟨∅,empty_subset _,by simp,fun _ _ i hi Da=>
    False.elim (h ⟨i,rq.mpr ⟨hi,Da⟩⟩)⟩
 obtain⟨L,hL,hl,uU⟩:=rU a b
 obtain⟨U,hU,hu,x9⟩:=rU (fun i=>-a i) b
 refine⟨L∪U,union_subset hL hU,(card_union_le L U).trans (by omega),?_⟩
 intro x hx i hi
 rcases lt_trichotomy (a i) 0 with Db | z1 | c1
 ·have hu:=x9 (-x) (fun j hj=>by simpa using hx j (mem_union_right _ hj))
   i hi (by simpa using Db)
  simpa using hu
 ·simpa[z1]using z0 i hi
 ·exact uU x (fun j hj=>hx j (mem_union_left _ hj)) i hi c1
structure aN where
 fj:ℝ
 iZ:ℝ
def aN.eval(f:aN)(x:ℝ):ℝ:=f.fj*x+f.iZ
def aN.sub(f g:aN):aN:=
 ⟨f.fj-g.fj,f.iZ-g.iZ⟩
lemma aN.vs (f g:aN)(x:ℝ):
  (f.sub g).eval x=f.eval x-g.eval x:=by
 unfold aN.sub aN.eval
 ring
def wM{α:Type*}(S:Fg α)(p5:α→aN)(j3:α→Bool)
  (l u:aN):Set af:=
 {p | l.eval (p 0)≤p 1∧p 1≤u.eval (p 0)∧∀i∈S,
  if j3 i then(p5 i).eval (p 0)≤l.eval (p 0)else u.eval (p 0)≤(p5 i).eval (p 0)}
lemma pz{α:Type*}(S:Fg α)(p5:α→aN)
  (j3:α→Bool)(l u:aN)(bO:(wM S p5 j3 l u).Nonempty):
  ∃D⊆S,D.card≤2∧∀R,D⊆R→R⊆S→
   wM R p5 j3 l u=wM S p5 j3 l u:=by
 let zl (i:α):=if j3 i then l.sub (p5 i)else(p5 i).sub u
 have tE (i:α) (x:ℝ):0≤(zl i).fj*x+(zl i).iZ↔
   (if j3 i then(p5 i).eval x≤l.eval x else u.eval x≤(p5 i).eval x):=by
  change 0≤(zl i).eval x↔_
  by_cases h:j3 i<;>simp[zl,h,aN.vs]
 obtain⟨p,hp⟩:=bO
 obtain⟨D,hD,hd,hI⟩:=mK S (fun i=>(zl i).fj)
  (fun i=>(zl i).iZ) (fun i hi=>(tE i _).mpr (hp.2.2 i hi))
 refine⟨D,hD,hd,?_⟩
 intro R zu Dc
 ext q
 constructor
 ·rintro⟨hL,hU,h⟩
  exact⟨hL,hU,fun j hj=>(tE j _).mp
   (hI (q 0) (fun i hi=>(tE i _).mpr (h i (zu hi))) j hj)⟩
 ·rintro⟨hL,hU,h⟩
  exact⟨hL,hU,fun i hi=>h i (Dc hi)⟩
def bV(u z:af):aN:=
 ⟨-(z 0-u 0)/(z 1-u 1),(z 0^2+z 1^2-u 0^2-u 1^2)/(2*(z 1-u 1))⟩
lemma vt(p z:af):
  Do p z^2=(p 0-z 0)^2+(p 1-z 1)^2:=by
 rw[EuclideanSpace.dist_sq_eq,Fin.sum_univ_two];simp[Real.dist_eq]
lemma ka{u z p:af}(bO:z 1≠u 1):
  Do p z≤Do p u↔
   if u 1<z 1 then(bV u z).eval (p 0)≤p 1
   else p 1≤(bV u z).eval (p 0):=by
 rw[←pow_le_pow_iff_left₀ (a:=Do p z) dist_nonneg dist_nonneg (by decide:2≠0),
   vt,vt]
 have hn:=sub_ne_zero.mpr bO
 have Fi:2*(z 1-u 1)*(bV u z).eval (p 0)=
    z 0^2+z 1^2-u 0^2-u 1^2-2*(z 0-u 0)*p 0:=by
  unfold bV aN.eval
  field_simp;ring
 split
 ·rename_i h
  conv_rhs=>rw[←mul_le_mul_iff_right₀ (a:=2*(z 1-u 1)) (by linarith),Fi]
  constructor<;>intro hh<;>nlinarith only[hh]
 ·rename_i h
  have iB:2*(z 1-u 1)<0:=by rcases lt_or_gt_of_ne bO with hh | hh<;>linarith
  conv_rhs=>rw[←mul_le_mul_iff_right₀ (a:=-(2*(z 1-u 1))) (by linarith)]
  constructor<;>intro hh<;>nlinarith only[hh,Fi]
def cQ(S:Fg af)(u:af)(lo:Bool):Fg (Option af):=
 insert none (((S.erase u).filter fun z=>decide (u 1<z 1)=lo).image some)
def bg(u:af)(aF:ℝ):Option af→aN
 | none=>⟨0,aF⟩
 | some z=>bV u z
def kb(S:Fg af)(u:af)(K:ℝ)(i j:Option af):Set af:=
 {p | -K≤(bg u (-K) i).eval (p 0)∧(bg u K j).eval (p 0)≤K∧
  p∈wM (S.erase u) (bV u) (fun z=>decide (u 1<z 1))
   (bg u (-K) i) (bg u K j)}
structure Piece where
 z2:af
 sS:Fg af
def iM(P S:Fg af)(K:ℝ)(u:af)(ij:Option af×Option af):Piece:=
 ⟨u,P.filter (·∈kb S u K ij.1 ij.2)⟩
def dj(P:Fg af)(K:ℝ)(S:Fg af):Fg Piece:=
 (S.biUnion fun u=>
   ((cQ S u true×ˢ cQ S u false).image (iM P S K u))).filter (fun d=>d.sS.Nonempty)
def bu(P:Fg af)(d:Piece):Fg af:=
 P.filter fun z=>∃p∈d.sS,Do p d.z2<Do p z
lemma lb{P S:Fg af}{K:ℝ}{d:Piece}(hd:d∈dj P K S):
  d.sS.Nonempty∧∃u∈S,∃i∈cQ S u true,∃j∈cQ S u false,
   iM P S K u (i,j)=d:=by
 obtain⟨h,hp⟩:=rq.mp hd
 obtain⟨u,hu,h⟩:=mem_biUnion.mp h
 obtain⟨⟨i,j⟩,ry,he⟩:=mem_image.mp h
 exact⟨hp,u,hu,i,(If.mp ry).1,j,(If.mp ry).2,he⟩
lemma km{P S:Fg af}{K:ℝ}{u:af}{i j:Option af}
  (hu:u∈S)(hi:i∈cQ S u true)(hj:j∈cQ S u false)
  (hn:(iM P S K u (i,j)).sS.Nonempty):iM P S K u (i,j)∈dj P K S:=
 rq.mpr ⟨mem_biUnion.mpr ⟨u,hu,mem_image.mpr ⟨(i,j),If.mpr ⟨hi,hj⟩,rfl⟩⟩,hn⟩
lemma mL{P S:Fg af}{K:ℝ}(gZ:I0 (fun z:af=>z 1) (S:Set af))
  {d:Piece}(hd:d∈dj P K S):Disjoint S (bu P d):=by
 obtain⟨_,u,hu,i,_,j,_,rfl⟩:=lb hd
 apply Finset.disjoint_left.mpr
 intro z hz hB
 obtain⟨p,hp,sT⟩:=(rq.mp hB).2
 obtain⟨_,_,hL,hU,h⟩:=(rq.mp hp).2
 change Do p u<Do p z at sT
 by_cases he:z=u
 ·simp[he]at sT
 have hn:=gZ.ne hz hu he
 have H:=h z (mem_erase_of_ne_of_mem he hz)
 apply sT.not_ge
 apply(ka hn).mpr
 by_cases hy:u 1<z 1
 ·simp[hy]at H⊢
  exact H.trans hL
 ·simp[hy]at H⊢
  exact hU.trans H
lemma kM{S:Fg af}{u:af}{lo:Bool}{i:Option af}
  (hi:i∈cQ S u lo):∃D⊆S,D.card≤1∧∀R,D⊆R→i∈cQ R u lo:=by
 cases i with
 | none=>exact⟨∅,empty_subset _,by simp,fun _ _=>mem_insert_self ..⟩
 | some z=>
  have hm:z∈S∧z≠u∧decide (u 1<z 1)=lo:=by
   simpa[cQ,and_comm,and_left_comm,and_assoc]using hi
  refine⟨{z},singleton_subset_iff.mpr hm.1,by simp,?_⟩
  intro R hR
  simp[cQ,hm.2.1,hm.2.2,hR (mem_singleton_self _)]
lemma oP{P S:Fg af}{K:ℝ}{d:Piece}(hd:d∈dj P K S):
  ∃D⊆S,D.card≤5∧∀R,D⊆R→R⊆S→d∈dj P K R:=by
 obtain⟨bO,u,hu,i,hi,j,hj,he⟩:=lb hd
 subst d
 obtain⟨p,hp⟩:=bO
 obtain⟨_,_,z3⟩:=(rq.mp hp).2
 obtain⟨D,hD,hd,mn⟩:=pz _ _ _ _ _ ⟨p,z3⟩
 obtain⟨I,hI,BH,ya⟩:=kM hi
 obtain⟨J,hJ,qu,yb⟩:=kM hj
 let E:=insert u ((D∪I)∪J)
 have hs:D⊆S:=hD.trans (erase_subset ..)
 refine⟨E,insert_subset hu (union_subset (union_subset hs hI) hJ),?_,?_⟩
 ·have h1:=card_union_le D I
  have h2:=card_union_le (D∪I) J
  dsimp[E]
  have h3:=card_insert_le u ((D∪I)∪J)
  omega
 intro R BI Dc
 have GZ:u∈R:=BI (mem_insert_self ..)
 have G0:D⊆R.erase u:=fun z hz=>
  mem_erase_of_ne_of_mem (mem_erase.mp (hD hz)).1 (BI (by simp[E,hz]))
 have sU:=mn (R.erase u) G0 (erase_subset_erase u Dc)
 have eq:iM P R K u (i,j)=iM P S K u (i,j):=by
  apply AP (Piece.mk u)
  change P.filter (·∈kb R u K i j)=P.filter (·∈kb S u K i j)
  apply filter_congr
  intro z _
  simp only[kb,Set.mem_ofPred_eq,sU]
 rw[←eq]
 exact km GZ (ya R fun z hz=>BI (by simp[E,hz]))
  (yb R fun z hz=>BI (by simp[E,hz])) (eq▸⟨p,hp⟩)
lemma r8(P S:Fg af)(K:ℝ)
  (gZ:I0 (fun z:af=>z 1) (S:Set af))(hs:S.Nonempty)
  {p:af}(hp:p∈P)(wa:-K≤p 1)(x8:p 1≤K):
  ∃d∈dj P K S,p∈d.sS:=by
 obtain⟨u,hu,z4⟩:=S.exists_max_image (Do p) hs
 let L:=cQ S u true
 let U:=cQ S u false
 have hL:none∈L:=mem_insert_self ..
 have hU:none∈U:=mem_insert_self ..
 let lo (i:Option af):=(bg u (-K) i).eval (p 0)
 let hi (i:Option af):=(bg u K i).eval (p 0)
 obtain⟨i,z5,iJ⟩:=L.exists_max_image lo ⟨none,hL⟩
 obtain⟨j,Fj,mv⟩:=U.exists_min_image hi ⟨none,hU⟩
 have vu {z:af} (hz:z∈S.erase u):=(ka (p:=p)
  (gZ.ne (mem_of_mem_erase hz) hu (mem_erase.mp hz).1)).mp (z4 z (mem_of_mem_erase hz))
 have lo_ok (a:Option af) (ha:a∈L):lo a≤p 1:=by
  cases a with
  | none=>simpa[lo,bg,aN.eval]using wa
  | some z=>
   have h:z∈S.erase u∧u 1<z 1:=by simpa[L,cQ]using ha
   simpa[lo,bg,h.2]using vu h.1
 have z6 (a:Option af) (ha:a∈U):p 1≤hi a:=by
  cases a with
  | none=>simpa[hi,bg,aN.eval]using x8
  | some z=>
   have h:z∈S.erase u∧¬u 1<z 1:=by simpa[U,cQ]using ha
   simpa[hi,bg,h.2]using vu h.1
 have tF:p∈(iM P S K u (i,j)).sS:=by
  apply rq.mpr ⟨hp,?_⟩
  refine⟨by simpa[lo,bg,aN.eval]using iJ none hL,
   by simpa[hi,bg,aN.eval]using mv none hU,
   lo_ok i z5,z6 j Fj,?_⟩
  intro z hz
  by_cases h:u 1<z 1
  ·simp[h]
   exact iJ (some z) (by simp[L,cQ,h,(mem_erase.mp hz).1,(mem_erase.mp hz).2])
  ·simp[h]
   exact mv (some z) (by simp[U,cQ,le_of_not_gt h,(mem_erase.mp hz).1,(mem_erase.mp hz).2])
 exact⟨_,km hu z5 Fj ⟨p,tF⟩,tF⟩
end ao
namespace ao
open Classical Finset
universe u
def ld(X s:Fg ℝ):Prop:=
 s⊆X∧∀a∈s,∀b∈s,∀x∈X,a≤x→x≤b→x∈s
lemma pA{α β:Type u}(X:Fg ℝ)(L:Fg α)(U:Fg β)
  (A:α→Fg ℝ)(B:β→Fg ℝ)(k:ℕ)
  (hA:∀i∈L,ld X (A i))(hB:∀j∈U,ld X (B j))
  (G1:∀x∈X,(L.filter (x∈A ·)).card≤k)
  (G3:∀x∈X,(U.filter (x∈B ·)).card≤k):
  ((L ×ˢ U).filter (fun p => ((A p.1) ∩ (B p.2)).Nonempty)).card ≤
    k*(L.card+U.card):=by
 let left (s:Fg ℝ):=if h:s.Nonempty then s.min' h else 0
 have oQ {s:Fg ℝ} (hs:s.Nonempty):left s∈s:=by simpa[left,hs]using min'_mem s hs
 have t3 {s:Fg ℝ} {x:ℝ} (hx:x∈s):left s≤x:=by
  simp only[left,dif_pos (show s.Nonempty from⟨x,hx⟩)]
  exact min'_le _ _ hx
 let S:=(L×ˢ U).filter (fun p=>((A p.1)∩(B p.2)).Nonempty)
 let Q:=S.filter (fun p=>left (B p.2)≤left (A p.1))
 let R:=S\Q
 have hQ (i:α):Q.filter (fun p=>p.1=i)⊆
   {i}×ˢ U.filter (left (A i)∈B ·):=by
  rintro⟨i',j⟩ hh
  obtain⟨hQ,he⟩:=rq.mp hh
  change i'=i at he
  subst i'
  obtain⟨hS,pq⟩:=rq.mp hQ
  obtain⟨Dd,x,hx⟩:=rq.mp hS
  obtain⟨hi,hj⟩:=If.mp Dd
  obtain⟨z7,yc⟩:=mem_inter.mp hx
  have hl:=oQ (show(A i).Nonempty from⟨_,z7⟩)
  refine If.mpr ⟨mem_singleton_self _,rq.mpr ⟨hj,?_⟩⟩
  exact(hB j hj).2 _ (oQ ⟨_,yc⟩) _ yc _ ((hA i hi).1 hl) pq (t3 z7)
 have hR (j:β):R.filter (fun p=>p.2=j)⊆
   L.filter (left (B j)∈A ·)×ˢ {j}:=by
  rintro⟨i,j'⟩ hh
  obtain⟨hR,he⟩:=rq.mp hh
  change j'=j at he
  subst j'
  obtain⟨hS,De⟩:=mem_sdiff.mp hR
  have pq:left (A i)≤left (B j):=
   le_of_not_ge (fun hh=>De (rq.mpr ⟨hS,hh⟩))
  obtain⟨Dd,x,hx⟩:=rq.mp hS
  obtain⟨hi,hj⟩:=If.mp Dd
  obtain⟨z7,yc⟩:=mem_inter.mp hx
  have hl:=oQ (show(B j).Nonempty from⟨_,yc⟩)
  refine If.mpr ⟨rq.mpr ⟨hi,?_⟩,mem_singleton_self _⟩
  exact(hA i hi).2 _ (oQ ⟨_,z7⟩) _ z7 _ ((hB j hj).1 hl) pq (t3 yc)
 have M {ι:Type u} (I:Fg ι) (W:ι→Fg ℝ) (hw:∀i∈I,ld X (W i))
   (hm:∀x∈X,(I.filter (x∈W ·)).card≤k) (x:ℝ):
   (I.filter (x∈W ·)).card≤k:=by
  by_cases hx:x∈X
  ·exact hm x hx
  have he:I.filter (x∈W ·)=∅:=eq_empty_iff_forall_notMem.mpr (fun i hi=>by
   obtain⟨Df,G4⟩:=rq.mp hi
   exact hx ((hw i Df).1 G4))
  simp[he]
 have Dg:Q.card≤L.card*k:=by
  rw[card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=L)
   (fun p hp=>(If.mp (rq.mp (rq.mp hp).1).1).1)]
  calc
   _≤∑_i∈L,k:=AC fun i _=>(CO (hQ i)).trans
    (by simpa using M U B hB G3 (left (A i)))
   _=_:=by simp
 have vv:R.card≤U.card*k:=by
  rw[card_eq_sum_card_fiberwise (f:=Prod.snd) (t:=U)
   (fun p hp=>(If.mp (rq.mp (mem_sdiff.mp hp).1).1).2)]
  calc
   _≤∑_i∈U,k:=AC fun j _=>(CO (hR j)).trans
    (by simpa using M L A hA G1 (left (B j)))
   _=_:=by simp
 have pc:=card_sdiff_add_card_eq_card (H4 (fun p=>left (B p.2)≤left (A p.1)) S)
 change R.card+Q.card=S.card at pc
 change S.card≤_
 rw[←pc,mul_add,mul_comm k L.card,mul_comm k U.card]
 omega
end ao
section
open Classical Finset
def ek(P:Fg af)(x a:af):ℝ:=
 if(br P x (Do x a)).card=3 then 0 else 1
lemma jI{P Q H:Fg af}(hg:ai P)
  (hQ:Q⊆P)(hH:∀x∈Q,∀a∈Q.erase x,br P x (Do x a)⊆Q∪H):
  ah Q≤ah P+3*Q.card*H.card:=by
 have uX {x a:af} (hx:x∈Q) (ha:a∈Q.erase x):
   ek Q x a≤ek P x a+∑y∈H,(if Do x a=Do x y then(1:ℝ)else 0):=by
  have hn:0≤∑y∈H,(if Do x a=Do x y then(1:ℝ)else 0):=
   sum_nonneg fun _ _=>by positivity
  by_cases G5:(br P x (Do x a)).card=3
  ·by_cases xk:∃y∈H,Do x a=Do x y
   ·obtain⟨y,hy,he⟩:=xk
    have h1:=single_le_sum (s:=H)
     (f:=fun z=>if Do x a=Do x z then(1:ℝ)else 0)
     (fun z _=>by positivity) hy
    have hi:(if Do x a=Do x y then(1:ℝ)else 0)=1:=by simp[he]
    rw[hi]at h1
    unfold ek
    split_ifs<;>linarith
   ·have hF:br Q x (Do x a)=br P x (Do x a):=by
     ext y
     simp only[br,rq,mem_erase]
     constructor
     ·rintro⟨⟨bO,hm⟩,hd⟩;exact⟨⟨bO,hQ hm⟩,hd⟩
     ·rintro⟨⟨bO,hm⟩,hd⟩
      have ht:=hH x hx a ha (show y∈br P x (Do x a)from
       rq.mpr ⟨mem_erase.mpr ⟨bO,hm⟩,hd⟩)
      exact⟨⟨bO,(mem_union.mp ht).resolve_right (fun hy=>xk ⟨y,hy,hd.symm⟩)⟩,hd⟩
    simp[ek,hF,G5]
  ·unfold ek;split_ifs<;>linarith
 have r9 {x:af} (y:af):
   (∑a∈Q.erase x,if Do x a=Do x y then(1:ℝ)else 0)≤3:=by
  rw[←sum_filter]
  simp only[sum_const,nsmul_one]
  exact_mod_cast(CO (show(Q.erase x).filter (fun a=>Do x a=Do x y)⊆
   br P x (Do x y)from filter_subset_filter _ (erase_subset_erase x hQ))).trans
   (iC hg x (Do x y))
 have pa (x:af) (hx:x∈Q):
   ∑a∈Q.erase x,ek Q x a≤∑a∈P.erase x,ek P x a+3*H.card:=by
  calc
   _≤∑a∈Q.erase x,(ek P x a+∑y∈H,if Do x a=Do x y then(1:ℝ)else 0):=
    AC fun a ha=>uX hx ha
   _=(∑a∈Q.erase x,ek P x a)+∑y∈H,∑a∈Q.erase x,if Do x a=Do x y then(1:ℝ)else 0:=by
    rw[IW,sum_comm (s:=Q.erase x) (t:=H)]
   _≤_:=by
    apply add_le_add
    ·exact I5 (erase_subset_erase x hQ) (fun a _ _=>by unfold ek;positivity)
    ·exact(AC fun y (_:y∈H)=>r9 y).trans (by simp;ring_nf;rfl)
 change(∑x∈Q,∑a∈Q.erase x,ek Q x a)≤(∑x∈P,∑a∈P.erase x,ek P x a)+_
 calc
  _≤∑x∈Q,((∑a∈P.erase x,ek P x a)+3*H.card):=AC pa
  _=(∑x∈Q,∑a∈P.erase x,ek P x a)+3*Q.card*H.card:=by
   rw[IW];simp;ring
  _≤_:=by
   apply add_le_add_left
   apply I5 hQ
   exact fun x _ _=>sum_nonneg fun a _=>by unfold ek;positivity
lemma iN(P:Fg af)(hg:ai P)
  (z:af)(r:ℝ):
  let Q:=P.filter (fun x=>Do x z≤r)
  let H:=P.filter (fun x=>r<Do x z∧Do x z≤3*r)
  ah Q≤ah P+3*Q.card*H.card:=by
 dsimp only
 apply jI hg (H4 _ _)
 intro x hx a ha y hy
 obtain⟨_,Bw⟩:=rq.mp hx
 obtain⟨_,haz⟩:=rq.mp (mem_of_mem_erase ha)
 obtain⟨Fk,hd⟩:=rq.mp hy
 have G6:Do y z≤3*r:=by
  have h:=dist_triangle y x z
  have h':=dist_triangle x z a
  rw[dist_comm y x,hd]at h
  rw[dist_comm z a]at h'
  linarith
 by_cases he:Do y z≤r
 ·exact mem_union_left _ (rq.mpr ⟨mem_of_mem_erase Fk,he⟩)
 ·exact mem_union_right _ (rq.mpr ⟨mem_of_mem_erase Fk,lt_of_not_ge he,G6⟩)
end
section
open Classical Filter Finset MeasureTheory Metric Set
open scoped ENNReal Topology
lemma kN(μ:Me af)[I4 μ]:
  ∀ᵐ a∂μ,∃c:ℝ,0<c∧∀ᶠ r in 𝓝[>] (0:ℝ),
   c*r^2≤μ.real (IU a r):=by
 filter_upwards [Besicovitch.ae_tendsto_rnDeriv volume μ,Measure.rnDeriv_lt_top volume μ,
  μ.support_mem_ae]with a Dh Di ha
 let K:=(volume.rnDeriv μ a).toReal+1
 have hK:0<K:=by dsimp[K];positivity
 refine⟨Real.pi/K,div_pos Real.pi_pos hK,?_⟩
 have conv:=(ENNReal.continuousAt_toReal Di.ne).tendsto.comp Dh
 have z8:=conv.eventually_le_const (show(volume.rnDeriv μ a).toReal<K by dsimp[K];linarith)
 filter_upwards [z8,self_mem_nhdsWithin]with r hh hr
 have sJ:0<r:=hr
 have c1:0<μ.real (IU a r):=ENNReal.toReal_pos
  ((μ.mem_support_iff_forall a).mp ha _ (closedBall_mem_nhds _ sJ)).ne' (I2 _ _)
 change(volume (IU a r)/μ (IU a r)).toReal≤K at hh
 rw[EuclideanSpace.volume_closedBall_fin_two,ENNReal.toReal_div,ENNReal.toReal_mul,
  ENNReal.toReal_pow,ENNReal.toReal_ofReal sJ.le,ENNReal.toReal_ofReal Real.pi_pos.le]at hh
 have div:=(div_le_iff₀ c1).mp hh
 apply(mul_le_mul_iff_left₀ hK).mp
 calc
  _=r^2*Real.pi:=by field_simp
  _≤_:=by simpa only[mul_comm K]using div
def d3(μ:Me af)(a:af)(R:ℝ):Prop:=
 0<R∧∀j:ℕ,μ.real (IU a ((2:ℝ)^j*R))≤
  ((2:ℝ)^j)^3*μ.real (IU a R)
lemma nt(μ:Me af)[I4 μ](a:af){c:ℝ}(hc:0<c)
  (j3:∀ᶠ r in 𝓝[>] (0:ℝ),c*r^2≤μ.real (IU a r))
  {ε:ℝ}(rr:0<ε):∃R,R<ε∧d3 μ a R:=by
 let P:=fun n:ℕ=>(2:ℝ)^n
 let R:=fun n=>(P n)⁻¹
 let b:=fun n=>μ.real (IU a (R n))
 let f:=fun n=>b n*(P n)^3
 have rE (n):0<P n:=by dsimp[P];positivity
 have z9 (n):0<R n:=inv_pos.mpr (rE n)
 have Fl:Te P AB AB:=tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
 have wN:Te R AB (𝓝[>] 0):=tendsto_nhdsWithin_iff.mpr
  ⟨tendsto_inv_atTop_zero.comp Fl,Eventually.of_forall z9⟩
 have Dk:∀M:ℝ,∃n,M<f n:=by
  intro M
  obtain⟨n,a6,bt⟩:=((wN.eventually j3).and (Fl.eventually (eventually_gt_atTop (M/c)))).exists
  change c*(P n)⁻¹^2≤b n at a6
  have hx:=H3 a6 (pow_nonneg (rE n).le 3)
  have hs:c*(P n)⁻¹^2*(P n)^3=c*P n:=by field_simp
  rw[hs]at hx
  exact⟨n,((div_lt_iff₀ hc).mp bt).trans_le (by simpa only[mul_comm c]using hx)⟩
 obtain⟨tG,pX⟩:=(wN.mono_right nhdsWithin_le_nhds).eventually_lt_const rr |>.exists
 let M:=μ.real Set.univ
 have bm (n):b n≤M:=measureReal_mono (subset_univ _)
 obtain⟨n,hn⟩:=Dk (M*(P tG)^3)
 obtain⟨k,hk,Aa⟩:=exists_max_image (range (n+1)) f (by simp)
 have iJ:M*(P tG)^3<f k:=hn.trans_le (Aa n (by simp))
 have Dl:tG<k:=by
  by_contra! h
  have hp:P k≤P tG:=pow_le_pow_right₀ (by norm_num) h
  exact iJ.not_ge (mul_le_mul (bm k) (pow_le_pow_left₀ (rE k).le hp 3)
   (pow_nonneg (rE k).le 3) ENNReal.toReal_nonneg)
 have cy:M≤f k:=by
  have hp:1≤(P tG)^3:=one_le_pow₀ (one_le_pow₀ (by norm_num:(1:ℝ)≤2))
  exact(le_mul_of_one_le_right ENNReal.toReal_nonneg hp).trans iJ.le
 have dq:R k≤R tG:=(inv_le_inv₀ (rE k) (rE tG)).mpr (pow_le_pow_right₀ (by norm_num) Dl.le)
 refine⟨R k,dq.trans_lt pX,z9 k,?_⟩
 intro j
 by_cases hj:j≤k
 ·let l:=k-j
  have he:l+j=k:=Nat.sub_add_cancel hj
  have ph:P k=P l*P j:=by change(2:ℝ)^k=2^l*2^j;rw[←pow_add,he]
  have yd:(2:ℝ)^j*R k=R l:=by
   change P j*(P k)⁻¹=(P l)⁻¹;rw[ph];field_simp[(rE l).ne',(rE j).ne']
  have sa:=Aa l (mem_range.mpr (by dsimp[l];have:=mem_range.mp hk;omega))
  rw[yd]
  change b l≤(P j)^3*b k
  apply(mul_le_mul_iff_left₀ (pow_pos (rE l) 3)).mp
  change b l*(P l)^3≤b k*(P k)^3 at sa
  rw[ph]at sa
  nlinarith only[sa]
 ·have hp:P k≤P j:=pow_le_pow_right₀ (by norm_num) (le_of_lt (lt_of_not_ge hj))
  exact(measureReal_mono (subset_univ _):μ.real _≤M).trans (cy.trans (by
   change b k*(P k)^3≤(P j)^3*b k
   rw[mul_comm]
   exact H3 (pow_le_pow_left₀ (rE k).le hp 3) ENNReal.toReal_nonneg))
lemma og(μ:Me af)[I4 μ]
  {H:Set af}(hH:Ms H)(eE:μ H≠0):
  ∃a∈H,∀M ε:ℝ,0<M→0<ε→∃R,d3 μ a R∧
   0<μ.real (IU a R)∧
   μ.real (IU a (M*R)\H)≤ε*μ.real (IU a (M*R)):=by
 have ae:=Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet μ hH.compl
 have ye:∀ᵐ x∂μ,x∈μ.support:=μ.support_mem_ae
 have Dm:=((kN μ).and (ye.and ae)).filter_mono
  (ae_mono (μ.restrict_le_self (s:=H)))
 obtain⟨a,ha,⟨c,hc,Ac⟩,vw,BJ⟩:=Measure.exists_mem_of_measure_ne_zero_of_ae eE Dm
 simp[ha]at BJ
 have t4 (r) (hr:0<r):0<μ.real (IU a r):=ENNReal.toReal_pos
  ((μ.mem_support_iff_forall a).mp vw _ (closedBall_mem_nhds _ hr)).ne' (I2 _ _)
 refine⟨a,ha,?_⟩
 intro M ε hM rr
 have conv:=(ENNReal.continuousAt_toReal (by simp:(0:ℝ≥0∞)≠⊤)).tendsto.comp BJ
 have Ae:=conv.eventually_le_const (by simpa only[ENNReal.toReal_zero]using rr)
 obtain⟨b,hb,inside⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp Ae
 obtain⟨R,hR,rec⟩:=nt μ a hc Ac (div_pos hb hM)
 refine⟨R,rec,t4 _ rec.1,?_⟩
 have hr:0<M*R:=mul_pos hM rec.1
 have hi:=inside (show M*R∈Ioo 0 b from⟨hr,by linarith only[(lt_div_iff₀ hM).mp hR]⟩)
 change(μ (Hᶜ∩IU a (M*R))/μ (IU a (M*R))).toReal≤ε at hi
 rw[ENNReal.toReal_div]at hi
 have hs:Hᶜ∩IU a (M*R)=IU a (M*R)\H:=by ext;simp[and_comm]
 rw[hs]at hi
 exact(div_le_iff₀ (t4 _ hr)).mp hi
end
section
open Classical Finset Set
def gH(P:Fg af)(o:af)(R:ℝ):=P.filter (fun p=>Do p o≤R)
lemma lf(P:Fg af)(k:ℕ):
  IsClosed {p:af×ℝ | k≤(gH P p.1 p.2).card}:=by
 let qO (S:Fg af):={p:af×ℝ | ∀x∈S,Do x p.1≤p.2}
 have hf (S:Fg af):IsClosed (qO S):=by
  change IsClosed {p:af×ℝ | ∀x∈S,Do x p.1≤p.2}
  simp only[Set.ofPred_forall]
  exact isClosed_iInter fun x=>isClosed_iInter fun _=>
   isClosed_le (continuous_const.dist IZ) I3
 have he:{p:af×ℝ | k≤(gH P p.1 p.2).card}=
   ⋃S∈P.powersetCard k,qO S:=by
  ext p
  simp only[Set.mem_ofPred_eq,Set.mem_iUnion]
  constructor
  ·intro h
   obtain⟨S,hS⟩:=powersetCard_nonempty.mpr h
   obtain⟨hs,hc⟩:=mem_powersetCard.mp hS
   exact⟨S,mem_powersetCard.mpr ⟨hs.trans (H4 ..),hc⟩,
    fun x hx=>(rq.mp (hs hx)).2⟩
  ·rintro⟨S,hS,hs⟩
   obtain⟨dh,hc⟩:=mem_powersetCard.mp hS
   rw[←hc]
   exact CO fun x hx=>rq.mpr ⟨dh hx,hs x hx⟩
 rw[he]
 exact(P.powersetCard k).finite_toSet.isClosed_biUnion (fun S _=>hf S)
lemma lg(P:Fg af)(k:ℕ)(hk:2≤k)(hP:k≤P.card):
  ∃o:af,∃R:ℝ,0<R∧k≤(gH P o R).card∧
   ∀c r,k≤(gH P c r).card→R≤r:=by
 have bO:P.Nonempty:=card_pos.mp (by omega)
 obtain⟨z,hz,Fm⟩:=P.exists_max_image (fun x=>Do x 0) bO
 let U:=Do z 0
 have hu:0≤U:=dist_nonneg
 let G7:=IU (0:af) (2*U)×ˢ Set.Icc 0 U
 let K:=G7∩{p:af×ℝ | k≤(gH P p.1 p.2).card}
 have wO:gH P 0 U=P:=filter_eq_self.mpr Fm
 have gn:((0:af),U)∈K:=
  ⟨⟨Metric.mem_closedBall.mpr (by simpa using (by linarith : 0 ≤ 2*U)), hu,le_rfl⟩,
    by change k≤(gH P 0 U).card;rwa[wO]⟩
 have vx:IsCompact K:=
  ((isCompact_closedBall _ _).prod isCompact_Icc).inter_right (lf P k)
 obtain⟨⟨o,R⟩,fH,mv⟩:=vx.exists_isMinOn ⟨_,gn⟩ I3.continuousOn
 have hc:k≤(gH P o R).card:=fH.2
 have hR:0<R:=by
  obtain⟨a,ha,b,hb,dE⟩:=(one_lt_card (s:=gH P o R)).mp (by omega)
  have tU:=(rq.mp ha).2
  have sC:=(rq.mp hb).2
  have:=dist_triangle_right a b o
  linarith[dist_pos.mpr dE]
 refine⟨o,R,hR,hc,fun c r x2=> ?_⟩
 have hRU:R≤U:=fH.1.2.2
 by_cases hr:r≤U
 ·obtain⟨a,ha⟩:=(card_pos (s:=gH P c r)).mp (by omega)
  obtain⟨Dn,G8⟩:=rq.mp ha
  have fZ:Do c 0≤2*U:=by
   linarith[dist_triangle_left c 0 a,dist_comm a c,dist_comm a 0,Fm a Dn]
  have Af:0≤r:=le_trans dist_nonneg G8
  exact mv (show(c,r)∈K from⟨⟨fZ,Af,hr⟩,x2⟩)
 ·linarith
end
section
open AffineSubspace Classical EuclideanGeometry Finset
lemma lS{a b c:af}(h:¬Collinear ℝ ({a,b,c}:Set af)):
  ∃o:af,Do o a=Do o b∧Do o a=Do o c:=by
 let T:Affine.Simplex ℝ af 2:=⟨![a,b,c],affineIndependent_iff_not_collinear_set.mpr h⟩
 have h0:Do T.circumcenter a=T.circumradius:=T.dist_circumcenter_eq_circumradius' 0
 have h1:Do T.circumcenter b=T.circumradius:=T.dist_circumcenter_eq_circumradius' 1
 have h2:Do T.circumcenter c=T.circumradius:=T.dist_circumcenter_eq_circumradius' 2
 exact⟨_,h0.trans h1.symm,h0.trans h2.symm⟩
lemma jJ{P:Fg af}(h:ai P)
  {a b c d:af}(ha:a∈P)(hb:b∈P)(hc:c∈P)(hd:d∈P)
  (dE:a≠b)(rp:a≠c)(BK:a≠d)(ps:b≠c)(BL:b≠d)(tv:c≠d)
  (cF:perpBisector a b=perpBisector c d):Collinear ℝ ({a,b,c,d}:Set af):=by
 have h4 (o:af) (a6:Do o a=Do o b) (bt:Do o a=Do o c)
   (fh:Do o c=Do o d):False:=by
  have hs:({a,b,c,d}:Fg af)⊆P.filter (fun z=>Do o z=Do o a):=by
   intro z hz
   simp only[mem_insert,mem_singleton]at hz
   rcases hz with rfl | rfl | rfl | rfl
   ·exact rq.mpr ⟨ha,rfl⟩
   ·exact rq.mpr ⟨hb,a6.symm⟩
   ·exact rq.mpr ⟨hc,bt.symm⟩
   ·exact rq.mpr ⟨hd,(bt.trans fh).symm⟩
  have d1:=(CO hs).trans (h o (Do o a))
  simp[dE,rp,BK,ps,BL,tv]at d1
 have ux (o:af) (a6:Do o a=Do o b):Do o c=Do o d:=by
  apply mem_perpBisector_iff_dist_eq.mp
  rw[←cF];exact mem_perpBisector_iff_dist_eq.mpr a6
 have uv:Collinear ℝ ({a,b,c}:Set af):=by
  by_contra hn
  obtain⟨o,a6,bt⟩:=lS hn
  exact h4 o a6 bt (ux o a6)
 have xc:Collinear ℝ ({a,b,d}:Set af):=by
  by_contra hn
  obtain⟨o,a6,bt⟩:=lS hn
  have fh:=ux o a6
  exact h4 o a6 (bt.trans fh.symm) fh
 have h':=(uv.collinear_insert_iff_of_ne (p₁:=d) (by simp:a∈_) (by simp:b∈_) dE)
 have zq:({d,a,b}:Set af)={a,b,d}:=by
  ext z;simp only[Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor<;>rintro(h|h|h)<;>simp[h]
 have Dp:({d,a,b,c}:Set af)={a,b,c,d}:=by
  ext z;simp only[Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor<;>rintro(h|h|h|h)<;>simp[h]
 rw[zq,Dp]at h'
 exact h'.mpr xc
end
namespace ao
open AffineSubspace Classical EuclideanGeometry Finset Set
lemma lV{S:Fg af}(hs:aB S)
  (hn:3≤S.card){u v x:af}(hu:u∈S)(hv:v∈S)(bO:u≠v)
  (hx:x∈aO S u)(sG:x∈aO S v):
  ∃y,f5 S y∧y∈aO S u∧y∈aO S v:=by
 let Q:=(S.erase u).erase v
 have wK:=mem_erase_of_ne_of_mem bO.symm hv
 have hQ:Q.Nonempty:=by
  apply card_pos.mp
  rw[show Q=_ from rfl,card_erase_of_mem wK,card_erase_of_mem hu]
  omega
 obtain⟨w,hw⟩:=id hQ
 obtain⟨G9,Ha,Hb⟩:w≠v∧w≠u∧w∈S:=by simpa[Q,and_assoc]using hw
 have Hc:=hs _ hu _ hv _ Hb bO Ha.symm G9.symm
 let T:Affine.Simplex ℝ af 2:=⟨![u,v,w],affineIndependent_iff_not_collinear_set.mpr Hc⟩
 let z:=T.circumcenter
 have Fn:Do z u=T.circumradius:=T.dist_circumcenter_eq_circumradius' 0
 have Hd:Do z v=T.circumradius:=T.dist_circumcenter_eq_circumradius' 1
 have He:Do z w=T.circumradius:=T.dist_circumcenter_eq_circumradius' 2
 let f (p:af):=Q.sup' hQ (Do p)
 have hf:IV f:=Continuous.finset_sup'_apply hQ fun _ _=>continuous_id.dist continuous_const
 have yf (p:af):p∈perpBisector u v↔Do p u=Do p v:=mem_perpBisector_iff_dist_eq
 have yc:=(yf x).mpr ((sG u hu).antisymm (hx v hv))
 have zi:=(yf z).mpr (Fn.trans Hd.symm)
 have Hf:f x≤Do x u:=sup'_le hQ _ (fun a ha=>hx a (mem_of_mem_erase (mem_of_mem_erase ha)))
 have Hg:Do z u≤f z:=by rw[Fn,←He];exact le_sup' (Do z) hw
 obtain⟨y,hy,he⟩:=(perpBisector u v).convex.isPreconnected.intermediate_value₂
  yc zi hf.continuousOn (continuous_id.dist continuous_const).continuousOn Hf Hg
 obtain⟨a,ha,zL⟩:=exists_mem_eq_sup' hQ (Do y)
 obtain⟨Hh,Hi,Dq⟩:a≠v∧a≠u∧a∈S:=by simpa[Q,and_assoc]using ha
 have vn:=(yf y).mp hy
 have Hj:Do y a=Do y u:=zL.symm.trans he
 have hF:y∈aO S u:=by
  intro b hb
  by_cases rR:b=u
  ·simp[rR]
  by_cases wK:b=v
  ·simpa[wK]using vn.ge
  exact(le_sup' (Do y) (mem_erase_of_ne_of_mem wK (mem_erase_of_ne_of_mem rR hb))).trans he.le
 have hV:y∈aO S v:=fun b hb=>(hF b hb).trans_eq vn
 exact⟨y,⟨u,hu,v,hv,a,Dq,bO,Hh.symm,Hi.symm,hF,hV,fun b hb=>(hF b hb).trans_eq Hj.symm⟩,
  hF,hV⟩
def dC (S:Fg af):Fg (af×af):=
 (S×ˢ S).filter (fun p=>p.1≠p.2∧∃x,x∈aO S p.1∧x∈aO S p.2)
lemma mM(S:Fg af)(hs:aB S)(hc:ai S)
  (hn:3≤S.card)(hp:I0 (fun x:af=>x 0) (S:Set af)):
  (dC S).card≤18*(aX S).card:=by
 let A:=dC S
 have ext (q:af×af) (hq:q∈A):
   ∃x,f5 S x∧x∈aO S q.1∧x∈aO S q.2:=by
  obtain⟨hm,bO,x,a6,bt⟩:=rq.mp hq
  exact lV hs hn (If.mp hm).1 (If.mp hm).2 bO a6 bt
 let C (q:af×af):=if h:q∈A then(ext q h).choose else 0
 have hC (q:af×af) (hq:q∈A):
   f5 S (C q)∧C q∈aO S q.1∧C q∈aO S q.2:=by
  simpa[C,hq]using(ext q hq).choose_spec
 let V:=A.image C
 have hV:=oM S V hp (fun x hx=>by
  obtain⟨q,hq,rfl⟩:=mem_image.mp hx;exact(hC q hq).1)
 have yg:S.Nonempty:=card_pos.mp (by omega)
 let pa (x:af):=S.filter fun z=>Do x z=S.sup' yg (Do x)
 have qP (x:af):(pa x).card≤3:=hc x _
 have fH {x z:af} (h:x∈aO S z) (hz:z∈S):z∈pa x:=by
  exact rq.mpr ⟨hz,(le_sup' (Do x) hz).antisymm (sup'_le yg _ h)⟩
 have Hl (x:af):A.filter (C ·=x)⊆pa x×ˢ pa x:=by
  intro q hq
  obtain⟨hA,he⟩:=rq.mp hq
  rw[←he]
  obtain⟨hm,_⟩:=rq.mp hA
  exact If.mpr ⟨fH (hC q hA).2.1 (If.mp hm).1,
   fH (hC q hA).2.2 (If.mp hm).2⟩
 calc
  A.card=∑x∈V,(A.filter (C ·=x)).card:=card_eq_sum_card_fiberwise (fun _ h=>mem_image_of_mem _ h)
  _≤∑_x∈V,9:=AC fun x _=>(CO (Hl x)).trans
   (by rw[card_product];exact Nat.mul_le_mul (qP x) (qP x))
  _≤_:=by simp;omega
end ao
namespace ao
open Classical Finset Set
def ng(P S:Fg af)(u:af):Fg ℝ:=
 (P.filter (·∈aO S u)).image (fun p=>p 0)
def cy(u:af)(K:ℝ)(lo:Bool)(i:Option af):aN:=
 if lo then bg u (-K) i else
  ⟨-(bg u K i).fj,-(bg u K i).iZ⟩
lemma g0(u:af)(K:ℝ)(i:Option af)(x:ℝ):
  (cy u K false i).eval x=-(bg u K i).eval x:=by
 simp[cy,aN.eval];ring
def lh(P S:Fg af)(u:af)(K:ℝ)(lo:Bool)(i:Option af):Fg ℝ:=
 (ng P S u).filter fun x=>
   ∀j∈cQ S u lo,(cy u K lo j).eval x≤(cy u K lo i).eval x
lemma qQ(f g:aN){a b x:ℝ}
  (ha:f.eval a≤g.eval a)(hb:f.eval b≤g.eval b)(hl:a≤x)(hu:x≤b):
  f.eval x≤g.eval x:=by
 unfold aN.eval at*
 rcases le_total f.fj g.fj with hs | hs
 ·nlinarith[IR (sub_nonneg.mpr hs) (sub_nonneg.mpr hl)]
 ·nlinarith[IR (sub_nonneg.mpr hs) (sub_nonneg.mpr hu)]
lemma lT (P S:Fg af)(u:af)(K:ℝ)(lo:Bool)(i:Option af):
  ld (ng P S u) (lh P S u K lo i):=
 ⟨H4 ..,fun _ ha _ hb _ hx hl hu=>rq.mpr
   ⟨hx,fun j hj=>qQ _ _ ((rq.mp ha).2 j hj) ((rq.mp hb).2 j hj) hl hu⟩⟩
lemma fR{S:Fg af}{u z:af}{lo:Bool}:
  some z∈cQ S u lo↔z∈S.erase u∧decide (u 1<z 1)=lo:=by simp[cQ]
def xy(x y:ℝ):af:=WithLp.toLp 2 ![x,y]
lemma mN{P S:Fg af}{u:af}{K x:ℝ}{lo:Bool}{i:Option af}
  (cJ:∀p∈P,-K≤p 1∧p 1≤K)(hu:u∈S)
  (gZ:I0 (fun p:af=>p 1) (S:Set af))
  (hi:i∈cQ S u lo)(hx:x∈lh P S u K lo i):
  ∃y∈aO S u,∀z,some z∈cQ S u lo→x∈lh P S u K lo (some z)→
   Do y u=Do y z:=by
 obtain⟨Hm,iJ⟩:=rq.mp hx
 obtain⟨p,hp,he⟩:=mem_image.mp Hm
 obtain⟨Dr,Ho⟩:=rq.mp hp
 subst x
 let f (i:Option af):=bg u (if lo then -K else K) i
 let h:=(f i).eval (p 0)
 let y:=xy (p 0) h
 have et (z:af) (hz:z∈S.erase u):=ka (u:=u) (p:=p)
  (gZ.ne (mem_of_mem_erase hz) hu (mem_erase.mp hz).1)
 have Ag (z:af) (hz:z∈S.erase u):=(et z hz).mp (Ho z (mem_of_mem_erase hz))
 have bound:if lo then h≤p 1 else p 1≤h:=by
  cases i with
  | none=>cases lo<;>simp[h,f,bg,aN.eval,cJ p Dr]
  | some z=>
   obtain⟨hz,hl⟩:=fR.mp hi
   have H:=Ag z hz
   cases lo
   ·have hn:¬u 1<z 1:=by simpa using hl
    simpa[h,f,hn,bg]using H
   ·have hp:u 1<z 1:=by simpa using hl
    simpa[h,f,hp,bg]using H
 have yh:y∈aO S u:=by
  intro z hz
  by_cases he:z=u
  ·simp[he]
  have r7:=mem_erase_of_ne_of_mem he hz
  apply(ka (gZ.ne hz hu he)).mpr
  have ho:=Ag z r7
  change(if u 1<z 1 then(bV u z).eval (p 0)≤h
   else h≤(bV u z).eval (p 0))
  cases lo<;>by_cases sV:u 1<z 1
  ·simpa[sV]using(show(bV u z).eval (p 0)≤h from
    (by simpa[sV]using ho:(bV u z).eval (p 0)≤p 1).trans bound)
  ·have hh:=iJ (some z) (fR.mpr ⟨r7,by simp[sV]⟩)
   simpa[sV,h,f,g0,bg]using hh
  ·have hh:=iJ (some z) (fR.mpr ⟨r7,by simp[sV]⟩)
   simpa[sV,h,f,cy,bg]using hh
  ·simpa[sV]using(show h≤(bV u z).eval (p 0)from bound.trans
    (by simpa[sV]using ho))
 refine⟨y,yh,?_⟩
 intro z hz Hp
 have H:=(iJ _ hz).antisymm ((rq.mp Hp).2 i hi)
 obtain⟨yi,wa⟩:=fR.mp hz
 have H':(bV u z).eval (p 0)=h:=by
  cases lo
  ·simpa only[g0,neg_inj,bg,h,f,Bool.false_eq_true,↓reduceIte]using H
  ·exact H
 have hn:=(gZ.ne (mem_of_mem_erase yi) hu (mem_erase.mp yi).1)
 have e:Do y z=Do y u:=by
  apply(pow_left_inj₀ dist_nonneg dist_nonneg (by decide:2≠0)).mp
  rw[EuclideanSpace.dist_sq_eq,EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Fin.sum_univ_two]
  simp only[Real.dist_eq,sq_abs]
  change(p 0-z 0)^2+(h-z 1)^2=(p 0-u 0)^2+(h-u 1)^2
  unfold bV aN.eval at H'
  field_simp[sub_ne_zero.mpr hn]at H'
  nlinarith only[H']
 exact e.symm
def kO(P S:Fg af)(u:af)(K:ℝ)(lo:Bool):=
 (cQ S u lo).filter fun i=>(lh P S u K lo i).Nonempty
lemma iD{P S:Fg af}{u:af}{K x:ℝ}{lo:Bool}
  (cJ:∀p∈P,-K≤p 1∧p 1≤K)(hu:u∈S)(hc:ai S)
  (hy:I0 (fun p:af=>p 1) (S:Set af)):
  ((kO P S u K lo).filter (x∈lh P S u K lo ·)).card≤4:=by
 let H:=(kO P S u K lo).filter (x∈lh P S u K lo ·)
 by_cases h:H.Nonempty
 ·obtain⟨i,hi⟩:=h
  obtain⟨hm,hx⟩:=rq.mp hi
  obtain⟨y,_,he⟩:=mN cJ hu hy (rq.mp hm).1 hx
  let R:=S.filter fun z=>Do y z=Do y u
  have hs:H⊆insert none (R.image some):=by
   intro j hJ
   cases j with
   | none=>exact mem_insert_self ..
   | some z=>
    obtain⟨hm,hx⟩:=rq.mp hJ
    have hz:=(rq.mp hm).1
    exact mem_insert_of_mem (mem_image_of_mem _ (rq.mpr
     ⟨mem_of_mem_erase (fR.mp hz).1,(he z hz hx).symm⟩))
  have d1:=(CO hs).trans (card_insert_le ..)
  have hr:R.card≤3:=hc y _
  have hi:(R.image some).card≤R.card:=card_image_le
  exact d1.trans (by omega)
 ·change H.card≤4
  simp[Finset.not_nonempty_iff_eq_empty.mp h]
def pB(S:Fg af)(u:af):=S.filter fun z=>(u,z)∈dC S
lemma mO{P S:Fg af}{u:af}{K:ℝ}{lo:Bool}
  (cJ:∀p∈P,-K≤p 1∧p 1≤K)(hu:u∈S)
  (hy:I0 (fun p:af=>p 1) (S:Set af)):
  (kO P S u K lo).card≤(pB S u).card+1:=by
 have hs:kO P S u K lo⊆insert none ((pB S u).image some):=by
  intro i hi
  cases i with
  | none=>exact mem_insert_self ..
  | some z=>
   obtain⟨hz,x,hx⟩:=rq.mp hi
   obtain⟨y,BM,ht⟩:=mN cJ hu hy hz hx
   obtain⟨r7,yi⟩:=mem_erase.mp (fR.mp hz).1
   have he:=ht z hz hx
   have hp:(u,z)∈dC S:=rq.mpr
    ⟨If.mpr ⟨hu,yi⟩,r7.symm,y,BM,fun d hd=>(BM d hd).trans_eq he⟩
   exact mem_insert_of_mem (mem_image_of_mem _ (rq.mpr ⟨yi,hp⟩))
 exact(CO hs).trans ((card_insert_le ..).trans (by
  exact Nat.add_le_add_right card_image_le 1))
lemma wP{P S:Fg af}{u:af}{i j:Option af}{K:ℝ}
  (hS:S⊆P)(hu:u∈S)(hi:i∈cQ S u true)(hj:j∈cQ S u false)
  (hy:I0 (fun p:af=>p 1) (S:Set af)){p:af}
  (hp:p∈(iM P S K u (i,j)).sS):
  u∈aX S∧p 0∈lh P S u K true i∧p 0∈lh P S u K false j:=by
 obtain⟨Dr,Ah,vy,_,_,fZ⟩:=rq.mp hp
 have hd:=km hu hi hj ⟨p,hp⟩
 have hh:p∈aO S u:=by
  intro z hz
  by_contra! sT
  exact Finset.disjoint_left.mp (mL hy hd) hz (rq.mpr ⟨hS hz,p,hp,sT⟩)
 have hx:p 0∈ng P S u:=mem_image.mpr ⟨p,rq.mpr ⟨Dr,hh⟩,rfl⟩
 refine⟨cB hu hh,rq.mpr ⟨hx,?_⟩,rq.mpr ⟨hx,?_⟩⟩
 ·intro t ht
  cases t with
  | none=>simpa[cy,bg,aN.eval]using Ah
  | some z=>
   obtain⟨hz,hl⟩:=fR.mp ht
   simpa[cy,bg,hl]using fZ z hz
 ·intro t ht
  cases t with
  | none=>rw[g0,g0,neg_le_neg_iff];simpa[bg,aN.eval]using vy
  | some z=>
   obtain⟨hz,hl⟩:=fR.mp ht
   simpa[g0,bg,hl]using fZ z hz
lemma nR{P S:Fg af}{K:ℝ}(hS:S⊆P)
  (cJ:∀p∈P,-K≤p 1∧p 1≤K)(hs:aB S)
  (hc:ai S)(hn:3≤S.card)
  (hx:I0 (fun p:af=>p 0) (S:Set af))
  (hy:I0 (fun p:af=>p 1) (S:Set af)):
  (dj P K S).card≤152*(aX S).card:=by
 let I (u:af) (b:Bool):=kO P S u K b
 let A (u:af) (b:Bool):=lh P S u K b
 let Q (u:af):=((I u true)×ˢ (I u false)).filter
  (fun ij=>((A u true ij.1)∩(A u false ij.2)).Nonempty)
 let H:=aX S
 have dh:dj P K S⊆H.biUnion (fun u=>(Q u).image (iM P S K u)):=by
  intro d hd
  obtain⟨bO,u,hu,i,hi,j,hj,he⟩:=lb hd
  subst d
  obtain⟨p,hp⟩:=bO
  obtain⟨Hq,a6,bt⟩:=wP hS hu hi hj hy hp
  refine mem_biUnion.mpr ⟨u,Hq,mem_image.mpr ⟨(i,j),?_,rfl⟩⟩
  exact rq.mpr ⟨If.mpr
   ⟨rq.mpr ⟨hi,⟨_,a6⟩⟩,rq.mpr ⟨hj,⟨_,bt⟩⟩⟩,_,mem_inter.mpr ⟨a6,bt⟩⟩
 have yj (u:af) (hu:u∈H):(Q u).card≤8*((pB S u).card+1):=by
  have BN:=(rq.mp hu).1
  have ho:=pA (ng P S u) (I u true) (I u false) (A u true) (A u false)
   4 (fun i _=>lT ..) (fun i _=>lT ..)
   (fun x _=>iD cJ BN hc hy) (fun x _=>iD cJ BN hc hy)
  have a6:=mO (lo:=true) cJ BN hy
  have bt:=mO (lo:=false) cJ BN hy
  exact ho.trans (by dsimp[I];omega)
 have rc:∑u∈H,(pB S u).card≤(dC S).card:=by
  have hr (u:af):(pB S u).card≤((dC S).filter (fun q=>q.1=u)).card:=
   card_le_card_of_injOn (fun z=>(u,z))
    (fun z hz=>rq.mpr ⟨(rq.mp hz).2,rfl⟩)
    (fun _ _ _ _ he=>AP Prod.snd he)
  refine(AC fun u _=>hr u).trans ?_
  apply le_of_eq
  symm
  exact card_eq_sum_card_fiberwise (fun q hq=>by
   obtain⟨hm,_,o,ho,_⟩:=rq.mp hq
   exact cB (If.mp hm).1 ho)
 have cc:=mM S hs hc hn hx
 calc
  _≤_:=(CO dh).trans card_biUnion_le
  _≤∑u∈H,8*((pB S u).card+1):=
   AC fun u hu=>card_image_le.trans (yj u hu)
  _≤_:=by rw[←mul_sum,IW];simp;dsimp[H]at*;omega
def bQ(P:Fg af)(K:ℝ)(S:Fg af):Fg Piece:=
 if aB S then dj P K S else∅
lemma qR{R S:Fg af}(h:aB S)(hR:R⊆S):
  aB R:=
 fun a ha b hb c hc=>h a (hR ha) b (hR hb) c (hR hc)
lemma nS{R S:Fg af}(h:ai S)(hR:R⊆S):
  ai R:=fun x r=>(CO (filter_subset_filter _ hR)).trans (h x r)
lemma lj (P : Fg af) (K : ℝ) (cJ : ∀ p ∈ P, -K ≤ p 1 ∧ p 1 ≤ K)
  (hc:ai P)(hx:I0 (fun p:af=>p 0) (P:Set af))
  (hy:I0 (fun p:af=>p 1) (P:Set af))(m k:ℕ)
  (hm:14≤ m)(hn:2*m≤P.card):
  (∑F∈P.powersetCard (2*m),∑d∈bQ P K F,
    ((bu P d).card/(P.card:ℝ))^k)/(P.card.choose (2*m))≤
    (152*4^7*k.factorial/((m:ℝ)+1)^k)*
      ((∑R∈P.powersetCard m,((aX R).card:ℝ))/P.card.choose m):=by
 have Ai (F:Fg af) (hF:F⊆P) (d:Piece) (hd:d∈bQ P K F):
   Disjoint F (bu P d):=by
  by_cases h:aB F
  ·exact mL (hy.mono hF) (by simpa[bQ,h]using hd)
  ·simp[bQ,h]at hd
 have Ds (F : Fg af) (_ : F ∈ P.powersetCard (2*m)) (d : Piece)
   (hd:d∈bQ P K F):∃D⊆F,D.card≤7∧
     ∀R∈F.powersetCard m,D⊆R→d∈bQ P K R:=by
  by_cases h:aB F
  ·obtain⟨D,hD,hDc,Aj⟩:=oP (by simpa[bQ,h]using hd:
          d∈dj P K F)
   refine⟨D,hD,by omega,?_⟩
   intro R hR zu
   have hr:=(mem_powersetCard.mp hR).1
   simpa[bQ,qR h hr]using Aj R zu hr
  ·simp[bQ,h]at hd
 have size (R:Fg af) (hR:R∈P.powersetCard m):
   ((bQ P K R).card:ℝ)≤152*((aX R).card:ℝ):=by
  obtain⟨uJ,hr⟩:=mem_powersetCard.mp hR
  by_cases h:aB R
  ·simp only[bQ,if_pos h]
   exact_mod_cast nR uJ cJ h (nS hc uJ) (by omega)
    (hx.mono uJ) (hy.mono uJ)
  ·simp[bQ,h]
 have H:=n7 P m k hm hn (bQ P K) (bu P)
  (fun _=>H4 ..) Ai Ds
 apply H.trans
 calc
  _≤(4^7*k.factorial/((m:ℝ)+1)^k)*
    ((∑ R ∈ P.powersetCard m, 152*((aX R).card : ℝ)) / P.card.choose m) := by
      apply AE _ (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact AC size
  _=_:=by rw[←mul_sum];ring
end ao
namespace ao
open Classical Finset
lemma rF{α:Type*}(P:Fg α)(f:α→ℝ)(l:ℕ)(hl:l≤P.card):
  ∃T⊆P,T.card=l∧∀a∈T,∀b∈P,b∉T→f b≤f a:=by
 obtain⟨T,hT,iJ⟩:=(P.powersetCard l).exists_max_image (fun U=>∑z∈U,f z)
  (powersetCard_nonempty.mpr hl)
 obtain⟨sW,ht⟩:=mem_powersetCard.mp hT
 refine⟨T,sW,ht,?_⟩
 intro a ha b hb Hr
 let T':=insert b (T.erase a)
 have Ak:b∉T.erase a:=fun h=>Hr (mem_of_mem_erase h)
 have xl:T'∈P.powersetCard l:=mem_powersetCard.mpr
  ⟨insert_subset hb ((erase_subset ..).trans sW),by have c1:=card_pos.mpr (show T.Nonempty from⟨a,ha⟩);rw[show T'=_ from rfl,card_insert_of_notMem Ak,card_erase_of_mem ha];omega⟩
 have H:=iJ T' xl
 dsimp[T']at H
 rw[sum_insert Ak]at H
 linarith[sum_erase_add T f ha]
lemma nv{α:Type*}[DecidableEq α](P T:Fg α)(hT:T⊆P)
  (k:ℕ)(hk:0<k)(ik:2*k*T.card≤P.card)(hn:0<P.card):
  (P.powersetCard k).card≤2*((P.powersetCard k).filter (fun S=>Disjoint S T)).card:=by
 let F:=P.powersetCard k
 let H:=F.filter fun S=>¬Disjoint S T
 have yk:H⊆T.biUnion (fun z=>F.filter (z∈·)):=by
  intro S hS
  obtain⟨Ht,hd⟩:=rq.mp hS
  obtain⟨z,yi,Dt⟩:=Finset.not_disjoint_iff.mp hd
  exact mem_biUnion.mpr ⟨z,Dt,rq.mpr ⟨Ht,yi⟩⟩
 have qP (z:α) (hz:z∈T):(F.filter (z∈·)).card=(P.card-1).choose (k-1):=by
  have h:=card_filter_powersetCard_subset {z} P k (singleton_subset_iff.mpr (hT hz))
   (by simp;omega)
  simpa[F]using h
 have hH:H.card≤T.card*((P.card-1).choose (k-1)):=by
  apply(CO yk).trans
  apply card_biUnion_le.trans
  simp[Co rfl qP]
 have vz:P.card*(P.card-1).choose (k-1)=(P.card.choose k)*k:=by
  simpa using(Nat.choose_mul (n:=P.card) (k:=k) (s:=1) hk).symm
 have h2:2*H.card≤P.card.choose k:=by
  apply le_of_mul_le_mul_right (a:=P.card) _ hn
  calc
   _≤2*(T.card*((P.card-1).choose (k-1)))*P.card:=by gcongr
   _=2*T.card*(P.card*(P.card-1).choose (k-1)):=by ring
   _=2*k*T.card*(P.card.choose k):=by rw[vz];ring
   _≤_:=by simpa[mul_comm]using Nat.mul_le_mul_right (P.card.choose k) ik
 have he:=card_filter_add_card_filter_not (s:=F) (fun S=>Disjoint S T)
 change _+H.card=F.card at he
 change F.card≤2*(F.filter (fun S=>Disjoint S T)).card
 have hfc:F.card=P.card.choose k:=card_powersetCard ..
 omega
set_option maxHeartbeats 600000 in
lemma nw(P:Fg af)(hc:ai P)(x:af)
  (k l:ℕ)(hk:0<k)(hl:0<l)(Du:l≤P.card)(ik:2*k*l≤P.card):
  (l-3)*(P.powersetCard k).card≤
    2*∑S∈P.powersetCard k,(P.filter (fun z=>∀s∈S,Do x s<Do x z)).card:=by
 obtain⟨T,sW,hT,pq⟩:=rF P (Do x) l Du
 obtain⟨c,Hv,mv⟩:=T.exists_min_image (Do x) (card_pos.mp (by omega))
 let V:=T.filter fun z=>Do x c<Do x z
 let E:=T.filter fun z=>Do x z=Do x c
 have hE:E.card≤3:=(CO (filter_subset_filter _ sW)).trans (hc x _)
 have hV:l-3≤V.card:=by
  have he:T.filter (fun z=>¬Do x c<Do x z)=E:=by
   apply filter_congr;intro z hz
   exact⟨fun h=>(le_of_not_gt h).antisymm (mv _ hz),fun h=>by simp[h]⟩
  have uv:=card_filter_add_card_filter_not (s:=T) (fun z=>Do x c<Do x z)
  rw[he]at uv
  change V.card+E.card=_ at uv
  omega
 let F:=P.powersetCard k
 let H:=F.filter (fun S=>Disjoint S T)
 have qP (S:Fg af) (hS:S∈H):
   V.card≤(P.filter (fun z=>∀s∈S,Do x s<Do x z)).card:=by
  obtain⟨hS,hd⟩:=rq.mp hS
  apply CO
  intro z hz
  obtain⟨Dt,hz⟩:=rq.mp hz
  exact rq.mpr ⟨sW Dt,fun s hs=>(pq c Hv s ((mem_powersetCard.mp hS).1 hs)
   (Finset.disjoint_left.mp hd hs)).trans_lt hz⟩
 have rP:=nv P T sW k hk (by rwa[hT]) (by omega)
 let ew (S:Fg af):=(P.filter (fun z=>∀s∈S,Do x s<Do x z)).card
 change F.card≤2*H.card at rP
 change∀S∈H,V.card≤ew S at qP
 change(l-3)*F.card≤2*∑S∈F,ew S
 have dU:H.card*V.card≤∑S∈H,ew S:=by
  simpa using(AC qP:(∑_S∈H,V.card)≤∑S∈H,ew S)
 have dh:∑S∈H,ew S≤∑S∈F,ew S:=
  I5 (show H⊆F from H4 ..) (fun _ _ _=>Nat.zero_le _)
 calc
  _≤V.card*(2*H.card):=Nat.mul_le_mul hV rP
  _=2*(H.card*V.card):=by ring
  _≤_:=Nat.mul_le_mul_left _ (dU.trans dh)
end ao
section
open Classical EuclideanGeometry Finset
open scoped BigOperators
def bT (P A:Fg af):ℝ:=
 ∑x∈A,∑y∈A.erase x,
  (((P\A).filter (fun z=>Do x y=Do x z)).card:ℝ)
lemma ir{A:Fg af}(hA:Collinear ℝ (A:Set af))
  (x:af)(r:ℝ):(A.filter (fun z=>Do x z=r)).card≤2:=by
 by_contra! hn
 obtain⟨a,b,c,ha,hb,hc,dE,rp,ps⟩:=Finset.two_lt_card_iff.mp hn
 obtain⟨tU,ha⟩:=rq.mp ha
 obtain⟨sC,hb⟩:=rq.mp hb
 obtain⟨uv,hc⟩:=rq.mp hc
 have yl:Collinear ℝ ({a,b,c}:Set af):=hA.subset<| by
  intro z hz
  rcases hz with rfl | rfl | h
  ·exact tU
  ·exact sC
  ·exact Set.mem_singleton_iff.mp h▸uv
 have ym:Cospherical ({a,b,c}:Set af):=by
  refine⟨x,r,fun z hz=> ?_⟩
  rcases hz with rfl | rfl | h
  ·rwa[dist_comm]
  ·rwa[dist_comm]
  ·simpa[Set.mem_singleton_iff.mp h,dist_comm x c]using hc
 exact affineIndependent_iff_not_collinear_set.mp (ym.affineIndependent_of_ne dE rp ps) yl
lemma eF{P A:Fg af}(yo:A⊆P)
  (hA:Collinear ℝ (A:Set af)):
  cR A≤ah P+bT P A:=by
 let iK (x y:af):ℝ:=if(br P x (Do x y)).card=3 then 0 else 1
 let t5 (x y:af):ℝ:=(((P\A).filter (fun z=>Do x y=Do x z)).card:ℝ)
 have pd (x y:af):1≤ iK x y+t5 x y:=by
  by_cases h:(br P x (Do x y)).card=3
  ·have wv:∃z∈br P x (Do x y),z∉A:=by
    by_contra! hn
    have dh:br P x (Do x y)⊆A.filter (fun z=>Do x z=Do x y):=
     fun z hz=>rq.mpr ⟨hn z hz,(rq.mp hz).2⟩
    have pl:=(CO dh).trans (ir hA x (Do x y))
    omega
   obtain⟨z,hz,BD⟩:=wv
   have c1:0<((P\A).filter (fun z=>Do x y=Do x z)).card:=
    card_pos.mpr ⟨z,rq.mpr ⟨mem_sdiff.mpr ⟨mem_of_mem_erase (rq.mp hz).1,BD⟩,
     (rq.mp hz).2.symm⟩⟩
   simp only[iK,h,ite_true,zero_add,t5]
   exact_mod_cast c1
  ·simp[iK,h,t5]
 have ml:∑x∈A,∑y∈A.erase x,iK x y≤ah P:=by
  calc
   _≤∑x∈A,∑y∈P.erase x,iK x y:=by
    apply AC fun x _=>I5 (erase_subset_erase _ yo) ?_
    intro y _ _;unfold iK;split<;>norm_num
   _≤_:=by
    apply I5 yo
    intro x _ _
    apply sum_nonneg
    intro y _;unfold iK;split<;>norm_num
 have dU:∑x∈A,∑_y∈A.erase x,(1:ℝ)=cR A:=by
  rw[←la A]
  apply Co rfl
  intro x _
  rw[sum_const,←Nat.cast_sum,jc]
  simp
 calc
  cR A=_:=dU.symm
  _≤∑x∈A,∑y∈A.erase x,(iK x y+t5 x y):=
   AC fun x _=>AC fun y _=>pd x y
  _=(∑x∈A,∑y∈A.erase x,iK x y)+bT P A:=by
   simp_rw[IW];rfl
  _≤_:=add_le_add_left ml _
lemma jK{P A:Fg af}(hP:ai P)
  (yo:A⊆P)(hA:Collinear ℝ (A:Set af)):
  (cR A-bT P A)/2≤3*cI P-cR P:=by
 linarith[eF yo hA,d2 hP]
def aY(u h t:ℝ):ℝ:=(t+u)/2-h/(2*(t-u))
lemma kn(x y u v:ℝ)(hv:v≠0):
  (x-y)^2=(x-u)^2+v^2↔y≠u∧x=aY u (v^2) y:=by
 constructor
 ·intro he
  have h:y≠u:=by rintro rfl;nlinarith[sq_pos_of_ne_zero hv]
  refine⟨h,?_⟩
  unfold aY
  field_simp[sub_ne_zero.mpr h]
  linarith only[he]
 ·rintro⟨bO,rfl⟩
  unfold aY
  field_simp[sub_ne_zero.mpr bO]
  ring
lemma jL(u h v j t:ℝ)(hu:t≠u)(hv:t≠v):
  2*(aY u h t-aY v j t)*t=
   2*u*aY u h t-2*v*aY v j t+v^2+j-u^2-h:=by
 unfold aY
 field_simp[sub_ne_zero.mpr hu,sub_ne_zero.mpr hv]
 ring
lemma d4{u h s t:ℝ}(hh:0<h)(qv:s<t)
  (sb:t<u∨u<s):aY u h s<aY u h t:=by
 have Fo:0<(s-u)*(t-u):=by
  rcases sb with h | h
  ·exact mul_pos_of_neg_of_neg (sub_neg.mpr (qv.trans h)) (sub_neg.mpr h)
  ·exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (h.trans qv))
 have hs:s≠u:=by rcases sb with h | h<;>linarith
 have ht:t≠u:=by rcases sb with h | h<;>linarith
 have he:aY u h t-aY u h s=
   (t-s)/2*(1+h/((s-u)*(t-u))):=by
  unfold aY
  field_simp[sub_ne_zero.mpr hs,sub_ne_zero.mpr ht]
  ring
 apply sub_pos.mp
 rw[he]
 exact mul_pos (by linarith) (by positivity)
end
section
open Polynomial
open scoped Polynomial
def b3(d h j:ℝ):ℝ[X]:=
 (X^2+C (2*d)*X-C h)^2+C (4*j)*X^2
lemma iu{d h j:ℝ}(hh:0<h)(hj:0<j)
  {p:ℝ[X]}(hp:p^2=b3 d h j):d=0∧j=h:=by
 have Dv:(b3 d h j).natDegree=4:=by
  unfold b3
  compute_degree!
 have hdp:p.natDegree=2:=by
  have he:=AP natDegree hp
  rw[natDegree_pow,Dv]at he
  omega
 let a:=p.coeff 2
 let b:=p.coeff 1
 let c:=p.coeff 0
 have vo:p=C c+C b*X+C a*X^2:=by
  simpa[Finset.sum_range_succ,a,b,c]using
   p.as_sum_range_C_mul_X_pow' (n:=3) (by omega)
 have he (x:ℝ):(c+b*x+a*x^2)^2-((x^2+(2*d)*x-h)^2+(4*j)*x^2)=0:=by
  have hd:=AP (fun q:ℝ[X]=>q.eval x) hp
  rw[vo]at hd
  simpa[b3,sub_eq_zero]using hd
 have Dw:c^2=h^2:=by linear_combination he 0
 have Al:a^2=1:=by
  linear_combination (he (-2)-4*he (-1)+6*he 0-4*he 1+he 2)/24
 have yp:2*a*b=4*d:=by
  linear_combination (he 2-he (-2)-2*he 1+2*he (-1))/12
 have rz:2*b*c=-4*d*h:=by
  linear_combination (8*he 1-8*he (-1)-he 2+he (-2))/12
 have rA:b^2+2*a*c=4*d^2-2*h+4*j:=by
  linear_combination (he (-1)+he 1-2*he 0)/2-Al
 have ha:a=1∨a=-1:=by
  exact(sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using Al:a^2=(1:ℝ)^2))
 have hc:=sq_eq_sq_iff_eq_or_eq_neg.mp Dw
 rcases ha with ha | ha<;>rcases hc with hc | hc<;>rw[ha]at yp rA<;>rw[hc]at rz rA
 all_goals
  first
  | have hb:b=2*d:=by linarith only[yp]
    rw[hb]at rz rA
  | have hb:b=-(2*d):=by linarith only[yp]
    rw[hb]at rz rA
 all_goals
  first
  | exfalso;nlinarith only[rA,hj]
  | have hz:d*h=0:=by linarith only[rz]
    exact⟨(mul_eq_zero.mp hz).resolve_right (ne_of_gt hh),by nlinarith only[rA]⟩
lemma eT{d h j:ℝ}(hh:0<h)(hj:0<j)
  (p:RatFunc ℝ)(hp:p^2=algebraMap ℝ[X] (RatFunc ℝ) (b3 d h j)):
  d=0∧j=h:=by
 have yq:IsIntegral ℝ[X] (p^2):=hp▸isIntegral_algebraMap
 obtain⟨q,hq⟩:=(isIntegrallyClosed_iff (RatFunc ℝ)).mp
  (inferInstance:IsIntegrallyClosed ℝ[X]) (yq.of_pow (by decide:0<2))
 apply iu hh hj (p:=q)
 apply(IsFractionRing.injective ℝ[X] (RatFunc ℝ))
 rw[map_pow,hq,hp]
def S(u h:ℝ):ℝ[X]:=X^2+C (2*u)*X-C h
def A(u h v:ℝ):ℝ[X]:=S u h*(X+C (u-v))
def B(u v j:ℝ):ℝ[X]:=((X+C (u+v))*(X+C (u-v))-C j)*X
def sX(u v:ℝ):ℝ[X]:=2*X*(X+C (u-v))
def L(u h v j:ℝ):ℝ[X]:=
 2*(C (u-v)*X^2+C ((u-v)^2+j-h)*X-C (h*(u-v)))
def M(u h v j p k q l:ℝ):ℝ[X]:=
 C (2*p)*A u h v-C (2*q)*B u v j+C (q^2+l-p^2-k)*sX u v
def dH(u h v j p k q l:ℝ):ℝ[X]:=
 (2*X*M u h v j p k q l-S u h*L u h v j)^2 -
   (L u h v j)^2*b3 (u-p) h k
lemma lW(u h v j p k q l:ℝ):
  (dH u h v j p k q l).natDegree≤8:=by
 unfold dH S M A B sX L b3 S
 compute_degree!
lemma uy{u h v j:ℝ}(hh:0<h)(bO:(u,h)≠(v,j)):
  L u h v j≠0:=by
 intro hz
 have gn:=AP (fun f:ℝ[X]=>f.eval 0) hz
 simp[L]at gn
 have vn:u=v:=by rcases gn with gn | gn<;>linarith
 subst v
 have a6:=AP (fun f:ℝ[X]=>f.eval 1) hz
 simp[L]at a6
 exact bO (Prod.ext rfl (by linarith))
lemma nx{u h v j p k q l:ℝ}(hh:0<h)(hk:0<k)
  (bO:(u,h)≠(v,j))(pC:(u,h)≠(p,k)):dH u h v j p k q l≠0:=by
 intro hz
 let ι:=algebraMap ℝ[X] (RatFunc ℝ)
 let N:=2*X*M u h v j p k q l-S u h*L u h v j
 have hL:ι (L u h v j)≠0:=(map_ne_zero_iff _ (IsFractionRing.injective ℝ[X] (RatFunc ℝ))).mpr (uy hh bO)
 have Hw:ι (N^2)=ι ((L u h v j)^2*b3 (u-p) h k):=
  AP ι (sub_eq_zero.mp hz)
 have nO:(ι N/ι (L u h v j))^2=ι (b3 (u-p) h k):=by
  rw[div_pow,div_eq_iff (pow_ne_zero _ hL)]
  simpa[map_pow,map_mul,mul_comm]using Hw
 obtain⟨wH,Hx⟩:=eT hh hk _ nO
 exact pC (Prod.ext (sub_eq_zero.mp wH) Hx.symm)
lemma pD{u h v j p k q l t r:ℝ}
  (hu:t≠u)(hv:t≠v)(hp:r≠p)(hq:r≠q)
  (hX:aY u h t=aY p k r)(hY:aY v j t=aY q l r):
  (dH u h v j p k q l).eval (t-u)=0:=by
 let s:=t-u
 let x:=aY u h t
 let y:=aY v j t
 have hS:(S u h).eval s=2*s*x:=by
  simp[S,s,x,aY]
  field_simp[sub_ne_zero.mpr hu]
  ring
 have hA:(A u h v).eval s=(sX u v).eval s*x:=by
  simp only[A,eval_mul,hS,sX,eval_add,eval_X,eval_C,eval_ofNat]
  ring
 have hB:(B u v j).eval s=(sX u v).eval s*y:=by
  simp[B,sX,s,y,aY]
  field_simp[sub_ne_zero.mpr hv]
  ring
 have hL:(L u h v j).eval s=2*(sX u v).eval s*(x-y):=by
  have hy:(L u h v j).eval s=2*((A u h v).eval s-(B u v j).eval s):=by
   simp[L,A,B,S];ring
  rw[hy,hA,hB];ring
 have hR:=jL p k q l r hp hq
 rw[←hX,←hY]at hR
 have hM:(M u h v j p k q l).eval s=(L u h v j).eval s*r:=by
  simp only[M,eval_add,eval_sub,eval_mul,eval_C,hA,hB,hL]
  linear_combination -(sX u v).eval s*hR
 have Hy:(r-x)^2=(x-p)^2+k:=by
  change(r-aY u h t)^2=(aY u h t-p)^2+k
  rw[hX];unfold aY
  field_simp[sub_ne_zero.mpr hp];ring
 have Dx:(b3 (u-p) h k).eval s=(2*s*(x-p))^2+4*k*s^2:=by
  have H:s^2+2*u*s-h=2*s*x:=by simpa[S]using hS
  simp only[b3,eval_add,eval_pow,eval_sub,eval_X,eval_mul,eval_C]
  have HH:s^2+2*(u-p)*s-h=2*s*(x-p):=by linarith only[H]
  rw[HH]
 change(dH u h v j p k q l).eval s=0
 simp only[dH,eval_sub,eval_pow,eval_mul,eval_ofNat,eval_X,hM,hS,Dx]
 linear_combination 4*s^2*((L u h v j).eval s)^2*Hy
lemma dR{u h v j p k q l:ℝ}{T:Fg ℝ}
  (hh:0<h)(hk:0<k)(bO:(u,h)≠(v,j))(pC:(u,h)≠(p,k))
  (hT:∀t∈T,t≠u∧t≠v∧∃r,r≠p∧r≠q∧
    aY u h t=aY p k r∧aY v j t=aY q l r):
  T.card≤8:=by
 classical
 let f:=dH u h v j p k q l
 let τ:ℝ↪ℝ:=⟨fun t=>t-u,fun _ _ h=>sub_left_inj.mp h⟩
 have yr:(T.map τ).val⊆f.roots:=by
  intro s hs
  obtain⟨t,ht,rfl⟩:=Finset.mem_map.mp hs
  obtain⟨hu,hv,r,hp,hq,hx,hy⟩:=hT t ht
  exact(Polynomial.mem_roots (nx hh hk bO pC)).mpr
   (pD hu hv hp hq hx hy)
 exact(Finset.card_map (f:=τ)).symm▸
  ((card_le_degree_of_subset_roots yr).trans (lW ..))
lemma fm{u h v j p k q l:ℝ}{T:Fg ℝ}
  (hh:0<h)(hj:0<j)(hk:0<k)(hl:0<l)
  (bO:(u,h)≠(v,j))(uW:((u,h),(v,j))≠((p,k),(q,l)))
  (hT:∀t∈T,t≠u∧t≠v∧∃r,r≠p∧r≠q∧
    aY u h t=aY p k r∧aY v j t=aY q l r):
  T.card≤8:=by
 by_cases pC:(u,h)=(p,k)
 ·have wQ:(v,j)≠(q,l):=fun he=>uW (Prod.ext pC he)
  apply dR hj hl (Ne.symm bO) wQ
  intro t ht
  obtain⟨hu,hv,r,hp,hq,hx,hy⟩:=hT t ht
  exact⟨hv,hu,r,hq,hp,hy,hx⟩
 ·exact dR hh hk bO pC hT
end
section
open Finset
abbrev bz:=(ℝ×ℝ)×(ℝ×ℝ)
def bz.i9(c:bz):Prop:=
 0<c.1.2∧0<c.2.2∧c.1≠c.2
def bz.cM(c:bz)(t:ℝ):ℝ×ℝ:=
 (aY c.1.1 c.1.2 t,aY c.2.1 c.2.2 t)
def bz.cC (c:bz)(z:ℝ×ℝ):Prop:=
 ∃t,t≠c.1.1∧t≠c.2.1∧c.cM t=z
lemma bz.lk{c d:bz}(hc:c.i9)(hd:d.i9)
  (bO:c≠d){Z:Fg (ℝ×ℝ)}
  (hZ:∀z∈Z,c.cC z∧d.cC z):Z.card≤8:=by
 classical
 let oR (z:ℝ×ℝ):=if hz:z∈Z then Classical.choose (hZ z hz).1 else 0
 have hw (z) (hz:z∈Z):oR z≠c.1.1∧oR z≠c.2.1∧c.cM (oR z)=z:=by
  simpa[oR,hz]using Classical.choose_spec (hZ z hz).1
 have n6:I0 oR (Z:Set (ℝ×ℝ)):=by
  intro z hz w hW he
  exact((hw z hz).2.2).symm.trans ((AP c.cM he).trans (hw w hW).2.2)
 rw[←card_image_iff.mpr n6]
 apply fm hc.1 hc.2.1 hd.1 hd.2.1 hc.2.2 bO
 intro t ht
 obtain⟨z,hz,rfl⟩:=mem_image.mp ht
 obtain⟨r,hr,hs,he⟩:=(hZ z hz).2
 have hh:=(hw z hz).2.2.trans he.symm
 exact⟨(hw z hz).1,(hw z hz).2.1,r,hr,hs,AP Prod.fst hh,AP Prod.snd hh⟩
lemma lX(F:Fg bz)(hF:∀c∈F,c.i9)
  (C:Fg (ℝ×ℝ))[DecidableRel bz.cC]:
  ∑c∈F,(C.filter c.cC).card≤
   8*(F.filter (fun c=>(C.filter c.cC).Nonempty)).card+C.card^10:=by
 classical
 let B (c:bz):=C.filter c.cC
 let uz:=F.filter fun c=>9≤(B c).card
 have t6 (c) (hc:c∈uz):∃T⊆B c,T.card=9:=
  exists_subset_card_eq (rq.mp hc).2
 let qS (c):=if hc:c∈uz then Classical.choose (t6 c hc)else∅
 have Am (c) (hc:c∈uz):qS c⊆B c∧(qS c).card=9:=by
  simpa[qS,hc]using Classical.choose_spec (t6 c hc)
 have An:uz.card≤C.card^9:=by
  calc
   _≤(C.powersetCard 9).card:=by
    apply card_le_card_of_injOn qS
    ·intro c hc
     exact mem_powersetCard.mpr ⟨(Am c hc).1.trans (H4 ..),(Am c hc).2⟩
    ·intro c hc d hd tv
     by_contra bO
     have h8:=bz.lk (hF c (rq.mp hc).1)
           (hF d (rq.mp hd).1) bO (Z:=qS c) (by
             intro z hz
             exact⟨(rq.mp ((Am c hc).1 hz)).2,
              (rq.mp ((Am d hd).1 (tv▸hz))).2⟩)
     rw[(Am c hc).2]at h8
     omega
   _≤_:=by rw[card_powersetCard];exact Nat.choose_le_pow ..
 have pd (c:bz):(B c).card≤
   (if(B c).Nonempty then 8 else 0)+(if 9≤(B c).card then C.card else 0):=by
  have hb:=CO (H4 c.cC C)
  by_cases hr:9≤(B c).card
  ·simp only[hr,ite_true];unfold B;omega
  ·by_cases ha:(B c).Nonempty
   ·simp[ha,hr];omega
   ·simp[not_nonempty_iff_eq_empty.mp ha]
 calc
  _≤∑c∈F,((if(B c).Nonempty then 8 else 0)+(if 9≤(B c).card then C.card else 0)):=
   AC fun c _=>pd c
  _=8*(F.filter (fun c=>(B c).Nonempty)).card+C.card*uz.card:=by
   rw[IW];simp[uz,sum_ite,mul_comm]
  _≤_:=by
   have:=Nat.mul_le_mul_left C.card An
   rw[show C.card^10=C.card*C.card^9 by ring]
   exact Nat.add_le_add_left this _
def f6(A:Fg ℝ)(x:ℝ):ℕ:=(A.filter (·<x)).card
lemma rV(A:Fg ℝ):Monotone (f6 A):=by
 intro x y rZ
 exact CO (fun _ ha=>rq.mpr ⟨(rq.mp ha).1,(rq.mp ha).2.trans_le rZ⟩)
lemma sY(A:Fg ℝ):StrictMonoOn (f6 A) (A:Set ℝ):=by
 intro x hx y _ rZ
 apply card_lt_card
 apply(ssubset_iff_of_subset (fun _ ha=>rq.mpr ⟨(rq.mp ha).1,(rq.mp ha).2.trans rZ⟩)).mpr
 exact⟨x,rq.mpr ⟨hx,rZ⟩,by simp⟩
def nh(A:Fg ℝ)(b i:ℕ):=A.filter (fun x=>f6 A x/b=i)
lemma qT (A:Fg ℝ){b:ℕ}(hb:0<b)(i:ℕ):
  (nh A b i).card≤b:=by
 calc
  _≤(range b).card:= ?_
  _=b:=card_range b
 apply card_le_card_of_injOn (fun x=>f6 A x% b)
 ·intro x _;exact mem_range.mpr (Nat.mod_lt _ hb)
 ·intro x hx y hy he
  obtain⟨sG,zg⟩:=rq.mp hx
  obtain⟨uT,BC⟩:=rq.mp hy
  apply(sY A).injOn sG uT
  have eu:=Nat.div_add_mod (f6 A x) b
  have ev:=Nat.div_add_mod (f6 A y) b
  rw[zg]at eu;rw[BC]at ev
  exact eu.symm.trans ((AP (b*i+·) he).trans ev)
def i0(A:Fg ℝ)(b:ℕ)(z:ℝ×ℝ):ℕ×ℕ:=
 (f6 A z.1/b,f6 A z.2/b)
def fo(A:Fg ℝ)(b:ℕ)(i:ℕ×ℕ):=
 nh A b i.1×ˢ nh A b i.2
def vA(A:Fg ℝ)(b:ℕ):=
 range (A.card/b+1)×ˢ range (A.card/b+1)
lemma sZ{A:Fg ℝ}{b:ℕ}{i:ℕ×ℕ}{z:ℝ×ℝ}:
  z∈fo A b i↔z∈A×ˢ A∧i0 A b z=i:=by
 simp[fo,nh,i0,Prod.ext_iff,and_assoc,and_left_comm]
lemma uA(A:Fg ℝ)(b:ℕ)(z:ℝ×ℝ):i0 A b z∈vA A b:=by
 have h (x:ℝ):f6 A x/b<A.card/b+1:=
  Nat.lt_succ_of_le (Nat.div_le_div_right (CO (H4 (·<x) A)))
 exact If.mpr ⟨mem_range.mpr (h z.1),mem_range.mpr (h z.2)⟩
lemma s0{c:bz}(hc:c.i9){r t:ℝ}(BO:r≤t)
  (hr:r≠c.1.1∧r≠c.2.1)(ht:t≠c.1.1∧t≠c.2.1)
  (hs:(decide (r<c.1.1),decide (r<c.2.1))=(decide (t<c.1.1),decide (t<c.2.1))):
  (c.cM r).1≤(c.cM t).1∧(c.cM r).2≤(c.cM t).2:=by
 rcases BO.eq_or_lt with rfl | qv
 ·exact⟨le_rfl,le_rfl⟩
 have jM {u h:ℝ} (hh:0<h) (sJ:r≠u)
   (he:decide (r<u)=decide (t<u)):aY u h r≤aY u h t:=by
  apply le_of_lt (d4 hh qv ?_)
  by_cases hu:r<u
  ·left;simpa[hu]using he.symm
  ·right;exact lt_of_le_of_ne (le_of_not_gt hu) sJ.symm
 exact⟨jM hc.1 hr.1 (AP Prod.fst hs),jM hc.2.1 hr.2 (AP Prod.snd hs)⟩
lemma ny(c:bz)(hc:c.i9)(A:Fg ℝ)(b:ℕ)
  [DecidablePred c.cC]:
  ((vA A b).filter fun i => ((fo A b i).filter c.cC).Nonempty).card ≤
    4*(2*(A.card/b+1)):=by
 classical
 let U:=(vA A b).filter fun i=>((fo A b i).filter c.cC).Nonempty
 have H (i) (hi:i∈U):∃t,(t≠c.1.1∧t≠c.2.1)∧i0 A b (c.cM t)=i:=by
  obtain⟨z,hz⟩:=(rq.mp hi).2
  obtain⟨r7,r,hr,ht,rfl⟩:=rq.mp hz
  exact⟨r,⟨hr,ht⟩,(sZ.mp r7).2⟩
 let t (i):=if hi:i∈U then Classical.choose (H i hi)else 0
 have ht (i) (hi:i∈U):(t i≠c.1.1∧t i≠c.2.1)∧i0 A b (c.cM (t i))=i:=by
  simpa[t,hi]using Classical.choose_spec (H i hi)
 let qa (i):=(decide (t i<c.1.1),decide (t i<c.2.1))
 let tag (i:ℕ×ℕ):=(qa i,i.1+i.2)
 let Q:=(univ:Fg (Bool×Bool))×ˢ range (2*(A.card/b+1))
 have hm {i j} (hi:i∈U) (hj:j∈U) (he:qa i=qa j) (ry:t i≤t j):
   i.1≤j.1∧i.2≤j.2:=by
  obtain⟨hx,hy⟩:=s0 hc ry (ht i hi).1 (ht j hj).1 he
  rw[←(ht i hi).2,←(ht j hj).2]
  exact⟨Nat.div_le_div_right (rV A hx),Nat.div_le_div_right (rV A hy)⟩
 have Dy:I0 tag (U:Set (ℕ×ℕ)):=by
  intro i hi j hj he
  have mG:qa i=qa j:=AP Prod.fst he
  have mH:i.1+i.2=j.1+j.2:=AP Prod.snd he
  rcases le_total (t i) (t j)with ry | Hz
  ·obtain⟨a6,bt⟩:=hm hi hj mG ry
   exact Prod.ext (by omega) (by omega)
  ·obtain⟨a6,bt⟩:=hm hj hi mG.symm Hz
   exact Prod.ext (by omega) (by omega)
 have d1:U.card≤Q.card:=by
  apply card_le_card_of_injOn tag _ Dy
  intro i hi
  have⟨a6,bt⟩:=If.mp (rq.mp hi).1
  apply If.mpr;refine⟨mem_univ _,mem_range.mpr ?_⟩
  have Fp:=mem_range.mp a6
  have Fq:=mem_range.mp bt
  change i.1+i.2<2*(A.card/b+1);omega
 simpa[Q]using d1
lemma lY(F:Fg bz)(hF:∀c∈F,c.i9)
  (A:Fg ℝ){b:ℕ}(hb:0<b)[DecidableRel bz.cC]:
  ∑c∈F,((A×ˢ A).filter c.cC).card≤
   64*F.card*(A.card/b+1)+(A.card/b+1)^2*b^20:=by
 classical
 let G:=vA A b
 let t7 (c:bz) (i:ℕ×ℕ):=((fo A b i).filter c.cC).Nonempty
 have split(c:bz):((A×ˢ A).filter c.cC).card=
   ∑i∈G,((fo A b i).filter c.cC).card:=by
  rw[card_eq_sum_card_fiberwise (f:=i0 A b) (t:=G) (fun z _=>uA A b z)]
  apply Co rfl;intro i _;congr 1;ext z;simp only[rq,sZ];tauto
 have pd (i:ℕ×ℕ):∑c∈F,((fo A b i).filter c.cC).card≤
   8*(F.filter (fun c=>t7 c i)).card+b^20:=by
  apply(lX F hF _).trans
  apply Nat.add_le_add_left
  have hC:(fo A b i).card≤b^2:=by
   rw[fo,card_product,pow_two]
   exact Nat.mul_le_mul (qT A hb _) (qT A hb _)
  exact(Nat.pow_le_pow_left hC 10).trans_eq (by ring)
 have um:∑i∈G,(F.filter fun c=>t7 c i).card≤
   F.card*(4*(2*(A.card/b+1))):=by
  calc
   _=∑c∈F,(G.filter fun i=>t7 c i).card:=by
    simp only[card_filter];rw[sum_comm]
   _≤∑_c∈F,4*(2*(A.card/b+1)):=
    AC fun c hc=>ny c (hF c hc) A b
   _=_:=by simp
 calc
  _=∑i∈G,∑c∈F,((fo A b i).filter c.cC).card:=by
   simp_rw[split];rw[sum_comm]
  _≤∑i∈G,(8*(F.filter (fun c=>t7 c i)).card+b^20):=
   AC fun i _=>pd i
  _=8*(∑i∈G,(F.filter fun c=>t7 c i).card)+(A.card/b+1)^2*b^20:=by
   rw[IW,←mul_sum];simp[G,vA,pow_two]
  _≤_:=by
   apply Nat.add_le_add_right
   exact(Nat.mul_le_mul_left 8 um).trans_eq (by ring)
def bA(A:Fg ℝ)(F:Fg (ℝ×ℝ))(t:ℝ):=
 F.filter fun u=>t≠u.1∧aY u.1 u.2 t∈A
def fC (A:Fg ℝ)(c:bz):=
 A.filter fun t=>t≠c.1.1∧t≠c.2.1∧c.cM t∈A×ˢ A
lemma qU (c : bz) (hc : c.i9) (A : Fg ℝ)
  [DecidablePred c.cC]:
  (fC A c).card≤2*((A×ˢ A).filter c.cC).card:=by
 classical
 let Z:=(A×ˢ A).filter c.cC
 let f (t:ℝ):=(decide (t<c.1.1),c.cM t)
 have hh:(fC A c).card≤((univ:Fg Bool)×ˢ Z).card:=by
  apply card_le_card_of_injOn f
  ·intro t ht
   obtain⟨_,Ao,Ap,HC⟩:=rq.mp ht
   exact If.mpr ⟨mem_univ _,rq.mpr ⟨HC,t,Ao,Ap,rfl⟩⟩
  ·intro r hr t ht he
   have BO:decide (r<c.1.1)=decide (t<c.1.1):=AP Prod.fst he
   have hx:aY c.1.1 c.1.2 r=aY c.1.1 c.1.2 t:=
    AP (fun z:Bool×(ℝ×ℝ)=>z.2.1) he
   have jM {a b:ℝ} (dE:a<b) (ha:a≠c.1.1)
          (hs:decide (a<c.1.1)=decide (b<c.1.1)):
          aY c.1.1 c.1.2 a<aY c.1.1 c.1.2 b:=by
    apply d4 hc.1 dE
    by_cases xm:a<c.1.1
    ·left;simpa[xm]using hs.symm
    ·exact Or.inr (lt_of_le_of_ne (le_of_not_gt xm) ha.symm)
   rcases lt_trichotomy r t with h | h | h
   ·exact False.elim ((jM h (rq.mp hr).2.1 BO).ne hx)
   ·exact h
   ·exact False.elim ((jM h (rq.mp ht).2.1 BO.symm).ne hx.symm)
 simpa[Z]using hh
lemma ll(A:Fg ℝ)(F:Fg (ℝ×ℝ))
  (hF:∀f∈F,0<f.2){b:ℕ}(hb:0<b):
  (∑t∈A,(bA A F t).card)^2≤
    A.card*(A.card*F.card+2*(64*F.card^2*(A.card/b+1)+(A.card/b+1)^2*b^20)):=by
 classical
 let K:Fg bz:=F.offDiag
 have valid (c) (hc:c∈K):c.i9:=
  ⟨hF _ (mem_offDiag.mp hc).1,hF _ (mem_offDiag.mp hc).2.1,(mem_offDiag.mp hc).2.2⟩
 have H (t:ℝ):(bA A F t).offDiag=K.filter (fun c=>t≠c.1.1∧t≠c.2.1∧c.cM t∈A×ˢ A):=by
  ext c;simp[bA,K,mem_offDiag,bz.cM,and_assoc,and_left_comm,and_comm]
 have HD:∑t∈A,(bA A F t).offDiag.card=∑c∈K,(fC A c).card:=by
  simp_rw[H];simp only[card_filter,fC];rw[sum_comm]
 have hK:K.card≤F.card^2:=by simp[K,offDiag_card,pow_two]
 let bound:=64*F.card^2*(A.card/b+1)+(A.card/b+1)^2*b^20
 have hB:∑c∈K,((A×ˢ A).filter c.cC).card≤bound:=by
  exact(lY K valid A hb).trans (by change 64*K.card*(A.card/b+1)+_≤64*F.card^2*(A.card/b+1)+_;gcongr)
 have Dz:∑t∈A,(bA A F t).card^2≤A.card*F.card+2*bound:=by
  have a6 (t:ℝ):(bA A F t).card^2=(bA A F t).card+(bA A F t).offDiag.card:=by
   rw[offDiag_card,pow_two];have:=Nat.le_mul_self (bA A F t).card;omega
  simp_rw[a6];rw[IW,HD]
  apply Nat.add_le_add
  ·calc
    _≤∑_t∈A,F.card:=AC fun t _=>CO (H4 ..)
    _=_:=by simp
  ·calc
    _≤∑c∈K,2*((A×ˢ A).filter c.cC).card:=AC fun c hc=>qU c (valid c hc) A
    _=_:=(mul_sum ..).symm
    _≤_:=Nat.mul_le_mul_left 2 hB
 exact(sq_sum_le_card_mul_sum_sq (s:=A) (f:=fun t=>(bA A F t).card)).trans
  (Nat.mul_le_mul_left A.card Dz)
lemma lZ(A:Fg ℝ)(F:Fg (ℝ×ℝ))
  (hF:∀f∈F,0<f.2){n b:ℕ}(hA:A.card≤n)(hFn:F.card≤n)
  (hb:0<b)(hn:b^19≤n):
  b*(∑t∈A,(bA A F t).card)^2≤265*n^4:=by
 let Q:=A.card/b+1
 have hbn:b≤n:=(Nat.le_self_pow (by decide:19≠0) b).trans hn
 have hQ:Q*b≤2*n:=by
  have h:=Nat.div_mul_le_self A.card b
  dsimp[Q];rw[Nat.add_mul];omega
 have ys:b*A.card^2*F.card≤n^4:=by calc
  _≤n*n^2*n:=by gcongr
  _=_:=by ring
 have wR:128*(Q*b)*A.card*F.card^2≤256*n^4:=by calc
  _≤128*(2*n)*n*n^2:=by gcongr
  _=_:=by ring
 have yt:2*A.card*(Q*b)^2*b^19≤8*n^4:=by calc
  _≤2*n*(2*n)^2*n:=by gcongr
  _=_:=by ring
 calc
  _≤b*(A.card*(A.card*F.card+2*(64*F.card^2*Q+Q^2*b^20))):=
   Nat.mul_le_mul_left b (ll A F hF hb)
  _=b*A.card^2*F.card+128*(Q*b)*A.card*F.card^2+2*A.card*(Q*b)^2*b^19:=by ring
  _≤n^4+256*n^4+8*n^4:=Nat.add_le_add (Nat.add_le_add ys wR) yt
  _=_:=by ring
end
section
open Classical Finset MeasureTheory Metric Set
open scoped ENNReal
structure aG{Ω:Type*}[Ma Ω](ν:Me Ω)(μ:Me af)where
 iE:Ω→af
 gI:Fin 3→Ω→af
 f7:Measurable iE
 i1:∀i,Measurable (gI i)
 kP:∀(i:Fin 3) (s t:Set af),Ms s→Ms t→
  ν.real {ω | iE ω∈s∧gI i ω∈t}=μ.real s*μ.real t
 qV:∀ᵐ ω∂ν,∀i,Do (iE ω) (gI 0 ω)=Do (iE ω) (gI i ω)
def b9(t:ℝ):ℝ:=min 1 (max 0 (2-2*t))
lemma gu:IV b9:=by unfold b9;fun_prop
lemma dI(t:ℝ):0≤b9 t:=
 le_min zero_le_one (le_max_left ..)
lemma dJ(t:ℝ):b9 t≤1:=min_le_left ..
lemma je{t:ℝ}(h:t≤1/2):b9 t=1:=by
 unfold b9
 exact min_eq_left ((show(1:ℝ)≤2-2*t by linarith).trans (le_max_right ..))
lemma fD{t:ℝ}(h:1≤t):b9 t=0:=by
 unfold b9
 rw[max_eq_left (by linarith),min_eq_right zero_le_one]
lemma l0:
  ∃d:ℝ,0<d∧∀(μ:Me af) [I4 μ] (a:af) (R:ℝ),
   0<R→∃S:Set af,Ms S∧S⊆IU a R∧
    (∀x∈S,∀y∈S,Do x y≤R/200)∧
    d*μ.real (IU a R)≤μ.real S:=by
 obtain⟨T,_,hT,kF⟩:=finite_cover_balls_of_compact
  (isCompact_closedBall (0:af) 1) (show(0:ℝ)<1/500 by norm_num)
 let F:=hT.toFinset
 have hF:F.Nonempty:=by
  obtain⟨x,hx,_⟩:=mem_iUnion₂.mp (kF (mem_closedBall_self (by norm_num)))
  exact⟨x,hT.mem_toFinset.mpr hx⟩
 have d1:(0:ℝ)<F.card:=by exact_mod_cast hF.card_pos
 refine⟨(F.card:ℝ)⁻¹,inv_pos.mpr d1,?_⟩
 intro μ _ a R hR
 let B:=IU a R
 let f:=fun x:af=>R⁻¹•(x-a)
 let S:=fun z:af=>B∩f ⁻¹' ball z (1/500)
 have xo (x y:af):Do (f x) (f y)=R⁻¹*Do x y:=by
  dsimp only[f]
  rw[dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),dist_eq_norm,dist_eq_norm x y]
  congr 2
  abel
 have Aq:B⊆⋃z∈F,S z:=by
  intro x hx
  have h:f x∈IU (0:af) 1:=by
   have HG:f a=0:=by simp[f]
   rw[mem_closedBall,←HG,xo,←div_eq_inv_mul,div_le_iff₀ hR,one_mul]
   exact hx
  obtain⟨z,hz,r7⟩:=mem_iUnion₂.mp (kF h)
  exact mem_iUnion₂.mpr ⟨z,hT.mem_toFinset.mpr hz,hx,r7⟩
 have sm:∑_z∈F,(F.card:ℝ)⁻¹*μ.real B≤∑z∈F,μ.real (S z):=by
  simp only[sum_const,IX,←mul_assoc,mul_inv_cancel₀ d1.ne',one_mul]
  exact(measureReal_mono Aq (I2 μ _)).trans (measureReal_biUnion_finset_le F S)
 obtain⟨z,_,hz⟩:=exists_le_of_sum_le hF sm
 refine⟨S z,isClosed_closedBall.measurableSet.inter ((isOpen_ball.measurableSet).preimage
  (show IV f by dsimp[f];fun_prop).measurable),inter_subset_left,?_,hz⟩
 intro x hx y hy
 have dx:Do (f x) z<1/500:=hx.2
 have dy:Do (f y) z<1/500:=hy.2
 have dd:=dist_triangle_right (f x) (f y) z
 rw[xo,←div_eq_inv_mul]at dd
 have h:Do x y/R≤1/200:=by linarith
 have:=(div_le_iff₀ hR).mp h
 linarith
variable{Ω:Type*}[Ma Ω]{μ:Me af}{ν:Me Ω}
def aG.fb(L:aG ν μ)(a:af)(R:ℝ)(ω:Ω):ℝ:=
 cu a R (1/100) b9 (L.iE ω) (L.gI 0 ω)
lemma aG.nT (L:aG ν μ)(a:af)(R:ℝ)(ω:Ω):
  L.fb a R ω≤Real.exp (-(Do (L.iE ω) a/R)):=by
 simpa[aG.fb,cu]using
  AE (dJ (Do (L.iE ω) (L.gI 0 ω)/((1/100)*R)))
   (Real.exp_pos (-(Do (L.iE ω) a/R))).le
lemma aG.ko(L:aG ν μ)(a:af){R:ℝ}(hR:0<R)
  (ω:Ω):L.fb a R ω≤1:=(L.nT a R ω).trans<|
 Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg dist_nonneg hR.le))
lemma aG.jf(L:aG ν μ)(a:af){R:ℝ}(hR:0<R):
  ∀ᵐ ω∂ν,0<L.fb a R ω→∀i,Do (L.iE ω) (L.gI i ω)≤R:=by
 filter_upwards [L.qV]with ω qI
 intro c1 i
 rw[←qI i]
 by_contra! h
 have lP:1≤Do (L.iE ω) (L.gI 0 ω)/((1/100)*R):=by
  rw[le_div_iff₀ (by positivity)]
  linarith
 rw[aG.fb,cu,fD lP,mul_zero]at c1
 exact(lt_irrefl 0) c1
def aG.bI(L:aG ν μ)(a:af)(R:ℝ):Me Ω:=
 ν.withDensity (fun ω=>ENNReal.ofReal (L.fb a R ω))
lemma aG.mP(L:aG ν μ)(a:af){R:ℝ}(hR:0<R):
  L.bI a R≤ν:=by
 calc
  _≤ν.withDensity (fun _=>1):=withDensity_mono<| ae_of_all _ fun ω=>
   (ENNReal.ofReal_le_ofReal (L.ko a hR ω)).trans_eq (by simp)
  _=_:=by simp
lemma iO:
  ∃c:ℝ,0<c∧∀{Ω:Type*} [Ma Ω] (μ:Me af) [I4 μ]
   (ν:Me Ω) [I4 ν] (L:aG ν μ) (a:af) (R:ℝ),
   0<R→c*(μ.real (IU a R))^2≤(L.bI a R).real univ:=by
 obtain⟨d,hd,Ar⟩:=l0
 refine⟨Real.exp (-1)*d^2,by positivity,?_⟩
 intro Ω _ μ _ ν _ L a R hR
 obtain⟨S,hS,dh,yu,DA⟩:=Ar μ a R hR
 let E:Set Ω:={ω | L.iE ω∈S∧L.gI 0 ω∈S}
 have hE:Ms E:=(hS.preimage L.f7).inter (hS.preimage (L.i1 0))
 have bound:ENNReal.ofReal (Real.exp (-1))*ν E≤L.bI a R univ:=by
  rw[aG.bI,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
   ←setLIntegral_const,←lintegral_indicator hE]
  apply lintegral_mono
  intro ω
  by_cases hx:ω∈E
  ·rw[indicator_of_mem hx]
   apply ENNReal.ofReal_le_ofReal
   have dp:=yu _ hx.1 _ hx.2
   have dt:Do (L.iE ω) (L.gI 0 ω)/((1/100)*R)≤1/2:=by
    rw[div_le_iff₀ (by positivity)]
    linarith
   rw[aG.fb,cu,je dt,mul_one]
   apply Real.exp_le_exp.mpr
   have:=(div_le_one hR).mpr (mem_closedBall.mp (dh hx.1))
   linarith
  ·simp[indicator_of_notMem hx]
 have:=isFiniteMeasure_of_le ν (L.mP a hR)
 have gJ:=ENNReal.toReal_mono (I2 _ _) bound
 rw[ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le]at gJ
 change Real.exp (-1)*ν.real E≤(L.bI a R).real univ at gJ
 rw[show ν.real E=_ from L.kP 0 S S hS hS]at gJ
 have sq:=pow_le_pow_left₀ (IR hd.le measureReal_nonneg) DA 2
 calc
  _=Real.exp (-1)*(d*μ.real (IU a R))^2:=by ring
  _≤_:=(AE sq (Real.exp_pos _).le).trans (by simpa[pow_two]using gJ)
end
section
open Classical Filter MeasureTheory Metric Set
open scoped ENNReal
variable{Ω:Type*}[Ma Ω]{μ:Me af}{ν:Me Ω}
variable[I4 ν]
lemma aG.jg(L:aG ν μ)(a:af)(R:ℝ)
  {A E:Set Ω}(hA:Ms A)(hE:Ms E){c:ℝ}(hc:0≤c)
  (bound:∀ᵐ ω∂ν,ω∈A→0<L.fb a R ω→ω∈E∧L.fb a R ω≤c):
  (L.bI a R).real A≤c*ν.real E:=by
 have h:L.bI a R A≤ENNReal.ofReal c*ν E:=by
  rw[aG.bI,withDensity_apply _ hA,←setLIntegral_const,
   ←lintegral_indicator hE,←lintegral_indicator hA]
  apply lintegral_mono_ae
  filter_upwards [bound]with ω qI
  by_cases h1:ω∈A
  ·rw[indicator_of_mem h1]
   by_cases hw:0<L.fb a R ω
   ·obtain⟨h2,h3⟩:=qI h1 hw
    rw[indicator_of_mem h2]
    exact ENNReal.ofReal_le_ofReal h3
   ·rw[ENNReal.ofReal_of_nonpos (le_of_not_gt hw)]
    exact zero_le
  ·rw[indicator_of_notMem h1]
   exact zero_le
 have u:=ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (I2 _ _)) h
 simpa[Measure.real,ENNReal.toReal_ofReal hc]using u
lemma uB(j:ℕ)(m:ℝ):
  Real.exp (-((2:ℝ)^j))*(((2:ℝ)^(j+2))^3*m)^2≤
   20643840*(1/2:ℝ)^j*m^2:=by
 let t:=(2:ℝ)^j
 have ht:0<t:=by dsimp[t];positivity
 have h:=Real.pow_div_factorial_le_exp t ht.le 7
 norm_num at h
 have DB:=Real.exp_pos t
 have hh:Real.exp (-t)≤5040/t^7:=by
  rw[Real.exp_neg,←one_div,div_le_div_iff₀ DB (pow_pos ht 7)]
  linarith
 calc
  _≤(5040/t^7)*(((2:ℝ)^(j+2))^3*m)^2:=H3 hh (sq_nonneg _)
  _=_:=by
   rw[pow_add,one_div,inv_pow]
   change 5040/t^7*((t*2^2)^3*m)^2=20643840*t⁻¹*m^2
   field_simp
   ring
lemma aG.se(L:aG ν μ)(a:af){R:ℝ}
  (cp:d3 μ a R)(j:ℕ):
  (L.bI a R).real {ω | (2:ℝ)^j*R≤Do (L.iE ω) a∧
    Do (L.iE ω) a≤(2:ℝ)^(j+1)*R}≤
    20643840*(1/2:ℝ)^j*(μ.real (IU a R))^2:=by
 let B:=IU a ((2:ℝ)^(j+2)*R)
 let A:={ω | (2:ℝ)^j*R≤Do (L.iE ω) a∧Do (L.iE ω) a≤(2:ℝ)^(j+1)*R}
 let E:={ω | L.iE ω∈B∧L.gI 0 ω∈B}
 have hA:Ms A:=(measurableSet_le measurable_const (L.f7.dist measurable_const)).inter
  (measurableSet_le (L.f7.dist measurable_const) measurable_const)
 have hB:Ms B:=isClosed_closedBall.measurableSet
 have hE:Ms E:=(hB.preimage L.f7).inter (hB.preimage (L.i1 0))
 have b:=L.jg a R hA hE (Real.exp_pos (-((2:ℝ)^j))).le (by
  filter_upwards [L.jf a cp.1]with ω DC
  intro qI hw
  obtain⟨wa,x8⟩:=qI
  have pg:R≤(2:ℝ)^(j+1)*R:=le_mul_of_one_le_left cp.1.le (one_le_pow₀ (by norm_num))
  have t7:Do (L.iE ω) a+R≤(2:ℝ)^(j+2)*R:=by
   rw[show j+2=j+1+1 by omega,pow_succ]
   linarith
  refine⟨⟨?_,?_⟩,(L.nT a R ω).trans (Real.exp_le_exp.mpr ?_)⟩
  ·exact mem_closedBall.mpr (by linarith[cp.1])
  ·have DD:=dist_triangle (L.gI 0 ω) (L.iE ω) a
   rw[dist_comm (L.gI 0 ω) (L.iE ω)]at DD
   exact mem_closedBall.mpr (by linarith[DC hw 0])
  ·have:=(le_div_iff₀ cp.1).mpr wa
   linarith)
 rw[show ν.real E=_ from L.kP 0 B B hB hB]at b
 have d9:μ.real B≤((2:ℝ)^(j+2))^3*μ.real (IU a R):=cp.2 (j+2)
 calc
  _≤_:=b
  _≤Real.exp (-((2:ℝ)^j))*(((2:ℝ)^(j+2))^3*μ.real (IU a R))^2:=by
   rw[←sq]
   exact AE (pow_le_pow_left₀ measureReal_nonneg d9 2) (Real.exp_pos _).le
  _≤_:=uB j _
lemma aG.s3(L:aG ν μ)(a:af){R:ℝ}
  (cp:d3 μ a R)(k:ℕ):
  (L.bI a R).real {ω | (2:ℝ)^k*R<Do (L.iE ω) a}≤
    41287680*(1/2:ℝ)^k*(μ.real (IU a R))^2:=by
 let W:=L.bI a R
 have:I4 W:=isFiniteMeasure_of_le ν (L.mP a cp.1)
 let T:=fun j:ℕ=>{ω | (2:ℝ)^(k+j)*R≤Do (L.iE ω) a∧
  Do (L.iE ω) a≤(2:ℝ)^((k+j)+1)*R}
 let C:=20643840*(1/2:ℝ)^k*(μ.real (IU a R))^2
 have hC:0≤C:=by dsimp[C];positivity
 have Aq:{ω | (2:ℝ)^k*R<Do (L.iE ω) a}⊆⋃j,T j:=by
  intro ω qI
  have gk:0<(2:ℝ)^k*R:=mul_pos (by positivity) cp.1
  obtain⟨j,hj,qu⟩:=exists_nat_pow_near (show 1≤Do (L.iE ω) a/((2:ℝ)^k*R) by
   rw[le_div_iff₀ gk,one_mul]
   exact le_of_lt qI) (show(1:ℝ)<2 by norm_num)
  refine mem_iUnion.mpr ⟨j,?_,?_⟩
  ·calc
    (2:ℝ)^(k+j)*R=2^j*(2^k*R):=by rw[pow_add];ring
    _≤_:=(le_div_iff₀ gk).mp hj
  ·calc
    _≤(2:ℝ)^(j+1)*(2^k*R):=((div_lt_iff₀ gk).mp qu).le
    _=_:=by simp only[pow_add];ring
 have mass (j:ℕ):W (T j)≤ENNReal.ofReal (C*(1/2:ℝ)^j):=by
  rw[←ofReal_measureReal (μ:=W) (s:=T j) (I2 _ _)]
  apply ENNReal.ofReal_le_ofReal
  calc
   W.real (T j)≤_:=L.se a cp (k+j)
   _=_:=by dsimp[C];rw[pow_add];ring
 have yv:=(summable_geometric_of_lt_one (show(0:ℝ)≤1/2 by norm_num)
  (show(1/2:ℝ)<1 by norm_num)).mul_left C
 have DE:W {ω | (2:ℝ)^k*R<Do (L.iE ω) a}≤ENNReal.ofReal (C*2):=calc
  _≤W (⋃j,T j):=measure_mono Aq
  _≤_:=measure_iUnion_le T
  _≤∑' j,ENNReal.ofReal (C*(1/2:ℝ)^j):=ENNReal.tsum_le_tsum mass
  _=_:=by
   rw[←ENNReal.ofReal_tsum_of_nonneg (fun j=>IR hC (by positivity)) yv,
    tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
   norm_num
 have gJ:=ENNReal.toReal_mono ENNReal.ofReal_ne_top DE
 rw[ENNReal.toReal_ofReal (IR hC (by norm_num))]at gJ
 exact gJ.trans_eq (by dsimp[C];ring)
end
section
open Classical Filter Finset MeasureTheory Metric Set
open scoped ENNReal
variable{Ω:Type*}[Ma Ω]{μ:Me af}{ν:Me Ω}
variable[I4 ν]
def aG.iP(L:aG ν μ)(H:Set af):Set Ω:=
 {ω | L.iE ω∉H∨∃i,L.gI i ω∉H}
lemma aG.rG(L:aG ν μ)(a:af){R:ℝ}
  (cp:d3 μ a R)(k:ℕ){H:Set af}(hH:Ms H):
  (L.bI a R).real (L.iP H)≤
    41287680*(1/2:ℝ)^k*(μ.real (IU a R))^2+
    4*μ.real (IU a ((2:ℝ)^(k+1)*R))*μ.real (IU a ((2:ℝ)^(k+1)*R)\H):=by
 let W:=L.bI a R
 have:I4 W:=isFiniteMeasure_of_le ν (L.mP a cp.1)
 let B:=IU a ((2:ℝ)^(k+1)*R)
 let N:=L.iE ⁻¹' IU a ((2:ℝ)^k*R)
 let P:=N∩L.iE ⁻¹' Hᶜ
 let Q:=fun i=>N∩L.gI i ⁻¹' Hᶜ
 let T:={ω | (2:ℝ)^k*R<Do (L.iE ω) a}
 have hN:Ms N:=isClosed_closedBall.measurableSet.preimage L.f7
 have hB:Ms B:=isClosed_closedBall.measurableSet
 have Fr:∀ᵐ ω∂ν,ω∈N→0<L.fb a R ω→L.iE ω∈B∧∀i,L.gI i ω∈B:=by
  filter_upwards [L.jf a cp.1]with ω hr
  intro hn hw
  have iB:=mem_closedBall.mp hn
  have rlo:R≤(2:ℝ)^k*R:=le_mul_of_one_le_left cp.1.le (one_le_pow₀ (by norm_num))
  have sz:Do (L.iE ω) a+R≤(2:ℝ)^(k+1)*R:=by rw[pow_succ];linarith
  refine⟨mem_closedBall.mpr (by linarith[cp.1]),?_⟩
  intro i
  have DD:=dist_triangle (L.gI i ω) (L.iE ω) a
  rw[dist_comm (L.gI i ω) (L.iE ω)]at DD
  exact mem_closedBall.mpr (by linarith[hr hw i])
 have DF:W.real P≤μ.real B*μ.real (B\H):=by
  have b:=L.jg a R (hN.inter (hH.compl.preimage L.f7))
   (((hB.diff hH).preimage L.f7).inter (hB.preimage (L.i1 0))) zero_le_one (by
     filter_upwards [Fr]with ω qI
     rintro⟨hn,yw⟩ hw
     obtain⟨hp,hb⟩:=qI hn hw
     exact⟨⟨⟨hp,yw⟩,hb 0⟩,L.ko a cp.1 ω⟩)
  rw[show ν.real ((L.iE ⁻¹' (B\H))∩(L.gI 0 ⁻¹' B))=_ from L.kP 0 _ _ (hB.diff hH) hB,
   one_mul,mul_comm]at b
  exact b
 have wS (i:Fin 3):W.real (Q i)≤μ.real B*μ.real (B\H):=by
  have b:=L.jg a R (hN.inter (hH.compl.preimage (L.i1 i)))
   ((hB.preimage L.f7).inter ((hB.diff hH).preimage (L.i1 i))) zero_le_one (by
     filter_upwards [Fr]with ω qI
     rintro⟨hn,yw⟩ hw
     obtain⟨hp,hb⟩:=qI hn hw
     exact⟨⟨hp,⟨hb i,yw⟩⟩,L.ko a cp.1 ω⟩)
  rw[show ν.real ((L.iE ⁻¹' B)∩(L.gI i ⁻¹' (B\H)))=_ from L.kP i _ _ hB (hB.diff hH),
   one_mul]at b
  exact b
 have Aq:L.iP H⊆T∪(P∪⋃i,Q i):=by
  intro ω qI
  by_cases hn:ω∈N
  ·right
   obtain hp | ⟨i,hi⟩:=qI
   ·exact Or.inl ⟨hn,hp⟩
   ·exact Or.inr (mem_iUnion.mpr ⟨i,hn,hi⟩)
  ·left
   change(2:ℝ)^k*R<Do (L.iE ω) a
   change¬Do (L.iE ω) a≤(2:ℝ)^k*R at hn
   exact lt_of_not_ge hn
 have BP:W.real (⋃i,Q i)≤3*(μ.real B*μ.real (B\H)):=calc
  _≤∑i,W.real (Q i):=measureReal_iUnion_fintype_le Q
  _≤∑_i:Fin 3,μ.real B*μ.real (B\H):=AC fun i _=>wS i
  _=_:=by simp
 have a1:=(measureReal_mono (μ:=W) Aq (I2 _ _)).trans (measureReal_union_le T _)
 have a2:=measureReal_union_le (μ:=W) P (⋃i,Q i)
 have a3:W.real T≤_:=L.s3 a cp k
 change W.real (L.iP H)≤_+4*μ.real B*μ.real (B\H)
 linarith
variable[I4 μ]
lemma aG.s4(L:aG ν μ){H:Set af}(hH:Ms H)
  (c1:μ H≠0){ε:ℝ}(rr:0<ε):
  ∃a∈H,∃R,d3 μ a R∧0<(L.bI a R).real univ∧
   (L.bI a R).real (L.iP H)≤ε*(L.bI a R).real univ:=by
 obtain⟨c,hc,j3⟩:=iO
 obtain⟨a,ha,es⟩:=og μ hH c1
 have sL:=(tendsto_pow_atTop_nhds_zero_of_lt_one (show(0:ℝ)≤1/2 by norm_num)
  (show(1/2:ℝ)<1 by norm_num)).const_mul (41287680:ℝ)
 rw[mul_zero]at sL
 obtain⟨k,hk⟩:=(sL.eventually_le_const (show 0<ε*c/2 by positivity)).exists
 let M:=(2:ℝ)^(k+1)
 have hM:0<M:=by dsimp[M];positivity
 let δ:=ε*c/(8*M^6)
 have qt:0<δ:=div_pos (mul_pos rr hc) (by positivity)
 obtain⟨R,cp,hm,BJ⟩:=es M δ hM qt
 let B:=IU a (M*R)
 let m:=μ.real (IU a R)
 have gr:μ.real B≤M^3*m:=cp.2 (k+1)
 have norm:c*m^2≤(L.bI a R).real univ:=j3 μ ν L a R cp.1
 refine⟨a,ha,R,cp,lt_of_lt_of_le (mul_pos hc (sq_pos_of_pos hm)) norm,?_⟩
 have wT:4*μ.real B*μ.real (B\H)≤(ε*c/2)*m^2:=calc
  _≤4*μ.real B*(δ*μ.real B):=AE BJ (by positivity)
  _=4*δ*(μ.real B)^2:=by ring
  _≤4*δ*(M^3*m)^2:=AE (pow_le_pow_left₀ measureReal_nonneg gr 2) (by positivity)
  _=_:=by dsimp[δ];field_simp;ring
 have e:=L.rG a cp k hH
 change(L.bI a R).real (L.iP H)≤41287680*(1/2:ℝ)^k*m^2+4*μ.real B*μ.real (B\H)at e
 calc
  _≤_:=e
  _≤ε*c/2*m^2+ε*c/2*m^2:=add_le_add (H3 hk (sq_nonneg _)) wT
  _=ε*(c*m^2):=by ring
  _≤_:=AE norm rr.le
end
section
open Classical Finset
def aT (o v z:af):ℝ×ℝ:=
 ((z 0-o 0)*v 0+(z 1-o 1)*v 1,(z 1-o 1)*v 0-(z 0-o 0)*v 1)
def eU(P:Fg af)(o v:af):=P.filter (fun z=>(aT o v z).2=0)
lemma sf{v:af}(hv:v≠0):0<v 0^2+v 1^2:=by
 by_contra! hn
 have ha:v 0=0:=by nlinarith[sq_nonneg (v 0),sq_nonneg (v 1)]
 have hb:v 1=0:=by nlinarith[sq_nonneg (v 0),sq_nonneg (v 1)]
 exact hv (PiLp.ext (by intro i;fin_cases i<;>assumption))
lemma pE(o:af){v:af}(hv:v≠0):Function.Injective (aT o v):=by
 intro z w he
 have hx:=AP Prod.fst he
 have hy:=AP Prod.snd he
 dsimp[aT]at hx hy
 have gn:(z 0-w 0)*(v 0^2+v 1^2)=0:=by linear_combination v 0*hx-v 1*hy
 have a6:(z 1-w 1)*(v 0^2+v 1^2)=0:=by linear_combination v 1*hx+v 0*hy
 apply PiLp.ext;intro i;fin_cases i
 ·exact sub_eq_zero.mp ((mul_eq_zero.mp gn).resolve_right (sf hv).ne')
 ·exact sub_eq_zero.mp ((mul_eq_zero.mp a6).resolve_right (sf hv).ne')
lemma qW(o v x y:af):
  ((aT o v x).1 - (aT o v y).1)^2 + ((aT o v x).2 - (aT o v y).2)^2 =
    (v 0^2+v 1^2)*Do x y^2:=by
 rw[EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
 simp only[Real.dist_eq,sq_abs,aT];ring
lemma eG{o v x y z:af}
  (hx:(aT o v x).2=0)(hy:(aT o v y).2=0)
  (hz:(aT o v z).2≠0)(hd:Do x y=Do x z):
  (aT o v y).1≠(aT o v z).1∧
  (aT o v x).1=aY (aT o v z).1 ((aT o v z).2^2) (aT o v y).1:=by
 apply(kn _ _ _ _ hz).mp
 have h:=(qW o v x y).trans ((AP (fun d:ℝ=>(v 0^2+v 1^2)*d^2) hd).trans
  (qW o v x z).symm)
 simpa[hx,hy]using h
def jh(o v z:af):=((aT o v z).1,(aT o v z).2^2)
lemma s5{o v:af}(hv:v≠0)(P:Fg af):
  let A:=eU P o v
  let X:=A.image (fun z=>(aT o v z).1)
  let F:=(P\A).image (jh o v)
  bT P A≤2*∑t∈X,((bA X F t).card:ℝ):=by
 classical
 intro A X F
 let B:=P\A
 let x (z):=(aT o v z).1
 let f:=jh o v
 have hA {z} (hz:z∈A):(aT o v z).2=0:=(rq.mp hz).2
 have hB {z} (hz:z∈B):(aT o v z).2≠0:=fun h=>
  (mem_sdiff.mp hz).2 (rq.mpr ⟨(mem_sdiff.mp hz).1,h⟩)
 have n6:I0 x (A:Set af):=fun z hz w hw he=>
  pE o hv (Prod.ext he ((hA hz).trans (hA hw).symm))
 have iE (y z) (hy:y∈A) (hz:z∈B):
   (A.filter (fun a=>Do a y=Do a z)).card≤
   (if f z∈bA X F (x y)then 1 else 0):=by
  let W:=A.filter (fun a=>Do a y=Do a z)
  by_cases hW:W.Nonempty
  ·obtain⟨a,ha⟩:=hW
   obtain⟨tU,he⟩:=rq.mp ha
   obtain⟨yx,tF⟩:=eG (hA tU) (hA hy) (hB hz) he
   have hf:f z∈bA X F (x y):=
    rq.mpr ⟨mem_image_of_mem _ hz,yx,tF▸mem_image_of_mem x tU⟩
   simp only[hf,ite_true];apply card_le_one.mpr
   intro r hr s hs
   obtain⟨sJ,mG⟩:=rq.mp hr
   obtain⟨v3,mH⟩:=rq.mp hs
   exact n6 sJ v3 (((eG (hA sJ) (hA hy) (hB hz) mG).2).trans
    (eG (hA v3) (hA hy) (hB hz) mH).2.symm)
  ·have he:W.card=0:=card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hW)
   change W.card≤_
   rw[he];exact Nat.zero_le _
 have two (t:ℝ):(B.filter fun z=>f z∈bA X F t).card≤2*(bA X F t).card:=by
  let tag (z:af):=(decide ((aT o v z).2<0),f z)
  calc
   _≤((univ:Fg Bool)×ˢ bA X F t).card:=by
    apply card_le_card_of_injOn tag
    ·intro z hz;exact If.mpr ⟨mem_univ _,(rq.mp hz).2⟩
    ·intro z _ w _ he
     have As:(aT o v z).1=(aT o v w).1:=AP (fun k:Bool×(ℝ×ℝ)=>k.2.1) he
     have mG:(aT o v z).2^2=(aT o v w).2^2:=AP (fun k:Bool×(ℝ×ℝ)=>k.2.2) he
     have mH:decide ((aT o v z).2<0)=decide ((aT o v w).2<0):=AP Prod.fst he
     apply pE o hv (Prod.ext As ?_)
     rcases sq_eq_sq_iff_eq_or_eq_neg.mp mG with h | h
     ·exact h
     ·by_cases hs:(aT o v z).2<0
      ·have hw:(aT o v w).2<0:=by simpa[hs]using mH.symm
       linarith
      ·have hw:¬(aT o v w).2<0:=by simpa[hs]using mH.symm
       linarith
   _=_:=by simp
 have H:(∑a∈A,∑y∈A.erase a,(B.filter (fun z=>Do a y=Do a z)).card)≤
   2*∑t∈X,(bA X F t).card:=by
  calc
   _≤∑a∈A,∑y∈A,(B.filter (fun z=>Do a y=Do a z)).card:=
    AC fun a _=>sum_le_sum_of_subset (erase_subset a A)
   _=∑y∈A,∑z∈B,(A.filter (fun a=>Do a y=Do a z)).card:=by
    simp only[card_filter];rw[sum_comm];apply Co rfl;intro y _;rw[sum_comm]
   _≤∑y∈A,∑z∈B,(if f z∈bA X F (x y)then 1 else 0):=
    AC fun y hy=>AC fun z hz=>iE y z hy hz
   _≤∑y∈A,2*(bA X F (x y)).card:=by
    apply AC fun y _=> ?_;rw[←card_filter];exact two _
   _=_:=by rw[←mul_sum];congr 1;exact(sum_image (f:=fun t=>(bA X F t).card) n6).symm
 dsimp[bT]
 exact_mod_cast H
lemma ln(P:Fg af)(o:af){v:af}(hv:v≠0)
  {b:ℕ}(hb:0<b)(hn:b^19≤P.card):
  (b:ℝ)*(bT P (eU P o v))^2≤1060*(P.card:ℝ)^4:=by
 let A:=eU P o v
 let X:=A.image (fun z=>(aT o v z).1)
 let F:=(P\A).image (jh o v)
 have hX:X.card≤P.card:=card_image_le.trans (CO (H4 ..))
 have hF:F.card≤P.card:=card_image_le.trans (CO sdiff_subset)
 have c1 (f) (hf:f∈F):0<f.2:=by
  obtain⟨z,hz,rfl⟩:=mem_image.mp hf
  apply sq_pos_of_ne_zero
  exact fun h=>(mem_sdiff.mp hz).2 (rq.mpr ⟨(mem_sdiff.mp hz).1,h⟩)
 let S:ℝ:=∑t∈X,((bA X F t).card:ℝ)
 have hh:=lZ X F c1 hX hF hb hn
 have HS:(b:ℝ)*S^2≤265*(P.card:ℝ)^4:=by
  change _*(∑t∈X,((bA X F t).card:ℝ))^2≤_
  exact_mod_cast hh
 have hM:0≤bT P A:=sum_nonneg fun _ _=>sum_nonneg fun _ _=>GE _
 have bt:bT P A≤2*S:=s5 hv P
 have HI:0≤(b:ℝ):=by positivity
 calc
  _≤(b:ℝ)*(2*S)^2:=AE (pow_le_pow_left₀ hM bt 2) HI
  _=4*((b:ℝ)*S^2):=by ring
  _≤4*(265*(P.card:ℝ)^4):=by gcongr
  _=_:=by ring
lemma nU(o v:af)(r:ℝ):
  aT o v (r•v+ᵥ o)=(r*(v 0^2+v 1^2),0):=by
 apply Prod.ext<;>simp[aT,vadd_eq_add,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]<;>ring
lemma lq(P:Fg af)(o:af){v:af}(hv:v≠0):
  Collinear ℝ (eU P o v:Set af):=by
 apply(collinear_iff_exists_forall_eq_smul_vadd (k:=ℝ) _).mpr
 refine⟨o,v,?_⟩;intro z hz
 let r:=(aT o v z).1/(v 0^2+v 1^2)
 refine⟨r,pE o hv ?_⟩
 rw[nU]
 exact Prod.ext (by dsimp[r];field_simp[(sf hv).ne']) (rq.mp hz).2
lemma iQ{P T:Fg af}(sW:T⊆P)
  (hT:Collinear ℝ (T:Set af)):∃o v,v≠0∧T⊆eU P o v:=by
 obtain⟨o,v,h⟩:=(collinear_iff_exists_forall_eq_smul_vadd (k:=ℝ) _).mp hT
 by_cases hv:v=0
 ·let e:af:=WithLp.toLp 2 (fun _=>1)
  have he:e≠0:=by intro h;have:=AP (fun a:af=>a 0) h;norm_num[e]at this
  refine⟨o,e,he,?_⟩;intro z hz
  obtain⟨r,hr⟩:=h z hz
  have HJ:z=o:=by simpa[hv]using hr
  exact rq.mpr ⟨sW hz,by simp[HJ,aT]⟩
 ·refine⟨o,v,hv,?_⟩;intro z hz
  obtain⟨r,hr⟩:=h z hz
  exact rq.mpr ⟨sW hz,by rw[hr,nU]⟩
lemma iv{P T:Fg af}(hP:ai P)
  (sW:T⊆P)(hT:Collinear ℝ (T:Set af)){b:ℕ}(hb:0<b)(hn:b^19≤P.card):
  ∃E:ℝ,0≤E∧(b:ℝ)*E^2≤1060*(P.card:ℝ)^4∧
   cR T≤2*(3*cI P-cR P)+E:=by
 obtain⟨o,v,hv,hs⟩:=iQ sW hT
 let A:=eU P o v
 refine⟨bT P A,sum_nonneg fun _ _=>sum_nonneg fun _ _=>GE _,ln P o hv hb hn,?_⟩
 have a6:=jK hP (show A⊆P from H4 ..) (lq P o hv)
 have hTA:(T.card:ℝ)≤A.card:=by exact_mod_cast CO hs
 have gr:cR T≤cR A:=by
  unfold cR
  rcases T.card.eq_zero_or_pos with ht | ht
  ·rw[ht];norm_num;rcases A.card.eq_zero_or_pos with ha | ha
   ·simp[ha]
   ·have:(1:ℝ)≤A.card:=by exact_mod_cast ha
    positivity
  ·have:(1:ℝ)≤T.card:=by exact_mod_cast ht
   gcongr
 linarith
lemma fq{ε:ℝ}(rr:0<ε):
  ∃δ:ℝ,0<δ∧∃N:ℕ,∀P:Fg af,N≤P.card→ai P→
   cI P≤(1/3+δ)*(P.card:ℝ)^2→
   ∀T⊆P,Collinear ℝ (T:Set af)→(T.card:ℝ)<ε*P.card:=by
 let e:=ε^2/4
 have he:0<e:=by dsimp[e];positivity
 obtain⟨b,hb⟩:=exists_nat_gt (1060/e^2)
 have sC:0<b:=by exact_mod_cast(show(0:ℝ)<b from lt_trans (by positivity) hb)
 have HK:1060<(b:ℝ)*e^2:=(div_lt_iff₀ (sq_pos_of_pos he)).mp hb
 obtain⟨m,hm⟩:=exists_nat_gt (12/ε^2)
 refine⟨ε^2/24,by positivity,max (b^19) m,?_⟩
 intro P hN hP hD T sW hT
 let n:ℝ:=P.card
 let t:ℝ:=T.card
 have Fs:=le_trans (le_max_left ..) hN
 have HM:=le_trans (le_max_right ..) hN
 have HN:(m:ℝ)≤n:=by dsimp[n];exact_mod_cast HM
 have DG:12<n*ε^2:=(div_lt_iff₀ (sq_pos_of_pos rr)).mp (hm.trans_le HN)
 have hn:0<n:=by dsimp[n];exact_mod_cast(lt_of_lt_of_le (pow_pos sC _) Fs)
 obtain⟨E,hE,uh,vB⟩:=iv hP sW hT sC Fs
 have fZ:E≤e*n^2:=by
  by_contra! h
  have a6:1060*n^4<(b:ℝ)*e^2*n^4:=mul_lt_mul_of_pos_right HK (pow_pos hn _)
  have bt:(b:ℝ)*(e*n^2)^2<(b:ℝ)*E^2:=by gcongr
  change(b:ℝ)*E^2≤1060*n^4 at uh
  nlinarith only[a6,bt,uh]
 change cI P≤(1/3+ε^2/24)*n^2 at hD
 change t*(t-1)≤2*(3*cI P-n*(n-1))+E at vB
 have ht:t≤n:=by dsimp[t,n];exact_mod_cast CO sW
 have HO:t^2<(ε*n)^2:=by
  have hh:=mul_lt_mul_of_pos_right DG hn
  dsimp[e]at fZ
  nlinarith only[hh,hD,vB,fZ,ht]
 change t<ε*n
 nlinarith only[HO,mul_pos rr hn,sq_nonneg (ε*n-t)]
end
section
open Filter Topology
def fE(a:af)(R:ℝ):On af→ℝ
 | OnePoint.infty=>0
 | Oe x=>Real.exp (-(Do x a/R))
lemma nA(a:af){R:ℝ}(hR:0<R):
  IV (fE a R):=by
 rw[OnePoint.continuous_iff,coclosedCompact_eq_cocompact]
 exact⟨Real.tendsto_exp_neg_atTop_nhds_zero.comp
  ((tendsto_dist_right_cocompact_atTop a).atTop_div_const hR),by
    change IV (fun x:af=>Real.exp (-(Do x a/R)))
    fun_prop⟩
def bJ(a:af)(R τ:ℝ)(ψ:ℝ→ℝ):
  On af×On af→ℝ
 | (Oe x,Oe y)=>cu a R τ ψ x y
 | _=>0
lemma dS (a : af) {R τ : ℝ} (hR : 0 < R) (v5 : 0 < τ)
  {ψ:ℝ→ℝ}(hc:IV ψ)(lo:∀t,0≤ψ t)(hi:∀t,ψ t≤1)
  (hs:∀t,1≤t→ψ t=0):
  IV (bJ a R τ ψ):=by
 let W:=bJ a R τ ψ
 have hn (s:On af×On af):0≤W s:=by
  obtain⟨x,y⟩:=s
  cases x<;>cases y
  all_goals first | exact le_rfl | exact IR (Real.exp_pos _).le (lo _)
 have iE (s:On af×On af):W s≤fE a R s.1:=by
  obtain⟨x,y⟩:=s
  cases x<;>cases y
  all_goals first | exact le_rfl | exact(Real.exp_pos _).le |
   exact(AE (hi _) (Real.exp_pos _).le).trans_eq (mul_one _)
 have gI (s:On af×On af):W s≤Real.exp τ*fE a R s.2:=by
  obtain⟨x,y⟩:=s
  cases x<;>cases y
  all_goals try first | exact IR (Real.exp_pos _).le (Real.exp_pos _).le |
   exact IR (Real.exp_pos _).le le_rfl
  rename_i x y
  exact(i8 hR v5 lo hs).trans
   (AE (iE (Oe y,Oe x)) (Real.exp_pos _).le)
 have Ft:=nA a hR
 rw[continuous_iff_continuousAt]
 rintro⟨x,y⟩
 cases x with
 | infty=>
  exact squeeze_zero hn iE ((Ft.comp IZ).continuousAt (x:=(OnePoint.infty,y)))
 | coe x=>
  cases y with
  | infty=>
   have he:Te (fun p:On af×On af=>fE a R p.2)
          (𝓝 (Oe x,OnePoint.infty)) (𝓝 0):=(Ft.comp I3).continuousAt
   have hb:=he.const_mul (Real.exp τ)
   rw[mul_zero]at hb
   exact squeeze_zero hn gI hb
  | coe y=>
   apply((OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe).continuousAt_iff
    (x:=(x,y))).mp
   change ContinuousAt (fun p:af×af=>Real.exp (-(Do p.1 a/R))*
    ψ (Do p.1 p.2/(τ*R))) (x,y)
   fun_prop
end
section
open Classical Filter MeasureTheory Set Topology
def aw(p:Fin 4→af)(i:Fin 4):On af:=p i
lemma bn:Topology.IsOpenEmbedding aw:=
 .piMap (fun _:Fin 4=>OnePoint.isOpenEmbedding_coe)
def bq:Set (Fin 4→af):=
 {p | ∀i:Fin 3,Do (p 0) (p (0:Fin 3).succ)=Do (p 0) (p i.succ)}
lemma g2:IsClosed bq:=by
 rw[bq,ofPred_forall]
 apply isClosed_iInter
 intro i
 apply isClosed_eq<;>fun_prop
lemma l1{q:Fin 4→On af}
  (hq:q∈closure (aw '' bq))(a:af){R τ:ℝ}
  (hR:0<R)(v5:0<τ)(i j:Fin 3):
  bJ a R τ b9 (q 0,q i.succ)=
   bJ a R τ b9 (q 0,q j.succ):=by
 let W:=bJ a R τ b9
 have hW:IV W:=dS a hR v5 gu
  dI dJ fun _ h=>fD h
 have he (k:Fin 3):IV (fun z:Fin 4→On af=>W (z 0,z k.succ)):=
  hW.comp ((continuous_apply _).prodMk (continuous_apply _))
 apply closure_minimal (t:={z:Fin 4→On af | W (z 0,z i.succ)=W (z 0,z j.succ)})
  ?_ (isClosed_eq (he i) (he j)) hq
 rintro z ⟨p,hp,rfl⟩
 exact mw ((hp i).symm.trans (hp j))
lemma d5{q:Fin 4→On af}
  (hq:q∈closure (aw '' bq)){i:Fin 3}{x y:af}
  (hp:q 0=Oe x)(hb:q i.succ=Oe y):
  ∃p∈bq,aw p=q:=by
 let R:=Do x y+1
 have hR:0<R:=by dsimp[R];positivity
 have norm:bJ x R 4 b9 (q 0,q i.succ)=1:=by
  rw[hp,hb]
  change Real.exp (-(Do x x/R))*b9 (Do x y/(4*R))=1
  rw[dist_self,zero_div,neg_zero,Real.exp_zero,one_mul,je]
  rw[div_le_iff₀ (by positivity)]
  dsimp[R]
  linarith[dist_nonneg (x:=x) (y:=y)]
 have tW (j:Fin 3):∃z:af,q j.succ=Oe z:=by
  have eq:=l1 hq x hR (show(0:ℝ)<4 by norm_num) i j
  cases hj:q j.succ with
  | coe z=>exact⟨z,rfl⟩
  | infty=>
   rw[norm,hp,hj]at eq
   exact False.elim (one_ne_zero eq)
 have mQ (j:Fin 4):∃z:af,q j=Oe z:=
  Fin.cases ⟨x,hp⟩ tW j
 choose p vo using mQ
 have e:aw p=q:=funext fun j=>(vo j).symm
 refine⟨p,?_,e⟩
 have wb:p∈aw ⁻¹' closure (aw '' bq):=by
  change aw p∈closure (aw '' bq)
  rwa[e]
 rwa[←bn.isEmbedding.closure_eq_preimage_closure_image,
  g2.closure_eq]at wb
end
section
open Classical Filter MeasureTheory Set Topology
open scoped ENNReal
def fI:On af≃ₜ Metric.sphere (0:EuclideanSpace ℝ (Fin 3)) 1:=
 onePointEquivSphereOfFinrankEq (by simp[af,finrank_euclideanSpace])
scoped instance tH:MetricSpace (On af):=
 Topology.IsEmbedding.comapMetricSpace fI fI.isEmbedding
scoped instance sg:Ma (On af):=borel _
scoped instance t8:BorelSpace (On af):=⟨rfl⟩
scoped instance qy:Se (On af):=
 fI.isEmbedding.secondCountableTopology
lemma gv{p:Fin 4→af}
  (hp:aw p∈closure (aw '' bq)):p∈bq:=by
 have h:p∈aw ⁻¹' closure (aw '' bq):=hp
 rwa[←bn.isEmbedding.closure_eq_preimage_closure_image,
  g2.closure_eq]at h
def fc(μ:Me (On af))(ν:Me (Fin 4→On af))
  (nB:∀ᵐ q∂ν,q∈closure (aw '' bq))
  (sh:∀(i:Fin 3) (s t:Set (On af)),Ms s→Ms t→
    ν.real {q | q 0∈s∧q i.succ∈t}=μ.real s*μ.real t):
  aG (ν.comap aw) (μ.comap Oe) where
 iE p:=p 0
 gI i p:=p i.succ
 f7:=measurable_pi_apply _
 i1 _:=measurable_pi_apply _
 kP i s t hs ht:=by
  let e:=(OnePoint.isOpenEmbedding_coe (X:=af)).measurableEmbedding
  let f:=bn.measurableEmbedding
  let S:=Oe '' s
  let T:=Oe '' t
  let A:={p:Fin 4→af | p 0∈s∧p i.succ∈t}
  let B:={q:Fin 4→On af | q 0∈S∧q i.succ∈T}
  have HP:aw '' A=ᵐ[ν] B:=by
   filter_upwards [nB]with q hq
   apply propext
   constructor
   ·rintro⟨p,hp,rfl⟩
    exact⟨⟨p 0,hp.1,rfl⟩,⟨p i.succ,hp.2,rfl⟩⟩
   ·rintro⟨⟨x,hx,tF⟩,⟨y,hy,xp⟩⟩
    obtain⟨p,_,rfl⟩:=d5 hq tF.symm xp.symm
    exact⟨p,⟨OnePoint.coe_injective tF▸hx,OnePoint.coe_injective xp▸hy⟩,rfl⟩
  calc
   _=ν.real (aw '' A):=AP ENNReal.toReal (f.comap_apply ν A)
   _=ν.real B:=AP ENNReal.toReal (measure_congr HP)
   _=μ.real S*μ.real T:=sh i S T (e.measurableSet_image' hs) (e.measurableSet_image' ht)
   _=_:=by simp only[Measure.real,e.comap_apply,S,T]
 qV:=by
  rw[ae_iff,bn.measurableEmbedding.comap_apply]
  apply measure_mono_null _ (ae_iff.mp nB)
  rintro q ⟨p,hp,rfl⟩ hq
  exact hp (gv hq)
end
section
open Classical Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal
def aV(a:af)(R:ℝ)(q:Fin 4→On af):=
 bJ a R (1/100) b9 (q 0,q (0:Fin 3).succ)
lemma bF(a:af){R:ℝ}(hR:0<R):
  IV (aV a R):=
 (dS a hR (by norm_num:(0:ℝ)<1/100) gu
   dI dJ (fun _ h=>fD h)).comp
   ((continuous_apply _).prodMk (continuous_apply _))
lemma dO(a:af)(R:ℝ)(q:Fin 4→On af):
  0≤aV a R q:=by
 unfold aV
 cases q 0<;>cases q (0:Fin 3).succ
 all_goals first | exact le_rfl | exact IR (Real.exp_pos _).le (dI _)
def b5(ν:Me (Fin 4→On af))(a:af)(R:ℝ):=
 ν.withDensity (fun q=>ENNReal.ofReal (aV a R q))
variable(μ:Me (On af))(ν:Me (Fin 4→On af))
variable(nB:∀ᵐ q∂ν,q∈closure (aw '' bq))
variable(sh:∀(i:Fin 3) (s t:Set (On af)),Ms s→Ms t→
   ν.real {q | q 0∈s∧q i.succ∈t}=μ.real s*μ.real t)
lemma nC (a:af){R:ℝ}(hR:0<R):
  ((fc μ ν nB sh).bI a R).map aw=b5 ν a R:=by
 let L:=fc μ ν nB sh
 let f:=bn.measurableEmbedding
 let F:=fun q=>ENNReal.ofReal (aV a R q)
 have hF:Measurable F:=(bF a hR).measurable.ennreal_ofReal
 have support:∀ᵐ q∂ν.withDensity F,q∈range aw:=by
  rw[ae_withDensity_iff hF]
  filter_upwards [nB]with q hq
  intro hw
  cases h0:q 0 with
  | infty=>
   simp[F,aV,h0,bJ]at hw
  | coe x=>
   cases h1:q (0:Fin 3).succ with
   | infty=>
    change q 1=OnePoint.infty at h1
    simp[F,aV,h0,h1,bJ]at hw
   | coe y=>
    obtain⟨p,_,hp⟩:=d5 hq h0 h1
    exact⟨p,hp⟩
 have map:(L.bI a R).map aw=((ν.comap aw).map aw).withDensity F:=by
  ext s hs
  rw[f.map_apply,aG.bI,withDensity_apply _ (f.measurable hs),
   withDensity_apply _ hs,setLIntegral_map hs hF f.measurable]
  rfl
 rw[f.map_comap,←restrict_withDensity f.measurableSet_range,Measure.restrict_eq_self_of_ae_mem support]at map
 exact map
include nB sh
lemma g3[I4 μ][I4 ν]{H:Set af}
  (hH:Ms H)(gr:μ (Oe '' H)≠0){ε:ℝ}(rr:0<ε):
  ∃a∈H,∃R,d3 (μ.comap Oe) a R∧
   0<(b5 ν a R).real univ∧
   (b5 ν a R).real {q | ∃i,q i∉Oe '' H}≤
     ε*(b5 ν a R).real univ:=by
 let L:=fc μ ν nB sh
 let f:=bn.measurableEmbedding
 have mh:(μ.comap Oe) H≠0:=by
  rwa[OnePoint.isOpenEmbedding_coe.measurableEmbedding.comap_apply]
 obtain⟨a,ha,R,cp,gk,vC⟩:=L.s4 hH mh rr
 have map:=nC μ ν nB sh a cp.1
 have s6:(b5 ν a R).real univ=(L.bI a R).real univ:=by
  rw[←map,Measure.real,f.map_apply,preimage_univ]
  rfl
 refine⟨a,ha,R,cp,s6.symm▸gk,?_⟩
 rw[s6,←map,Measure.real,f.map_apply]
 have eq:aw ⁻¹' {q:Fin 4→On af | ∃i,q i∉Oe '' H}=L.iP H:=by
  ext p
  change(∃i,Oe (p i)∉Oe '' H)↔(p 0∉H∨∃i:Fin 3,p i.succ∉H)
  simp only[OnePoint.coe_injective.mem_set_image]
  exact Fin.exists_fin_succ
 rw[eq]
 exact vC
omit nB sh
lemma g4(ν:Me (Fin 4→On af))(a:af){R:ℝ}
  (hR:0<R):
  (b5 ν a R).real univ=∫q,aV a R q∂ν:=by
 rw[b5,fX _ MeasurableSet.univ,Measure.restrict_univ,
  integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (dO a R))
   (bF a hR).measurable.aestronglyMeasurable]
end
section
open Classical Finset
open scoped BigOperators
def aI(P:Fg af)(x a b c:af):Prop:=
 a≠b∧a≠c∧b≠c∧br P x (Do x a)={a,b,c}
lemma aI.oh{P:Fg af}{x a b c:af}
  (h:aI P x a b c):aI P x b a c:=by
 obtain⟨dE,rp,ps,hF⟩:=h
 have hb:b∈br P x (Do x a):=hF▸by simp
 have hd:Do x b=Do x a:=(rq.mp hb).2
 exact⟨dE.symm,ps,rp,by rw[hd,hF,insert_comm]⟩
lemma aI.kQ{P:Fg af}{x a b c:af}
  (h:aI P x a b c):aI P x a c b:=by
 exact⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.trans (by rw[pair_comm])⟩
lemma aI.cw{P:Fg af}{x a b c:af}
  (h:aI P x a b c):Do x a=Do x b∧Do x a=Do x c:=by
 have hb:b∈br P x (Do x a):=h.2.2.2▸by simp
 have hc:c∈br P x (Do x a):=h.2.2.2▸by simp
 exact⟨(rq.mp hb).2.symm,(rq.mp hc).2.symm⟩
def aP(P:Fg af)(x a b:af):ℕ:=
 (P.filter (aI P x a b)).card
lemma ji(P:Fg af)(x a b:af):
  aP P x a b=
   if(br P x (Do x a)).card=3∧a∈P.erase x∧
    b∈(br P x (Do x a)).erase a then 1 else 0:=by
 let F:=br P x (Do x a)
 have fH (c:af) (hc:aI P x a b c):
   a∈F∧b∈F∧c∈F:=by
  change a∈br P x (Do x a)∧_∧_
  dsimp[F]
  rw[hc.2.2.2]
  simp
 split
 ·rename_i H
  obtain⟨d1,ha,hb⟩:=H
  have Fu:a∈F:=rq.mpr ⟨ha,rfl⟩
  have he:((F.erase a).erase b).card=1:=by
   rw[card_erase_of_mem hb,card_erase_of_mem Fu,show F.card=3 from d1]
  obtain⟨c,hc⟩:=card_eq_one.mp he
  have HQ:c∈(F.erase a).erase b:=hc▸mem_singleton_self _
  obtain⟨Ct,xX,HT⟩:=(by simpa only[mem_erase]using HQ:c≠b∧c≠a∧c∈F)
  have hF:F={a,b,c}:=by
   calc
    F=insert a (F.erase a):=(insert_erase Fu).symm
    _=insert a (insert b ((F.erase a).erase b)):=by rw[insert_erase hb]
    _=_:=by rw[hc]
  apply card_eq_one.mpr
  refine⟨c, ?_⟩
  ext d
  constructor
  ·intro hd
   have hg:=(rq.mp hd).2
   have HU:=(fH d hg).2.2
   have xc:d∈(F.erase a).erase b:=mem_erase.mpr ⟨hg.2.2.1.symm,
    mem_erase.mpr ⟨hg.2.1.symm,HU⟩⟩
   rwa[hc]at xc
  ·intro hd
   obtain rfl:=mem_singleton.mp hd
   exact rq.mpr ⟨mem_of_mem_erase (rq.mp HT).1,
    (mem_erase.mp hb).1.symm,xX.symm,Ct.symm,hF⟩
 ·rename_i H
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro c hc
  have hg:=(rq.mp hc).2
  obtain⟨ha,hb,_⟩:=fH c hg
  apply H
  refine⟨?_,(rq.mp ha).1,mem_erase.mpr ⟨hg.1.symm,hb⟩⟩
  rw[hg.2.2.2]
  simp[hg.1,hg.2.1,hg.2.2.1]
lemma cf(P:Fg af)(x a:af):
  ∑b∈P,aP P x a b=
   if a∈P.erase x∧(br P x (Do x a)).card=3 then 2 else 0:=by
 let F:=br P x (Do x a)
 simp_rw[ji]
 split
 ·rename_i H
  simp only[H.1,H.2,true_and,sum_boole]
  have dh:F.erase a⊆P:=fun b hb=>
   mem_of_mem_erase (rq.mp (mem_of_mem_erase hb:b∈F)).1
  have hf:P.filter (fun b=>b∈F.erase a)=F.erase a:=by
   ext b;simp only[rq];exact and_iff_right_of_imp (fun hb=>dh hb)
  change(P.filter (fun b=>b∈F.erase a)).card=2
  rw[hf,card_erase_of_mem (show a∈F from rq.mpr ⟨H.1,rfl⟩),H.2]
 ·rename_i H
  apply sum_eq_zero
  intro b _
  rw[if_neg]
  tauto
def eH(P:Fg af):ℝ:=
 ∑x∈P,∑a∈P,∑b∈P,(aP P x a b:ℝ)
lemma f8(P:Fg af):
  eH P=2*(cR P-ah P):=by
 unfold eH ah
 have hc (x a:af):∑b∈P,(aP P x a b:ℝ)=
   ((if a∈P.erase x∧(br P x (Do x a)).card=3 then 2 else 0:ℕ):ℝ):=by
  rw[←Nat.cast_sum,cf]
 simp_rw[hc]
 have yy (x:af):∑a∈P,(↑(if a∈P.erase x∧
   (br P x (Do x a)).card=3 then 2 else 0:ℕ):ℝ)=
   2*(((P.erase x).card:ℝ)-∑a∈P.erase x,
    if(br P x (Do x a)).card=3 then 0 else 1):=by
  rw[←sum_erase P (a:=x) (show(↑(if x∈P.erase x∧
   (br P x (Do x x)).card=3 then 2 else 0:ℕ):ℝ)=0 by simp)]
  rw[show((P.erase x).card:ℝ)=∑_a∈P.erase x,(1:ℝ) by simp,
   ←sum_sub_distrib,mul_sum]
  apply Co rfl
  intro a ha
  by_cases H:(br P x (Do x a)).card=3<;>simp[ha,H]
 simp_rw[yy,←mul_sum,sum_sub_distrib]
 congr 2
 rw[←la]
 simp only[←Nat.cast_sum,jc]
end
namespace ao
open Classical Finset
def eV(P S:Fg af)(x:af):=
 P.filter (fun a=>∀s∈S,Do x s<Do x a)
def ek(P:Fg af)(x:af):ℕ:=
 ∑a∈P.erase x,if(br P x (Do x a)).card=3 then 0 else 1
lemma t9(P:Fg af):(∑x∈P,(ek P x:ℝ))=ah P:=by
 unfold ek ah
 push_cast
 apply Co rfl fun x _=>Co rfl fun a _=> ?_
 split<;>rfl
lemma tI(P S:Fg af){x:af}(hs:S.Nonempty)
  {B:Fg af}(hB:eV P S x⊆B):
  (eV P S x).card≤ek P x+∑a∈B,∑b∈B,(B.filter (aI P x a b)).card:=by
 let T:=eV P S x
 let fk (a:af):=(br P x (Do x a)).card=3
 let G:=T.filter fk
 let E:=T.filter fun a=>¬fk a
 have sW:T⊆P.erase x:=by
  intro z hz
  obtain⟨HV,DH⟩:=rq.mp hz
  obtain⟨w,hw⟩:=hs
  exact mem_erase_of_ne_of_mem (fun he=>by
   have h:=DH w hw;rw[he,dist_self]at h;exact h.not_ge dist_nonneg) HV
 have hE:E.card≤ek P x:=by
  have he:ek P x=((P.erase x).filter fun a=>¬fk a).card:=by
   rw[card_eq_sum_ones,sum_filter]
   unfold ek fk
   apply Co rfl
   intro a _
   split<;>simp_all
  rw[he];exact CO (filter_subset_filter _ sW)
 have hG (a:af) (ha:a∈G):1≤∑b∈B,(B.filter (aI P x a b)).card:=by
  obtain⟨Fv,Cs⟩:=rq.mp ha
  have c1:0<∑b∈P,aP P x a b:=by
   rw[cf,if_pos ⟨sW Fv,Cs⟩];decide
  obtain⟨b,hb,sC⟩:=sum_pos_iff.mp c1
  obtain⟨c,hc⟩:=card_pos.mp sC
  obtain⟨C7,hg⟩:=rq.mp hc
  obtain⟨At,Au⟩:=aI.cw hg
  have fH {w:af} (hw:w∈P) (he:Do x a=Do x w):w∈B:=
   hB (rq.mpr ⟨hw,fun z hz=>((rq.mp Fv).2 z hz).trans_eq he⟩)
  change 0<∑b∈B,(B.filter (aI P x a b)).card
  apply sum_pos_iff.mpr
  exact⟨b,fH hb At,card_pos.mpr ⟨c,rq.mpr ⟨fH C7 Au,hg⟩⟩⟩
 have hg:G.card≤∑a∈B,∑b∈B,(B.filter (aI P x a b)).card:=by
  calc
   _=∑_a∈G,1:=by simp
   _≤∑a∈G,∑b∈B,(B.filter (aI P x a b)).card:=AC hG
   _≤_:=I5 ((H4 ..).trans hB) (fun _ _ _=>Nat.zero_le _)
 have hc:=card_filter_add_card_filter_not (s:=T) fk
 change G.card+E.card=T.card at hc
 change T.card≤_
 omega
lemma qX (P S : Fg af) (K : ℝ) (hs : S.Nonempty)
  (gZ:I0 (fun p:af=>p 1) (S:Set af))
  (cJ:∀p∈P,-K≤p 1∧p 1≤K):
  ∃Y:Piece→Fg af,(∀d,Y d⊆P)∧
   (∑d∈dj P K S,(Y d).card)=P.card∧
   (∑x∈P,(eV P S x).card)≤(∑x∈P,ek P x)+
     ∑d∈dj P K S,∑x∈Y d,∑a∈bu P d,∑b∈bu P d,
          ((bu P d).filter (aI P x a b)).card:=by
 let kF (x:af) (hx:x∈P):=r8 P S K gZ hs hx (cJ _ hx).1 (cJ _ hx).2
 let aL (x:af):Piece:=if h:x∈P then(kF x h).choose else⟨0,∅⟩
 have uj (x:af) (hx:x∈P):aL x∈dj P K S∧x∈(aL x).sS:=by
  simpa only[aL,dif_pos hx]using(kF x hx).choose_spec
 let Y (d:Piece):=P.filter (aL ·=d)
 let W (d:Piece) (x:af):=∑a∈bu P d,∑b∈bu P d,
  ((bu P d).filter (aI P x a b)).card
 refine⟨Y,fun _=>H4 ..,(card_eq_sum_card_fiberwise (fun x hx=>(uj x hx).1)).symm,?_⟩
 have oi (x:af) (hx:x∈P):(eV P S x).card≤ek P x+W (aL x) x:=by
  apply tI P S hs
  obtain⟨_,u,hu,i,_,j,_,he⟩:=lb (uj x hx).1
  intro a ha
  obtain⟨Dn,x7⟩:=rq.mp ha
  exact rq.mpr ⟨Dn,x,(uj x hx).2,by rw[←he];exact x7 u hu⟩
 have dU:(∑x∈P,W (aL x) x)=∑d∈dj P K S,∑x∈Y d,W d x:=by
  symm
  calc
   _=∑d∈dj P K S,∑x∈Y d,W (aL x) x:=by
    apply Co rfl fun d _=>Co rfl fun x hx=> ?_
    rw[(rq.mp hx).2]
   _=_:=sum_fiberwise_of_maps_to (fun x hx=>(uj x hx).1) _
 exact(AC oi).trans_eq (by rw[IW,dU])
def ea(P:Fg af)(C:ℝ):Prop:=
 ∀Y⊆P,∀B⊆P,
  ((∑ x ∈ Y, ∑ a ∈ B, ∑ b ∈ B, (B.filter (aI P x a b)).card : ℕ) : ℝ) ≤
    C*((Y.card:ℝ)^(2/3:ℝ)*(B.card:ℝ)^(4/3:ℝ)+(B.card:ℝ)^2+(P.card:ℝ)^(17/9:ℝ))
def cS(P:Fg af)(K:ℝ)(k:ℕ)(S:Fg af):=
 ∑d∈bQ P K S,((bu P d).card/(P.card:ℝ))^k
def eI(P S:Fg af):ℝ:=
 ((∑x∈P,(eV P S x).card:ℕ):ℝ)/(P.card:ℝ)^2
lemma yA{a b n:ℝ}(ha:0≤a)(hb:0≤b)(hn:0<n):
  (a^(2/3:ℝ)*b^(4/3:ℝ)+b^2+n^(17/9:ℝ))/n^2=
    (a/n)^(2/3:ℝ)*(b/n)^(4/3:ℝ)+(b/n)^2+n^(-1/9:ℝ):=by
 rw[Real.div_rpow ha hn.le,Real.div_rpow hb hn.le,div_mul_div_comm,←Real.rpow_add hn,
  div_pow,show(2/3:ℝ)+4/3=2 by norm_num,Real.rpow_two,
  show(-1/9:ℝ)=17/9-(2:ℕ) by norm_num,Real.rpow_sub_natCast hn.ne']
 ring
lemma oj(P S:Fg af)(K C:ℝ)(hn:0<P.card)
  (hS:S⊆P)(h3:3≤S.card)(sU:aB S)(hc:ai P)
  (cJ:∀p∈P,-K≤p 1∧p 1≤K)
  (hx:I0 (fun p:af=>p 0) (P:Set af))
  (hy:I0 (fun p:af=>p 1) (P:Set af))
  (hC:0≤C)(oi:ea P C):
  eI P S≤ah P/(P.card:ℝ)^2+
   C*((cS P K 4 S)^(1/3:ℝ)+cS P K 2 S+
    152*S.card*(P.card:ℝ)^(-1/9:ℝ)):=by
 let D:=dj P K S
 let n:=(P.card:ℝ)
 have iB:0<n:=by dsimp[n];exact_mod_cast hn
 obtain⟨Y,BQ,hY,ht⟩:=qX P S K (card_pos.mp (by omega)) (hy.mono hS) cJ
 let a (d:Piece):=(Y d).card/n
 let b (d:Piece):=(bu P d).card/n
 have ha (d:Piece):0≤a d:=by dsimp[a];positivity
 have hb (d:Piece):0≤b d:=by dsimp[b];positivity
 have gr:∑d∈D,a d=1:=by
  dsimp[a];rw[←sum_div,div_eq_one_iff_eq iB.ne']
  dsimp[D,n]
  exact_mod_cast hY
 have xq:=my D a b (fun d _=>ha d) (fun d _=>hb d)
 rw[gr,Real.one_rpow,one_mul]at xq
 have fN:(D.card:ℝ)≤152*S.card:=by
  exact_mod_cast(nR hS cJ sU (nS hc hS) h3 (hx.mono hS) (hy.mono hS)).trans
   (Nat.mul_le_mul_left _ (show(aX S).card≤S.card from CO (H4 ..)))
 let W (d:Piece):ℕ:=∑x∈Y d,∑a∈bu P d,∑b∈bu P d,
  ((bu P d).filter (aI P x a b)).card
 have bound (d:Piece):(W d:ℝ)/n^2≤C*((a d)^(2/3:ℝ)*(b d)^(4/3:ℝ)+(b d)^2+n^(-1/9:ℝ)):=by
  have h:=div_le_div_of_nonneg_right (oi (Y d) (BQ d) (bu P d) (H4 ..))
   (sq_nonneg n)
  rw[mul_div_assoc,yA (GE _) (GE _) iB]at h
  exact h
 have qY:eI P S≤ah P/n^2+∑d∈D,(W d:ℝ)/n^2:=by
  rw[←sum_div,←add_div,←t9]
  apply div_le_div_of_nonneg_right _ (sq_nonneg n)
  exact_mod_cast ht
 have dU:=AC (s:=D) fun d _=>bound d
 rw[←mul_sum,IW,IW,sum_const,IX]at dU
 have hm (k:ℕ):cS P K k S=∑d∈D,(b d)^k:=by
  simp[cS,bQ,sU,D,b,n]
 rw[hm,hm]
 apply qY.trans
 apply add_le_add_right
 apply dU.trans
 apply AE _ hC
 exact add_le_add (add_le_add_left xq _) (H3 fN (Real.rpow_nonneg iB.le _))
def aE(P:Fg af)(k:ℕ)(f:Fg af→ℝ):ℝ:=
 (∑S∈P.powersetCard k,f S)/P.card.choose k
lemma rH(P:Fg af){k:ℕ}(hn:k≤P.card)(c:ℝ):
  aE P k (fun _=>c)=c:=by
 have h:(P.card.choose k:ℝ)≠0:=by exact_mod_cast(Nat.choose_pos hn).ne'
 simp[aE,card_powersetCard,field,h]
lemma s7(P:Fg af)(k:ℕ)(f g:Fg af→ℝ):
  aE P k (fun S=>f S+g S)=aE P k f+aE P k g:=by
 simp[aE,IW,add_div]
lemma s8(P:Fg af)(k:ℕ)(c:ℝ)(f:Fg af→ℝ):
  aE P k (fun S=>c*f S)=c*aE P k f:=by
 simp[aE,←mul_sum,mul_div_assoc]
lemma si(P:Fg af)(k:ℕ){f g:Fg af→ℝ}
  (h:∀S∈P.powersetCard k,f S≤g S):aE P k f≤aE P k g:=
 div_le_div_of_nonneg_right (AC h) (by positivity)
lemma om(P:Fg af)(hc:ai P)(k:ℕ)
  (hk:0<k)(hn:16*k≤P.card):
  1/(8*(k:ℝ))≤aE P k (eI P):=by
 let n:=P.card
 let l:=n/(2*k)
 have Fw:0<2*k:=by omega
 have hl8:8≤l:=(Nat.le_div_iff_mul_le Fw).mpr (by dsimp[n];omega)
 have Du:l≤P.card:=Nat.div_le_self ..
 have ik:2*k*l≤P.card:=Nat.mul_div_le n (2*k)
 have tJ:n<2*k*(l+1):=by
  have h:=Nat.mod_add_div n (2*k)
  have hr:=Nat.mod_lt n Fw
  dsimp[l]
  nlinarith
 have fZ:P.card≤4*k*(l-3):=by
  have hh:l-3+3=l:=by omega
  have Av:2*k*(l+1)≤4*k*(l-3):=by nlinarith[Nat.mul_sub_left_distrib k l 3]
  exact tJ.le.trans Av
 let F:=P.powersetCard k
 let ew (S:Fg af):=∑x∈P,(eV P S x).card
 have ht (x:af):(l-3)*F.card≤2*∑S∈F,(eV P S x).card:=
  nw P hc x k l hk (by omega) Du ik
 have dU:P.card*((l-3)*F.card)≤2*∑S∈F,ew S:=by
  have h:=AC (s:=P) fun x _=>ht x
  simpa only[sum_const,IX,Nat.cast_id,←mul_sum,sum_comm (s:=P) (t:=F),ew]using h
 have tx:P.card^2*F.card≤8*k*∑S∈F,ew S:=by
  calc
   _≤P.card*(4*k*(l-3))*F.card:=by rw[pow_two];gcongr
   _=(4*k)*(P.card*((l-3)*F.card)):=by ring
   _≤(4*k)*(2*∑S∈F,ew S):=Nat.mul_le_mul_left _ dU
   _=_:=by ring
 have sF:(0:ℝ)<k:=by exact_mod_cast hk
 have iB:(0:ℝ)<P.card:=by exact_mod_cast(show 0<P.card by omega)
 have hf:(0:ℝ)<P.card.choose k:=by exact_mod_cast Nat.choose_pos (by omega:k≤P.card)
 unfold aE eI
 rw[←sum_div,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
 have DI:((P.card:ℝ)^2)*((P.card.choose k):ℝ)≤
   8*(k:ℝ)*∑S∈F,(ew S:ℝ):=by
  rw[←card_powersetCard k P];exact_mod_cast tx
 simpa[ew,F,mul_comm]using DI
lemma oo (P : Fg af) (K C : ℝ)
  (hc:ai P)(cJ:∀p∈P,-K≤p 1∧p 1≤K)
  (hx:I0 (fun p:af=>p 0) (P:Set af))
  (hy:I0 (fun p:af=>p 1) (P:Set af))
  (hC:0≤C)(oi:ea P C)(k:ℕ)(hk:3≤k)(hn:k≤P.card):
  aE P k (eI P)≤ah P/(P.card:ℝ)^2+
   C*((aE P k (cS P K 4))^(1/3:ℝ)+
    aE P k (cS P K 2)+152*k*(P.card:ℝ)^(-1/9:ℝ))+
   (((P.powersetCard k).filter (fun S=>¬aB S)).card:ℝ)/P.card.choose k:=by
 let e:=ah P/(P.card:ℝ)^2
 let d:=152*(k:ℝ)*(P.card:ℝ)^(-1/9:ℝ)
 let b4:=cS P K 4
 let b2:=cS P K 2
 let iK (S:Fg af):ℝ:=if¬aB S then 1 else 0
 have ru (S:Fg af):0≤b4 S:=sum_nonneg fun _ _=>by positivity
 have bt (S:Fg af):0≤b2 S:=sum_nonneg fun _ _=>by positivity
 have hd:0≤d:=by dsimp[d];positivity
 have he:0≤e:=by
  dsimp[e];rw[←t9];positivity
 have iB:0<P.card:=by omega
 have yB (S : Fg af) (hS : S ∈ P.powersetCard k) :
   eI P S≤e+C*((b4 S)^(1/3:ℝ)+b2 S+d)+iK S:=by
  obtain⟨mR,hs⟩:=mem_powersetCard.mp hS
  by_cases sU:aB S
  ·simpa[e,d,b4,b2,iK,sU,hs]using oj P S K C iB mR (by omega) sU
    hc cJ hx hy hC oi
  ·have ht:eI P S≤1:=by
    have hh:∑x∈P,(eV P S x).card≤P.card^2:=by
          calc
           _≤∑_x∈P,P.card:=AC fun _ _=>CO (H4 ..)
           _=_:=by simp[pow_two]
    apply(div_le_one (sq_pos_of_pos (Nat.cast_pos.mpr iB))).mpr
    exact_mod_cast hh
   have yg:=IR hC (add_nonneg (add_nonneg (Real.rpow_nonneg (ru S) (1/3:ℝ)) (bt S)) hd)
   simp[iK,sU]
   linarith
 have H:=si P k yB
 simp only[s7,rH P hn,s8]at H
 have hj:aE P k (fun S=>(b4 S)^(1/3:ℝ))≤(aE P k b4)^(1/3:ℝ):=by
  simpa only[aE,card_powersetCard]using
   oE (P.powersetCard k) (powersetCard_nonempty.mpr hn) b4 (fun S _=>ru S)
 have ml:aE P k iK=
   (((P.powersetCard k).filter (fun S=>¬aB S)).card:ℝ)/P.card.choose k:=by
  unfold aE iK
  rw[sum_boole]
 rw[ml]at H
 apply H.trans
 gcongr
def fS{m:ℕ}(x:Fin m→af):Fg af:=univ.image x
def ct(P:Fg af)(m:ℕ)(f:(Fin m→af)→ℝ):ℝ:=
 (∑v:Fin m→P,f (fun i=>(v i:af)))/(P.card:ℝ)^m
lemma oS(P S:Fg af){m:ℕ}(hS:S⊆P)(hs:S.card=m):
  m.factorial≤(univ.filter (fun v:Fin m→P=>fS (fun i=>(v i:af))=S)).card:=by
 let T:=univ.filter (fun v:Fin m→P=>fS (fun i=>(v i:af))=S)
 let lift (e:Fin m≃S) (i:Fin m):P:=⟨e i,hS (e i).property⟩
 have wb (e:Fin m≃S):lift e∈T:=by
  apply rq.mpr ⟨mem_univ _,?_⟩
  ext x
  constructor
  ·intro hx
   obtain⟨i,_,rfl⟩:=mem_image.mp hx
   exact(e i).property
  ·intro hx
   obtain⟨i,hi⟩:=e.surjective ⟨x,hx⟩
   exact mem_image.mpr ⟨i,mem_univ _,AP Subtype.val hi⟩
 let g (e:Fin m≃S):T:=⟨lift e,wb e⟩
 have n6:Function.Injective g:=by
  intro e e' h
  apply Equiv.ext
  intro i
  apply Subtype.ext
  exact AP (fun q:T=>(q.val i:af)) h
 have hc:=Fintype.card_le_of_injective g n6
 simpa only[Fintype.card_equiv (Finset.equivFinOfCardEq hs).symm,Fintype.card_fin,Fintype.card_coe,T]using hc
lemma pF{n m:ℕ}(hm:0< m)(hn:2*m^2≤n):
  (n:ℝ)^m≤2*n.descFactorial m:=by
 have zv:m≤n:=by nlinarith[Nat.le_mul_self m]
 have iB:(0:ℝ)<n:=by exact_mod_cast(show 0<n by omega)
 have qC:(0:ℝ)≤ m:=GE _
 have DJ:(m:ℝ)≤n:=by exact_mod_cast zv
 have hd:((n:ℝ)-m)^m≤n.descFactorial m:=by
  have h:(n-m)^m≤n.descFactorial m:=(Nat.pow_le_pow_left (by omega:n-m≤n+1-m) m).trans
   (n.pow_sub_le_descFactorial m)
  rw[←Nat.cast_sub zv (R:=ℝ)]
  exact_mod_cast h
 have he:-2≤-((m:ℝ)/n):=by have hh:=(div_le_one iB).mpr DJ;linarith
 have xr:=one_add_mul_le_pow he m
 have nO:(1/2:ℝ)≤(1-(m:ℝ)/n)^m:=by
  have H:(m:ℝ)*((m:ℝ)/n)≤1/2:=by
   rw[←mul_div_assoc,div_le_div_iff₀ iB (by norm_num)]
   exact_mod_cast(by nlinarith:m*m*2≤1*n)
  rw[←sub_eq_add_neg]at xr
  linarith only[H,xr]
 have vD:=H3 nO (pow_nonneg iB.le m)
 rw[←mul_pow,sub_mul,one_mul,div_mul_cancel₀ _ iB.ne']at vD
 linarith only[hd,vD]
lemma kp(P:Fg af)(m:ℕ)(hm:0< m)(hn:2*m^2≤P.card)
  (f:Fg af→ℝ)(hf:∀S,0≤f S):
  aE P m f/2≤ct P m (fun x=>f (fS x)):=by
 let T:=P.powersetCard m
 let support (v:Fin m→P):=fS fun i=>(v i:af)
 have qP (S:Fg af) (hs:S∈T):(m.factorial:ℝ)*f S≤
   ∑v∈univ.filter (support ·=S),f (support v):=by
  have HW:=oS P S (mem_powersetCard.mp hs).1 (mem_powersetCard.mp hs).2
  have he:∑v∈univ.filter (support ·=S),f (support v)=
    ((univ.filter (support ·=S)).card:ℝ)*f S:=by
   rw[←IX,←sum_const]
   exact Co rfl (fun v hv=>AP f (rq.mp hv).2)
  rw[he]
  exact H3 (by exact_mod_cast HW) (hf S)
 have H:(m.factorial:ℝ)*(∑S∈T,f S)≤∑v:Fin m→P,f (support v):=by
  rw[mul_sum]
  apply(AC qP).trans
  rw[sum_fiberwise_eq_sum_filter]
  exact I5 (H4 ..) (fun v _ _=>hf _)
 have h1:=pF hm hn
 rw[Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]at h1
 have zv:m≤P.card:=by nlinarith[Nat.le_mul_self m]
 have iB:(0:ℝ)<P.card:=by exact_mod_cast(show 0<P.card by omega)
 have EY:(0:ℝ)<P.card.choose m:=by exact_mod_cast Nat.choose_pos zv
 unfold aE ct
 rw[div_div,div_le_div_iff₀ (by positivity) (pow_pos iB _)]
 have H':=H3 H (show 0≤(P.card.choose m:ℝ)*2 by positivity)
 have h2:=AE h1 (sum_nonneg (s:=T) fun S _=>hf S)
 change(∑S∈T,f S)*(P.card:ℝ)^m≤(∑v,f (support v))*_
 exact h2.trans (by convert H' using 1;ring)
def dK(P:Fg af)(m:ℕ):ℝ:=
 aE P m (fun S=>((aX S).card:ℝ))/m
def eJ:ℝ:=152*4^7*24
lemma lr(P:Fg af)(K C:ℝ)
  (hc:ai P)(cJ:∀p∈P,-K≤p 1∧p 1≤K)
  (hx:I0 (fun p:af=>p 0) (P:Set af))
  (hy:I0 (fun p:af=>p 1) (P:Set af))
  (hC:1≤C)(oi:ea P C)(m:ℕ)(hm:14≤ m)(hn:32*m≤P.card)
  (mx:(m:ℝ)*(ah P/(P.card:ℝ)^2+C*(152*(2*m)*(P.card:ℝ)^(-1/9:ℝ))+
    (((P.powersetCard (2*m)).filter (fun S=>¬aB S)).card:ℝ)/P.card.choose (2*m))
    ≤1/32):
  (1/(64*C*(152*4^7*24)))^3≤dK P m:=by
 let n:=(P.card:ℝ)
 let a:=dK P m
 let H:=aE P m (fun S=>((aX S).card:ℝ))
 let b (k:ℕ):=aE P (2*m) (cS P K k)
 let D:=eJ
 have hD:1≤D:=by norm_num[D,eJ]
 have qC:(0:ℝ)< m:=by exact_mod_cast(show 0< m by omega)
 have hH:0≤H:=div_nonneg (sum_nonneg fun _ _=>GE _) (GE _)
 have ha:0≤a:=div_nonneg hH qC.le
 have gn (k:ℕ):0≤b k:=div_nonneg (sum_nonneg fun _ _=>sum_nonneg fun _ _=>pow_nonneg (div_nonneg (GE _) (GE _)) _) (GE _)
 have vE (k:ℕ) (hk:k.factorial≤24):b k≤D*H/(m:ℝ)^k:=by
  apply(lj P K cJ hc hx hy m k hm (by omega)).trans
  change(152*4^7*k.factorial/((m:ℝ)+1)^k)*H≤_
  rw[div_mul_eq_mul_div]
  apply div_le_div₀ (by positivity) _ (pow_pos qC _) (by gcongr;linarith)
  apply H3 _ hH
  dsimp[D,eJ];gcongr;exact_mod_cast hk
 have yC:(m:ℝ)*b 2≤D*a:=by
  have h:=(le_div_iff₀ (pow_pos qC _)).mp (vE 2 (by decide))
  change _≤D*(H/m)
  rw[←mul_div_assoc,le_div_iff₀ qC]
  linarith
 have DK:(m:ℝ)*(b 4)^(1/3:ℝ)≤D*a^(1/3:ℝ):=by
  apply le_of_pow_le_pow_left₀ (by decide:3≠0) (IR (by linarith) (Real.rpow_nonneg ha _))
  have hp (x:ℝ) (hx:0≤x):(x^(1/3:ℝ))^3=x:=by
   rw[←Real.rpow_mul_natCast hx];norm_num
  rw[mul_pow,mul_pow,hp _ (gn 4),hp _ ha]
  have DL:=(le_div_iff₀ (pow_pos qC _)).mp (vE 4 (by decide))
  have hA:(m:ℝ)^3*b 4≤D*a:=by
   change _≤D*(H/m)
   rw[←mul_div_assoc,le_div_iff₀ qC]
   nlinarith only[DL]
  exact hA.trans (H3 (by norm_num[D,eJ]) ha)
 have rv:=om P hc (2*m) (by omega) (by omega)
 have tX:=oo P K C hc cJ hx hy (by linarith) oi (2*m)
  (by omega) (by omega)
 have hh:=rv.trans tX
 change _≤ah P/n^2+C*((b 4)^(1/3:ℝ)+b 2+152*((2*m:ℕ):ℝ)*n^(-1/9:ℝ))+
  (((P.powersetCard (2*m)).filter (fun S=>¬aB S)).card:ℝ)/P.card.choose (2*m)at hh
 push_cast at hh
 have Av:=(div_le_iff₀ (by positivity)).mp hh
 have vz:=AE (add_le_add DK yC) (show 0≤C by linarith)
 dsimp[n]at Av
 have hl:1/8≤(4*C*D)*(a^(1/3:ℝ)+a):=by nlinarith only[Av,vz,mx]
 have HX:1≤4*C*D:=by nlinarith[IR (sub_nonneg.mpr hC) (sub_nonneg.mpr hD)]
 have c1:=kj HX ha hl
 convert c1 using 1
 congr 2
 dsimp[D,eJ]
 ring
end ao
section
open Classical Finset
def bk(S:Set af):Prop:=
 ∀a∈S,∀b∈S, |a 1-b 1| ≤ |a 0-b 0|
lemma nV(x y:af):
  Do x y^2=(x 0-y 0)^2+(x 1-y 1)^2:=by
 rw[EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
 simp[Real.dist_eq]
lemma bk.l2{S:Set af}(h:bk S):
  S.InjOn (fun p:af=>p 0):=by
 intro a ha b hb e
 have a6:=h a ha b hb
 change a 0=b 0 at e
 rw[e,sub_self,abs_zero,abs_nonpos_iff]at a6
 ext i
 fin_cases i
 ·exact e
 ·exact sub_eq_zero.mp a6
lemma bk.ni{S:Set af}(h:bk S)
  {p a b:af}(hp:p∈S)(ha:a∈S)(hb:b∈S)
  (dE:a≠b)(order:p 0≤a 0∧a 0≤b 0∨b 0≤a 0∧a 0≤p 0):
  Do p a<Do p b:=by
 have BR:0<(b 0-a 0)^2:=sq_pos_of_ne_zero
  (sub_ne_zero.mpr (fun eq=>dE (h.l2 ha hb eq.symm)))
 have hh:=mul_le_mul (h a ha p hp) (h b hb a ha) (abs_nonneg _) (abs_nonneg _)
 have HY:0≤(a 0-p 0)*(b 0-a 0)+(a 1-p 1)*(b 1-a 1):=by
  rw[←abs_mul]at hh
  have hv:=neg_le_abs ((a 1-p 1)*(b 1-a 1))
  rcases order with ho | ho
  ·rw[abs_of_nonneg (sub_nonneg.mpr ho.1),abs_of_nonneg (sub_nonneg.mpr ho.2)]at hh
   linarith
  ·rw[abs_of_nonpos (sub_nonpos.mpr ho.2),abs_of_nonpos (sub_nonpos.mpr ho.1)]at hh
   nlinarith
 apply(sq_lt_sq₀ dist_nonneg dist_nonneg).mp
 rw[nV,nV]
 nlinarith[sq_nonneg (b 1-a 1)]
lemma bk.kq{S:Set af}(h:bk S)
  {p a b:af}(hp:p∈S)(ha:a∈S)(hb:b∈S)
  (qa:(p 0≤a 0)↔(p 0≤b 0))(he:Do p a=Do p b):a=b:=by
 by_contra hn
 rcases le_total (a 0) (b 0)with dE | Ak<;>by_cases BS:p 0≤a 0
 ·exact(h.ni hp ha hb hn (Or.inl ⟨BS,dE⟩)).ne he
 ·exact(h.ni hp hb ha (Ne.symm hn) (Or.inr ⟨dE,le_of_not_ge (qa.not.mp BS)⟩)).ne he.symm
 ·exact(h.ni hp hb ha (Ne.symm hn) (Or.inl ⟨qa.mp BS,Ak⟩)).ne he.symm
 ·exact(h.ni hp ha hb hn (Or.inr ⟨Ak,le_of_not_ge BS⟩)).ne he
lemma bk.gx{S:Set af}(h:bk S)
  {p a b c:af}(hp:p∈S)(ha:a∈S)(hb:b∈S)(hc:c∈S)
  (dE:Do p a=Do p b)(rp:Do p a=Do p c):
  a=b∨a=c∨b=c:=by
 by_cases a6:p 0≤a 0<;>by_cases bt:p 0≤b 0<;>by_cases fh:p 0≤c 0
 all_goals first
  | exact Or.inl (h.kq hp ha hb (by tauto) dE)
  | exact Or.inr (Or.inl (h.kq hp ha hc (by tauto) rp))
  | exact Or.inr (Or.inr (h.kq hp hb hc (by tauto) (dE.symm.trans rp)))
def a9{ι:Type*}(aL:af→Option ι)(F:Fg af):=
 F.filter (fun y=>∃j,aL y=some j∧∃z∈F,z≠y∧aL z=some j)
lemma oT{ι:Type*}(aL:af→Option ι)(F:Fg af)
  (h:(a9 aL F).Nonempty):2≤(a9 aL F).card:=by
 obtain⟨y,hy⟩:=h
 obtain⟨BM,j,hj,z,DH,Fx,HZ⟩:=rq.mp hy
 apply Finset.one_lt_card.mpr
 exact⟨y,hy,z,rq.mpr ⟨DH,j,HZ,y,BM,Fx.symm,hj⟩,Fx.symm⟩
def al(P:Fg af)(v:af→ℝ→ℝ)(uC:Fg af→Fg af)
  (x y:af):ℝ:=
 let F:=br P x (Do x y)
 if F.card=3∧y∈uC F then v x (Do x y)else 0
lemma lu(P:Fg af)(x:af)(v:af→ℝ→ℝ)
  (uC:Fg af→Fg af)(wU:∀F,uC F⊆F):
  ∑y∈P,al P v uC x y=∑r∈mI P x,
   if(br P x r).card=3 then((uC (br P x r)).card:ℝ)*v x r else 0:=by
 let f:=al P v uC x
 have hz:f x=0:=by
  have he:x∉uC (br P x (Do x x)):=fun h=>notMem_erase _ _ (rq.mp (wU _ h)).1
  simp only[f,al,he,and_false,ite_false]
 change(∑y∈P,f y)=_
 rw[←sum_erase P hz,←sum_fiberwise_of_maps_to (g:=Do x) (t:=mI P x)
  (fun y (hy:y∈P.erase x)=>mem_image_of_mem (Do x) hy) f]
 apply Co rfl
 intro r _
 let F:=br P x r
 change(∑y∈F,f y)=if F.card=3 then((uC F).card:ℝ)*v x r else 0
 have val y (hy:y∈F):f y=if F.card=3∧y∈uC F then v x r else 0:=by
  simp only[f,al,(rq.mp hy).2,F]
 rw[Co rfl val]
 by_cases k2:F.card=3
 ·have DM:F.filter (fun y=>y∈uC F)=uC F:=by
   ext
   exact rq.trans (and_iff_right_of_imp (fun h=>wU F h))
  simp only[k2,true_and,ite_true,←sum_filter,DM,sum_const,IX]
 ·simp[k2]
def bx{ι:Type*}(aL:af→Option ι)(F:Fg af):=
 if(a9 aL F).Nonempty then∅else F
lemma qb{ι:Type*}(P:Fg af)(v:af→ℝ→ℝ)(hv:∀x r,0≤v x r)
  (aL:af→Option ι)(x:af):
  2*(∑y∈P,al P v id x y)≤
   3*(∑y∈P,al P v (a9 aL) x y)+
   2*(∑y∈P,al P v (bx aL) x y):=by
 have oD (F:Fg af):a9 aL F⊆F:=H4 ..
 have ml (F:Fg af):bx aL F⊆F:=by unfold bx;split<;>simp
 rw[lu P x v id (fun _=>Subset.rfl),lu P x v _ oD,
  lu P x v _ ml,mul_sum,mul_sum,mul_sum,←IW]
 apply AC
 intro r _
 let F:=br P x r
 by_cases hf:F.card=3
 ·by_cases hm:(a9 aL F).Nonempty
  ·have h:=oT aL F hm
   have h':(2:ℝ)≤(a9 aL F).card:=by exact_mod_cast h
   change 2*(if F.card=3 then((id F).card:ℝ)*v x r else 0)≤_
   change _≤3*(if F.card=3 then((a9 aL F).card:ℝ)*v x r else 0)+
    2*(if F.card=3 then((bx aL F).card:ℝ)*v x r else 0)
   simp only[hf,bx,hm,ite_true,id_eq,card_empty,Nat.cast_zero,Nat.cast_ofNat,zero_mul,mul_zero,add_zero]
   nlinarith only[H3 h' (hv x r)]
  ·have he:=not_nonempty_iff_eq_empty.mp hm
   change 2*(if F.card=3 then((id F).card:ℝ)*v x r else 0)≤
    3*(if F.card=3 then((a9 aL F).card:ℝ)*v x r else 0)+
    2*(if F.card=3 then((bx aL F).card:ℝ)*v x r else 0)
   simp[hf,bx,he]
 ·change 2*(if F.card=3 then((id F).card:ℝ)*v x r else 0)≤
   3*(if F.card=3 then((a9 aL F).card:ℝ)*v x r else 0)+
   2*(if F.card=3 then((bx aL F).card:ℝ)*v x r else 0)
  simp[hf]
lemma jN(P:Fg af)(v:af→ℝ→ℝ)
  (hv:∀x r,v x r≤1):
  aq P (fun x y=>v x (Do x y)-al P v id x y)≤
   P.card+ah P:=by
 let w:=fun x y=>v x (Do x y)-al P v id x y
 have pa (x) (hx:x∈P):∑y∈P,w x y≤
   (∑y∈P.erase x,if(br P x (Do x y)).card=3 then(0:ℝ)else 1)+1:=by
  rw[←sum_erase_add P (w x) hx]
  apply add_le_add
  ·apply AC
   intro y hy
   have hm:y∈br P x (Do x y):=rq.mpr ⟨hy,rfl⟩
   by_cases h:(br P x (Do x y)).card=3<;>simp[w,al,h,hm,hv]
  ·have hm:x∉br P x (Do x x):=fun h=>notMem_erase _ _ (rq.mp h).1
   simp only[w,al,id_eq,hm,and_false,ite_false,sub_zero]
   exact hv _ _
 have h:=AC pa
 simpa only[IW,sum_const,IX,mul_one,aq,w,ah,add_comm]using h
lemma iR{ι:Type*}(P:Fg af)(aL:af→Option ι)
  (size:af→ℕ)(A:ℕ)(hA:1≤A)(v:af→ℝ→ℝ)
  (hv:∀x r,0≤v x r)(qA:∀x r,v x r≤1)
  (nP:∀x∈P,∀y∈P,v x (Do x y)≤(51/50:ℝ)*v y (Do y x))
  (ml:100*aq P (al P v (bx aL))≤
    aq P (al P v id))
  (qZ:100*(P.card+ah P)≤aq P (al P v id)):
  aq P (al P v id)≤20*aq P
   (aH (fun x y=>(∃j,aL x=some j)∧size y≤A*size x)
     (al P v (a9 aL))):=by
 let J:={x | ∃j,aL x=some j}
 let g:=al P v id
 let m:=al P v (a9 aL)
 let b:=al P v (bx aL)
 let w:=fun x y=>v x (Do x y)
 have vF (uC) (x y):0≤al P v uC x y:=by
  dsimp only[al];split<;>simp[hv]
 have mg x y:m x y≤g x y:=by
  dsimp only[m,g,al,id_eq]
  split
  ·rename_i h
   simp[h.1,(rq.mp h.2).1]
  ·split<;>simp[hv]
 have H5 x y (h:y∉J):m x y=0:=by
  dsimp only[m,al]
  split
  ·rename_i h'
   obtain⟨_,j,hj,_⟩:=rq.mp h'.2
   exact False.elim (h ⟨j,hj⟩)
  ·rfl
 have pd:=qb P v hv aL
 have all:2*(aq P g-aq P b)≤3*aq P m:=by
  have h:=AC (fun x (_:x∈P)=>pd x)
  simp only[IW,←mul_sum]at h
  change 2*((∑x∈P,∑y∈P,g x y)-∑x∈P,∑y∈P,b x y)≤3*∑x∈P,∑y∈P,m x y
  linarith only[h]
 have yD (x):2*(∑y∈P,aH (fun x _=>x∈J) g x y)≤
   3*(∑y∈P,aH (fun x _=>x∈J) m x y)+2*∑y∈P,b x y:=by
  by_cases hx:x∈J
  ·simpa only[aH,hx,ite_true]using pd x
  ·have hb:0≤∑y∈P,b x y:=sum_nonneg fun y _=>vF _ x y
   simp[aH,hx,hb]
 have gw x y:g x y≤w x y:=by
  dsimp only[g,al,w];split<;>simp[hv]
 have e:=jN P v qA
 apply ki P (w:=w) (g:=g) (m:=m) (e:=aq P b)
  (J:=J) size A hA (fun x _ y _=>vF _ x y) (fun x _ y _=>mg x y)
  (fun x _ y _=>gw x y) (fun x _ y _=>H5 x y) nP ml
  ((AE e (by norm_num)).trans qZ) all
 have h:=AC (fun x (_:x∈P)=>yD x)
 simp only[IW,←mul_sum]at h
 unfold aq
 linarith only[h]
def dP(P:Fg af)(q:af×af):ℝ:=
 ∑b∈P,(aP P q.1 q.2 b:ℝ)
lemma pG(P:Fg af)(x a:af):dP P (x,a)≤2:=by
 unfold dP
 rw[←Nat.cast_sum,cf]
 split<;>norm_num
lemma s9{P:Fg af}{w:af×af→ℝ}
  (pl:∀q∈P×ˢ P,w q≤2)(ht:∑q∈P×ˢ P,w q=eH P)
  (S:Fg (af×af))(hS:S⊆P×ˢ P):
  0≤2*(S.card:ℝ)-∑q∈S,w q∧
   2*(S.card:ℝ)-∑q∈S,w q≤2*((P.card:ℝ)+ah P):=by
 have diff (T:Fg (af×af)):
   ∑q∈T,(2-w q)=2*(T.card:ℝ)-∑q∈T,w q:=by
  rw[sum_sub_distrib];simp[mul_comm]
 rw[←diff]
 constructor
 ·exact sum_nonneg fun q hq=>sub_nonneg.mpr (pl q (hS hq))
 ·calc
   _≤∑q∈P×ˢ P,(2-w q):=
    I5 hS fun q hq _=>sub_nonneg.mpr (pl q hq)
   _=_:=by rw[diff,ht,f8];simp[cR];ring
lemma nD(P:Fg af)(S:Fg (af×af))(hS:S⊆P×ˢ P):
  0≤2*(S.card:ℝ)-∑q∈S,dP P q∧
   2*(S.card:ℝ)-∑q∈S,dP P q≤
    2*((P.card:ℝ)+ah P):=by
 apply s9 (fun q _=>pG P q.1 q.2) _ S hS
 rw[sum_product];rfl
abbrev bs:=af×af×af×af
def bS(q:bs):Fin 4→af:=
 ![q.1,q.2.1,q.2.2.1,q.2.2.2]
def ax(P:Fg af):Fg bs:=
 (P×ˢ P×ˢ P×ˢ P).filter fun q=>aI P q.1 q.2.1 q.2.2.1 q.2.2.2
lemma kR(P:Fg af):((ax P).card:ℝ)=eH P:=by
 unfold ax eH aP
 rw[←Finset.sum_boole]
 simp only[sum_product,←Finset.sum_boole]
lemma cE{P:Fg af}{q:bs}(hq:q∈ax P)
  (i:Fin 4):bS q i∈P:=by
 obtain⟨x,a,b,c⟩:=q
 obtain⟨hx,ha,hb,hc⟩:=(show x∈P∧a∈P∧b∈P∧c∈P by
  simpa only[If]using(rq.mp hq).1)
 fin_cases i<;>assumption
end
section
def kr:Prop:=
 ∃(η:ℝ) (N:ℕ),0<η∧∀P:Fg af,N≤P.card→ai P→
  (1/3+η)*(P.card:ℝ)^2<cI P
end
section
open Classical Filter Finset MeasureTheory Set
open scoped BoundedContinuousFunction Topology
lemma mS(P:Fg af)(f:af→af→ℝ):
  ∑q∈ax P,f q.1 q.2.1=2*∑x∈P,∑a∈P,
   (if a∈P.erase x∧(br P x (Do x a)).card=3 then f x a else 0):=by
 unfold ax
 rw[sum_filter]
 simp only[sum_product,mul_sum]
 apply Co rfl fun x _=>Co rfl fun a _=> ?_
 have inner b:(∑c∈P,if aI P x a b c then f x a else 0)=
   (aP P x a b:ℝ)*f x a:=by rw[←sum_filter,sum_const,IX];rfl
 simp_rw[inner]
 rw[←sum_mul,←Nat.cast_sum,cf]
 split<;>simp_all
lemma ks (P:Fg af)(v:af→ℝ→ℝ):
  ∑q∈ax P,v q.1 (Do q.1 q.2.1)=
   2*aq P (al P v id):=by
 rw[mS P (fun x y=>v x (Do x y))]
 congr 1
 apply Co rfl fun x _=>Co rfl fun y _=> ?_
 simp[al,br,and_comm]
lemma iw{ι:Type*}(P:Fg af)(v:af→ℝ→ℝ)
  (aL:af→Option ι):
  ∑q∈ax P,(if¬(a9 aL (br P q.1 (Do q.1 q.2.1))).Nonempty
   then v q.1 (Do q.1 q.2.1)else 0)=
   2*aq P (al P v (bx aL)):=by
 rw[mS P (fun x y=>if¬(a9 aL (br P x (Do x y))).Nonempty
  then v x (Do x y)else 0)]
 congr 1
 apply Co rfl fun x _=>Co rfl fun y _=> ?_
 by_cases hm:(a9 aL (br P x (Do x y))).Nonempty
 ·simp[al,bx,hm]
 ·simp only[al,bx,hm,ite_false,not_false_eq_true,ite_true]
  simp[br,and_comm]
end
section
open Classical Filter Finset MeasureTheory Set
open scoped Topology
def fF(p q:ℝ×ℝ):=
 (p.1<q.1∧p.2<q.2)∨(q.1<p.1∧q.2<p.2)
def c7(r:Fin 4→ℝ×ℝ):=
 ∀i j,i≠j→fF (r i) (r j)
lemma fF.lv{p q:ℝ×ℝ}(h:fF p q):
  p≤q∨q≤p:=h.imp (fun h=>⟨h.1.le,h.2.le⟩) (fun h=>⟨h.1.le,h.2.le⟩)
lemma fe{P:Fg af}{q:bs}
  (hq:q∈ax P)(r:af→ℝ×ℝ)(E:af≃ᵢ af)
  (f9:∀x∈P,∀y∈P,(r x≤r y∨r y≤r x)→
    |(E x) 1-(E y) 1| ≤ |(E x) 0-(E y) 0|):
  ¬c7 (fun i=>r (bS q i)):=by
 intro h
 let z:=fun i=>E (bS q i)
 have di:bk (Set.range z):=by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  apply f9 _ (cE hq i) _ (cE hq j)
  by_cases eq:i=j
  ·subst j;exact Or.inl le_rfl
  ·exact(h i j eq).lv
 have hg:=(rq.mp hq).2
 have h1:Do (z 0) (z 1)=Do (z 0) (z 2):=by
  simpa[z,bS,E.dist_eq]using hg.cw.1
 have h2:Do (z 0) (z 1)=Do (z 0) (z 3):=by
  simpa[z,bS,E.dist_eq]using hg.cw.2
 have DN:=di.gx (Set.mem_range_self 0) (Set.mem_range_self 1)
  (Set.mem_range_self 2) (Set.mem_range_self 3) h1 h2
 rcases DN with h | h | h
 ·exact hg.1 (E.injective h)
 ·exact hg.2.1 (E.injective h)
 ·exact hg.2.2.1 (E.injective h)
lemma kS{X:Type*}[TopologicalSpace X](r:X→Fin 4→ℝ×ℝ)
  (hc:∀i,IV (fun x=>r x i)):IsOpen {x | c7 (r x)}:=by
 have yE (i j:Fin 4):IsOpen {x | fF (r x i) (r x j)}:=
  ((isOpen_lt (hc i).fst (hc j).fst).inter (isOpen_lt (hc i).snd (hc j).snd)).union
  ((isOpen_lt (hc j).fst (hc i).fst).inter (isOpen_lt (hc j).snd (hc i).snd))
 simp only[c7,ofPred_forall]
 exact isOpen_iInter_of_finite fun i=>isOpen_iInter_of_finite fun j=>
  isOpen_iInter_of_finite fun _=>yE i j
lemma kt{X:Type*}[TopologicalSpace X][Ma X]
  [BorelSpace X][HasOuterApproxClosed X](r:X→Fin 4→ℝ×ℝ)(hc:∀i,IV (fun z=>r z i))
  (μ:Pr X)(BT:ℕ→Pr X)(ga:Te BT AB (𝓝 μ))
  (yF:∀n,∀ᵐ z∂(BT n:Me X),¬c7 (r z))
  (iE:∀ᵐ z∂(μ:Me X),∀i:Fin 3,(r z 0).1≠(r z i.succ).1∧
    (r z 0).2≠(r z i.succ).2)
  (S:Set (ℝ×ℝ))(hS:∀p∈S,∀q∈S,p≤q∨q≤p):
  ∀ᵐ z∂(μ:Me X),(∀i,r z i∈S)→∃i j:Fin 3,i≠j∧
   ((r z i.succ).1=(r z j.succ).1∨(r z i.succ).2=(r z j.succ).2):=by
 have zero (n:ℕ):(BT n:Me X) {z | c7 (r z)}=0:=by simpa only[ae_iff,not_not]using yF n
 have ta:=Mu ga (kS r hc)
 have none:∀ᵐ z∂(μ:Me X),¬c7 (r z):=by
  simp only[ae_iff,not_not]
  change _≤AB.liminf (fun n=>(BT n:Me X) {z | c7 (r z)})at ta
  simpa[zero]using ta
 filter_upwards [none,iE]with z hn hp
 intro fa
 by_contra! yG
 apply hn
 intro i j ry
 have ne:(r z i).1≠(r z j).1∧(r z i).2≠(r z j).2:=by
  cases i using Fin.cases with
  | zero=>
   cases j using Fin.cases with
   | zero=>exact(ry rfl).elim
   | succ j=>exact hp j
  | succ i=>
   cases j using Fin.cases with
   | zero=>exact⟨(hp i).1.symm,(hp i).2.symm⟩
   | succ j=>exact yG i j (fun e=>ry (AP Fin.succ e))
 rcases hS _ (fa i) _ (fa j)with h | h
 ·exact Or.inl ⟨lt_of_le_of_ne h.1 ne.1,lt_of_le_of_ne h.2 ne.2⟩
 ·exact Or.inr ⟨lt_of_le_of_ne h.1 ne.1.symm,lt_of_le_of_ne h.2 ne.2.symm⟩
end
namespace ao
open Classical Finset Set
def nE (t : ℝ) : af ≃ₗᵢ[ℝ] af := by
 let r:=Real.sqrt (1+t^2)
 have c1:0<1+t^2:=by positivity
 have hr:0<r:=Real.sqrt_pos.mpr c1
 have Aw:r^2=1+t^2:=Real.sq_sqrt c1.le
 let f:af→ₗ[ℝ] af:={
  toFun:=fun p=>WithLp.toLp 2 ![(p 0+t*p 1)/r,(p 1-t*p 0)/r]
  map_add':=by
   intro a b
   apply PiLp.ext;intro i;fin_cases i<;>
        simp[PiLp.add_apply]<;>ring
  map_smul':=by
   intro c a
   apply PiLp.ext;intro i;fin_cases i<;>
        simp[PiLp.smul_apply,smul_eq_mul]<;>ring}
 let g:af→ₗᵢ[ℝ] af:={f with
  norm_map':=by
   intro p
   apply(pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide:2≠0)).mp
   rw[EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Fin.sum_univ_two]
   simp[f,Real.norm_eq_abs]
   field_simp
   simp only[sq_abs,Aw]
   ring}
 exact g.toLinearIsometryEquiv rfl
lemma nW(t:ℝ)(p:af):nE t p 0=(p 0+t*p 1)/Real.sqrt (1+t^2):=rfl
lemma nX(t:ℝ)(p:af):nE t p 1=(p 1-t*p 0)/Real.sqrt (1+t^2):=rfl
abbrev bC (e:af≃ₗᵢ[ℝ] af) (P:Fg af):=P.map e.toEquiv.toEmbedding
lemma rI(P:Fg af):∃(e:af≃ₗᵢ[ℝ] af) (K:ℝ),
  (∀p∈bC e P,-K≤p 1∧p 1≤K)∧
  I0 (fun p:af=>p 0) (bC e P:Set af)∧
  I0 (fun p:af=>p 1) (bC e P:Set af):=by
 let T:=(P×ˢ P).biUnion (fun ab=>
  {-(ab.1 0-ab.2 0)/(ab.1 1-ab.2 1),(ab.1 1-ab.2 1)/(ab.1 0-ab.2 0)})
 obtain⟨t,ht⟩:=T.exists_notMem
 let e:=nE t
 let Q:=bC e P
 let K:=∑p∈Q, |p 1|
 have h (p q:af) (hp:p∈P) (hq:q∈P):
   t≠-(p 0-q 0)/(p 1-q 1)∧t≠(p 1-q 1)/(p 0-q 0):=by
  have hh:∀u∈({-(p 0-q 0)/(p 1-q 1),(p 1-q 1)/(p 0-q 0)}:Fg ℝ),u∈T:=
   fun _ hu=>mem_biUnion.mpr ⟨(p,q),If.mpr ⟨hp,hq⟩,hu⟩
  exact⟨fun he=>ht (he▸hh _ (by simp)),fun he=>ht (he▸hh _ (by simp))⟩
 have hs:Real.sqrt (1+t^2)≠0:=(Real.sqrt_pos.mpr (by positivity)).ne'
 refine⟨e,K,fun p hp=> ?_,?_,?_⟩
 ·have hx: |p 1| ≤K:=single_le_sum (f:=fun q:af=> |q 1|) (fun _ _=>abs_nonneg _) hp
  exact abs_le.mp hx
 ·intro a ha b hb
  obtain⟨p,hp,rfl⟩:=mem_map.mp ha
  obtain⟨q,hq,rfl⟩:=mem_map.mp hb
  intro he
  change(p 0+t*p 1)/Real.sqrt (1+t^2)=(q 0+t*q 1)/Real.sqrt (1+t^2)at he
  have H:=(div_left_inj' hs).mp he
  have a6:p 1=q 1:=by
   by_contra bO
   exact(h p q hp hq).1 ((eq_div_iff (sub_ne_zero.mpr bO)).mpr (by linarith))
  have gn:p 0=q 0:=by rw[a6]at H;linarith
  have hh:p=q:=by apply PiLp.ext;intro i;fin_cases i<;>assumption
  rw[hh]
 ·intro a ha b hb
  obtain⟨p,hp,rfl⟩:=mem_map.mp ha
  obtain⟨q,hq,rfl⟩:=mem_map.mp hb
  intro he
  change(p 1-t*p 0)/Real.sqrt (1+t^2)=(q 1-t*q 0)/Real.sqrt (1+t^2)at he
  have H:=(div_left_inj' hs).mp he
  have gn:p 0=q 0:=by
   by_contra bO
   exact(h p q hp hq).2 ((eq_div_iff (sub_ne_zero.mpr bO)).mpr (by linarith))
  have a6:p 1=q 1:=by rw[gn]at H;linarith
  have hh:p=q:=by apply PiLp.ext;intro i;fin_cases i<;>assumption
  rw[hh]
lemma q0(e:af≃ₗᵢ[ℝ] af)(P:Fg af):
  aX (bC e P)=bC e (aX P):=by
 unfold aX bC
 rw[filter_map]
 congr 1
 apply filter_congr
 intro x hx
 change e x∈(convexHull ℝ (P.map e.toEquiv.toEmbedding:Set af)).extremePoints ℝ↔_
 rw[coe_map]
 change e x∈(convexHull ℝ (e '' (P:Set af))).extremePoints ℝ↔_
 have a6:convexHull ℝ (e '' (P:Set af))=e '' convexHull ℝ (P:Set af):=
  (e.toLinearEquiv.toLinearMap.image_convexHull _).symm
 have bt:(e '' convexHull ℝ (P:Set af)).extremePoints ℝ=e '' (convexHull ℝ (P:Set af)).extremePoints ℝ:=
  (image_extremePoints e.toLinearEquiv _).symm
 rw[a6,bt]
 exact e.injective.mem_set_image
lemma kT (e:af≃ₗᵢ[ℝ] af)(P:Fg af)(m:ℕ):
  dK (bC e P) m=dK P m:=by
 simp only[dK,aE,bC,powersetCard_map,sum_map,card_map]
 congr 2
 apply Co rfl
 intro S _
 change((aX (bC e S)).card:ℝ)=_
 rw[q0,card_map]
lemma pH(e:af≃ₗᵢ[ℝ] af){P:Fg af}(h:ai P):
  ai (bC e P):=by
 rintro q r
 obtain⟨u,rfl⟩:=e.surjective q
 simpa[bC,filter_map]using h u r
lemma l3(e:af≃ₗᵢ[ℝ] af)(P:Fg af):
  ah (bC e P)=ah P:=by
 have he (x:af):(bC e P).erase (e x)=bC e (P.erase x):=
  (Finset.map_erase e.toEquiv.toEmbedding P x).symm
 unfold ah
 rw[bC,sum_map]
 apply Co rfl fun x _=> ?_
 change(∑a∈(bC e P).erase (e x),
  if(br (bC e P) (e x) (Do (e x) a)).card=3 then(0:ℝ)else 1)=_
 rw[he]
 unfold br
 rw[he]
 simp[bC,filter_map,-Finset.map_erase]
lemma oU(e:af≃ₗᵢ[ℝ] af)(S:Fg af):
  aB (bC e S)↔aB S:=by
 have go (e:af≃ₗᵢ[ℝ] af) (S:Fg af) (hs:aB S):
   aB (bC e S):=by
  rintro _ ha _ hb _ hc
  obtain⟨a,Dq,rfl⟩:=mem_map.mp ha
  obtain⟨b,H6,rfl⟩:=mem_map.mp hb
  obtain⟨c,H7,rfl⟩:=mem_map.mp hc
  intro dE rp ps
  have DO:=hs a Dq b H6 c H7 (fun h=>dE (AP _ h)) (fun h=>rp (AP _ h))
   (fun h=>ps (AP _ h))
  have H8:=affineIndependent_iff_not_collinear_set.mpr DO
  have he:=H8.map' e.toLinearEquiv.toAffineEquiv.toAffineMap e.injective
  apply affineIndependent_iff_not_collinear_set.mp
  convert he using 1
  all_goals first | (funext i;fin_cases i<;>rfl) | rfl | with_reducible_and_instances rfl
 constructor
 ·intro h
  simpa[bC,map_map]using go e.symm (bC e S) h
 ·exact go e S
lemma nF(e:af≃ₗᵢ[ℝ] af)(P:Fg af)(m:ℕ):
  (((bC e P).powersetCard m).filter (fun S=>¬aB S)).card=
  ((P.powersetCard m).filter (fun S=>¬aB S)).card:=by
 rw[bC,powersetCard_map,filter_map,card_map]
 congr 1
 apply filter_congr
 intro S _
 exact not_congr (oU e S)
end ao
namespace ao
open Classical Filter MeasureTheory Set
def de(aF:af≃ₗ[ℝ] af)(n:ℝ×ℝ):Set af:=
 {v | v≠0∧ch n (aF v)=0}
lemma ft(e:af≃ₗᵢ[ℝ] af)(n:ℝ×ℝ):
  Ms (de e.toLinearEquiv n):=by
 apply MeasurableSet.inter (measurableSet_singleton (0:af)).compl
 apply measurableSet_eq_fun _ measurable_const
 exact((measurable_const.mul ((PiLp.continuous_apply 2 _ 0).comp e.continuous).measurable).add
  (measurable_const.mul ((PiLp.continuous_apply 2 _ 1).comp e.continuous).measurable))
lemma oV(v:af)(n:ℝ×ℝ)(t:ℝ):
  ch n (nE t v)=0↔(n.1*v 0+n.2*v 1)+t*(n.1*v 1-n.2*v 0)=0:=by
 rw[ch,nW,nX]
 have h:Real.sqrt (1+t^2)≠0:=(Real.sqrt_pos.mpr (by positivity)).ne'
 field_simp
 constructor<;>intro H<;>linarith
lemma jj(n:ℝ×ℝ)(hn:n≠0):
  Pairwise (fun t u:ℝ=>Disjoint (de (nE t).toLinearEquiv n)
   (de (nE u).toLinearEquiv n)):=by
 intro t u H9
 apply Set.disjoint_left.mpr
 rintro v ⟨hv,ht⟩ ⟨_,hu⟩
 have xl:=(oV v n t).mp ht
 have rR:=(oV v n u).mp hu
 let A:=n.1*v 0+n.2*v 1
 let B:=n.1*v 1-n.2*v 0
 have q:(t-u)*B=0:=by dsimp[B];linarith
 have hB:=(mul_eq_zero.mp q).resolve_left (sub_ne_zero.mpr H9)
 have hA:A=0:=by change A+t*B=0 at xl;simpa[hB]using xl
 have dU:0<n.1^2+n.2^2:=by
  have h:n.1≠0∨n.2≠0:=by contrapose! hn;exact Prod.ext hn.1 hn.2
  rcases h with h | h<;>nlinarith[sq_pos_of_ne_zero h,sq_nonneg n.1,sq_nonneg n.2]
 have id:(n.1^2+n.2^2)*((v 0)^2+(v 1)^2)=A^2+B^2:=by dsimp[A,B];ring
 rw[hA,hB]at id
 have hz:(v 0)^2+(v 1)^2=0:=(mul_eq_zero.mp (by simpa using id)).resolve_left dU.ne'
 apply hv
 have gn:v 0=0:=by nlinarith[sq_nonneg (v 1),sq_nonneg (v 0)]
 have a6:v 1=0:=by nlinarith[sq_nonneg (v 1),sq_nonneg (v 0)]
 ext i
 fin_cases i
 ·exact gn
 ·exact a6
lemma oW(P:ℕ→Fg af)(r2:Me af)[SFinite r2]:
  ∃e:af≃ₗᵢ[ℝ] af,∀i:Fin 8,∀n∈({(aj i).1,(aj i).2}:Fg _),
   r2 (de e.toLinearEquiv n)=0∧∀k,I0 (fun p=>ch n (e p)) (P k:Set af):=by
 let D:=⋃k,(fun z:af×af=>z.1-z.2)'' ((P k:Set af)×ˢ (P k:Set af))
 have hD:D.Countable:=countable_iUnion fun k=>(((P k).finite_toSet.prod (P k).finite_toSet).image _).countable
 let B (n:ℝ×ℝ):={t:ℝ | 0<r2 (de (nE t).toLinearEquiv n)}∪
  ⋃d∈D,{t:ℝ | d∈de (nE t).toLinearEquiv n}
 have hB (n:ℝ×ℝ) (hn:n≠0):(B n).Countable:=by
  apply Set.Countable.union
  ·exact Measure.countable_meas_pos_of_disjoint_iUnion (fun t=>ft (nE t) n)
    (jj n hn)
  ·apply hD.biUnion
   intro d _
   apply Set.Subsingleton.countable
   intro t ht u hu
   by_contra h
   exact Set.disjoint_left.mp (jj n hn h) ht hu
 have ua (i:Fin 8):(aj i).1≠0∧(aj i).2≠0:=by
  fin_cases i<;>norm_num[aj,Prod.ext_iff]
 let iK:=⋃i:Fin 8,B (aj i).1∪B (aj i).2
 have hb:iK.Countable:=countable_iUnion fun i=>
  (hB _ (ua i).1).union (hB _ (ua i).2)
 obtain⟨t,ht⟩:∃t,t∉iK:=by
  by_contra! H
  exact Set.not_countable_univ (Set.eq_univ_of_forall H▸hb)
 refine⟨nE t,?_⟩
 intro i n hn
 have q3:t∉B n:=by
  intro H
  apply ht (mem_iUnion.mpr ⟨i,?_⟩)
  rcases Finset.mem_insert.mp hn with rfl | h
  ·exact Or.inl H
  ·exact Or.inr (Finset.mem_singleton.mp h▸H)
 refine⟨nonpos_iff_eq_zero.mp (not_lt.mp fun h=>q3 (Or.inl h)),?_⟩
 intro k x hx y hy rZ
 by_contra bO
 have hd:x-y∈D:=mem_iUnion.mpr ⟨k,⟨(x,y),⟨hx,hy⟩,rfl⟩⟩
 apply q3 (Or.inr (mem_iUnion.mpr ⟨x-y,mem_iUnion.mpr ⟨hd,?_⟩⟩))
 refine⟨sub_ne_zero.mpr bO,?_⟩
 change ch n (nE t (x-y))=0
 rw[map_sub]
 simp only[ch,PiLp.sub_apply]at rZ⊢
 linarith
end ao
namespace ao
open Filter MeasureTheory Set
open scoped Topology
lemma gd{T:Type*}[TopologicalSpace T]{X Y D:T→af}
  (hx:IV X)(hy:IV Y)(hd:IV D):
  IsClosed {w | X w-Y w=Do (X w) (Y w)•D w}:=
 isClosed_eq (hx.sub hy) ((hx.dist hy).smul hd)
lemma l4{T:Type*}[MetricSpace T][Ma T][BorelSpace T]
  {X Y D:T→af}(hx:IV X)(hy:IV Y)(hd:IV D)
  {μ:Pr T}{sD:ℕ→Pr T}(hl:Te sD AB (𝓝 μ))
  (he:∀n,∀ᵐ w∂(sD n:Me T),X w-Y w=Do (X w) (Y w)•D w):
  ∀ᵐ w∂(μ:Me T),X w-Y w=Do (X w) (Y w)•D w:=by
 let R:={w | X w-Y w=Do (X w) (Y w)•D w}
 have H:=Mu hl (gd hx hy hd).isOpen_compl
 have h0 (n:ℕ):(sD n:Me T) Rᶜ=0:=he n
 change(μ:Me T) Rᶜ≤AB.liminf (fun n=>(sD n:Me T) Rᶜ)at H
 change(μ:Me T) Rᶜ=0
 simpa[h0]using H
lemma kU{T:Type*}[Ma T](μ:Me T)
  (X Y D:T→af)(hD:Measurable D)(r2:Me af)(yH:μ.map D≪r2)
  (e:af≃ₗᵢ[ℝ] af)(n:ℝ×ℝ)(q4:r2 (de e.toLinearEquiv n)=0)
  (he:∀ᵐ w∂μ,X w-Y w=Do (X w) (Y w)•D w):
  ∀ᵐ w∂μ,X w≠Y w→ch n (e (X w))≠ch n (e (Y w)):=by
 have hs:∀ᵐ w∂μ,D w∉de e.toLinearEquiv n:=by
  have H:=yH q4
  rw[Measure.map_apply hD (ft e n)]at H
  apply ae_iff.mpr
  simp only[not_not]
  exact H
 filter_upwards [he,hs]with w hw hh bO gZ
 apply hh
 have qt:=(dist_pos.mpr bO).ne'
 refine⟨fun h=>bO (sub_eq_zero.mp (by simpa[h]using hw)),?_⟩
 have H:=AP (fun v:af=>ch n (e v)) hw
 simp only[map_sub,map_smul,ch,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]at H
 change ch n (e (D w))=0
 have hh:Do (X w) (Y w)*ch n (e (D w))=0:=by
  simp only[ch]at gZ⊢
  linarith
 exact(mul_eq_zero.mp hh).resolve_left qt
lemma ku{T:Type*}[Ma T](μ:Me T)[I4 μ]
  {X:T→af}(hX:Measurable X)(V:af→ℝ)
  (vk:∀ᵐ q∂μ.prod μ,X q.1≠X q.2→V (X q.1)≠V (X q.2)){z:af}
  (hz:μ {w | X w=z}≠0):{w | X w=z}=ᵐ[μ] {w | V (X w)=V z}:=by
 let E:={w | X w=z}
 have hE:Ms E:=measurableSet_eq_fun hX measurable_const
 let:NeBot (ae (μ.restrict E)):=ae_restrict_neBot.mpr hz
 obtain⟨w,hw,hp⟩:=((ae_restrict_mem hE).and ((Measure.ae_ae_of_ae_prod vk).filter_mono ae_restrict_le)).exists
 change X w=z at hw
 filter_upwards [hp]with v hv
 apply propext
 constructor
 ·intro h;exact AP V h
 ·intro h
  by_contra bO
  exact hv (hw▸Ne.symm bO) (hw▸Eq.symm h)
end ao
namespace ao
open Classical Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology
abbrev aD:=↥(IU (0:af) 1)
def ei(x y:af):aD:=⟨(Do x y)⁻¹•(x-y),by
 rw[Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
  abs_of_nonneg dist_nonneg,←dist_eq_norm]
 by_cases h:Do x y=0
 ·simp[h]
 ·simp[h]⟩
lemma lx(x y:af):x-y=Do x y•(ei x y:af):=by
 change x-y=Do x y•((Do x y)⁻¹•(x-y))
 by_cases h:x=y
 ·simp[h]
 ·simp[smul_smul,(dist_pos.mpr h).ne']
lemma kv(x y c:af){r:ℝ}(hr:0<r):
  r•(x-c)-r•(y-c)=Do (r•(x-c)) (r•(y-c))•(ei x y:af):=by
 rw[←smul_sub,sub_sub_sub_cancel_right,dist_smul₀,Real.norm_eq_abs,abs_of_pos hr,
  dist_sub_right,mul_smul,←lx]
def cT (P:Fg af)(hp:P.Nonempty):Pr aD:=
 ak (P×ˢ P) (hp.product hp) (fun z=>ei z.1 z.2)
lemma kx(P:ℕ→Fg af)(hp:∀n,(P n).Nonempty):
  ∃(r2:Pr aD) (φ:ℕ→ℕ),StrictMono φ∧
   Te (fun k=>cT (P (φ k)) (hp (φ k))) AB (𝓝 r2):=by
 let:CompactSpace aD:=isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
 exact CompactSpace.tendsto_subseq (fun n=>cT (P n) (hp n))
lemma fu(P Q:ℕ→Fg af)(hp:∀n,(P n).Nonempty)
  (hq:∀n,(Q n).Nonempty)(hs:∀n,Q n⊆P n){w:ℝ≥0}(hw:0<w)
  (hc:Te (fun n=>((Q n).card:ℝ≥0)/(P n).card) AB (𝓝 w))
  {μ ν:Pr aD}
  (xY:Te (fun n=>cT (Q n) (hq n)) AB (𝓝 μ))
  (zI:Te (fun n=>cT (P n) (hp n)) AB (𝓝 ν)):(μ:Me aD)≪(ν:Me aD):=by
 let:CompactSpace aD:=isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
 apply gp (hc.pow 2) (pow_ne_zero 2 hw.ne') xY zI
 intro n
 have H:=il (hp n) (hq n) (hs n) (fun z=>ei z.1 z.2)
 change(((((Q n).card:ℝ≥0)/(P n).card)^2:ℝ≥0):ℝ≥0∞)•(cT (Q n) (hq n):Me aD)≤_
 have zk:((P n).card:ℝ≥0)≠0:=by exact_mod_cast card_ne_zero.mpr (hp n)
 simpa[cT,ENNReal.coe_div zk]using H
end ao
namespace ao
open Filter MeasureTheory Set
lemma l5{Ω T:Type*}[Ma Ω][Ma T]
  (μ:Me Ω)[I4 μ](κ:Me T){Z:T→Ω×Ω}
  (hZ:MeasurePreserving Z κ (μ.prod μ)){D:T→aD}{η bX:Me aD}
  (hD:MeasurePreserving D κ η)(yH:η≪bX){X:Ω→af}(hX:Measurable X)
  (e:af≃ₗᵢ[ℝ] af)(n:ℝ×ℝ)
  (q4:(bX.map Subtype.val) (de e.toLinearEquiv n)=0)
  (he:∀ᵐ w∂κ,X (Z w).1-X (Z w).2=Do (X (Z w).1) (X (Z w).2)•(D w:af))
  {z:af}(hz:μ {w | X w=z}≠0):
  {w | X w=z}=ᵐ[μ] {w | ch n (e (X w))=ch n (e z)}:=by
 have Ax:MeasurableEmbedding (Subtype.val:aD→af):=
  MeasurableEmbedding.subtype_coe Metric.isClosed_closedBall.measurableSet
 have qc:κ.map (fun w=>(D w:af))≪bX.map Subtype.val:=by
  change κ.map (Subtype.val∘D)≪_
  rw[←Measure.map_map measurable_subtype_coe hD.measurable,hD.map_eq]
  exact Ax.absolutelyContinuous_map yH
 have H:=kU κ (fun w=>X (Z w).1) (fun w=>X (Z w).2) _
  (measurable_subtype_coe.comp hD.measurable) _ qc e n q4 he
 apply ku μ hX (fun p=>ch n (e p)) _ hz
 rw[←hZ.map_eq]
 apply(ae_map_iff hZ.measurable.aemeasurable _).mpr H
 have hV:Measurable (fun p:af=>ch n (e p)):=
  (measurable_const.mul ((PiLp.continuous_apply 2 _ 0).comp e.continuous).measurable).add
    (measurable_const.mul ((PiLp.continuous_apply 2 _ 1).comp e.continuous).measurable)
 have Hs:{q:Ω×Ω | X q.1≠X q.2→ch n (e (X q.1))≠ch n (e (X q.2))}=
   {q | X q.1=X q.2}∪{q | ch n (e (X q.1))=ch n (e (X q.2))}ᶜ:=by ext q;simp;tauto
 rw[Hs]
 exact(measurableSet_eq_fun (hX.comp IY) (hX.comp I1)).union
  (measurableSet_eq_fun ((hV.comp hX).comp IY) ((hV.comp hX).comp I1)).compl
end ao
section
open Classical Filter Finset MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal
variable{Ω:Type*}[TopologicalSpace Ω][Ma Ω][BorelSpace Ω]
lemma ky{P:Fg af}{q:bs}(hq:q∈ax P)
  (g:af→af)(iF:ℝ)(hd:∀x y,Do (g x) (g y)=iF*Do x y):
  (fun i=>g (bS q i))∈bq:=by
 obtain⟨h1,h2⟩:=(show aI P q.1 q.2.1 q.2.2.1 q.2.2.2 from(rq.mp hq).2).cw
 intro i
 rw[hd,hd]
 apply AP (iF*·)
 fin_cases i
 ·rfl
 ·exact h1
 ·exact h2
lemma g5[HasOuterApproxClosed Ω][MeasurableSingletonClass Ω]{P:ℕ→Fg af}
  (q5:∀n,(ax (P n)).Nonempty)(attr:ℕ→bs→Ω)
  (db:C(Ω,Fin 4→On af))(g:ℕ→af→af)(iF:ℕ→ℝ)
  (hd:∀n x y,Do (g n x) (g n y)=iF n*Do x y)
  (mQ:∀n q,q∈ax (P n)→∀i,db (attr n q) i=Oe (g n (bS q i)))
  (ν:Pr Ω)
  (sample:Te (fun n=>ak (ax (P n)) (q5 n) (attr n)) AB (𝓝 ν)):
  ∀ᵐ q∂(ν:Me Ω).map db,q∈closure (aw '' bq):=by
 let E:=closure (aw '' bq)
 let B:=db ⁻¹' E
 have mT:IsClosed B:=isClosed_closure.preimage db.continuous
 have all (n):∀ᵐ ω∂(ak (ax (P n)) (q5 n) (attr n):Me Ω),ω∈B:=by
  apply dF
  intro q hq
  apply subset_closure
  exact⟨fun i=>g n (bS q i),ky hq (g n) (iF n) (hd n),
   funext fun i=>(mQ n q hq i).symm⟩
 have hz (n):(ak (ax (P n)) (q5 n) (attr n):Me Ω) Bᶜ=0:=ae_iff.mp (all n)
 have hp:=Mu sample mT.isOpen_compl
 change _≤AB.liminf (fun n=>(ak (ax (P n)) (q5 n) (attr n):Me Ω) Bᶜ)at hp
 have r7:(ν:Me Ω) Bᶜ=0:=by simpa[hz]using hp
 rw[ae_iff]
 change(ν:Me Ω).map db Eᶜ=0
 rw[Measure.map_apply db.continuous.measurable (show Ms Eᶜ from isClosed_closure.measurableSet.compl)]
 exact r7
lemma ly(ν:Me (Fin 4→On af))(a:af){R:ℝ}
  (hR:0<R){S:Set (Fin 4→On af)}(hS:Ms S):
  (b5 ν a R).real S=∫q,S.indicator (aV a R) q∂ν:=by
 rw[integral_indicator hS,b5,fX _ hS,
  integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (dO a R))
   (bF a hR).measurable.aestronglyMeasurable]
lemma jO(db:C(Ω,Fin 4→On af))
  (μ:Pr (On af))(ν:Pr Ω)
  (nB:∀ᵐ q∂(ν:Me Ω).map db,q∈closure (aw '' bq))
  (j1:∀i:Fin 3,MeasurePreserving (fun z=>(db z 0,db z i.succ))
    (ν:Me Ω) ((μ:Me (On af)).prod μ))
  {H:Set af}(hH:Ms H)(gr:(μ:Me (On af)) (Oe '' H)≠0)
  {ε:ℝ}(rr:0<ε):
  ∃a∈H,∃R,d3 ((μ:Me (On af)).comap Oe) a R∧
   0<∫z,aV a R (db z)∂(ν:Me Ω)∧
   (∫z,(if∃i,db z i∉Oe '' H then aV a R (db z)else 0)∂(ν:Me Ω))≤
     ε*∫z,aV a R (db z)∂(ν:Me Ω):=by
 let η:=(ν:Me Ω).map db
 have sh (i:Fin 3) (s t:Set (On af)) (hs:Ms s) (ht:Ms t):
   η.real {q | q 0∈s∧q i.succ∈t}=(μ:Me (On af)).real s*(μ:Me (On af)).real t:=by
  have DP:=(j1 i).measure_preimage (hs.prod ht).nullMeasurableSet
  rw[←measureReal_prod_prod]
  change((ν:Me Ω).map db _).toReal=_
  have uD:Ms {q:Fin 4→On af | q 0∈s∧q i.succ∈t}:=
   (hs.preimage (measurable_pi_apply 0)).inter (ht.preimage (measurable_pi_apply i.succ))
  rw[Measure.map_apply db.continuous.measurable uD]
  exact AP ENNReal.toReal DP
 obtain⟨a,ha,R,cp,gk,dq⟩:=g3 (μ:Me (On af)) η nB sh hH gr rr
 let S:Set (Fin 4→On af):={q | ∃i,q i∉Oe '' H}
 have hS:Ms S:=by
  dsimp only[S]
  rw[ofPred_exists]
  exact MeasurableSet.iUnion fun i=>(OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image' hH).compl.preimage (measurable_pi_apply i)
 have norm:(b5 η a R).real univ=∫z,aV a R (db z)∂(ν:Me Ω):=by
  dsimp only[η]
  rw[g4 _ _ cp.1,integral_map db.continuous.measurable.aemeasurable
   (bF a cp.1).measurable.aestronglyMeasurable]
 refine⟨a,ha,R,cp,norm▸gk,?_⟩
 change(b5 η a R).real S≤_ at dq
 rw[norm,ly _ _ cp.1 hS]at dq
 dsimp only[η]at dq
 rw[integral_map db.continuous.measurable.aemeasurable
  (((bF a cp.1).measurable.indicator hS).aestronglyMeasurable)]at dq
 simpa only[S,Set.indicator_apply,Set.mem_ofPred_eq]using dq
end
section
open AffineSubspace Classical EuclideanGeometry Finset
lemma eK(a b:af):
  (perpBisector a b).direction=(line[ℝ,a,b].direction)ᗮ:=by
 rw[direction_perpBisector,direction_affineSpan,vectorSpan_pair_rev]
lemma g6{P:Fg af}(hP:ai P)
  {a b c d:af}(ha:a∈P)(hb:b∈P)(hc:c∈P)(hd:d∈P)
  (dE:a≠b)(tv:c≠d)(ub:perpBisector a b=perpBisector c d):
  line[ℝ,a,b]=line[ℝ,c,d]:=by
 have Ay:line[ℝ,a,b].direction=line[ℝ,c,d].direction:=by
  have h:=AP AffineSubspace.direction ub
  simp only[eK]at h
  simpa using AP (fun S:Submodule ℝ af=>Sᗮ) h
 have sj {z:af} (hz:z∈({a,b}:Set af)) (r7:z∈({c,d}:Set af)):=
  (eq_iff_direction_eq_of_mem (subset_affineSpan ℝ _ hz) (subset_affineSpan ℝ _ r7)).mpr Ay
 by_cases rp:a=c
 ·exact sj (z:=a) (by simp) (by simp[rp])
 by_cases BK:a=d
 ·exact sj (z:=a) (by simp) (by simp[BK])
 by_cases ps:b=c
 ·exact sj (z:=b) (by simp) (by simp[ps])
 by_cases BL:b=d
 ·exact sj (z:=b) (by simp) (by simp[BL])
 have h:=jJ hP ha hb hc hd dE rp BK ps BL tv ub
 exact(h.affineSpan_eq_of_ne (by simp:a∈_) (by simp:b∈_) dE).trans
  (h.affineSpan_eq_of_ne (by simp:c∈_) (by simp:d∈_) tv).symm
lemma fJ{P:Fg af}(hP:ai P)
  {a b c d x:af}(ha:a∈P)(hb:b∈P)(hc:c∈P)(hd:d∈P)
  (dE:a≠b)(tv:c≠d)(qc:line[ℝ,a,b].direction=line[ℝ,c,d].direction)
  (hx:Do x a=Do x b)(sG:Do x c=Do x d):line[ℝ,a,b]=line[ℝ,c,d]:=by
 apply g6 hP ha hb hc hd dE tv
 apply(eq_iff_direction_eq_of_mem (mem_perpBisector_iff_dist_eq.mpr hx) (mem_perpBisector_iff_dist_eq.mpr sG)).mpr
 rw[eK,eK,qc]
def kV(S:Fg af)(L:AffineSubspace ℝ af):=
 S.offDiag.filter fun ab=>perpBisector ab.1 ab.2=L
lemma q6{a b c:af}(h:perpBisector a b=perpBisector a c):b=c:=by
 have h1:Do (midpoint ℝ a b) a=Do (midpoint ℝ a b) c:=by
  have hm:=midpoint_mem_perpBisector a b
  rw[h,mem_perpBisector_iff_dist_eq]at hm;exact hm
 have h2:Do (midpoint ℝ a c) a=Do (midpoint ℝ a c) b:=by
  have hm:=midpoint_mem_perpBisector a c
  rw[←h,mem_perpBisector_iff_dist_eq]at hm;exact hm
 rw[dist_eq_norm,dist_eq_norm,midpoint_eq_smul_add]at h1 h2
 have e1:(⅟2:ℝ)•(a+b)-a=(1/2:ℝ)•(b-a):=by
  rw[invOf_eq_inv];module
 have e2:(⅟2:ℝ)•(a+b)-c=(1/2:ℝ)•(b-a)-(c-a):=by
  rw[invOf_eq_inv];module
 have e3:(⅟2:ℝ)•(a+c)-a=(1/2:ℝ)•(c-a):=by
  rw[invOf_eq_inv];module
 have e4:(⅟2:ℝ)•(a+c)-b=(1/2:ℝ)•(c-a)-(b-a):=by
  rw[invOf_eq_inv];module
 rw[e1,e2]at h1
 rw[e3,e4]at h2
 set u:=b-a with hu
 set v:=c-a with hv
 have q1: ‖(1/2:ℝ)•u‖ ^2= ‖(1/2:ℝ)•u-v‖ ^2:=by rw[h1]
 have q2: ‖(1/2:ℝ)•v‖ ^2= ‖(1/2:ℝ)•v-u‖ ^2:=by rw[h2]
 rw[norm_sub_sq_real,norm_smul,inner_smul_left]at q1 q2
 have hi:inner ℝ v u=inner ℝ u v:=real_inner_comm u v
 have vn: ‖u-v‖ ^2=0:=by
  rw[norm_sub_sq_real]
  simp only[mul_pow,Real.norm_eq_abs,RCLike.conj_to_real]at q1 q2
  norm_num at q1 q2
  rw[hi]at q2
  first | linarith | nlinarith
 have:u-v=0:=by
  have:=pow_eq_zero_iff (n:=2) (by norm_num) |>.mp vn
  exact norm_eq_zero.mp this
 have:u=v:=sub_eq_zero.mp this
 rw[hu,hv]at this
 exact sub_left_injective this
lemma oX(S:Fg af)(L:AffineSubspace ℝ af):
  I0 Prod.fst (kV S L:Set (af×af)):=by
 intro z hz w hw he
 rcases z with⟨a,b⟩;rcases w with⟨c,d⟩;dsimp at he;subst c
 exact Prod.ext rfl (q6 ((rq.mp hz).2.trans (rq.mp hw).2.symm))
lemma e6{P S:Fg af}(hP:ai P)(mR:S⊆P)
  {L:AffineSubspace ℝ af}{a b:af}(dE:(a,b)∈kV S L):
  (kV S L).card≤(S.filter fun z=>z∈line[ℝ,a,b]).card:=by
 obtain⟨vq,ub⟩:=rq.mp dE
 obtain⟨ha,hb,bO⟩:=mem_offDiag.mp vq
 apply card_le_card_of_injOn Prod.fst _ (oX S L)
 intro z hz
 obtain⟨r7,he⟩:=rq.mp hz
 obtain⟨hc,hd,tv⟩:=mem_offDiag.mp r7
 have sQ:=g6 hP (mR ha) (mR hb) (mR hc) (mR hd) bO tv (ub.trans he.symm)
 exact rq.mpr ⟨hc,sQ▸subset_affineSpan ℝ _ (by simp)⟩
lemma c8(P Y:Fg af)(a b:af):
  ∑x∈Y,aP P x a b≤(Y.filter fun x=>x∈perpBisector a b).card:=by
 rw[card_filter]
 apply AC;intro x _;rw[ji]
 split
 ·rename_i H
  have h:=(rq.mp (mem_of_mem_erase H.2.2)).2
  simp[mem_perpBisector_iff_dist_eq,h]
 ·exact Nat.zero_le _
def bB(S:Fg af)(x:af)(D:Fg (Submodule ℝ af)):=
 S.offDiag.filter fun ab=>Do x ab.1=Do x ab.2∧line[ℝ,ab.1,ab.2].direction∈D
lemma nG{P S:Fg af}(hP:ai P)(mR:S⊆P)
  (x:af)(V:Submodule ℝ af){s:ℕ}(iJ:∀a b:af,a≠b→(S.filter fun z=>z∈line[ℝ,a,b]).card≤ s):
  (bB S x {V}).card≤ s:=by
 let Q:=bB S x {V}
 rcases Q.eq_empty_or_nonempty with h | ⟨ab,dE⟩
 ·change Q.card≤ s;simp[h]
 obtain⟨vq,hx,qc⟩:=rq.mp dE
 obtain⟨ha,hb,bO⟩:=mem_offDiag.mp vq
 let L:=perpBisector ab.1 ab.2
 have H:Q⊆kV S L:=by
  intro cd tv
  obtain⟨DQ,sG,Az⟩:=rq.mp tv
  have hd:line[ℝ,cd.1,cd.2].direction=line[ℝ,ab.1,ab.2].direction:=
   (mem_singleton.mp Az).trans (mem_singleton.mp qc).symm
  exact rq.mpr ⟨DQ,(eq_iff_direction_eq_of_mem (mem_perpBisector_iff_dist_eq.mpr sG)
   (mem_perpBisector_iff_dist_eq.mpr hx)).mpr (by rw[eK,eK,hd])⟩
 exact(CO H).trans ((e6 hP mR (H dE)).trans (iJ _ _ bO))
lemma gK{P S:Fg af}(hP:ai P)(mR:S⊆P)
  (Y:Fg af)(D:Fg (Submodule ℝ af)){s:ℕ}
  (iJ:∀a b:af,a≠b→(S.filter fun z=>z∈line[ℝ,a,b]).card≤ s):
  ∑x∈Y,(bB S x D).card≤Y.card*(D.card*s):=by
 have pd (x:af):(bB S x D).card≤D.card*s:=by
  let Q:=bB S x D
  have he:Q.card=∑V∈D,(bB S x {V}).card:=by
   rw[card_eq_sum_card_fiberwise (f:=fun ab:af×af=>line[ℝ,ab.1,ab.2].direction)
    (t:=D) (fun _ h=>(rq.mp h).2.2)]
   apply Co rfl;intro V hV;congr 1;ext ab
   simp only[Q,bB,rq,mem_singleton];constructor
   ·rintro⟨⟨h,hx,_⟩,qc⟩;exact⟨h,hx,qc⟩
   ·rintro⟨h,hx,qc⟩;exact⟨⟨h,hx,qc▸hV⟩,qc⟩
  calc
   _=_:=he
   _≤∑_V∈D,s:=AC fun V _=>nG hP mR x V iJ
   _=_:=by simp
 calc
  _≤∑_x∈Y,D.card*s:=AC fun x _=>pd x
  _=_:=by simp
end
section
open Set
open scoped BoundedContinuousFunction
def cz(a:af)(R:ℝ)(g:af→af)(iF:ℝ)
  (x:af)(r:ℝ):=
 Real.exp (-(Do (g x) a/R))*b9 (iF*r/((1/100)*R))
lemma d6(a:af)(R:ℝ)(g:af→af)(s:ℝ)
  (x:af)(r:ℝ):0≤cz a R g s x r:=
 IR (Real.exp_pos _).le (dI _)
lemma g7(a:af){R:ℝ}(hR:0<R)(g:af→af)(s:ℝ)
  (x:af)(r:ℝ):cz a R g s x r≤1:=calc
 _≤Real.exp (-(Do (g x) a/R))*1:=AE (dJ _) (Real.exp_pos _).le
 _≤_:=by rw[mul_one,Real.exp_le_one_iff];exact neg_nonpos.mpr (div_nonneg dist_nonneg hR.le)
lemma iS(a:af){R:ℝ}(hR:0<R)(g:af→af)(s:ℝ)
  (hd:∀x y,Do (g x) (g y)=s*Do x y)(x y:af):
  cz a R g s x (Do x y)≤(51/50:ℝ)*cz a R g s y (Do y x):=by
 have numeric:Real.exp (1/100:ℝ)≤51/50:=by
  have h:=H3 (Real.add_one_le_exp (-(1/100:ℝ))) (Real.exp_pos (1/100:ℝ)).le
  rw[←Real.exp_add,neg_add_cancel,Real.exp_zero]at h
  linarith
 have swap:=i8 (a:=a) (x:=g x) (y:=g y) hR (show(0:ℝ)<1/100 by norm_num)
  dI (fun _ h=>fD h)
 simp only[cu,hd]at swap
 exact swap.trans (H3 numeric (d6 a R g s y _))
lemma gq(a:af)(R:ℝ)(g:af→af)(s:ℝ)
  (hd:∀x y,Do (g x) (g y)=s*Do x y)(q:bs):
  aV a R (fun i=>Oe (g (bS q i)))=
   cz a R g s q.1 (Do q.1 q.2.1):=by
 change Real.exp (-(Do (g q.1) a/R))*b9 (Do (g q.1) (g q.2.1)/_)=_
 rw[hd]
 rfl
lemma kz(a:af){R:ℝ}(hR:0<R)(q:Fin 4→On af):
  aV a R q≤1:=by
 unfold aV
 cases q 0<;>cases q (0:Fin 3).succ
 all_goals try exact zero_le_one
 rename_i x y
 change Real.exp (-(Do x a/R))*b9 (Do x y/_)≤_
 exact(AE (dJ _) (Real.exp_pos _).le).trans
  (by rw[mul_one,Real.exp_le_one_iff];exact neg_nonpos.mpr (div_nonneg dist_nonneg hR.le))
end
section
open Classical Finset
def au(Y:Fg af)(L:AffineSubspace ℝ af):=(Y.filter fun y=>y∈L).card
def jk(C:ℝ)(Y:Fg af)(L:Fg (AffineSubspace ℝ af)):Prop:=
 ∀V⊆L,∑l∈V,(au Y l:ℝ)≤C*((Y.card:ℝ)^(2/3:ℝ)*(V.card:ℝ)^(2/3:ℝ)+Y.card+V.card)
lemma oY{α:Type*}(S:Fg α)(f:α→ℝ)(hf:∀x∈S,0≤f x):
  ∑x∈S,(f x)^(2/3:ℝ)≤(∑x∈S,f x)^(2/3:ℝ)*(S.card:ℝ)^(1/3:ℝ):=by
 have a6:(3/2:ℝ).HolderConjugate 3:=Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
 have h:=Real.inner_le_Lp_mul_Lq_of_nonneg S (f:=fun x=>(f x)^(2/3:ℝ)) (g:=fun _=>(1:ℝ)) a6
  (fun x hx=>Real.rpow_nonneg (hf x hx) _) (fun _ _=>zero_le_one)
 have yI (x) (hx:x∈S):((f x)^(2/3:ℝ))^(3/2:ℝ)=f x:=by
  rw[←Real.rpow_mul (hf x hx)];norm_num
 simpa[one_div,show(3/2:ℝ)⁻¹=2/3 by norm_num,Co rfl yI]using h
lemma g8(Y:Fg af)(L:Fg (AffineSubspace ℝ af))
  {C:ℝ}(hC:0≤C)(BU:jk C Y L)(w:AffineSubspace ℝ af→ℕ)
  {t:ℕ}(ht:∀l∈L,w l≤t):
  ∑l∈L,(w l:ℝ)*(au Y l:ℝ)≤C*((Y.card:ℝ)^(2/3:ℝ)*
   (∑l∈L,(w l:ℝ))^(2/3:ℝ)*(t:ℝ)^(1/3:ℝ)+(Y.card:ℝ)*t+∑l∈L,(w l:ℝ)):=by
 let V (k:ℕ):=L.filter (fun l=>k<w l)
 have xt (g:AffineSubspace ℝ af→ℝ):
   ∑k∈range t,∑l∈V k,g l=∑l∈L,(w l:ℝ)*g l:=by
  simp only[V,sum_filter];rw[sum_comm];apply Co rfl;intro l hl
  rw[←sum_filter]
  have eq:(range t).filter (·<w l)=range (w l):=by
   ext i;simp only[rq,mem_range];exact and_iff_right_of_imp (fun hw=>hw.trans_le (ht l hl))
  simp[eq]
 have mass:∑k∈range t,((V k).card:ℝ)=∑l∈L,(w l:ℝ):=by simpa using xt (fun _=>1)
 have hH:=oY (range t) (fun k=>((V k).card:ℝ)) (fun _ _=>by positivity)
 rw[mass,card_range]at hH
 have Ia:0≤(Y.card:ℝ)^(2/3:ℝ):=by positivity
 calc
  _=∑k∈range t,∑l∈V k,(au Y l:ℝ):=(xt _).symm
  _≤∑k∈range t,C*((Y.card:ℝ)^(2/3:ℝ)*((V k).card:ℝ)^(2/3:ℝ)+Y.card+(V k).card):=
   AC fun k _=>BU _ (H4 _ _)
  _=C*((Y.card:ℝ)^(2/3:ℝ)*(∑k∈range t,((V k).card:ℝ)^(2/3:ℝ))+(Y.card:ℝ)*t+∑l∈L,(w l:ℝ)):=by
   rw[←mul_sum];simp only[IW,←mul_sum,mass,sum_const,card_range,IX];ring
  _≤_:=by rw[mul_assoc _ _ ((t:ℝ)^(1/3:ℝ))];gcongr
end
section
open AffineSubspace Classical EuclideanGeometry Finset
def cD(ab:af×af):=perpBisector ab.1 ab.2
def aC (ab:af×af):=line[ℝ,ab.1,ab.2]
def jl(D:Fg (af×af))(l:AffineSubspace ℝ af):=
 (D.filter (fun ab=>cD ab=l)).card
lemma oZ{P S:Fg af}(hP:ai P)(mR:S⊆P)
  {D:Fg (af×af)}(hD:D⊆S.offDiag){t:ℕ}
  (hT:∀ab∈D,au S (aC ab)≤t)(l:AffineSubspace ℝ af):
  jl D l≤t:=by
 let Q:=D.filter (fun ab=>cD ab=l)
 have dh:Q⊆kV S l:=fun _ h=>rq.mpr ⟨hD (rq.mp h).1,(rq.mp h).2⟩
 rcases Q.eq_empty_or_nonempty with h | ⟨ab,dE⟩
 ·change Q.card≤t;simp[h]
 ·exact(CO dh).trans ((e6 hP mR (dh dE)).trans
   (hT ab (rq.mp dE).1))
lemma nY(Y:Fg af)(D:Fg (af×af)):
  ∑ab∈D,au Y (cD ab)=
   ∑L∈D.image cD,jl D L*au Y L:=by
 rw[←sum_fiberwise_of_maps_to (t:=D.image cD) (g:=cD)
  (fun _ h=>mem_image_of_mem _ h) (fun ab=>au Y (cD ab))]
 apply Co rfl;intro l _
 calc
  _=∑_ab∈D.filter (fun ab=>cD ab=l),au Y l:=
   Co rfl fun ab ha=>AP (au Y) (rq.mp ha).2
  _=_:=by simp[jl]
lemma nH{S:Fg af}{D:Fg (af×af)}(hD:D⊆S.offDiag)
  {t:ℕ}(ht:∀ab∈D,au S (aC ab)≤t):
  D.card≤(D.image aC).card*t^2:=by
 rw[card_eq_sum_card_fiberwise (f:=aC) (t:=D.image aC) (fun ab h=>mem_image_of_mem _ h)]
 calc
  _≤∑_L∈D.image aC,t^2:=by
   apply AC;intro l hl
   obtain⟨ab,dE,rfl⟩:=mem_image.mp hl
   let C:=S.filter fun x=>x∈aC ab
   have hs:D.filter (fun cd=>aC cd=aC ab)⊆C×ˢ C:=by
    intro cd tv
    obtain⟨hd,he⟩:=rq.mp tv
    obtain⟨hc,xc,_⟩:=mem_offDiag.mp (hD hd)
    apply If.mpr
    exact⟨rq.mpr ⟨hc,he▸subset_affineSpan ℝ _ (by simp)⟩,
     rq.mpr ⟨xc,he▸subset_affineSpan ℝ _ (by simp)⟩⟩
   calc
    _≤_:=CO hs
    _=C.card^2:=by rw[card_product,pow_two]
    _≤t^2:=Nat.pow_le_pow_left (ht ab dE) _
  _=_:=by simp
lemma d7{P S:Fg af}(hP:ai P)(mR:S⊆P)
  (Y:Fg af){D:Fg (af×af)}(hD:D⊆S.offDiag){t:ℕ}
  (hT:∀ab∈D,au S (aC ab)≤t):
  ∑ab∈D,∑x∈Y,aP P x ab.1 ab.2≤t*∑l∈D.image cD,au Y l:=by
 calc
  _≤∑ab∈D,au Y (cD ab):=AC fun _ _=>c8 ..
  _=_:=nY Y D
  _≤_:=by rw[mul_sum];exact AC fun l _=>Nat.mul_le_mul_right _ (oZ hP mR hD hT l)
lemma jP{P S:Fg af}(hP:ai P)(mR:S⊆P)
  (Y:Fg af){D:Fg (af×af)}(hD:D⊆S.offDiag){t:ℕ}
  (hT:∀ab∈D,au S (aC ab)≤t){C:ℝ}(hC:0≤C)
  (BU:jk C Y (D.image cD)):
  (∑ab∈D,∑x∈Y,(aP P x ab.1 ab.2:ℝ))≤
    C*((Y.card:ℝ)^(2/3:ℝ)*(D.card:ℝ)^(2/3:ℝ)*(t:ℝ)^(1/3:ℝ)+(Y.card:ℝ)*t+D.card):=by
 have gr:∑l∈D.image cD,(jl D l:ℝ)=D.card:=by
  exact_mod_cast(card_eq_sum_card_fiberwise (f:=cD) (fun _ h=>mem_image_of_mem _ h)).symm
 have a6:∑ab∈D,∑x∈Y,aP P x ab.1 ab.2≤∑ab∈D,au Y (cD ab):=
  AC fun _ _=>c8 ..
 rw[nY]at a6
 have bt:=g8 Y (D.image cD) hC BU (jl D)
  (fun l _=>oZ hP mR hD hT l)
 rw[gr]at bt
 exact le_trans (by exact_mod_cast a6) bt
end
section
open AffineSubspace Classical Finset j8
lemma lz(P:Fg af)(L:Fg j8.mC):
  (∑l∈L,((bY P l).card:ℝ))≤
    32*P.card+9*(P.card:ℝ)^(2/3:ℝ)*(L.card:ℝ)^(2/3:ℝ)+L.card:=by
 by_cases hP:P.card=0
 ·have he:=card_eq_zero.mp hP
  simp[he,bY]
 by_cases hL:L.card=0
 ·have he:=card_eq_zero.mp hL
  simp[he]
 let a:=(P.card:ℝ)^(1/3:ℝ)
 let b:=(L.card:ℝ)^(2/3:ℝ)
 have BV:0<(P.card:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hP
 have Fy:0<(L.card:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hL
 have ha:0<a:=Real.rpow_pos_of_pos BV _
 have hb:0<b:=Real.rpow_pos_of_pos Fy _
 have AA:a^3=P.card:=by rw[show a^3=(P.card:ℝ)^((1/3:ℝ)*(3:ℕ))from(Real.rpow_mul_natCast BV.le _ _).symm];norm_num
 have vG:b^3=(L.card:ℝ)^2:=by rw[show b^3=(L.card:ℝ)^((2/3:ℝ)*(3:ℕ))from(Real.rpow_mul_natCast Fy.le _ _).symm];norm_num
 have AD:a^2=(P.card:ℝ)^(2/3:ℝ):=by
  rw[show a^2=(P.card:ℝ)^((1/3:ℝ)*(2:ℕ))from(Real.rpow_mul_natCast BV.le _ _).symm];norm_num
 let q:=min (1/4:ℝ) (a/b)
 have hq:0<q:=lt_min (by norm_num) (div_pos ha hb)
 have hqb:q*b≤a:=(le_div_iff₀ hb).mp (min_le_right ..)
 have cr:q^2*(L.card:ℝ)^2≤a^2*b:=by
  rw[←vG,show q^2*b^3=(q*b)^2*b by ring];gcongr
 have a6:8*P.card/q≤32*(P.card:ℝ)+8*a^2*b:=by
  rcases le_total (1/4:ℝ) (a/b)with h | h
  ·rw[show q=1/4 from min_eq_left h];nlinarith[mul_pos (sq_pos_of_pos ha) hb]
  ·rw[show q=a/b from min_eq_right h]
   have he:8*P.card/(a/b)=8*a^2*b:=by rw[←AA];field_simp
   rw[he];linarith only[BV]
 have bt:=py P L hq (min_le_left ..)
 have fh:(∑l∈L,((bY P l).card:ℝ))≤(kL P L).card+(L.card:ℝ):=by exact_mod_cast sO P L
 rw[←AD];change _≤32*(P.card:ℝ)+9*a^2*b+L.card
 linarith only[fh,bt,a6,cr]
def q7(L:AffineSubspace ℝ af):=∃u:ℝ,∀z:af,z∈L↔z 0=u
def sn(L:AffineSubspace ℝ af)(f:j8.mC):=∀z:af,z∈L↔z 1=gY f (z 0)
lemma o0(a b:af)(bO:a≠b):
  q7 line[ℝ,a,b]∨∃f,sn line[ℝ,a,b] f:=by
 have i2 (t:ℝ) (i:Fin 2):AffineMap.lineMap a b t i=t*(b i-a i)+a i:=by
  simp only[AffineMap.lineMap_apply_module',PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
 have two {v w:af} (gn:v 0=w 0) (a6:v 1=w 1):v=w:=PiLp.ext (by intro i;fin_cases i<;>assumption)
 by_cases hx:a 0=b 0
 ·have hy:b 1-a 1≠0:=by
   intro he;apply bO;apply PiLp.ext;intro i;fin_cases i;exact hx;exact(sub_eq_zero.mp he).symm
  left;refine⟨a 0,?_⟩;intro z;rw[mem_affineSpan_pair_iff_exists_lineMap_eq];constructor
  ·rintro⟨t,rfl⟩;rw[i2,hx];ring
  ·intro hz;refine⟨(z 1-a 1)/(b 1-a 1),two ?_ ?_⟩
   ·simpa[i2,hx]using(hz.trans hx).symm
   ·rw[i2];field_simp;ring
 ·have hd:b 0-a 0≠0:=sub_ne_zero.mpr (Ne.symm hx)
  let m:=(b 1-a 1)/(b 0-a 0)
  right;refine⟨(m,a 1-m*a 0),?_⟩;intro z
  rw[mem_affineSpan_pair_iff_exists_lineMap_eq];constructor
  ·rintro⟨t,rfl⟩;simp only[gY,i2,m];field_simp;ring
  ·intro hz;refine⟨(z 0-a 0)/(b 0-a 0),two ?_ ?_⟩
   ·rw[i2];field_simp;ring
   ·simp only[gY,m]at hz;rw[i2,hz];field_simp;ring
def bh(L:Fg (AffineSubspace ℝ af)):Prop:=
 ∀l∈L,∃a b:af,a≠b∧l=line[ℝ,a,b]
lemma fv(P:Fg af)(L:Fg (AffineSubspace ℝ af))
  (hL:bh L):jk 40 P L:=by
 intro U hU
 let V:=U.filter q7
 let G:=U.filter (fun l=>¬q7 l)
 have DR:∑l∈V,(au P l:ℝ)≤P.card:=by
  have pd (z:af):(V.filter fun l=>z∈l).card≤1:=by
   apply card_le_one.mpr;intro l hl m hm
   obtain⟨B9,hz⟩:=rq.mp hl
   obtain⟨qC,r7⟩:=rq.mp hm
   obtain⟨u,hu⟩:=(rq.mp B9).2
   obtain⟨v,hv⟩:=(rq.mp qC).2
   have he:=((hu z).mp hz).symm.trans ((hv z).mp r7)
   ext w;rw[hu,hv,he]
  have he:∑l∈V,au P l=∑z∈P,(V.filter fun l=>z∈l).card:=by
   simp only[au,card_filter];rw[sum_comm]
  have h:∑l∈V,au P l≤P.card:=by
   rw[he];exact(AC fun z _=>pd z).trans_eq (by simp)
  exact_mod_cast h
 have pY (l) (hl:l∈G):∃f,sn l f:=by
  obtain⟨a,b,bO,rfl⟩:=hL _ (hU (rq.mp hl).1)
  exact(o0 a b bO).resolve_left (rq.mp hl).2
 let f (l):=if h:l∈G then Classical.choose (pY l h)else(0,0)
 have hf (l) (hl:l∈G):sn l (f l):=by simpa[f,hl]using Classical.choose_spec (pY l hl)
 have n6:I0 f (G:Set _):=by
  intro l hl m hm h;ext z;rw[hf l hl z,hf m hm z,h]
 have Ib:∑l∈G,(au P l:ℝ)=∑g∈G.image f,((bY P g).card:ℝ):=by
  rw[sum_image n6];apply Co rfl;intro l hl
  rw[pw];simp only[au];congr 2;ext z;simp[hf l hl z]
 have d1:((G.image f).card:ℝ)≤U.card:=by exact_mod_cast card_image_le.trans (CO (H4 _ U))
 have H:=lz P (G.image f)
 have AF:(∑l∈G,(au P l:ℝ))≤
   32*P.card+9*(P.card:ℝ)^(2/3:ℝ)*(U.card:ℝ)^(2/3:ℝ)+U.card:=by rw[Ib];exact H.trans (by gcongr)
 have split:(∑l∈V,(au P l:ℝ))+∑l∈G,(au P l:ℝ)=∑l∈U,(au P l:ℝ):=
  sum_filter_add_sum_filter_not U _ _
 have prod:0≤(P.card:ℝ)^(2/3:ℝ)*(U.card:ℝ)^(2/3:ℝ):=by positivity
 nlinarith only[DR,AF,split,prod,GE (α:=ℝ) P.card,GE (α:=ℝ) U.card]
end
section
open AffineSubspace Classical EuclideanGeometry Finset Module
lemma q8{a b:af}(dE:a≠b):
  ∃x y:af,x≠y∧perpBisector a b=line[ℝ,x,y]:=by
 let L:=perpBisector a b
 have:Fact (finrank ℝ af=1+1):=⟨by simp[af]⟩
 have hd:finrank ℝ L.direction=1:=by
  rw[show L.direction=(ℝ∙(b -ᵥ a))ᗮ from direction_perpBisector ..]
  exact Submodule.finrank_orthogonal_span_singleton (n:=1) (vsub_ne_zero.mpr (Ne.symm dE))
 have hn:L.direction≠⊥:=by intro he;rw[he,finrank_bot]at hd;contradiction
 obtain⟨v,hv,bO⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hn
 obtain⟨p,hp⟩:=perpBisector_nonempty (p₁:=a) (p₂:=b)
 have wV:p≠v+ᵥ p:=by
  intro he;apply bO;simpa[vadd_eq_add]using AP (fun q:af=>q-p) he.symm
 have vo:v+ᵥ p∈L:=vadd_mem_of_mem_direction hv hp
 have pl:line[ℝ,p,v+ᵥ p]≤L:=affineSpan_pair_le_of_mem_of_mem hp vo
 refine⟨p,v+ᵥ p,wV,Eq.symm (eq_of_direction_eq_of_nonempty_of_le ?_ ⟨p,left_mem_affineSpan_pair ..⟩ pl)⟩
 apply Submodule.eq_of_le_of_finrank_eq (direction_le pl)
 rw[direction_affineSpan,vectorSpan_pair,finrank_span_singleton (vsub_ne_zero.mpr wV),hd]
lemma gL{S:Fg af}{D:Fg (af×af)}(hD:D⊆S.offDiag):
  bh (D.image cD):=by
 intro l hl;obtain⟨ab,dE,rfl⟩:=mem_image.mp hl
 exact q8 (mem_offDiag.mp (hD dE)).2.2
lemma eL{S:Fg af}{D:Fg (af×af)}(hD:D⊆S.offDiag):
  bh (D.image aC):=by
 intro l hl;obtain⟨ab,dE,rfl⟩:=mem_image.mp hl
 exact⟨ab.1,ab.2,(mem_offDiag.mp (hD dE)).2.2,rfl⟩
lemma lU{P S:Fg af}(hP:ai P)(mR:S⊆P)
  (Y:Fg af){D:Fg (af×af)}(hD:D⊆S.offDiag){t:ℕ}
  (hT:∀ab∈D,au S (aC ab)≤t):
  (∑ab∈D,∑x∈Y,(aP P x ab.1 ab.2:ℝ))≤
    40*((Y.card:ℝ)^(2/3:ℝ)*(D.card:ℝ)^(2/3:ℝ)*(t:ℝ)^(1/3:ℝ)+(Y.card:ℝ)*t+D.card):=
 jP hP mR Y hD hT (by norm_num) (fv Y _ (gL hD))
lemma dA(P:Fg af)(L:Fg (AffineSubspace ℝ af))
  (hL:bh L){k:ℕ}(hk:80≤k)(hr:∀l∈L,k≤au P l):
  (∑l∈L,(au P l:ℝ))≤160^3*((P.card:ℝ)^2/(k:ℝ)^2+P.card):=by
 let I:ℝ:=∑l∈L,(au P l:ℝ)
 let n:ℝ:=P.card
 let m:ℝ:=L.card
 let r:ℝ:=k
 have sF:80≤r:=by dsimp[r];exact_mod_cast hk
 have sJ:0<r:=by linarith
 have hm:0≤ m:=GE _
 have hn:0≤n:=GE _
 have hI:0≤I:=sum_nonneg fun _ _=>GE _
 have Fz:r*m≤I:=by
  have h:=AC (s:=L) (f:=fun _=>k) (g:=au P) hr
  simp only[sum_const,IX]at h
  dsimp[I,m,r];rw[mul_comm];exact_mod_cast h
 have BU:I≤40*(n^(2/3:ℝ)*m^(2/3:ℝ)+n+m):=fv P L hL L (Subset.rfl)
 change I≤160^3*(n^2/r^2+n)
 by_cases dq:I≤160*n
 ·have hp:0≤n^2/r^2:=by positivity
  nlinarith only[dq,hn,hp]
 ·have h40:80*m≤I:=(H3 sF hm).trans Fz
  have a6:I≤160*(n^(2/3:ℝ)*m^(2/3:ℝ)):=by linarith
  have bt:I^3≤(160*(n^(2/3:ℝ)*m^(2/3:ℝ)))^3:=pow_le_pow_left₀ hI a6 _
  have vH (x:ℝ) (hx:0≤x):(x^(2/3:ℝ))^3=x^2:=by
   rw[←Real.rpow_mul_natCast hx];norm_num
  rw[mul_pow,mul_pow,vH n hn,vH m hm]at bt
  have fh:=H3 (pow_le_pow_left₀ (IR sJ.le hm) Fz 2) (by positivity:0≤160^3*n^2)
  have ru:=H3 bt (sq_nonneg r)
  have hp:0<I^2:=sq_pos_of_pos (lt_of_le_of_lt (by positivity) (lt_of_not_ge dq))
  have tD:(I*r^2)*I^2≤(160^3*n^2)*I^2:=by nlinarith only[fh,ru]
  have AG:I≤160^3*n^2/r^2:=(le_div_iff₀ (sq_pos_of_pos sJ)).mpr ((le_of_mul_le_mul_right tD hp))
  rw[mul_div_assoc]at AG;nlinarith only[AG,hn]
lemma ej(P:Fg af)(L:Fg (AffineSubspace ℝ af))
  (hL:bh L){k:ℕ}(hk:80≤k)(hr:∀l∈L,k≤au P l):
  (L.card:ℝ)≤160^3*((P.card:ℝ)^2/(k:ℝ)^3+P.card/(k:ℝ)):=by
 have h:=AC (s:=L) (f:=fun _=>k) (g:=au P) hr
 simp only[sum_const,IX]at h
 have h':(L.card:ℝ)*k≤∑l∈L,(au P l:ℝ):=by exact_mod_cast h
 have sF:0<(k:ℝ):=by exact_mod_cast(show 0<k by omega)
 have hh:=h'.trans (dA P L hL hk hr)
 apply(le_div_iff₀ sF).mpr hh |>.trans_eq
 field_simp
end
section
open Classical Finset
def aS(P Y:Fg af)(D:Fg (af×af)):ℝ:=
 ∑ab∈D,∑x∈Y,(aP P x ab.1 ab.2:ℝ)
def df(S:Fg af)(t:ℕ):=S.offDiag.filter fun ab=>au S (aC ab)<t
def cY(S:Fg af)(t:ℕ):=S.offDiag.filter fun ab=>
 t≤au S (aC ab)∧au S (aC ab)<8*t
def bK(p s:ℝ):=p^(2/3:ℝ)*s^(4/3:ℝ)+s^2
def a8(p s:ℝ):=p^(2/3:ℝ)*s^(2/3:ℝ)+p+s
lemma rW(x:ℝ)(hx:0≤x):(x^3)^(2/3:ℝ)=x^2:=by
 rw[←Real.rpow_natCast_mul hx];norm_num
lemma pZ(x:ℝ)(hx:0≤x):(x^2)^(2/3:ℝ)=x^(4/3:ℝ):=by
 rw[←Real.rpow_natCast_mul hx];norm_num
lemma rX(x:ℝ)(hx:0≤x):(x^3)^(1/3:ℝ)=x:=by
 rw[←Real.rpow_natCast_mul hx];norm_num
lemma uE{S:Fg af}{u:ℕ}(hu:8≤u):
  ((cY S (u^3)).card:ℝ)≤640^3*((S.card:ℝ)^2/(u:ℝ)^3+S.card*(u:ℝ)^3):=by
 let D:=cY S (u^3)
 have hD:D⊆S.offDiag:=H4 ..
 have hr (L) (hL:L∈D.image aC):u^3≤au S L:=by
  obtain⟨ab,h,rfl⟩:=mem_image.mp hL;exact(rq.mp h).2.1
 have vI:=ej S (D.image aC) (eL hD)
  (show 80≤u^3 by have:=Nat.pow_le_pow_left hu 3;omega) hr
 push_cast at vI
 have d1:=nH hD (t:=8*u^3) (fun ab h=>(rq.mp h).2.2.le)
 have h':(D.card:ℝ)≤((D.image aC).card:ℝ)*(8*(u:ℝ)^3)^2:=by exact_mod_cast d1
 have rR:(0:ℝ)<u:=by exact_mod_cast(show 0<u by omega)
 apply h'.trans ((H3 vI (sq_nonneg _)).trans_eq ?_)
 field_simp;ring
lemma fw{P S:Fg af}(hP:ai P)(mR:S⊆P)
  (Y:Fg af){u:ℕ}(hu:8≤u):
  aS P Y (cY S (u^3))≤20000000000*
   (bK Y.card S.card/u+a8 Y.card S.card*(u:ℝ)^3):=by
 let p:ℝ:=Y.card
 let s:ℝ:=S.card
 let r:ℝ:=u
 let D:=cY S (u^3)
 have hs:0≤ s:=GE _
 have hp:0≤p:=GE _
 have AH:1≤r:=by dsimp[r];exact_mod_cast(show 1≤u by omega)
 have hr:0<r:=by linarith
 have hD:D⊆S.offDiag:=H4 ..
 have hT:=lU hP mR Y hD (t:=8*u^3) (fun ab h=>(rq.mp h).2.2.le)
 change aS P Y D≤40*(p^(2/3:ℝ)*(D.card:ℝ)^(2/3:ℝ)*((8*u^3:ℕ):ℝ)^(1/3:ℝ)+p*((8*u^3:ℕ):ℝ)+D.card)at hT
 push_cast at hT
 have AI:(8*r^3)^(1/3:ℝ)=2*r:=by rw[show 8*r^3=(2*r)^3 by ring,rX _ (by positivity)]
 change aS P Y D≤40*(p^(2/3:ℝ)*(D.card:ℝ)^(2/3:ℝ)*(8*r^3)^(1/3:ℝ)+p*(8*r^3)+D.card)at hT
 rw[AI]at hT
 have hW:(D.card:ℝ)≤640^3*(s^2/r^3+s*r^3):=uE hu
 have DS:(D.card:ℝ)^(2/3:ℝ)≤640^2*(s^(4/3:ℝ)/r^2+s^(2/3:ℝ)*r^2):=by
  calc
   _≤(640^3*(s^2/r^3+s*r^3))^(2/3:ℝ):=Real.rpow_le_rpow (by positivity) hW (by norm_num)
   _=640^2*(s^2/r^3+s*r^3)^(2/3:ℝ):=by rw[Real.mul_rpow (by positivity) (by positivity),rW _ (by norm_num)]
   _≤640^2*((s^2/r^3)^(2/3:ℝ)+(s*r^3)^(2/3:ℝ)):=by
    apply AE _ (by norm_num);exact Real.rpow_add_le_add_rpow (by positivity) (by positivity) (by norm_num) (by norm_num)
   _=_:=by rw[Real.div_rpow (by positivity) (by positivity),Real.mul_rpow hs (by positivity),rW _ hr.le,pZ _ hs]
 have Ic:(D.card:ℝ)≤640^3*(s^2/r+s*r^3):=by
  apply hW.trans;gcongr;exact le_self_pow₀ AH (by decide)
 have wW:=H3 (AE DS (Real.rpow_nonneg hp (2/3:ℝ))) (by positivity:0≤2*r)
 have tw:p^(2/3:ℝ)*(640^2*(s^(4/3:ℝ)/r^2+s^(2/3:ℝ)*r^2))*(2*r)=
   2*640^2*(p^(2/3:ℝ)*s^(4/3:ℝ)/r+(p^(2/3:ℝ)*s^(2/3:ℝ))*r^3):=by field_simp
 rw[tw]at wW
 change aS P Y D≤20000000000*(bK p s/r+a8 p s*r^3)
 unfold bK a8;rw[add_div];
 have uc:0≤p^(2/3:ℝ)*s^(4/3:ℝ)/r:=by positivity
 have rQ:0≤ s^2/r:=by positivity
 have AJ:0≤(p^(2/3:ℝ)*s^(2/3:ℝ))*r^3:=by positivity
 have AK:0≤p*r^3:=by positivity
 have AL:0≤ s*r^3:=by positivity
 nlinarith only[hT,Ic,wW,uc,rQ,AJ,AK,AL]
lemma pI{P S:Fg af}(hP:ai P)(mR:S⊆P)
  (Y:Fg af)(j:ℕ):
  aS P Y (df S ((8*2^j)^3))≤80000000000*(bK Y.card S.card+
   a8 Y.card S.card*((8*2^j:ℕ):ℝ)^3):=by
 let A:=bK Y.card S.card
 let B:=a8 Y.card S.card
 have hA:0≤A:=by dsimp[A,bK];positivity
 have hB:0≤B:=by dsimp[B,a8];positivity
 have q9 (i:ℕ):aS P Y (df S ((8*2^i)^3))≤
   40000000000*(A*(2-1/((8*2^i:ℕ):ℝ))+B*((8*2^i:ℕ):ℝ)^3):=by
  induction i with
  | zero=>
   let D:=df S 512
   have hD:D⊆S.offDiag:=H4 ..
   have hW:(D.card:ℝ)≤(S.card:ℝ)^2:=by exact_mod_cast(CO hD).trans (by simp[offDiag_card,pow_two]:S.offDiag.card≤S.card^2)
   have AM:=Real.rpow_le_rpow (by positivity:0≤(D.card:ℝ)) hW (by norm_num:0≤(2/3:ℝ))
   rw[pZ _ (by positivity)]at AM
   have h:=lU hP mR Y hD (t:=512) (fun ab ha=>(rq.mp ha).2.le)
   change aS P Y D≤40*((Y.card:ℝ)^(2/3:ℝ)*(D.card:ℝ)^(2/3:ℝ)*(512:ℝ)^(1/3:ℝ)+(Y.card:ℝ)*512+D.card)at h
   rw[show(512:ℝ)^(1/3:ℝ)=8 by convert rX 8 (by norm_num)using 2;norm_num]at h
   have hm:=AE AM (Real.rpow_nonneg (GE Y.card) (2/3:ℝ))
   change aS P Y D≤40000000000*(A*(2-1/8)+B*8^3)
   dsimp only[A,B,bK,a8];nlinarith only[h,hm,hW,
    show 0≤(Y.card:ℝ)^(2/3:ℝ)*(S.card:ℝ)^(4/3:ℝ) by positivity,
    show 0≤(Y.card:ℝ)^(2/3:ℝ)*(S.card:ℝ)^(2/3:ℝ) by positivity,
    GE (α:=ℝ) Y.card,GE (α:=ℝ) S.card,sq_nonneg (S.card:ℝ)]
  | succ i ih=>
   let u:=8*2^i
   have hu:8≤u:=Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
   have rR:(0:ℝ)<u:=by exact_mod_cast(show 0<u by omega)
   have he:df S ((8*2^(i+1))^3)=df S (u^3)∪cY S (u^3):=by
    have ee:(8*2^(i+1))^3=8*u^3:=by dsimp[u];rw[pow_succ];ring
    rw[ee];ext ab;simp only[df,cY,mem_union,rq]
    by_cases h:ab∈S.offDiag<;>simp[h];omega
   have hd:Disjoint (df S (u^3)) (cY S (u^3)):=by
    apply disjoint_left.mpr;intro ab ha hb;exact(rq.mp ha).2.not_ge (rq.mp hb).2.1
   have ud:=fw hP mR Y hu
   change aS P Y (cY S (u^3))≤20000000000*(A/u+B*(u:ℝ)^3)at ud
   change aS P Y (df S (u^3))≤40000000000*(A*(2-1/(u:ℝ))+B*(u:ℝ)^3)at ih
   rw[he];unfold aS at ih ud⊢;rw[sum_union hd]
   have ee:(8*2^(i+1):ℕ)=2*u:=by dsimp[u];rw[pow_succ];ring
   rw[ee];push_cast
   have hh:1/(2*(u:ℝ))=(1/(u:ℝ))/2:=by ring
   rw[hh];simp only[div_eq_mul_inv]at ih ud⊢;nlinarith only[ih,ud,IR hB (pow_nonneg rR.le 3)]
 have h:=q9 j
 have hw:0≤1/((8*2^j:ℕ):ℝ):=by positivity
 have hh:A*(2-1/((8*2^j:ℕ):ℝ))≤2*A:=by nlinarith only[IR hA hw]
 nlinarith only[h,hh,show 0≤B*((8*2^j:ℕ):ℝ)^3 by positivity]
def cj(P:Fg af)(k t:ℕ):=P.offDiag.filter fun ab=>
 k≤au P (aC ab)∧au P (aC ab)<t
def bW(P:Fg af)(K:ℕ)(R:ℝ):=P.offDiag.filter fun ab=>
 K≤au P (cD ab)∧(au P (aC ab):ℝ)<R
lemma ra{P Y:Fg af}{D U:Fg (af×af)}(h:D⊆U):
  aS P Y D≤aS P Y U:=I5 h (by intros;positivity)
lemma jm{P S:Fg af}(hP:ai P)(mR:S⊆P)
  (Y:Fg af)(u:ℕ)(hu:8≤u)(d:ℕ):
  aS P Y (cj S (u^3) ((u*2^d)^3))≤40000000000*
   (bK Y.card S.card/u+a8 Y.card S.card*((u*2^d:ℕ):ℝ)^3):=by
 let A:=bK Y.card S.card
 let B:=a8 Y.card S.card
 have hA:0≤A:=by dsimp[A,bK];positivity
 have hB:0≤B:=by dsimp[B,a8];positivity
 have Ie (i:ℕ):aS P Y (cj S (u^3) ((u*2^i)^3))≤
   40000000000*(A*(1/(u:ℝ)-1/((u*2^i:ℕ):ℝ))+B*((u*2^i:ℕ):ℝ)^3):=by
  induction i with
  | zero=>
   have he:cj S (u^3) (u^3)=∅:=by
    apply eq_empty_iff_forall_notMem.mpr;intro ab h;exact(rq.mp h).2.2.not_ge (rq.mp h).2.1
   simp only[pow_zero,mul_one,he,aS,sum_empty,sub_self,mul_zero,zero_add];positivity
  | succ i ih=>
   let v:=u*2^i
   have vn:u≤v:=Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
   have hv:=hu.trans vn
   have a6:u^3≤v^3:=Nat.pow_le_pow_left vn _
   have e:u*2^(i+1)=2*v:=by dsimp[v];rw[pow_succ];ring
   have he:cj S (u^3) ((u*2^(i+1))^3)=cj S (u^3) (v^3)∪cY S (v^3):=by
    rw[e,show(2*v)^3=8*v^3 by ring];ext ab;simp only[cj,cY,mem_union,rq]
    by_cases h:ab∈S.offDiag<;>simp[h];omega
   have hd:Disjoint (cj S (u^3) (v^3)) (cY S (v^3)):=by
    apply disjoint_left.mpr;intro ab ha hb;exact(rq.mp ha).2.2.not_ge (rq.mp hb).2.1
   have hb:=fw hP mR Y hv
   change aS P Y (cY S (v^3))≤20000000000*(A/v+B*(v:ℝ)^3)at hb
   change aS P Y (cj S (u^3) (v^3))≤40000000000*(A*(1/(u:ℝ)-1/(v:ℝ))+B*(v:ℝ)^3)at ih
   rw[he,e];push_cast;unfold aS at ih hb⊢;rw[sum_union hd]
   rw[show 1/(2*(v:ℝ))=(1/(v:ℝ))/2 by ring]
   simp only[div_eq_mul_inv]at ih hb⊢
   nlinarith only[ih,hb,IR hB (pow_nonneg (GE v) 3)]
 have h:=Ie d
 have ha:A*(1/(u:ℝ)-1/((u*2^d:ℕ):ℝ))≤A/u:=by
  rw[mul_sub];calc
   _≤A*(1/(u:ℝ)):=sub_le_self _ (by positivity)
   _=_:=by ring
 linarith only[h,ha]
lemma kW(P:Fg af)(hP:ai P){K u:ℕ}
  (hK:80≤K)(hu:8≤u)(d:ℕ){R:ℝ}(hR:R≤((u*2^d:ℕ):ℝ)^3):
  aS P P (bW P K R)≤(u:ℝ)^3*(160^3*((P.card:ℝ)^2/(K:ℝ)^2+P.card))+
   40000000000*(bK P.card P.card/u+a8 P.card P.card*((u*2^d:ℕ):ℝ)^3):=by
 let D:=bW P K R
 let wX:=D.filter fun ab=>au P (aC ab)<u^3
 let AN:=D.filter fun ab=>¬au P (aC ab)<u^3
 have AO:D⊆P.offDiag:=H4 ..
 have ue:wX⊆P.offDiag:=(H4 ..).trans AO
 have AQ:=d7 hP (Subset.rfl:P⊆P) P ue (t:=u^3)
  (fun ab h=>(rq.mp h).2.le)
 let L:=wX.image cD
 have HR:=dA P L (gL ue) hK (by
  intro l hl;obtain⟨ab,ha,rfl⟩:=mem_image.mp hl;exact(rq.mp (rq.mp ha).1).2.1)
 have DT:aS P P wX≤(u:ℝ)^3*∑l∈L,(au P l:ℝ):=by unfold aS;exact_mod_cast AQ
 have hs:AN⊆cj P (u^3) ((u*2^d)^3):=by
  intro ab ha;obtain⟨hD,hn⟩:=rq.mp ha
  have h:=(rq.mp hD).2.2.trans_le hR
  exact rq.mpr ⟨AO hD,le_of_not_gt hn,by exact_mod_cast h⟩
 have wY:=(ra (P:=P) (Y:=P) hs).trans (jm hP (Subset.rfl:P⊆P) P u hu d)
 have split:aS P P wX+aS P P AN=aS P P D:=sum_filter_add_sum_filter_not _ _ _
 exact split▸add_le_add (DT.trans (AE HR (by positivity))) wY
lemma ss{u:ℕ}(hu:0<u){R:ℝ}(hR:(u:ℝ)^3≤R):
  ∃d:ℕ,R≤((u*2^d:ℕ):ℝ)^3∧((u*2^d:ℕ):ℝ)^3≤8*R:=by
 have rR:0<(u:ℝ)^3:=by positivity
 obtain⟨i,hi,BH⟩:=exists_nat_pow_near ((one_le_div rR).mpr hR) (by norm_num:(1:ℝ)<8)
 have a6:=(le_div_iff₀ rR).mp hi
 have bt:=(div_lt_iff₀ rR).mp BH
 refine⟨i+1,?_⟩
 have uh:((u*2^(i+1):ℕ):ℝ)^3=(8:ℝ)^(i+1)*(u:ℝ)^3:=by
  push_cast;rw[mul_pow,←pow_mul,Nat.mul_comm (i+1) 3,pow_mul];norm_num;ring
 rw[uh];refine⟨bt.le,?_⟩;rw[pow_succ];linarith only[a6]
lemma iT (P:Fg af)(hP:ai P){K u:ℕ}
  (hK:80≤K)(hu:8≤u){R:ℝ}(hR:0≤R):
  aS P P (bW P K R)≤(u:ℝ)^3*(160^3*((P.card:ℝ)^2/(K:ℝ)^2+P.card))+
   40000000000*(bK P.card P.card/u+a8 P.card P.card*(8*R)):=by
 have hB:0≤a8 P.card P.card:=by unfold a8;positivity
 rcases le_total ((u:ℝ)^3) R with hl | hh
 ·obtain⟨d,wa,x8⟩:=ss (show 0<u by omega) hl
  apply(kW P hP hK hu d wa).trans;gcongr
 ·let D:=bW P K R
  have hD:D⊆P.offDiag:=H4 ..
  have hT (ab) (ha:ab∈D):au P (aC ab)≤u^3:=by
   exact_mod_cast((rq.mp ha).2.2.le.trans hh)
  have a6:=d7 hP (Subset.rfl:P⊆P) P hD hT
  have bt:=dA P (D.image cD) (gL hD) hK
   (by intro l hl;obtain⟨ab,ha,rfl⟩:=mem_image.mp hl;exact(rq.mp ha).2.1)
  have AR:aS P P D≤(u:ℝ)^3*∑l∈D.image cD,(au P l:ℝ):=by unfold aS;exact_mod_cast a6
  apply(AR.trans (AE bt (by positivity))).trans
  exact le_add_of_nonneg_right (by unfold bK;positivity)
lemma gf{ε:ℝ}(rr:0<ε):
  ∃K:ℕ,80≤K∧∃c:ℝ,0<c∧∃N:ℕ,∀P:Fg af,N≤P.card→ai P→
   aS P P (bW P K (c*(P.card:ℝ)^(2/3:ℝ)))≤ε*(P.card:ℝ)^2:=by
 let M:ℝ:=40000000000
 let θ:=ε/4
 have hM:0<M:=by norm_num[M]
 have BW:0<θ:=by dsimp[θ];positivity
 obtain⟨yJ,vy⟩:=exists_nat_gt (2*M/θ)
 let u:=max 8 yJ
 have hu:8≤u:=le_max_left ..
 have sK:(yJ:ℝ)≤u:=by exact_mod_cast(le_max_right 8 yJ)
 have rR:0<(u:ℝ):=by exact_mod_cast(show 0<u by omega)
 have vJ:2*M/(u:ℝ)≤θ:=(div_le_iff₀ rR).mpr<| by
  have h:=(div_lt_iff₀ BW).mp (vy.trans_le sK);linarith
 let H:=160^3*(u:ℝ)^3
 obtain⟨yK,AT⟩:=exists_nat_gt (H/θ)
 let K:=max 80 yK
 have hK:80≤K:=le_max_left ..
 have sF:(yK:ℝ)≤K:=by exact_mod_cast(le_max_right 80 yK)
 have vK:(1:ℝ)≤K:=by exact_mod_cast(show 1≤K by omega)
 have FA:(0:ℝ)<K:=lt_of_lt_of_le zero_lt_one vK
 have hH:H≤θ*K:=by
  have hh:=(div_lt_iff₀ BW).mp (AT.trans_le sF);linarith
 let c:=θ/(24*M)
 have hc:0<c:=by dsimp[c];positivity
 refine⟨K,hK,c,hc,K,?_⟩
 intro P hN hP
 let n:ℝ:=P.card
 have FB:(K:ℝ)≤n:=by dsimp[n];exact_mod_cast hN
 have uc:1≤n:=vK.trans FB
 have hn:0≤n:=zero_le_one.trans uc
 have rQ:n^(2:ℝ)=n^2:=by norm_num
 have hA:bK n n=2*n^2:=by
  unfold bK;rw[←Real.rpow_add_of_nonneg hn (by norm_num) (by norm_num)];norm_num;ring
 have hB:a8 n n≤3*n^(4/3:ℝ):=by
  have h:=Real.rpow_le_rpow_of_exponent_le uc (by norm_num:(1:ℝ)≤4/3)
  rw[Real.rpow_one]at h
  unfold a8;rw[←Real.rpow_add_of_nonneg hn (by norm_num) (by norm_num)]
  norm_num;linarith
 have a6:(u:ℝ)^3*(160^3*(n^2/(K:ℝ)^2+n))≤2*θ*n^2:=by
  have Hk:H≤θ*(K:ℝ)^2:=hH.trans (AE (le_self_pow₀ vK (by decide)) BW.le)
  have Hn:H≤θ*n:=hH.trans (AE FB BW.le)
  calc
   _=H*n^2/(K:ℝ)^2+H*n:=by dsimp[H];ring
   _≤(θ*(K:ℝ)^2)*n^2/(K:ℝ)^2+(θ*n)*n:=by gcongr
   _=_:=by field_simp;ring
 have bt:M*(bK n n/u)≤θ*n^2:=by
  rw[hA,show M*(2*n^2/u)=(2*M/u)*n^2 by ring]
  exact H3 vJ (sq_nonneg n)
 have fh:M*(a8 n n*(8*(c*n^(2/3:ℝ))))≤θ*n^2:=by
  calc
   _≤M*((3*n^(4/3:ℝ))*(8*(c*n^(2/3:ℝ)))):=by gcongr
   _=(24*M*c)*(n^(4/3:ℝ)*n^(2/3:ℝ)):=by ring
   _=_:=by
    have vJ:24*M*c=θ:=by dsimp[c];field_simp
    rw[vJ,←Real.rpow_add_of_nonneg hn (by norm_num) (by norm_num),show(4/3:ℝ)+2/3=2 by norm_num,rQ]
 have hh:=iT P hP hK hu (R:=c*n^(2/3:ℝ)) (by positivity)
 change aS P P (bW P K (c*n^(2/3:ℝ)))≤(u:ℝ)^3*(160^3*(n^2/(K:ℝ)^2+n))+M*(bK n n/u+a8 n n*(8*(c*n^(2/3:ℝ))))at hh
 change _≤ε*n^2
 have he:ε=4*θ:=by dsimp[θ];ring
 rw[he];linarith
end
section
open Classical Filter Finset MeasureTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology
lemma kX{X:Type*}[Ma X][TopologicalSpace X]
  [BorelSpace X][Se X][T2Space X](μ:Pr X)
  {H:Set X}(hH:IsClosed H)(AU:∀x∈H,(μ:Me X) {x}=0):
  ((μ:Me X).prod (μ:Me X)) {z:X×X | z.1∈H∧z.1=z.2}=0:=by
 have hF:IsClosed {z:X×X | z.1∈H∧z.1=z.2}:=(hH.preimage IZ).inter (isClosed_eq IZ I3)
 rw[Measure.prod_apply hF.measurableSet];apply lintegral_eq_zero_of_ae_eq_zero
 apply ae_of_all;intro x
 change(μ:Me X) (Prod.mk x ⁻¹' {z:X×X | z.1∈H∧z.1=z.2})=0
 by_cases hx:x∈H
 ·have vL:Prod.mk x ⁻¹' {z:X×X | z.1∈H∧z.1=z.2}={x}:=by ext y;simp[hx,eq_comm]
  rw[vL];exact AU x hx
 ·have vL:Prod.mk x ⁻¹' {z:X×X | z.1∈H∧z.1=z.2}=∅:=by ext y;simp[hx]
  simp[vL]
end
section
open AffineSubspace Classical EuclideanGeometry Finset
def bl(P Y S:Fg af):ℕ:=
 ∑x∈Y,∑a∈S,∑b∈S,(S.filter (aI P x a b)).card
def aQ(S:Fg af)(L:Fg (AffineSubspace ℝ af)):=
 S.filter fun z=>∃q∈L.offDiag,z∈q.1∧z∈q.2
lemma eM(S:Fg af)(L:Fg (AffineSubspace ℝ af))
  (hL:bh L):(aQ S L).card≤L.card^2:=by
 let T:=aQ S L
 have H (z) (hz:z∈T):∃q∈L.offDiag,z∈q.1∧z∈q.2:=(rq.mp hz).2
 let tag (z:af):=if hz:z∈T then Classical.choose (H z hz)else(⊥,⊥)
 have rb (z) (hz:z∈T):tag z∈L.offDiag∧z∈(tag z).1∧z∈(tag z).2:=by
  simpa[tag,hz]using Classical.choose_spec (H z hz)
 calc
  T.card≤L.offDiag.card:=by
   apply card_le_card_of_injOn tag (fun z hz=>(rb z hz).1)
   intro z hz w hw ht
   obtain⟨hs,ha,hb⟩:=rb z hz
   obtain⟨_,hc,hd⟩:=rb w hw
   rw[←ht]at hc hd
   obtain⟨hl,hm,hn⟩:=mem_offDiag.mp hs
   obtain⟨a,b,_,he⟩:=hL _ hl
   obtain⟨c,d,_,yL⟩:=hL _ hm
   rw[he]at ha hc;rw[yL]at hb hd
   by_contra bO
   exact hn (he.trans ((affineSpan_pair_eq_of_mem_of_mem_of_ne ha hc bO).symm.trans
    ((affineSpan_pair_eq_of_mem_of_mem_of_ne hb hd bO).trans yL.symm)))
  _≤_:=by simp[offDiag_card,pow_two]
lemma rd{P:Fg af}{x a b c:af}(h:aI P x a b c):
  aC (a,b)≠aC (a,c):=by
 intro he
 have ym:Cospherical ({a,b,c}:Set af):=by
  refine⟨x,Do x a,?_⟩;intro z hz
  rcases hz with rfl | rfl | hz
  ·exact dist_comm ..
  ·rw[dist_comm];exact h.cw.1.symm
  ·rw[Set.mem_singleton_iff.mp hz,dist_comm];exact h.cw.2.symm
 have hc:c∈aC (a,b):=by rw[he];exact right_mem_affineSpan_pair ..
 have yl:=collinear_insert_of_mem_affineSpan_pair hc
 have hs:({c,a,b}:Set af)={a,b,c}:=by ext z;simp only[Set.mem_insert_iff,Set.mem_singleton_iff];tauto
 exact affineIndependent_iff_not_collinear_set.mp (ym.affineIndependent_of_ne h.1 h.2.1 h.2.2.1) (hs▸yl)
lemma ix{P S:Fg af}{L:Fg (AffineSubspace ℝ af)}
  {x a b c:af}(ha:a∈S)(hb:b∈S)(hc:c∈S)(h:aI P x a b c):
  (a,b)∈S.offDiag.filter (fun ab=>aC ab∉L)∨
  (a,c)∈S.offDiag.filter (fun ab=>aC ab∉L)∨a∈aQ S L:=by
 by_cases dE:aC (a,b)∈L
 ·by_cases rp:aC (a,c)∈L
  ·exact Or.inr (Or.inr (rq.mpr ⟨ha,(aC (a,b),aC (a,c)),mem_offDiag.mpr ⟨dE,rp,rd h⟩,
    left_mem_affineSpan_pair ..,left_mem_affineSpan_pair ..⟩))
  ·exact Or.inr (Or.inl (rq.mpr ⟨mem_offDiag.mpr ⟨ha,hc,h.2.1⟩,rp⟩))
 ·exact Or.inl (rq.mpr ⟨mem_offDiag.mpr ⟨ha,hb,h.1⟩,dE⟩)
lemma gM (P Y S : Fg af) (mR : S ⊆ P)
  (L:Fg (AffineSubspace ℝ af))(hL:bh L):
  bl P Y S≤2*(∑ab∈S.offDiag.filter (fun ab=>aC ab∉L),
   ∑x∈Y,aP P x ab.1 ab.2)+2*Y.card*L.card^2:=by
 let D:=S.offDiag.filter (fun ab=>aC ab∉L)
 let T:=aQ S L
 let f (x a b c):ℕ:=if aI P x a b c then 1 else 0
 have comp (x a b):∑c∈S,f x a b c≤aP P x a b:=by
  rw[←card_filter];exact CO (filter_subset_filter _ mR)
 have vM (x a b c):f x a b c=f x a c b:=by
  have H:aI P x a b c↔aI P x a c b:=⟨fun h=>h.kQ,fun h=>h.kQ⟩
  simp[f,H]
 have pd (x a) (ha : a ∈ S) : (∑ b ∈ S, ∑ c ∈ S, f x a b c) ≤
   2*(∑b∈S,if(a,b)∈D then aP P x a b else 0)+(if a∈T then 2 else 0):=by
  by_cases hT:a∈T
  ·have hp:∑b∈S,∑c∈S,f x a b c≤2:=by
    apply(AC fun b _=>comp x a b).trans
    apply(sum_le_sum_of_subset (f:=aP P x a) mR).trans
    rw[cf];split<;>omega
   simp only[hT,ite_true];omega
  ·let g (b c) := if (a,b) ∈ D then f x a b c else 0
   have jM (b) (hb:b∈S) (c) (hc:c∈S):f x a b c≤g b c+g c b:=by
    by_cases H:aI P x a b c
    ·rcases ix (L:=L) ha hb hc H with h | h | h
     ·change(a,b)∈D at h;simp only[g,h,ite_true];omega
     ·change(a,c)∈D at h;rw[vM x a b c];simp only[g,h,ite_true];omega
     ·exact False.elim (hT h)
    ·simp[f,H]
   have hg (b):∑c∈S,g b c≤(if(a,b)∈D then aP P x a b else 0):=by
    by_cases h:(a,b)∈D<;>simp[g,h,comp]
   calc
    _≤∑b∈S,∑c∈S,(g b c+g c b):=AC fun b hb=>AC fun c hc=>jM b hb c hc
    _=2*(∑b∈S,∑c∈S,g b c):=by
          simp_rw[IW];rw[sum_comm (f:=fun b c=>g c b)];omega
    _≤_:=by simp only[hT,ite_false,add_zero];exact Nat.mul_le_mul_left 2 (AC fun b _=>hg b)
 have hD:∀ab∈D,ab∈S×ˢ S:=fun ab h=>
  If.mpr ⟨(mem_offDiag.mp (rq.mp h).1).1,(mem_offDiag.mp (rq.mp h).1).2.1⟩
 have yM (x):∑a∈S,∑b∈S,(if(a,b)∈D then aP P x a b else 0)=
   ∑ab∈D,aP P x ab.1 ab.2:=by
  rw[←sum_product',←sum_filter]
  congr 1;ext z;simp only[rq];exact and_iff_right_of_imp (hD z)
 have AV:T⊆S:=H4 ..
 have wZ:∑a∈S,(if a∈T then 2 else 0:ℕ)=2*T.card:=by
  rw[←sum_filter];simp[filter_mem_eq_inter,inter_eq_right.mpr AV,mul_comm]
 calc
  _=∑x∈Y,∑a∈S,∑b∈S,∑c∈S,f x a b c:=by simp only[bl,f,card_filter]
  _≤∑x∈Y,∑a∈S,(2*(∑b∈S,if(a,b)∈D then aP P x a b else 0)+(if a∈T then 2 else 0)):=
   AC fun x _=>AC fun a ha=>pd x a ha
  _=2*(∑ab∈D,∑x∈Y,aP P x ab.1 ab.2)+2*Y.card*T.card:=by
   simp_rw[IW,←mul_sum,yM,wZ];rw[sum_comm (s:=Y) (t:=D)];simp;ring
  _≤_:=by gcongr;exact eM S L hL
end
section
open Classical Finset
lemma kA(P Y:Fg af){o:af}{d R:ℝ}(hd:0≤d)
  (hY:Y⊆P)(hp:∀x∈Y,Do x o≤d):
  let A:=P.filter (fun a=>R+2*d<Do a o)
  let S:=P.filter (fun b=>R<Do b o)
  2*(Y.card:ℝ)*A.card≤bl P Y S+2*(P.card+ah P):=by
 dsimp only
 let A:=P.filter (fun a=>R+2*d<Do a o)
 let S:=P.filter (fun b=>R<Do b o)
 have yo:A⊆P:=H4 ..
 have mR:S⊆P:=H4 ..
 have B6:A⊆S:=fun a ha=>rq.mpr ⟨yo ha,by linarith[(rq.mp ha).2]⟩
 have AW {x a b:af} (hx:x∈Y) (ha:a∈A) (hb:b∈P)
   (h:Do x a=Do x b):b∈S:=by
  refine rq.mpr ⟨hb,?_⟩
  have t:=dist_triangle a x o
  have u:=dist_triangle x o b
  rw[dist_comm a x,h]at t
  rw[dist_comm o b]at u
  linarith[(rq.mp ha).2,hp x hx]
 have w0 {x a:af} (hx:x∈Y) (ha:a∈A):
   dP P (x,a)=↑(∑b∈S,(S.filter (aI P x a b)).card):=by
  unfold dP
  simp only[Nat.cast_sum]
  rw[←sum_subset mR (f:=fun b=>(aP P x a b:ℝ)) (by
   intro b hb Ig
   have Ax:P.filter (aI P x a b)=∅:=filter_eq_empty_iff.mpr
    (fun c _ hg=>Ig (AW hx ha hb hg.cw.1))
   simp[aP,Ax])]
  apply Co rfl
  intro b _
  have he:S.filter (aI P x a b)=P.filter (aI P x a b):=by
   ext c
   simp only[rq]
   exact⟨fun h=>⟨mR h.1,h.2⟩,fun h=>⟨AW hx ha h.1 h.2.cw.2,h.2⟩⟩
  rw[he];rfl
 have H:=(nD P (Y×ˢ A) (product_subset_product hY yo)).2
 rw[sum_product,card_product,Nat.cast_mul]at H
 have yN:(∑x∈Y,∑a∈A,dP P (x,a))≤(bl P Y S:ℝ):=by
  unfold bl
  push_cast
  apply AC
  intro x hx
  calc
   _=∑a∈A,∑b∈S,((S.filter (aI P x a b)).card:ℝ):=by
    apply Co rfl;intro a ha;simpa using w0 hx ha
   _≤_:=I5 B6 (fun _ _ _=>sum_nonneg fun _ _=>by positivity)
 change 2*(Y.card:ℝ)*A.card≤(bl P Y S:ℝ)+_
 linarith
lemma rf{n:ℝ}(hn:1≤n):∃j:ℕ,let u:ℕ:=8*2^j
  n^(5/9:ℝ)≤(u:ℝ)^3∧(u:ℝ)^3≤512*n^(5/9:ℝ):=by
 let r:=n^(5/27:ℝ)
 have hr:1≤r:=Real.one_le_rpow hn (by norm_num)
 obtain⟨j,hl,hu⟩:=exists_nat_pow_near hr (by norm_num:(1:ℝ)<2)
 have h:r^3=n^(5/9:ℝ):=by dsimp[r];rw[←Real.rpow_mul_natCast (by positivity)];norm_num
 have hx:r≤(8*2^j:ℕ):=by push_cast;rw[pow_succ]at hu;nlinarith only[hu,show 0≤(2:ℝ)^j by positivity]
 have hy:((8*2^j:ℕ):ℝ)≤8*r:=by push_cast;linarith only[hl]
 refine⟨j,?_⟩;dsimp only;rw[←h]
 exact⟨pow_le_pow_left₀ (le_trans zero_le_one hr) hx 3,
  (pow_le_pow_left₀ (by positivity) hy 3).trans_eq (by ring)⟩
lemma qd{n t m s:ℝ}(hn:1≤n)(hs:0≤ s)(BX:s≤n)
  (ht:n^(5/9:ℝ)≤t)(hL:m≤160^3*(s^2/t^3+s/t)):m≤8192000*n^(4/9:ℝ):=by
 have iB:0<n:=by linarith
 have hr:0<n^(5/9:ℝ):=Real.rpow_pos_of_pos iB _
 have a6:s^2/t^3≤n^2/(n^(5/9:ℝ))^3:=by gcongr
 have bt:s/t≤n/n^(5/9:ℝ):=by gcongr
 have wg:n^2/(n^(5/9:ℝ))^3=n^(1/3:ℝ):=by
  rw[←Real.rpow_mul_natCast iB.le,←Real.rpow_natCast n 2,←Real.rpow_sub iB];norm_num
 have zo:n/n^(5/9:ℝ)=n^(4/9:ℝ):=by
  nth_rw 1 [←Real.rpow_one n];rw[←Real.rpow_sub iB];norm_num
 rw[wg]at a6;rw[zo]at bt
 have fh:n^(1/3:ℝ)≤n^(4/9:ℝ):=Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
 linarith
lemma qe{p s n t:ℝ}(hn:1≤n)(hp:0≤p)(hs:0≤ s)
  (Ch:p≤n)(BX:s≤n)(ht:t≤512*n^(5/9:ℝ)):
  a8 p s*t≤1536*n^(17/9:ℝ):=by
 have iB:0≤n:=le_trans zero_le_one hn
 have a6:p^(2/3:ℝ)*s^(2/3:ℝ)≤n^(4/3:ℝ):=by
  calc
   _≤n^(2/3:ℝ)*n^(2/3:ℝ):=by gcongr
   _=_:=by rw[←Real.rpow_add_of_nonneg iB (by norm_num) (by norm_num)];norm_num
 have bt:n≤n^(4/3:ℝ):=by simpa using Real.rpow_le_rpow_of_exponent_le hn (by norm_num:(1:ℝ)≤4/3)
 calc
  _≤a8 p s*(512*n^(5/9:ℝ)):=AE ht (by unfold a8;positivity)
  _≤(3*n^(4/3:ℝ))*(512*n^(5/9:ℝ)):=by apply H3 _ (by positivity);unfold a8;linarith
  _=1536*(n^(4/3:ℝ)*n^(5/9:ℝ)):=by ring
  _=_:=by rw[←Real.rpow_add_of_nonneg iB (by norm_num) (by norm_num)];norm_num
lemma dT (P Y S:Fg af)(hP:ai P)
  (BQ:Y⊆P)(mR:S⊆P):
  (bl P Y S:ℝ)≤1000000000000000*((Y.card:ℝ)^(2/3:ℝ)*(S.card:ℝ)^(4/3:ℝ)+(S.card:ℝ)^2+(P.card:ℝ)^(17/9:ℝ)):=by
 rcases P.card.eq_zero_or_pos with hn | hn
 ·have hY:Y=∅:=subset_empty.mp (card_eq_zero.mp hn▸BQ)
  simp[hY,bl];positivity
 let n:ℝ:=P.card
 have iB:1≤n:=by dsimp[n];exact_mod_cast hn
 have pX:0≤n:=le_trans zero_le_one iB
 obtain⟨j,wa,x8⟩:=rf iB
 let u:=8*2^j
 let t:=u^3
 let A:=bK Y.card S.card
 let B:=a8 Y.card S.card
 let L:=(S.offDiag.image aC).filter (fun l=>t≤au S l)
 have hL:bh L:=fun l hl=>eL (Subset.rfl:S.offDiag⊆S.offDiag) l (rq.mp hl).1
 have hu:8≤u:=Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
 have vN:80≤t:=by have:=Nat.pow_le_pow_left hu 3;change 80≤u^3;omega
 have tE:(S.offDiag.filter fun ab=>aC ab∉L)=df S t:=by
  ext ab;simp only[df,L,rq,mem_image];constructor
  ·rintro⟨ha,hh⟩;exact⟨ha,lt_of_not_ge (fun he=>hh ⟨⟨ab,ha,rfl⟩,he⟩)⟩
  ·rintro⟨ha,hh⟩;exact⟨ha,fun he=>hh.not_ge he.2⟩
 have k6:=gM P Y S mR L hL
 rw[tE]at k6
 have a6:(bl P Y S:ℝ)≤2*aS P Y (df S t)+2*(Y.card:ℝ)*(L.card:ℝ)^2:=by
  unfold aS;exact_mod_cast k6
 have bt:aS P Y (df S t)≤80000000000*(A+B*(u:ℝ)^3):=pI hP mR Y j
 have BX:(S.card:ℝ)≤n:=by dsimp[n];exact_mod_cast CO mR
 have Ch:(Y.card:ℝ)≤n:=by dsimp[n];exact_mod_cast CO BQ
 have fh:(L.card:ℝ)≤8192000*n^(4/9:ℝ):=by
  apply qd iB (GE S.card) BX (t:=(u:ℝ)^3) wa
  exact_mod_cast ej S L hL vN (fun l hl=>(rq.mp hl).2)
 have ru:B*(u:ℝ)^3≤1536*n^(17/9:ℝ):=qe iB (GE Y.card) (GE S.card) Ch BX x8
 have tD:2*(Y.card:ℝ)*(L.card:ℝ)^2≤2*8192000^2*n^(17/9:ℝ):=by
  calc
   _≤2*n*(8192000*n^(4/9:ℝ))^2:=by gcongr
   _=2*8192000^2*(n*(n^(4/9:ℝ))^2):=by ring
   _=_:=by
    rw[←Real.rpow_mul_natCast pX];nth_rw 1 [←Real.rpow_one n]
    rw[←Real.rpow_add_of_nonneg pX (by norm_num) (by norm_num)];norm_num
 have hA:0≤A:=by dsimp[A,bK];positivity
 change _≤1000000000000000*(A+n^(17/9:ℝ))
 linarith only[a6,bt,ru,tD,hA,Real.rpow_nonneg pX (17/9)]
def aM(P:Fg af)(r:ℝ):=
 (P.offDiag.image aC).filter fun l=>r≤au P l
lemma dL(P:Fg af)(r:ℝ):bh (aM P r):=
 fun l hl=>eL (Subset.rfl:P.offDiag⊆P.offDiag) l (rq.mp hl).1
lemma iG(P:Fg af){c:ℝ}(hc:0<c)(hn:1≤(P.card:ℝ))
  (hr:80≤c*(P.card:ℝ)^(2/3:ℝ)):
  ((aM P (c*(P.card:ℝ)^(2/3:ℝ))).card:ℝ) ≤
    160^3*(1/c^3+1/c)*(P.card:ℝ)^(1/3:ℝ):=by
 let n:ℝ:=P.card
 let r:=c*n^(2/3:ℝ)
 let L:=aM P r
 let k:=⌈r⌉₊
 have Ih:r≤k:=Nat.le_ceil _
 have hk:80≤k:=by exact_mod_cast(hr.trans Ih)
 have hL:=ej P L (dL _ _) hk (by
  intro l hl;apply Nat.ceil_le.mpr;exact(rq.mp hl).2)
 have iB:0<n:=lt_of_lt_of_le zero_lt_one hn
 have sJ:0<r:=mul_pos hc (Real.rpow_pos_of_pos iB _)
 have H:(L.card:ℝ)≤160^3*(n^2/r^3+n/r):=hL.trans (by gcongr)
 have a6:n^2/r^3=1/c^3:=by
  dsimp[r];rw[mul_pow,←Real.rpow_mul_natCast iB.le];norm_num;field_simp
 have bt:n/r=(1/c)*n^(1/3:ℝ):=by
  dsimp[r];rw[show n/(c*n^(2/3:ℝ))=(1/c)*(n/n^(2/3:ℝ)) by ring]
  congr 1;nth_rw 1 [←Real.rpow_one n];rw[←Real.rpow_sub iB];norm_num
 rw[a6,bt]at H
 apply H.trans;have hh:=Real.one_le_rpow hn (by norm_num:(0:ℝ)≤1/3)
 nlinarith only[AE hh (show 0≤1/c^3 by positivity)]
lemma g9{c ε:ℝ}(hc:0<c)(rr:0<ε):
  ∃N:ℕ,∀P:Fg af,N≤P.card→
   ((aQ P (aM P (c*(P.card:ℝ)^(2/3:ℝ)))).card:ℝ)≤ε*P.card:=by
 let C:=160^3*(1/c^3+1/c)
 have hC:0<C:=by dsimp[C];positivity
 let B:=max 1 (max (80/c) (C^2/ε))
 have AX:1≤B:=le_max_left ..
 have AY:80/c≤B:=(le_max_left ..).trans (le_max_right ..)
 have vG:C^2/ε≤B:=(le_max_right ..).trans (le_max_right ..)
 obtain⟨N,hN⟩:=exists_nat_gt (B^3)
 refine⟨N,?_⟩;intro P hp
 let n:ℝ:=P.card
 have hnN:(N:ℝ)≤n:=by dsimp[n];exact_mod_cast hp
 have hn:1≤n:=by have:=pow_le_pow_left₀ (by norm_num) AX 3;norm_num at this;linarith
 have pX:=le_trans zero_le_one hn
 let r:=n^(1/3:ℝ)
 have hr:1≤r:=Real.one_le_rpow hn (by norm_num)
 have fh:r^3=n:=by dsimp[r];rw[←Real.rpow_mul_natCast pX];norm_num
 have bt:r^2=n^(2/3:ℝ):=by dsimp[r];rw[←Real.rpow_mul_natCast pX];norm_num
 have FC:B≤r:=by
  by_contra! h;have h':=pow_lt_pow_left₀ h (zero_le_one.trans hr) (by decide:3≠0)
  rw[fh]at h';linarith
 have vN:80≤c*n^(2/3:ℝ):=by
  rw[←bt];have h:=(div_le_iff₀ hc).mp (AY.trans FC)
  nlinarith only[h,AE (le_self_pow₀ hr (by decide:2≠0)) hc.le]
 let L:=aM P (c*n^(2/3:ℝ))
 have hL:(L.card:ℝ)≤C*r:=iG P hc hn vN
 have hs:((aQ P L).card:ℝ)≤(L.card:ℝ)^2:=by exact_mod_cast eM P L (dL P _)
 have DU:=(div_le_iff₀ rr).mp (vG.trans FC)
 change _≤ε*n
 calc
  _≤(C*r)^2:=hs.trans (pow_le_pow_left₀ (by positivity) hL 2)
  _=C^2*r^2:=mul_pow ..
  _≤(r*ε)*r^2:=H3 DU (sq_nonneg r)
  _=_:=by rw[←fh];ring
def eo(P T:Fg af):ℕ:=
 ∑x∈P,∑a∈P,∑b∈P,(P.filter fun c=>aI P x a b c∧(x∈T∨a∈T∨b∈T∨c∈T)).card
lemma kB(P T:Fg af):eo P T≤8*P.card*T.card:=by
 let f (x a b c):ℕ:=if aI P x a b c then 1 else 0
 let g (z) (x a b c:af):=if z∈T then f x a b c else 0
 let mass (F:af→af→af→af→ℕ):=∑x∈P,∑a∈P,∑b∈P,∑c∈P,F x a b c
 have pd (x a:af):∑b∈P,∑c∈P,f x a b c≤2:=by
  simp only[f,←card_filter];change∑b∈P,aP P x a b≤2
  rw[cf];split<;>omega
 have j2:∑z∈P,(if z∈T then 2 else 0:ℕ)≤2*T.card:=by
  rw[←sum_filter];simpa[mul_comm]using Nat.mul_le_mul_left 2 (CO (show P.filter (·∈T)⊆T from fun _ h=>(rq.mp h).2))
 have gI:mass (fun x a b c=>g a x a b c)≤2*P.card*T.card:=by
  calc
   _≤∑_x∈P,∑a∈P,(if a∈T then 2 else 0:ℕ):=by
    apply AC fun x _=>AC fun a _=> ?_
    by_cases h:a∈T<;>simp[g,h,pd]
   _≤∑_x∈P,2*T.card:=AC fun _ _=>j2
   _=_:=by simp;ring
 have iE:mass (fun x a b c=>g x x a b c)≤2*P.card*T.card:=by
  calc
   _≤∑x∈P,∑_a∈P,(if x∈T then 2 else 0:ℕ):=by
    apply AC fun x _=>AC fun a _=> ?_
    by_cases h:x∈T<;>simp[g,h,pd]
   _=∑_a∈P,∑x∈P,(if x∈T then 2 else 0:ℕ):=sum_comm
   _≤∑_a∈P,2*T.card:=AC fun _ _=>j2
   _=_:=by simp;ring
 have vO (z x a b c:af):g z x a b c=g z x b a c:=by
  have he:aI P x a b c↔aI P x b a c:=⟨fun h=>h.oh,fun h=>h.oh⟩
  simp[g,f,he]
 have vP (z x a b c:af):g z x a b c=g z x a c b:=by
  have he:aI P x a b c↔aI P x a c b:=⟨fun h=>h.kQ,fun h=>h.kQ⟩
  simp[g,f,he]
 have wY:mass (fun x a b c=>g b x a b c)=mass (fun x a b c=>g a x a b c):=by
  unfold mass;apply Co rfl;intro x _;rw[sum_comm];apply Co rfl;intro a _
  apply Co rfl;intro b _;apply Co rfl;intro c _;exact vO ..
 have DV:mass (fun x a b c=>g c x a b c)=mass (fun x a b c=>g b x a b c):=by
  unfold mass;apply Co rfl;intro x _;apply Co rfl;intro a _
  rw[sum_comm];apply Co rfl;intro b _;apply Co rfl;intro c _;exact vP ..
 have jM (x a b c:af):(if aI P x a b c∧(x∈T∨a∈T∨b∈T∨c∈T)then 1 else 0:ℕ)≤
   g x x a b c+g a x a b c+g b x a b c+g c x a b c:=by
  split
  ·rename_i ht;obtain⟨h,ht⟩:=ht;rcases ht with h' | h' | h' | h'<;>simp[g,f,h,h']<;>omega
  ·exact Nat.zero_le _
 calc
  _≤ mass (fun x a b c=>g x x a b c+g a x a b c+g b x a b c+g c x a b c):=by
   simp only[eo,card_filter];exact AC fun x _=>AC fun a _=>AC fun b _=>AC fun c _=>jM x a b c
  _=mass (fun x a b c=>g x x a b c)+mass (fun x a b c=>g a x a b c)+mass (fun x a b c=>g b x a b c)+mass (fun x a b c=>g c x a b c):=by simp[mass,IW]
  _≤(2*P.card*T.card)+(2*P.card*T.card)+(2*P.card*T.card)+(2*P.card*T.card):=
   Nat.add_le_add (Nat.add_le_add (Nat.add_le_add iE gI) (wY.le.trans gI)) ((DV.trans wY).le.trans gI)
  _=_:=by ring
end
namespace ao
open Classical Filter Finset
open scoped Topology
def cN:ℝ:=1000000000000000
lemma jQ(P:Fg af)(s k:ℕ)(hk:3≤k)(hn:k≤P.card)
  (fN:4≤P.card)(hs:∀a∈P,∀b∈P,a≠b→
    (P.filter (fun c=>Collinear ℝ ({a,b,c}:Set af))).card≤ s):
  (((P.powersetCard k).filter (fun R => ¬aB R)).card : ℝ) / P.card.choose k ≤
    (48*k.choose 3)*((s:ℝ)/P.card):=by
 have h1:=Nat.pow_le_choose (α:=ℝ) 3 P.card
 have h2:P.card≤2*(P.card+1-3):=by omega
 have h3:=Nat.pow_le_pow_left h2 3
 have FD:(P.card:ℝ)^3≤8*(((P.card+1-3:ℕ):ℝ)^3):=by
  exact_mod_cast(by simpa[mul_pow]using h3)
 have h4:(P.card:ℝ)^3≤48*P.card.choose 3:=by
  rw[show P.card+1-3=P.card-2 by omega]at FD h1
  norm_num at h1
  nlinarith only[h1,FD]
 have Ii:(0:ℝ)<P.card.choose 3:=by exact_mod_cast Nat.choose_pos (hk.trans hn)
 have iB:(0:ℝ)<P.card:=by exact_mod_cast(show 0<P.card by omega)
 apply(od P s k hk hn hs).trans
 rw[←mul_div_assoc,div_le_div_iff₀ Ii iB]
 nlinarith only[H3 h4 (by positivity:0≤(s:ℝ)*(k.choose 3))]
lemma mU(P:Fg af)(hc:ai P)(m s:ℕ)
  (hm:14≤ m)(hn:32*m≤P.card)
  (hs:∀a∈P,∀b∈P,a≠b→
    (P.filter (fun c=>Collinear ℝ ({a,b,c}:Set af))).card≤ s)
  (mx:(m:ℝ)*(ah P/(P.card:ℝ)^2+cN*(152*(2*m)*(P.card:ℝ)^(-1/9:ℝ))+
    (48*(2*m).choose 3)*((s:ℝ)/P.card))≤1/32):
  (1/(64*cN*(152*4^7*24)))^3≤dK P m:=by
 obtain⟨e,K,cJ,hx,hy⟩:=rI P
 let Q:=bC e P
 have hq:ai Q:=pH e hc
 have d1:Q.card=P.card:=card_map ..
 have DW:ea Q cN:=
  fun Y hY B hB=>dT Q Y B hq hY hB
 have DX:=jQ P s (2*m) (by omega) (by omega) (by omega) hs
 rw[←kT e]
 apply lr Q K cN hq cJ hx hy (by norm_num[cN])
  DW m hm (d1▸hn)
 rw[d1,l3,nF]
 exact(AE (add_le_add_right DX _) (GE _)).trans mx
lemma lA:
  ∃δ:ℝ,0<δ∧∀(P:ℕ→Fg af) (s:ℕ→ℕ),
   (∀n,ai (P n))→
   (∀n,∀a∈P n,∀b∈P n,a≠b→
     ((P n).filter (fun c=>Collinear ℝ ({a,b,c}:Set af))).card≤ s n)→
   Te (fun n=>(P n).card) AB AB→
   Te (fun n=>ah (P n)/((P n).card:ℝ)^2) AB (𝓝 0)→
   Te (fun n=>(s n:ℝ)/(P n).card) AB (𝓝 0)→
   ∀m:ℕ,14≤ m→∀ᶠ n in AB,δ≤dK (P n) m:=by
 refine⟨(1/(64*cN*(152*4^7*24)))^3,by norm_num[cN],?_⟩
 intro P s hc hs hn he sQ m hm
 have Ij:Te (fun n=>((P n).card:ℝ)) AB AB:=tendsto_natCast_atTop_atTop.comp hn
 have ht:Te (fun n=>((P n).card:ℝ)^(-1/9:ℝ)) AB (𝓝 0):=by
  simpa only[Function.comp_def,neg_div]using(tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<1/9)).comp Ij
 have yL:=((he.add ((ht.const_mul (152*(2*m:ℝ))).const_mul cN)).add
  (sQ.const_mul (48*((2*m).choose 3:ℝ)))).const_mul (m:ℝ)
 simp only[mul_zero,add_zero]at yL
 filter_upwards [hn.eventually_ge_atTop (32*m),yL.eventually_le_const (by norm_num:(0:ℝ)<1/32)]
  with n fN mx
 exact mU (P n) (hc n) m (s n) hm fN (hs n) mx
def c2(aF:af≃ₗ[ℝ] af)(i:Fin 8){m:ℕ}(v:Fin m→af):ℕ:=
 (univ.powerset.filter fun T:Fg (Fin m)=>
   ∀j∈T,∀k∈T,a4 aF i (v j) (v k)).sup card
lemma l6(aF:af≃ₗ[ℝ] af)(i:Fin 8){m:ℕ}(v:Fin m→af):
  ∃T:Fg (Fin m),T.card=c2 aF i v∧
   ∀j∈T,∀k∈T,a4 aF i (v j) (v k):=by
 let C:=univ.powerset.filter fun T:Fg (Fin m)=>
  ∀j∈T,∀k∈T,a4 aF i (v j) (v k)
 have h:C.Nonempty:=⟨∅,by simp[C]⟩
 obtain⟨T,hT,he⟩:=exists_mem_eq_sup' h card
 exact⟨T,he.symm.trans (sup'_eq_sup h _),(rq.mp hT).2⟩
lemma oq(aF:af≃ₗ[ℝ] af)(i:Fin 8){m:ℕ}(v:Fin m→af):
  (dN (fS v) aF i).card≤c2 aF i v:=by
 let E:=dN (fS v) aF i
 let T:=univ.filter (v ·∈E)
 have dh:E⊆T.image v:=by
  intro z hz
  have hs:=(rq.mp (rq.mp hz).1).1
  obtain⟨j,_,rfl⟩:=mem_image.mp hs
  exact mem_image.mpr ⟨j,rq.mpr ⟨mem_univ _,hz⟩,rfl⟩
 have d1:E.card≤T.card:=(CO dh).trans card_image_le
 apply d1.trans
 apply Finset.le_sup (f:=card)
 apply rq.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
 intro j hj k hk
 exact mJ _ aF i _ (rq.mp hj).2 _ (rq.mp hk).2
lemma l7(P:Fg af)(aF:af≃ₗ[ℝ] af)(m:ℕ)
  (hm:0< m)(hn:2*m^2≤P.card):
  ∃i:Fin 8,dK P m/16≤
   ct P m (fun v=>(c2 aF i v:ℝ))/m:=by
 let f (i:Fin 8) (S:Fg af):ℝ:=(dN S aF i).card
 let h (S:Fg af):ℝ:=(aX S).card
 let g (i:Fin 8):=ct P m (fun v=>(c2 aF i v:ℝ))
 have a6:aE P m h≤∑i,aE P m (f i):=by
  unfold aE
  rw[←sum_div,sum_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply AC
  intro S _
  dsimp[f,h]
  exact_mod_cast oe S aF
 have bt (i:Fin 8):aE P m (f i)/2≤g i:=by
  apply(kp P m hm hn (f i) (fun _=>GE _)).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply AC
  intro v _
  dsimp only[f]
  exact_mod_cast oq aF i (fun j=>((v j:P):af))
 obtain⟨i,_,hi⟩:=univ.exists_max_image g univ_nonempty
 have fh:∑j,aE P m (f j)/2≤8*g i:=by
  apply(AC (fun j _=>(bt j).trans (hi j (mem_univ j)))).trans_eq
  simp
 rw[←sum_div]at fh
 refine⟨i,?_⟩
 change(aE P m h/m)/16≤g i/m
 have qC:(0:ℝ)< m:=by exact_mod_cast hm
 rw[div_right_comm,div_le_div_iff_of_pos_right qC]
 linarith
lemma jR:
  ∃δ:ℝ,0<δ∧∀(P:ℕ→Fg af) (s:ℕ→ℕ),
   (∀n,ai (P n))→
   (∀n,∀a∈P n,∀b∈P n,a≠b→
     ((P n).filter (fun c=>Collinear ℝ ({a,b,c}:Set af))).card≤ s n)→
   Te (fun n=>(P n).card) AB AB→
   Te (fun n=>ah (P n)/((P n).card:ℝ)^2) AB (𝓝 0)→
   Te (fun n=>(s n:ℝ)/(P n).card) AB (𝓝 0)→
   ∀aF:af≃ₗ[ℝ] af,∃i:Fin 8,∃ᶠ m in AB,∃ᶠ n in AB,
    δ≤ct (P n) m (fun v=>(c2 aF i v:ℝ))/m:=by
 obtain⟨δ,qt,H⟩:=lA
 refine⟨δ/16,by positivity,?_⟩
 intro P s hP hs hn he hl aF
 apply Filter.frequently_exists.mp
 apply Filter.Eventually.frequently
 filter_upwards [eventually_ge_atTop 14]with m hm
 apply Filter.frequently_exists.mp
 apply Filter.Eventually.frequently
 filter_upwards [H P s hP hs hn he hl m hm,hn.eventually_ge_atTop (2*m^2)]with n rv fN
 obtain⟨i,hi⟩:=l7 (P n) aF m (by omega) fN
 exact⟨i,(div_le_div_of_nonneg_right rv (by norm_num)).trans hi⟩
end ao
section
open Classical Filter Finset
open scoped Topology
structure aA(P:ℕ→Fg af):Prop where
 lB:∀n,ai (P n)
 d9:Te (fun n=>(P n).card) AB AB
 d8:Te (fun n=>ah (P n)/((P n).card:ℝ)^2) AB (𝓝 0)
lemma gN(h:¬kr):
  ∃P:ℕ→Fg af,(∀n,n+1≤(P n).card)∧aA P:=by
 unfold kr at h
 push Not at h
 let t (k:ℕ):=1/((k:ℝ)+1)
 have ht (k:ℕ):0<t k:=by dsimp[t];positivity
 choose P hN hP hD using fun k=>h (t k) (k+1) (ht k)
 refine⟨P,hN,hP,tendsto_atTop_mono (fun k=>(Nat.le_succ k).trans (hN k)) tendsto_id,?_⟩
 have DY:Te t AB (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
 apply squeeze_zero (g:=fun k=>8*t k) _ _ (by simpa using DY.const_mul 8)
 ·intro k;apply div_nonneg _ (sq_nonneg _)
  unfold ah
  exact sum_nonneg fun _ _=>sum_nonneg fun _ _=>by split<;>norm_num
 ·intro k
  let n:ℝ:=(P k).card
  have hn:(k:ℝ)+1≤n:=by dsimp[n];exact_mod_cast hN k
  have hp:0<n:=by linarith[GE (α:=ℝ) k]
  have h1:1≤t k*n:=by
   dsimp[t];rw[one_div_mul_eq_div];exact(one_le_div (by positivity)).mpr hn
  have H:=d2 (hP k)
  change ah (P k)≤2*(3*cI (P k)-n*(n-1))at H
  apply(div_le_iff₀ (sq_pos_of_pos hp)).mpr
  have Ik:cI (P k)≤(1/3+t k)*n^2:=hD k
  nlinarith only[H,Ik,H3 h1 hp.le]
def c4(P:Fg af):=(P.powerset.filter (fun T:Fg af=>Collinear ℝ (T:Set af))).sup card
lemma aA.lC{P:ℕ→Fg af}(h:aA P):
  Te (fun n=>(c4 (P n):ℝ)/(P n).card) AB (𝓝 0):=by
 apply Metric.tendsto_nhds.mpr
 intro ε he
 obtain⟨δ,qt,N,H⟩:=fq he
 have mx:=h.d8.eventually_lt_const (by linarith:0<δ)
 filter_upwards [h.d9.eventually_ge_atTop (max 1 N),mx]with n hn yL
 let S:=P n
 have iB:0<(S.card:ℝ):=Nat.cast_pos.mpr ((le_max_left 1 N).trans hn)
 have iK:ah S<δ*(S.card:ℝ)^2:=(div_lt_iff₀ (sq_pos_of_pos iB)).mp yL
 have AZ:=jH S
 unfold cR at AZ
 have hd:cI S≤(1/3+δ)*(S.card:ℝ)^2:=by nlinarith[mul_pos qt (sq_pos_of_pos iB)]
 let F:=S.powerset.filter (fun T:Fg af=>Collinear ℝ (T:Set af))
 have hF:F.Nonempty:=⟨∅,by simp[F,collinear_empty]⟩
 obtain⟨T,hT,hm⟩:=exists_mem_eq_sup' hF card
 have qC:T.card=c4 S:=hm.symm.trans (sup'_eq_sup hF card)
 have qv:=H S ((le_max_right 1 N).trans hn) (h.lB n) hd T
  (mem_powerset.mp (rq.mp hT).1) (rq.mp hT).2
 rw[Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
 apply(div_lt_iff₀ iB).mpr
 rwa[←qC]
lemma qf{u t:ℝ}(hu:0≤u)(ht:0≤t)(h:u≤t^3)
  (xl:t≤1):u^(4/3:ℝ)+u^2≤2*t*u:=by
 have Il:u^(1/3:ℝ)≤t:=calc
  _≤(t^3)^(1/3:ℝ):=Real.rpow_le_rpow hu h (by norm_num)
  _=t:=by rw[←Real.rpow_natCast t 3,←Real.rpow_mul ht];norm_num
 have h3:u≤t:=h.trans (by nlinarith[IR (IR ht (sub_nonneg.mpr xl)) (by linarith:0≤t+1)])
 rw[show(4/3:ℝ)=1+1/3 by norm_num,Real.rpow_add_of_nonneg hu (by norm_num) (by norm_num),Real.rpow_one]
 nlinarith[AE Il hu,AE h3 hu]
lemma o1{P Y:Fg af}{o:af}{d R:ℝ}
  (hd:0≤d)(hY:Y⊆P)(hp:∀x∈Y,Do x o≤d)(hn:0<P.card)
  {t C:ℝ}(ht:0≤t)(xl:t≤1)(hC:0≤C)(Im:4*C*t≤1)
  (fZ:∀S⊆P,(bl P Y S:ℝ)≤C*((Y.card:ℝ)^(2/3:ℝ)*
    (S.card:ℝ)^(4/3:ℝ)+(S.card:ℝ)^2+(P.card:ℝ)^(17/9:ℝ)))
  (uZ:(P.card:ℝ)≤2*Y.card)
  (ik:(((P.filter (fun x=>R<Do x o)).card:ℝ)/P.card)≤t^3):
  ((P.filter (fun x => R+2*d < Do x o)).card:ℝ)/P.card ≤
    (((P.filter (fun x=>R<Do x o)).card:ℝ)/P.card)/2+
    C*(P.card:ℝ)^(-(1/9):ℝ)+2*((P.card:ℝ)+ah P)/(P.card:ℝ)^2:=by
 let n:ℝ:=P.card
 let S:=P.filter (fun x=>R<Do x o)
 let A:=P.filter (fun x=>R+2*d<Do x o)
 let u:=(S.card:ℝ)/n
 have tc:0<n:=Nat.cast_pos.mpr hn
 have yO:0≤u:=div_nonneg (GE _) tc.le
 have FE:(S.card:ℝ)=n*u:=by dsimp[u];field_simp
 have fN:(Y.card:ℝ)≤n:=Nat.cast_le.mpr (CO hY)
 have sE:=fZ S (H4 ..)
 have A0:n^(2/3:ℝ)*(S.card:ℝ)^(4/3:ℝ)=n^2*u^(4/3:ℝ):=by
  rw[FE,Real.mul_rpow tc.le yO,←mul_assoc,←Real.rpow_add tc]
  norm_num
 have eh:n^(17/9:ℝ)=n^2*n^(-(1/9):ℝ):=by
  rw[←Real.rpow_natCast n 2,←Real.rpow_add tc];norm_num
 have FH:=H3 (Real.rpow_le_rpow (GE _) fN
  (by norm_num:0≤(2/3:ℝ))) (Real.rpow_nonneg (GE S.card) (4/3:ℝ))
 rw[A0]at FH
 have DZ:C*(u^(4/3:ℝ)+u^2)≤u/2:=by
  nlinarith[AE (qf yO ht ik xl) hC,
   H3 Im yO]
 have H:=kA P Y hd hY hp (R:=R)
 change 2*(Y.card:ℝ)*A.card≤(bl P Y S:ℝ)+2*(n+ah P)at H
 change(A.card:ℝ)/n≤u/2+C*n^(-(1/9):ℝ)+2*(n+ah P)/n^2
 change(bl P Y S:ℝ)≤C*((Y.card:ℝ)^(2/3:ℝ)*
  (S.card:ℝ)^(4/3:ℝ)+(S.card:ℝ)^2+n^(17/9:ℝ))at sE
 rw[eh]at sE
 have w1:(S.card:ℝ)^2=n^2*u^2:=by rw[FE,mul_pow]
 rw[w1]at sE
 have ha:=H3 uZ (GE A.card)
 change n*A.card≤_ at ha
 field_simp[tc.ne']
 nlinarith only[ha,H,sE,AE FH hC,
  AE DZ (sq_nonneg n)]
lemma o2{a:ℕ→ℝ}{e:ℝ}
  (h:∀j,a (j+1)≤a j/2+e)(h0:a 0≤1)(he:0≤e)(j:ℕ):
  a j≤(1/2:ℝ)^j+2*e:=by
 induction j with
 | zero=>simpa using(show a 0≤1+2*e by linarith)
 | succ j ih=>rw[pow_succ];linarith[h j]
lemma mV(P:Fg af)(hg:ai P)(o:af){d:ℝ}
  (hd:0≤d)(hn:0<P.card)(xu:
    ((P.filter (fun x=>d<Do x o)).card:ℝ)/P.card≤(1/(10^16):ℝ)^3)(j:ℕ):
  ((P.filter (fun x => (1+2*(j:ℝ))*d < Do x o)).card:ℝ)/P.card ≤
    (1/2:ℝ)^j+2*(10^15*(P.card:ℝ)^(-(1/9):ℝ)+
      2*((P.card:ℝ)+ah P)/(P.card:ℝ)^2):=by
 let Y:=P.filter (fun x=>Do x o≤d)
 let T (R:ℝ):=P.filter (fun x=>R<Do x o)
 let a (i:ℕ):=((T ((1+2*(i:ℝ))*d)).card:ℝ)/P.card
 have tc:0<(P.card:ℝ):=Nat.cast_pos.mpr hn
 have dU:Y.card+(T d).card=P.card:=by
  simpa[Y,T,not_le]using P.card_filter_add_card_filter_not (fun x=>Do x o≤d)
 have hc:((T d).card:ℝ)≤((1/(10^16):ℝ)^3)*(P.card:ℝ):=(div_le_iff₀ tc).mp xu
 have hh:(P.card:ℝ)≤2*Y.card:=by exact_mod_cast dU▸(show Y.card+(T d).card≤2*Y.card by
  have he:(Y.card:ℝ)+(T d).card=P.card:=by exact_mod_cast dU
  have Av:((T d).card:ℝ)≤Y.card:=by linarith
  exact_mod_cast(show(Y.card:ℝ)+(T d).card≤2*Y.card by linarith))
 have ha (i:ℕ):a i≤(1/(10^16):ℝ)^3:=by
  apply le_trans _ xu
  apply div_le_div_of_nonneg_right _ tc.le
  apply Nat.cast_le.mpr
  apply CO
  intro x hx
  obtain⟨D0,hxR⟩:=rq.mp hx
  exact rq.mpr ⟨D0,by nlinarith[IR (GE (α:=ℝ) i) hd]⟩
 have D1:0≤ah P:=by
  unfold ah
  exact sum_nonneg fun _ _=>sum_nonneg fun _ _=>by split<;>norm_num
 apply o2 (a:=a) _ (by linarith[ha 0]) (by positivity)
 intro i
 have jM:=o1 (P:=P) (Y:=Y) hd (H4 ..)
  (fun x hx=>(rq.mp hx).2) hn (t:=1/10^16) (C:=10^15)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (fun S hS=>by simpa only[show(10:ℝ)^15=1000000000000000 by norm_num]using dT P Y S hg (H4 ..) hS)
  hh (ha i)
 simpa[a,T,add_assoc,show(1+2*((i:ℝ)+1))*d=(1+2*(i:ℝ))*d+2*d by ring]using jM
end
namespace ao
open Classical Finset MeasureTheory
open scoped ENNReal
lemma l8{A X:Type*}[Fintype A][Nonempty A][Ma X]
  (m:ℕ)(g:A→X):
  Measure.pi (fun _:Fin m=>(ak univ univ_nonempty g:Me X))=
   (ak (univ:Fg (Fin m→A)) univ_nonempty (fun v i=>g (v i)):Me _):=by
 apply Measure.pi_eq
 intro s hs
 rw[bE _ _ _ _ (MeasurableSet.univ_pi hs)]
 have hR:∀i,(ak univ univ_nonempty g:Me X) (s i)=
   ((univ.filter (fun a:A=>g a∈s i)).card:ℝ≥0∞)/Fintype.card A:=by
  intro i
  simpa using bE univ univ_nonempty g (s i) (hs i)
 simp_rw[hR]
 have vL:univ.filter (fun v:Fin m→A=>(fun i=>g (v i))∈Set.univ.pi s)=
   Fintype.piFinset (fun i=>univ.filter (fun a:A=>g a∈s i)):=by
  ext v;simp
 rw[vL,Fintype.card_piFinset,Nat.cast_prod]
 simp only[card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,div_eq_mul_inv,prod_mul_distrib,
  prod_const]
 congr 1
 simpa only[ENNReal.rpow_natCast]using(ENNReal.inv_rpow (Fintype.card A) (m:ℝ)).symm
lemma iU{X:Type*}[Ma X][MeasurableSingletonClass X]
  (P:Fg af)(hp:P.Nonempty)(m:ℕ)(g:af→X)(f:(Fin m→X)→ℝ):
  ct P m (fun v=>f (fun i=>g (v i)))=
   ∫v,f v∂(Measure.pi (fun _:Fin m=>(ak P hp g:Me X))):=by
 let:Nonempty P:=hp.to_subtype
 have he:(ak P hp g:Me X)=
   (ak (univ:Fg P) univ_nonempty (fun a=>g (a:af)):Me X):=by
  apply Measure.ext
  intro B hB
  rw[bE _ _ _ _ hB,bE _ _ _ _ hB]
  simp only[card_univ,Fintype.card_coe]
  congr 2
  symm
  exact card_bij (fun a _=>(a:af)) (fun a ha=>rq.mpr ⟨a.2,(rq.mp ha).2⟩)
   (fun _ _ _ _ h=>Subtype.ext h) (fun b hb=>⟨⟨b,(rq.mp hb).1⟩,
     rq.mpr ⟨mem_univ _,(rq.mp hb).2⟩,rfl⟩)
 simp_rw[he]
 rw[l8,aZ]
 simp[ct]
end ao
namespace ao
open Classical Filter Finset MeasureTheory
open scoped ENNReal Topology
def bf{X:Type*}(R:Set (X×X)){m:ℕ}(v:Fin m→X):ℕ:=
 (univ.powerset.filter fun T:Fg (Fin m)=>
   ∀j∈T,∀k∈T,(v j,v k)∈R).sup card
lemma jn{X:Type*}(R:Set (X×X)){m:ℕ}(v:Fin m→X):
  ∃T:Fg (Fin m),T.card=bf R v∧∀j∈T,∀k∈T,(v j,v k)∈R:=by
 let C:=univ.powerset.filter fun T:Fg (Fin m)=>∀j∈T,∀k∈T,(v j,v k)∈R
 have h:C.Nonempty:=⟨∅,by simp[C]⟩
 obtain⟨T,hT,he⟩:=exists_mem_eq_sup' h card
 exact⟨T,he.symm.trans (sup'_eq_sup h _),(rq.mp hT).2⟩
lemma mW{X:Type*}(R:Set (X×X)){m:ℕ}(v:Fin m→X):
  bf R v≤ m:=by
 obtain⟨T,hT,_⟩:=jn R v
 rw[←hT]
 simpa using T.card_le_univ
lemma dc{X:Type*}[TopologicalSpace X]{R:Set (X×X)}
  (hR:IsClosed R)(m k:ℕ):IsClosed {v:Fin m→X | k≤bf R v}:=by
 let C:=(univ:Fg (Fg (Fin m))).filter (k≤·.card)
 have he:{v:Fin m→X | k≤bf R v}=⋃T∈C,
   ⋂j∈T,⋂b∈T,(fun v:Fin m→X=>(v j,v b)) ⁻¹' R:=by
  ext v
  simp only[Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_iInter,Set.mem_preimage]
  constructor
  ·intro h
   obtain⟨T,hT,fa⟩:=jn R v
   exact⟨T,rq.mpr ⟨mem_univ _,hT▸h⟩,fa⟩
  ·rintro⟨T,hT,fa⟩
   apply(rq.mp hT).2.trans
   exact Finset.le_sup (f:=card) (rq.mpr ⟨mem_powerset.mpr (subset_univ _),fa⟩)
 rw[he]
 exact isClosed_biUnion_finset fun T _=>isClosed_iInter fun j=>isClosed_iInter fun _=>
  isClosed_iInter fun b=>isClosed_iInter fun _=>
   hR.preimage ((continuous_apply j).prodMk (continuous_apply b))
lemma kc{X:Type*}(R:Set (X×X)){m:ℕ}(v:Fin m→X):
  (bf R v:ℝ)=∑k∈range m,
    ({w:Fin m→X | k+1≤bf R w}:Set _).indicator 1 v:=by
 let l:=bf R v
 have pl:l≤ m:=mW R v
 have he:(range m).filter (fun k=>k+1≤l)=range l:=by ext k;simp;omega
 simp only[Set.indicator_apply,Set.mem_ofPred_eq,Pi.one_apply]
 change(l:ℝ)=∑k∈range m,if k+1≤l then 1 else 0
 rw[←sum_filter,he]
 simp
lemma mX{X:Type*}[TopologicalSpace X][Ma X]
  [OpensMeasurableSpace X][Se X]{R:Set (X×X)}(hR:IsClosed R)(m:ℕ)
  (μ:Me (Fin m→X))[I4 μ]:
  (∫v,(bf R v:ℝ)∂μ)=∑k∈range m,μ.real {v | k+1≤bf R v}:=by
 simp_rw[kc R]
 rw[integral_finsetSum]
 ·exact Co rfl fun k _=>integral_indicator_one (dc hR m (k+1)).measurableSet
 ·exact fun k _=>(integrable_const (1:ℝ)).indicator (dc hR m (k+1)).measurableSet
lemma iV{X:Type*}[MetricSpace X][Se X]
  [Ma X][BorelSpace X]{R:Set (X×X)}(hR:IsClosed R){m:ℕ}
  {μ:Pr (Fin m→X)}{sD:ℕ→Pr (Fin m→X)}
  (hw:Te sD AB (𝓝 μ)){c:ℝ}
  (hc:∃ᶠ n in AB,c≤∫v,(bf R v:ℝ)∂(sD n:Me (Fin m→X))):
  c≤∫v,(bf R v:ℝ)∂(μ:Me (Fin m→X)):=by
 simp_rw[mX hR]at hc⊢
 apply le_of_forall_pos_le_add
 intro ε rr
 let e:=ε/(m+1)
 have he:0<e:=by dsimp[e];positivity
 have jM (k:ℕ):∀ᶠ n in AB,
   (sD n:Me (Fin m→X)).real {v | k+1≤bf R v}≤
     (μ:Me (Fin m→X)).real {v | k+1≤bf R v}+e:=by
  let B:={v:Fin m→X | k+1≤bf R v}
  have Hu:=ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw (dc hR m (k+1))
  have H:=Hu.trans_lt (ENNReal.lt_add_right (I2 (μ:Me (Fin m→X)) B) (ENNReal.ofReal_pos.mpr he).ne')
  filter_upwards [Filter.eventually_lt_of_limsup_lt H]with n hn
  have h:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨I2 _ _,ENNReal.ofReal_ne_top⟩) hn.le
  rwa[ENNReal.toReal_add (I2 _ _) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal he.le]at h
 obtain⟨n,hl,hu⟩:=(hc.and_eventually ((range m).eventually_all.mpr fun k _=>jM k)).exists
 refine hl.trans ((AC hu).trans ?_)
 rw[IW,sum_const,card_range,IX]
 apply add_le_add_right
 dsimp[e]
 rw[←mul_div_assoc,div_le_iff₀ (by positivity:(0:ℝ)< m+1)]
 nlinarith
end ao
namespace ao
open Filter MeasureTheory
open scoped Topology
def dr{X:Type*}[Ma X](m:ℕ)(ρ:Pr X):
  Pr (Fin m→X):=⟨Measure.pi (fun _:Fin m=>(ρ:Me X)),inferInstance⟩
lemma mY{X:Type*}[MetricSpace X][Se X]
  [Ma X][BorelSpace X](m:ℕ):IV (dr (X:=X) m):=by
 induction m with
 | zero=>
  have h0 (ρ:Pr X):dr 0 ρ=
    (⟨Measure.dirac (Fin.elim0:Fin 0→X),inferInstance⟩:Pr _):=by
   apply Subtype.ext
   apply Measure.ext
   intro s _
   rcases Set.eq_empty_or_nonempty s with rfl | ⟨v,hv⟩
   ·simp
   ·have hs:s=Set.univ:=Set.eq_univ_of_forall fun x=>Subsingleton.elim v x▸hv
    simp[hs]
  rw[show dr (X:=X) 0=_ from funext h0]
  exact continuous_const
 | succ m ih=>
  let e:=(MeasurableEquiv.piFinSuccAbove (fun _:Fin (m+1)=>X) 0).symm
  have he:IV (e:(X×(Fin m→X))→(Fin (m+1)→X)):=by
   apply continuous_pi
   apply(Fin.forall_iff_succAbove (P:=fun i=>IV (fun a=>e a i)) 0).2
   constructor
   ·simpa[e]using(IZ:IV (Prod.fst:X×(Fin m→X)→X))
   ·intro j
    simpa[e,Function.comp_def]using(continuous_apply j).comp (I3:IV (Prod.snd:X×(Fin m→X)→_))
  have hl (ρ:Pr X):dr (m+1) ρ=(ρ.prod (dr m ρ)).e9 e e.measurable.aemeasurable:=by
   apply Subtype.ext
   exact((measurePreserving_piFinSuccAbove (fun _:Fin (m+1)=>(ρ:Me X)) 0).symm).map_eq.symm
  have hc:=(ProbabilityMeasure.b1 he).comp
   (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk ih))
  rw[show dr (X:=X) (m+1)=_ from funext hl]
  exact hc
end ao
namespace ao
open Classical Filter Finset MeasureTheory
open scoped Topology
lemma jS{X:Type*}[Ma X][MeasurableSingletonClass X]
  (P:Fg af)(hp:P.Nonempty)(aF:af≃ₗ[ℝ] af)(i:Fin 8)(m:ℕ)
  (g:af→X)(R:Set (X×X))
  (h:∀a∈P,∀b∈P,a4 aF i a b→(g a,g b)∈R):
  ct P m (fun v=>(c2 aF i v:ℝ))≤
   ∫v,(bf R v:ℝ)∂(dr m (ak P hp g):Me (Fin m→X)):=by
 change _≤∫v,(bf R v:ℝ)∂(Measure.pi (fun _:Fin m=>(ak P hp g:Me X)))
 rw[←iU]
 apply div_le_div_of_nonneg_right _ (by positivity)
 apply AC
 intro v _
 apply Nat.cast_le.mpr
 obtain⟨T,he,hT⟩:=l6 aF i (fun j=>(v j:af))
 rw[←he]
 exact Finset.le_sup (f:=card) (rq.mpr ⟨mem_powerset.mpr (subset_univ _),
  fun j hj k hk=>h _ (v j).2 _ (v k).2 (hT j hj k hk)⟩)
lemma jT{X:Type*}[MetricSpace X][Se X]
  [Ma X][BorelSpace X]:
  ∃δ:ℝ,0<δ∧∀(P:ℕ→Fg af) (s:ℕ→ℕ) (hp:∀n,(P n).Nonempty),
   (∀n,ai (P n))→
   (∀n,∀a∈P n,∀b∈P n,a≠b→
     ((P n).filter (fun c=>Collinear ℝ ({a,b,c}:Set af))).card≤ s n)→
   Te (fun n=>(P n).card) AB AB→
   Te (fun n=>ah (P n)/((P n).card:ℝ)^2) AB (𝓝 0)→
   Te (fun n=>(s n:ℝ)/(P n).card) AB (𝓝 0)→
   ∀(aF:af≃ₗ[ℝ] af) (R:Fin 8→Set (X×X)) (g:ℕ→Fin 8→af→X)
    (ρ:Fin 8→Pr X),(∀i,IsClosed (R i))→
   (∀n i,∀a∈P n,∀b∈P n,a4 aF i a b→
     (g n i a,g n i b)∈R i)→
   (∀i,Te (fun n=>ak (P n) (hp n) (g n i)) AB (𝓝 (ρ i)))→
   ∃i:Fin 8,∃ᶠ m in AB,δ*m≤
    ∫v,(bf (R i) v:ℝ)∂(dr m (ρ i):Me (Fin m→X)):=by
 obtain⟨δ,qt,H⟩:=jR
 refine⟨δ,qt,?_⟩
 intro P s hp hP hs hn he hl aF R g ρ hR hg hw
 obtain⟨i,hi⟩:=H P s hP hs hn he hl aF
 refine⟨i,(hi.and_eventually (eventually_ge_atTop 1)).mono ?_⟩
 rintro m ⟨hm,uR⟩
 apply iV (hR i) ((mY m).continuousAt.tendsto.comp (hw i))
 apply hm.mono
 intro n h
 exact((le_div_iff₀ (show(0:ℝ)< m by exact_mod_cast(show 0< m by omega))).mp h).trans
  (jS _ (hp n) aF i m (g n i) (R i) (hg n i))
end ao
namespace ao
open Classical Filter Finset MeasureTheory Set
open scoped Topology
abbrev ag:=(↥(Set.Icc (0:ℝ) 1))×(↥(Set.Icc (0:ℝ) 1))
def b7:Set (ag×ag):={z | z.1≤z.2∨z.2≤z.1}
lemma e7:IsClosed b7:=
 (isClosed_le IZ I3).union (isClosed_le I3 IZ)
def bj(P:Fg af)(aF:af≃ₗ[ℝ] af)(i:Fin 8):=
 I0 (fun x=>(bw aF i x).1) P∧I0 (fun x=>(bw aF i x).2) P
lemma jo(P:Fg af)(aF:af≃ₗ[ℝ] af)(i:Fin 8)
  (h:∀n∈({(aj i).1,(aj i).2}:Fg _),
    I0 (fun x=>ch n (aF x)) P):bj P aF i:=by
 refine⟨h _ (by simp),?_⟩
 intro x hx y hy he
 apply h _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hx hy
 exact neg_injective he
def dX(P:Fg af)(aF:af≃ₗ[ℝ] af)(i:Fin 8)
  (h:bj P aF i)(x:af):ag:=
 (⟨dG _ _ h.1 x,j5 _ _ _ _⟩,⟨dG _ _ h.2 x,j5 _ _ _ _⟩)
lemma hO{P:Fg af}{aF:af≃ₗ[ℝ] af}{i:Fin 8}
  (h:bj P aF i){x y:af}(hx:x∈P)(hy:y∈P):
  (dX P aF i h x,dX P aF i h y)∈b7↔a4 aF i x y:=by
 change(_∧_)∨(_∧_)↔(_∧_)∨(_∧_)
 exact or_congr (and_congr (dB _ _ h.1 hx hy) (dB _ _ h.2 hx hy))
  (and_congr (dB _ _ h.1 hy hx) (dB _ _ h.2 hy hx))
lemma b8{A X Y:Type*}[Ma X][Ma Y]
  (P:Fg A)(hp:P.Nonempty)(g:A→X){f:X→Y}(hf:Measurable f):
  (ak P hp g).e9 f hf.aemeasurable=ak P hp (fun a=>f (g a)):=by
 apply Subtype.ext
 change Measure.map f (ak P hp g:Me X)=(ak P hp (fun a=>f (g a)):Me Y)
 apply Measure.ext
 intro B hB
 rw[Measure.map_apply hf hB,bE _ _ _ _ (hf hB),bE _ _ _ _ hB]
 rfl
lemma mZ(P:ℕ→Fg af)(s:ℕ→ℕ)(hp:∀n,(P n).Nonempty)
  (hP:∀n,ai (P n))
  (hs:∀n,∀a∈P n,∀b∈P n,a≠b→
    ((P n).filter (fun c=>Collinear ℝ ({a,b,c}:Set af))).card≤ s n)
  (hn:Te (fun n=>(P n).card) AB AB)
  (he:Te (fun n=>ah (P n)/((P n).card:ℝ)^2) AB (𝓝 0))
  (hl:Te (fun n=>(s n:ℝ)/(P n).card) AB (𝓝 0))
  (aF:af≃ₗ[ℝ] af)(cJ:∀k i,bj (P k) aF i):
  ∃(φ:ℕ→ℕ) (i:Fin 8) (ρ:Pr ag) (δ:ℝ),
   StrictMono φ∧0<δ∧
   Te (fun k=>ak (P (φ k)) (hp (φ k)) (dX _ aF i (cJ (φ k) i))) AB (𝓝 ρ)∧
   ρ.e9 (fun z=>(z.1:ℝ)) (measurable_subtype_coe.comp IY).aemeasurable=cX∧ρ.e9 (fun z=>(z.2:ℝ)) (measurable_subtype_coe.comp I1).aemeasurable=cX∧
   ∃ᶠ m in AB,δ*m≤∫v,(bf b7 v:ℝ)∂(dr m ρ:Me (Fin m→ag)):=by
 let g k i:=dX (P k) aF i (cJ k i)
 let r2 k i:=ak (P k) (hp k) (g k i)
 obtain⟨r,φ,gl,H⟩:=CompactSpace.tendsto_subseq r2
 have hw (i:Fin 8):Te (fun k=>r2 (φ k) i) AB (𝓝 (r i)):=
  (continuous_apply i).continuousAt.tendsto.comp H
 obtain⟨δ,qt,h⟩:=jT (X:=ag)
 obtain⟨i,hi⟩:=h (P∘φ) (s∘φ) (fun k=>hp (φ k)) (fun k=>hP (φ k)) (fun k=>hs (φ k))
  (hn.comp gl.tendsto_atTop) (he.comp gl.tendsto_atTop) (hl.comp gl.tendsto_atTop)
  aF (fun _=>b7) (fun k=>g (φ k)) r (fun _=>e7)
  (fun k i _ hx _ hy=>(hO (cJ (φ k) i) hx hy).mpr) hw
 refine⟨φ,i,r i,δ,gl,qt,hw i,?_,?_,hi⟩
 ·have hm:IV (fun z:ag=>(z.1:ℝ)):=continuous_subtype_val.comp IZ
  have HA:=(ProbabilityMeasure.b1 hm).continuousAt.tendsto.comp (hw i)
  have HB:=(kJ P hp (fun _ x=>(bw aF i x).1) (fun k=>(cJ k i).1) hn).comp gl.tendsto_atTop
  apply tendsto_nhds_unique HA
  exact HB.congr fun k=>(b8 (P (φ k)) _ _ hm.measurable).symm
 ·have hm:IV (fun z:ag=>(z.2:ℝ)):=continuous_subtype_val.comp I3
  have HA:=(ProbabilityMeasure.b1 hm).continuousAt.tendsto.comp (hw i)
  have HB:=(kJ P hp (fun _ x=>(bw aF i x).2) (fun k=>(cJ k i).2) hn).comp gl.tendsto_atTop
  apply tendsto_nhds_unique HA
  exact HB.congr fun k=>(b8 (P (φ k)) _ _ hm.measurable).symm
lemma iW(P:ℕ→Fg af)(s:ℕ→ℕ)(hp:∀n,(P n).Nonempty)
  (hP:∀n,ai (P n))
  (hs:∀n,∀a∈P n,∀b∈P n,a≠b→
    ((P n).filter (fun c=>Collinear ℝ ({a,b,c}:Set af))).card≤ s n)
  (hn:Te (fun n=>(P n).card) AB AB)
  (he:Te (fun n=>ah (P n)/((P n).card:ℝ)^2) AB (𝓝 0))
  (hl:Te (fun n=>(s n:ℝ)/(P n).card) AB (𝓝 0)):
  ∃(φ:ℕ→ℕ) (e:af≃ₗᵢ[ℝ] af) (i:Fin 8) (tA:Pr aD)
   (ρ:Pr ag) (δ:ℝ) (hg:∀k,bj (P k) e.toLinearEquiv i),
   StrictMono φ∧0<δ∧
   Te (fun k=>cT (P (φ k)) (hp (φ k))) AB (𝓝 tA)∧
   (∀v∈({(aj i).1,(aj i).2}:Fg _),
      ((tA:Me aD).map Subtype.val) (de e.toLinearEquiv v)=0)∧
   Te (fun k=>ak (P (φ k)) (hp (φ k)) (dX _ e.toLinearEquiv i (hg (φ k)))) AB (𝓝 ρ)∧
   ρ.e9 (fun z=>(z.1:ℝ)) (measurable_subtype_coe.comp IY).aemeasurable=cX∧ρ.e9 (fun z=>(z.2:ℝ)) (measurable_subtype_coe.comp I1).aemeasurable=cX∧
   ∃ᶠ m in AB,δ*m≤∫v,(bf b7 v:ℝ)∂(dr m ρ:Me (Fin m→ag)):=by
 obtain⟨tA,ψ,uK,hd⟩:=kx P hp
 obtain⟨e,hE⟩:=oW P ((tA:Me aD).map Subtype.val)
 have hg (k:ℕ) (i:Fin 8):bj (P k) e.toLinearEquiv i:=
  jo _ _ _ (fun v hv=>(hE i v hv).2 k)
 obtain⟨φ,i,ρ,δ,gl,qt,hr,hx,hy,fa⟩:=mZ (P∘ψ) (s∘ψ)
  (fun k=>hp (ψ k)) (fun k=>hP (ψ k)) (fun k=>hs (ψ k)) (hn.comp uK.tendsto_atTop)
  (he.comp uK.tendsto_atTop) (hl.comp uK.tendsto_atTop) e.toLinearEquiv (fun k i=>hg (ψ k) i)
 exact⟨ψ∘φ,e,i,tA,ρ,δ,fun k=>hg k i,uK.comp gl,qt,hd.comp gl.tendsto_atTop,
  fun v hv=>(hE i v hv).1,hr,hx,hy,fa⟩
end ao
namespace ao
open Classical Filter Finset MeasureTheory Set
open scoped ENNReal Topology
lemma nI{A X:Type*}[MetricSpace X][Se X]
  [Ma X][BorelSpace X](P:Fg A)(hp:P.Nonempty)(g:A→X):
  (ak P hp g).prod (ak P hp g)=
  ak (P×ˢ P) (hp.product hp) (fun z=>(g z.1,g z.2)):=by
 apply ProbabilityMeasure.toMeasure_injective
 apply ext_of_forall_integral_eq_of_IsFiniteMeasure
 intro f
 change(∫z,f z∂(ak P hp g:Me X).prod (ak P hp g:Me X))=_
 rw[dW,aZ,sum_product,card_product,Nat.cast_mul,pow_two]
lemma td{X:Type*}[MetricSpace X][CompleteSpace X][Se X]
  [Ma X][BorelSpace X]{p:ℕ→Pr X}{q:Pr X}
  (h:Te p AB (𝓝 q)):IsTightMeasureSet (Set.range fun n=>(p n:Me X)):=by
 have H:=isTightMeasureSet_of_isCompact_closure (S:=insert q (Set.range p))
  (by rw[h.isCompact_insert_range.isClosed.closure_eq];exact h.isCompact_insert_range)
 apply H.subset
 rintro _ ⟨n,rfl⟩
 exact⟨p n,Or.inr ⟨n,rfl⟩,rfl⟩
def eW{X:Type*}[Ma X](Q:Fg af)(hq:Q.Nonempty)(g:af→X):
  Pr ((X×X)×aD):=
 ak (Q×ˢ Q) (hq.product hq) (fun z=>((g z.1,g z.2),ei z.1 z.2))
lemma m0{X:Type*}[MetricSpace X][Se X][Ma X][BorelSpace X](Q:Fg af)(hq:Q.Nonempty)(g:af→X):
  (eW Q hq g).e9 Prod.fst IY.aemeasurable=(ak Q hq g).prod (ak Q hq g):=
 (b8 _ _ _ IY).trans (nI Q hq g).symm
lemma m1{X:Type*}[Ma X](Q:Fg af)(hq:Q.Nonempty)(g:af→X):
  (eW Q hq g).e9 Prod.snd I1.aemeasurable=cT Q hq:=b8 _ _ _ I1
lemma gO{X:Type*}[MetricSpace X][CompleteSpace X][Se X]
  [Ma X][BorelSpace X](Q:ℕ→Fg af)(hq:∀n,(Q n).Nonempty)(g:ℕ→af→X)
  {μ:Pr X}(hw:Te (fun n=>ak (Q n) (hq n) (g n)) AB (𝓝 μ)):
  ∃(κ:Pr ((X×X)×aD)) (φ:ℕ→ℕ),StrictMono φ∧
   Te (fun n=>eW (Q (φ n)) (hq (φ n)) (g (φ n))) AB (𝓝 κ)∧
   κ.e9 Prod.fst IY.aemeasurable=μ.prod μ:=by
 let c n:=eW (Q n) (hq n) (g n)
 have hf:Te (fun n=>(c n).e9 Prod.fst IY.aemeasurable) AB (𝓝 (μ.prod μ)):=by
  simp only[c,m0]
  exact ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hw.prodMk_nhds hw)
 have h1:=td hf
 let:CompactSpace aD:=isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
 have hS:IsTightMeasureSet {((p:Pr ((X×X)×aD)):Me ((X×X)×aD)) | p∈Set.range c}:=by
  apply IsTightMeasureSet.prodMk
  ·apply h1.subset
   rintro _ ⟨_,⟨_,⟨n,rfl⟩,rfl⟩,rfl⟩
   exact⟨n,rfl⟩
  ·apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
   intro ε _
   exact⟨univ,isCompact_univ,fun p _=>by simp⟩
 obtain⟨κ,_,φ,gl,H⟩:=(isCompact_closure_of_isTightMeasureSet hS).tendsto_subseq
  (fun n=>subset_closure (Set.mem_range_self n))
 refine⟨κ,φ,gl,H,?_⟩
 exact tendsto_nhds_unique ((ProbabilityMeasure.b1 IZ).continuousAt.tendsto.comp H)
  (hf.comp gl.tendsto_atTop)
end ao
namespace ao
open Classical Filter MeasureTheory Set
def h6:Fin 8→ℝ:= ![-2,-1/2,1/2,2,-2,-1/2,1/2,2]
lemma vQ{x y:ℝ}(h:(-y≤x∧x≤y)∨(y≤x∧x≤-y)): |x| ≤ |y| :=by
 rcases h with H | H
 ·exact(abs_le.mpr H).trans (le_abs_self y)
 ·exact(abs_le.mpr ⟨by linarith[H.1],H.2⟩).trans (neg_le_abs y)
lemma o3(i:Fin 8)(p q:af)(h:a4 (LinearEquiv.refl ℝ af) i p q):
  2*|(p 1-q 1)-h6 i*(p 0-q 0)| ≤ |(p 0-q 0)+h6 i*(p 1-q 1)| :=by
 have A1 (x:ℝ):2*|x| = |2*x| :=by rw[abs_mul];norm_num
 rcases h with h | h
 all_goals
  rcases h with⟨a6,bt⟩
  fin_cases i<;>norm_num[bw,h6,ch,aj]at a6 bt⊢<;>
   rw[A1]<;>
   apply vQ<;>first | exact Or.inl ⟨by linarith,by linarith⟩ | exact Or.inr ⟨by linarith,by linarith⟩
def bR(e:af≃ₗᵢ[ℝ] af)(i:Fin 8):af≃ₗᵢ[ℝ] af:=e.trans (nE (h6 i))
lemma jq(e:af≃ₗᵢ[ℝ] af)(i:Fin 8){p q:af}
  (h:a4 e.toLinearEquiv i p q):
  2*|bR e i p 1-bR e i q 1| ≤ |bR e i p 0-bR e i q 0| :=by
 have H:=o3 i (e p) (e q) h
 let t:=h6 i
 have ht:0<Real.sqrt (1+t^2):=Real.sqrt_pos.mpr (by positivity)
 change 2*|(nE t (e p)) 1-(nE t (e q)) 1| ≤ |(nE t (e p)) 0-(nE t (e q)) 0|
 simp only[nW,nX,←sub_div,abs_div,abs_of_pos ht,←mul_div_assoc,
  div_le_div_iff_of_pos_right ht]
 convert H using 2<;>congr 1<;>dsimp[t]<;>ring
lemma fT (e:af≃ₗᵢ[ℝ] af)(i:Fin 8):
  IsClosed {q:af×af | a4 e.toLinearEquiv i q.1 q.2}:=by
 have pr (v:ℝ×ℝ):IV (fun x:af=>ch v (e x)):=
  (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp e.continuous)).add
    (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).comp e.continuous))
 have hr:IV (bw e.toLinearEquiv i):=(pr _).prodMk (pr _).neg
 exact(isClosed_le (hr.comp IZ) (hr.comp I3)).union
  (isClosed_le (hr.comp I3) (hr.comp IZ))
lemma m2(μ:Me af)[I4 μ](e:af≃ₗᵢ[ℝ] af)(i:Fin 8)
  (h:∀ᵐ q∂μ.prod μ,a4 e.toLinearEquiv i q.1 q.2):
  ∀x∈μ.support,∀y∈μ.support,a4 e.toLinearEquiv i x y:=by
 intro x hx y hy
 change(x,y)∈{q:af×af | a4 e.toLinearEquiv i q.1 q.2}
 apply(μ.prod μ).support_subset_of_isClosed (fT e i) h
 apply(Measure.mem_support_iff_forall _).mpr
 intro s hs
 obtain⟨U,V,hU,zB,hV,zC,dh⟩:=mem_nhds_prod_iff'.mp hs
 have a:=(Measure.mem_support_iff_forall _).mp hx U (hU.mem_nhds zB)
 have b:=(Measure.mem_support_iff_forall _).mp hy V (hV.mem_nhds zC)
 apply lt_of_lt_of_le _ (measure_mono dh)
 rw[Measure.prod_prod]
 exact pos_iff_ne_zero.mpr (mul_ne_zero a.ne' b.ne')
lemma lD{μ:Me af}[I4 μ](e:af≃ₗᵢ[ℝ] af)
  (i:Fin 8)(h:∀ᵐ q∂μ.prod μ,a4 e.toLinearEquiv i q.1 q.2){H:Set af}
  (hH:H⊆μ.support):bk ((bR e i).toIsometryEquiv '' H):=by
 rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
 have hs:=jq e i (m2 μ e i h x (hH hx) y (hH hy))
 change |bR e i x 1-bR e i y 1| ≤ |bR e i x 0-bR e i y 0|
 linarith[abs_nonneg (bR e i x 1-bR e i y 1)]
lemma lE{σ ν:Me af}[I4 σ][I4 ν]
  (D3:σ≤ν)(e:af≃ₗᵢ[ℝ] af)(i:Fin 8)
  (h:∀ᵐ q∂σ.prod σ,a4 e.toLinearEquiv i q.1 q.2)
  (hd:0<σ {x | ν {x}=0}):∃H:Set af,IsCompact H∧0<ν H∧
    (∀x∈H,ν {x}=0)∧bk ((bR e i).toIsometryEquiv '' H):=by
 let A:={x:af | ν {x}=0}
 have hA:Ms A:=by
  have H:=Measure.countable_meas_level_set_pos (μ:=ν) (g:=id) measurable_id
  have Eq:A={x:af | 0<ν {u | id u=x}}ᶜ:=by ext x;simp[A]
  rw[Eq]
  exact H.measurableSet.compl
 have gr:0<σ (σ.support∩A):=by
  exact hd.trans_eq (σ.measure_inter_eq_of_ae (t:=σ.support) (s:=A) σ.support_mem_ae).symm
 obtain⟨H,hH,hK,hm⟩:=(Measure.isClosed_support.measurableSet.inter hA).exists_lt_isCompact gr
 exact⟨H,hK,hm.trans_le (D3 H),fun x hx=>(hH hx).2,
  lD e i h (fun x hx=>(hH hx).1)⟩
end ao
section
open Classical Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology
def cA:ℕ:=10^48
def eX:ℝ:=1-(1/(10:ℝ)^16)^3
lemma h7:0<eX∧eX<1:=by norm_num[eX]
def aR(o:af)(d:ℝ)(x:af):=d⁻¹•(x-o)
lemma js (o:af){d:ℝ}(hd:0<d)(x y:af):
  Do (aR o d x) (aR o d y)=Do x y/d:=by
 simp[aR,dist_eq_norm,←smul_sub,sub_sub_sub_cancel_right,norm_smul,
  Real.norm_eq_abs,abs_of_pos hd,div_eq_inv_mul]
lemma fK(o:af){d:ℝ}(hd:0<d)(x y:af):
  Do (aR o d x) y=Do x (d•y+o)/d:=by
 have h:aR o d (d•y+o)=y:=by simp[aR,smul_smul,hd.ne']
 simpa only[h]using js o hd x (d•y+o)
lemma o4(P:Fg af)(hn:2≤P.card):
  ∃(o:af) (d:ℝ),0<d∧
   ((P.filter (fun x=>d<Do x o)).card:ℝ)/P.card≤(1/(10:ℝ)^16)^3∧
   ∀z:af,((P.filter (fun x=>Do (aR o d x) z<1/2)).card:ℝ)/P.card≤eX:=by
 let n:=P.card
 let k:=n-n/cA
 have In:2≤k:=by dsimp[k,n,cA];omega
 have Io:k≤P.card:=Nat.sub_le ..
 obtain⟨o,d,hd,hk,mv⟩:=lg P k In Io
 have D1:0<(P.card:ℝ):=Nat.cast_pos.mpr (by omega)
 have D4:n/cA*cA≤n:=Nat.div_mul_le_self ..
 have zJ:n<(n/cA+1)*cA:=by simpa only[Nat.mul_comm cA]using Nat.lt_mul_div_succ n (show 0<cA by norm_num[cA])
 refine⟨o,d,hd,?_,?_⟩
 ·have dU:(gH P o d).card+(P.filter (fun x=>d<Do x o)).card=n:=by
   simpa[gH,not_le,n]using P.card_filter_add_card_filter_not (fun x=>Do x o≤d)
  have hb:(P.filter (fun x=>d<Do x o)).card*cA≤P.card:=by
   apply le_trans _ D4;apply Nat.mul_le_mul_right;dsimp[k]at hk;omega
  apply(div_le_iff₀ D1).mpr
  have qY:(((P.filter (fun x=>d<Do x o)).card):ℝ)*(cA:ℝ)≤P.card:=by exact_mod_cast hb
  norm_num[cA]at qY⊢
  linarith
 ·intro z
  let Q:=P.filter (fun x=>Do (aR o d x) z<1/2)
  have hs:Q⊆gH P (d•z+o) (d/2):=by
   intro x hx
   obtain⟨D0,Ip⟩:=rq.mp hx
   rw[fK o hd,div_lt_iff₀ hd]at Ip
   exact rq.mpr ⟨D0,by linarith⟩
  have hq:Q.card<k:=by
   by_contra! hu
   linarith[mv _ _ (hu.trans (CO hs))]
  have tJ:Q.card*cA+n≤n*cA:=by
   have h':Q.card+(n/cA+1)≤n:=by dsimp[k]at hq;omega
   have Iq:=Nat.mul_le_mul_right cA h'
   rw[Nat.add_mul]at Iq
   omega
  apply(div_le_iff₀ D1).mpr
  have qY:(Q.card:ℝ)*(cA:ℝ)+P.card≤(P.card:ℝ)*(cA:ℝ):=by exact_mod_cast tJ
  change(Q.card:ℝ)≤eX*P.card
  norm_num[cA,eX]at qY⊢
  linarith
end
namespace ao
open Classical Filter Finset MeasureTheory Set
open scoped Topology
abbrev ar:=af×ag
def aU(j:Fin 2)(s:ag):ℝ:= ![(s.1:ℝ),(s.2:ℝ)] j
def bD(aF:af≃ₗ[ℝ] af)(i:Fin 8)(j:Fin 2)(x:af):ℝ:=
 ![(bw aF i x).1,(bw aF i x).2] j
lemma bZ(j:Fin 2):IV (aU j):=by
 fin_cases j
 ·exact continuous_subtype_val.comp IZ
 ·exact continuous_subtype_val.comp I3
lemma h9(e:af≃ₗᵢ[ℝ] af)(i:Fin 8)(j:Fin 2):
  IV (bD e.toLinearEquiv i j):=by
 have proj (n:ℝ×ℝ):IV (fun x:af=>ch n (e x)):=
  (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp e.continuous)).add
    (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).comp e.continuous))
 fin_cases j
 ·exact proj _
 ·exact(proj _).neg
lemma iH(aF:af≃ₗ[ℝ] af)(i:Fin 8)(j:Fin 2)(o x:af)(d:ℝ):
  bD aF i j (aR o d x)=d⁻¹*(bD aF i j x-bD aF i j o):=by
 fin_cases j<;>simp[bD,bw,ch,aR]<;>ring
lemma lF{P:Fg af}{aF:af≃ₗ[ℝ] af}{i:Fin 8}
  (hg:bj P aF i)(j:Fin 2){x y:af}(hx:x∈P)(hy:y∈P):
  aU j (dX P aF i hg x)≤aU j (dX P aF i hg y)↔
   bD aF i j x≤bD aF i j y:=by
 fin_cases j
 ·exact dB _ _ hg.1 hx hy
 ·exact dB _ _ hg.2 hx hy
def cx(e:af≃ₗᵢ[ℝ] af)(i:Fin 8):Set (ar×ar):={w | ∀j:Fin 2,
 let v:=bD e.toLinearEquiv i j
 let u:=aU j
 (v w.1.1≤v w.2.1∧u w.1.2≤u w.2.2)∨(v w.2.1≤v w.1.1∧u w.2.2≤u w.1.2)}
lemma gg(e:af≃ₗᵢ[ℝ] af)(i:Fin 8):IsClosed (cx e i):=by
 rw[show cx e i=⋂j:Fin 2,{w:ar×ar |
  (bD e.toLinearEquiv i j w.1.1≤bD e.toLinearEquiv i j w.2.1∧aU j w.1.2≤aU j w.2.2)∨
  (bD e.toLinearEquiv i j w.2.1≤bD e.toLinearEquiv i j w.1.1∧aU j w.2.2≤aU j w.1.2)} by ext w;simp[cx]]
 apply isClosed_iInter
 intro j
 have v:=h9 e i j
 have u:=bZ j
 have vl:IV (fun w:ar×ar=>bD e.toLinearEquiv i j w.1.1):=v.comp (IZ.comp IZ)
 have vr:IV (fun w:ar×ar=>bD e.toLinearEquiv i j w.2.1):=v.comp (IZ.comp I3)
 have ul:IV (fun w:ar×ar=>aU j w.1.2):=u.comp (I3.comp IZ)
 have ur:IV (fun w:ar×ar=>aU j w.2.2):=u.comp (I3.comp I3)
 exact((isClosed_le vl vr).inter (isClosed_le ul ur)).union ((isClosed_le vr vl).inter (isClosed_le ur ul))
def dY(P:Fg af)(e:af≃ₗᵢ[ℝ] af)(i:Fin 8)
  (hg:bj P e.toLinearEquiv i)(o:af)(d:ℝ)(x:af):ar:=
 (aR o d x,dX P e.toLinearEquiv i hg x)
lemma iI(P Q:ℕ→Fg af)(hq:∀n,(Q n).Nonempty)(hs:∀n,Q n⊆P n)
  (e:af≃ₗᵢ[ℝ] af)(i:Fin 8)(hg:∀n,bj (P n) e.toLinearEquiv i)
  (o:ℕ→af)(d:ℕ→ℝ)(hd:∀n,0<d n){μ:Pr ar}
  (hw:Te (fun n=>ak (Q n) (hq n) (dY (P n) e i (hg n) (o n) (d n))) AB (𝓝 μ)):
  cx e i∈ae ((μ:Me ar).prod (μ:Me ar)):=by
 let g n:=dY (P n) e i (hg n) (o n) (d n)
 let q n:=ak (Q n) (hq n) (g n)
 have hp:Te (fun n=>(q n).prod (q n)) AB (𝓝 (μ.prod μ)):=
  ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hw.prodMk_nhds hw)
 have h0 (n:ℕ):((q n).prod (q n):Me (ar×ar)) (cx e i)ᶜ=0:=by
  change∀ᵐ w∂(q n:Me ar).prod (q n:Me ar),w∈cx e i
  apply(Measure.ae_prod_iff_ae_ae (gg e i).measurableSet).mpr
  apply dF
  intro x hx
  apply dF
  intro y hy j
  let v:=bD e.toLinearEquiv i j
  have H (a b:af) (ha:a∈Q n) (hb:b∈Q n) (hv:v a≤v b):
    v (g n a).1≤v (g n b).1∧aU j (g n a).2≤aU j (g n b).2:=by
   refine⟨?_,(lF (hg n) j (hs n ha) (hs n hb)).mpr hv⟩
   change bD _ _ _ (aR _ _ a)≤bD _ _ _ (aR _ _ b)
   rw[iH,iH]
   exact AE (sub_le_sub_right hv _) (inv_nonneg.mpr (hd n).le)
  exact(le_total (v x) (v y)).imp (H x y hx hy) (H y x hy hx)
 have H:=Mu hp (gg e i).isOpen_compl
 change((μ:Me ar).prod (μ:Me ar)) (cx e i)ᶜ≤
  AB.liminf (fun n=>((q n).prod (q n):Me (ar×ar)) (cx e i)ᶜ)at H
 change((μ:Me ar).prod (μ:Me ar)) (cx e i)ᶜ=0
 simp only[h0,liminf_const,nonpos_iff_eq_zero]at H
 exact H
end ao
namespace ao
open Classical Filter MeasureTheory Set
open scoped ENNReal
lemma m3{Ω:Type*}[Ma Ω](μ:Me Ω)[I4 μ]
  {U:Ω→ℝ}(hm:Measurable U){a p:ℝ}(h:μ.map U=av a p):
  ∀ᵐ q∂μ.prod μ,U q.1≠U q.2:=by
 apply(Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun (hm.comp IY) (hm.comp I1)).compl)).mpr
 exact ae_of_all _ fun x=>by
  apply ae_iff.mpr
  have ht:μ (U ⁻¹' {U x})=0:=by
   rw[←Measure.map_apply hm (measurableSet_singleton _),h,av,Measure.smul_apply]
   simp
  convert ht using 2
  ext y
  simp[eq_comm]
lemma os{e:af≃ₗᵢ[ℝ] af}{i:Fin 8}{q:ar×ar}
  (H:q∈cx e i)(h:(q.1.2,q.2.2)∈b7)
  (bO:∀j,aU j q.1.2≠aU j q.2.2):a4 e.toLinearEquiv i q.1.1 q.2.1:=by
 have jM (j:Fin 2):
   (aU j q.1.2≤aU j q.2.2→bD e.toLinearEquiv i j q.1.1≤bD e.toLinearEquiv i j q.2.1)∧
   (aU j q.2.2≤aU j q.1.2→bD e.toLinearEquiv i j q.2.1≤bD e.toLinearEquiv i j q.1.1):=by
  rcases H j with h | h
  ·exact⟨fun _=>h.1,fun t=>((bO j) (le_antisymm h.2 t)).elim⟩
  ·exact⟨fun t=>((bO j) (le_antisymm t h.2)).elim,fun _=>h.1⟩
 rcases h with h | h
 ·exact Or.inl ⟨(jM 0).1 h.1,(jM 1).1 h.2⟩
 ·exact Or.inr ⟨(jM 0).2 h.1,(jM 1).2 h.2⟩
def bd(μ:Me ar)(C:Set ag):Me af:=
 (μ.restrict (Prod.snd ⁻¹' C)).map Prod.fst
lemma l9(μ:Me ar)[I4 μ](C:Set ag)
  (hC:Ms C)(fa:∀x∈C,∀y∈C,(x,y)∈b7)
  (e:af≃ₗᵢ[ℝ] af)(i:Fin 8)(pq:cx e i∈ae (μ.prod μ))
  {a:Fin 2→ℝ}{p:ℝ}(te:∀j,μ.map (fun z=>aU j z.2)=av (a j) p)
  (hd:0<bd μ C {x | (μ.map Prod.fst) {x}=0}):
  ∃H:Set af,IsCompact H∧0<(μ.map Prod.fst) H∧(∀x∈H,(μ.map Prod.fst) {x}=0)∧
   bk ((bR e i).toIsometryEquiv '' H):=by
 let E:Set ar:=Prod.snd ⁻¹' C
 have hE:Ms E:=I1 hC
 have hS:∀ᵐ q∂μ.prod μ,∀j,aU j q.1.2≠aU j q.2.2:=
  Filter.eventually_all.mpr fun j=>m3 μ ((bZ j).measurable.comp I1) (te j)
 let:I4 (bd μ C):=by
  unfold bd
  infer_instance
 apply lE (σ:=bd μ C) (ν:=μ.map Prod.fst)
  (Measure.map_mono Measure.restrict_le_self IY) e i _ hd
 unfold bd
 rw[Measure.map_prod_map _ _ IY IY,Measure.prod_restrict]
 apply(ae_map_iff (IY.prodMap IY).aemeasurable (fT e i).measurableSet).mpr
 have hh:∀ᵐ q∂μ.prod μ,q∈cx e i:=pq
 filter_upwards [ae_restrict_mem (hE.prod hE),hh.filter_mono ae_restrict_le,hS.filter_mono ae_restrict_le]with q hq vR yx
 exact os vR (fa _ hq.1 _ hq.2) yx
end ao
namespace ao
open Classical Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology
lemma pJ{Y A:Type*}[Ma Y](S:Fg A)(hs:S.Nonempty)
  (g:A→Y){q:Y→Prop}(hq:Ms {v | q v})(h:∀a∈S,q (g a)):
  ∀ᵐ v∂(ak S hs g:Me Y),q v:=by
 change∀ᵐ v∂((S.card:ℝ≥0∞)⁻¹•∑a∈S,Measure.dirac (g a)),q v
 apply Measure.ae_smul_measure
 rw[ae_finsetSum_measure_iff]
 exact fun a ha=>(ae_dirac_iff hq).mpr (h a ha)
lemma pK(P Q:ℕ→Fg af)(hp:∀n,(P n).Nonempty)
  (hq:∀n,(Q n).Nonempty)(hs:∀n,Q n⊆P n){w:ℝ≥0}(hw:0<w)
  (hc:Te (fun n=>((Q n).card:ℝ≥0)/(P n).card) AB (𝓝 w))
  (e:af≃ₗᵢ[ℝ] af)(i:Fin 8)(hg:∀n,bj (P n) e.toLinearEquiv i)
  (tA:Pr aD)(qc:Te (fun n=>cT (P n) (hp n)) AB (𝓝 tA))
  (q4:∀v∈({(aj i).1,(aj i).2}:Fg _),
    ((tA:Me aD).map Subtype.val) (de e.toLinearEquiv v)=0)
  (o:ℕ→af)(d:ℕ→ℝ)(hd:∀n,0<d n){μ:Pr ar}
  (xY:Te (fun n=>ak (Q n) (hq n) (dY (P n) e i (hg n) (o n) (d n))) AB (𝓝 μ)):
  ∀z:af,(μ:Me ar) {x | x.1=z}≠0→∀j:Fin 2,
   {x:ar | x.1=z}=ᵐ[(μ:Me ar)] {x | bD e.toLinearEquiv i j x.1=bD e.toLinearEquiv i j z}:=by
 let g n:=dY (P n) e i (hg n) (o n) (d n)
 obtain⟨κ,φ,gl,H,D5⟩:=gO Q hq g xY
 let η:=κ.e9 Prod.snd I1.aemeasurable
 have D6:Te (fun n=>cT (Q (φ n)) (hq (φ n))) AB (𝓝 η):=by
  have H':=(ProbabilityMeasure.b1 (I3 (X:=ar×ar) (Y:=aD))).continuousAt.tendsto.comp H
  exact H'.congr fun n=>m1 _ _ _
 have ha:=fu (P∘φ) (Q∘φ) (fun n=>hp (φ n)) (fun n=>hq (φ n))
  (fun n=>hs (φ n)) hw (hc.comp gl.tendsto_atTop) D6 (qc.comp gl.tendsto_atTop)
 have hZ:MeasurePreserving Prod.fst (κ:Me ((ar×ar)×aD)) ((μ:Me ar).prod (μ:Me ar)):=
  ⟨IY,AP (fun ν:Pr (ar×ar)=>(ν:Me (ar×ar))) D5⟩
 have hD:MeasurePreserving Prod.snd (κ:Me ((ar×ar)×aD)) (η:Me aD):=⟨I1,rfl⟩
 have rel:∀ᵐ k∂(κ:Me ((ar×ar)×aD)),k.1.1.1-k.1.2.1=Do k.1.1.1 k.1.2.1•(k.2:af):=by
  apply l4 (X:=fun k:(ar×ar)×aD=>k.1.1.1) (Y:=fun k:(ar×ar)×aD=>k.1.2.1)
   (D:=fun k:(ar×ar)×aD=>(k.2:af)) (by fun_prop) (by fun_prop) (by fun_prop) H
  intro n
  apply pJ ((Q (φ n))×ˢ (Q (φ n))) ((hq (φ n)).product (hq (φ n)))
   (fun p=>((g (φ n) p.1,g (φ n) p.2),ei p.1 p.2))
  ·exact(gd (X:=fun k:(ar×ar)×aD=>k.1.1.1)
    (Y:=fun k=>k.1.2.1) (D:=fun k=>(k.2:af)) (by fun_prop) (by fun_prop) (by fun_prop)).measurableSet
  intro p _
  exact kv p.1 p.2 (o (φ n)) (inv_pos.mpr (hd (φ n)))
 intro z hz j
 have FI (v:ℝ×ℝ) (hv:v∈({(aj i).1,(aj i).2}:Fg _)):=
  l5 (μ:Me ar) (κ:Me ((ar×ar)×aD)) hZ hD ha (X:=Prod.fst) IY
   e v (q4 v hv) rel hz
 fin_cases j
 ·exact FI _ (by simp)
 ·simpa[bD,bw]using FI (aj i).2 (by simp)
end ao
section
open Classical Filter Finset ao MeasureTheory Metric Set
open scoped ENNReal Topology
lemma qh{P:ℕ→Fg af}(h:aA P):
  Te (fun n=>2*(10^15*((P n).card:ℝ)^(-(1/9):ℝ)+
    2*(((P n).card:ℝ)+ah (P n))/((P n).card:ℝ)^2)) AB (𝓝 0):=by
 have rJ:Te (fun n=>((P n).card:ℝ)) AB AB:=tendsto_natCast_atTop_atTop.comp h.d9
 have A2:=(tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<1/9)).comp rJ
 have Ir:=tendsto_inv_atTop_zero.comp rJ
 have dU:=(((A2.const_mul (10^15:ℝ)).add ((Ir.add h.d8).const_mul (2:ℝ))).const_mul (2:ℝ))
 simp only[add_zero,mul_zero]at dU
 apply dU.congr'
 filter_upwards [h.d9.eventually_ge_atTop 1]with n hn
 have hp:((P n).card:ℝ)≠0:=(Nat.cast_pos.mpr hn).ne'
 dsimp only[Function.comp_apply]
 field_simp
lemma ia{I X:Type*}[Ma X](P:Fg I)(bO:P.Nonempty)
  (g:I→X){B:Set X}(hm:Ms B):
  (ak P bO g:Me X).real B=((P.filter (fun x=>g x∈B)).card:ℝ)/P.card:=by
 rw[Measure.real,bE _ _ _ _ hm,ENNReal.toReal_div]
 simp
lemma iX{I X:Type*}[MetricSpace X][Ma X][BorelSpace X]
  (P:ℕ→Fg I)(bO:∀n,(P n).Nonempty)(g:ℕ→I→X)
  (h:∀ε:ℝ,0<ε→∃K:Set X,IsCompact K∧∀ᶠ n in AB,
    (ak (P n) (bO n) (g n):Me X).real Kᶜ≤ε):
  IsTightMeasureSet {((m:Pr X):Me X) | m∈range (fun n=>ak (P n) (bO n) (g n))}:=by
 rw[isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
 intro ε rr
 by_cases ht:ε=⊤
 ·exact⟨∅,isCompact_empty,fun _ _=>ht▸le_top⟩
 have gk:0<ε.toReal:=ENNReal.toReal_pos rr.ne' ht
 obtain⟨K,hK,sL⟩:=h ε.toReal gk
 obtain⟨N,hN⟩:=eventually_atTop.mp sL
 let vS:=(Finset.range N).biUnion fun n=>(P n).image (g n)
 let C:=K∪(vS:Set X)
 have cc:IsCompact C:=hK.union vS.finite_toSet.isCompact
 refine⟨C,cc,?_⟩
 rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
 by_cases hn:N≤n
 ·apply(measure_mono (compl_subset_compl.mpr (subset_union_left (t:=(vS:Set X))))).trans
  exact(ENNReal.toReal_le_toReal (I2 _ _) ht).mp (hN n hn)
 ·have all:∀ᵐ x∂(ak (P n) (bO n) (g n):Me X),x∈C:=by
   apply dF;intro x hx
   exact Or.inr (mem_biUnion.mpr ⟨n,mem_range.mpr (lt_of_not_ge hn),mem_image_of_mem _ hx⟩)
  exact(ae_iff.mp all).le.trans (bot_le)
lemma m4{P:ℕ→Fg af}(cn:aA P)
  (bO:∀n,(P n).Nonempty)(o:ℕ→af)(d:ℕ→ℝ)(hd:∀n,0<d n)
  (yP:∀n,(((P n).filter (fun x=>d n<Do x (o n))).card:ℝ)/(P n).card≤(1/(10:ℝ)^16)^3)
  (o5:ℕ→af→ag):
  IsTightMeasureSet {((m:Pr (af×ag)):Me (af×ag)) |
   m∈range (fun n=>ak (P n) (bO n) (fun x=>(aR (o n) (d n) x,o5 n x)))}:=by
 let g n (x:af):=(aR (o n) (d n) x,o5 n x)
 apply iX P bO g
 intro ε rr
 have hp:=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:(0:ℝ)≤1/2) (by norm_num:(1/2:ℝ)<1)
 obtain⟨j,hj⟩:=(hp.eventually_lt_const (show 0<ε/2 by positivity)).exists
 let R:ℝ:=1+2*(j:ℝ)
 let K:=IU (0:af) R×ˢ (univ:Set ag)
 have hK:IsCompact K:=(isCompact_closedBall _ _).prod isCompact_univ
 refine⟨K,hK,?_⟩
 filter_upwards [(qh cn).eventually_lt_const (show 0<ε/2 by positivity)]with n mx
 have H:=mV (P n) (cn.lB n) (o n) (hd n).le (bO n).card_pos (yP n) j
 rw[ia (P n) (bO n) (g n) hK.isClosed.measurableSet.compl]
 have eq x:g n x∈Kᶜ↔R*d n<Do x (o n):=by
  change¬(Do (aR (o n) (d n) x) 0≤R∧o5 n x∈(univ:Set ag))↔_
  simp only[Set.mem_univ,and_true,not_le,fK _ (hd n),smul_zero,zero_add]
  exact lt_div_iff₀ (hd n)
 apply le_trans _ (H.trans (by linarith only[hj,mx]))
 apply div_le_div_of_nonneg_right _ (GE _)
 apply Nat.cast_le.mpr
 apply CO
 intro x hx
 simp only[rq]at hx
 obtain⟨hx,fH⟩:=hx
 exact rq.mpr ⟨hx,(eq x).mp fH⟩
lemma lG{P:ℕ→Fg af}(cn:aA P)
  (d1:∀n,2≤(P n).card)(bO:∀n,(P n).Nonempty)
  (o5:ℕ→af→ag)(ρ:Pr ag)
  (A3:Te (fun n=>ak (P n) (bO n) (o5 n)) AB (𝓝 ρ)):
  ∃(o:ℕ→af) (d:ℕ→ℝ) (φ:ℕ→ℕ) (μ:Pr (af×ag)),
   (∀n,0<d n)∧StrictMono φ∧
   Te (fun k=>ak (P (φ k)) (bO (φ k)) (fun x=>(aR (o (φ k)) (d (φ k)) x,o5 (φ k) x))) AB (𝓝 μ)∧
   μ.e9 Prod.snd I1.aemeasurable=ρ∧∀z:af,(μ.e9 Prod.fst IY.aemeasurable:Me af).real {z}≤eX:=by
 choose o d hd yP wk using fun n=>o4 (P n) (d1 n)
 let A:=af×ag
 let g n (x:af):=(aR (o n) (d n) x,o5 n x)
 let U n:=ak (P n) (bO n) (g n)
 have A4:=m4 cn bO o d hd yP o5
 have w2:IsCompact (closure (range U)):=isCompact_closure_of_isTightMeasureSet A4
 obtain⟨μ,_,φ,gl,hw⟩:=w2.tendsto_subseq (fun n=>subset_closure (mem_range_self n))
 have w3:=(ProbabilityMeasure.b1 (I3 (X:=af) (Y:=ag))).continuousAt.tendsto.comp hw
 have vT:Te (fun k=>ak (P (φ k)) (bO (φ k)) (o5 (φ k))) AB (𝓝 (μ.e9 Prod.snd I1.aemeasurable)):=by
  apply w3.congr
  intro k
  exact b8 (P (φ k)) (bO (φ k)) (g (φ k)) I1
 refine⟨o,d,φ,μ,hd,gl,hw,tendsto_nhds_unique vT (A3.comp gl.tendsto_atTop),?_⟩
 intro z
 let B:Set A:=Prod.fst ⁻¹' ball z (1/2)
 have hB:IsOpen B:=isOpen_ball.preimage IZ
 have all (k):((U (φ k)):Me A) B≤ENNReal.ofReal eX:=by
  apply(ENNReal.toReal_le_toReal (I2 _ _) ENNReal.ofReal_ne_top).mp
  rw[ENNReal.toReal_ofReal h7.1.le]
  change(U (φ k):Me A).real B≤_
  rw[show U (φ k)=ak (P (φ k)) (bO (φ k)) (g (φ k))from rfl,ia _ _ _ hB.measurableSet]
  exact wk (φ k) z
 have ta:=Mu hw hB
 have pl:(μ:Me A) B≤ENNReal.ofReal eX:=by
  refine ta.trans (liminf_le_of_le (by isBoundedDefault) ?_)
  intro t ht;obtain⟨n,hn⟩:=ht.exists;exact hn.trans (all n)
 have D7:(μ.e9 Prod.fst IY.aemeasurable:Me af) {z}≤(μ:Me A) B:=by
  change((μ:Me A).map Prod.fst) {z}≤_
  rw[Measure.map_apply IY (measurableSet_singleton z)]
  exact measure_mono (preimage_mono (singleton_subset_iff.mpr (mem_ball_self (by norm_num))))
 simpa only[Measure.real,ENNReal.toReal_ofReal h7.1.le]using ENNReal.toReal_mono ENNReal.ofReal_ne_top (D7.trans pl)
end
section
open Classical Filter Finset MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology
lemma qi{I X:Type*}[DecidableEq I][Ma X][MetricSpace X][BorelSpace X][Se X]
  (A B:Fg I)(h:B⊆A)(hb:B.Nonempty)(g:I→X):
  let C:=A\B
  let w:ℝ≥0:=B.card/(A.card:ℝ≥0)
  let tf:=ak B hb g
  let vd:=if hc:C.Nonempty then ak C hc g else tf
  w•tf.toFiniteMeasure+(1-w)•vd.toFiniteMeasure=
   (ak A (hb.mono h) g).toFiniteMeasure:=by
 dsimp only
 have ha:=hb.mono h
 have a0:(A.card:ℝ)≠0:=by exact_mod_cast card_ne_zero.mpr ha
 have b0:(B.card:ℝ)≠0:=by exact_mod_cast card_ne_zero.mpr hb
 have hw:((B.card:ℝ≥0)/(A.card:ℝ≥0))≤1:=(div_le_one (by exact_mod_cast card_pos.mpr ha)).mpr
  (by exact_mod_cast CO h)
 apply FiniteMeasure.toMeasure_injective
 apply ext_of_forall_integral_eq_of_IsFiniteMeasure
 intro f
 rw[FiniteMeasure.toMeasure_add,integral_add_measure (f.integrable _) (f.integrable _),
  FiniteMeasure.toMeasure_smul,FiniteMeasure.toMeasure_smul,
  integral_smul_nnreal_measure,integral_smul_nnreal_measure]
 change _=∫x,f x∂(ak A ha g:Me X)
 rw[aZ]
 by_cases hc:(A\B).Nonempty
 ·simp only[hc,↓reduceDIte]
  change _•(∫x,f x∂(ak B hb g:Me X))+
   _•(∫x,f x∂(ak (A\B) hc g:Me X))=_
  rw[aZ,aZ]
  simp only[NNReal.smul_def,smul_eq_mul,NNReal.coe_div,NNReal.coe_natCast,
   NNReal.coe_sub hw,NNReal.coe_one]
  have k6:=sum_sdiff h (f:=fun i=>f (g i))
  have fN:((A\B).card:ℝ)+B.card=A.card:=by exact_mod_cast card_sdiff_add_card_eq_card h
  have c0:((A\B).card:ℝ)≠0:=by exact_mod_cast card_ne_zero.mpr hc
  field_simp[a0,b0,c0]
  linear_combination (∑i∈A\B,f (g i))*(-fN)+((A\B).card:ℝ)*k6
 ·have he:A=B:=subset_antisymm (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hc)) h
  subst B
  simp[show(A.card:ℝ≥0)≠0 by exact_mod_cast card_ne_zero.mpr ha,aZ]
end
section
open Classical Filter Finset ao MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
lemma qj{X:Type*}[MetricSpace X][Ma X][BorelSpace X]
  (ω:ℕ→X)(k:ℕ):ak (univ:Fg (Fin (k+1))) (by simp) (fun i=>ω i)=
    cL (fun i v=>v i) ω k:=by
 apply ProbabilityMeasure.toMeasure_injective
 apply ext_of_forall_integral_eq_of_IsFiniteMeasure
 intro f
 simp only[cL,aZ,card_univ,Fintype.card_fin,card_range]
 rw[Fin.sum_univ_eq_sum_range (fun i=>f (ω i))]
lemma jU{X:Type*}[MetricSpace X][CompactSpace X]
  [Ma X][BorelSpace X]{R:Set (X×X)}(hR:IsClosed R)
  (ρ:Pr X)(ω:ℕ→X)(d:ℝ)(hd:0<d)
  (qI:Te (cL (fun i v=>v i) ω) AB (𝓝 ρ))
  (vU:∃ᶠ k:ℕ in AB,d≤(bf R (fun i:Fin (k+1)=>ω i):ℝ)/((k:ℝ)+1)):
  ∃S:Set X,IsClosed S∧0<(ρ:Me X) S∧∀x∈S,∀y∈S,(x,y)∈R:=by
 obtain⟨φ,gl,wU⟩:=exists_seq_forall_of_frequently vU
 let m k:=φ k+1
 let v (k) (i:Fin (m k)):=ω i
 choose T D8 hT using fun k=>jn R (v k)
 have nO (k:ℕ):d≤((T k).card:ℝ)/(m k:ℝ):=by simpa[D8,m,v]using wU k
 have tg (k:ℕ):0<(m k:ℝ):=Nat.cast_pos.mpr (Nat.succ_pos _)
 have bO (k:ℕ):(T k).Nonempty:=by
  by_contra! he
  have hf:=nO k
  rw[he]at hf
  simp at hf
  linarith
 let C k:=(univ:Fg (Fin (m k)))\T k
 let σ k:=ak (T k) (bO k) (v k)
 let τ k:=if hc:(C k).Nonempty then ak (C k) hc (v k)else σ k
 let w (k:ℕ):Set.Icc (0:ℝ≥0) 1:=⟨(T k).card/(m k:ℝ≥0),by
  refine⟨by positivity,(div_le_one (by exact_mod_cast Nat.succ_pos (φ k))).mpr ?_⟩
  exact Nat.cast_le.mpr (by simpa using Finset.card_le_univ (T k))⟩
 have hw (k:ℕ):(⟨d,hd.le⟩:ℝ≥0)≤(w k:ℝ≥0):=by exact nO k
 have wW (k:ℕ):(w k:ℝ≥0)•(σ k).toFiniteMeasure+(1-(w k:ℝ≥0))•(τ k).toFiniteMeasure=
   (cL (fun i v=>v i) ω (φ k)).toFiniteMeasure:=by
  rw[←qj]
  simpa[σ,τ,C,w,v,m]using(qi (univ:Fg (Fin (m k))) (T k)
   (subset_univ _) (bO k) (v k))
 have hm:Te (fun k=>(w k:ℝ≥0)•(σ k).toFiniteMeasure+(1-(w k:ℝ≥0))•(τ k).toFiniteMeasure)
   AB (𝓝 ρ.toFiniteMeasure):=by
  simp_rw[wW]
  exact(ProbabilityMeasure.toFiniteMeasure_isEmbedding X).continuous.continuousAt.tendsto.comp (qI.comp gl)
 have hp (k:ℕ):((σ k:Me X).prod (σ k:Me X)) Rᶜ=0:=by
  change∀ᵐ z∂((σ k:Me X).prod (σ k:Me X)),z∈R
  apply(Measure.ae_prod_iff_ae_ae (p:=fun z:X×X=>z∈R) hR.measurableSet).mpr
  apply dF
  intro i hi
  exact dF _ _ _ (fun j hj=>hT k i hi j hj)
 obtain⟨S,hS,fN,vR⟩:=f4 R hR σ τ ρ.toFiniteMeasure
  ⟨d,hd.le⟩ w hw hm hp
 refine⟨S,hS,lt_of_lt_of_le ?_ fN,vR⟩
 exact ENNReal.coe_pos.mpr (show(0:ℝ≥0)<⟨d,hd.le⟩from hd)
lemma ma{X:Type*}[MetricSpace X][CompactSpace X]
  [Ma X][BorelSpace X]{R:Set (X×X)}(hR:IsClosed R)
  (ρ:Pr X){d:ℝ}(hd:0<d)
  (h:∃ᶠ m:ℕ in AB,d*m≤∫v,(bf R v:ℝ)∂(dr m ρ:Me (Fin m→X))):
  ∃S:Set X,IsClosed S∧0<(ρ:Me X) S∧∀x∈S,∀y∈S,(x,y)∈R:=by
 let P:=Measure.infinitePi (fun _:ℕ=>(ρ:Me X))
 let ev (i:ℕ) (ω:ℕ→X):=ω i
 have r2 (i:ℕ):HasLaw (ev i) (ρ:Me X) P:=(measurePreserving_eval_infinitePi (fun _:ℕ=>(ρ:Me X)) i).hasLaw
 have sh:iIndepFun ev P:=iIndepFun_infinitePi (X:=fun(_:ℕ) (x:X)=>x) (fun _=>measurable_id)
 have hw:=iL ρ P ev r2 (fun _ _ bO=>sh.indepFun bO)
 let sample (m:ℕ) (ω:ℕ→X) (j:Fin m):=ev j ω
 have sm (m:ℕ):Measurable (sample m):=measurable_pi_iff.mpr (fun j=>measurable_pi_apply (j:ℕ))
 have A5 (m:ℕ):HasLaw (sample m) (dr m ρ:Me (Fin m→X)) P:=by
  constructor
  ·exact(sm m).aemeasurable
  ·have he:=(sh.precomp (Fin.val_injective (n:=m))).map_fun_eq_pi_map
     (fun j:Fin m=>(r2 (j:ℕ)).aemeasurable)
   change P.map (sample m)=Measure.pi _
   exact he.trans (AP Measure.pi (funext fun j=>(r2 (j:ℕ)).map_eq))
 have uD (m:ℕ):Measurable (fun v:Fin m→X=>(bf R v:ℝ)):=by
  simp_rw[kc R]
  exact Finset.measurable_fun_sum _ fun k _=>measurable_const.indicator (dc hR _ _).measurableSet
 let f (n:ℕ) (ω:ℕ→X):=(bf R (sample (n+1) ω):ℝ)/((n:ℝ)+1)
 have hf (n:ℕ):Measurable (f n):=((uD _).comp (sm _)).div_const _
 have hb (n:ℕ) (ω:ℕ→X):f n ω∈Set.Icc 0 1:=by
  refine⟨div_nonneg (GE _) (by positivity),(div_le_one (by positivity)).mpr ?_⟩
  exact_mod_cast mW R (sample (n+1) ω)
 have he (n:ℕ):∫ω,f n ω∂P=
   (∫v,(bf R v:ℝ)∂(dr (n+1) ρ:Me (Fin (n+1)→X)))/((n:ℝ)+1):=by
  dsimp only[f];rw[integral_div];exact AP (fun a:ℝ=>a/((n:ℝ)+1))
   ((A5 (n+1)).integral_comp (uD _).aestronglyMeasurable)
 have hm:∃ᶠ n in AB,d≤∫ω,f n ω∂P:=by
  rw[frequently_atTop]at h⊢
  intro k
  obtain⟨m,hm,qC⟩:=h (k+1)
  cases m with
  | zero=>omega
  | succ n=>
   refine⟨n,by omega,?_⟩
   rw[he,le_div_iff₀ (by positivity)]
   simpa using qC
 obtain⟨ω,qI,vU⟩:=gF P hd f hf hb hm hw
 exact jU hR ρ ω _ (half_pos hd) qI vU
end
namespace ao
open Classical Filter Finset MeasureTheory Set
open scoped Topology
lemma o6(P:Fg af){a b:af}(dE:a≠b):
  (P.filter (fun c=>Collinear ℝ ({a,b,c}:Set af))).card≤c4 P:=by
 apply Finset.le_sup (f:=card)
 refine rq.mpr ⟨mem_powerset.mpr (H4 _ _),?_⟩
 apply(collinear_iff_exists_forall_eq_smul_vadd _).mpr
 refine⟨a,b-ᵥa,?_⟩
 intro c hc
 have H:c∈line[ℝ,a,b]:=(rq.mp hc).2.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) dE
 obtain⟨r,hr⟩:=mem_affineSpan_pair_iff_exists_lineMap_eq.mp H
 exact⟨r,hr.symm⟩
structure dw(P:ℕ→Fg af)(hp:∀k,(P k).Nonempty)where
 gP:ℕ→ℕ
 strictMono:StrictMono gP
 aF:af≃ₗᵢ[ℝ] af
 f9:Fin 8
 o7:∀k,bj (P k) aF.toLinearEquiv f9
 ot:Pr aD
 lH:Pr ag
 di:Set ag
 qk:Te (fun k=>cT (P (gP k)) (hp (gP k))) AB (𝓝 ot)
 ql:∀v∈({(aj f9).1,(aj f9).2}:Fg _),
  ((ot:Me aD).map Subtype.val) (de aF.toLinearEquiv v)=0
 tK:Te (fun k=>ak (P (gP k)) (hp (gP k))
  (dX _ aF.toLinearEquiv f9 (o7 (gP k)))) AB (𝓝 lH)
 th:lH.e9 (fun z=>(z.1:ℝ)) (measurable_subtype_coe.comp IY).aemeasurable=cX
 ti:lH.e9 (fun z=>(z.2:ℝ)) (measurable_subtype_coe.comp I1).aemeasurable=cX
 gj:IsClosed di
 tL:0<(lH:Me ag) di
 lv:∀x∈di,∀y∈di,(x,y)∈b7
lemma ou(P:ℕ→Fg af)(hp:∀n,(P n).Nonempty)
  (H:aA P):Nonempty (dw P hp):=by
 obtain⟨φ,e,i,d,r,δ,hg,gl,qt,hd,q4,hr,hx,hy,fa⟩:=iW P
  (fun n=>c4 (P n)) hp H.lB (fun n _ _ _ _ dE=>o6 (P n) dE)
  H.d9 H.d8 H.lC
 obtain⟨S,hS,hm,A6⟩:=ma e7 r qt fa
 exact⟨⟨φ,gl,e,i,hg,d,r,S,hd,q4,hr,hx,hy,hS,hm,A6⟩⟩
end ao
section
open Classical Filter ao MeasureTheory Metric Set
open scoped ENNReal Topology
def dM(μ:Me ag)(C U:Set ag):Prop:=
 20000*μ (U\C)<μ C
lemma kC (ρ:Pr ag){C:Set ag}
  (hc:IsClosed C)(hm:0<(ρ:Me ag) C):
  ∃U:Set ag,∃r:ℝ,IsOpen U∧0<r∧thickening r C⊆U∧dM ρ C U:=by
 let ν:Me ag:=ρ
 have c1:0<ν.real C:=(ENNReal.toReal_pos hm.ne' (I2 _ _))
 let e:=ν.real C/40000
 have he:0<e:=by dsimp[e];positivity
 obtain⟨U,D9,hU,ik⟩:=C.exists_isOpen_lt_add (μ:=ν) (I2 _ _) (ENNReal.ofReal_pos.mpr he).ne'
 obtain⟨r,hr,It⟩:=hc.isCompact.exists_cthickening_subset_open hU D9
 refine⟨U,r,hU,hr,(thickening_subset_cthickening _ _).trans It,?_⟩
 change 20000*ν (U\C)<ν C
 rw[←ENNReal.toReal_lt_toReal (by finiteness) (I2 _ _),ENNReal.toReal_mul]
 have Ea:=(ENNReal.toReal_lt_toReal (I2 _ _) (by finiteness)).mpr ik
 rw[ENNReal.toReal_add (I2 _ _) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal he.le]at Ea
 have dh:ν (U\C)=ν U-ν C:=measure_sdiff D9 hc.measurableSet.nullMeasurableSet (I2 _ _)
 rw[dh,ENNReal.toReal_sub_of_le (measure_mono D9) (I2 _ _)]
 norm_num only[ENNReal.toReal_ofNat]
 change ν.real U<ν.real C+e at Ea
 change _*(ν.real U-ν.real C)<ν.real C
 dsimp[e]at Ea
 linarith
lemma kY{X:Type*}[Ma X][MeasurableSingletonClass X]
  (m p:Me X){A:Set X}(hA:A.Countable)(qF:m A=m univ)
  (h:20000*p univ< m univ):
  ∃z∈A,20000*p {z}< m {z}:=by
 by_contra! hn
 have vV (ν:Me X):ν A=∑' z:A,ν {(z:X)}:=by
  have eq:(⋃z∈A,({z}:Set X))=A:=by ext x;simp
  simpa only[eq]using(measure_biUnion (μ:=ν) (f:=fun z=>({z}:Set X)) hA
   (fun x _ y _ rZ=>by simpa using rZ) (fun z _=>measurableSet_singleton z))
 have H:m A≤20000*p A:=by
  rw[vV m,vV p,←ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (fun z=>hn z z.2)
 exact h.not_ge ((qF▸H).trans (mul_le_mul_right (measure_mono (subset_univ A)) _))
lemma rg{C U B:Set ag}{r p:ℝ}(hs:thickening r C⊆U)
  (hp:p<r)(hB:∀x∈B,∀y∈B,Do x y≤p)
  (ρ:Pr ag)(qF:B∈ae (ρ:Me ag))
  (hw:dM ρ C U):
  (ρ:Me ag) Cᶜ≤(1/10000:ℝ≥0∞):=by
 have hm:0<(ρ:Me ag) C:=lt_of_le_of_lt (by positivity) hw
 obtain⟨z,hz,zi⟩:=((frequently_ae_mem_iff.mpr hm.ne').and_eventually qF).exists
 have Iu:B⊆U:=fun x hx=>hs (mem_thickening_iff.mpr ⟨z,hz,(hB x hx z zi).trans_lt hp⟩)
 have hU:U∈ae (ρ:Me ag):=Filter.mem_of_superset qF Iu
 have pl:(ρ:Me ag) Cᶜ≤(ρ:Me ag) (U\C):=by
  apply measure_mono_ae
  filter_upwards [hU]with x hx tC
  exact⟨hx,tC⟩
 rw[dM]at hw
 have ta:20000*(ρ:Me ag) Cᶜ≤1:=
  ((show 20000*(ρ:Me ag) Cᶜ≤20000*(ρ:Me ag) (U\C) by gcongr).trans hw.le).trans prob_le_one
 have sL:=ENNReal.toReal_mono (by simp) ta
 rw[←ENNReal.toReal_le_toReal (I2 _ _) (by finiteness)]
 norm_num[ENNReal.toReal_mul,ENNReal.toReal_div]at sL⊢
 linarith
end
section
open Classical Filter Finset ao MeasureTheory Metric Set
open scoped ENNReal NNReal Topology
variable{A:Type*}[MetricSpace A]
def eN(q:af×A):On af×A:=(Oe q.1,q.2)
lemma cW:IV (eN (A:=A)):=
 (OnePoint.continuous_coe.comp IZ).prodMk I3
variable[Ma A][BorelSpace A][Se A]
lemma o8{I:Type*}(Q:ℕ→Fg I)(bO:∀n,(Q n).Nonempty)
  (g:ℕ→I→af×A)(z:af)(r:ℕ→ℝ)(hr:Te r AB (𝓝 0))
  (dq:∀n,∀x∈Q n,Do (g n x).1 z≤r n)
  (η:Pr (On af×A))
  (ga:Te (fun n=>ak (Q n) (bO n) (fun x=>eN (g n x))) AB (𝓝 η)):
  ∀ᵐ q∂(η:Me (On af×A)),q.1=Oe z:=by
 let t (k:ℕ):ℝ:=1/((k:ℝ)+1)
 have gk (k):0<t k:=by dsimp[t];positivity
 let B (k:ℕ):Set (On af×A):=Prod.fst ⁻¹' (Oe '' IU z (t k))
 have mT (k):IsClosed (B k):=((isCompact_closedBall z (t k)).image
  OnePoint.continuous_coe).isClosed.preimage IZ
 have yQ (k):∀ᵐ q∂(η:Me (On af×A)),q∈B k:=by
  let qs n:=ak (Q n) (bO n) (fun x=>eN (g n x))
  have zero:∀ᶠ n in AB,(qs n:Me (On af×A)) (B k)ᶜ=0:=by
   filter_upwards [hr.eventually_le_const (gk k)]with n hn
   apply(ae_iff (p:=fun y=>y∈B k)).mp
   apply dF
   intro x hx
   exact⟨(g n x).1,(dq n x hx).trans hn,rfl⟩
  have ta:Te (fun n=>(qs n:Me (On af×A)) (B k)ᶜ) AB (𝓝 0):=
   tendsto_const_nhds.congr' (zero.mono fun _ h=>h.symm)
  have yR:=Mu ga (mT k).isOpen_compl
  change _≤AB.liminf (fun n=>(qs n:Me (On af×A)) (B k)ᶜ)at yR
  rw[ta.liminf_eq]at yR
  exact ae_iff.mpr (le_antisymm yR zero_le)
 filter_upwards [ae_all_iff.mpr yQ]with q hq
 obtain⟨x,_,hx⟩:=hq 0
 have le (k):Do x z≤t k:=by
  obtain⟨y,hy,uT⟩:=hq k
  have eq:y=x:=OnePoint.coe_injective (uT.trans hx.symm)
  exact eq▸hy
 have eq:x=z:=dist_le_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds
  tendsto_one_div_add_atTop_nhds_zero_nat le)
 exact hx.symm.trans (AP Oe eq)
variable[CompactSpace A]
lemma jt{I:Type*}(P Q:ℕ→Fg I)
  (hp:∀n,(P n).Nonempty)(hq:∀n,(Q n).Nonempty)(sub:∀n,Q n⊆P n)
  (g:ℕ→I→af×A)(z:af)(r:ℕ→ℝ)(hr:Te r AB (𝓝 0))
  (dq:∀n,∀x∈Q n,Do (g n x).1 z≤r n)
  (μ:Pr (af×A))
  (ga:Te (fun n=>ak (P n) (hp n) (g n)) AB (𝓝 μ))
  (mass:Te (fun n=>((Q n).card:ℝ)/(P n).card) AB
    (𝓝 ((μ:Me (af×A)).real {p | p.1=z}))):
  ∃ (φ : ℕ → ℕ) (η : Pr A), StrictMono φ ∧
   Te (fun n=>ak (Q (φ n)) (hq (φ n)) (fun x=>(g (φ n) x).2)) AB (𝓝 η)∧
   ((μ : Me (af × A)) {p | p.1=z}) • (η : Me A) =
     Measure.map Prod.snd ((μ:Me (af×A)).restrict {p | p.1=z}):=by
 let F:Set (af×A):={p | p.1=z}
 let E:Set (On af×A):={p | p.1=Oe z}
 have hE:Ms E:=(isClosed_eq IZ continuous_const).measurableSet
 have pre:eN ⁻¹' E=F:=by ext p;exact OnePoint.some_eq_iff _ _
 let m:=(μ:Me (af×A)).real F
 let c:ℝ≥0:=⟨m,measureReal_nonneg⟩
 let cs (n:ℕ):ℝ≥0:=(Q n).card/((P n).card:ℝ≥0)
 have coeff:Te cs AB (𝓝 c):=NNReal.tendsto_coe.mp (by
  change Te (fun n=>((cs n:ℝ≥0):ℝ)) AB (𝓝 m)
  simpa only[cs,NNReal.coe_div,NNReal.coe_natCast]using mass)
 let κ:=μ.e9 eN cW.measurable.aemeasurable
 let qn n:=ak (Q n) (hq n) (fun x=>eN (g n x))
 let pn n:=ak (P n) (hp n) (fun x=>eN (g n x))
 have tj:Te pn AB (𝓝 κ):=
  ((ProbabilityMeasure.b1 cW).continuousAt.tendsto.comp ga).congr
    (fun n=>b8 (P n) (hp n) (g n) cW.measurable)
 obtain⟨θ,φ,gl,ta⟩:=CompactSpace.tendsto_subseq qn
 have tM:c•(θ:Me (On af×A))≤(κ:Me (On af×A)):=by
  apply gX (coeff.comp gl.tendsto_atTop) ta (tj.comp gl.tendsto_atTop)
  intro n
  have b:=fO (hp (φ n)) (hq (φ n)) (sub (φ n)) (fun x=>eN (g (φ n) x))
  change cs (φ n)•(qn (φ n):Me (On af×A))≤(pn (φ n):Me (On af×A))
  rw[←Measure.coe_nnreal_smul]
  have yS:((P (φ n)).card:ℝ≥0)≠0:=by exact_mod_cast card_ne_zero.mpr (hp (φ n))
  simpa only[cs,ENNReal.coe_div yS,ENNReal.coe_natCast,qn,pn]using b
 have vw:∀ᵐ x∂(θ:Me (On af×A)),x∈E:=o8 (Q∘φ)
  (fun n=>hq (φ n)) (fun n=>g (φ n)) z (r∘φ) (hr.comp gl.tendsto_atTop) (fun n=>dq (φ n)) θ ta
 have A7:(κ:Me (On af×A)) E=(μ:Me (af×A)) F:=by
  change(μ:Me (af×A)).map eN E=_
  rw[Measure.map_apply cW.measurable hE,pre]
 have cm:(c:ℝ≥0∞)=(μ:Me (af×A)) F:=by
  rw[←ofReal_measureReal (μ:=(μ:Me (af×A))) (s:=F) (I2 _ _),
   ENNReal.ofReal_eq_coe_nnreal measureReal_nonneg]
  rfl
 have cond:c•(θ:Me (On af×A))=(κ:Me (On af×A)).restrict E:=by
  apply Measure.eq_of_le_of_measure_univ_eq
  ·calc
    _=(c•(θ:Me (On af×A))).restrict E:=
     (Measure.restrict_eq_self_of_ae_mem (Measure.ae_smul_measure vw c)).symm
    _≤_:=Measure.restrict_mono_measure tM E
  ·simpa[Measure.smul_apply,ENNReal.smul_def,cm]using A7.symm
 refine⟨φ,θ.e9 Prod.snd I1.aemeasurable,gl,?_,?_⟩
 ·have cv:Te (fun n=>(qn (φ n)).e9 Prod.snd I1.aemeasurable) AB (𝓝 (θ.e9 Prod.snd I1.aemeasurable)):=
   (ProbabilityMeasure.b1 (I3 (X:=On af) (Y:=A))).continuousAt.tendsto.comp ta
  apply cv.congr
  intro n
  exact b8 (Q (φ n)) (hq (φ n)) (fun x=>eN (g (φ n) x)) I1
 ·have eq:=AP (Measure.map (Prod.snd:On af×A→A)) cond
  rw[Measure.map_smul]at eq
  change _=Measure.map Prod.snd (((μ:Me (af×A)).map eN).restrict E)at eq
  rw[Measure.restrict_map cW.measurable hE,pre,Measure.map_map I1 cW.measurable]at eq
  rw[←cm]
  exact eq
end
section
open AffineSubspace Classical Finset
structure an where
 fL:af
 cF:af
 tN:cF 0^2+cF 1^2=1
end
namespace an
open AffineSubspace Classical Finset
def ck(L:an)(x:ℝ):=x•L.cF+L.fL
def line(L:an):AffineSubspace ℝ af:=mk' L.fL (ℝ∙L.cF)
def coeff(M L:an):=L.cF 0*M.cF 0+L.cF 1*M.cF 1
def aW(L:an)(x:af):=
 L.cF 0*(x 0-L.fL 0)+L.cF 1*(x 1-L.fL 1)
def offset (M L:an):=L.aW M.fL
def c9(M L:an):=M.cF 0*L.cF 1-M.cF 1*L.cF 0=0
lemma uf(L:an):L.cF≠0:=by
 intro e
 have h:=L.tN
 simp[e]at h
lemma m5(L:an):Function.Injective L.ck:=by
 intro s t e
 have eq:s•L.cF=t•L.cF:=add_right_cancel e
 exact(smul_left_injective ℝ L.uf) eq
lemma eY(L M:an)(s:ℝ):
  L.aW (M.ck s)=M.offset L+M.coeff L*s:=by
 simp[aW,offset,coeff,ck,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
 ring
lemma jV(L:an)(z:af)(s:ℝ):
  Do z (L.ck s)=Do z (L.ck (2*L.aW z-s)):=by
 apply(sq_eq_sq₀ dist_nonneg dist_nonneg).mp
 rw[EuclideanSpace.dist_sq_eq,EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Fin.sum_univ_two]
 simp only[Real.dist_eq,sq_abs,ck,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
 let t:=2*L.aW z-s
 change(z 0-(s*L.cF 0+L.fL 0))^2+(z 1-(s*L.cF 1+L.fL 1))^2=
  (z 0-(t*L.cF 0+L.fL 0))^2+(z 1-(t*L.cF 1+L.fL 1))^2
 have h:t+s=2*L.aW z:=by dsimp[t];ring
 dsimp[aW]at h
 linear_combination (s^2-t^2)*L.tN+(s-t)*h
lemma nJ{L:an}{z:af}{s t:ℝ}(bO:s≠t)
  (he:Do z (L.ck s)=Do z (L.ck t)):t=2*L.aW z-s:=by
 have eq:=AP (fun r:ℝ=>r^2) he
 simp only[EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq,sq_abs,ck,PiLp.add_apply,
  PiLp.smul_apply,smul_eq_mul]at eq
 have h:(s-t)*(s+t-2*L.aW z)=0:=by
  dsimp[aW]
  linear_combination eq-(s^2-t^2)*L.tN
 linarith only[(mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr bO)]
lemma pL(L:an){s t:ℝ}(BY:s≠t):
  line[ℝ,L.ck s,L.ck t]=L.line:=by
 have hm:L.ck s∈L.line:=vadd_mem_mk' L.fL
  (Submodule.smul_mem (ℝ∙L.cF) s (Submodule.mem_span_singleton_self _))
 apply(eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ (L.ck s) (L.ck t)) hm).mpr
 rw[direction_affineSpan,vectorSpan_pair_rev,line,direction_mk']
 have eq:L.ck t -ᵥ L.ck s=(t-s)•L.cF:=by simp[ck,vsub_eq_sub,sub_smul]
 rw[eq,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr BY.symm))]
lemma gy{M L:an}(h:M.c9 L):
  M.line.direction=L.line.direction:=by
 change M.cF 0*L.cF 1-M.cF 1*L.cF 0=0 at h
 let c:=M.coeff L
 have vD:M.cF=c•L.cF:=by
  ext i
  fin_cases i
  ·simp only[PiLp.smul_apply,smul_eq_mul]
   dsimp[c,coeff]
   linear_combination -(M.cF 0)*L.tN+L.cF 1*h
  ·simp only[PiLp.smul_apply,smul_eq_mul]
   dsimp[c,coeff]
   linear_combination -(M.cF 1)*L.tN-L.cF 0*h
 have hc:c≠0:=by intro hz;exact M.uf (by simpa[hz]using vD)
 simp only[line,direction_mk']
 rw[vD,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc)]
lemma mr{M L:an}(hn:¬M.c9 L):
  ∃v w:ℝ,M.ck v=L.ck w:=by
 let d:=M.cF 0*L.cF 1-M.cF 1*L.cF 0
 let x:=L.fL 0-M.fL 0
 let y:=L.fL 1-M.fL 1
 refine⟨(x*L.cF 1-y*L.cF 0)/d,(x*M.cF 1-y*M.cF 0)/d,?_⟩
 have hd:d≠0:=hn
 ext i
 fin_cases i<;>simp only[ck,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]<;>
  field_simp[hd]<;>dsimp[d,x,y]<;>ring
lemma gQ{M U V:an}(hu:M.coeff U=0)
  (hv:M.coeff V=0):U.c9 V:=by
 change U.cF 0*V.cF 1-U.cF 1*V.cF 0=0
 dsimp[coeff]at hu hv
 by_contra hn
 have gn:M.cF 0*(U.cF 0*V.cF 1-U.cF 1*V.cF 0)=0:=by
  linear_combination V.cF 1*hu-U.cF 1*hv
 have a6:M.cF 1*(U.cF 0*V.cF 1-U.cF 1*V.cF 0)=0:=by
  linear_combination U.cF 0*hv-V.cF 0*hu
 have Eb:=(mul_eq_zero.mp gn).resolve_right hn
 have wg:=(mul_eq_zero.mp a6).resolve_right hn
 have h:=M.tN
 rw[Eb,wg]at h
 norm_num at h
lemma eO{κ:Type*}{P:Fg af}(hP:ai P)
  (D:κ→an)(B:κ→Fg ℝ)(J:Fg κ)
  (dn:I0 (fun j=>(D j).line) (J:Set κ))
  (cU:∀j∈J,∀b∈B j,(D j).ck b∈P){j h:κ}(hj:j∈J)(hh:h∈J)
  (dp:(D j).c9 (D h))(z:af)
  (jr:(ay (B j) ((D j).aW z)).Nonempty)
  (hr:(ay (B h) ((D h).aW z)).Nonempty):j=h:=by
 have A8 (i) (hi:i∈J) (qE:(ay (B i) ((D i).aW z)).Nonempty):
   ∃b c,(D i).ck b∈P∧(D i).ck c∈P∧b≠c∧Do z ((D i).ck b)=Do z ((D i).ck c):=by
  obtain⟨b,hb⟩:=qE
  obtain⟨hb,hc,he⟩:=rq.mp hb
  exact⟨b,_,cU i hi b hb,cU i hi _ hc,he.symm,(D i).jV z b⟩
 obtain⟨b,c,hb,hc,ps,he⟩:=A8 j hj jr
 obtain⟨s,t,hs,ht,BY,hf⟩:=A8 h hh hr
 have A9:=(D j).pL ps
 have Ba:=(D h).pL BY
 have tA:=gy dp
 rw[←A9,←Ba]at tA
 apply dn hj hh
 change(D j).line=(D h).line
 rw[←A9,←Ba]
 exact fJ hP hb hc hs ht ((D j).m5.ne ps)
  ((D h).m5.ne BY) tA he hf
lemma nK{κ:Type*}{P:Fg af}(hP:ai P)
  {M L:an}(np:¬M.c9 L)(D:κ→an)(B:κ→Fg ℝ)
  (J:Fg κ)(dn:I0 (fun j=>(D j).line) (J:Set κ))
  (cU:∀j∈J,∀b∈B j,(D j).ck b∈P){j h:κ}(hj:j∈J)(hh:h∈J)
  (jd:L.coeff (D j)≠0)(hd:L.coeff (D h)≠0)
  (Iv:M.coeff (D j)/L.coeff (D j)=M.coeff (D h)/L.coeff (D h))(x:ℝ)
  (jr:(ay (B j) (M.offset (D j)+M.coeff (D j)*x)).Nonempty)
  (hr:(ay (B h) (M.offset (D h)+M.coeff (D h)*x)).Nonempty):j=h:=by
 let ov:=fun(F:an)=>(F.cF 0,F.cF 1)
 have dp:(D j).c9 (D h):=by
  apply gC (u:=ov M) (v:=ov L) (w:=ov (D j)) (x:=ov (D h)) np
  ·simpa[ov,coeff,mul_comm]using jd
  ·simpa[ov,coeff,mul_comm]using hd
  ·simpa[ov,coeff,mul_comm]using Iv
 apply eO hP D B J dn cU hj hh dp (M.ck x)
 ·rwa[eY]
 ·rwa[eY]
lemma m6{p q:af}(bO:p≠q):
  ∃D:an,D.line=line[ℝ,p,q]:=by
 let v:=q-p
 let n:=Real.sqrt (v 0^2+v 1^2)
 have hv:0<v 0^2+v 1^2:=by
  by_contra! h
  have gn:v 0=0:=by nlinarith[sq_nonneg (v 0),sq_nonneg (v 1)]
  have a6:v 1=0:=by nlinarith[sq_nonneg (v 0),sq_nonneg (v 1)]
  exact bO (sub_eq_zero.mp (show v=0 by ext i;fin_cases i<;>assumption)).symm
 have hn:0<n:=Real.sqrt_pos.mpr hv
 have Iw:n^2=v 0^2+v 1^2:=Real.sq_sqrt hv.le
 let D:an:=⟨p,n⁻¹•v,by
  simp only[PiLp.smul_apply,smul_eq_mul]
  field_simp;linarith only[Iw]⟩
 have zero:D.ck 0=p:=by simp[ck,D]
 have jM:D.ck n=q:=by simp[ck,D,smul_smul,hn.ne',v]
 rw[←zero,←jM]
 exact⟨D,(D.pL hn.ne).symm⟩
def su:an:=⟨0,WithLp.toLp 2 ![1,0],by norm_num⟩
def kd(l:AffineSubspace ℝ af):an:=
 if h:∃D:an,D.line=l then Classical.choose h else su
lemma fM{L:Fg (AffineSubspace ℝ af)}(hp:bh L)
  {l}(hl:l∈L):(kd l).line=l:=by
 obtain⟨a,b,dE,eq⟩:=hp l hl
 have h:∃D:an,D.line=l:=eq▸m6 dE
 simpa[kd,h]using Classical.choose_spec h
lemma iy{D:an}{p:af}(hp:p∈D.line):
  D.ck (D.aW p)=p:=by
 obtain⟨t,ht⟩:=Submodule.mem_span_singleton.mp (mem_mk'.mp hp)
 have eq:D.ck t=p:=by
  change t•D.cF+D.fL=p
  rw[ht];simp
 rw[←eq,eY]
 have ho:D.offset D=0:=by simp[offset,aW]
 have hc:D.coeff D=1:=by simpa[coeff,sq]using D.tN
 rw[ho,hc,one_mul,zero_add]
end an
section
open AffineSubspace Classical Finset
abbrev bb:=AffineSubspace ℝ af
def a5(P:Fg af)(L:Fg bb)(l:bb):=
 (P.filter (fun x=>x∈l))\aQ P L
def cO(P:Fg af)(L:Fg bb)(l:bb):=
 (a5 P L l).image (an.kd l).aW
lemma fx{P:Fg af}{L:Fg bb}{l m:bb}
  (hl:l∈L)(hm:m∈L){x:af}(hx:x∈a5 P L l)(hy:x∈m):l=m:=by
 by_contra ne
 obtain⟨hp,hs⟩:=mem_sdiff.mp hx
 obtain⟨hP,hx⟩:=rq.mp hp
 exact hs (rq.mpr ⟨hP,(l,m),mem_offDiag.mpr ⟨hl,hm,ne⟩,hx,hy⟩)
lemma gz{P:Fg af}{L:Fg bb}(hp:bh L)
  {l:bb}(hl:l∈L):(cO P L l).card=(a5 P L l).card:=by
 apply card_image_of_injOn
 intro x hx y hy e
 have rK (z) (hz:z∈a5 P L l):(an.kd l).ck ((an.kd l).aW z)=z:=
  an.iy (by rw[an.fM hp hl];exact(rq.mp (mem_sdiff.mp hz).1).2)
 exact(rK x hx).symm.trans ((AP (an.kd l).ck e).trans (rK y hy))
lemma lI{P:Fg af}{L:Fg bb}(hp:bh L)
  {l:bb}(hl:l∈L){b:ℝ}(hb:b∈cO P L l):
  (an.kd l).ck b∈P:=by
 obtain⟨p,vo,rfl⟩:=mem_image.mp hb
 have h:=rq.mp (mem_sdiff.mp vo).1
 rw[an.iy (by rw[an.fM hp hl];exact h.2)]
 exact h.1
lemma eP(P:Fg af)(L:Fg bb){I:Fg bb}
  (hI:I⊆L):∑l∈I,(a5 P L l).card≤P.card:=by
 have Ix:(I:Set bb).PairwiseDisjoint (a5 P L):=by
  intro i hi j hj hn
  exact disjoint_left.mpr fun x hx hy=>hn (fx (hI hi) (hI hj) hx
   (rq.mp (mem_sdiff.mp hy).1).2)
 rw[←card_biUnion Ix]
 exact CO (fun x hx=>by
  obtain⟨_,_,hh⟩:=mem_biUnion.mp hx
  exact(rq.mp (mem_sdiff.mp hh).1).1)
def cV(P:Fg af)(L I:Fg bb)(x:af):Option bb:=
 if h:∃l∈I,x∈a5 P L l then some h.choose else none
lemma lJ{P:Fg af}{L I:Fg bb}(hI:I⊆L)(x:af)(l:bb):
  cV P L I x=some l↔l∈I∧x∈a5 P L l:=by
 unfold cV
 split
 ·rename_i h
  obtain⟨hi,hx⟩:=h.choose_spec
  simp only[Option.some.injEq]
  constructor
  ·rintro rfl;exact⟨hi,hx⟩
  ·rintro⟨hl,h'⟩
   exact fx (hI hi) (hI hl) hx (rq.mp (mem_sdiff.mp h').1).2
 ·rename_i h
  constructor
  ·intro e;cases e
  ·intro hl;exact(h ⟨l,hl⟩).elim
lemma jW{P:Fg af}{L I:Fg bb}(hp:bh L)
  (hI:I⊆L){x:af}{l:bb}(h:cV P L I x=some l):
  l∈I∧∃b∈cO P L l,(an.kd l).ck b=x:=by
 obtain⟨hl,hx⟩:=(lJ hI x l).mp h
 exact⟨hl,_,mem_image_of_mem _ hx,an.iy (by
  rw[an.fM hp (hI hl)]
  exact(rq.mp (mem_sdiff.mp hx).1).2)⟩
lemma jX{P:Fg af}{L:Fg bb}
  (hp:bh L){l:bb}(hl:l∈L):
  au P l≤(a5 P L l).card+L.card:=by
 let U:=P.filter fun x=>x∈l
 let T:=U∩aQ P L
 have rh (x:af) (hx:x∈T):∃m∈L,l≠m∧x∈m:=by
  obtain⟨_,h⟩:=mem_inter.mp hx
  obtain⟨⟨i,j⟩,hj,BH,qu⟩:=(rq.mp h).2
  obtain⟨hi,hj,ne⟩:=mem_offDiag.mp hj
  by_cases e:l=i
  ·exact⟨j,hj,e▸ne,qu⟩
  ·exact⟨i,hi,e,BH⟩
 let tag (x:af):=if hx:x∈T then(rh x hx).choose else l
 have spec x (hx:x∈T):tag x∈L∧l≠tag x∧x∈tag x:=by
  simpa[tag,hx]using(rh x hx).choose_spec
 have bound:T.card≤L.card:=by
  apply card_le_card_of_injOn tag (fun x hx=>(spec x hx).1)
  intro x hx y hy eq
  have FJ:=(rq.mp (mem_inter.mp hx).1).2
  have xd:=(rq.mp (mem_inter.mp hy).1).2
  obtain⟨hm,ne,FK⟩:=spec x hx
  have Ec:=(spec y hy).2.2
  rw[←eq]at Ec
  obtain⟨_,_,_,el⟩:=hp l hl
  obtain⟨_,_,_,em⟩:=hp _ hm
  rw[el]at FJ xd;rw[em]at FK Ec
  by_contra hn
  exact ne (el.trans ((affineSpan_pair_eq_of_mem_of_mem_of_ne FJ xd hn).symm.trans
   ((affineSpan_pair_eq_of_mem_of_mem_of_ne FK Ec hn).trans em.symm)))
 have dU:=card_sdiff_add_card_inter U (aQ P L)
 change(U∩aQ P L).card≤L.card at bound
 change U.card≤(U\aQ P L).card+L.card
 omega
def ds (P:Fg af)(L:Fg bb)(V:Submodule ℝ af):=
 ∑l∈L.filter (fun l=>l.direction=V),(a5 P L l).card
def dD(P:Fg af)(L:Fg bb)(t:ℝ):=
 (L.image (fun l=>l.direction)).filter fun V=>t<ds P L V
def bG(P:Fg af)(L:Fg bb)(t:ℝ):=
 L.filter fun l=>l.direction∉dD P L t
lemma m7(P:Fg af)(L:Fg bb)(t:ℝ):
  t*(dD P L t).card≤P.card:=by
 let D:=dD P L t
 have dU:∑V∈L.image (fun l=>l.direction),ds P L V=
   ∑l∈L,(a5 P L l).card:=sum_fiberwise_of_maps_to (fun l hl=>mem_image_of_mem _ hl) _
 have pl:∑V∈D,ds P L V≤P.card:=
  (sum_le_sum_of_subset (H4 ..)).trans (dU▸eP P L Subset.rfl)
 calc
  _=∑_V∈D,t:=by simp[D,mul_comm]
  _≤∑V∈D,(ds P L V:ℝ):=AC fun _ h=>(rq.mp h).2.le
  _≤_:=by exact_mod_cast pl
lemma ju{P:Fg af}{L:Fg bb}
  (hp:bh L)(t:ℝ){i:bb}(hi:i∈bG P L t):
  (∑j∈(bG P L t).filter (fun j=>(an.kd i).c9 (an.kd j)),
    ((cO P L j).card:ℝ))≤t:=by
 obtain⟨z5,Iy⟩:=rq.mp hi
 have ht:(ds P L i.direction:ℝ)≤t:=by
  by_contra! h
  exact Iy (rq.mpr ⟨mem_image_of_mem _ z5,h⟩)
 let V:=L.filter (fun l=>l.direction=i.direction)
 let J:=(bG P L t).filter (fun j=>(an.kd i).c9 (an.kd j))
 have uF:J⊆V:=by
  intro j hj
  obtain⟨qu,vo⟩:=rq.mp hj
  have FL:=(rq.mp qu).1
  have eq:=an.gy vo
  rw[an.fM hp z5,an.fM hp FL]at eq
  exact rq.mpr ⟨FL,eq.symm⟩
 have eq:∑j∈J,(cO P L j).card=∑j∈J,(a5 P L j).card:=
  Co rfl fun j hj=>gz hp (rq.mp (uF hj)).1
 have hn:∑j∈J,(cO P L j).card≤ds P L i.direction:=
  eq▸sum_le_sum_of_subset uF
 exact(by exact_mod_cast hn:(∑j∈J,((cO P L j).card:ℝ))≤_).trans ht
def dZ{ι:Type*}(P:Fg af)(aL:af→Option ι)(q:bs):=
 ¬(a9 aL (br P q.1 (Do q.1 q.2.1))).Nonempty
def cG(P:Fg af)(R t:ℝ)(K:ℕ):=
 let L:=aM P R
 let aL:=cV P L (bG P L t)
 (ax P).filter fun q=>dZ P aL q∧K<au P (cD (q.2.1,q.2.2.1))
lemma ri(P:Fg af)(D:af→Fg (af×af))
  (hD:∀x,D x⊆P×ˢ P):
  ((ax P).filter fun q => (q.2.1,q.2.2.1) ∈ D q.1).card =
    ∑x∈P,∑ab∈D x,aP P x ab.1 ab.2:=by
 unfold ax
 rw[filter_filter,card_filter]
 simp only[sum_product]
 apply Co rfl;intro x _
 have eq:(P×ˢ P).filter (fun ab=>ab∈D x)=D x:=by
  ext ab;exact rq.trans (and_iff_right_of_imp (fun h=>hD x h))
 conv_rhs=>rw[←eq]
 rw[sum_filter,sum_product]
 apply Co rfl fun a _=>Co rfl fun b _=> ?_
 by_cases h:(a,b)∈D x
 ·simp only[h,and_true,ite_true,aP,card_filter]
 ·simp[h]
lemma sv(P T:Fg af):
  ((ax P).filter fun q => q.1 ∈ T ∨ q.2.1 ∈ T ∨ q.2.2.1 ∈ T ∨ q.2.2.2 ∈ T).card =
    eo P T:=by
 unfold ax eo
 rw[filter_filter,card_filter]
 simp only[sum_product,card_filter]
lemma tk{P:Fg af}{R t:ℝ}{q:bs}
  (hq:q∈ax P)(hl:aC (q.2.1,q.2.2.1)∈bG P (aM P R) t)
  (ha:q.2.1∉aQ P (aM P R))
  (hb:q.2.2.1∉aQ P (aM P R)):
  ¬dZ P (cV P (aM P R) (bG P (aM P R) t)) q:=by
 let l:=aC (q.2.1,q.2.2.1)
 have h:=(rq.mp hq).2
 have a:=cE hq 1
 have b:=cE hq 2
 have Ed:q.2.1∈a5 P (aM P R) l:=
  mem_sdiff.mpr ⟨rq.mpr ⟨a,left_mem_affineSpan_pair ..⟩,ha⟩
 have yC:q.2.2.1∈a5 P (aM P R) l:=
  mem_sdiff.mpr ⟨rq.mpr ⟨b,right_mem_affineSpan_pair ..⟩,hb⟩
 let I:=bG P (aM P R) t
 have sub:I⊆aM P R:=H4 ..
 have aa:=(lJ sub q.2.1 l).mpr ⟨hl,Ed⟩
 have ab:=(lJ sub q.2.2.1 l).mpr ⟨hl,yC⟩
 intro hu;apply hu
 refine⟨q.2.1,rq.mpr ⟨h.2.2.2▸by simp,l,aa,q.2.2.1,h.2.2.2▸by simp,h.1.symm,ab⟩⟩
lemma nL{P:Fg af}(hP:ai P)
  (R t:ℝ)(K s:ℕ)(iJ:∀a b:af,a≠b→(P.filter fun z=>z∈line[ℝ,a,b]).card≤ s):
  ((cG P R t K).card : ℝ) ≤ aS P P (bW P K R) +
    8*P.card*(aQ P (aM P R)).card+
    P.card*((dD P (aM P R) t).card:ℝ)*s:=by
 let L:=aM P R
 let T:=aQ P L
 let V:=dD P L t
 let G:=ax P
 let A:=G.filter fun q=>(q.2.1,q.2.2.1)∈bW P K R
 let B:=G.filter fun q=>q.1∈T∨q.2.1∈T∨q.2.2.1∈T∨q.2.2.2∈T
 let C:=G.filter fun q=>(q.2.1,q.2.2.1)∈bB P q.1 V
 have kF:cG P R t K⊆A∪B∪C:=by
  intro q hq
  obtain⟨hg,hu,qE⟩:=rq.mp hq
  have h:=(rq.mp hg).2
  have dE:(q.2.1,q.2.2.1)∈P.offDiag:=
   mem_offDiag.mpr ⟨cE hg 1,cE hg 2,h.1⟩
  let l:=aC (q.2.1,q.2.2.1)
  simp only[mem_union]
  by_cases dq:(au P l:ℝ)<R
  ·exact Or.inl (Or.inl (rq.mpr ⟨hg,rq.mpr ⟨dE,qE.le,dq⟩⟩))
  have hl:l∈L:=rq.mpr ⟨mem_image_of_mem _ dE,le_of_not_gt dq⟩
  by_cases ha:q.2.1∈T
  ·exact Or.inl (Or.inr (rq.mpr ⟨hg,Or.inr (Or.inl ha)⟩))
  by_cases hb:q.2.2.1∈T
  ·exact Or.inl (Or.inr (rq.mpr ⟨hg,Or.inr (Or.inr (Or.inl hb))⟩))
  by_cases hd:l.direction∈V
  ·exact Or.inr (rq.mpr ⟨hg,rq.mpr ⟨dE,h.cw.1,hd⟩⟩)
  exact(tk hg (rq.mpr ⟨hl,hd⟩) ha hb hu).elim
 have ew:=(CO kF).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
 have FM (ab:af×af) (h:ab∈P.offDiag):ab∈P×ˢ P:=
  If.mpr ⟨(mem_offDiag.mp h).1,(mem_offDiag.mp h).2.1⟩
 have Iz:(A.card:ℝ)=aS P P (bW P K R):=by
  change(((G.filter _).card:ℕ):ℝ)=_
  rw[ri P (fun _=>bW P K R) (fun _ _ h=>FM _ (rq.mp h).1),sum_comm]
  simp[aS]
 have yT:B.card≤8*P.card*T.card:=(sv P T).trans_le (kB P T)
 have yU:C.card≤P.card*(V.card*s):=by
  rw[show C.card=_ from ri P (fun x=>bB P x V)
   (fun _ _ h=>FM _ (rq.mp h).1)]
  apply le_trans _ (gK hP (Subset.rfl:P⊆P) P V iJ)
  apply AC;intro x _
  rw[card_eq_sum_ones]
  apply AC;intro ab _
  rw[ji];split<;>omega
 have bound:(A.card:ℝ)+B.card+C.card≤(A.card:ℝ)+8*P.card*T.card+P.card*(V.card*s):=by exact_mod_cast Nat.add_le_add (Nat.add_le_add_left yT A.card) yU
 change _≤aS P P (bW P K R)+8*P.card*T.card+P.card*(V.card:ℝ)*s
 rw[←Iz]
 exact(by exact_mod_cast ew:((cG P R t K).card:ℝ)≤_).trans (bound.trans_eq (by ring))
end
section
open Classical Finset
def bL{ι:Type*}(I:Fg ι)(D:ι→an)(A:ι→Fg ℝ)
  (rel:ι→ι→Prop):=
 ∑u∈(I×ˢ I).filter (fun u=>rel u.1 u.2),∑t∈A u.1,
  (ay (A u.2) ((D u.2).aW ((D u.1).ck t))).card
lemma jY{ι:Type*}(P:Fg af)
  (I:Fg ι)(D:ι→an)(A:ι→Fg ℝ)(aL:af→Option ι)
  (rK:∀x∈P,∀i,aL x=some i→i∈I∧∃t∈A i,(D i).ck t=x)
  (v:af→ℝ→ℝ)(hv:∀x r,v x r≤1)(rel:ι→ι→Prop):
  aq P (aH (fun x y=>∃i j,
   aL x=some i∧aL y=some j∧rel i j) (al P v (a9 aL)))≤
    (bL I D A rel:ℝ):=by
 let R:=(I×ˢ I).filter (fun u=>rel u.1 u.2)
 let B:=fun(u:ι×ι) t=>ay (A u.2) ((D u.2).aW ((D u.1).ck t))
 let j1:=R.sigma (fun u=>(A u.1).sigma (B u))
 let f:(Σ _:ι×ι,Σ _:ℝ,ℝ)→af×af:=
  fun q=>((D q.1.1).ck q.2.1,(D q.1.2).ck q.2.2)
 let E:=fun x y=>∃i j,aL x=some i∧aL y=some j∧rel i j
 let Q:=(P×ˢ P).filter (fun q=>E q.1 q.2∧q.2∈a9 aL (br P q.1 (Do q.1 q.2)))
 have bound:aq P (aH E (al P v (a9 aL)))≤(Q.card:ℝ):=by
  unfold aq
  rw[←sum_product']
  rw[show(Q.card:ℝ)=∑q∈P×ˢ P,if E q.1 q.2∧q.2∈a9 aL (br P q.1 (Do q.1 q.2))then(1:ℝ)else 0 from(sum_boole ..).symm]
  apply AC
  intro q _
  dsimp only[aH,al]
  by_cases he:E q.1 q.2<;>by_cases hm:q.2∈a9 aL (br P q.1 (Do q.1 q.2))
  all_goals by_cases hf:(br P q.1 (Do q.1 q.2)).card=3
  all_goals simp[he,hm,hf,hv]
 have kF:Q⊆j1.image f:=by
  intro q hq
  obtain⟨⟨hp,hy⟩,⟨i,j,hi,hj,vR⟩,oD⟩:=(show(q.1∈P∧q.2∈P)∧E q.1 q.2∧
    q.2∈a9 aL (br P q.1 (Do q.1 q.2)) by simpa only[Q,rq,If]using hq)
  obtain⟨Df,t,ht,FN⟩:=rK _ hp i hi
  obtain⟨IA,s,hs,Ee⟩:=rK _ hy j hj
  obtain⟨_,l,xd,z,hz,bO,IB⟩:=rq.mp oD
  obtain rfl:j=l:=Option.some.inj (hj.symm.trans xd)
  obtain⟨_,u,hu,FO⟩:=rK z (mem_of_mem_erase (rq.mp hz).1) j IB
  have hd:Do ((D i).ck t) ((D j).ck s)=Do ((D i).ck t) ((D j).ck u):=by
   rw[FN,Ee,FO]
   exact(rq.mp hz).2.symm
  have FQ:s≠u:=fun h=>bO (FO.symm.trans ((AP (D j).ck h.symm).trans Ee))
  have rR:=an.nJ FQ hd
  refine mem_image.mpr ⟨⟨(i,j),t,s⟩,mem_sigma.mpr ⟨rq.mpr ⟨mk_mem_product Df IA,vR⟩,
   mem_sigma.mpr ⟨ht,?_⟩⟩,Prod.ext FN Ee⟩
  exact rq.mpr ⟨hs,rR▸hu,rR▸FQ.symm⟩
 exact bound.trans (by exact_mod_cast(show Q.card≤bL I D A rel by
  simpa only[j1,card_sigma,R,B,bL]using(CO kF).trans card_image_le))
lemma fy{ι:Type*}(P:Fg af)
  (I:Fg ι)(D:ι→an)(A:ι→Fg ℝ)(aL:af→Option ι)
  (rK:∀x∈P,∀i,aL x=some i→i∈I∧∃t∈A i,(D i).ck t=x)
  (L:ℕ)(hL:1≤L)(v:af→ℝ→ℝ)(hv:∀x r,0≤v x r)(qA:∀x r,v x r≤1)
  (nP:∀x∈P,∀y∈P,v x (Do x y)≤(51/50:ℝ)*v y (Do y x))
  (ml:100*aq P (al P v (bx aL))≤
    aq P (al P v id))
  (qZ:100*(P.card+ah P)≤aq P (al P v id)):
  aq P (al P v id)≤
   20*(bL I D A (fun i j=>(A j).card≤L*(A i).card):ℝ):=by
 let size:=fun x=>((aL x).map (fun i=>(A i).card)).getD 0
 have h:=iR P aL size L hL v hv qA nP ml qZ
 have j2:=jY P I D A aL rK v qA (fun i j=>(A j).card≤L*(A i).card)
 apply h.trans
 apply AE _ (by norm_num)
 apply le_trans _ j2
 apply AC fun x _=>AC fun y _=> ?_
 by_cases hx:∃i,aL x=some i
 ·obtain⟨i,hi⟩:=hx
  by_cases hy:∃j,aL y=some j
  ·obtain⟨j,hj⟩:=hy
   simp[aH,hi,hj,size]
  ·have hm:al P v (a9 aL) x y=0:=by
    dsimp only[al]
    split
    ·rename_i h
     obtain⟨_,j,hj,_⟩:=rq.mp h.2
     exact False.elim (hy ⟨j,hj⟩)
    ·rfl
   simp[aH,hm]
 ·have H:¬∃i j,aL x=some i∧aL y=some j∧(A j).card≤L*(A i).card:=
   fun⟨i,_,hi,_⟩=>hx ⟨i,hi⟩
  simp only[aH,hx,false_and,H,ite_false,le_refl]
lemma lK(A B:Fg ℝ){a:ℝ}(ha:a≠0)(o:ℝ):
  ∑x∈A,(ay B (o+a*x)).card≤B.card^2:=by
 let f:=fun x=>o+a*x
 have inj:Function.Injective f:=fun _ _ h=>(mul_right_inj' ha).mp (add_left_cancel h)
 have hs:=e5 B (A.image f)
 rw[sum_image inj.injOn]at hs
 exact hs
lemma jv{ι κ:Type*}(I:Fg ι)(J:Fg κ)
  (A:ι→Fg ℝ)(B:κ→Fg ℝ)(a o:ι→κ→ℝ){L:ℝ}(hL:0≤L):
  L*(∑i∈I,∑j∈J,if a i j≠0∧L*(B j).card<(A i).card
   then∑x∈A i,((ay (B j) (o i j+a i j*x)).card:ℝ)else 0)≤
   (∑i∈I,((A i).card:ℝ))*(∑j∈J,((B j).card:ℝ)):=by
 rw[mul_sum,sum_mul]
 apply AC
 intro i _
 rw[mul_sum,mul_sum]
 apply AC
 intro j _
 split
 ·rename_i h
  have hs:(∑x∈A i,((ay (B j) (o i j+a i j*x)).card:ℝ))≤((B j).card:ℝ)^2:=by
   exact_mod_cast lK (A i) (B j) h.1 (o i j)
  nlinarith only[AE hs hL,
   H3 h.2.le (GE (B j).card)]
 ·simp only[mul_zero];positivity
lemma ed{κ:Type*}{P:Fg af}(hP:ai P)
  (J:Fg κ)(M:an)(D:κ→an)(B:κ→Fg ℝ)(z:af)
  {N:ℝ}(hN:0≤N)(hB:∀j∈J,((B j).card:ℝ)≤N)
  (dn:I0 (fun j=>(D j).line) (J:Set κ))
  (cU:∀j∈J,∀b∈B j,(D j).ck b∈P):
  (∑j∈J,if M.coeff (D j)=0 then((ay (B j) ((D j).aW z)).card:ℝ)else 0)≤N:=by
 by_cases h:∃j∈J,M.coeff (D j)=0∧(ay (B j) ((D j).aW z)).Nonempty
 ·obtain⟨j,hj,hz,qu⟩:=h
  rw[sum_eq_single j _ (fun hn=>(hn hj).elim),if_pos hz]
  ·exact(Nat.cast_le.mpr (CO (H4 ..))).trans (hB j hj)
  intro m hm IC
  by_cases hb:M.coeff (D m)=0
  ·have empty:ay (B m) ((D m).aW z)=∅:=by
    apply not_nonempty_iff_eq_empty.mp
    intro hn
    exact IC (an.eO hP D B J dn cU hm hj
     (an.gQ hb hz) z hn qu)
   simp[hb,empty]
  ·simp[hb]
 ·have hz (j) (hj:j∈J):(if M.coeff (D j)=0 then
    ((ay (B j) ((D j).aW z)).card:ℝ)else 0)=0:=by
   by_cases hb:M.coeff (D j)=0
   ·have Ax:ay (B j) ((D j).aW z)=∅:=
     not_nonempty_iff_eq_empty.mp (fun bO=>h ⟨j,hj,hb,bO⟩)
    simp[hb,Ax]
   ·simp[hb]
  rwa[sum_eq_zero hz]
lemma dQ{ι:Type*}(I:Fg ι)(D:ι→an)(A:ι→Fg ℝ)
  (rel:ι→ι→Prop)[DecidableRel rel]:(bL I D A rel:ℝ)=
  ∑i∈I,∑j∈I,if rel i j then∑t∈A i,
   ((ay (A j) ((D j).aW ((D i).ck t))).card:ℝ)else 0:=by
 simp only[bL,Nat.cast_sum,sum_filter,sum_product]
 apply Co rfl fun i _=>Co rfl fun j _=> ?_
 by_cases h:rel i j<;>simp[h]
lemma m8{ι:Type*}{P:Fg af}(hP:ai P)
  (I:Fg ι)(D:ι→an)(A:ι→Fg ℝ)
  (dn:I0 (fun i=>(D i).line) (I:Set ι))
  (cU:∀i∈I,∀b∈A i,(D i).ck b∈P)(L:ℕ){s:ℝ}(hs:0≤ s)
  (bound:∀i∈I,((A i).card:ℝ)≤ s):
  (L:ℝ)*bL I D A (fun i j=>(A j).card≤L*(A i).card)≤
    L*bL I D A (fun i j=>(A j).card≤L*(A i).card∧(A i).card≤L*(A j).card)+
    (∑i∈I,((A i).card:ℝ))^2+L*(∑i∈I,((A i).card:ℝ))*s:=by
 let n:=fun i=>(A i).card
 let C:=fun i j=>∑t∈A i,((ay (A j) ((D j).aW ((D i).ck t))).card:ℝ)
 let r:=fun i j=>n j≤L*n i
 let yN:=fun i j=>r i j∧r j i
 let tl:=fun i j=>(D i).coeff (D j)=0
 let yh:=fun i j=>¬tl i j∧¬r j i
 have c1 (i j):0≤C i j:=sum_nonneg fun _ _=>GE _
 have pt (i j):(if r i j then C i j else 0)≤(if yN i j then C i j else 0)+
   (if yh i j then C i j else 0)+(if tl i j then C i j else 0):=by
  by_cases h:r i j<;>by_cases h':r j i<;>by_cases p:tl i j
  all_goals simp[yN,yh,h,h',p,c1 i j]
 let M:=∑i∈I,(n i:ℝ)
 have w4:(∑i∈I,∑j∈I,if tl i j then C i j else 0)≤M*s:=by
  rw[show M*s=∑i∈I,(n i:ℝ)*s by simp[M,sum_mul]]
  apply AC
  intro i _
  have val (j):(if tl i j then C i j else 0)=
    ∑t∈A i,(if tl i j then((ay (A j) ((D j).aW ((D i).ck t))).card:ℝ)else 0):=by
   by_cases h:tl i j<;>simp[C,h]
  simp_rw[val]
  rw[sum_comm]
  simpa[n]using AC (fun t (_:t∈A i)=>
   ed hP I (D i) D A ((D i).ck t) hs bound dn cU)
 have yV:(L:ℝ)*(∑i∈I,∑j∈I,if yh i j then C i j else 0)≤M^2:=by
  have h:=jv I I A A (fun i j=>(D i).coeff (D j)) (fun i j=>(D i).offset (D j))
   (L:=(L:ℝ)) (GE L)
  have eq i j:yh i j↔(D i).coeff (D j)≠0∧(L:ℝ)*(A j).card<(A i).card:=by
   simp only[yh,tl,r,n,not_le,←Nat.cast_mul,Nat.cast_lt]
  simpa only[C,an.eY,eq,M,n,sq]using h
 have h:=AC fun i (_:i∈I)=>AC fun j (_:j∈I)=>pt i j
 simp only[IW]at h
 rw[dQ,dQ]
 change(L:ℝ)*(∑i∈I,∑j∈I,if r i j then C i j else 0)≤
  L*(∑i∈I,∑j∈I,if yN i j then C i j else 0)+M^2+L*M*s
 nlinarith only[AE h (GE L),yV,
  AE w4 (GE L)]
def dz{ι κ:Type*}(I:Fg ι)(J:Fg κ)
  (M:ι→an)(D:κ→an)(A:ι→Fg ℝ)(B:κ→Fg ℝ):ℝ:=
 ∑i∈I,∑x∈A i,∑j∈J,((ay (B j) ((D j).aW ((M i).ck x))).card:ℝ)
def dk{ι:Type*}(I:Fg ι)(M:ι→an):=
 (I×ˢ I).filter (fun p=>(M p.1).c9 (M p.2))
lemma jw{ι κ:Type*}{P:Fg af}(hP:ai P)
  (I:Fg ι)(J:Fg κ)(M:ι→an)(D:κ→an)
  (A:ι→Fg ℝ)(B:κ→Fg ℝ){N:ℝ}(hN:0≤N)
  (hA:∀i∈I,((A i).card:ℝ)≤N)(hB:∀j∈J,((B j).card:ℝ)≤N)
  (dn:I0 (fun j=>(D j).line) (J:Set κ))
  (cU:∀j∈J,∀b∈B j,(D j).ck b∈P):
  dz I J M D A B≤
   dg I J A B (fun i j=>(M i).coeff (D j)) (fun i j=>(M i).offset (D j))+
    I.card*N^2:=by
 let ro:=fun(i:ι) x (j:κ)=>((ay (B j) ((D j).aW ((M i).ck x))).card:ℝ)
 let iK:=fun(i:ι) (j:κ)=>(M i).coeff (D j)=0
 have one (i x):(∑j∈J,if iK i j then ro i x j else 0)≤N:=by
  exact ed hP J (M i) D B ((M i).ck x) hN hB dn cU
 let yW:=fun i x j=>if¬iK i j then ro i x j else 0
 have pd (i) (x):∑j∈J,ro i x j≤(∑j∈J,yW i x j)+N:=by
  have ID (j):ro i x j=yW i x j+(if iK i j then ro i x j else 0):=by
   by_cases he:iK i j<;>simp[yW,he]
  calc
   _=(∑j∈J,yW i x j)+∑j∈J,if iK i j then ro i x j else 0:=by
    rw[←IW];exact Co rfl (fun j _=>ID j)
   _≤_:=by linarith only[one i x]
 have yX (i):(∑x∈A i,∑j∈J,yW i x j)=∑j∈J,∑x∈A i,
   (if(M i).coeff (D j)≠0 then((ay (B j) ((M i).offset (D j)+(M i).coeff (D j)*x)).card:ℝ)else 0):=by
  rw[sum_comm]
  simp only[yW,iK,ro,an.eY,ne_eq]
 have pa (i) (hi:i∈I):(∑x∈A i,∑j∈J,ro i x j)≤
   (∑x∈A i,∑j∈J,yW i x j)+N^2:=by
  have h:=AC (fun x (_:x∈A i)=>pd i x)
  rw[IW,sum_const,IX]at h
  nlinarith only[h,H3 (hA i hi) hN]
 change(∑i∈I,∑x∈A i,∑j∈J,ro i x j)≤_
 apply(AC pa).trans_eq
 simp only[IW,yX,sum_const,IX,dg]
lemma gR{ι κ:Type*}{P:Fg af}(hP:ai P)
  (I:Fg ι)(J:Fg κ)(hi:I.Nonempty)(hj:J.Nonempty)
  (M:ι→an)(D:κ→an)(A:ι→Fg ℝ)(B:κ→Fg ℝ)
  (dn:I0 (fun j=>(D j).line) (J:Set κ))
  (cU:∀j∈J,∀b∈B j,(D j).ck b∈P){N k:ℝ}(hk:1≤k)
  (hs:16*(aK (2*k))^2≤N)(hq:2*k≤J.card)
  (hA:∀i∈I,((A i).card:ℝ)≤N)(hB:∀j∈J,((B j).card:ℝ)≤N)
  (bO:∀j∈J,(B j).Nonempty)
  (w9:4*(aK (2*k))^2*(dk I M).card≤(I.card:ℝ)^2)
  (es:N^2*I.card*J.card≤k*dz I J M D A B):
  (J.card:ℝ)≤8*(aK (2*k))^2*(1+(cK (2*k))^2)*
    (16*(aK (2*k))^2)^3:=by
 have sF:1≤2*k:=by linarith
 have hK:1≤aK (2*k):=by
  dsimp[aK]
  linarith only[one_le_pow₀ sF (n:=4)]
 have hN:0<N:=by nlinarith only[hs,one_le_pow₀ hK (n:=2)]
 have IE:=jw hP I J M D A B hN.le hA hB dn cU
 let a:=fun i j=>(M i).coeff (D j)
 let o:=fun i j=>(M i).offset (D j)
 have raw:N^2*I.card*J.card≤2*k*dg I J A B a o:=by
  have rv:=AE hq (show 0≤N^2*(I.card:ℝ) by positivity)
  have wH:=AE IE (show 0≤k by linarith)
  dsimp[a,o]
  nlinarith only[rv,wH,es]
 apply f3 (GE _) sF hK hs
 intro t ht
 apply gE I J hi hj A B a o (dk I M) hN sF hA hB bO raw w9 _ _ ht
 ·intro u hu hf
  have hn:¬(M u.1).c9 (M u.2):=fun h=>hf (rq.mpr ⟨hu,h⟩)
  obtain⟨v,w,hw⟩:=an.mr hn
  refine⟨v,w,fun j _=> ?_⟩
  simpa only[an.eY,o,a]using AP (D j).aW hw
 ·intro u hu hf j qu h hh jd hd eq x _ jr hr
  have hn:¬(M u.1).c9 (M u.2):=fun h=>hf (rq.mpr ⟨hu,h⟩)
  exact an.nK hP hn D B J dn cU qu hh jd hd eq x jr hr
lemma eb{ι:Type*}{I:Fg ι}{size:ι→ℕ}{i:ι}{g:ℕ}
  (hi:i∈bH I size g)(c1:0<size i):
  2^g≤ size i∧size i<2^(g+1):=by
 have eq:=(rq.mp hi).2
 rw[←eq]
 exact⟨Nat.pow_log_le_self _ c1.ne',Nat.lt_pow_succ_log_self Nat.one_lt_two _⟩
lemma tn{ι:Type*}(I:Fg ι)(size:ι→ℕ)(g:ℕ):
  (∑i∈bH I size g,(size i:ℝ))≤(bH I size g).card*(2:ℝ)^(g+1):=by
 have h (i) (hi:i∈bH I size g):(size i:ℝ)≤(2:ℝ)^(g+1):=by
  rw[←(rq.mp hi).2]
  exact_mod_cast(Nat.lt_pow_succ_log_self Nat.one_lt_two (size i)).le
 simpa using AC h
lemma iY{ι:Type*}(I:Fg ι)(M:ι→an)
  (size:ι→ℕ)(g:ℕ){N u e K:ℝ}(hK:0<K)(dq:8*K^2*e≤u)
  (hn:0≤N)(c1:∀i∈I,0<size i)
  (Ce:∀i∈I,(∑j∈I.filter (fun j=>(M i).c9 (M j)),(size j:ℝ))≤e*N)
  (Bb:u*N≤∑i∈bH I size g,(size i:ℝ)):
  4*K^2*(dk (bH I size g) M).card≤
   ((bH I size g).card:ℝ)^2:=by
 let G:=bH I size g
 let pa:=fun i=>G.filter (fun j=>(M i).c9 (M j))
 have Ef:=tn I size g
 change _≤(G.card:ℝ)*(2:ℝ)^(g+1)at Ef
 rw[pow_succ]at Ef
 have pd (i) (hi:i∈G):4*K^2*((pa i).card:ℝ)≤G.card:=by
  have qP j (hj:j∈pa i):(2:ℝ)^g≤ size j:=by
   have hG:=(rq.mp hj).1
   exact_mod_cast(eb hG (c1 j (rq.mp hG).1)).1
  have dh:pa i⊆I.filter (fun j=>(M i).c9 (M j)):=
   fun j hj=>rq.mpr ⟨(rq.mp (rq.mp hj).1).1,(rq.mp hj).2⟩
  have dU:=(AC qP).trans ((I5 dh
   (fun j _ _=>GE (size j))).trans (Ce i (rq.mp hi).1))
  rw[sum_const,IX]at dU
  apply(mul_le_mul_iff_left₀ (show(0:ℝ)<2^g by positivity)).mp
  nlinarith only[AE dU (show 0≤8*K^2 by positivity),
   H3 dq hn,Bb,Ef]
 have eq:(dk G M).card=∑i∈G,(pa i).card:=by
  rw[dk,card_eq_sum_ones,sum_filter,sum_product]
  apply Co rfl
  intro i _
  conv_rhs=>rw[show pa i=G.filter (fun j=>(M i).c9 (M j))from rfl,card_eq_sum_ones,sum_filter]
 rw[eq,Nat.cast_sum,mul_sum]
 simpa[sq]using AC pd
lemma ep{ι:Type*}(I:Fg ι)(size:ι→ℕ){g h d:ℕ}
  (hh:h≤g+d){N:ℝ}(mass:∑i∈I,(size i:ℝ)≤N)
  (c1:∀i∈I,0<size i):
  ((bH I size g).card:ℝ)*(2:ℝ)^(max g h+1)≤(2:ℝ)^(d+1)*N:=by
 let G:=bH I size g
 have u0:(2:ℝ)^(max g h+1)≤(2:ℝ)^(d+1)*2^g:=by
  rw[←pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  omega
 have pd (i) (hi:i∈G):(2:ℝ)^g≤ size i:=by
  exact_mod_cast(eb hi (c1 i (rq.mp hi).1)).1
 have dU:=(AC pd).trans ((I5 (H4 ..)
  (fun i _ _=>GE (size i))).trans mass)
 rw[sum_const,IX]at dU
 nlinarith only[AE u0 (GE G.card),
  AE dU (show(0:ℝ)≤2^(d+1) by positivity)]
def b6(k:ℝ):=
 8*(aK (2*k))^2*(1+(cK (2*k))^2)*(16*(aK (2*k))^2)^3
lemma iz{ι:Type*}{P:Fg af}(hP:ai P)
  (I:Fg ι)(D:ι→an)(A:ι→Fg ℝ)
  (dn:I0 (fun i=>(D i).line) (I:Set ι))
  (cU:∀i∈I,∀b∈A i,(D i).ck b∈P)
  {N δ u e s k:ℝ}(hN:0<N)(qt:0<δ)(hu:0<u)(hs:0≤ s)(hk:1≤k)
  {L d:ℕ}(hL:L≤2^d)(n5:8*(2*(d:ℝ)+1)*u≤δ)
  (rL:((2:ℝ)^(d+1))^2≤k*(δ*u^2/2))
  (mass:∑i∈I,((A i).card:ℝ)≤N)(maximum:∀i∈I,((A i).card:ℝ)≤ s)
  (nj:∀i∈I,16*(aK (2*k))^2≤((A i).card:ℝ))
  (dq:8*(aK (2*k))^2*e≤u)
  (rj:∀i∈I,(∑j∈I.filter (fun j=>(D i).c9 (D j)),((A j).card:ℝ))≤e*N)
  (pM:(b6 k+2*k)*s<u*N):
  (bL I D A (fun i j=>(A j).card≤L*(A i).card∧(A i).card≤L*(A j).card):ℝ)
    <δ*N^2:=by
 let size:=fun i=>(A i).card
 let rel:=fun i j=>size j≤L*size i∧size i≤L*size j
 let C:=fun i j=>∑t∈A i,((ay (A j) ((D j).aW ((D i).ck t))).card:ℝ)
 let w:=fun i j=>if rel i j then C i j else 0
 have hK:0<aK (2*k):=by dsimp[aK];positivity
 have c1 (i) (hi:i∈I):0<size i:=by
  have h:=nj i hi
  exact_mod_cast(show(0:ℝ)<(A i).card from(show 0<16*(aK (2*k))^2 by positivity).trans_le h)
 have Eg i j:0≤C i j:=sum_nonneg fun _ _=>GE _
 have Eh i j:C i j≤(size i:ℝ)*size j:=by
  have pt (t) (_:t∈A i):((ay (A j) ((D j).aW ((D i).ck t))).card:ℝ)≤(A j).card:=
   Nat.cast_le.mpr (CO (H4 ..))
  simpa only[C,size,sum_const,IX]using AC pt
 have wk i (_:i∈I) j (_:j∈I):w i j≤(size i:ℝ)*size j:=by
  dsimp only[w]
  split
  ·exact Eh i j
  ·positivity
 have vw i (_:i∈I) j (_:j∈I) (hn:¬(size i≤L*size j∧size j≤L*size i)):w i j=0:=by
  have hr:¬rel i j:=fun h=>hn ⟨h.2,h.1⟩
  simp only[w,hr,ite_false]
 by_contra! es
 have raw:δ*N^2≤∑i∈I,∑j∈I,w i j:=by
  apply es.trans_eq
  rw[dQ]
 obtain⟨g,h,gh,hg,mg,mh,fb⟩:=k0 I size w hN qt hu hL n5 mass wk vw raw
 let G:=bH I size g
 let H:=bH I size h
 let T:=(2:ℝ)^(max g h+1)
 have FR:G.Nonempty:=by
  by_contra! empty
  change u*N≤∑i∈G,(size i:ℝ)at mg
  rw[empty,sum_empty]at mg
  exact(mul_pos hu hN).not_ge mg
 have IF:H.Nonempty:=by
  by_contra! empty
  change u*N≤∑i∈H,(size i:ℝ)at mh
  rw[empty,sum_empty]at mh
  exact(mul_pos hu hN).not_ge mh
 have xv (i) (hi:i∈G):((A i).card:ℝ)≤T:=by
  have hh:=(eb hi (c1 _ (rq.mp hi).1)).2.le
  exact(show((A i).card:ℝ)≤(2:ℝ)^(g+1) by exact_mod_cast hh).trans
   (pow_le_pow_right₀ (by norm_num) (by omega:g+1≤ max g h+1))
 have Bc (i) (hi:i∈H):((A i).card:ℝ)≤T:=by
  have hh:=(eb hi (c1 _ (rq.mp hi).1)).2.le
  exact(show((A i).card:ℝ)≤(2:ℝ)^(h+1) by exact_mod_cast hh).trans
   (pow_le_pow_right₀ (by norm_num) (by omega:h+1≤ max g h+1))
 have hT:16*(aK (2*k))^2≤T:=by
  obtain⟨i,hi⟩:=FR
  exact(nj i (rq.mp hi).1).trans (xv _ hi)
 have tp:u*N≤(H.card:ℝ)*s:=by
  apply mh.trans
  simpa using AC (s:=H) (fun i hi=>maximum i (rq.mp hi).1)
 have yY:0≤b6 k:=by
  dsimp only[b6]
  positivity
 have FT:b6 k<H.card∧2*k≤H.card:=by
  constructor
  ·by_contra! hn
   nlinarith only[tp,pM,H3 hn hs,
    IR (show 0≤2*k by linarith) hs]
  ·by_contra! hn
   nlinarith only[tp,pM,H3 hn.le hs,IR yY hs]
 have Ei:(G.card:ℝ)*T≤(2:ℝ)^(d+1)*N:=ep I size hg mass c1
 have Ej:(H.card:ℝ)*T≤(2:ℝ)^(d+1)*N:=by
  simpa only[T,max_comm h g]using ep I size gh mass c1
 have yZ:(∑i∈G,∑j∈H,w i j)≤dz G H D D A A:=by
  apply AC
  intro i _
  conv_rhs=>rw[sum_comm]
  apply AC
  intro j _
  dsimp only[w]
  split<;>first | exact le_rfl | exact Eg i j
 have tO:T^2*G.card*H.card≤k*dz G H D D A A:=by
  have dE:=mul_le_mul Ei Ej (IR (GE _) (by dsimp[T];positivity))
   (show 0≤(2:ℝ)^(d+1)*N by positivity)
  nlinarith only[dE,H3 rL (sq_nonneg N),
   AE (fb.trans yZ) (show 0≤k by linarith)]
 have f:=iY I D size g hK dq hN.le c1 rj mg
 exact FT.1.not_ge (gR hP G H FR IF D D A A
  (dn.mono (H4 ..)) (fun i hi=>cU i (rq.mp hi).1)
  hk hT FT.2 xv Bc (fun i hi=>card_pos.mp (c1 i (rq.mp hi).1)) f tO)
lemma mb{N s M z L G one yN:ℝ}
  (hN:0<N)(hM:0≤M)(hm:M≤N)(hs:0≤ s)(hL:0<L)
  (hz:z*N^2≤G)(vN:80≤z*L)(y0:80*s≤z*N)
  (oD:G≤20*one)(Bd:L*one≤L*yN+M^2+L*M*s)
  (hd:yN<z/40*N^2):False:=by
 have hh:=AE (hz.trans oD) hL.le
 have IG:=pow_le_pow_left₀ hM hm 2
 have IH:=AE (H3 hm hs) hL.le
 have a6:=H3 vN (sq_nonneg N)
 have bt:=H3 y0 (IR hL.le hN.le)
 have fh:=mul_lt_mul_of_pos_left hd hL
 nlinarith only[hh,IG,IH,a6,bt,fh,Bd]
lemma jx{ι:Type*}{P:Fg af}(hP:ai P)
  (I:Fg ι)(D:ι→an)(A:ι→Fg ℝ)(aL:af→Option ι)
  (dn:I0 (fun i=>(D i).line) (I:Set ι))
  (cU:∀i∈I,∀b∈A i,(D i).ck b∈P)
  (rK:∀x∈P,∀i,aL x=some i→i∈I∧∃t∈A i,(D i).ck t=x)
  (v:af→ℝ→ℝ)(hv:∀x r,0≤v x r)(qA:∀x r,v x r≤1)
  (nP:∀x∈P,∀y∈P,v x (Do x y)≤(51/50:ℝ)*v y (Do y x))
  (ml:100*aq P (al P v (bx aL))≤
    aq P (al P v id))
  (qZ:100*(P.card+ah P)≤aq P (al P v id))
  {z u e s k:ℝ}(hN:0<P.card)(hz:0<z)(hu:0<u)(hs:0≤ s)(hk:1≤k)
  (q3:z*(P.card:ℝ)^2≤aq P (al P v id))
  {L d:ℕ}(hL:1≤L)(Ek:L≤2^d)(vN:80≤z*L)(y0:80*s≤z*P.card)
  (n5:8*(2*(d:ℝ)+1)*u≤z/40)(y1:((2:ℝ)^(d+1))^2≤k*(z/40*u^2/2))
  (mass:∑i∈I,((A i).card:ℝ)≤P.card)(maximum:∀i∈I,((A i).card:ℝ)≤ s)
  (nj:∀i∈I,16*(aK (2*k))^2≤((A i).card:ℝ))
  (dq:8*(aK (2*k))^2*e≤u)
  (rj:∀i∈I,(∑j∈I.filter (fun j=>(D i).c9 (D j)),((A j).card:ℝ))≤e*P.card)
  (pM:(b6 k+2*k)*s<u*P.card):False:=by
 have y2:=fy P I D A aL rK L hL v hv qA nP ml qZ
 have y3:=m8 hP I D A dn cU L hs maximum
 have w5:=iz hP I D A dn cU (by exact_mod_cast hN)
  (show 0<z/40 by positivity) hu hs hk Ek n5 y1 mass maximum nj dq rj pM
 exact mb (by exact_mod_cast hN)
  (sum_nonneg fun i (_:i∈I)=>GE (A i).card) mass hs
  (by exact_mod_cast(show 0<L by omega)) q3 vN y0 y2 y3 w5
def bU{ι:Type*}(P:Fg af)(g:af→Option ι):=
 (ax P).filter (dZ P g)
def fU(f:af→af→ℝ)(q:bs):=
 f q.2.1 q.2.2.1+f q.2.1 q.2.2.2+f q.2.2.1 q.2.2.2
lemma er{ι:Type*}(P:Fg af)(g:af→Option ι)
  (F:bs→ℝ):
  let U:=bU P g
  (∑q∈U,F q)=∑q∈U,F (q.1,q.2.2.1,q.2.1,q.2.2.2)∧
  (∑q∈U,F q)=∑q∈U,F (q.1,q.2.1,q.2.2.2,q.2.2.1):=by
 let s (q:bs):bs:=(q.1,q.2.2.1,q.2.1,q.2.2.2)
 let t (q:bs):bs:=(q.1,q.2.1,q.2.2.2,q.2.2.1)
 have Be (q) (hq:q∈bU P g):s q∈bU P g:=by
  obtain⟨hg,hu⟩:=rq.mp hq
  obtain⟨iA,h⟩:=rq.mp hg
  obtain⟨hx,ha,hb,hc⟩:=(by simpa only[If]using iA:
   q.1∈P∧q.2.1∈P∧q.2.2.1∈P∧q.2.2.2∈P)
  refine rq.mpr ⟨rq.mpr ⟨?_,h.oh⟩,?_⟩
  ·simpa only[s,If]using And.intro hx ⟨hb,ha,hc⟩
  ·simpa only[s,dZ,←h.cw.1]using hu
 have Bf (q) (hq:q∈bU P g):t q∈bU P g:=by
  obtain⟨hg,hu⟩:=rq.mp hq
  obtain⟨iA,h⟩:=rq.mp hg
  obtain⟨hx,ha,hb,hc⟩:=(by simpa only[If]using iA:
   q.1∈P∧q.2.1∈P∧q.2.2.1∈P∧q.2.2.2∈P)
  refine rq.mpr ⟨rq.mpr ⟨?_,h.kQ⟩,hu⟩
  simpa only[t,If]using And.intro hx ⟨ha,hc,hb⟩
 exact⟨sum_nbij' s s Be Be (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl),
  sum_nbij' t t Bf Bf (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)⟩
lemma ow(P:Fg af)(R t:ℝ)(K:ℕ)
  (f:af→af→ℝ)(hf:∀a b,0≤f a b)(DI:∀a b,f a b≤1):
  let L:=aM P R
  let g:=cV P L (bG P L t)
  (∑q∈bU P g,fU f q)≤
    3*(K*(∑a∈P,∑b∈P,f a b)+(cG P R t K).card):=by
 let L:=aM P R
 let g:=cV P L (bG P L t)
 let U:=bU P g
 let G:=ax P
 let low (a b:af):=au P (cD (a,b))≤K
 let w (q:bs):=f q.2.1 q.2.2.1
 let tP (q:bs):=if low q.2.1 q.2.2.1 then w q else 0
 have dU:∑q∈G,tP q≤K*(∑a∈P,∑b∈P,f a b):=by
  unfold G ax
  rw[sum_filter]
  simp only[sum_product]
  have pa (x a b):(∑c∈P,if aI P x a b c then tP (x,a,b,c)else 0)=
    (aP P x a b:ℝ)*(if low a b then f a b else 0):=by
   rw[←sum_filter];by_cases h:low a b<;>simp[tP,w,h,aP]
  simp_rw[pa]
  rw[sum_comm]
  conv_lhs=>enter [2,a];rw[sum_comm]
  simp_rw[←sum_mul,←Nat.cast_sum,mul_sum]
  apply AC fun a _=>AC fun b _=> ?_
  by_cases hl:low a b
  ·simp only[hl,ite_true];apply H3 _ (hf ..)
   exact_mod_cast(c8 P P a b).trans hl
  ·simp[hl,IR (GE K) (hf a b)]
 have hr:(∑q∈U,if low q.2.1 q.2.2.1 then(0:ℝ)else 1)=(cG P R t K).card:=by
  have El (q:bs):(if low q.2.1 q.2.2.1 then(0:ℝ)else 1)=
    (if¬low q.2.1 q.2.2.1 then 1 else 0):=by split<;>simp_all
  have Em:U.filter (fun q=>¬low q.2.1 q.2.2.1)=cG P R t K:=by
   ext q;simp[U,bU,cG,L,g,low,and_assoc]
  rw[←Em,←Finset.sum_boole]
  exact Co rfl fun q _=>El q
 have bound:∑q∈U,w q≤K*(∑a∈P,∑b∈P,f a b)+(cG P R t K).card:=by
  calc
   _≤∑q∈U,(tP q+if low q.2.1 q.2.2.1 then 0 else 1):=by
    apply AC;intro q _
    by_cases hl:low q.2.1 q.2.2.1<;>simp[tP,hl,w,DI]
   _=(∑q∈U,tP q)+(cG P R t K).card:=by rw[IW,hr]
   _≤_:=by
    apply add_le_add_left
    exact(I5 (H4 ..) (by intro q _ _;dsimp[tP,w];split<;>simp[hf])).trans dU
 have xw:=(er P g (fun q=>f q.2.1 q.2.2.2)).2
 have xx:=(er P g (fun q=>f q.2.2.1 q.2.2.2)).1
 change(∑q∈U,fU f q)≤_
 simp only[fU,IW]
 dsimp only at xw xx
 change(∑q∈U,f q.2.1 q.2.2.1)≤_ at bound
 linarith only[bound,xw,xx]
lemma pN(P:Fg af)(i:Fin 3)(f:af→af→ℝ)(hf:∀x a,0≤f x a):
  (∑q∈ax P,f q.1 (bS q i.succ))≤2*∑x∈P,∑a∈P,f x a:=by
 let G:=ax P
 have all:bU P (fun _=>(none:Option Unit))=G:=by
  ext q;simp[bU,dZ,a9,G]
 have y4:(∑q∈G,f q.1 q.2.1)≤2*∑x∈P,∑a∈P,f x a:=by
  unfold G ax;rw[sum_filter];simp only[sum_product,mul_sum]
  apply AC fun x _=>AC fun a _=> ?_
  have pa (b):(∑c∈P,if aI P x a b c then f x a else 0)=(aP P x a b:ℝ)*f x a:=by
   rw[←sum_filter,sum_const,IX];rfl
  simp_rw[pa,←sum_mul,←Nat.cast_sum,cf]
  split<;>simp[hf]
 have bt:=(er P (fun _=>(none:Option Unit)) (fun q=>f q.1 q.2.2.1)).1
 have fh:=(er P (fun _=>(none:Option Unit)) (fun q=>f q.1 q.2.2.2)).2
 dsimp only at bt fh;rw[all]at bt fh
 fin_cases i
 ·exact y4
 ·exact bt.trans_le y4
 ·exact(fh.trans bt).trans_le y4
end
section
open Classical Filter Finset MeasureTheory
open scoped BoundedContinuousFunction Topology
lemma aA.da{P:ℕ→Fg af}(h:aA P){φ:ℕ→ℕ}
  (gl:Te φ AB AB):aA (P∘φ):=
 ⟨fun n=>h.lB (φ n),h.d9.comp gl,h.d8.comp gl⟩
lemma aA.ic{P:ℕ→Fg af}(h:aA P):
  Te (fun n=>((ax (P n)).card:ℝ)/(2*((P n).card:ℝ)^2)) AB (𝓝 1):=by
 have rJ:Te (fun n=>((P n).card:ℝ)) AB AB:=tendsto_natCast_atTop_atTop.comp h.d9
 have ta:=((tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_inv_atTop_zero.comp rJ)).sub h.d8
 simp only[sub_zero]at ta
 apply ta.congr'
 filter_upwards [h.d9.eventually_ge_atTop 1]with n hn
 have hp:((P n).card:ℝ)≠0:=(Nat.cast_pos.mpr hn).ne'
 rw[kR,f8,cR]
 dsimp only[Function.comp_apply]
 field_simp
lemma fA{X:Type*}[MetricSpace X][Ma X][BorelSpace X]
  (μ ν:Me X)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
  (h:∀f:X→ᵇ ℝ,(∀x,0≤f x)→(∫x,f x∂μ)≤∫x,f x∂ν):μ=ν:=by
 apply ext_of_forall_integral_eq_of_IsFiniteMeasure
 have all (f:X→ᵇ ℝ):(∫x,f x∂μ)≤∫x,f x∂ν:=by
  have le:=h (f+BoundedContinuousFunction.const X ‖f‖) (fun x=>by
   change 0≤f x+ ‖f‖;linarith only[(abs_le.mp (f.norm_coe_le_norm x)).1])
  change(∫x,f x+ ‖f‖ ∂μ)≤∫x,f x+ ‖f‖ ∂ν at le
  rw[integral_add (f.integrable μ) (integrable_const _),integral_add (f.integrable ν) (integrable_const _)]at le
  simpa using le
 intro f
 have neg:=all (-f)
 change(∫x,-(f x)∂μ)≤∫x,-(f x)∂ν at neg
 rw[integral_neg,integral_neg]at neg
 exact le_antisymm (all f) (neg_le_neg_iff.mp neg)
lemma jy{X Ω:Type*}[MetricSpace X][Ma X]
  [BorelSpace X][Se X][TopologicalSpace Ω][Ma Ω]
  [BorelSpace Ω][MeasurableSingletonClass Ω]
  {P:ℕ→Fg af}(cn:aA P)(bO:∀n,(P n).Nonempty)
  (q5:∀n,(ax (P n)).Nonempty)(g:ℕ→af→X)(attr:ℕ→bs→Ω)
  (dm:Fin 4→C(Ω,X))
  (mQ:∀n q,q∈ax (P n)→∀i,dm i (attr n q)=g n (bS q i))
  (μ:Pr X)(ν:Pr Ω)
  (ck:Te (fun n=>ak (P n) (bO n) (g n)) AB (𝓝 μ))
  (sample:Te (fun n=>ak (ax (P n)) (q5 n) (attr n)) AB (𝓝 ν))
  (i:Fin 3):MeasurePreserving (fun z=>(dm 0 z,dm i.succ z)) (ν:Me Ω) ((μ:Me X).prod μ):=by
 let ov:=(dm 0).prodMk (dm i.succ)
 have hc:=ov.continuous
 refine⟨hc.measurable,?_⟩
 change Measure.map ov (ν:Me Ω)=_
 have IJ:IsProbabilityMeasure (Measure.map ov (ν:Me Ω)):=(Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).mpr inferInstance
 apply fA
 intro f hf
 rw[integral_map hc.measurable.aemeasurable f.continuous.aestronglyMeasurable]
 let Q n:=ak (ax (P n)) (q5 n) (attr n)
 let m n:ℝ:=(P n).card
 let r n:=((ax (P n)).card:ℝ)/(2*(m n)^2)
 let S n:=ak (P n) (bO n) (g n)
 have En:=ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp sample (f.compContinuous ov)
 have prod:=ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (ck.prodMk_nhds ck)
 have Eo:=ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp prod f
 have H (n:ℕ):r n*(∫z,(f.compContinuous ov) z∂(Q n:Me Ω))≤
   ∫z,f z∂((S n:Me X).prod (S n:Me X)):=by
  dsimp only[S,Q]
  rw[aZ,dW]
  have hq:((ax (P n)).card:ℝ)≠0:=(Nat.cast_pos.mpr (q5 n).card_pos).ne'
  have hm:0< m n:=Nat.cast_pos.mpr (bO n).card_pos
  have eq:∑q∈ax (P n),(f.compContinuous ov) (attr n q)=
    ∑q∈ax (P n),f (g n q.1,g n (bS q i.succ)):=by
   apply Co rfl;intro q hq
   change f (dm 0 (attr n q),dm i.succ (attr n q))=_
   rw[mQ n q hq 0,mQ n q hq i.succ];rfl
  rw[eq]
  have le:=pN (P n) i (fun x a=>f (g n x,g n a)) (fun x a=>hf _)
  dsimp only[r]
  change _≤_/(m n)^2
  field_simp
  nlinarith only[le,H3 le (sq_nonneg (m n))]
 have hl:=le_of_tendsto_of_tendsto' (cn.ic.mul En) Eo H
 simpa[ov]using hl
lemma e8{X:Type*}[MetricSpace X][Ma X]
  [BorelSpace X][Se X][CompactSpace X]
  {P:ℕ→Fg af}(cn:aA P)(bO:∀n,(P n).Nonempty)
  (q5:∀n,(ax (P n)).Nonempty)(g:ℕ→af→X)(μ:Pr X)
  (ck:Te (fun n=>ak (P n) (bO n) (g n)) AB (𝓝 μ)):
  ∃(φ:ℕ→ℕ) (ν:Pr (Fin 4→X)),StrictMono φ∧
   Te (fun n=>ak (ax (P (φ n))) (q5 (φ n))
      (fun q i=>g (φ n) (bS q i))) AB (𝓝 ν)∧
   ∀i:Fin 3,MeasurePreserving (fun z:Fin 4→X=>(z 0,z i.succ)) (ν:Me (Fin 4→X)) ((μ:Me X).prod μ):=by
 let attr n (q:bs) (i:Fin 4):=g n (bS q i)
 obtain⟨ν,φ,gl,hw⟩:=CompactSpace.tendsto_subseq (fun n=>ak (ax (P n)) (q5 n) (attr n))
 refine⟨φ,ν,gl,hw,?_⟩
 exact jy (cn.da gl.tendsto_atTop) (fun n=>bO (φ n))
  (fun n=>q5 (φ n)) (fun n=>g (φ n)) (fun n=>attr (φ n))
  (fun i=>⟨fun z=>z i,continuous_apply _⟩) (fun _ _ _ _=>rfl) μ ν
  (ck.comp gl.tendsto_atTop) hw
end
section
open AffineSubspace Classical Filter Finset
open scoped Topology
lemma ie(P:Fg af)(a b:af):
  au P line[ℝ,a,b]≤c4 P:=by
 let S:=P.filter (fun z=>z∈line[ℝ,a,b])
 have hs:Collinear ℝ (S:Set af):=by
  rw[collinear_iff_exists_forall_eq_smul_vadd]
  refine⟨a,b -ᵥ a,?_⟩
  intro p hp
  obtain⟨r,hr⟩:=mem_affineSpan_pair_iff_exists_lineMap_eq.mp (rq.mp hp).2
  exact⟨r,hr.symm⟩
 exact le_sup (s:=P.powerset.filter (fun T:Fg af=>Collinear ℝ (T:Set af)))
  (f:=card) (rq.mpr ⟨mem_powerset.mpr (H4 ..),hs⟩)
lemma aA.m9{P:ℕ→Fg af}(h:aA P)
  {δ e:ℝ}(qt:0<δ)(he:0<e):
  ∃K:ℕ,∃c:ℝ,0<c∧∀ᶠ n in AB,
   ((cG (P n) (c*((P n).card:ℝ)^(2/3:ℝ)) (e*(P n).card) K).card:ℝ)≤δ*((P n).card:ℝ)^2:=by
 obtain⟨K,_,c,hc,N,hN⟩:=gf (show 0<δ/3 by positivity)
 obtain⟨M,hM⟩:=g9 hc (show 0<δ/24 by positivity)
 refine⟨K,c,hc,?_⟩
 filter_upwards [h.d9.eventually_ge_atTop N,h.d9.eventually_ge_atTop M,
  h.d9.eventually_ge_atTop 1,h.lC.eventually_lt_const (show 0<e*δ/3 by positivity)]with n hn hm iB hs
 let S:=P n
 let m:ℝ:=S.card
 let R:=c*m^(2/3:ℝ)
 let L:=aM S R
 let V:=dD S L (e*m)
 have qC:0< m:=Nat.cast_pos.mpr iB
 have s:(c4 S:ℝ)≤e*δ/3*m:=((div_lt_iff₀ qC).mp hs).le
 have r9:e*(V.card:ℝ)≤1:=by
  have hh:=m7 S L (e*m)
  change(e*m)*V.card≤ m at hh
  apply(mul_le_mul_iff_left₀ qC).mp
  nlinarith only[hh]
 have dq:aS S S (bW S K R)≤δ/3*m^2:=hN S hn (h.lB n)
 have y5:((aQ S L).card:ℝ)≤δ/24*m:=hM S hm
 have bound:=nL (h.lB n) R (e*m) K (c4 S) (fun a b _=>ie S a b)
 have rj:(V.card:ℝ)*c4 S≤δ/3*m:=by
  calc
   _≤V.card*(e*δ/3*m):=AE s (by positivity)
   _=(e*V.card)*(δ/3*m):=by ring
   _≤_:=by simpa only[one_mul]using H3 r9 (show 0≤δ/3*m by positivity)
 change _≤aS S S (bW S K R)+8*m*(aQ S L).card+m*V.card*c4 S at bound
 change((cG S R (e*m) K).card:ℝ)≤δ*m^2
 nlinarith only[bound,dq,AE y5 qC.le,AE rj qC.le]
lemma aA.pO{P:ℕ→Fg af}(h:aA P)
  {c:ℝ}(hc:0<c)(b:ℝ):
  ∀ᶠ n in AB,∀l∈aM (P n) (c*((P n).card:ℝ)^(2/3:ℝ)),
   b≤(a5 (P n) (aM (P n) (c*((P n).card:ℝ)^(2/3:ℝ))) l).card:=by
 let C:=160^3*(1/c^3+1/c)
 have hC:0<C:=by dsimp[C];positivity
 let r (n:ℕ):=((P n).card:ℝ)^(1/3:ℝ)
 have rJ:Te r AB AB:=(tendsto_rpow_atTop (by norm_num:(0:ℝ)<1/3)).comp
  (tendsto_natCast_atTop_atTop.comp h.d9)
 filter_upwards [rJ.eventually_ge_atTop 1,rJ.eventually_ge_atTop (80/c),
  rJ.eventually_ge_atTop ((C+|b|)/c),h.d9.eventually_ge_atTop 1]with n a6 bt fh hn l hl
 let m:ℝ:=(P n).card
 let L:=aM (P n) (c*m^(2/3:ℝ))
 have iB:1≤ m:=by dsimp[m];exact_mod_cast hn
 have eq:(r n)^2=m^(2/3:ℝ):=by
  dsimp[r,m];rw[←Real.rpow_mul_natCast (by positivity)];norm_num
 have Bg:=(div_le_iff₀ hc).mp bt
 have Bh:=(div_le_iff₀ hc).mp fh
 have vN:80≤c*m^(2/3:ℝ):=by
  rw[←eq];nlinarith only[Bg,AE (le_self_pow₀ a6 (by decide:2≠0)) hc.le]
 have HL:(L.card:ℝ)≤C*r n:=iG (P n) hc iB vN
 have y3:=jX (P:=P n) (dL (P n) _) hl
 have pe:=(rq.mp hl).2
 change c*m^(2/3:ℝ)≤(au (P n) l:ℝ)at pe
 have Bi:(au (P n) l:ℝ)≤(a5 (P n) L l).card+(L.card:ℝ):=by exact_mod_cast y3
 rw[←eq]at pe
 change b≤((a5 (P n) L l).card:ℝ)
 nlinarith only[pe,Bi,HL,H3 Bh (zero_le_one.trans a6),
  AE a6 (abs_nonneg b),le_abs_self b]
lemma kZ{z:ℝ}(hz:0<z):
  ∃(L d:ℕ) (u k e α:ℝ),1≤L∧L≤2^d∧80≤z*L∧0<u∧1≤k∧0<e∧0<α∧
   8*(2*(d:ℝ)+1)*u≤z/40∧((2:ℝ)^(d+1))^2≤k*(z/40*u^2/2)∧
   8*(aK (2*k))^2*e≤u∧80*α≤z∧(b6 k+2*k)*α≤u:=by
 obtain⟨L,hL⟩:=exists_nat_gt (80/z)
 have Ep:0<L:=by exact_mod_cast(show 0<(L:ℝ)from(show 0<80/z by positivity).trans hL)
 let u:=(z/40)/(8*(2*(L:ℝ)+1))
 have hu:0<u:=by dsimp[u];positivity
 let k:=max 1 (((2:ℝ)^(L+1))^2/(z/40*u^2/2))
 have hk:1≤k:=le_max_left ..
 have sF:0<k:=zero_lt_one.trans_le hk
 let D:=8*(aK (2*k))^2
 have hD:0<D:=by dsimp[D,aK];positivity
 let A:=b6 k+2*k
 have hA:0<A:=by dsimp[A,b6,aK];positivity
 let α:=min (z/80) (u/A)
 have uL:0<α:=lt_min (by positivity) (by positivity)
 have pow (n:ℕ):n≤2^n:=by induction n with
  | zero=>decide
  | succ n ih=>rw[pow_succ];have:=pow_pos (by decide:0<(2:ℕ)) n;omega
 refine⟨L,L,u,k,u/D,α,Ep,pow L,?_,hu,hk,by positivity,uL,?_,?_,?_,?_,?_⟩
 ·have hh:=(div_lt_iff₀ hz).mp hL;linarith only[hh]
 ·dsimp[u];rw[mul_div_cancel₀ _ (by positivity:(8*(2*(L:ℝ)+1))≠0)]
 ·exact(div_le_iff₀ (by positivity)).mp (le_max_right ..)
 ·change D*(u/D)≤u;rw[mul_div_cancel₀ _ hD.ne']
 ·have hh:α≤z/80:=min_le_left ..;linarith
 ·have hh:=(le_div_iff₀ hA).mp (show α≤u/A from min_le_right ..);linarith only[hh]
lemma aA.na{P:ℕ→Fg af}(h:aA P)
  {z:ℝ}(hz:0<z):∃e:ℝ,0<e∧∀c:ℝ,0<c→∀ᶠ n in AB,
  let S:=P n
  let m:ℝ:=S.card
  let nZ:=aM S (c*m^(2/3:ℝ))
  let aL:=cV S nZ (bG S nZ (e*m))
  ∀(v:af→ℝ→ℝ),(∀x r,0≤v x r)→(∀x r,v x r≤1)→
   (∀x∈S,∀y∈S,v x (Do x y)≤(51/50:ℝ)*v y (Do y x))→
   z*m^2≤aq S (al S v id)→
   aq S (al S v id)<
      100*aq S (al S v (bx aL)):=by
 obtain⟨L,d,u,k,e,α,hL,Ek,vN,hu,hk,he,IK,tE,Er,ik,y6,y7⟩:=kZ hz
 refine⟨e,he,?_⟩;intro c hc
 have rJ:Te (fun n=>((P n).card:ℝ)) AB AB:=tendsto_natCast_atTop_atTop.comp h.d9
 filter_upwards [h.pO hc (16*(aK (2*k))^2),
  h.lC.eventually_lt_const IK,h.d8.eventually_lt_const (show 0<z/200 by positivity),
  rJ.eventually_ge_atTop (200/z),h.d9.eventually_ge_atTop 1]with n mv nO wv hg c1
 dsimp only
 let S:=P n
 let m:ℝ:=S.card
 let nZ:=aM S (c*m^(2/3:ℝ))
 let I:=bG S nZ (e*m)
 let A:=cO S nZ
 let s:ℝ:=c4 S
 have tg:0< m:=Nat.cast_pos.mpr c1
 have hs:0≤ s:=GE _
 have vW:s<α*m:=(div_lt_iff₀ tg).mp nO
 have y8:200≤ m*z:=(div_le_iff₀ hz).mp hg
 have mx:ah S<z/200*m^2:=(div_lt_iff₀ (sq_pos_of_pos tg)).mp wv
 have ox:=dL S (c*m^(2/3:ℝ))
 have sub:I⊆nZ:=H4 ..
 have dn:I0 (fun i=>(an.kd i).line) (I:Set bb):=by
  intro i hi j hj eq
  dsimp only at eq
  rwa[an.fM ox (sub hi),an.fM ox (sub hj)]at eq
 have tQ (i) (hi:i∈I):(A i).card=(a5 S nZ i).card:=gz ox (sub hi)
 have mass:∑i∈I,((A i).card:ℝ)≤ m:=by
  have hm:=eP S nZ sub
  have e':∑i∈I,(A i).card=∑i∈I,(a5 S nZ i).card:=Co rfl tQ
  dsimp only[m]
  exact_mod_cast e'▸hm
 have maximum (i) (hi:i∈I):((A i).card:ℝ)≤ s:=by
  obtain⟨a,b,_,eq⟩:=ox i (sub hi)
  rw[tQ i hi]
  have pl:(a5 S nZ i).card≤au S i:=CO sdiff_subset
  dsimp only[s]
  exact_mod_cast pl.trans (eq▸ie S a b)
 have nj (i) (hi:i∈I):16*(aK (2*k))^2≤((A i).card:ℝ):=by rw[tQ i hi];exact mv i (sub hi)
 have y9:0<b6 k+2*k:=by
  have sF:0<k:=zero_lt_one.trans_le hk
  dsimp[b6,aK];positivity
 have pM:(b6 k+2*k)*s<u*m:=
  (mul_lt_mul_of_pos_left vW y9).trans_le (by nlinarith only[H3 y7 tg.le])
 intro v hv qA nP q3
 by_contra! ml
 have qZ:100*(m+ah S)≤aq S (al S v id):=by
  apply le_trans _ q3
  nlinarith only[mx,H3 y8 tg.le]
 exact jx (h.lB n) I an.kd A _ dn
  (fun i hi _ hb=>lI ox (sub hi) hb)
  (fun _ _ _ ha=>jW ox sub ha)
  v hv qA nP ml qZ c1 hz hu hs hk q3 hL Ek vN
  (by nlinarith only[vW,H3 y6 tg.le])
  tE Er mass maximum nj ik (fun _ hi=>ju ox (e*m) hi) pM
end
section
open Classical Filter Finset MeasureTheory
open scoped BoundedContinuousFunction NNReal Topology
def bo{X:Type*}(E:Set (X×X))(q:Fin 4→X):=
 (q 1,q 2)∈E∨(q 1,q 3)∈E∨(q 2,q 3)∈E
lemma qm{X:Type*}[PseudoMetricSpace X][Ma X]
  [OpensMeasurableSpace X](μ:Me X)[I4 μ]{E:Set X}
  (hE:IsClosed E)(null:μ E=0){ε:ℝ}(rr:0<ε):
  ∃f:X→ᵇ ℝ,(∀x,0≤f x)∧(∀x,f x≤1)∧(∀x∈E,f x=1)∧∫x,f x∂μ<ε:=by
 let d (n:ℕ):ℝ:=1/(n+1)
 have gk n:0<d n:=by dsimp[d];positivity
 have ta:=tendsto_integral_thickenedIndicator_of_isClosed μ hE gk tendsto_one_div_add_atTop_nhds_zero_nat
 have zero:μ.real E=0:=by simp[Measure.real_def,null]
 obtain⟨n,hn⟩:=(ta.eventually_lt_const (zero▸rr)).exists
 let f:=thickenedIndicator (gk n) E
 have le (x:X):((f x:ℝ≥0):ℝ)≤1:=by exact_mod_cast thickenedIndicator_le_one (gk n) E x
 exact⟨BoundedContinuousFunction.mkOfBound ⟨fun x=>(f x:ℝ),NNReal.continuous_coe.comp f.continuous⟩
  1 (fun x y=>by change Do (f x:ℝ) (f y:ℝ)≤1;rw[Real.dist_eq,abs_le];constructor<;>linarith[le x,le y,NNReal.coe_nonneg (f x),NNReal.coe_nonneg (f y)]),
  fun x=>NNReal.coe_nonneg _,le,fun x hx=>by change((f x:ℝ≥0):ℝ)=1;simp[f,thickenedIndicator_one (gk n) E hx],hn⟩
lemma pP{P:ℕ→Fg af}(h:aA P):
  ∀ᶠ n in AB,((P n).card:ℝ)^2≤(ax (P n)).card∧
   ((ax (P n)).card:ℝ)≤2*((P n).card:ℝ)^2:=by
 filter_upwards [h.d9.eventually_ge_atTop 4,h.d8.eventually_lt_const (by norm_num:(0:ℝ)<1/4)]with n hn he
 let S:=P n
 let m:ℝ:=S.card
 have H:4≤ m:=by dsimp[m,S];exact_mod_cast hn
 have hp:0< m:=by linarith only[H]
 have en:0≤ah S:=sum_nonneg fun _ _=>sum_nonneg fun _ _=>by split<;>norm_num
 have mx:ah S<1/4*m^2:=(div_lt_iff₀ (sq_pos_of_pos hp)).mp he
 have hc:((ax S).card:ℝ)=2*(m*(m-1)-ah S):=(kR S).trans (f8 S)
 change m^2≤(ax S).card∧((ax S).card:ℝ)≤2*m^2
 constructor<;>nlinarith only[hc,en,mx,hp,H3 H hp.le]
lemma d0{X Ω:Type*}[MetricSpace X][Ma X]
  [BorelSpace X][Se X][TopologicalSpace Ω][Ma Ω]
  [BorelSpace Ω][MeasurableSingletonClass Ω]
  {P:ℕ→Fg af}(cn:aA P)(bO:∀n,(P n).Nonempty)
  (q5:∀n,(ax (P n)).Nonempty)(g:ℕ→af→X)(attr:ℕ→bs→Ω)
  (dm:Fin 4→C(Ω,X))
  (mQ:∀n q,q∈ax (P n)→∀i,dm i (attr n q)=g n (bS q i))
  (μ:Pr X)(ν:Pr Ω)
  (ck:Te (fun n=>ak (P n) (bO n) (g n)) AB (𝓝 μ))
  (sample:Te (fun n=>ak (ax (P n)) (q5 n) (attr n)) AB (𝓝 ν))
  (E:Set (X×X))(mT:IsClosed E)(null:((μ:Me X).prod μ) E=0)
  (W:Ω→ᵇ ℝ)(Es:∀z,0≤W z)(Et:∀z,W z≤1)
  (v:ℕ→af→ℝ→ℝ)(Eu:∀n x r,0≤v n x r)(Ev:∀n x r,v n x r≤1)
  (swap:∀n,∀x∈P n,∀y∈P n,v n x (Do x y)≤(51/50:ℝ)*v n y (Do y x))
  (fb:∀n q,q∈ax (P n)→W (attr n q)=v n q.1 (Do q.1 q.2.1))
  (eE:0<∫z,W z∂(ν:Me Ω))
  (rM:∫z,(if bo E (fun i=>dm i z)then 0 else W z)∂(ν:Me Ω)<
    (∫z,W z∂(ν:Me Ω))/1000):False:=by
 let Z:=∫z,W z∂(ν:Me Ω)
 let z:=Z/4
 let δ:=Z/10000
 have hz:0<z:=by dsimp[z,Z];positivity
 have qt:0<δ:=by dsimp[δ,Z];positivity
 obtain⟨e,he,oD⟩:=cn.na hz
 obtain⟨K,c,hc,mx⟩:=cn.m9 qt he
 obtain⟨f,xA,IL,IM,Ew⟩:=qm ((μ:Me X).prod μ) mT null
  (show 0<δ/((K:ℝ)+1) by positivity)
 let qa (i j:Fin 4):=f.compContinuous ((dm i).prodMk (dm j))
 let rk:=qa 1 2+qa 1 3+qa 2 3
 let ig:=(0:Ω→ᵇ ℝ)⊔(W-rk)
 have sw (y:Ω):0≤rk y:=by
  change 0≤f (_,_)+f (_,_)+f (_,_);exact add_nonneg (add_nonneg (xA _) (xA _)) (xA _)
 have Bj y (h:bo E (fun i=>dm i y)):1≤rk y:=by
  change 1≤f (_,_)+f (_,_)+f (_,_)
  rcases h with h|h|h<;>linarith only[IM _ h,xA (dm 1 y,dm 2 y),xA (dm 1 y,dm 3 y),xA (dm 2 y,dm 3 y)]
 let t7:={y | bo E (fun i=>dm i y)}
 have Ex:Ms t7:=by
  exact((mT.preimage ((dm 1).continuous.prodMk (dm 2).continuous)).union
   ((mT.preimage ((dm 1).continuous.prodMk (dm 3).continuous)).union
   (mT.preimage ((dm 2).continuous.prodMk (dm 3).continuous)))).measurableSet
 have vv:∫y,ig y∂(ν:Me Ω)<Z/1000:=by
  apply lt_of_le_of_lt _ rM
  have yq:Integrable (fun y=>if y∈t7 then 0 else W y) (ν:Me Ω):=
   Integrable.piecewise Ex (integrableOn_zero) (W.integrable _).integrableOn
  apply integral_mono (ig.integrable _) yq
  intro y
  change max 0 (W y-rk y)≤ if y∈t7 then 0 else W y
  split
  ·rename_i hh;exact max_le le_rfl (sub_nonpos.mpr ((Et y).trans (Bj y hh)))
  ·exact max_le (Es y) (sub_le_self _ (sw y))
 have prod:=ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (ck.prodMk_nhds ck)
 have vX:=ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp prod f
 have xB:=ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp sample
 have Ey:Z/2<Z:=by dsimp[Z];linarith only[eE]
 have wN:=(xB ig).eventually_lt_const vv
 suffices go:∀ᶠ _n:ℕ in AB,False by exact go.exists.choose_spec
 filter_upwards [oD c hc,mx,pP cn,vX.eventually_lt_const Ew,
  (xB W).eventually_const_lt Ey,wN]with n dH pe card product tj FU
 let S:=P n
 let G:=ax S
 let m:ℝ:=S.card
 let Q:ℝ:=G.card
 let F (a b:af):=f (g n a,g n b)
 let R:=c*m^(2/3:ℝ)
 let L:=aM S R
 let aL:=cV S L (bG S L (e*m))
 let U:=bU S aL
 let k2:=aq S (al S (v n) id)
 let iK:=aq S (al S (v n) (bx aL))
 have tg:0< m:=Nat.cast_pos.mpr (bO n).card_pos
 have Bk:0<Q:=Nat.cast_pos.mpr (q5 n).card_pos
 have Ez:∑q∈G,W (attr n q)=2*k2:=
  (Co rfl fun q hq=>fb n q hq).trans (ks S (v n))
 have EA:∑q∈U,W (attr n q)=2*iK:=by
  rw[←iw]
  unfold U bU;rw[sum_filter]
  apply Co rfl;intro q hq;rw[fb n q hq]
  by_cases hh:(a9 aL (br S q.1 (Do q.1 q.2.1))).Nonempty<;>simp[dZ,hh]
 have vY:z*m^2≤k2:=by
  rw[aZ]at tj
  have h':=(lt_div_iff₀ Bk).mp tj
  change Z/2*Q<_ at h'
  rw[Ez]at h'
  change m^2≤Q∧Q≤2*m^2 at card
  dsimp only[z];nlinarith only[h',AE card.1 (show 0≤Z by positivity)]
 have neg:k2<100*iK:=dH (v n) (Eu n) (Ev n) (swap n) vY
 have rt:(∑q∈G,ig (attr n q))<Z/1000*Q:=by
  rw[aZ]at FU;exact(div_lt_iff₀ Bk).mp FU
 have fp:(K:ℝ)*(∑a∈S,∑b∈S,F a b)≤δ*m^2:=by
  change(∫z,f z∂((ak S (bO n) (g n):Me X).prod (ak S (bO n) (g n):Me X)))<_ at product
  rw[dW]at product
  have pp:(∑a∈S,∑b∈S,F a b)/m^2<δ/((K:ℝ)+1):=product
  have h':=(div_lt_div_iff₀ (sq_pos_of_pos tg) (by positivity:0<(K:ℝ)+1)).mp pp
  have gk:0≤∑a∈S,∑b∈S,F a b:=sum_nonneg fun _ _=>sum_nonneg fun _ _=>xA _
  nlinarith only[h',gk]
 have hu:=ow S R (e*m) K F (fun _ _=>xA _) (fun _ _=>IL _)
 change(∑q∈U,fU F q)≤3*(_+_)at hu
 have tb:(∑q∈U,W (attr n q))≤(∑q∈G,ig (attr n q))+∑q∈U,fU F q:=by
  have sub:U⊆G:=H4 ..
  have Bl:(∑q∈U,ig (attr n q))≤∑q∈G,ig (attr n q):=
   I5 sub (fun q _ _=>show 0≤ ig (attr n q)from le_max_left ..)
  apply le_trans _ (add_le_add_left Bl _)
  rw[←IW];apply AC;intro q hq
  have cq:=mQ n q (rq.mp hq).1
  have val:rk (attr n q)=fU F q:=by
   change f (_,_)+f (_,_)+f (_,_)=_
   simp only[cq];rfl
  change W _≤ max 0 (W _-rk _)+_
  rw[←val];linarith only[le_max_right 0 (W (attr n q)-rk (attr n q))]
 rw[EA]at tb
 change((cG S R (e*m) K).card:ℝ)≤δ*m^2 at pe
 change m^2≤Q∧Q≤2*m^2 at card
 dsimp only[δ,z]at pe fp vY
 nlinarith only[neg,vY,rt,tb,hu,fp,pe,AE card.2 (show 0≤Z by positivity)]
end
section
open Classical Filter Finset ao MeasureTheory
open scoped BoundedContinuousFunction Topology
def nb(x:ag):ℝ×ℝ:=(x.1,x.2)
lemma nM:IV nb:=
 (continuous_subtype_val.comp IZ).prodMk (continuous_subtype_val.comp I3)
def c5:Set (ag×ag):={z | z.1.1=z.2.1∨z.1.2=z.2.2}
lemma jz:IsClosed c5:=
 (isClosed_eq (IZ.comp IZ) (IZ.comp I3)).union
   (isClosed_eq (I3.comp IZ) (I3.comp I3))
lemma sx(μ:Pr ag)
  (a6:∀t:↥(Set.Icc (0:ℝ) 1),(μ:Me ag) {x | x.1=t}=0)
  (bt:∀t:↥(Set.Icc (0:ℝ) 1),(μ:Me ag) {x | x.2=t}=0):
  ((μ:Me ag).prod μ) c5=0:=by
 rw[Measure.prod_apply jz.measurableSet]
 apply lintegral_eq_zero_of_ae_eq_zero;apply ae_of_all;intro x
 have eq:Prod.mk x ⁻¹' c5={y:ag | y.1=x.1}∪{y | y.2=x.2}:=by
  ext y;simp[c5,eq_comm]
 change(μ:Me ag) (Prod.mk x ⁻¹' c5)=0
 rw[eq];exact measure_union_null (a6 _) (bt _)
lemma nN{P:ℕ→Fg af}(cn:aA P)
  (bO:∀n,(P n).Nonempty)(q5:∀n,(ax (P n)).Nonempty)
  (g:ℕ→af→ag)(μ:Pr ag)
  (ga:Te (fun n=>ak (P n) (bO n) (g n)) AB (𝓝 μ))
  (a6:∀t:↥(Set.Icc (0:ℝ) 1),(μ:Me ag) {x | x.1=t}=0)
  (bt:∀t:↥(Set.Icc (0:ℝ) 1),(μ:Me ag) {x | x.2=t}=0)
  (aF:ℕ→af≃ᵢ af)
  (f9:∀n,∀x∈P n,∀y∈P n,(g n x≤g n y∨g n y≤g n x)→
    |(aF n x) 1-(aF n y) 1| ≤ |(aF n x) 0-(aF n y) 0|)
  {H:Set ag}(hH:Ms H)
  (di:∀x∈H,∀y∈H,x≤y∨y≤x)
  (gT:(μ:Me ag).real Hᶜ≤1/10000):False:=by
 obtain⟨φ,ν,gl,hw,sh⟩:=e8 cn bO q5 g μ ga
 let Q:=Fin 4→ag
 let qn n:=ak (ax (P (φ n))) (q5 (φ n)) (fun q i=>g (φ n) (bS q i))
 let r (q:Q) (i:Fin 4):=nb (q i)
 have hc i:IV (fun q:Q=>r q i):=nM.comp (continuous_apply i)
 have yd n:∀ᵐ q∂(qn n:Me Q),¬c7 (r q):=by
  apply dF;intro q hq
  exact fe hq (fun x=>nb (g (φ n) x)) (aF (φ n)) (f9 (φ n))
 have null:=sx μ a6 bt
 have none:∀ᵐ z∂((μ:Me ag).prod μ),z∉c5:=by
  rw[ae_iff];simpa only[not_not,Set.ofPred_mem_eq]using null
 have iE:∀ᵐ q∂(ν:Me Q),∀i:Fin 3,(r q 0).1≠(r q i.succ).1∧(r q 0).2≠(r q i.succ).2:=by
  rw[ae_all_iff];intro i
  filter_upwards [(sh i).quasiMeasurePreserving.ae none]with q hq
  exact⟨fun e=>hq (Or.inl (Subtype.ext e)),fun e=>hq (Or.inr (Subtype.ext e))⟩
 have uv:∀p∈nb '' H,∀q∈nb '' H,p≤q∨q≤p:=by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩;exact di p hp q hq
 have EB:=kt r hc ν qn hw yd iE _ uv
 have all:∀ᵐ q∂(ν:Me Q),(∀i,q i∈H)→bo c5 q:=by
  filter_upwards [EB]with q hq;intro h
  obtain⟨i,j,wV,he⟩:=hq (fun i=>Set.mem_image_of_mem _ (h i))
  have symm {a b:ag} (hb:(a,b)∈c5):(b,a)∈c5:=hb.elim (fun e=>Or.inl e.symm) (fun e=>Or.inr e.symm)
  have wb:(q i.succ,q j.succ)∈c5:=he.elim (fun e=>Or.inl (Subtype.ext e)) (fun e=>Or.inr (Subtype.ext e))
  fin_cases i<;>fin_cases j<;>first
   | exact(wV rfl).elim | exact Or.inl wb | exact Or.inr (Or.inl wb) | exact Or.inr (Or.inr wb)
   | exact Or.inl (symm wb) | exact Or.inr (Or.inl (symm wb)) | exact Or.inr (Or.inr (symm wb))
 have EC (i:Fin 4):MeasurePreserving (fun q:Q=>q i) (ν:Me Q) (μ:Me ag):=by
  cases i using Fin.cases with
  | zero=>exact measurePreserving_fst.comp (sh 0)
  | succ j=>exact measurePreserving_snd.comp (sh j)
 let iK (i:Fin 4):={q:Q | q i∉H}
 have IN i:Ms (iK i):=(hH.compl.preimage (measurable_pi_apply i))
 have bound:(ν:Me Q).real {q | ¬bo c5 q}≤4*(μ:Me ag).real Hᶜ:=by
  have uF:{q:Q | ¬bo c5 q}≤ᵐ[(ν:Me Q)]⋃i,iK i:=by
   filter_upwards [all]with q hq rP
   by_contra Bm
   exact rP (hq (fun i=>by by_contra hi;exact Bm (Set.mem_iUnion.mpr ⟨i,hi⟩)))
  have rhs (i):(ν:Me Q).real (iK i)=(μ:Me ag).real Hᶜ:=by
   exact AP ENNReal.toReal ((EC i).measure_preimage hH.compl.nullMeasurableSet)
  calc
   _≤(ν:Me Q).real (⋃i,iK i):=ENNReal.toReal_mono (by finiteness) (measure_mono_ae uF)
   _≤∑i,(ν:Me Q).real (iK i):=measureReal_iUnion_fintype_le _
   _=_:=by simp[rhs]
 let dm (i:Fin 4):C(Q,ag):=⟨fun q=>q i,continuous_apply i⟩
 apply d0 (cn.da gl.tendsto_atTop) (fun n=>bO (φ n)) (fun n=>q5 (φ n))
  (fun n=>g (φ n)) (fun n q i=>g (φ n) (bS q i)) dm (fun _ _ _ _=>rfl) μ ν
  (ga.comp gl.tendsto_atTop) hw c5 jz null (BoundedContinuousFunction.const Q 1) (fun _=>zero_le_one) (fun _=>le_rfl)
  (fun _ _ _=>1) (fun _ _ _=>zero_le_one) (fun _ _ _=>le_rfl) (by intros;norm_num) (fun _ _ _=>rfl)
 ·change 0<∫_q,(1:ℝ)∂(ν:Me Q);simp
 ·have eq:(fun q:Q=>if bo c5 (fun i=>dm i q)then(0:ℝ)else 1)=
    Set.indicator {q | ¬bo c5 q} (fun _=>(1:ℝ)):=by
   funext q;by_cases h:bo c5 q<;>simp[dm,h]
  have uD:Ms {q:Q | ¬bo c5 q}:=by
   apply MeasurableSet.compl (s:={q:Q | bo c5 q})
   have oy (i j:Fin 4):IsClosed {q:Q | (q i,q j)∈c5}:=
    jz.preimage ((continuous_apply i).prodMk (continuous_apply j))
   exact((oy 1 2).union ((oy 1 3).union (oy 2 3))).measurableSet
  change(∫q,(if bo c5 (fun i=>dm i q)then(0:ℝ)else 1)∂(ν:Me Q))<(∫_q,(1:ℝ)∂(ν:Me Q))/1000
  rw[eq,integral_indicator uD]
  simp[Measure.real_def,integral_const]
  rw[←one_div]
  change(ν:Me Q).real {q | ¬bo c5 q}<1/1000
  linarith only[bound,gT]
end
section
open Classical Filter Finset MeasureTheory Set
open scoped BoundedContinuousFunction Topology
lemma nc{H:Set af}(E:af≃ᵢ af)(di:bk (E '' H))
  {q:Fin 4→On af}(hq:q∈closure (aw '' bq))
  (all:∀i,q i∈Oe '' H):
  bo {p:On af×On af | p.1∈Oe '' H∧p.1=p.2} q:=by
 have za:=all
 choose p hp eq using all
 have IP:aw p=q:=funext eq
 have qV:=gv (IP▸hq)
 have a6:Do (p 0) (p 1)=Do (p 0) (p 2):=qV 1
 have bt:Do (p 0) (p 1)=Do (p 0) (p 3):=qV 2
 have IQ:=di.gx (mem_image_of_mem E (hp 0)) (mem_image_of_mem E (hp 1))
  (mem_image_of_mem E (hp 2)) (mem_image_of_mem E (hp 3))
  (by simpa only[E.dist_eq]using a6) (by simpa only[E.dist_eq]using bt)
 have ux (i j:Fin 4) (e:E (p i)=E (p j)):q i=q j:=(eq i).symm.trans ((AP Oe (E.injective e)).trans (eq j))
 rcases IQ with h|h|h
 ·exact Or.inl ⟨za 1,ux 1 2 h⟩
 ·exact Or.inr (Or.inl ⟨za 1,ux 1 3 h⟩)
 ·exact Or.inr (Or.inr ⟨za 2,ux 2 3 h⟩)
lemma jA{P:ℕ→Fg af}(cn:aA P)
  (bO:∀n,(P n).Nonempty)(q5:∀n,(ax (P n)).Nonempty)
  (g:ℕ→af→af)(iF:ℕ→ℝ)
  (hd:∀n x y,Do (g n x) (g n y)=iF n*Do x y)
  (μ:Pr (On af))
  (ga:Te (fun n=>ak (P n) (bO n) (fun x=>Oe (g n x))) AB (𝓝 μ))
  {H:Set af}(hH:IsCompact H)(eE:(μ:Me (On af)) (Oe '' H)≠0)
  (pQ:∀x∈H,(μ:Me (On af)) {Oe x}=0)
  (E:af≃ᵢ af)(di:bk (E '' H)):False:=by
 let S:=Oe '' H
 let Q:=Fin 4→On af
 let D:={p:On af×On af | p.1∈S∧p.1=p.2}
 have ED:IsClosed S:=(hH.image OnePoint.continuous_coe).isClosed
 have FV:IsClosed D:=(ED.preimage IZ).inter (isClosed_eq IZ I3)
 have null:((μ:Me (On af)).prod μ) D=0:=by
  apply kX μ ED
  rintro _ ⟨x,hx,rfl⟩;exact pQ _ hx
 let iA n (x:af):=Oe (g n x)
 obtain⟨φ,ν,gl,hw,sh⟩:=e8 cn bO q5 iA μ ga
 let attr n (q:bs) (i:Fin 4):=iA (φ n) (bS q i)
 let FW:C(Q,Q):=ContinuousMap.id _
 have nB:=g5 (fun n=>q5 (φ n)) attr FW (fun n=>g (φ n))
  (fun n=>iF (φ n)) (fun n=>hd (φ n)) (fun _ _ _ _=>rfl) ν hw
 have Bn:∀ᵐ q∂(ν:Me Q),q∈closure (aw '' bq):=by
  change _∈ae (Measure.map id (ν:Me Q))at nB
  rwa[Measure.map_id]at nB
 obtain⟨a,_,R,cp,gk,iP⟩:=jO FW μ ν nB sh hH.isClosed.measurableSet eE
  (by norm_num:(0:ℝ)<1/2000)
 let W:Q→ᵇ ℝ:=BoundedContinuousFunction.mkOfCompact ⟨aV a R,bF a cp.1⟩
 have p0 (q:Q):0≤W q:=dO a R q
 have wk (q:Q):W q≤1:=kz a cp.1 q
 let dm (i:Fin 4):C(Q,On af):=⟨fun q=>q i,continuous_apply i⟩
 apply d0 (cn.da gl.tendsto_atTop) (fun n=>bO (φ n))
  (fun n=>q5 (φ n)) (fun n=>iA (φ n)) attr dm (fun _ _ _ _=>rfl) μ ν
  (ga.comp gl.tendsto_atTop) hw D FV null W p0 wk
  (fun n=>cz a R (g (φ n)) (iF (φ n)))
  (fun n=>d6 a R (g (φ n)) (iF (φ n)))
  (fun n=>g7 a cp.1 (g (φ n)) (iF (φ n)))
  (fun n x _ y _=>iS a cp.1 _ _ (hd (φ n)) x y)
  (fun n q _=>gq a R _ _ (hd (φ n)) q) gk
 have uF:∀ᵐ q∂(ν:Me Q),(∀i,q i∈S)→bo D q:=by
  filter_upwards [Bn]with q hq
  exact nc E di hq
 have nd:Ms {q:Q | ∃i,q i∉S}:=by
  rw[ofPred_exists];exact MeasurableSet.iUnion fun i=>ED.measurableSet.compl.preimage (measurable_pi_apply i)
 have tR (i j:Fin 4):IsClosed {q:Q | (q i,q j)∈D}:=FV.preimage ((continuous_apply i).prodMk (continuous_apply j))
 have rN:Ms {q:Q | bo D q}:=
  ((tR 1 2).union ((tR 1 3).union (tR 2 3))).measurableSet
 have Bo:Integrable (fun q:Q=>if bo D q then 0 else W q) (ν:Me Q):=
  Integrable.piecewise rN integrableOn_zero (W.integrable _).integrableOn
 have Bp:Integrable (fun q:Q=>if∃i,q i∉S then W q else 0) (ν:Me Q):=
  by
   first
   | (haveI : DecidablePred (· ∈ {q : Q | ∃ i, q i ∉ S}) := fun q => Nat.decidableExistsFin fun i => q i ∉ S
      exact Integrable.piecewise nd (W.integrable _).integrableOn integrableOn_zero)
   | (convert Integrable.piecewise nd (W.integrable _).integrableOn integrableOn_zero
      all_goals first | infer_instance | rfl | fun_prop)
 have le:(∫q,(if bo D q then 0 else W q)∂(ν:Me Q))≤
   ∫q,(if∃i,q i∉S then W q else 0)∂(ν:Me Q):=by
  apply integral_mono_ae Bo Bp
  filter_upwards [uF]with q hq
  by_cases vC:∃i,q i∉S
  ·by_cases t7:bo D q<;>simp[t7,vC,p0]
  ·have t7:=hq (fun i=>by by_contra hi;exact vC ⟨i,hi⟩)
   simp[vC,t7]
 change 0<∫q,W q∂(ν:Me Q)at gk
 change(∫q,(if∃i,q i∉S then W q else 0)∂(ν:Me Q))≤(1/2000:ℝ)*∫q,W q∂(ν:Me Q)at iP
 change(∫q,(if bo D q then 0 else W q)∂(ν:Me Q))<(∫q,W q∂(ν:Me Q))/1000
 linarith only[le,iP,gk]
end
section
open Classical Filter Finset ao MeasureTheory
open scoped Topology
lemma aA.rY{P:ℕ→Fg af}(cn:aA P):
  ∃N:ℕ,∀k,(ax (P (k+N))).Nonempty:=by
 obtain⟨N,hN⟩:=eventually_atTop.mp (cn.ic.eventually_const_lt (by norm_num:(0:ℝ)<1))
 refine⟨N,?_⟩;intro k
 have gk:=hN (k+N) (Nat.le_add_left N k)
 by_contra no
 have zero:=card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp no)
 simp[zero]at gk
lemma aA.oz{P:ℕ→Fg af}(cn:aA P)(bO:∀n,(P n).Nonempty)
  (g:ℕ→af→af)(iF:ℕ→ℝ)(hd:∀n x y,Do (g n x) (g n y)=iF n*Do x y)
  (μ:Pr (On af))
  (ga:Te (fun n=>ak (P n) (bO n) (fun x=>Oe (g n x))) AB (𝓝 μ))
  {H:Set af}(hH:IsCompact H)(pQ:∀x∈H,(μ:Me (On af)) {Oe x}=0)
  (E:af≃ᵢ af)(di:bk (E '' H)):
  (μ:Me (On af)) (Oe '' H)=0:=by
 by_contra eE
 obtain⟨N,k2⟩:=cn.rY
 have gl:Te (fun k:ℕ=>k+N) AB AB:=tendsto_add_atTop_nat N
 exact jA (cn.da gl) (fun k=>bO (k+N)) k2 (fun k=>g (k+N))
  (fun k=>iF (k+N)) (fun k=>hd (k+N)) μ (ga.comp gl) hH eE pQ E di
lemma aA.mc{P:ℕ→Fg af}(cn:aA P)
  (bO:∀n,(P n).Nonempty)(g:ℕ→af→ag)(μ:Pr ag)
  (ga:Te (fun n=>ak (P n) (bO n) (g n)) AB (𝓝 μ))
  (a6:∀t:↥(Set.Icc (0:ℝ) 1),(μ:Me ag) {x | x.1=t}=0)
  (bt:∀t:↥(Set.Icc (0:ℝ) 1),(μ:Me ag) {x | x.2=t}=0)
  (aF:ℕ→af≃ᵢ af)
  (f9:∀n,∀x∈P n,∀y∈P n,(g n x≤g n y∨g n y≤g n x)→
    |(aF n x) 1-(aF n y) 1| ≤ |(aF n x) 0-(aF n y) 0|)
  {H:Set ag}(hH:Ms H)(di:∀x∈H,∀y∈H,x≤y∨y≤x):
  1/10000<(μ:Me ag).real Hᶜ:=by
 by_contra! gT
 obtain⟨N,k2⟩:=cn.rY
 have gl:Te (fun k:ℕ=>k+N) AB AB:=tendsto_add_atTop_nat N
 exact nN (cn.da gl) (fun k=>bO (k+N)) k2 (fun k=>g (k+N)) μ
  (ga.comp gl) a6 bt (fun k=>aF (k+N)) (fun k=>f9 (k+N)) hH di gT
end
section
open Classical Filter Finset ao MeasureTheory Metric Set
open scoped ENNReal Topology
lemma jB(ρ:Pr ag)(j:Fin 2)
  {a p:ℝ}(h:(ρ:Me ag).map (aU j)=av a p)(t:ℝ):
  (ρ:Me ag) {x | aU j x=t}=0:=by
 have eq:=AP (fun m:Me ℝ=>m {t}) h
 rw[Measure.map_apply (bZ j).measurable (measurableSet_singleton _)]at eq
 change(ρ:Me ag) ((aU j) ⁻¹' {t})=0
 exact eq.trans (by simp[av])
lemma md(ρ:Pr ag)(j:Fin 2)
  {a p:ℝ}(h:(ρ:Me ag).map (aU j)=av a p):
  ∀ᵐ x∂(ρ:Me ag),aU j x∈Icc a (a+p):=by
 have hm:MeasurePreserving (aU j) (ρ:Me ag) (av a p):=
  ⟨(bZ j).measurable,h⟩
 apply hm.quasiMeasurePreserving.ae
 change Icc a (a+p)∈ae (av a p)
 rw[mem_ae_iff,av]
 simp[Measure.restrict_apply measurableSet_Icc.compl]
lemma me{P G:ℕ→Fg af}(cn:aA P)
  (bO:∀n,(P n).Nonempty)(sub:∀n,P n⊆G n)
  (e:af≃ₗᵢ[ℝ] af)(i:Fin 8)(gen:∀n,bj (G n) e.toLinearEquiv i)
  (ρ:Pr ag)
  (ga:Te (fun n=>ak (P n) (bO n) (dX (G n) e.toLinearEquiv i (gen n))) AB (𝓝 ρ))
  (a:Fin 2→ℝ){p r:ℝ}(pR:∀j,(ρ:Me ag).map (aU j)=av (a j) p)
  {C U:Set ag}(hC:IsClosed C)(di:∀x∈C,∀y∈C,(x,y)∈b7)
  (hU:thickening r C⊆U)(pS:dM ρ C U)(vZ:p<r):False:=by
 let B:={x:ag | ∀j,aU j x∈Icc (a j) (a j+p)}
 have tj:B∈ae (ρ:Me ag):=ae_all_iff.mpr fun j=>md ρ j (pR j)
 have yu (x:ag) (hx:x∈B) (y:ag) (hy:y∈B):Do x y≤p:=by
  have Bq j: |aU j x-aU j y| ≤p:=by
   have X:=hx j
   have Y:=hy j
   exact abs_le.mpr ⟨by linarith only[X.1,X.2,Y.1,Y.2],by linarith only[X.1,X.2,Y.1,Y.2]⟩
  rw[Prod.dist_eq,max_le_iff]
  exact⟨Bq 0,Bq 1⟩
 have dq:=rg hU vZ yu ρ tj pS
 have qY:(ρ:Me ag).real Cᶜ≤1/10000:=by
  have val:=ENNReal.toReal_mono (by finiteness) dq
  simpa only[Measure.real,ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat]using val
 have sy (t:↥(Icc (0:ℝ) 1)):(ρ:Me ag) {x | x.1=t}=0:=by
  have EE:=jB ρ 0 (pR 0) t
  convert EE using 2
  ext x;exact Subtype.ext_iff
 have sA (t:↥(Icc (0:ℝ) 1)):(ρ:Me ag) {x | x.2=t}=0:=by
  have EE:=jB ρ 1 (pR 1) t
  convert EE using 2
  ext x;exact Subtype.ext_iff
 apply(cn.mc bO _ ρ ga sy sA
  (fun _=>(bR e i).toIsometryEquiv) _ hC.measurableSet di).not_ge qY
 intro n x hx y hy eq
 have fj:=jq e i ((hO (gen n) (sub n hx) (sub n hy)).mp eq)
 change |bR e i x 1-bR e i y 1| ≤ |bR e i x 0-bR e i y 0|
 linarith only[fj,abs_nonneg (bR e i x 1-bR e i y 1)]
end
section
open Classical Filter Finset ao MeasureTheory Set
open scoped ENNReal Topology
variable{G:ℕ→Fg af}{bO:∀k,(G k).Nonempty}
def ao.dw.cU(bX:dw G bO)(j:ℕ):=G (bX.gP j)
def ao.dw.iA(bX:dw G bO)(j:ℕ):af→ag:=
 dX _ bX.aF.toLinearEquiv bX.f9 (bX.o7 (bX.gP j))
structure cP(bX:dw G bO)(U:Set ag)where
 index:ℕ→ℕ
 lL:StrictMono index
 cU:ℕ→Fg af
 subset:∀n,cU n⊆bX.cU (index n)
 two:∀n,2≤(cU n).card
 cn:aA cU
 width:ℝ
 gk:0<width
 gT:Te (fun n=>((cU n).card:ℝ)/(bX.cU (index n)).card) AB (𝓝 width)
 o9:Pr ag
 nk:Te (fun n=>ak (cU n) (Finset.card_pos.mp (by have:=two n;omega))
  (bX.iA (index n))) AB (𝓝 o9)
 rl:Fin 2→ℝ
 lM:∀i,(o9:Me ag).map (aU i)=av (rl i) width
 pS:dM o9 bX.di U
lemma qo(bX:dw G bO)(fN:∀n,2≤(G n).card)
  (cn:aA G){U:Set ag}(hw:dM bX.lH bX.di U):
  ∃s:cP bX U,s.width=1:=by
 let r:cP bX U:={
  index:=id
  lL:=strictMono_id
  cU:=bX.cU
  subset:=fun _=>le_rfl
  two:=fun n=>fN (bX.gP n)
  cn:=cn.da bX.strictMono.tendsto_atTop
  width:=1
  gk:=zero_lt_one
  gT:=by
   convert(tendsto_const_nhds (x:=(1:ℝ)) (f:=AB (α:=ℕ)))using 1
   funext n
   exact div_self (by exact_mod_cast card_ne_zero.mpr (bO (bX.gP n)))
  o9:=bX.lH
  nk:=bX.tK
  rl:=fun _=>0
  lM:=by
   intro i
   fin_cases i
   ·exact AP (fun μ:Pr ℝ=>(μ:Me ℝ)) bX.th
   ·exact AP (fun μ:Pr ℝ=>(μ:Me ℝ)) bX.ti
  pS:=hw}
 exact⟨r,rfl⟩
lemma jZ(bX:dw G bO){U:Set ag}{r:ℝ}
  (hr:0<r)(EG:∃s:cP bX U,s.width=1)
  (jM:∀s:cP bX U,∃t:cP bX U,t.width≤eX*s.width)
  (stop:∀s:cP bX U,r≤ s.width):False:=by
 have EH (k:ℕ):∃s:cP bX U,s.width≤eX^k:=by
  induction k with
  | zero=>obtain⟨s,hs⟩:=EG;exact⟨s,by simp[hs]⟩
  | succ k ih=>
   obtain⟨s,hs⟩:=ih
   obtain⟨t,ht⟩:=jM s
   exact⟨t,ht.trans (by rw[pow_succ'];exact AE hs h7.1.le)⟩
 obtain⟨k,hk⟩:=((tendsto_pow_atTop_nhds_zero_of_lt_one h7.1.le h7.2).eventually_lt_const hr).exists
 obtain⟨s,hs⟩:=EH k
 exact hk.not_ge ((stop s).trans hs)
end
section
open Classical Filter Finset ao MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
lemma cP.qr{G:ℕ→Fg af}{bO:∀n,(G n).Nonempty}
  (bX:dw G bO){U:Set ag}(s:cP bX U)
  (φ:ℕ→ℕ)(gl:StrictMono φ)(o:ℕ→af)(d:ℕ→ℝ)(hd:∀k,0<d k)
  (μ:Pr ar)(hQ:∀k,(s.cU (φ k)).Nonempty)
  (ga:Te (fun k=>ak (s.cU (φ k)) (hQ k)
    (fun x=>(aR (o k) (d k) x,bX.iA (s.index (φ k)) x))) AB (𝓝 μ))
  (o5:μ.e9 Prod.snd I1.aemeasurable=s.o9)(z:af)(rm:0<(μ:Me ar).real {p | p.1=z})
  (η:Pr ag)
  (tq:(η:Me ag)=(cond (μ:Me ar) {p | p.1=z}).map Prod.snd):
  ∃b:Fin 2→ℝ,∀j,(η:Me ag).map (aU j)=
   av (b j) (s.width*(μ:Me ar).real {p | p.1=z}):=by
 let J k:=s.index (φ k)
 let P k:=bX.cU (J k)
 let Q k:=s.cU (φ k)
 let e:=bX.aF
 let i:=bX.f9
 let hg (k:ℕ):=bX.o7 (bX.gP (J k))
 let w:ℝ≥0:=⟨s.width,s.gk.le⟩
 have hp (k:ℕ):(P k).Nonempty:=bO _
 have hs (k:ℕ):Q k⊆P k:=s.subset (φ k)
 have hw:Te (fun k=>((Q k).card:ℝ≥0)/(P k).card) AB (𝓝 w):=by
  apply NNReal.tendsto_coe.mp
  simp only[NNReal.coe_div,NNReal.coe_natCast]
  exact s.gT.comp gl.tendsto_atTop
 have wt:Te J AB AB:=s.lL.tendsto_atTop.comp gl.tendsto_atTop
 have he:(μ:Me ar) {p | p.1=z}≠0:=by
  intro h;change 0<((μ:Me ar) {p | p.1=z}).toReal at rm;simp[h]at rm
 have IS:=pK P Q hp hQ hs (w:=w) (by exact s.gk) hw e i hg bX.ot
  (bX.qk.comp wt) bX.ql o d hd ga z he
 have order:=iI P Q hQ hs e i hg o d hd ga
 let F (j:Fin 2) (x:ar):=aU j x.2
 let V (j:Fin 2) (x:ar):=bD e.toLinearEquiv i j x.1
 have u (j:Fin 2):(μ:Me ar).map (F j)=av (s.rl j) s.width:=by
  have eq:((μ:Me ar).map Prod.snd).map (aU j)=
    (μ:Me ar).map (F j):=Measure.map_map (bZ j).measurable I1
  rw[←eq]
  change(μ.e9 Prod.snd I1.aemeasurable:Me ag).map (aU j)=_
  rw[o5];exact s.lM j
 have ordering (j:Fin 2):∀ᵐ q∂(μ:Me ar).prod μ,
   (V j q.1<V j q.2→F j q.1≤F j q.2)∧(V j q.2<V j q.1→F j q.2≤F j q.1):=by
  filter_upwards [order]with q hq
  rcases hq j with h|h
  ·exact⟨fun _=>h.2,fun hv=>(not_lt_of_ge h.1 hv).elim⟩
  ·exact⟨fun hv=>(not_lt_of_ge h.1 hv).elim,fun _=>h.2⟩
 obtain⟨b,hb⟩:=kk (μ:Me ar) F V
  (fun j=>(bZ j).measurable.comp I1)
  (fun j=>(h9 e i j).measurable.comp IY) s.rl s.gk u ordering
  (fun j=>bD e.toLinearEquiv i j z) IS rm
 refine⟨b,?_⟩;intro j
 rw[tq,Measure.map_map (bZ j).measurable I1]
 exact(hb j).2
end
section
open Filter Finset ao MeasureTheory Metric Set
lemma cP.ts{G:ℕ→Fg af}{bO:∀n,(G n).Nonempty}(bX:dw G bO)
  {U:Set ag}{r:ℝ}(hU:thickening r bX.di⊆U)(s:cP bX U):r≤ s.width:=by
 by_contra! vZ
 exact me s.cn (fun n=>Finset.card_pos.mp (by have:=s.two n;omega)) s.subset
  bX.aF bX.f9 (fun n=>bX.o7 (bX.gP (s.index n))) s.o9 s.nk s.rl s.lM
  bX.gj bX.lv hU s.pS vZ
end
namespace ao
open Classical Filter Finset MeasureTheory Set
open scoped ENNReal Topology
lemma jC{A X Y:Type*}[MetricSpace X][Ma X][BorelSpace X]
  [MetricSpace Y][Ma Y][BorelSpace Y](Q:ℕ→Fg A)(hq:∀n,(Q n).Nonempty)
  (g:ℕ→A→X)(μ:Pr X)(f:X→Y)(hf:IV f)
  (h:Te (fun n=>ak (Q n) (hq n) (g n)) AB (𝓝 μ)):
  Te (fun n=>ak (Q n) (hq n) (fun x=>f (g n x))) AB
   (𝓝 (μ.e9 f hf.measurable.aemeasurable)):=by
 have H:Te (fun n=>(ak (Q n) (hq n) (g n)).e9 f hf.measurable.aemeasurable) AB
   (𝓝 (μ.e9 f hf.measurable.aemeasurable)):=
  (ProbabilityMeasure.b1 hf).continuousAt.tendsto.comp h
 exact H.congr fun n=>b8 (Q n) (hq n) (g n) hf.measurable
lemma pT{Q:ℕ→Fg af}(hq:∀n,(Q n).Nonempty)
  (cn:aA Q)(g:ℕ→af→af)(l:ℕ→ℝ)
  (hg:∀n x y,Do (g n x) (g n y)=l n*Do x y)(ν:Pr af)
  (v3:Te (fun n=>ak (Q n) (hq n) (g n)) AB (𝓝 ν))
  {H:Set af}(hH:IsCompact H)(hn:∀x∈H,(ν:Me af) {x}=0)
  (E:af≃ᵢ af)(tS:bk (E '' H)):(ν:Me af) H=0:=by
 let θ:=ν.e9 (Oe:af→On af) OnePoint.continuous_coe.measurable.aemeasurable
 have zb:=(OnePoint.isOpenEmbedding_coe (X:=af)).measurableEmbedding
 have ht:Te (fun n=>ak (Q n) (hq n) (fun x=>Oe (g n x))) AB (𝓝 θ):=
  ((ProbabilityMeasure.b1 OnePoint.continuous_coe).continuousAt.tendsto.comp v3).congr
    (fun n=>b8 (Q n) (hq n) (g n) zb.measurable)
 have Br (B:Set af):(θ:Me (On af)) (Oe '' B)=(ν:Me af) B:=by
  change((ν:Me af).map Oe) (Oe '' B)=_
  rw[zb.map_apply,Set.preimage_image_eq _ zb.injective]
 have hv (x:af) (hx:x∈H):(θ:Me (On af)) {Oe x}=0:=by
  simpa only[Set.image_singleton]using(Br {x}).trans (hn x hx)
 exact(Br H).symm.trans (cn.oz hq g l hg θ ht hH hv E tS)
lemma mf(P Q:ℕ→Fg af)(hq:∀n,(Q n).Nonempty)(hs:∀n,Q n⊆P n)
  (cn:aA Q)(e:af≃ₗᵢ[ℝ] af)(i:Fin 8)(hg:∀n,bj (P n) e.toLinearEquiv i)
  (o:ℕ→af)(d:ℕ→ℝ)(hd:∀n,0<d n)(μ:Pr ar)
  (hw:Te (fun n=>ak (Q n) (hq n) (dY (P n) e i (hg n) (o n) (d n))) AB (𝓝 μ))
  (C:Set ag)(hC:Ms C)(fa:∀x∈C,∀y∈C,(x,y)∈b7)
  {a:Fin 2→ℝ}{p:ℝ}(te:∀j,(μ:Me ar).map (fun z=>aU j z.2)=av (a j) p):
  bd (μ:Me ar) C {x | ((μ:Me ar).map Prod.fst) {x}=0}=0:=by
 by_contra c1
 obtain⟨H,hH,hm,hn,tS⟩:=l9 (μ:Me ar) C hC fa e i
  (iI P Q hq hs e i hg o d hd hw) te (pos_iff_ne_zero.mpr c1)
 let ν:=μ.e9 Prod.fst IY.aemeasurable
 let g n:=aR (o n) (d n)
 have v3:Te (fun n=>ak (Q n) (hq n) (g n)) AB (𝓝 ν):=jC
  Q hq (fun n=>dY (P n) e i (hg n) (o n) (d n)) μ (Prod.fst:ar→af)
  IZ hw
 have EI (n:ℕ) (x y:af):Do (g n x) (g n y)=(d n)⁻¹*Do x y:=
  (js _ (hd n) x y).trans (by ring)
 exact hm.ne' (pT hq cn g _ EI ν v3 hH hn (bR e i).toIsometryEquiv tS)
end ao
section
open Classical Filter Finset MeasureTheory Metric Set
open scoped ENNReal Topology
def c3(P:Fg af)(o:af)(d:ℝ)(z:af)(r:ℝ):=
 P.filter (fun x=>Do (aR o d x) z≤r)
lemma n0(P:Fg af)(o:af){d:ℝ}(hd:0<d)(z:af)(r:ℝ):
  c3 P o d z r=P.filter (fun x=>Do x (d•z+o)≤r*d):=by
 ext x
 simp only[c3,rq,fK o hd,div_le_iff₀ hd]
lemma mi(P:Fg af)(hP:ai P)(o:af)
  {d:ℝ}(hd:0<d)(z:af){r:ℝ}(hr:0≤r):
  let Q:=c3 P o d z r
  let B:=c3 P o d z (3*r)
  ah Q≤ah P+3*Q.card*((B.card:ℝ)-Q.card):=by
 dsimp only
 rw[n0 P o hd z r,n0 P o hd z (3*r)]
 let c:=d•z+o
 let t:=r*d
 let Q:=P.filter (fun x=>Do x c≤t)
 let B:=P.filter (fun x=>Do x c≤3*t)
 let H:=P.filter (fun x=>t<Do x c∧Do x c≤3*t)
 have sub:Q⊆B:=by
  intro x hx
  obtain⟨hP,hx⟩:=rq.mp hx
  exact rq.mpr ⟨hP,hx.trans (by dsimp[t];linarith[IR hr hd.le])⟩
 have eq:H=B\Q:=by
  ext x
  simp only[H,B,Q,rq,Finset.mem_sdiff]
  grind
 have card:(H.card:ℝ)=B.card-Q.card:=by
  have h:(H.card:ℝ)+Q.card=B.card:=by rw[eq];exact_mod_cast card_sdiff_add_card_eq_card sub
  linarith
 have r9:ah Q≤ah P+3*Q.card*H.card:=iN P hP c t
 rw[card]at r9
 simpa only[Q,B,c,t,mul_assoc]using r9
lemma lN{P:ℕ→Fg af}(cn:aA P)
  (hp:∀n,(P n).Nonempty)(o:ℕ→af)(d r:ℕ→ℝ)(hd:∀n,0<d n)
  (hr:∀n,0<r n)(z:af){m:ℝ}(hm:0< m)
  (inside:Te (fun n=>((c3 (P n) (o n) (d n) z (r n)).card:ℝ)/(P n).card) AB (𝓝 m))
  (ug:Te (fun n=>((c3 (P n) (o n) (d n) z (3*r n)).card:ℝ)/(P n).card) AB (𝓝 m)):
  aA (fun n=>c3 (P n) (o n) (d n) z (r n)):=by
 let Q n:=c3 (P n) (o n) (d n) z (r n)
 let B n:=c3 (P n) (o n) (d n) z (3*r n)
 let p n:ℝ:=(P n).card
 let q n:ℝ:=(Q n).card
 let b n:ℝ:=(B n).card
 have pp n:0<p n:=Nat.cast_pos.mpr (hp n).card_pos
 have iq:Te (fun n=>q n/p n) AB (𝓝 m):=inside
 have ib:Te (fun n=>b n/p n) AB (𝓝 m):=ug
 have pg:Te p AB AB:=tendsto_natCast_atTop_atTop.comp cn.d9
 have qg:Te q AB AB:=(iq.pos_mul_atTop hm pg).congr fun n=>div_mul_cancel₀ _ (pp n).ne'
 have zero:Te (fun n=>(ah (P n)/(p n)^2+
    3*(q n/p n)*(b n/p n-q n/p n))/(q n/p n)^2) AB (𝓝 0):=by
  have H:=(cn.d8.add ((iq.const_mul 3).mul (ib.sub iq))).div (iq.pow 2) (pow_ne_zero _ hm.ne')
  rw[sub_self,mul_zero,add_zero,zero_div]at H
  exact H.congr fun _=>rfl
 refine⟨fun n x t=>(CO (filter_subset_filter _ (H4 ..))).trans (cn.lB n x t),
  (tendsto_natCast_atTop_iff (R:=ℝ)).mp qg,?_⟩
 apply squeeze_zero' _ _ zero
 ·exact Eventually.of_forall fun n=>by
   apply div_nonneg _ (sq_nonneg _)
   unfold ah
   exact sum_nonneg fun _ _=>sum_nonneg fun _ _=>by split<;>norm_num
 ·filter_upwards [iq.eventually_const_lt hm]with n eE
  have hq:0<q n:=(div_pos_iff_of_pos_right (pp n)).mp eE
  have r9:=mi (P n) (cn.lB n) (o n) (hd n) z (hr n).le
  change ah (Q n)≤ah (P n)+3*q n*(b n-q n)at r9
  calc
   _≤(ah (P n)+3*q n*(b n-q n))/(q n)^2:=
    div_le_div_of_nonneg_right r9 (sq_nonneg _)
   _=_:=by field_simp[(pp n).ne',hq.ne']
lemma jD(P:Fg af)(hp:P.Nonempty)(o:af)(d:ℝ)(z:af)(r:ℝ):
  (ak P hp (aR o d):Me af).real (IU z r)=
    ((c3 P o d z r).card:ℝ)/P.card:=by
 rw[Measure.real,bE _ _ _ _ isClosed_closedBall.measurableSet,ENNReal.toReal_div]
 rfl
end
section
open Classical Filter Finset ao MeasureTheory Metric Set
open scoped ENNReal Topology
lemma oA{A:Type*}[MetricSpace A][Ma A][BorelSpace A]
  [CompactSpace A][Se A]{P:ℕ→Fg af}(cn:aA P)
  (hp:∀n,(P n).Nonempty)(o:ℕ→af)(d:ℕ→ℝ)(hd:∀n,0<d n)
  (attr:ℕ→af→A)(μ:Pr (af×A))
  (ga:Te (fun n=>ak (P n) (hp n) (fun x=>(aR (o n) (d n) x,attr n x))) AB (𝓝 μ))
  (z:af)(rm:0<(μ:Me (af×A)).real {p | p.1=z}):
  ∃(φ:ℕ→ℕ) (r:ℕ→ℝ) (η:Pr A),StrictMono φ∧
   (∀n,0<r n)∧Te r AB (𝓝 0)∧
   let Q n:=c3 (P (φ n)) (o (φ n)) (d (φ n)) z (r n)
   (∀n,Q n⊆P (φ n))∧(∀n,2≤(Q n).card)∧aA Q∧
   Te (fun n=>((Q n).card:ℝ)/(P (φ n)).card) AB (𝓝 ((μ:Me (af×A)).real {p | p.1=z}))∧
   ∃hq:∀n,(Q n).Nonempty,
      Te (fun n=>ak (Q n) (hq n) (attr (φ n))) AB (𝓝 η)∧
      ((μ : Me (af × A)) {p | p.1=z}) • (η : Me A) =
        ((μ:Me (af×A)).restrict {p | p.1=z}).map Prod.snd:=by
 let g n (x:af):=(aR (o n) (d n) x,attr n x)
 let ck n:=ak (P n) (hp n) (aR (o n) (d n))
 have pr:Te (fun n=>(ak (P n) (hp n) (g n)).e9 (Prod.fst:af×A→af) IY.aemeasurable)
   AB (𝓝 (μ.e9 Prod.fst IY.aemeasurable)):=
  (ProbabilityMeasure.b1 (IZ (X:=af) (Y:=A))).continuousAt.tendsto.comp ga
 have xy:Te ck AB (𝓝 (μ.e9 Prod.fst IY.aemeasurable)):=by
  apply pr.congr
  intro n
  exact b8 (P n) (hp n) (g n) IY
 obtain⟨ψ,r,uK,hr,xC,inner,ug⟩:=kh xy z
 let F:Set (af×A):={p | p.1=z}
 let m:=(μ:Me (af×A)).real F
 have mz:(μ.e9 Prod.fst IY.aemeasurable:Me af).real {z}=m:=by
  change(((μ:Me (af×A)).map Prod.fst) {z}).toReal=_
  rw[Measure.map_apply IY (measurableSet_singleton z)]
  rfl
 rw[mz]at inner ug
 let Q' k:=c3 (P (ψ k)) (o (ψ k)) (d (ψ k)) z (r k)
 have iq:Te (fun k=>((Q' k).card:ℝ)/(P (ψ k)).card) AB (𝓝 m):=
  inner.congr fun k=>jD (P (ψ k)) (hp _) _ _ _ _
 have ib:Te (fun k=>((c3 (P (ψ k)) (o (ψ k)) (d (ψ k)) z (3*r k)).card:ℝ)/(P (ψ k)).card)
   AB (𝓝 m):=ug.congr fun k=>jD (P (ψ k)) (hp _) _ _ _ _
 have nQ:aA Q':=lN (cn.da uK.tendsto_atTop)
  (fun n=>hp (ψ n)) (o∘ψ) (d∘ψ) r (fun n=>hd (ψ n)) hr z rm iq ib
 obtain⟨N,hN⟩:=eventually_atTop.mp (nQ.d9.eventually_ge_atTop 2)
 let t (k:ℕ):=k+N
 have ht:StrictMono t:=fun _ _ h=>Nat.add_lt_add_right h N
 let σ:=ψ∘t
 have FX:StrictMono σ:=uK.comp ht
 let yd:=r∘t
 let Q n:=c3 (P (σ n)) (o (σ n)) (d (σ n)) z (yd n)
 have size n:2≤(Q n).card:=hN (t n) (Nat.le_add_left N n)
 have tu n:(Q n).Nonempty:=Finset.card_pos.mp (by have:=size n;omega)
 have sub n:Q n⊆P (σ n):=H4 ..
 have EJ:aA Q:=nQ.da ht.tendsto_atTop
 obtain⟨τ,η,v5,r2,cond⟩:=jt (P∘σ) Q (fun n=>hp (σ n))
  tu sub (fun n=>g (σ n)) z yd (xC.comp ht.tendsto_atTop)
  (fun _ _ hx=>(rq.mp hx).2) μ (ga.comp FX.tendsto_atTop) (iq.comp ht.tendsto_atTop)
 exact⟨σ∘τ,yd∘τ,η,FX.comp v5,fun n=>hr (t (τ n)),(xC.comp ht.tendsto_atTop).comp v5.tendsto_atTop,
  fun n=>sub (τ n),fun n=>size (τ n),EJ.da v5.tendsto_atTop,(iq.comp ht.tendsto_atTop).comp v5.tendsto_atTop,
  fun n=>tu (τ n),r2,cond⟩
end
section
open Classical Filter ao MeasureTheory Set
open scoped ENNReal
lemma jE(μ:Me ar){C:Set ag}(hC:Ms C):
  bd μ C univ=μ.map Prod.snd C:=by
 rw[bd,Measure.map_apply IY MeasurableSet.univ,preimage_univ,
  Measure.restrict_apply_univ,Measure.map_apply I1 hC]
lemma jF(μ:Me ar)[I4 μ]
  {C U:Set ag}(hC:IsClosed C)(hU:IsOpen U)
  (EK:dM (μ.map Prod.snd) C U)
  (sB:bd μ C {x | (μ.map Prod.fst) {x}=0}=0):
  ∃z:af,0<μ.real {p | p.1=z}∧
   20000*bd μ (U\C) {z}<bd μ C {z}:=by
 let κ:=μ.map Prod.fst
 let A:={z:af | 0<κ {z}}
 have j2:A.Countable:=by
  simpa only[A,id_eq,ofPred_eq_eq_singleton]using
   (Measure.countable_meas_level_set_pos (μ:=κ) (g:=id) measurable_id)
 have ae:∀ᵐ x∂bd μ C,x∈A:=by
  rw[ae_iff]
  simpa only[A,mem_ofPred_eq,not_lt,nonpos_iff_eq_zero,κ]using sB
 have tj:bd μ C A=bd μ C univ:=by
  apply measure_congr
  refine Filter.eventuallyEq_set.mpr ?_
  filter_upwards [ae]with x hx
  simp[hx]
 have h:20000*bd μ (U\C) univ<bd μ C univ:=by
  rw[jE μ (hU.measurableSet.diff hC.measurableSet),jE μ hC.measurableSet]
  exact EK
 obtain⟨z,hz,tT⟩:=kY _ _ j2 tj h
 change 0<μ.map Prod.fst {z}at hz
 rw[Measure.map_apply IY (measurableSet_singleton z)]at hz
 exact⟨z,ENNReal.toReal_pos hz.ne' (I2 _ _),tT⟩
lemma lO{A:Type*}[Ma A](μ:Me (af×A))
  [I4 μ](η:Me A)(z:af)(rm:μ {p | p.1=z}≠0)
  (bI:(μ {p | p.1=z})•η=(μ.restrict {p | p.1=z}).map Prod.snd):
  η=(ProbabilityTheory.cond μ {p | p.1=z}).map Prod.snd:=by
 rw[ProbabilityTheory.cond,Measure.map_smul,←bI,smul_smul,
  ENNReal.inv_mul_cancel rm (I2 _ _),one_smul]
lemma fW(μ:Me ar)(z:af){D:Set ag}(hD:Ms D):
  bd μ D {z}=(μ.restrict {p | p.1=z}).map Prod.snd D:=by
 rw[bd,Measure.map_apply IY (measurableSet_singleton z),
  Measure.restrict_apply (IY (measurableSet_singleton z)),Measure.map_apply I1 hD,
  Measure.restrict_apply (I1 hD),inter_comm]
 rfl
lemma pU(μ:Me ar)(η:Me ag)(z:af)
  {C U:Set ag}(hC:IsClosed C)(hU:IsOpen U)
  (tT:20000*bd μ (U\C) {z}<bd μ C {z})
  (bI:(μ {p | p.1=z})•η=(μ.restrict {p | p.1=z}).map Prod.snd):
  dM η C U:=by
 rw[fW μ z (hU.measurableSet.diff hC.measurableSet),
  fW μ z hC.measurableSet,←bI,Measure.smul_apply,Measure.smul_apply]at tT
 change 20000*(μ {p | p.1=z}*η (U\C))<μ {p | p.1=z}*η C at tT
 by_contra h
 have ga:η C≤20000*η (U\C):=le_of_not_gt h
 exact tT.not_ge ((mul_le_mul_right ga _).trans_eq (by ac_rfl))
end
section
open Classical Filter Finset ao MeasureTheory Set
open scoped ENNReal Topology
lemma cP.w6{G:ℕ→Fg af}{bO:∀n,(G n).Nonempty}
  (bX:dw G bO){U:Set ag}(hU:IsOpen U)(s:cP bX U):
  ∃t:cP bX U,t.width≤eX*s.width:=by
 have hq (n:ℕ):(s.cU n).Nonempty:=Finset.card_pos.mp (by have:=s.two n;omega)
 let A n:=bX.iA (s.index n)
 obtain⟨o,d,φ,μ,hd,gl,ga,o5,wk⟩:=lG s.cn s.two hq A s.o9 s.nk
 let P k:=bX.cU (s.index (φ k))
 let Q k:=s.cU (φ k)
 let O k:=o (φ k)
 let D k:=d (φ k)
 let g k:=bX.iA (s.index (φ k))
 have hQ (k:ℕ):(Q k).Nonempty:=hq (φ k)
 have cn:aA Q:=s.cn.da gl.tendsto_atTop
 have Bs:(μ:Me ar).map Prod.snd=(s.o9:Me ag):=
  AP (fun p:Pr ag=>(p:Me ag)) o5
 have te (j:Fin 2):(μ:Me ar).map (fun z=>aU j z.2)=
   av (s.rl j) s.width:=by
  rw[←s.lM j,←Bs,Measure.map_map (bZ j).measurable I1]
  rfl
 have sB:=mf P Q hQ (fun k=>s.subset (φ k)) cn bX.aF bX.f9
  (fun k=>bX.o7 (bX.gP (s.index (φ k)))) O D (fun k=>hd (φ k)) μ ga
  bX.di bX.gj.measurableSet bX.lv te
 have EK:dM ((μ:Me ar).map Prod.snd) bX.di U:=Bs▸s.pS
 obtain⟨z,rm,tT⟩:=jF (μ:Me ar) bX.gj hU EK sB
 let m:=(μ:Me ar).real {p | p.1=z}
 have hm:0< m:=rm
 have Bt:m≤eX:=by
  have ht:=wk z
  change((((μ:Me ar).map Prod.fst) {z}).toReal)≤_ at ht
  rw[Measure.map_apply IY (measurableSet_singleton z)]at ht
  exact ht
 obtain⟨ψ,r,η,uK,_,_,sub,two,uG,Bu,BZ,uH,bI⟩:=
  oA cn hQ O D (fun k=>hd (φ k)) g μ ga z rm
 let T k:=c3 (Q (ψ k)) (O (ψ k)) (D (ψ k)) z (r k)
 have Bv:(μ:Me ar) {p | p.1=z}≠0:=by
  intro he
  exact hm.ne' (by simp[m,measureReal_def,he])
 obtain⟨b,lM⟩:=s.qr bX φ gl O D (fun k=>hd (φ k)) μ hQ ga o5 z rm η
  (lO _ _ z Bv bI)
 have EL:=Bu.mul (s.gT.comp (gl.tendsto_atTop.comp uK.tendsto_atTop))
 have gT:Te (fun k=>((T k).card:ℝ)/(bX.cU (s.index (φ (ψ k)))).card)
   AB (𝓝 (s.width*m)):=by
  rw[mul_comm]
  apply EL.congr
  intro k
  change((T k).card:ℝ)/(Q (ψ k)).card*(((Q (ψ k)).card:ℝ)/(bX.cU (s.index (φ (ψ k)))).card)=_
  have hn:((Q (ψ k)).card:ℝ)≠0:=by exact_mod_cast card_ne_zero.mpr (hQ (ψ k))
  exact div_mul_div_cancel₀ hn
 let t:cP bX U:={
  index:=fun k=>s.index (φ (ψ k))
  lL:=s.lL.comp (gl.comp uK)
  cU:=T
  subset:=fun k=>(sub k).trans (s.subset _)
  two:=two
  cn:=uG
  width:=s.width*m
  gk:=mul_pos s.gk hm
  gT:=gT
  o9:=η
  nk:=uH
  rl:=b
  lM:=lM
  pS:=pU _ _ z bX.gj hU tT bI}
 exact⟨t,by change s.width*m≤_;nlinarith[AE Bt s.gk.le]⟩
end
section
open Finset ao MeasureTheory Metric
lemma rn:kr:=by
 by_contra h
 obtain⟨P,fN,cn⟩:=gN h
 let G n:=P (n+1)
 have two (n:ℕ):2≤(G n).card:=by have:=fN (n+1);dsimp[G];omega
 have hp (n:ℕ):(G n).Nonempty:=card_pos.mp (by have:=two n;omega)
 have xD:aA G:=cn.da (Filter.tendsto_add_atTop_nat 1)
 obtain⟨bX⟩:=ou G hp xD
 obtain⟨U,r,hU,hr,hs,hw⟩:=kC bX.lH bX.gj bX.tL
 exact jZ bX hr (qo bX two xD hw)
  (cP.w6 bX hU) (cP.ts bX hs)
end
section
open Filter Finset
open scoped EuclideanGeometry
lemma uI:∃c>(0:ℝ),∀ᶠ n:ℕ in AB,∀A:Fg (EuclideanSpace ℝ (Fin 2)),A.card=n→
  (∀T⊆(A:Set (EuclideanSpace ℝ (Fin 2))),T.ncard=4→¬EuclideanGeometry.Cospherical T)→
    ∃x∈A,(1/3+c)*(n:ℝ)<(((A.erase x).image fun y=>Do y x).card:ℝ):=by
 obtain⟨η,N,D6,h⟩:=rn
 refine⟨η,D6,eventually_atTop.2 ⟨N,fun n hn A hA hc=> ?_⟩⟩
 subst hA
 have hq:ai A:=by
  intro c r
  by_contra! h4
  obtain⟨T,hT,IT⟩:=Finset.exists_subset_card_eq h4
  exact hc T (fun y hy=>(rq.1 (hT hy)).1) (by rw[Set.ncard_coe_finset,IT])
   ⟨c,r,fun y hy=>(dist_comm y c).trans (rq.1 (hT hy)).2⟩
 have h:=h A hn hq
 by_contra! hf
 have pl:=AC hf
 simp only[sum_const,IX]at pl
 have he:∀x,((A.erase x).image fun y=>Do y x).card=j9 A x:=by
  intro x;unfold j9 mI;simp only[dist_comm]
 simp only[he]at pl
 unfold cI at h
 nlinarith
end
end gU
theorem OMA.solution:type_of% @Erdos654.erdos_654.parts.ii:=by
  obtain⟨c,hc,h⟩:=gU.uI
  refine⟨c,hc,h.mono fun n hn A hA hq=> ?_⟩
  obtain⟨x,hx,hl⟩:=hn A hA hq
  refine⟨x,hx,hl.trans_eq ?_⟩
  unfold distinctDistancesFrom
  congr!
