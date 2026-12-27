import FormalConjectures.GreensOpenProblems.«70»
import Mathlib
open _root_ renaming EReal->ER,Finset->Fi,abs_nonneg->Cz,div_le_iff₀->CA,
 mul_le_mul_of_nonneg_left->AE,mul_le_mul_of_nonneg_right->CK,smul_eq_mul->CF,Function.support->CJ,
 Nat.cast_nonneg->Cw,Real.sign->Cx,Set.mem_ofPred_eq->Cy
open Filter renaming Tendsto->Te,atTop->AB
open Finset renaming card_image_of_injOn->CR,card_le_card->AP,card_union_le->CO,filter_subset->CM,
 mem_filter->rq,mem_image->CD,mem_product->CE,range->CB,sum_add_distrib->CQ,sum_le_sum->CL
open MeasureTheory renaming Measure->Me,ProbabilityMeasure->Pr,measure_mono_null->CN,
 measure_ne_top->Co
open Metric renaming ball->AC,closedBall->CI
/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Author: Scott Duke Kominers.

Flattened, shortened adaptation for Lean 4.33.1 of https://github.com/scduko/Big-Line-or-Big-Clique
at commit e6aebb854c46d8960dbc08d1721d680f36a1e06e: BLBC/Main.lean, BLBC/Audit.lean and the BLBC files they import.
Paper: Scott Duke Kominers, A Proof of the Big Line or Big Clique Conjecture, Hexagon 2612.01532v1 (2026),
https://hexagonmath.org/2612.01532v1

Changes from the source: Lean 4.36 module syntax removed, some lemma names and calls adapted to this Mathlib, all files
joined into one, comments and unused declarations removed, names and spacing shortened by script to fit the size limit,
and a last theorem added that restates the result in the form of the target. The mathematics is unchanged.
-/
section
open Set
namespace aW
abbrev Pt:=ℝ×ℝ
lemma fa (p q:Pt):dist p q=max |p.1-q.1| |p.2-q.2|:=by
 simp [Prod.dist_eq,Real.dist_eq]
def ba (P:Fi Pt) (p q:Pt):Prop:=
 p≠q∧∀ r∈P,¬ Sbtw ℝ p r q
lemma ba.symm {P:Fi Pt} {p q:Pt} (h:ba P p q):ba P q p:=
 ⟨h.1.symm,fun r hr hb=>h.2 r hr (sbtw_comm.mp hb)⟩
lemma aD {P:Fi Pt} {p q:Pt} (hpq:p≠q)
  (h:¬ ba P p q):∃ r∈P,Sbtw ℝ p r q:=by
 by_contra h'
 push Not at h'
 exact h ⟨hpq,h'⟩
def aX (P S:Fi Pt):Prop:=
 S⊆P∧(S:Set Pt).Pairwise (ba P)
def aV (k:ℕ) (P:Fi Pt):Prop:=
 ∃ S⊆P,S.card=k∧Collinear ℝ (S:Set Pt)
def ao (k:ℕ) (P:Fi Pt):Prop:=
 ∀ S⊆P,S.card=k→¬ Collinear ℝ (S:Set Pt)
lemma f8 (k:ℕ) (P:Fi Pt):ao k P↔¬ aV k P:=by
 unfold ao aV
 constructor
 ·rintro h ⟨S,hS,hc,mE⟩; exact h S hS hc mE
 ·intro h S hS hc mE; exact h ⟨S,hS,hc,mE⟩
lemma aV.mono {k:ℕ} {P Q:Fi Pt} (h:aV k P) (hPQ:P⊆Q):
  aV k Q:=by
 obtain ⟨S,hS,hc,mE⟩:=h
 exact ⟨S,hS.trans hPQ,hc,mE⟩
lemma ao.mono {k:ℕ} {P Q:Fi Pt} (h:ao k Q) (hPQ:P⊆Q):
  ao k P:=
 fun S hS=>h S (hS.trans hPQ)
lemma aV.of_le {j k:ℕ} {P:Fi Pt} (h:aV k P) (hjk:j≤k):
  aV j P:=by
 obtain ⟨S,hS,hc,mE⟩:=h
 obtain ⟨T,Bu,hT⟩:=Finset.exists_subset_card_eq (hc ▸ hjk:j≤S.card)
 exact ⟨T,Bu.trans hS,hT,mE.subset (by exact_mod_cast Bu)⟩
lemma aK {s:Set Pt} {p q:Pt} (h:s⊆line[ℝ,p,q]):
  Collinear ℝ s:=by
 have:Collinear ℝ (line[ℝ,p,q]:Set Pt):=by
  rw [Collinear,← direction_affineSpan,AffineSubspace.affineSpan_coe,direction_affineSpan]
  exact collinear_pair ℝ p q
 exact this.subset h
def ak (P W:Fi Pt):Prop:=
 W⊆P∧∃ C:Set Pt,Convex ℝ C∧(W:Set Pt)=(P:Set Pt)∩C
lemma aQ (P:Fi Pt):ak P P:=
 ⟨subset_rfl,univ,convex_univ,by simp⟩
lemma kc (P:Fi Pt):ak P ∅:=
 ⟨Finset.empty_subset _,∅,convex_empty,by simp⟩
lemma ak.br {P W:Fi Pt} (hW:ak P W) {D:Set Pt}
  (hD:Convex ℝ D) [DecidablePred (·∈D)]:ak P (W.filter (·∈D)):=by
 obtain ⟨o6,C,hC,tS⟩:=hW
 refine ⟨(CM _ _).trans o6,C∩D,hC.inter hD,?_⟩
 ext x
 simp only [Finset.coe_filter,Cy,mem_inter_iff,Finset.mem_coe]
 have:=Set.ext_iff.mp tS x
 simp only [Finset.mem_coe,mem_inter_iff] at this
 tauto
lemma ak.trans {P W V:Fi Pt} (hW:ak P W) (hV:ak W V):
  ak P V:=by
 obtain ⟨o6,C,hC,tS⟩:=hW
 obtain ⟨hVW,D,hD,hVD⟩:=hV
 refine ⟨hVW.trans o6,C∩D,hC.inter hD,?_⟩
 rw [hVD,tS,inter_assoc]
lemma ak.lb {P W:Fi Pt} (hW:ak P W) {p q r:Pt}
  (hp:p∈W) (hq:q∈W) (hr:r∈P) (h:Wbtw ℝ p r q):r∈W:=by
 obtain ⟨-,C,hC,tS⟩:=hW
 have hpC:p∈C:=(Set.ext_iff.mp tS p).mp hp |>.2
 have hqC:q∈C:=(Set.ext_iff.mp tS q).mp hq |>.2
 have hrC:r∈C:=hC.segment_subset hpC hqC (mem_segment_iff_wbtw.mpr h)
 have:r∈(W:Set Pt):=by rw [tS]; exact ⟨hr,hrC⟩
 exact this
lemma ak.gk {P W:Fi Pt} (hW:ak P W) {p q:Pt}
  (hp:p∈W) (hq:q∈W):ba W p q↔ba P p q:=by
 constructor
 ·rintro ⟨hpq,h⟩
  exact ⟨hpq,fun r hr hb=>h r (hW.lb hp hq hr hb.wbtw) hb⟩
 ·rintro ⟨hpq,h⟩
  exact ⟨hpq,fun r hr=>h r (hW.1 hr)⟩
lemma ak.gL {P W S:Fi Pt} (hW:ak P W) (oR:S⊆W):
  aX W S↔aX P S:=by
 constructor
 ·rintro ⟨-,h⟩
  exact ⟨oR.trans hW.1,fun a ha b hb hab=>(hW.gk (oR ha) (oR hb)).mp (h ha hb hab)⟩
 ·rintro ⟨-,h⟩
  exact ⟨oR,fun a ha b hb hab=>(hW.gk (oR ha) (oR hb)).mpr (h ha hb hab)⟩
def dU (k M:ℕ) (P:Fi Pt):Prop:=
 ao k P∧
  ∀ W:Fi Pt,ak P W→W.card=M→∀ p∈P,p∉W→∃ q∈W,¬ ba P p q
lemma dU.b9 {k M:ℕ} {P W:Fi Pt} (hP:dU k M P) (hW:ak P W):
  dU k M W:=by
 refine ⟨hP.1.mono hW.1,fun V hV tX p hp hpV=>?_⟩
 obtain ⟨q,hqV,hq⟩:=hP.2 V (hW.trans hV) tX p (hW.1 hp) hpV
 refine ⟨q,hqV,fun h=>hq ((hW.gk hp (hV.1 hqV)).mp h)⟩
end aW
end
section
open Set
namespace aW
open scoped Classical
def lin (t:ℝ):Pt →ₗ[ℝ] ℝ:=LinearMap.fst ℝ ℝ ℝ+t•LinearMap.snd ℝ ℝ ℝ
@[simp] lemma lO (t:ℝ) (p:Pt):lin t p=p.1+t*p.2:=by
 simp [lin]
noncomputable abbrev dM:Pt →ᵃ[ℝ] ℝ:=AffineMap.fst
@[simp] lemma lF (p:Pt):dM p=p.1:=rfl
lemma bT (P:Fi Pt):∃ t:ℝ,Set.InjOn (lin t) P:=by
 let bad:Fi ℝ:=(P ×ˢ P).image (fun x=>-(x.1.1-x.2.1)/(x.1.2-x.2.2))
 obtain ⟨t,ht⟩:=Infinite.exists_notMem_finset bad
 refine ⟨t,fun p hp q hq hpq=>?_⟩
 simp only [lO] at hpq
 by_cases h2:p.2=q.2
 ·have h1:p.1=q.1:=by rw [h2] at hpq; linarith
  exact Prod.ext h1 h2
 ·exfalso
  apply ht
  refine CD.mpr ⟨(p,q),CE.mpr ⟨hp,hq⟩,?_⟩
  have:p.2-q.2≠0:=sub_ne_zero.mpr h2
  field_simp
  linarith
lemma a5 {W:Fi Pt} {f:Pt→ℝ} (hf:Set.InjOn f W) {m:ℕ}
  (hm:m≤W.card):∃ S⊆W,S.card=m∧∀ a∈S,∀ b∈W \ S,f a<f b:=by
 induction m with
 | zero=>exact ⟨∅,Finset.empty_subset _,rfl,by simp⟩
 | succ m ih=>
  obtain ⟨S,oR,qA,hS⟩:=ih (by omega)
  have mC:(W \ S).Nonempty:=by
   rw [← Finset.card_pos,Finset.card_sdiff_of_subset oR]; omega
  obtain ⟨mH,nN,m5⟩:=(W \ S).exists_min_image f mC
  have qO:mH∉S:=(Finset.mem_sdiff.mp nN).2
  refine ⟨insert mH S,Finset.insert_subset (Finset.mem_sdiff.mp nN).1 oR,?_,?_⟩
  ·rw [Finset.card_insert_of_notMem qO,qA]
  ·intro a ha b hb
   have yr:=(Finset.mem_sdiff.mp hb).1
   have xu:b∉insert mH S:=(Finset.mem_sdiff.mp hb).2
   rcases Finset.mem_insert.mp ha with rfl | ha
   ·have v3:b∈W \ S:=
     Finset.mem_sdiff.mpr ⟨yr,fun h=>xu (Finset.mem_insert_of_mem h)⟩
    refine lt_of_le_of_ne (m5 b v3) (fun h=>?_)
    have:=hf (Finset.mem_sdiff.mp nN).1 yr h
    exact xu (this ▸ Finset.mem_insert_self _ _)
   ·exact hS a ha b (Finset.mem_sdiff.mpr ⟨yr,fun h=>xu (Finset.mem_insert_of_mem h)⟩)
lemma iV {P W:Fi Pt} (hW:ak P W) {f:Pt →ₗ[ℝ] ℝ}
  (hf:Set.InjOn f W) {m:ℕ} (hm:m≤W.card):
  ∃ S⊆W,S.card=m∧ak P S∧ak P (W \ S):=by
 obtain ⟨S,oR,qA,hS⟩:=a5 hf hm
 refine ⟨S,oR,qA,?_⟩
 rcases S.eq_empty_or_nonempty with rfl | mC
 ·simpa using ⟨kc P,hW⟩
 obtain ⟨nx,px,n8⟩:=S.exists_max_image f mC
 have key:∀ q∈W,q∈S↔f q≤f nx:=by
  intro q hq
  refine ⟨fun h=>n8 q h,fun h=>?_⟩
  by_contra vW
  have:=hS nx px q (Finset.mem_sdiff.mpr ⟨hq,vW⟩)
  linarith
 have Bh:S=W.filter (·∈{w | f w≤f nx}):=by
  ext q
  simp only [rq,Cy]
  exact ⟨fun h=>⟨oR h,(key q (oR h)).mp h⟩,fun h=>(key q h.1).mpr h.2⟩
 have wC:W \ S=W.filter (·∈{w | f nx<f w}):=by
  ext q
  simp only [Finset.mem_sdiff,rq,Cy]
  constructor
  ·rintro ⟨hq,vW⟩; exact ⟨hq,lt_of_not_ge (fun h=>vW ((key q hq).mpr h))⟩
  ·rintro ⟨hq,mF⟩; exact ⟨hq,fun h=>absurd ((key q hq).mp h) (not_le.mpr mF)⟩
 refine ⟨?_,?_⟩
 ·rw [Bh]; exact hW.br (convex_halfSpace_le f.isLinear _)
 ·rw [wC]; exact hW.br (convex_halfSpace_gt f.isLinear _)
noncomputable def cu (P:Fi Pt) (x:Pt →ᵃ[ℝ] ℝ) (α β:ℝ):Fi Pt:=
 P.filter (fun p=>α≤x p∧x p≤β)
lemma fo {k M:ℕ} {P:Fi Pt} (hP:dU k M P) {W:Fi Pt}
  (hW:ak P W) {p:Pt} (hp:p∈P) (o2:p∉W):
  W.card/M≤(W.filter (fun q=>¬ ba P p q)).card:=by
 obtain ⟨t,ht⟩:=bT P
 suffices H:∀ n,∀ W:Fi Pt,W.card=n→ak P W→p∉W→
   W.card/M≤(W.filter (fun q=>¬ ba P p q)).card from H _ W rfl hW o2
 intro n
 induction n using Nat.strong_induction_on with
 | _ n ih=>
 intro W yS hW o2
 rcases Nat.lt_or_ge W.card M with mF | wK
 ·simp [Nat.div_eq_of_lt mF]
 rcases Nat.eq_zero_or_pos M with xJ | ra
 ·simp [xJ]
 obtain ⟨S,oR,qA,hS,hWS⟩:=
  iV hW (ht.mono (by exact_mod_cast hW.1)) wK
 obtain ⟨q,vW,hq⟩:=hP.2 S hS qA p hp (fun h=>o2 (oR h))
 have mz:(W \ S).card=W.card-M:=by rw [Finset.card_sdiff_of_subset oR,qA]
 have hrec:=ih (W.card-M) (by omega) (W \ S) mz hWS
  (fun h=>o2 (Finset.sdiff_subset h))
 rw [mz] at hrec
 have hqn:q∉(W \ S).filter (fun q=>¬ ba P p q):=by
  simp [vW]
 have my:insert q ((W \ S).filter (fun q=>¬ ba P p q))⊆
   W.filter (fun q=>¬ ba P p q):=by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  ·exact rq.mpr ⟨oR vW,hq⟩
  ·exact rq.mpr ⟨(Finset.mem_sdiff.mp (rq.mp hx).1).1,
    (rq.mp hx).2⟩
 have:=AP my
 rw [Finset.card_insert_of_notMem hqn] at this
 rw [Nat.div_eq_sub_div ra wK]
 omega
lemma fh {k:ℕ} {P:Fi Pt} (hP:ao k P) {p q:Pt} (hp:p∈P)
  (hq:q∈P) (hpq:p≠q):
  (P.filter (fun r=>r≠p∧r≠q∧r∈line[ℝ,p,q])).card≤k-3:=by
 by_contra mF
 push Not at mF
 set T:=P.filter (fun r=>r≠p∧r≠q∧r∈line[ℝ,p,q])
 obtain ⟨T',uc,hT'c⟩:=Finset.exists_subset_card_eq (show k-2≤T.card by omega)
 have hpT:p∉T':=fun h=>((rq.mp (uc h)).2.1) rfl
 have hqT:q∉T':=fun h=>((rq.mp (uc h)).2.2.1) rfl
 have hk:2≤k:=by
  by_contra hk
  have sh:k≤({p,q}:Fi Pt).card:=by rw [Finset.card_pair hpq]; omega
  obtain ⟨S,hS,qA⟩:=Finset.exists_subset_card_eq sh
  have my:S⊆P:=hS.trans (by simp [Finset.insert_subset_iff,hp,hq])
  exact hP S my qA (aK (p:=p) (q:=q) (by
   intro x hx
   have:=hS hx
   simp only [Finset.mem_insert,Finset.mem_singleton] at this
   rcases this with rfl | rfl
   ·exact left_mem_affineSpan_pair ℝ _ _
   ·exact right_mem_affineSpan_pair ℝ _ _))
 apply hP (insert p (insert q T'))
 ·refine Finset.insert_subset hp (Finset.insert_subset hq ?_)
  exact uc.trans (CM _ _)
 ·rw [Finset.card_insert_of_notMem (by simp [hpq,hpT]),Finset.card_insert_of_notMem hqT,
   hT'c]
  omega
 ·apply aK (p:=p) (q:=q)
  intro x hx
  simp only [Finset.coe_insert,mem_insert_iff,Finset.mem_coe] at hx
  rcases hx with rfl | rfl | hx
  ·exact left_mem_affineSpan_pair ℝ _ _
  ·exact right_mem_affineSpan_pair ℝ _ _
  ·exact (rq.mp (uc hx)).2.2.2
lemma dv {k:ℕ} {Q S:Fi Pt} (hQ:ao k Q) (hSQ:S⊆Q)
  (mE:Collinear ℝ (S:Set Pt)):S.card<k:=by
 by_contra h
 push Not at h
 obtain ⟨T,Bu,Cd⟩:=Finset.exists_subset_card_eq h
 exact hQ T (Bu.trans hSQ) Cd (mE.subset (by exact_mod_cast Bu))
lemma en {p q z:Pt} (hpq:p≠q)
  (h:(z.2-q.2)*(p.1-q.1)-(p.2-q.2)*(z.1-q.1)=0):z∈line[ℝ,q,p]:=by
 by_cases h1:p.1=q.1
 ·have h2:p.2-q.2≠0:=sub_ne_zero.mpr (fun e=>hpq (Prod.ext h1 e))
  rw [h1,sub_self,mul_zero,zero_sub,neg_eq_zero,mul_eq_zero] at h
  have oI:z.1=q.1:=by
   rcases h with h | h
   ·exact absurd h h2
   ·linarith
  have:=AffineMap.lineMap_mem_affineSpan_pair ((z.2-q.2)/(p.2-q.2)) q p
  convert this using 1
  rw [AffineMap.lineMap_apply_module]
  ext
  ·simp only [Prod.fst_add,Prod.smul_fst,CF,h1,oI]; ring
  ·simp only [Prod.snd_add,Prod.smul_snd,CF]; field_simp; ring
 ·have qC:p.1-q.1≠0:=sub_ne_zero.mpr h1
  have:=AffineMap.lineMap_mem_affineSpan_pair ((z.1-q.1)/(p.1-q.1)) q p
  convert this using 1
  rw [AffineMap.lineMap_apply_module]
  ext
  ·simp only [Prod.fst_add,Prod.smul_fst,CF]; field_simp; ring
  ·simp only [Prod.snd_add,Prod.smul_snd,CF]; field_simp
   linear_combination h
noncomputable def bW (P:Fi Pt):Fi (Fi Pt):=
 (P.powersetCard 3).filter (fun S=>Collinear ℝ (S:Set Pt))
noncomputable def ai (oa oe n9:Fi Pt):Fi (Pt×Pt×Pt):=
 (oa ×ˢ oe ×ˢ n9).filter (fun t=>t.1≠t.2.1∧t.1≠t.2.2∧t.2.1≠t.2.2∧
   Collinear ℝ ({t.1,t.2.1,t.2.2}:Set Pt))
lemma ip {a r b x y z:Pt} (h:Sbtw ℝ a r b) (h':Sbtw ℝ y x z)
  (hy:y=a∨y=r∨y=b) (hx:x=a∨x=r∨x=b) (hz:z=a∨z=r∨z=b):
  x=r:=by
 have qB:x≠y:=h'.ne_left
 have ze:x≠z:=h'.ne_right
 have hyz:y≠z:=h'.left_ne_right
 rcases hx with rfl | rfl | rfl
 ·
  exfalso
  have hw:Wbtw ℝ r x b:=by
   rcases hy with rfl | rfl | rfl<;>rcases hz with rfl | rfl | rfl
   all_goals
    first
    | exact absurd rfl qB
    | exact absurd rfl ze
    | exact absurd rfl hyz
    | exact h'.wbtw
    | exact wbtw_comm.mp h'.wbtw
  exact h.left_ne ((h.wbtw.swap_left_iff).mp hw)
 ·rfl
 ·exfalso
  have hw:Wbtw ℝ a x r:=by
   rcases hy with rfl | rfl | rfl<;>rcases hz with rfl | rfl | rfl
   all_goals
    first
    | exact absurd rfl qB
    | exact absurd rfl ze
    | exact absurd rfl hyz
    | exact h'.wbtw
    | exact wbtw_comm.mp h'.wbtw
  exact h.ne_right ((h.wbtw.swap_right_iff).mp hw)
lemma de {P A B:Fi Pt} (hA:A⊆P) (hB:B⊆P)
  (tZ:Disjoint A B):
  ((A ×ˢ B).filter (fun x=>¬ ba P x.1 x.2)).card≤(bW P).card:=by
 have mC:∀ x∈(A ×ˢ B).filter (fun x=>¬ ba P x.1 x.2),x.1≠x.2:=by
  intro x hx h
  have hx:=CE.mp (rq.mp hx).1
  exact Finset.disjoint_left.mp tZ hx.1 (h ▸ hx.2)
 have AI:∀ x∈(A ×ˢ B).filter (fun x=>¬ ba P x.1 x.2),∃ r∈P,Sbtw ℝ x.1 r x.2:=
  fun x hx=>aD (mC x hx) (rq.mp hx).2
 let oE:Pt×Pt→Pt:=fun x=>
  if h:∃ r∈P,Sbtw ℝ x.1 r x.2 then h.choose else x.1
 have n7:∀ x∈(A ×ˢ B).filter (fun x=>¬ ba P x.1 x.2),
   oE x∈P∧Sbtw ℝ x.1 (oE x) x.2:=by
  intro x hx
  simp only [oE,AI x hx,↓reduceDIte]
  exact (AI x hx).choose_spec
 let F:Pt×Pt→Fi Pt:=fun x=>{x.1,oE x,x.2}
 apply Finset.card_le_card_of_injOn F
 ·intro x hx
  obtain ⟨hrP,hs⟩:=n7 x hx
  have qy:=CE.mp (rq.mp hx).1
  simp only [bW,Finset.coe_filter,Cy,Finset.mem_powersetCard,F]
  refine ⟨⟨?_,?_⟩,?_⟩
  ·simp [Finset.insert_subset_iff,hA qy.1,hB qy.2,hrP]
  ·rw [Finset.card_insert_of_notMem,Finset.card_pair hs.ne_right]
   simp [hs.left_ne,hs.left_ne_right]
  ·simpa using hs.wbtw.collinear
 ·intro x hx x' qy hF
  obtain ⟨-,hs⟩:=n7 x hx
  obtain ⟨-,r7⟩:=n7 x' qy
  have uR:=CE.mp (rq.mp hx).1
  have zA:=CE.mp (rq.mp qy).1
  simp only [F] at hF
  have mem:∀ u,u∈({x'.1,oE x',x'.2}:Fi Pt)→u=x.1∨u=oE x∨u=x.2:=by
   intro u hu; rw [← hF] at hu; simpa using hu
  have o5:oE x'=oE x:=
   ip hs r7 (mem _ (by simp)) (mem _ (by simp)) (mem _ (by simp))
  have h1:x'.1=x.1:=by
   rcases mem x'.1 (by simp) with h | h | h
   ·exact h
   ·exact absurd (h.trans o5.symm) r7.left_ne
   ·exact absurd (h ▸ uR.2) (Finset.disjoint_left.mp tZ zA.1)
  have h2:x'.2=x.2:=by
   rcases mem x'.2 (by simp) with h | h | h
   ·exact absurd (h ▸ uR.1) (Finset.disjoint_right.mp tZ zA.2)
   ·exact absurd (h.trans o5.symm) r7.ne_right.symm
   ·exact h
  exact Prod.ext h1.symm h2.symm
lemma iQ {k M:ℕ} {P:Fi Pt} (hP:dU k M P):
  (P.card/2)*((P.card-P.card/2)/M)≤(bW P).card:=by
 obtain ⟨t,ht⟩:=bT P
 obtain ⟨A,v7,pB,-,hB⟩:=
  iV (aQ P) ht (show P.card/2≤P.card by omega)
 have hBc:(P \ A).card=P.card-P.card/2:=by rw [Finset.card_sdiff_of_subset v7,pB]
 have nX:Disjoint A (P \ A):=Finset.disjoint_sdiff
 refine le_trans ?_ (de v7 Finset.sdiff_subset nX)
 rw [Finset.card_filter,Finset.sum_product,← hBc,← pB]
 rw [show A.card*((P \ A).card/M)=∑ _a∈A,(P \ A).card/M by simp]
 refine CL (fun a ha=>?_)
 rw [← Finset.card_filter]
 exact fo hP hB (v7 ha) (fun h=>(Finset.mem_sdiff.mp h).2 ha)
end aW
end
section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace aW
noncomputable def bV {α:Type*} [MeasurableSpace α] (f:Pt→α) (P:Fi Pt):
  Me α:=
 ((P.card:ℝ≥0∞)⁻¹)•∑ p∈P,Measure.dirac (f p)
lemma jU {α:Type*} [MeasurableSpace α] (f:Pt→α) {P:Fi Pt}
  (hP:P.Nonempty):bV f P univ=1:=by
 have hc:(P.card:ℝ≥0∞)≠0:=by exact_mod_cast hP.card_pos.ne'
 simp only [bV,Measure.smul_apply,Measure.coe_finsetSum,Finset.sum_apply,measure_univ,
  Finset.sum_const,nsmul_eq_mul,mul_one,CF]
 exact ENNReal.inv_mul_cancel hc (by simp)
noncomputable def ag {α:Type*} [MeasurableSpace α] (f:Pt→α) (P:Fi Pt)
  (hP:P.Nonempty):Pr α:=
 ⟨bV f P,⟨jU f hP⟩⟩
def bG (p:Pt):ℝ×ER:=(p.1,(p.2:ER))
lemma lj (p:Pt):(bG p).1=p.1:=rfl
lemma cS:Continuous bG:=
 continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd)
noncomputable def aa {α:Type*} [MeasurableSpace α] (μ:Me α):Me α:=
 μ.restrict {z | μ {z}=0}
def aF {α:Type*} [MeasurableSpace α] (μ:Me α):Prop:=
 aa μ=0
def cw {α:Type*} [MeasurableSpace α] (μ:Me α):Prop:=
 ∀ z,μ {z}=0
def ar {α:Type*} [PseudoMetricSpace α] [MeasurableSpace α] (μ:Me α) (z:α):
  Prop:=
 ∀ ε>0,0<μ (AC z ε)
lemma bx {α:Type*} [MeasurableSpace α] (μ:Me α):aa μ≤μ:=
 Measure.restrict_le_self
lemma c6 {α:Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  (μ:Me α) (z:α):aa μ {z}=0:=by
 rw [aa,Measure.restrict_apply (measurableSet_singleton z)]
 by_cases hz:μ {z}=0
 ·exact CN inter_subset_left hz
 ·have:{z}∩{w | μ {w}=0}=∅:=by
   ext w
   simp only [mem_inter_iff,mem_singleton_iff,Cy,mem_empty_iff_false,
    iff_false,not_and]
   rintro rfl
   exact hz
  rw [this,measure_empty]
lemma au {α:Type*} [MeasurableSpace α]
  [MeasurableSingletonClass α] (μ:Me α) [IsFiniteMeasure μ]:
  MeasurableSet {z | μ {z}=0}:=by
 have:{z | μ {z}=0}={z | 0<μ {z}}ᶜ:=by
  ext z; simp [pos_iff_ne_zero]
 rw [this]
 exact (Measure.countable_meas_pos_of_disjoint_iUnion (fun z=>measurableSet_singleton z)
  (fun x y qB=>Set.disjoint_singleton.mpr qB)).measurableSet.compl
lemma cn {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSingletonClass α] [MeasurableSingletonClass β] (μ:Me α) [IsFiniteMeasure μ]
  {g:α→β} (hg:Measurable g) (hinj:Function.Injective g) {G:Set β}
  (hG:MeasurableSet G):aa (μ.map g) G=aa μ (g ⁻¹' G):=by
 unfold aa
 rw [Measure.restrict_apply hG,
  Measure.map_apply hg (hG.inter (au _)),
  Measure.restrict_apply (hg hG)]
 congr 1
 ext z
 simp only [mem_inter_iff,mem_preimage,Cy]
 rw [Measure.map_apply hg (measurableSet_singleton _)]
 have:g ⁻¹' {g z}={z}:=by
  ext w; simp [hinj.eq_iff]
 rw [this]
def IsLine (L:Set Pt):Prop:=
 ∃ a b c:ℝ,(a,b)≠(0,0)∧L={p | a*p.1+b*p.2=c}
lemma IsLine.isClosed {L:Set Pt} (hL:IsLine L):IsClosed L:=by
 obtain ⟨a,b,c,-,rfl⟩:=hL
 exact isClosed_eq (by fun_prop) continuous_const
def square (R:ℝ):Set Pt:=Icc (-R) R ×ˢ Icc (-R) R
lemma i9 (R:ℝ):IsCompact (square R):=isCompact_Icc.prod isCompact_Icc
structure a6 (k M:ℕ) where
 P:ℕ→Fi Pt
 gF:∀ n,dU k M (P n)
 nonempty:∀ n,(P n).Nonempty
 av:Te (fun n=>(P n).card) AB AB
def al (A:Pt ≃ₗ[ℝ] Pt) (c:Pt) (ρ:ℝ):Set Pt:=
 {p | ∃ v:Pt,v.1 ^ 2+v.2 ^ 2≤ρ ^ 2∧p=c+A v}
structure ab where
 mult:Pt→ℕ
 bH:∀ s:Set Pt,Bornology.IsBounded s→(s∩CJ mult).Finite
namespace ab
noncomputable def mass (ξ:ab) (s:Set Pt):ℕ:=
 ∑ᶠ p∈s,ξ.mult p
def aY (ξ:ab):Prop:=
 (CJ ξ.mult).Infinite
def Doubling (ξ:ab) (D:ℕ):Prop:=
 ∀ (A:Pt ≃ₗ[ℝ] Pt) (c:Pt),ξ.mass (al A c 2)≤D*(1+ξ.mass (al A c 1))
end ab
end aW
end
section
open Set
namespace aW
open scoped Classical
structure aA (g h:Pt→Pt) (H H':Set Pt):Prop where
 bY:Convex ℝ H
 bL:Convex ℝ H'
 mapsTo:MapsTo g H H'
 aO:MapsTo h H' H
 left_inv:∀ p∈H,h (g p)=p
 right_inv:∀ p∈H',g (h p)=p
 bE:∀ p∈H,∀ r∈H,∀ q∈H,Wbtw ℝ (g p) (g r) (g q)↔Wbtw ℝ p r q
namespace aA
variable {g h:Pt→Pt} {H H':Set Pt}
lemma injOn (e:aA g h H H'):InjOn g H:=fun p hp q hq hpq=>by
 rw [← e.left_inv p hp,← e.left_inv q hq,hpq]
lemma symm (e:aA g h H H'):aA h g H' H where
 bY:=e.bL
 bL:=e.bY
 mapsTo:=e.aO
 aO:=e.mapsTo
 left_inv:=e.right_inv
 right_inv:=e.left_inv
 bE p hp r hr q hq:=by
  rw [← e.bE _ (e.aO hp) _ (e.aO hr) _ (e.aO hq),
   e.right_inv p hp,e.right_inv r hr,e.right_inv q hq]
lemma comp {g₂ h₂:Pt→Pt} {H'':Set Pt} (e:aA g h H H')
  (qV:aA g₂ h₂ H' H''):aA (g₂∘g) (h∘h₂) H H'' where
 bY:=e.bY
 bL:=qV.bL
 mapsTo:=qV.mapsTo.comp e.mapsTo
 aO:=e.aO.comp qV.aO
 left_inv p hp:=by
  simp only [Function.comp_apply,qV.left_inv _ (e.mapsTo hp),e.left_inv p hp]
 right_inv p hp:=by
  simp only [Function.comp_apply,e.right_inv _ (qV.aO hp),qV.right_inv p hp]
 bE p hp r hr q hq:=by
  simp only [Function.comp_apply]
  rw [qV.bE _ (e.mapsTo hp) _ (e.mapsTo hr) _ (e.mapsTo hq),e.bE p hp r hr q hq]
lemma sbtw_iff (e:aA g h H H') {p r q:Pt} (hp:p∈H) (hr:r∈H)
  (hq:q∈H):Sbtw ℝ (g p) (g r) (g q)↔Sbtw ℝ p r q:=by
 unfold Sbtw
 rw [e.bE p hp r hr q hq,e.injOn.ne_iff hr hp,e.injOn.ne_iff hr hq]
lemma j9 (e:aA g h H H') {P:Fi Pt} (hP:(P:Set Pt)⊆H)
  {p q:Pt} (hp:p∈H) (hq:q∈H):ba (P.image g) (g p) (g q)↔ba P p q:=by
 unfold ba
 rw [e.injOn.ne_iff hp hq]
 refine and_congr_right fun _=>?_
 constructor
 ·intro h' r hr hb
  exact h' (g r) (Finset.mem_image_of_mem g hr) ((e.sbtw_iff hp (hP hr) hq).mpr hb)
 ·intro h' r' tT hb
  obtain ⟨r,hr,rfl⟩:=CD.mp tT
  exact h' r hr ((e.sbtw_iff hp (hP hr) hq).mp hb)
lemma kI (e:aA g h H H') {C:Set Pt} (hC:Convex ℝ C):
  Convex ℝ (g '' (C∩H)):=by
 intro u hu v hv a b ha hb hab
 obtain ⟨x,⟨hxC,hxH⟩,rfl⟩:=hu
 obtain ⟨y,⟨hyC,hyH⟩,rfl⟩:=hv
 set w:=a•g x+b•g y
 have wb:w∈segment ℝ (g x) (g y):=⟨a,b,ha,hb,hab,rfl⟩
 have w8:w∈H':=e.bL.segment_subset (e.mapsTo hxH) (e.mapsTo hyH) wb
 have hhw:h w∈H:=e.aO w8
 have Aq:Wbtw ℝ (g x) (g (h w)) (g y):=by
  rw [e.right_inv w w8]; exact mem_segment_iff_wbtw.mp wb
 rw [e.bE x hxH _ hhw y hyH] at Aq
 refine ⟨h w,⟨hC.segment_subset hxC hyC (mem_segment_iff_wbtw.mpr Aq),hhw⟩,?_⟩
 exact e.right_inv w w8
lemma fU (e:aA g h H H') {P W:Fi Pt} (hP:(P:Set Pt)⊆H)
  (hW:ak P W):ak (P.image g) (W.image g):=by
 obtain ⟨o6,C,hC,tS⟩:=hW
 refine ⟨Finset.image_subset_image o6,g '' (C∩H),e.kI hC,?_⟩
 ext z
 simp only [Finset.coe_image,mem_image,Finset.mem_coe,mem_inter_iff]
 constructor
 ·rintro ⟨w,hw,rfl⟩
  have:=(Set.ext_iff.mp tS w).mp hw
  exact ⟨⟨w,this.1,rfl⟩,⟨w,⟨this.2,hP this.1⟩,rfl⟩⟩
 ·rintro ⟨⟨p,hp,rfl⟩,⟨c,⟨hcC,hcH⟩,hcp⟩⟩
  have hcp':c=p:=e.injOn hcH (hP hp) hcp
  subst hcp'
  exact ⟨c,(Set.ext_iff.mp tS c).mpr ⟨hp,hcC⟩,rfl⟩
lemma fy (e:aA g h H H') {S:Set Pt} (hS:S⊆H)
  (mE:Collinear ℝ S):Collinear ℝ (g '' S):=by
 by_cases my:∃ a∈S,∃ b∈S,a≠b
 ·obtain ⟨a,ha,b,hb,hab⟩:=my
  apply aK (p:=g a) (q:=g b)
  rintro _ ⟨c,hc,rfl⟩
  have zb:Collinear ℝ ({a,b,c}:Set Pt):=
   mE.subset (by simp [Set.insert_subset_iff,ha,hb,hc])
  have hg3:Collinear ℝ ({g a,g b,g c}:Set Pt):=by
   rcases zb.wbtw_or_wbtw_or_wbtw with hw | hw | hw
   ·exact ((e.bE _ (hS ha) _ (hS hb) _ (hS hc)).mpr hw).collinear
   ·have:=((e.bE _ (hS hb) _ (hS hc) _ (hS ha)).mpr hw).collinear
    refine this.subset ?_
    intro x hx; simp only [mem_insert_iff,mem_singleton_iff] at hx ⊢; tauto
   ·have:=((e.bE _ (hS hc) _ (hS ha) _ (hS hb)).mpr hw).collinear
    refine this.subset ?_
    intro x hx; simp only [mem_insert_iff,mem_singleton_iff] at hx ⊢; tauto
  exact hg3.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp)
   ((e.injOn.ne_iff (hS ha) (hS hb)).mpr hab)
 ·push Not at my
  have:(g '' S).Subsingleton:=by
   rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
   rw [my a ha b hb]
  rcases this.eq_empty_or_singleton with h | ⟨x,h⟩
  ·rw [h]; exact collinear_empty ℝ Pt
  ·rw [h]; exact collinear_singleton ℝ x
lemma iA (e:aA g h H H') {k:ℕ} {P:Fi Pt}
  (hP:(P:Set Pt)⊆H) (hno:ao k P):ao k (P.image g):=by
 intro S' vO mz mE
 have vf:(S':Set Pt)⊆H':=by
  intro z hz
  obtain ⟨p,hp,rfl⟩:=CD.mp (vO hz)
  exact e.mapsTo (hP hp)
 apply hno (S'.image h)
 ·intro p hp
  obtain ⟨z,hz,rfl⟩:=CD.mp hp
  obtain ⟨q,hq,rfl⟩:=CD.mp (vO hz)
  rw [e.left_inv q (hP hq)]; exact hq
 ·rw [CR (e.symm.injOn.mono vf),mz]
 ·rw [Finset.coe_image]; exact e.symm.fy vf mE
lemma gp (e:aA g h H H') {k M:ℕ} {P:Fi Pt}
  (hP:(P:Set Pt)⊆H) (hF:dU k M P):dU k M (P.image g):=by
 refine ⟨e.iA hP hF.1,fun W' qe hW'c p' sO z2=>?_⟩
 have zZ:((P.image g:Fi Pt):Set Pt)⊆H':=by
  intro z hz
  obtain ⟨p,hp,rfl⟩:=CD.mp hz
  exact e.mapsTo (hP hp)
 have B8:(P.image g).image h=P:=by
  ext x
  simp only [CD]
  constructor
  ·rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩; rw [e.left_inv p (hP hp)]; exact hp
  ·intro hx; exact ⟨g x,⟨x,hx,rfl⟩,e.left_inv x (hP hx)⟩
 have hW:=e.symm.fU zZ qe
 rw [B8] at hW
 obtain ⟨p,hp,rfl⟩:=CD.mp sO
 have hpH:=hP hp
 have q9:(W':Set Pt)⊆H':=fun z hz=>zZ (qe.1 hz)
 have mz:(W'.image h).card=M:=by
  rw [CR (e.symm.injOn.mono q9),hW'c]
 have o2:p∉W'.image h:=by
  intro o2
  obtain ⟨z,hz,hzp⟩:=CD.mp o2
  apply z2
  rw [← hzp,e.right_inv z (q9 hz)]; exact hz
 obtain ⟨q,hq,hnot⟩:=hF.2 _ hW mz p hp o2
 obtain ⟨z,hz,rfl⟩:=CD.mp hq
 refine ⟨z,hz,fun p6=>hnot ?_⟩
 have hzH:=e.aO (q9 hz)
 rw [← e.j9 hP hpH hzH,e.right_inv z (q9 hz)]
 exact p6
lemma congr {g':Pt→Pt} (e:aA g h H H') (rF:∀ p∈H,g p=g' p):
  aA g' h H H' where
 bY:=e.bY
 bL:=e.bL
 mapsTo p hp:=rF p hp ▸ e.mapsTo hp
 aO:=e.aO
 left_inv p hp:=by rw [← rF p hp,e.left_inv p hp]
 right_inv p hp:=by rw [← rF _ (e.aO hp),e.right_inv p hp]
 bE p hp r hr q hq:=by
  rw [← rF p hp,← rF r hr,← rF q hq,e.bE p hp r hr q hq]
end aA
lemma bO (A:Pt ≃ᵃ[ℝ] Pt) {H H':Set Pt} (hH:Convex ℝ H)
  (hH':Convex ℝ H') (sy:MapsTo A H H') (xP:MapsTo A.symm H' H):
  aA A A.symm H H' where
 bY:=hH
 bL:=hH'
 mapsTo:=sy
 aO:=xP
 left_inv p _:=A.symm_apply_apply p
 right_inv p _:=A.apply_symm_apply p
 bE _ _ _ _ _ _:=A.wbtw_map_iff
lemma bX (A:Pt ≃ᵃ[ℝ] Pt):aA A A.symm univ univ where
 bY:=convex_univ
 bL:=convex_univ
 mapsTo:=mapsTo_univ _ _
 aO:=mapsTo_univ _ _
 left_inv p _:=A.symm_apply_apply p
 right_inv p _:=A.apply_symm_apply p
 bE _ _ _ _ _ _:=A.wbtw_map_iff
lemma aL {k M:ℕ} (A:Pt ≃ᵃ[ℝ] Pt) {P:Fi Pt} (hP:dU k M P):
  dU k M (P.image A):=
 (bX A).gp (subset_univ _) hP
noncomputable def J (p:Pt):Pt:=(1/p.1,p.2/p.1)
def bh:Set Pt:={p | 0<p.1}
lemma cC:Convex ℝ bh:=
 convex_halfSpace_gt (f:=fun p:Pt=>p.1) (LinearMap.fst ℝ ℝ ℝ).isLinear 0
lemma J_mem {p:Pt} (hp:p∈bh):J p∈bh:=by
 simp only [bh,Cy,J] at hp ⊢; positivity
lemma mr {p:Pt} (hp:p∈bh):J (J p)=p:=by
 simp only [bh,Cy] at hp
 simp only [J]
 ext<;>field_simp
lemma lR {p q:Pt} (hp:0<p.1) (hq:0<q.1) {t:ℝ} (os:0≤t) (sa:t≤1):
  J (AffineMap.lineMap p q t)=
   AffineMap.lineMap (J p) (J q) (t*q.1/((1-t)*p.1+t*q.1)):=by
 have hD:0<(1-t)*p.1+t*q.1:=by
  rcases eq_or_lt_of_le os with rfl | os
  ·simpa using hp
  ·nlinarith
 have r8:((1-t)•p+t•q).1=(1-t)*p.1+t*q.1:=by simp
 have hN:((1-t)•p+t•q).2=(1-t)*p.2+t*q.2:=by simp
 rw [AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module]
 ext
 ·simp only [J,r8,Prod.fst_add,Prod.smul_fst,CF]
  field_simp
  ring
 ·simp only [J,r8,hN,Prod.snd_add,Prod.smul_snd,CF]
  field_simp
  ring
lemma l9 {p r q:Pt} (hp:0<p.1) (hq:0<q.1) (h:Wbtw ℝ p r q):
  Wbtw ℝ (J p) (J r) (J q):=by
 obtain ⟨t,⟨os,sa⟩,rfl⟩:=h
 have hD:0<(1-t)*p.1+t*q.1:=by
  rcases eq_or_lt_of_le os with rfl | os
  ·simpa using hp
  ·nlinarith
 refine ⟨t*q.1/((1-t)*p.1+t*q.1),⟨by positivity,?_⟩,
  (lR hp hq os sa).symm⟩
 rw [div_le_one hD]
 nlinarith
lemma kV:aA J J bh bh where
 bY:=cC
 bL:=cC
 mapsTo _ hp:=J_mem hp
 aO _ hp:=J_mem hp
 left_inv _ hp:=mr hp
 right_inv _ hp:=mr hp
 bE p hp r hr q hq:=by
  refine ⟨fun h=>?_,l9 hp hq⟩
  have:=l9 (J_mem hp) (J_mem hq) h
  rwa [mr hp,mr hr,mr hq] at this
noncomputable def i7 (d:ℝ) (p:Pt):Pt:=(p.1/(p.1+d),p.2/(p.1+d))
def ds (d:ℝ):Set Pt:={p | -d<p.1}
def dT:Set Pt:={p | p.1<1}
lemma mm (d:ℝ) (p:Pt) (hp:p∈ds d):
  i7 d p=(fun z:Pt=>(1-d*z.1,z.2)) (J (p.1+d,p.2)):=by
 simp only [ds,Cy] at hp
 have:p.1+d≠0:=by linarith
 simp only [i7,J]
 ext
 ·simp only; field_simp; ring
 ·simp only
lemma d8 {d:ℝ} (hd:0<d):
  ∃ h:Pt→Pt,aA (i7 d) h (ds d) dT:=by
 let T:Pt ≃ᵃ[ℝ] Pt:=AffineEquiv.constVAdd ℝ Pt ((d,0):Pt)
 let Al:Pt ≃ₗ[ℝ] Pt:=LinearEquiv.prodCongr
  (LinearEquiv.smulOfNeZero ℝ ℝ (-d) (by linarith)) (LinearEquiv.refl ℝ ℝ)
 let A:Pt ≃ᵃ[ℝ] Pt:=Al.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ Pt ((1,0):Pt))
 have hT:∀ p:Pt,T p=(p.1+d,p.2):=fun p=>by
  simp [T,Prod.ext_iff,add_comm]
 have hTs:∀ p:Pt,T.symm p=(p.1-d,p.2):=fun p=>by
  apply T.injective; rw [T.apply_symm_apply,hT]; simp
 have hA:∀ z:Pt,A z=(1-d*z.1,z.2):=fun z=>by
  simp [A,Al,Prod.ext_iff]; ring
 have AG:∀ z:Pt,A.symm z=((1-z.1)/d,z.2):=fun z=>by
  apply A.injective; rw [A.apply_symm_apply,hA]; ext<;>simp; field_simp; ring
 have e1:aA T T.symm (ds d) bh:=
  bO T
   (convex_halfSpace_gt (f:=fun p:Pt=>p.1) (LinearMap.fst ℝ ℝ ℝ).isLinear _)
   cC
   (fun p hp=>by simp only [ds,bh,Cy,hT] at hp ⊢; linarith)
   (fun p hp=>by simp only [ds,bh,Cy,hTs] at hp ⊢; linarith)
 have e3:aA A A.symm bh dT:=
  bO A cC
   (convex_halfSpace_lt (f:=fun p:Pt=>p.1) (LinearMap.fst ℝ ℝ ℝ).isLinear _)
   (fun p hp=>by simp only [bh,dT,Cy,hA] at hp ⊢; nlinarith)
   (fun p hp=>by
     simp only [bh,dT,Cy,AG] at hp ⊢
     exact div_pos (by linarith) hd)
 refine ⟨_,(e1.comp (kV.comp e3)).congr (fun p hp=>?_)⟩
 simp only [Function.comp_apply,hT,hA]
 exact (mm d p hp).symm
def mj (a b c d:ℝ):Pt →ₗ[ℝ] Pt:=
 (a•LinearMap.fst ℝ ℝ ℝ+b•LinearMap.snd ℝ ℝ ℝ).prod
   (c•LinearMap.fst ℝ ℝ ℝ+d•LinearMap.snd ℝ ℝ ℝ)
@[simp] lemma g5 (a b c d : ℝ) (p : Pt) :
  mj a b c d p=(a*p.1+b*p.2,c*p.1+d*p.2):=by
 simp [mj]
noncomputable def bA (a b c d:ℝ) (h:a*d-b*c≠0):Pt ≃ₗ[ℝ] Pt:=
 LinearEquiv.ofLinearMap (mj a b c d)
  (mj (d/(a*d-b*c)) (-b/(a*d-b*c)) (-c/(a*d-b*c))
    (a/(a*d-b*c)))
  (LinearMap.ext fun p=>by
    have hinv:=mul_inv_cancel₀ h
    simp only [LinearMap.coe_comp,Function.comp_apply,g5,LinearMap.id_coe,id_eq]
    refine Prod.ext ?_ ?_
    ·dsimp only; linear_combination p.1*hinv
    ·dsimp only; linear_combination p.2*hinv)
  (LinearMap.ext fun p=>by
    have hinv:=mul_inv_cancel₀ h
    simp only [LinearMap.coe_comp,Function.comp_apply,g5,LinearMap.id_coe,id_eq]
    refine Prod.ext ?_ ?_
    ·dsimp only; linear_combination p.1*hinv
    ·dsimp only; linear_combination p.2*hinv)
@[simp] lemma aR (a b c d : ℝ) (h : a * d - b * c ≠ 0) (p : Pt) :
  bA a b c d h p=(a*p.1+b*p.2,c*p.1+d*p.2):=by
 simp [bA,LinearEquiv.coe_ofLinearMap]
lemma fZ (a b c d:ℝ) (h:a*d-b*c≠0) (p:Pt):
  (bA a b c d h).symm p=
    ((d*p.1-b*p.2)/(a*d-b*c),(-c*p.1+a*p.2)/(a*d-b*c)):=by
 simp only [bA,LinearEquiv.symm_ofLinearMap,LinearEquiv.coe_ofLinearMap,g5]
 ext<;>ring
noncomputable def bC (a d:ℝ) (ha:a≠0) (hd:d≠0):Pt ≃ₗ[ℝ] Pt:=
 bA a 0 0 d (by simpa using mul_ne_zero ha hd)
@[simp] lemma bc (a d : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) (p : Pt) :
  (bC a d ha hd).symm p=(p.1/a,p.2/d):=by
 simp only [bC,fZ]
 ext<;>simp<;>field_simp
lemma bZ (s:Pt →ᵃ[ℝ] ℝ) {p q:Pt} (hpq:s p≠s q):
  ∃ T:Pt ≃ᵃ[ℝ] Pt,∀ z,(T z).1=s z:=by
 set α:=s.linear (1,0) with nV
 set β:=s.linear (0,1) with nF
 have qK:∀ z:Pt,s.linear z=α*z.1+β*z.2:=by
  intro z
  have:z=z.1•((1:ℝ),(0:ℝ))+z.2•((0:ℝ),(1:ℝ)):=by ext<;>simp
  conv_lhs=>rw [this]
  rw [map_add,map_smul,map_smul,CF,CF,← nV,← nF]
  ring
 have hs:∀ z,s z=s.linear z+s 0:=fun z=>by
  have:=congrFun s.decomp z
  simpa using this
 have mS:α ^ 2+β ^ 2≠0:=by
  intro h0
  have wB:α=0:=by nlinarith [sq_nonneg α,sq_nonneg β]
  have pV:β=0:=by nlinarith [sq_nonneg α,sq_nonneg β]
  apply hpq
  rw [hs p,hs q,qK p,qK q,wB,pV]
  ring
 let L:Pt →ₗ[ℝ] Pt:=
  s.linear.prod ((-β)•LinearMap.fst ℝ ℝ ℝ+α•LinearMap.snd ℝ ℝ ℝ)
 have hL:∀ z,L z=(α*z.1+β*z.2,-β*z.1+α*z.2):=by
  intro z
  simp [L,qK]
 have hinj:Function.Injective L:=by
  intro z w hzw
  rw [hL,hL,Prod.mk.injEq] at hzw
  obtain ⟨h1,h2⟩:=hzw
  have e1:(α ^ 2+β ^ 2)*(z.1-w.1)=0:=by linear_combination α*h1-β*h2
  have e2:(α ^ 2+β ^ 2)*(z.2-w.2)=0:=by linear_combination β*h1+α*h2
  ext
  ·have:=(mul_eq_zero.mp e1).resolve_left mS; linarith
  ·have:=(mul_eq_zero.mp e2).resolve_left mS; linarith
 refine ⟨(LinearEquiv.ofInjectiveEndo L hinj).toAffineEquiv.trans
  (AffineEquiv.constVAdd ℝ Pt ((s 0,0):Pt)),fun z=>?_⟩
 have h1:(LinearEquiv.ofInjectiveEndo L hinj) z=L z:=rfl
 simp only [AffineEquiv.trans_apply,LinearEquiv.coe_toAffineEquiv,h1,
  AffineEquiv.constVAdd_apply,vadd_eq_add,Prod.fst_add,hL,hs z,qK]
 ring
end aW
end
section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace aW
open scoped Classical
noncomputable def af {α:Type*} (f:Pt→α) (P:Fi Pt) (s:Set α):ℕ:=
 (P.filter (fun p=>f p∈s)).card
lemma ft {α:Type*} (f:Pt→α) (P:Fi Pt) (s:Set α):
  af f P s≤P.card:=
 Finset.card_filter_le _ _
lemma cz {α:Type*} (f:Pt→α) (P:Fi Pt) {s t:Set α} (h:s⊆t):
  af f P s≤af f P t:=
 AP (Finset.monotone_filter_right _ (fun _ _ hp=>h hp))
lemma jl {α:Type*} (f:Pt→α) {P Q:Fi Pt} (h:P⊆Q) (s:Set α):
  af f P s≤af f Q s:=
 AP (Finset.filter_subset_filter _ h)
lemma kB {α:Type*} (f:Pt→α) (P:Fi Pt) {s t:Set α}
  (uO:Disjoint s t):af f P (s∪t)=af f P s+af f P t:=by
 unfold af
 rw [← Finset.card_union_of_disjoint]
 ·congr 1; ext p; simp only [rq,Finset.mem_union,mem_union]; tauto
 ·rw [Finset.disjoint_filter]
  intro p _ h1 h2
  exact Set.disjoint_left.mp uO h1 h2
lemma bq {α:Type*} (f:Pt→α) (P:Fi Pt) (s:Set α)
  [DecidablePred (fun p=>f p∈s)]:
  af f P s=(P.filter (fun p=>f p∈s)).card:=by
 unfold af
 congr 1
 exact Finset.filter_congr_decidable _ _ _
lemma aS {α:Type*} (f:Pt→α) (P:Fi Pt) (s:Set α)
  (Q:Pt→Prop) [DecidablePred Q] (hQ:∀ p∈P,(f p∈s↔Q p)):
  af f P s=(P.filter Q).card:=by
 unfold af
 congr 1
 exact Finset.filter_congr hQ
lemma gU {α:Type*} {f g:Pt→α} {P:Fi Pt} (h:∀ p∈P,f p=g p)
  (s:Set α):af f P s=af g P s:=by
 unfold af
 congr 1
 exact Finset.filter_congr (fun p hp=>by rw [h p hp])
lemma cE {α β:Type*} {f:Pt→α} {g:Pt→β} {P Q:Fi Pt}
  {s:Set α} {t:Set β} (h:∀ p∈P,f p∈s→p∈Q∧g p∈t):
  af f P s≤af g Q t:=by
 unfold af
 refine AP (fun p hp=>?_)
 simp only [rq] at hp ⊢
 exact h p hp.1 hp.2
lemma cR {α:Type*} (f:Pt→α) {A:Pt→Pt} {P:Fi Pt}
  (hA:InjOn A P) (s:Set α):af f (P.image A) s=af (f∘A) P s:=by
 unfold af
 rw [Finset.filter_image,CR
  (InjOn.mono (fun x hx=>(rq.mp hx).1) hA)]
 rfl
lemma cJ {α β:Type*} {f:Pt→α} {g:Pt→β} {A:Pt→Pt}
  {P Q:Fi Pt} (hA:InjOn A P) {s:Set α} {t:Set β}
  (h:∀ p∈Q,f p∈s→p∈P∧g (A p)∈t):af f Q s≤af g (P.image A) t:=by
 rw [cR g hA]
 unfold af
 refine AP (fun p hp=>?_)
 obtain ⟨hpQ,wa⟩:=rq.mp hp
 obtain ⟨h1,h2⟩:=h p hpQ wa
 exact rq.mpr ⟨h1,h2⟩
lemma bl {α:Type*} [MeasurableSpace α] (f:Pt→α) (P:Fi Pt)
  {s:Set α} (hs:MeasurableSet s):
  bV f P s=(af f P s:ℝ≥0∞)/P.card:=by
 rw [bV,Measure.smul_apply,CF,ENNReal.div_eq_inv_mul]
 congr 1
 rw [Measure.coe_finsetSum,Finset.sum_apply]
 simp only [Measure.dirac_apply' _ hs,af,Set.indicator_apply,Pi.one_apply]
 rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,mul_one]
lemma er {α:Type*} [MeasurableSpace α] (f:Pt→α) (P:Fi Pt)
  (hP:P.Nonempty) {s:Set α} (hs:MeasurableSet s):
  (ag f P hP:Me α) s=(af f P s:ℝ≥0∞)/P.card:=
 bl f P hs
lemma cQ {α:Type*} [MeasurableSpace α] (f:Pt→α) (P:Fi Pt)
  (hP:P.Nonempty) {s:Set α} (hs:MeasurableSet s):
  ((ag f P hP:Me α) s).toReal=(af f P s:ℝ)/P.card:=by
 rw [er f P hP hs,ENNReal.toReal_div]
 simp
lemma aU {α:Type*} [MeasurableSpace α] (f:Pt→α) {A:Pt→Pt}
  {P:Fi Pt} (hA:InjOn A P) (hP:P.Nonempty) (rU:(P.image A).Nonempty):
  ag f (P.image A) rU=ag (f∘A) P hP:=by
 apply Subtype.ext
 refine Measure.ext (fun s hs=>?_)
 show bV f (P.image A) s=bV (f∘A) P s
 rw [bl _ _ hs,bl _ _ hs,cR f hA,
  CR hA]
lemma i0 {α:Type*} [MeasurableSpace α] {f g:Pt→α} {P:Fi Pt}
  (h:∀ p∈P,f p=g p) (hP:P.Nonempty):ag f P hP=ag g P hP:=by
 apply Subtype.ext
 refine Measure.ext (fun s hs=>?_)
 show bV f P s=bV g P s
 rw [bl _ _ hs,bl _ _ hs,gU h]
section Portmanteau
variable {α ι:Type*} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
 [HasOuterApproxClosed α] {L:Filter ι} {f:ι→Pt→α} {P:ι→Fi Pt}
 {hP:∀ i,(P i).Nonempty} {μ:Pr α}
lemma ah
  (mw:Te (fun i=>ag (f i) (P i) (hP i)) L (𝓝 μ)) {G:Set α}
  (hG:IsOpen G) {r:ℝ} (hr:r<((μ:Me α) G).toReal):
  ∀ᶠ i in L,r*(P i).card<af (f i) (P i) G:=by
 rcases lt_or_ge r 0 with nL | nL
 ·refine Eventually.of_forall (fun i=>?_)
  have:0<((P i).card:ℝ):=by exact_mod_cast (hP i).card_pos
  have:r*(P i).card<0:=mul_neg_of_neg_of_pos nL this
  exact this.trans_le (Cw _)
 have h1:ENNReal.ofReal r<(μ:Me α) G:=by
  rwa [← ENNReal.ofReal_toReal (Co (μ:Me α) G),ENNReal.ofReal_lt_ofReal_iff
   (lt_of_le_of_lt nL hr)]
 have h2:=ProbabilityMeasure.le_liminf_measure_open_of_tendsto mw hG
 filter_upwards [eventually_lt_of_lt_liminf (lt_of_lt_of_le h1 h2)] with i hi
 have hc:0<((P i).card:ℝ):=by exact_mod_cast (hP i).card_pos
 have:=(ENNReal.ofReal_lt_iff_lt_toReal nL (Co _ _)).mp hi
 rw [cQ _ _ _ hG.measurableSet,lt_div_iff₀ hc] at this
 exact this
lemma aj
  (mw:Te (fun i=>ag (f i) (P i) (hP i)) L (𝓝 μ)) {F:Set α}
  (hF:IsClosed F) {r:ℝ} (hr:((μ:Me α) F).toReal<r):
  ∀ᶠ i in L,(af (f i) (P i) F:ℝ)<r*(P i).card:=by
 have nL:0<r:=lt_of_le_of_lt ENNReal.toReal_nonneg hr
 have h1:(μ:Me α) F<ENNReal.ofReal r:=by
  rwa [← ENNReal.ofReal_toReal (Co (μ:Me α) F),ENNReal.ofReal_lt_ofReal_iff
   nL]
 have h2:=ProbabilityMeasure.limsup_measure_closed_le_of_tendsto mw hF
 filter_upwards [eventually_lt_of_limsup_lt (lt_of_le_of_lt h2 h1)] with i hi
 have hc:0<((P i).card:ℝ):=by exact_mod_cast (hP i).card_pos
 have:=(ENNReal.toReal_lt_toReal (Co _ _) ENNReal.ofReal_ne_top).mpr hi
 rw [cQ _ _ _ hF.measurableSet,ENNReal.toReal_ofReal nL.le,
  div_lt_iff₀ hc] at this
 exact this
lemma ck
  (mw:Te (fun i=>ag (f i) (P i) (hP i)) L (𝓝 μ)) [L.NeBot] {F:Set α}
  (hF:IsClosed F) (na:∀ᶠ i in L,∀ p∈P i,f i p∈F):
  (μ:Me α) F=1:=by
 refine le_antisymm prob_le_one ?_
 by_contra h
 push Not at h
 have mF:((μ:Me α) F).toReal<1:=by
  rw [← ENNReal.toReal_one]
  exact (ENNReal.toReal_lt_toReal (Co _ _) ENNReal.one_ne_top).mpr h
 obtain ⟨i,hi,nr⟩:=(na.and (aj mw hF mF)).exists
 have:af (f i) (P i) F=(P i).card:=by
  unfold af
  rw [Finset.filter_true_of_mem hi]
 rw [this,one_mul] at nr
 exact lt_irrefl _ nr
lemma cO
  (mw:Te (fun i=>ag (f i) (P i) (hP i)) L (𝓝 μ)) [L.NeBot] {F:Set α}
  (hF:IsClosed F) (na:∀ᶠ i in L,∀ p∈P i,f i p∈F):
  (μ:Me α) Fᶜ=0:=by
 rw [measure_compl hF.measurableSet (Co _ _),
  ck mw hF na,measure_univ,tsub_self]
end Portmanteau
section Support
variable {α:Type*} [PseudoMetricSpace α] [MeasurableSpace α]
lemma db (μ:Me α) (z:α):
  ¬ ar μ z↔∃ ε>0,μ (AC z ε)=0:=by
 unfold ar
 push Not
 simp only [nonpos_iff_eq_zero]
lemma eC (μ:Me α):IsClosed {z | ar μ z}:=by
 rw [← isOpen_compl_iff,Metric.isOpen_iff]
 intro z hz
 obtain ⟨ε,hε,h0⟩:=(db μ z).mp hz
 refine ⟨ε/2,half_pos hε,fun w hw hwS=>?_⟩
 have mA:=hwS (ε/2) (half_pos hε)
 have my:AC w (ε/2)⊆AC z ε:=by
  intro u hu
  rw [Metric.mem_ball] at hu hw ⊢
  linarith [dist_triangle u w z]
 exact mA.ne' (CN my h0)
lemma aM [SecondCountableTopology α]
  (μ:Me α) {s:Set α} (h:∀ z∈s,¬ ar μ z):μ s=0:=by
 refine measure_null_of_locally_null s (fun z hz=>?_)
 obtain ⟨ε,hε,h0⟩:=(db μ z).mp (h z hz)
 exact ⟨AC z ε,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hε),h0⟩
lemma aZ [SecondCountableTopology α] (μ:Me α)
  {s:Set α} (h:0<μ s):∃ z∈s,ar μ z:=by
 by_contra hc
 push Not at hc
 exact h.ne' (aM μ hc)
end Support
lemma aE {α ι:Type*} [MeasurableSpace α]
  [TopologicalSpace α] [OpensMeasurableSpace α] [HasOuterApproxClosed α] {L:Filter ι}
  [L.NeBot] {f:ι→Pt→α} {P:ι→Fi Pt} {hP:∀ i,(P i).Nonempty}
  {μ:Pr α}
  (mw:Te (fun i=>ag (f i) (P i) (hP i)) L (𝓝 μ)) {F:Set α}
  (hF:IsClosed F) {r:ℝ} (h:∀ᶠ i in L,r*(P i).card≤af (f i) (P i) F):
  r≤((μ:Me α) F).toReal:=by
 by_contra hr
 push Not at hr
 obtain ⟨i,h1,h2⟩:=((aj mw hF hr).and h).exists
 linarith
section Limits
variable {f:ℕ→Pt→ℝ} {P:ℕ→Fi Pt} {hP:∀ i,(P i).Nonempty}
 {μ:Pr ℝ}
lemma cD
  (mw:Te (fun i=>ag (f i) (P i) (hP i)) AB (𝓝 μ)) {G:Set ℝ}
  (hG:IsOpen G)
  (h:∀ r>0,∀ᶠ i in AB,(af (f i) (P i) G:ℝ)≤r*(P i).card):
  (μ:Me ℝ) G=0:=by
 by_contra mC
 have mA:0<((μ:Me ℝ) G).toReal:=ENNReal.toReal_pos mC (Co _ _)
 obtain ⟨i,h1,h2⟩:=((h _ (half_pos mA)).and
  (ah mw hG (half_lt_self mA))).exists
 linarith
lemma dj
  (mw:Te (fun i=>ag (f i) (P i) (hP i)) AB (𝓝 μ)) {z c:ℝ}
  (hc:0<c)
  (h:∀ δ>0,∀ᶠ i in AB,c*(P i).card≤af (f i) (P i) (CI z δ)):
  0<(μ:Me ℝ) {z}:=by
 have mI:∀ δ>0,ENNReal.ofReal c≤(μ:Me ℝ) (CI z δ):=by
  intro δ mI
  have:=aE mw Metric.isClosed_closedBall (h δ mI)
  rw [← ENNReal.ofReal_toReal (Co (μ:Me ℝ) (CI z δ))]
  exact ENNReal.ofReal_le_ofReal this
 have ht:=tendsto_measure_cthickening_of_isClosed (μ:=(μ:Me ℝ)) (s:={z})
  ⟨1,one_pos,Co _ _⟩ isClosed_singleton
 have p4:=ht.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
 have hle:ENNReal.ofReal c≤(μ:Me ℝ) {z}:=by
  refine ge_of_tendsto p4 ?_
  filter_upwards [self_mem_nhdsWithin] with δ rD
  rw [Metric.cthickening_singleton _ (le_of_lt rD)]
  exact mI δ rD
 exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hc) hle
end Limits
section Domination
variable {α ι:Type*} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α]
 [HasOuterApproxClosed α] {L:Filter ι} [L.NeBot] {f:ι→Pt→α} {W P:ι→Fi Pt}
 {hW:∀ i,(W i).Nonempty} {hP:∀ i,(P i).Nonempty} {rB ν:Pr α} {β:ℝ}
lemma eF (o6:∀ i,W i⊆P i)
  (qe:Te (fun i=>ag (f i) (W i) (hW i)) L (𝓝 rB))
  (rU:Te (fun i=>ag (f i) (P i) (hP i)) L (𝓝 ν))
  (nF:Te (fun i=>((W i).card:ℝ)/(P i).card) L (𝓝 β))
  {G F:Set α} (hG:IsOpen G) (hF:IsClosed F) (hGF:G⊆F):
  β*((rB:Me α) G).toReal≤((ν:Me α) F).toReal:=by
 have pV:0≤β:=ge_of_tendsto nF (Eventually.of_forall fun i=>by positivity)
 have key:∀ r<((rB:Me α) G).toReal,∀ r'>((ν:Me α) F).toReal,
   r*β≤r':=by
  intro r hr r' tT
  have h1:=ah qe hG hr
  have h2:=aj rU hF tT
  have h3:∀ᶠ i in L,r*(((W i).card:ℝ)/(P i).card)≤r':=by
   filter_upwards [h1,h2] with i q2 rV
   have tI:af (f i) (W i) G≤af (f i) (P i) F:=
    (jl (f i) (o6 i) G).trans (cz (f i) (P i) hGF)
   have hc1':(af (f i) (W i) G:ℝ)≤af (f i) (P i) F:=by exact_mod_cast tI
   have qg:(0:ℝ)<(P i).card:=by exact_mod_cast (hP i).card_pos
   rw [← mul_div_assoc,CA qg]
   linarith
  exact le_of_tendsto (nF.const_mul r) h3
 rcases eq_or_lt_of_le pV with h0 | mA
 ·rw [← h0,zero_mul]; exact ENNReal.toReal_nonneg
 refine le_of_forall_gt_imp_ge_of_dense (fun r' tT=>?_)
 have:((rB:Me α) G).toReal≤r'/β:=by
  refine le_of_forall_lt_imp_le_of_dense (fun r hr=>?_)
  rw [le_div_iff₀ mA]
  exact key r hr r' tT
 rw [mul_comm,← le_div_iff₀ mA]
 exact this
variable [TopologicalSpace.PseudoMetrizableSpace α] [NormalSpace α]
lemma d9 (o6:∀ i,W i⊆P i)
  (qe:Te (fun i=>ag (f i) (W i) (hW i)) L (𝓝 rB))
  (rU:Te (fun i=>ag (f i) (P i) (hP i)) L (𝓝 ν))
  (nF:Te (fun i=>((W i).card:ℝ)/(P i).card) L (𝓝 β))
  {F:Set α} (hF:IsClosed F):
  β*((rB:Me α) F).toReal≤((ν:Me α) F).toReal:=by
 have pV:0≤β:=ge_of_tendsto nF (Eventually.of_forall fun i=>by positivity)
 refine le_of_forall_gt_imp_ge_of_dense (fun r hr=>?_)
 have tT:(ν:Me α) F<ENNReal.ofReal r:=by
  rwa [← ENNReal.ofReal_toReal (Co (ν:Me α) F),
   ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hr)]
 obtain ⟨U,hFU,hUo,hU⟩:=Set.exists_isOpen_lt_of_lt F _ tT
 obtain ⟨G,vE,hFG,hGU⟩:=normal_exists_closure_subset hF hUo hFU
 have h1:=eF o6 qe rU nF vE isClosed_closure subset_closure
 have h2:((rB:Me α) F).toReal≤((rB:Me α) G).toReal:=
  ENNReal.toReal_mono (Co _ _) (measure_mono hFG)
 have h3:((ν:Me α) (closure G)).toReal≤((ν:Me α) U).toReal:=
  ENNReal.toReal_mono (Co _ _) (measure_mono hGU)
 have h4:((ν:Me α) U).toReal<r:=by
  rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg,
   ENNReal.ofReal_toReal (Co _ _)]
  exact hU
 nlinarith [AE h2 pV]
lemma cH (o6:∀ i,W i⊆P i)
  (qe:Te (fun i=>ag (f i) (W i) (hW i)) L (𝓝 rB))
  (rU:Te (fun i=>ag (f i) (P i) (hP i)) L (𝓝 ν))
  (nF:Te (fun i=>((W i).card:ℝ)/(P i).card) L (𝓝 β))
  {E:Set α} (hE:MeasurableSet E):
  β*((rB:Me α) E).toReal≤((ν:Me α) E).toReal:=by
 have pV:0≤β:=ge_of_tendsto nF (Eventually.of_forall fun i=>by positivity)
 by_contra mF
 push Not at mF
 rcases eq_or_lt_of_le pV with h0 | mA
 ·rw [← h0,zero_mul] at mF
  exact absurd mF (not_lt.mpr ENNReal.toReal_nonneg)
 have rL:ENNReal.ofReal (((ν:Me α) E).toReal/β)<(rB:Me α) E:=by
  rw [← ENNReal.ofReal_toReal (Co (rB:Me α) E),
   ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity),div_lt_iff₀ mA,mul_comm]
  exact mF
 obtain ⟨K,hKE,BQ,hK⟩:=hE.exists_lt_isClosed_of_ne_top (Co _ _) rL
 have h1:=d9 o6 qe rU nF BQ
 have h2:((ν:Me α) E).toReal/β<((rB:Me α) K).toReal:=by
  rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity),
   ENNReal.ofReal_toReal (Co _ _)]
  exact hK
 have h3:((ν:Me α) K).toReal≤((ν:Me α) E).toReal:=
  ENNReal.toReal_mono (Co _ _) (measure_mono hKE)
 rw [div_lt_iff₀ mA] at h2
 linarith
end Domination
lemma da {e δ:ℝ} (mI:0<δ):
  ∀ᶠ j:ℕ in AB,e/((j:ℝ)+1)≤δ:=by
 obtain ⟨N,hN⟩:=exists_nat_gt (e/δ)
 filter_upwards [eventually_ge_atTop N] with j hj
 rw [CA (by positivity)]
 have:(N:ℝ)≤j:=by exact_mod_cast hj
 rw [div_lt_iff₀ mI] at hN
 nlinarith
noncomputable def cX (m:ℕ):ℝ:=1/((m:ℝ)+2)
lemma dg (m:ℕ):0<cX m:=by unfold cX; positivity
lemma dO (m:ℕ):cX m≤1/2:=by
 unfold cX
 apply one_div_le_one_div_of_le (by norm_num)
 have:(0:ℝ)≤ m:=Cw m
 linarith
lemma jd:Antitone cX:=by
 intro m m' pQ
 unfold cX
 apply one_div_le_one_div_of_le (by positivity)
 have:(m:ℝ)≤ m':=by exact_mod_cast pQ
 linarith
lemma cU {ε:ℝ} (hε:0<ε):∀ᶠ m in AB,cX m<ε:=by
 obtain ⟨n,hn⟩:=exists_nat_one_div_lt hε
 refine eventually_atTop.mpr ⟨n,fun m hm=>lt_of_le_of_lt ?_ hn⟩
 unfold cX
 apply one_div_le_one_div_of_le (by positivity)
 have:(n:ℝ)≤ m:=by exact_mod_cast hm
 linarith
lemma d6 {ε:ℝ} (hε:0<ε):∃ m,cX m<ε:=
 (cU hε).exists
lemma kA {α β:Type*} [MeasurableSpace α] [MeasurableSpace β] (f:Pt→α)
  (P:Fi Pt) {g:α→β} (hg:Measurable g):
  (bV f P).map g=bV (g∘f) P:=by
 refine Measure.ext (fun s hs=>?_)
 rw [Measure.map_apply hg hs,bl _ _ (hg hs),bl _ _ hs]
 rfl
lemma jK {α β:Type*} [MeasurableSpace α] [MeasurableSpace β] (f:Pt→α)
  (P:Fi Pt) (hP:P.Nonempty) {g:α→β} (hg:Measurable g):
  (ag f P hP).map hg.aemeasurable=ag (g∘f) P hP:=by
 apply Subtype.ext
 exact kA f P hg
lemma aH {α β ι:Type*} [MeasurableSpace α] [TopologicalSpace α]
  [OpensMeasurableSpace α] [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β]
  {L:Filter ι} {f:ι→Pt→α} {P:ι→Fi Pt} {hP:∀ i,(P i).Nonempty}
  {μ:Pr α}
  (mw:Te (fun i=>ag (f i) (P i) (hP i)) L (𝓝 μ)) {g:α→β}
  (hg:Continuous g):
  Te (fun i=>ag (g∘f i) (P i) (hP i)) L
   (𝓝 (μ.map hg.measurable.aemeasurable)):=by
 have:=((ProbabilityMeasure.continuous_map hg).tendsto μ).comp mw
 refine this.congr (fun i=>?_)
 exact jK _ _ _ hg.measurable
lemma an {α:Type*} [MeasurableSpace α] [TopologicalSpace α]
  [T2Space α] [BorelSpace α] [TopologicalSpace.PseudoMetrizableSpace α]
  [TopologicalSpace.SeparableSpace α]
  (f:ℕ→Pt→α) (P:ℕ→Fi Pt) (hP:∀ n,(P n).Nonempty) {K:Set α}
  (hK:IsCompact K) (na:∀ n,∀ p∈P n,f n p∈K):
  ∃ (φ:ℕ→ℕ) (μ:Pr α),StrictMono φ∧
   Te (fun n=>ag (f (φ n)) (P (φ n)) (hP (φ n))) AB (𝓝 μ):=by
 set S:=range (fun n=>ag (f n) (P n) (hP n))
 have wD:IsTightMeasureSet {((μ:Pr α):Me α) | μ∈S}:=by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε _
  refine ⟨K,hK,?_⟩
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  have:(ag (f n) (P n) (hP n):Me α) Kᶜ=0:=by
   rw [er _ _ _ hK.isClosed.measurableSet.compl]
   have:af (f n) (P n) Kᶜ=0:=by
    simp only [af,Finset.card_eq_zero]
    refine Finset.eq_empty_of_forall_notMem (fun p hp=>?_)
    simp only [rq,mem_compl_iff] at hp
    exact hp.2 (na n p hp.1)
   simp [this]
  rw [this]
  exact zero_le
 have hcomp:=isCompact_closure_of_isTightMeasureSet wD
 obtain ⟨μ,-,φ,mU,mw⟩:=
  hcomp.tendsto_subseq (fun n=>subset_closure (mem_range_self n))
 exact ⟨φ,μ,mU,mw⟩
lemma a9 {c:ℝ} (hc:0<c) {f g:ℕ→ℕ}
  (hg:Te g AB AB) (h:∀ n,c*g n≤f n):Te f AB AB:=by
 refine tendsto_atTop.2 (fun b=>?_)
 filter_upwards [tendsto_atTop.1 hg ⌈(b:ℝ)/c⌉₊] with n hn
 have h1:(b:ℝ)/c≤g n:=(Nat.le_ceil _).trans (by exact_mod_cast hn)
 rw [CA hc] at h1
 have:=h n
 have:(b:ℝ)≤f n:=by nlinarith
 exact_mod_cast this
def a6.comp {k M:ℕ} (S:a6 k M) (φ:ℕ→ℕ) (mU:StrictMono φ):a6 k M where
 P n:=S.P (φ n)
 gF n:=S.gF (φ n)
 nonempty n:=S.nonempty (φ n)
 av:=S.av.comp mU.tendsto_atTop
noncomputable def a6.image {k M:ℕ} (S:a6 k M) (A:Pt ≃ᵃ[ℝ] Pt):a6 k M where
 P n:=(S.P n).image A
 gF n:=aL A (S.gF n)
 nonempty n:=(S.nonempty n).image _
 av:=by
  simp_rw [Finset.card_image_of_injective _ A.injective]
  exact S.av
noncomputable def a6.l8 {k M:ℕ} (S:a6 k M) (φ:ℕ→ℕ) (mU:StrictMono φ)
  (A:ℕ→Pt ≃ᵃ[ℝ] Pt):a6 k M where
 P n:=(S.P (φ n)).image (A n)
 gF n:=aL (A n) (S.gF (φ n))
 nonempty n:=(S.nonempty (φ n)).image _
 av:=by
  simp_rw [Finset.card_image_of_injective _ (A _).injective]
  exact S.av.comp mU.tendsto_atTop
noncomputable def a6.iZ {k M:ℕ} (S:a6 k M) {φ:ℕ→ℕ} (mU:StrictMono φ)
  (Q:ℕ→Fi Pt) (hQ:∀ n,dU k M (Q n)) {c:ℝ} (hc:0<c)
  (mz:∀ n,c*(S.P (φ n)).card≤(Q n).card):a6 k M where
 P:=Q
 gF:=hQ
 nonempty n:=by
  have h1:(1:ℝ)≤(S.P (φ n)).card:=by exact_mod_cast (S.nonempty (φ n)).card_pos
  have h2:(0:ℝ)<(Q n).card:=by nlinarith [mz n]
  exact Finset.card_pos.mp (by exact_mod_cast h2)
 av:=a9 (g:=fun n=>(S.P (φ n)).card) hc
  (S.av.comp mU.tendsto_atTop) mz
end aW
end
section
open Set
namespace aW
open scoped Classical
namespace bu
noncomputable def val (V:Fi ℝ) (i:ℕ):ℝ:=
 if h:0<V.card then V.orderEmbOfFin rfl ⟨min i (V.card-1),by omega⟩ else 0
lemma gl {V:Fi ℝ} {i:ℕ} (hi:i<V.card):
  val V i=V.orderEmbOfFin rfl ⟨i,hi⟩:=by
 have h:0<V.card:=by omega
 simp only [val,h,dite_true]
 congr 2
 omega
lemma ml {V:Fi ℝ} (hV:0<V.card) (i:ℕ):val V i∈V:=by
 simp only [val,hV,dite_true]
 exact Finset.orderEmbOfFin_mem _ _ _
lemma eT (V:Fi ℝ):Monotone (val V):=by
 intro i j hij
 by_cases h:0<V.card
 ·simp only [val,h,dite_true]
  exact (V.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (by omega))
 ·simp [val,h]
lemma val_lt {V:Fi ℝ} {i j:ℕ} (hij:i<j) (hj:j<V.card):val V i<val V j:=by
 rw [gl (hij.trans hj),gl hj]
 exact (V.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)
lemma val_lt_iff {V:Fi ℝ} {i j:ℕ} (_hi:i<V.card) (hj:j<V.card):
  val V i<val V j↔i<j:=by
 constructor
 ·intro h
  by_contra h'
  exact absurd (eT V (not_lt.mp h')) (not_le.mpr h)
 ·exact fun h=>val_lt h hj
lemma val_le_iff {V:Fi ℝ} {i j:ℕ} (hi:i<V.card) (hj:j<V.card):
  val V i≤val V j↔i≤j:=by
 rw [← not_lt,val_lt_iff hj hi,not_lt]
lemma image_val (V:Fi ℝ):(CB V.card).image (val V)=V:=by
 conv_rhs=>rw [← Finset.image_orderEmbOfFin_univ V rfl]
 ext y
 simp only [CD,Finset.mem_range,Finset.mem_univ,true_and]
 constructor
 ·rintro ⟨i,hi,rfl⟩
  exact ⟨⟨i,hi⟩,(gl hi).symm⟩
 ·rintro ⟨i,rfl⟩
  exact ⟨i,i.2,gl i.2⟩
lemma lN (V:Fi ℝ):InjOn (val V) (CB V.card:Set ℕ):=by
 intro i hi j hj h
 simp only [Finset.coe_range,mem_Iio] at hi hj
 rcases lt_trichotomy i j with hij | hij | hij
 ·exact absurd h (val_lt hij hj).ne
 ·exact hij
 ·exact absurd h (val_lt hij hi).ne'
lemma bb (V:Fi ℝ) (q:ℝ→Prop) [DecidablePred q]:
  (V.filter q).card=((CB V.card).filter (fun i=>q (val V i))).card:=by
 conv_lhs=>rw [← image_val V]
 rw [Finset.filter_image,CR]
 exact (lN V).mono (Finset.coe_subset.mpr (CM _ _))
lemma cy {P:Fi Pt} {x:Pt→ℝ} (hx:InjOn x P) (q:ℝ→Prop)
  [DecidablePred q]:(P.filter (fun p=>q (x p))).card=((P.image x).filter q).card:=by
 rw [Finset.filter_image,CR
  (hx.mono (Finset.coe_subset.mpr (CM _ _)))]
lemma ir {V:Fi ℝ} {i:ℕ} (hi:i<V.card):
  (V.filter (·<val V i)).card=i:=by
 rw [bb]
 have:(CB V.card).filter (fun j=>val V j<val V i)=CB i:=by
  ext j
  simp only [rq,Finset.mem_range]
  constructor
  ·rintro ⟨hj,h⟩; exact (val_lt_iff hj hi).mp h
  ·intro hj; exact ⟨hj.trans hi,val_lt hj hi⟩
 rw [this,Finset.card_range]
lemma gu {V:Fi ℝ} {i j:ℕ} (hij:i≤j) (hj:j<V.card):
  (V.filter (fun y=>val V i≤y∧y≤val V j)).card=j+1-i:=by
 rw [bb]
 have:(CB V.card).filter (fun l=>val V i≤val V l∧val V l≤val V j)=
   Finset.Ico i (j+1):=by
  ext l
  simp only [rq,Finset.mem_range,Finset.mem_Ico]
  constructor
  ·rintro ⟨hl,h1,h2⟩
   exact ⟨(val_le_iff (by omega) hl).mp h1,by have:=(val_le_iff hl hj).mp h2; omega⟩
  ·rintro ⟨h1,h2⟩
   exact ⟨by omega,(val_le_iff (by omega) (by omega)).mpr h1,
    (val_le_iff (by omega) hj).mpr (by omega)⟩
 rw [this,Nat.card_Ico]
lemma gJ {V:Fi ℝ} {i j:ℕ} (hij:i≤j) (hj:j<V.card):
  (V.filter (fun y=>val V i≤y∧y<val V j)).card=j-i:=by
 rw [bb]
 have:(CB V.card).filter (fun l=>val V i≤val V l∧val V l<val V j)=
   Finset.Ico i j:=by
  ext l
  simp only [rq,Finset.mem_range,Finset.mem_Ico]
  constructor
  ·rintro ⟨hl,h1,h2⟩
   exact ⟨(val_le_iff (by omega) hl).mp h1,(val_lt_iff hl hj).mp h2⟩
  ·rintro ⟨h1,h2⟩
   exact ⟨by omega,(val_le_iff (by omega) (by omega)).mpr h1,val_lt h2 hj⟩
 rw [this,Nat.card_Ico]
noncomputable def rank (V:Fi ℝ) (y:ℝ):ℕ:=(V.filter (·<y)).card
lemma kh {V:Fi ℝ} {i:ℕ} (hi:i<V.card):rank V (val V i)=i:=
 ir hi
lemma eG {V:Fi ℝ} {y:ℝ} (hy:y∈V):∃ i<V.card,val V i=y:=by
 rw [← image_val V] at hy
 obtain ⟨i,hi,rfl⟩:=CD.mp hy
 exact ⟨i,Finset.mem_range.mp hi,rfl⟩
lemma kU {V:Fi ℝ} {y:ℝ} (hy:y∈V):rank V y<V.card:=by
 obtain ⟨i,hi,rfl⟩:=eG hy
 rw [kh hi]; exact hi
lemma md {V:Fi ℝ} {y:ℝ} (hy:y∈V):val V (rank V y)=y:=by
 obtain ⟨i,hi,rfl⟩:=eG hy
 rw [kh hi]
noncomputable def Qf (V:Fi ℝ) (s:ℝ):ℝ:=val V ⌈s*V.card⌉₊
lemma me (V:Fi ℝ):Monotone (Qf V):=by
 intro s t uO
 exact eT V (Nat.ceil_mono (CK uO (Cw _)))
lemma mn {V:Fi ℝ} (hV:0<V.card) (s:ℝ):Qf V s∈V:=ml hV _
lemma cN {N m b:ℕ} (hm:0< m) (hb:b≤ m):
  ((CB N).filter (fun i=>i*m<b*N)).card=⌈(b:ℝ)*N/m⌉₊:=by
 have nW:(0:ℝ)< m:=by exact_mod_cast hm
 have:(CB N).filter (fun i=>i*m<b*N)=CB ⌈(b:ℝ)*N/m⌉₊:=by
  ext i
  simp only [rq,Finset.mem_range]
  rw [Nat.lt_ceil,lt_div_iff₀ nW]
  constructor
  ·rintro ⟨-,h⟩; exact_mod_cast h
  ·intro h
   have h':i*m<b*N:=by exact_mod_cast h
   refine ⟨?_,h'⟩
   by_contra hN
   push Not at hN
   have:N*m≤ i*m:=Nat.mul_le_mul_right m hN
   have:b*N≤ m*N:=Nat.mul_le_mul_right N hb
   nlinarith
 rw [this,Finset.card_range]
lemma lQ {N m a:ℕ} (hm:0< m) (ha:a< m):
  (((CB N).filter (fun i => i * m / N = a)).card : ℝ) ≤ N / m + 1 ∧
    (N:ℝ)/m-1≤((CB N).filter (fun i=>i*m/N=a)).card:=by
 rcases Nat.eq_zero_or_pos N with hN | hN
 ·subst hN
  simp only [Finset.range_zero,Finset.filter_empty,Finset.card_empty,Nat.cast_zero,
   zero_div,zero_add,zero_le_one,zero_sub,Left.neg_nonpos_iff,true_and]
 have nW:(0:ℝ)< m:=by exact_mod_cast hm
 have nf:(CB N).filter (fun i=>i*m<(a+1)*N)=
   (CB N).filter (fun i=>i*m/N=a)∪
     (CB N).filter (fun i=>i*m<a*N):=by
  ext i
  simp only [rq,Finset.mem_union,Finset.mem_range]
  constructor
  ·rintro ⟨hi,h⟩
   by_cases h':i*m<a*N
   ·exact Or.inr ⟨hi,h'⟩
   ·left
    refine ⟨hi,?_⟩
    push Not at h'
    have h1:a≤ i*m/N:=(Nat.le_div_iff_mul_le hN).mpr (by linarith)
    have h2:i*m/N<a+1:=(Nat.div_lt_iff_lt_mul hN).mpr (by linarith)
    omega
  ·rintro (⟨hi,h⟩ | ⟨hi,h⟩)
   ·refine ⟨hi,?_⟩
    have:=Nat.lt_mul_div_succ (i*m) hN
    rw [h] at this
    nlinarith
   ·exact ⟨hi,by nlinarith⟩
 have nX:Disjoint ((CB N).filter (fun i=>i*m/N=a))
   ((CB N).filter (fun i=>i*m<a*N)):=by
  rw [Finset.disjoint_filter]
  intro i _ h1 h2
  have:=Nat.div_mul_le_self (i*m) N
  rw [h1] at this
  nlinarith
 have hc:=Finset.card_union_of_disjoint nX
 rw [← nf,cN hm (by omega),
  cN hm ha.le] at hc
 have e1:=Nat.le_ceil ((((a+1:ℕ):ℝ))*N/m)
 have e2:=Nat.ceil_lt_add_one (by positivity:(0:ℝ)≤((a+1:ℕ):ℝ)*N/m)
 have e3:=Nat.le_ceil (((a:ℕ):ℝ)*N/m)
 have e4:=Nat.ceil_lt_add_one (by positivity:(0:ℝ)≤((a:ℕ):ℝ)*N/m)
 have hc':(⌈((a+1:ℕ):ℝ)*N/m⌉₊:ℝ)=
   ((CB N).filter (fun i=>i*m/N=a)).card+⌈((a:ℕ):ℝ)*N/m⌉₊:=by
  exact_mod_cast hc
 have hid:((a+1:ℕ):ℝ)*N/m=(a:ℝ)*N/m+N/m:=by push_cast; ring
 rw [hid] at e1 e2 hc'
 constructor<;>linarith
noncomputable def cV (V:Fi ℝ) (m:ℕ) (y:ℝ):ℕ:=rank V y*m/V.card
noncomputable def b6 (P:Fi Pt) (x:Pt→ℝ) (m a:ℕ):Fi Pt:=
 P.filter (fun p=>cV (P.image x) m (x p)=a)
lemma kF {V:Fi ℝ} {y:ℝ} (hy:y∈V) {m:ℕ} (hm:0< m):cV V m y< m:=by
 unfold cV
 have h:=kU hy
 rw [Nat.div_lt_iff_lt_mul (by omega)]
 exact Nat.mul_lt_mul_of_pos_right h hm |>.trans_eq (Nat.mul_comm _ _)
lemma rank_mono (V:Fi ℝ) {y z:ℝ} (h:y≤z):rank V y≤rank V z:=
 AP (Finset.monotone_filter_right _ (fun _ _ hw=>lt_of_lt_of_le hw h))
lemma k9 (V:Fi ℝ) (m:ℕ) {y z:ℝ} (h:y≤z):cV V m y≤cV V m z:=
 Nat.div_le_div_right (Nat.mul_le_mul_right m (rank_mono V h))
lemma lK (V:Fi ℝ) {mv r:ℕ} (hr:0<r) (y:ℝ):
  cV V (mv*r) y/r=cV V mv y:=by
 unfold cV
 rw [Nat.div_div_eq_div_mul,← Nat.mul_assoc,Nat.mul_div_mul_right _ _ hr]
lemma fj {P:Fi Pt} {x:Pt→ℝ} (hx:InjOn x P) {m a:ℕ} (hm:0< m)
  (ha:a< m):
  ((b6 P x m a).card : ℝ) ≤ P.card / m + 1 ∧
    (P.card:ℝ)/m-1≤(b6 P x m a).card:=by
 have hVN:(P.image x).card=P.card:=CR hx
 have:(b6 P x m a).card=
   ((CB P.card).filter (fun i=>i*m/P.card=a)).card:=by
  unfold b6
  rw [cy hx (fun y=>cV (P.image x) m y=a),bb,hVN]
  congr 1
  refine Finset.filter_congr (fun i hi=>?_)
  rw [cV,kh (by rw [hVN]; exact Finset.mem_range.mp hi),hVN]
 rw [this]
 exact lQ hm ha
lemma ic {P:Fi Pt} {x:Pt→ℝ} {m a:ℕ} (hm:0< m) {p:Pt}
  (hp:p∈b6 P x m a):
  Qf (P.image x) (a/m)≤x p∧x p≤Qf (P.image x) ((a+1)/m):=by
 have nb:p∈P:=(rq.mp hp).1
 have hc:cV (P.image x) m (x p)=a:=(rq.mp hp).2
 set V:=P.image x with hV
 have hy:x p∈V:=Finset.mem_image_of_mem x nb
 set ρ:=rank V (x p) with pb
 have hN:0<V.card:=Finset.card_pos.mpr ⟨_,hy⟩
 have nW:(0:ℝ)< m:=by exact_mod_cast hm
 unfold cV at hc
 rw [← pb] at hc
 have h1:a*V.card≤ρ*m:=by
  have:=Nat.div_mul_le_self (ρ*m) V.card
  rw [hc] at this; exact this
 have h2:ρ*m<(a+1)*V.card:=by
  have:=Nat.lt_mul_div_succ (ρ*m) hN
  rw [hc] at this; linarith
 rw [← md hy]
 constructor
 ·apply eT
  rw [Nat.ceil_le,div_mul_eq_mul_div,CA nW]
  exact_mod_cast h1
 ·apply eT
  refine le_of_lt (Nat.lt_ceil.mpr ?_)
  rw [div_mul_eq_mul_div,lt_div_iff₀ nW]
  exact_mod_cast h2
noncomputable def aP (P:Fi Pt) (x:Pt→ℝ):Fi (Pt×Pt×Pt):=
 (P ×ˢ P ×ˢ P).filter (fun t=>x t.1<x t.2.1∧x t.2.1<x t.2.2∧
   Collinear ℝ ({t.1,t.2.1,t.2.2}:Set Pt))
lemma aJ {P:Fi Pt} {x:Pt→ℝ} {t:Pt×Pt×Pt}:
  t∈aP P x↔(t.1∈P∧t.2.1∈P∧t.2.2∈P)∧x t.1<x t.2.1∧
   x t.2.1<x t.2.2∧Collinear ℝ ({t.1,t.2.1,t.2.2}:Set Pt):=by
 simp only [aP,rq,CE]
lemma b7 {k:ℕ} {P:Fi Pt} (hP:ao k P)
  {T:Fi (Pt×Pt×Pt)} (f:Pt×Pt×Pt→Pt×Pt) (g:Pt×Pt×Pt→Pt)
  (nU:∀ t∈T,∀ t'∈T,f t=f t'→ g t=g t'→t=t')
  (py:∀ t∈T,(f t).1∈P∧(f t).2∈P∧(f t).1≠(f t).2∧g t∈P∧
    g t≠(f t).1∧g t≠(f t).2∧g t∈line[ℝ,(f t).1,(f t).2])
  (X:Fi (Pt×Pt)):
  (T.filter (fun t=>f t∈X)).card≤(k-3)*X.card:=by
 calc (T.filter (fun t => f t ∈ X)).card≤(k-3)*((T.filter (fun t=>f t∈X)).image f).card:=by
       apply Finset.card_le_mul_card_image
       intro b hb
       obtain ⟨mM,nZ,rfl⟩:=CD.mp hb
       have qS:=(rq.mp nZ).1
       obtain ⟨h1,h2,oj,-⟩:=py mM qS
       calc _≤(P.filter (fun r=>r≠(f mM).1∧r≠(f mM).2∧
             r∈line[ℝ,(f mM).1,(f mM).2])).card:=by
             apply Finset.card_le_card_of_injOn g
             ·intro t ht
              simp only [Finset.coe_filter,Cy,rq] at ht ⊢
              obtain ⟨⟨htT,-⟩,hft⟩:=ht
              obtain ⟨-,-,-,hg,hg1,hg2,hgl⟩:=py t htT
              rw [hft] at hg1 hg2 hgl
              exact ⟨hg,hg1,hg2,hgl⟩
             ·intro t ht t' p4 hgg
              simp only [Finset.coe_filter,Cy,rq] at ht p4
              exact nU t ht.1.1 t' p4.1.1 (ht.2.trans p4.2.symm) hgg
        _≤k-3:=fh hP h1 h2 oj
  _ ≤ (k - 3) * X.card := by
       refine Nat.mul_le_mul_left _ (AP ?_)
       intro b hb
       obtain ⟨t,ht,rfl⟩:=CD.mp hb
       exact (rq.mp ht).2
lemma bP {P:Fi Pt} {x:Pt→ℝ} {t:Pt×Pt×Pt}
  (ht:t∈aP P x):
  t.2.2∈line[ℝ,t.1,t.2.1]∧t.2.1∈line[ℝ,t.1,t.2.2]∧t.1∈line[ℝ,t.2.1,t.2.2]∧
   t.1≠t.2.1∧t.1≠t.2.2∧t.2.1≠t.2.2:=by
 obtain ⟨-,h1,h2,mE⟩:=aJ.mp ht
 have oW:t.1≠t.2.1:=fun h=>by rw [h] at h1; exact lt_irrefl _ h1
 have oT:t.1≠t.2.2:=fun h=>by rw [h] at h1; exact lt_irrefl _ (h1.trans h2)
 have oH:t.2.1≠t.2.2:=fun h=>by rw [h] at h2; exact lt_irrefl _ h2
 refine ⟨mE.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) oW,
  mE.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) oT,
  mE.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) oH,oW,oT,oH⟩
lemma bd {k:ℕ} {P:Fi Pt} (hP:ao k P)
  (x:Pt→ℝ) (X:Fi (Pt×Pt)):
  ((aP P x).filter (fun t=>(t.1,t.2.1)∈X)).card≤(k-3)*X.card:=
 b7 hP (fun t=>(t.1,t.2.1)) (fun t=>t.2.2)
  (fun t _ t' _ h1 h2=>by
    simp only [Prod.mk.injEq] at h1
    exact Prod.ext h1.1 (Prod.ext h1.2 h2))
  (fun t ht=>by
    obtain ⟨⟨np,nG,qx⟩,-⟩:=aJ.mp ht
    obtain ⟨hl,-,-,oW,oT,oH⟩:=bP ht
    exact ⟨np,nG,oW,qx,oT.symm,oH.symm,hl⟩) X
lemma dz {k:ℕ} {P:Fi Pt} (hP:ao k P)
  (x:Pt→ℝ) (X:Fi (Pt×Pt)):
  ((aP P x).filter (fun t=>(t.1,t.2.2)∈X)).card≤(k-3)*X.card:=
 b7 hP (fun t=>(t.1,t.2.2)) (fun t=>t.2.1)
  (fun t _ t' _ h1 h2=>by
    simp only [Prod.mk.injEq] at h1
    exact Prod.ext h1.1 (Prod.ext h2 h1.2))
  (fun t ht=>by
    obtain ⟨⟨np,nG,qx⟩,-⟩:=aJ.mp ht
    obtain ⟨-,hl,-,oW,oT,oH⟩:=bP ht
    exact ⟨np,qx,oT,nG,oW.symm,oH,hl⟩) X
lemma dy {k:ℕ} {P:Fi Pt} (hP:ao k P)
  (x:Pt→ℝ) (X:Fi (Pt×Pt)):
  ((aP P x).filter (fun t=>(t.2.1,t.2.2)∈X)).card≤(k-3)*X.card:=
 b7 hP (fun t=>(t.2.1,t.2.2)) (fun t=>t.1)
  (fun t _ t' _ h1 h2=>by
    simp only [Prod.mk.injEq] at h1
    exact Prod.ext h2 (Prod.ext h1.1 h1.2))
  (fun t ht=>by
    obtain ⟨⟨np,nG,qx⟩,-⟩:=aJ.mp ht
    obtain ⟨-,-,hl,oW,oT,oH⟩:=bP ht
    exact ⟨nG,qx,oH,np,oW,oT,hl⟩) X
lemma eu {P:Fi Pt} {x:Pt→ℝ} (hx:InjOn x P):
  (bW P).card≤(aP P x).card:=by
 refine Finset.card_le_card_of_surjOn (fun t=>({t.1,t.2.1,t.2.2}:Fi Pt)) ?_
 intro S hS
 simp only [bW,Finset.coe_filter,Cy,Finset.mem_powersetCard] at hS
 obtain ⟨⟨rS,hS3⟩,mE⟩:=hS
 have key:∀ p q r,p∈S→q∈S→ r∈S→x p<x q→x q<x r→
   S∈(fun t:Pt×Pt×Pt=>({t.1,t.2.1,t.2.2}:Fi Pt)) ''
    (aP P x:Set (Pt×Pt×Pt)):=by
  intro p q r hp hq hr h1 h2
  have oW:p≠q:=fun h=>by rw [h] at h1; exact lt_irrefl _ h1
  have oT:p≠r:=fun h=>by rw [h] at h1; exact lt_irrefl _ (h1.trans h2)
  have oH:q≠r:=fun h=>by rw [h] at h2; exact lt_irrefl _ h2
  have my:({p,q,r}:Fi Pt)⊆S:=by
   simp [Finset.insert_subset_iff,hp,hq,hr]
  have hc:({p,q,r}:Fi Pt).card=3:=by
   rw [Finset.card_insert_of_notMem (by simp [oW,oT]),Finset.card_pair oH]
  have heq:({p,q,r}:Fi Pt)=S:=
   Finset.eq_of_subset_of_card_le my (by rw [hc,hS3])
  refine ⟨(p,q,r),?_,heq⟩
  rw [Finset.mem_coe,aJ]
  refine ⟨⟨rS hp,rS hq,rS hr⟩,h1,h2,?_⟩
  have:(({p,q,r}:Fi Pt):Set Pt)=({p,q,r}:Set Pt):=by simp
  rw [← this,heq]
  exact mE
 obtain ⟨a,b,c,hab,hac,hbc,rfl⟩:=Finset.card_eq_three.mp hS3
 have ha:a∈({a,b,c}:Fi Pt):=by simp
 have hb:b∈({a,b,c}:Fi Pt):=by simp
 have hc:c∈({a,b,c}:Fi Pt):=by simp
 have xab:x a≠x b:=fun h=>hab (hx (rS ha) (rS hb) h)
 have xac:x a≠x c:=fun h=>hac (hx (rS ha) (rS hc) h)
 have xbc:x b≠x c:=fun h=>hbc (hx (rS hb) (rS hc) h)
 rcases lt_or_gt_of_ne xab with h1 | h1<;>rcases lt_or_gt_of_ne xac with h2 | h2<;>
  rcases lt_or_gt_of_ne xbc with h3 | h3
 ·exact key a b c ha hb hc h1 h3
 ·exact key a c b ha hc hb h2 h3
 ·exact absurd (h1.trans h3) (not_lt.mpr h2.le)
 ·exact key c a b hc ha hb h2 h1
 ·exact key b a c hb ha hc h1 h2
 ·exact absurd (h3.trans h1) (not_lt.mpr h2.le)
 ·exact key b c a hb hc ha h3 h2
 ·exact key c b a hc hb ha h3 h1
lemma fl {k M:ℕ} (hM:1≤M) {P:Fi Pt} (hP:dU k M P)
  {x:Pt→ℝ} (hx:InjOn x P) (hN:8*M≤P.card):
  (P.card:ℝ) ^ 2/(16*M)≤(aP P x).card:=by
 have h:=(iQ hP).trans (eu hx)
 set N:=P.card with Bv
 set h2:=N/2 with hh2
 set q:=(N-h2)/M with hq
 have e1:N≤2*h2+1:=by omega
 have e2:N-h2<(q+1)*M:=by
  have:=Nat.lt_mul_div_succ (N-h2) (show 0<M by omega)
  rw [← hq] at this; linarith
 have e3:h2≤N:=by omega
 have e4:2*h2≤N:=by omega
 have r4:2*(h2:ℝ)≤N:=by exact_mod_cast e4
 have r1:(N:ℝ)≤2*h2+1:=by exact_mod_cast e1
 have r2:(N:ℝ)-h2<(q+1)*M:=by
  have:((N-h2:ℕ):ℝ)<((q+1)*M:ℕ):=by exact_mod_cast e2
  push_cast [e3] at this; linarith
 have r3:((h2*q:ℕ):ℝ)≤(aP P x).card:=by exact_mod_cast h
 have yD:(1:ℝ)≤M:=by exact_mod_cast hM
 have t6:8*(M:ℝ)≤N:=by exact_mod_cast hN
 push_cast at r3
 rw [CA (by positivity)]
 have tQ:(N:ℝ)/2-M≤q*M:=by nlinarith
 have hq0:(0:ℝ)≤q:=Cw _
 have hh0:(0:ℝ)≤h2:=Cw _
 nlinarith [AE tQ hh0]
lemma dk {α:Type*} {s:Fi α} {B:ℝ} (h:(s.card:ℝ)≤B+1)
  (_hB:0≤B):
  s.card≤⌊B⌋₊+1:=by
 have:(s.card:ℝ)<⌊B⌋₊+1+1:=by linarith [Nat.lt_floor_add_one B]
 have:s.card<⌊B⌋₊+1+1:=by exact_mod_cast this
 omega
set_option maxHeartbeats 1000000 in
lemma ik {k M:ℕ} (hk:4≤k) (hM:1≤M) {P:Fi Pt}
  (hP:dU k M P) {x:Pt→ℝ} (hx:InjOn x P) {mv r:ℕ} (hr:0<r)
  (mX:256*(k-3)*M≤ mv) (good:ℕ→Prop) [DecidablePred good] {δ:ℝ}
  (mI:δ*(384*((k-3:ℕ):ℝ)*M)≤1)
  (oC:(((CB (mv*r)).filter (fun a=>¬ good a)).card:ℝ)≤
    δ*((mv*r:ℕ):ℝ))
  (hN:8*M≤P.card) (rW:mv*r≤P.card):
  ∃ a b c,a< mv*r∧b< mv*r∧c< mv*r∧good a∧good b∧good c∧
   a/r<b/r∧b/r<c/r∧
   (P.card:ℝ) ^ 2/(32*M*((mv*r:ℕ):ℝ) ^ 3)≤
     (ai (b6 P x (mv*r) a) (b6 P x (mv*r) b)
       (b6 P x (mv*r) c)).card:=by
 obtain ⟨m,hm⟩:∃ m,m=mv*r:=⟨_,rfl⟩
 obtain ⟨N,r5⟩:∃ N,N=P.card:=⟨_,rfl⟩
 obtain ⟨K,hK⟩:∃ K,K=k-3:=⟨_,rfl⟩
 rw [← hm,← r5]
 rw [← hm] at oC
 rw [← hK] at mX mI
 rw [← r5] at hN
 rw [← hm,← r5] at rW
 have hK1:1≤K:=by omega
 have m8:0< mv:=by
  have:0<256*K*M:=Nat.mul_pos (Nat.mul_pos (by norm_num) hK1) hM
  omega
 have oh:0< m:=by rw [hm]; exact Nat.mul_pos m8 hr
 have pn:0<N:=by omega
 set V:=P.image x with hV
 have hVN:V.card=N:=by rw [r5]; exact CR hx
 obtain ⟨cell,oU⟩:∃ f:Pt→ℕ,f=fun p=>cV V m (x p):=⟨_,rfl⟩
 have mQ:∀ p∈P,cell p< m:=fun p hp=>by
  rw [oU]; exact kF (Finset.mem_image_of_mem x hp) oh
 have ox:∀ p,cell p/r=cV V mv (x p):=fun p=>by
  rw [oU,hm]; exact lK V hr _
 have sB:∀ p q,x p<x q→cell p/r≤cell q/r:=fun p q h=>by
  rw [ox,ox]; exact k9 V mv h.le
 have ql:∀ a,b6 P x m a=P.filter (fun p=>cell p=a):=fun a=>by
  rw [oU]; rfl
 have hMr:(1:ℝ)≤M:=by exact_mod_cast hM
 have xJ:(0:ℝ)<M:=by linarith
 have hKr:(1:ℝ)≤K:=by exact_mod_cast hK1
 have o8:(0:ℝ)<N:=by exact_mod_cast pn
 have hmr:(0:ℝ)< m:=by exact_mod_cast oh
 have tq:(0:ℝ)< mv:=by exact_mod_cast m8
 have sw:256*(K:ℝ)*M≤ mv:=by exact_mod_cast mX
 have hNmr:(m:ℝ)≤N:=by exact_mod_cast rW
 have xL:(mv:ℝ)≤ m:=by
  have:mv≤ m:=by rw [hm]; exact Nat.le_mul_of_pos_right mv hr
  exact_mod_cast this
 have pe:0≤δ:=by
  have:(0:ℝ)≤δ*m:=le_trans (Cw _) oC
  exact nonneg_of_mul_nonneg_left this hmr
 set T:=aP P x with hT
 have Ag:(N:ℝ) ^ 2/(16*M)≤T.card:=by
  rw [r5]; exact fl hM hP hx (by rw [← r5]; exact hN)
 obtain ⟨mJ,ow⟩:∃ B,B=P.filter (fun p=>¬ good (cell p)):=⟨_,rfl⟩
 have pZ:(mJ.card:ℝ)≤2*δ*N:=by
  have h1:mJ.card≤(⌊(N:ℝ)/m⌋₊+1)*
    ((CB m).filter (fun a=>¬ good a)).card:=by
   refine le_trans (Finset.card_le_mul_card_image mJ _ (f:=cell) ?_)
    (Nat.mul_le_mul_left _ ?_)
   ·intro a ha
    obtain ⟨p,hp,rfl⟩:=CD.mp ha
    rw [ow] at hp
    have nb:p∈P:=(rq.mp hp).1
    refine dk ?_ (by positivity)
    refine le_trans ?_ (r5 ▸ (fj hx oh (mQ p nb)).1)
    refine Nat.cast_le.mpr (AP ?_)
    intro q hq
    rw [ql]
    rw [ow] at hq
    simp only [rq] at hq ⊢
    exact ⟨hq.1.1,hq.2⟩
   ·refine AP (fun a ha=>?_)
    obtain ⟨p,hp,rfl⟩:=CD.mp ha
    simp only [ow,rq,Finset.mem_range] at hp ⊢
    exact ⟨mQ p hp.1,hp.2⟩
  have h2:(mJ.card:ℝ)≤((N:ℝ)/m+1)*(δ*m):=by
   have qC:(mJ.card:ℝ)≤((⌊(N:ℝ)/m⌋₊:ℝ)+1)*
     (((CB m).filter (fun a=>¬ good a)).card:ℝ):=by exact_mod_cast h1
   refine qC.trans (mul_le_mul (by linarith [Nat.floor_le (by positivity:(0:ℝ)≤N/m)])
    oC (Cw _)
    (by positivity))
  have:((N:ℝ)/m+1)*(δ*m)=δ*(N+m):=by field_simp
  nlinarith
 obtain ⟨ni,oF⟩:∃ C,C=(P ×ˢ P).filter (fun pq=>cell pq.1/r=cell pq.2/r):=
  ⟨_,rfl⟩
 have hSC:(ni.card:ℝ)≤((N:ℝ)/mv+1)*N:=by
  have h1:ni.card≤(⌊(N:ℝ)/mv⌋₊+1)*N:=by
   refine le_trans (Finset.card_le_mul_card_image ni _ (f:=(Prod.fst:Pt×Pt→Pt)) ?_)
    (Nat.mul_le_mul_left _ ?_)
   ·intro p hp
    obtain ⟨pq,hpq,rfl⟩:=CD.mp hp
    rw [oF] at hpq
    have nb:pq.1∈P:=(CE.mp (rq.mp hpq).1).1
    refine dk ?_ (by positivity)
    have ub:cV V mv (x pq.1)< mv:=kF (Finset.mem_image_of_mem x nb) m8
    refine le_trans ?_ (r5 ▸ (fj hx m8 ub).1)
    refine Nat.cast_le.mpr ?_
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    ·intro w hw
     simp only [Finset.coe_filter,Cy,oF,rq,
      CE] at hw
     simp only [b6,Finset.coe_filter,Cy]
     refine ⟨hw.1.1.2,?_⟩
     rw [← ox,← ox,← hw.1.2,hw.2]
    ·intro w hw w' hw' h
     simp only [Finset.coe_filter,Cy,oF,rq] at hw hw'
     exact Prod.ext (hw.2.trans hw'.2.symm) h
   ·rw [r5]
    refine AP (fun p hp=>?_)
    obtain ⟨pq,hpq,rfl⟩:=CD.mp hp
    rw [oF] at hpq
    exact (CE.mp (rq.mp hpq).1).1
  have qC:(ni.card:ℝ)≤((⌊(N:ℝ)/mv⌋₊:ℝ)+1)*N:=by exact_mod_cast h1
  exact qC.trans (CK
   (by linarith [Nat.floor_le (by positivity:(0:ℝ)≤N/mv)]) o8.le)
 obtain ⟨po,pU⟩:∃ G,G=T.filter (fun t=>good (cell t.1)∧good (cell t.2.1)∧
   good (cell t.2.2)∧cell t.1/r<cell t.2.1/r∧cell t.2.1/r<cell t.2.2/r):=
  ⟨_,rfl⟩
 obtain ⟨B1,hB1⟩:∃ B,B=T.filter (fun t=>(t.1,t.2.1)∈mJ ×ˢ P):=⟨_,rfl⟩
 obtain ⟨B2,hB2⟩:∃ B,B=T.filter (fun t=>(t.1,t.2.1)∈P ×ˢ mJ):=⟨_,rfl⟩
 obtain ⟨B3,hB3⟩:∃ B,B=T.filter (fun t=>(t.1,t.2.2)∈P ×ˢ mJ):=⟨_,rfl⟩
 obtain ⟨B4,hB4⟩:∃ B,B=T.filter (fun t=>(t.1,t.2.1)∈ni):=⟨_,rfl⟩
 obtain ⟨B5,hB5⟩:∃ B,B=T.filter (fun t=>(t.2.1,t.2.2)∈ni):=⟨_,rfl⟩
 have pJ:T⊆po∪(B1∪(B2∪(B3∪(B4∪B5)))):=by
  intro t ht
  have p4:=aJ.mp ht
  obtain ⟨⟨np,nG,qx⟩,oj,h23,-⟩:=p4
  rw [pU,hB1,hB2,hB3,hB4,hB5]
  simp only [Finset.mem_union,rq,CE,ow,oF]
  by_cases g1:good (cell t.1)
  ·by_cases g2:good (cell t.2.1)
   ·by_cases g3:good (cell t.2.2)
    ·by_cases c12:cell t.1/r<cell t.2.1/r
     ·by_cases c23:cell t.2.1/r<cell t.2.2/r
      ·exact Or.inl ⟨ht,g1,g2,g3,c12,c23⟩
      ·have:=sB _ _ h23
       exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ht,⟨nG,qx⟩,by omega⟩))))
     ·have:=sB _ _ oj
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht,⟨np,nG⟩,by omega⟩))))
    ·exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ht,np,qx,g3⟩)))
   ·exact Or.inr (Or.inr (Or.inl ⟨ht,np,nG,g2⟩))
  ·exact Or.inr (Or.inl ⟨ht,⟨np,g1⟩,nG⟩)
 have BR:T.card≤po.card+(B1.card+(B2.card+(B3.card+(B4.card+B5.card)))):=by
  refine (AP pJ).trans ?_
  refine (CO _ _).trans (Nat.add_le_add_left ?_ _)
  refine (CO _ _).trans (Nat.add_le_add_left ?_ _)
  refine (CO _ _).trans (Nat.add_le_add_left ?_ _)
  exact (CO _ _).trans (Nat.add_le_add_left (CO _ _) _)
 have tu:=hP.1
 have e1:B1.card≤K*(mJ.card*N):=by
  rw [hB1,hK,r5,← Finset.card_product]; exact bd tu x _
 have e2:B2.card≤K*(N*mJ.card):=by
  rw [hB2,hK,r5,← Finset.card_product]; exact bd tu x _
 have e3:B3.card≤K*(N*mJ.card):=by
  rw [hB3,hK,r5,← Finset.card_product]; exact dz tu x _
 have e4:B4.card≤K*ni.card:=by
  rw [hB4,hK]; exact bd tu x _
 have e5:B5.card≤K*ni.card:=by
  rw [hB5,hK]; exact dy tu x _
 have AM:(N:ℝ) ^ 2/(32*M)≤po.card:=by
  have hTle':(T.card:ℝ)≤po.card+(B1.card+(B2.card+(B3.card+(B4.card+
    B5.card)))):=by exact_mod_cast BR
  have yB:(B1.card:ℝ)≤K*(mJ.card*N):=by exact_mod_cast e1
  have e2':(B2.card:ℝ)≤K*(N*mJ.card):=by exact_mod_cast e2
  have e3':(B3.card:ℝ)≤K*(N*mJ.card):=by exact_mod_cast e3
  have e4':(B4.card:ℝ)≤K*ni.card:=by exact_mod_cast e4
  have e5':(B5.card:ℝ)≤K*ni.card:=by exact_mod_cast e5
  have rj:(mv:ℝ)≤N:=xL.trans hNmr
  have f1:(K:ℝ)*(mJ.card*N)≤N ^ 2/(192*M):=by
   have:(K:ℝ)*(mJ.card*N)≤K*(2*δ*N*N):=
    AE (CK pZ o8.le) (by positivity)
   have rD:δ*(384*K*M)≤1:=by exact_mod_cast mI
   rw [le_div_iff₀ (by linarith)]
   nlinarith [CK rD (sq_nonneg (N:ℝ))]
  have f2:(K:ℝ)*ni.card≤N ^ 2/(128*M):=by
   have h1:(ni.card:ℝ)≤2*N ^ 2/mv:=by
    refine hSC.trans ?_
    rw [le_div_iff₀ tq]
    have:((N:ℝ)/mv+1)*N*mv=N*N+N*mv:=by field_simp
    rw [this]; nlinarith
   have h2:(K:ℝ)*(2*N ^ 2/mv)≤N ^ 2/(128*M):=by
    rw [mul_div_assoc',div_le_div_iff₀ tq (by linarith)]
    nlinarith [AE sw (sq_nonneg (N:ℝ))]
   exact (AE h1 (by positivity)).trans h2
  have:(N:ℝ) ^ 2/(16*M)=N ^ 2/(32*M)+3*(N ^ 2/(192*M))+
    2*(N ^ 2/(128*M))+N ^ 2/(64*M)-N ^ 2/(64*M)-N ^ 2/(64*M)+
    N ^ 2/(64*M):=by field_simp; ring
  have mA:0≤(N:ℝ) ^ 2/(64*M):=div_nonneg (sq_nonneg _) (by linarith)
  nlinarith
 have sy:∀ t∈po,(cell t.1,cell t.2.1,cell t.2.2)∈
   CB m ×ˢ CB m ×ˢ CB m:=by
  intro t ht
  rw [pU] at ht
  obtain ⟨⟨np,nG,qx⟩,-⟩:=aJ.mp (rq.mp ht).1
  simp only [CE,Finset.mem_range]
  exact ⟨mQ _ np,mQ _ nG,mQ _ qx⟩
 have wH:((CB m ×ˢ CB m ×ˢ CB m).card:ℝ)=(m:ℝ) ^ 3:=by
  simp only [Finset.card_product,Finset.card_range]; push_cast; ring
 obtain ⟨y,-,hy⟩:=Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to sy
  ⟨(0, 0, 0), by simp [oh]⟩ (b := (N : ℝ) ^ 2 / (32 * M * (m : ℝ) ^ 3)) (by
    rw [nsmul_eq_mul,wH]
    refine le_trans (le_of_eq ?_) AM
    field_simp)
 have mA:0<(N:ℝ) ^ 2/(32*M*(m:ℝ) ^ 3):=
  div_pos (by positivity) (mul_pos (by linarith) (by positivity))
 obtain ⟨mM,nZ⟩:(po.filter (fun t=>(cell t.1,cell t.2.1,cell t.2.2)=y)).Nonempty:=by
  rw [← Finset.card_pos]
  exact_mod_cast mA.trans_le hy
 obtain ⟨tc,zf⟩:=rq.mp nZ
 rw [pU] at tc
 obtain ⟨qS,g1,g2,g3,c12,c23⟩:=rq.mp tc
 obtain ⟨⟨sJ,wA,yZ⟩,-⟩:=aJ.mp qS
 rw [← zf] at hy
 refine ⟨cell mM.1,cell mM.2.1,cell mM.2.2,mQ _ sJ,mQ _ wA,mQ _ yZ,
  g1,g2,g3,c12,c23,hy.trans (Nat.cast_le.mpr (AP ?_))⟩
 intro t ht
 obtain ⟨htG,hty⟩:=rq.mp ht
 rw [pU] at htG
 have htT:=(rq.mp htG).1
 simp only [Prod.mk.injEq] at hty
 obtain ⟨ha,hb,hc⟩:=hty
 obtain ⟨⟨np,nG,qx⟩,-,-,mE⟩:=aJ.mp htT
 obtain ⟨-,-,-,oW,oT,oH⟩:=bP htT
 simp only [ai,rq,CE,ql]
 exact ⟨⟨⟨np,ha⟩,⟨nG,hb⟩,⟨qx,hc⟩⟩,oW,oT,oH,mE⟩
end bu
end aW
end
section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace aW
open scoped Classical
namespace bu
lemma gv {ι:Type*} {L:Filter ι} {f:ι→Pt→ℝ} {B:ι→Fi Pt}
  {hB:∀ i,(B i).Nonempty} {ν:Pr ℝ}
  (mw:Te (fun i=>ag (f i) (B i) (hB i)) L (𝓝 ν))
  {y lo hi:ι→ℝ} {σ:ℝ} (uE:Te lo L (𝓝 σ)) (u0:Te hi L (𝓝 σ))
  (h1:∀ᶠ i in L,lo i*(B i).card≤af (f i) (B i) (Iic (y i)))
  (h2:∀ᶠ i in L,(af (f i) (B i) (Iio (y i)):ℝ)≤hi i*(B i).card)
  {z:ℝ} (oI:((ν:Me ℝ) (Iio z)).toReal<σ)
  (qz:σ<((ν:Me ℝ) (Iic z)).toReal):
  Te y L (𝓝 z):=by
 rw [tendsto_order]
 constructor
 ·intro a ha
  have hle:((ν:Me ℝ) (Iic a)).toReal≤((ν:Me ℝ) (Iio z)).toReal:=
   ENNReal.toReal_mono (Co _ _) (measure_mono (Iic_subset_Iio.mpr ha))
  obtain ⟨ρ,rP,wS⟩:=exists_between (hle.trans_lt oI)
  have e1:=aj mw isClosed_Iic rP
  have e2:=uE.eventually (lt_mem_nhds wS)
  filter_upwards [e1,e2,h1] with i q2 rV hi3
  by_contra hya
  push Not at hya
  have tN:(af (f i) (B i) (Iic (y i)):ℝ)≤af (f i) (B i) (Iic a):=by
   exact_mod_cast cz _ _ (Iic_subset_Iic.mpr hya)
  have hc:(0:ℝ)<(B i).card:=by exact_mod_cast (hB i).card_pos
  nlinarith
 ·intro b hb
  have hle:((ν:Me ℝ) (Iic z)).toReal≤((ν:Me ℝ) (Iio b)).toReal:=
   ENNReal.toReal_mono (Co _ _) (measure_mono (Iic_subset_Iio.mpr hb))
  obtain ⟨ρ,rP,wS⟩:=exists_between (qz.trans_le hle)
  have e1:=ah mw isOpen_Iio wS
  have e2:=u0.eventually (gt_mem_nhds rP)
  filter_upwards [e1,e2,h2] with i q2 rV hi3
  by_contra hyb
  push Not at hyb
  have tN:(af (f i) (B i) (Iio b):ℝ)≤af (f i) (B i) (Iio (y i)):=by
   exact_mod_cast cz _ _ (Iio_subset_Iio hyb)
  have hc:(0:ℝ)<(B i).card:=by exact_mod_cast (hB i).card_pos
  nlinarith
lemma fX {ν:Pr ℝ} (mZ:aF (ν:Me ℝ)):
  (ν:Me ℝ) {z | 0<(ν:Me ℝ) {z}}=1:=by
 have hA:{z:ℝ | 0<(ν:Me ℝ) {z}}.Countable:=by
  have:=Measure.countable_meas_level_set_pos (μ:=(ν:Me ℝ)) (g:=id) measurable_id
  simpa using this
 have hc:{z:ℝ | 0<(ν:Me ℝ) {z}}ᶜ={z | (ν:Me ℝ) {z}=0}:=by
  ext z
  simp only [mem_compl_iff,Cy,not_lt,nonpos_iff_eq_zero]
 have h0:(ν:Me ℝ) {z:ℝ | 0<(ν:Me ℝ) {z}}ᶜ=0:=by
  rw [hc]
  unfold aF aa at mZ
  exact Measure.restrict_eq_zero.mp mZ
 have:=measure_add_measure_compl (μ:=(ν:Me ℝ)) hA.measurableSet
 rw [h0,add_zero,measure_univ] at this
 exact this
lemma fE {ν:Pr ℝ} (mZ:aF (ν:Me ℝ))
  {u v:ℝ} (m0:u≤v):
  volume (Ioo u v \ ⋃ z∈{z:ℝ | 0<(ν:Me ℝ) {z}},
   Ioo (u+(v-u)*((ν:Me ℝ) (Iio z)).toReal)
    (u+(v-u)*((ν:Me ℝ) (Iic z)).toReal))=0:=by
 obtain ⟨μ,og⟩:∃ μ,μ=(ν:Me ℝ):=⟨_,rfl⟩
 have hprob:IsProbabilityMeasure μ:=by rw [og]; infer_instance
 rw [← og]
 obtain ⟨A,hAd⟩:∃ A,A={z:ℝ | 0<μ {z}}:=⟨_,rfl⟩
 rw [← hAd]
 have hA:A.Countable:=by
  have:=Measure.countable_meas_level_set_pos (μ:=μ) (g:=id) measurable_id
  rw [hAd]; simpa using this
 obtain ⟨J,hJ⟩:∃ J:ℝ→Set ℝ,J=fun z=>Ioo (u+(v-u)*(μ (Iio z)).toReal)
   (u+(v-u)*(μ (Iic z)).toReal):=⟨_,rfl⟩
 have hJz:∀ z,Ioo (u+(v-u)*(μ (Iio z)).toReal) (u+(v-u)*(μ (Iic z)).toReal)=
   J z:=fun z=>by rw [hJ]
 simp_rw [hJz]
 have nX:A.PairwiseDisjoint J:=by
  have key:∀ z z',z<z'→Disjoint (J z) (J z'):=by
   intro z z' h
   have:(μ (Iic z)).toReal≤(μ (Iio z')).toReal:=
    ENNReal.toReal_mono (Co _ _) (measure_mono (Iic_subset_Iio.mpr h))
   have hm:(v-u)*(μ (Iic z)).toReal≤(v-u)*(μ (Iio z')).toReal:=
    AE this (by linarith)
   rw [hJ]
   exact Set.disjoint_left.mpr (fun s hs r7=>by
    simp only [mem_Ioo] at hs r7
    linarith [hs.2,r7.1])
  intro z _ z' _ hzz'
  rcases lt_or_gt_of_ne hzz' with h | h
  ·exact key z z' h
  ·exact (key z' z h).symm
 have zx:∀ z,volume (J z)=ENNReal.ofReal (v-u)*μ {z}:=by
  intro z
  rw [hJ]
  simp only [Real.volume_Ioo]
  have hIic:μ (Iic z)=μ (Iio z)+μ {z}:=by
   rw [← Iio_union_right,measure_union (Set.disjoint_left.mpr (fun s hs r7=>by
    simp only [mem_Iio] at hs; simp only [mem_singleton_iff] at r7; rw [r7] at hs;
    exact lt_irrefl _ hs)) (measurableSet_singleton z)]
  have h':(μ (Iic z)).toReal=(μ (Iio z)).toReal+(μ {z}).toReal:=by
   rw [hIic,ENNReal.toReal_add (Co _ _) (Co _ _)]
  rw [show u+(v-u)*(μ (Iic z)).toReal-(u+(v-u)*(μ (Iio z)).toReal)=
   (v-u)*(μ {z}).toReal by rw [h']; ring]
  rw [ENNReal.ofReal_mul (by linarith),ENNReal.ofReal_toReal (Co _ _)]
 have hsum:volume (⋃ z∈A,J z)=ENNReal.ofReal (v-u):=by
  rw [measure_biUnion hA nX (fun z _=>by rw [hJ]; exact measurableSet_Ioo)]
  simp_rw [zx]
  rw [ENNReal.tsum_mul_left]
  have Ax:∑' z:A,μ {(z:ℝ)}=1:=by
   rw [← measure_biUnion hA (fun z _ z' _ h=>Set.disjoint_singleton.mpr h)
    (fun _ _=>measurableSet_singleton _)]
   rw [Set.biUnion_of_singleton,hAd,og]
   exact fX mZ
  rw [Ax,mul_one]
 have my:(⋃ z∈A,J z)⊆Ioo u v:=by
  intro s hs
  simp only [mem_iUnion] at hs
  obtain ⟨z,-,hs⟩:=hs
  rw [hJ] at hs
  simp only [mem_Ioo] at hs ⊢
  have h1:0≤(μ (Iio z)).toReal:=ENNReal.toReal_nonneg
  have h2:(μ (Iic z)).toReal≤1:=by
   have:μ (Iic z)≤1:=prob_le_one
   exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
  constructor<;>nlinarith
 have Bf:MeasurableSet (⋃ z∈A,J z):=
  MeasurableSet.biUnion hA (fun z _=>by rw [hJ]; exact measurableSet_Ioo)
 rw [measure_sdiff my Bf.nullMeasurableSet (by rw [hsum]; exact ENNReal.ofReal_ne_top),
  Real.volume_Ioo,hsum,tsub_self]
lemma fT {E : Set ℝ} {nx mH c : ℝ} (hc : 0 < c) (tI : c ≤ 1)
  (h:∀ a b:ℚ,nx<a→a<b→(b:ℝ)< mH→∃ u v:ℚ,a≤u∧u<v∧v≤b∧
    c*(b-a)≤v-u∧volume (E∩Ioo (u:ℝ) v)=0):
  volume (E∩Ioo nx mH)=0:=by
 have key:∀ k:ℕ,∀ a b:ℚ,nx<a→a≤b→(b:ℝ)< mH→
   volume (E∩Icc (a:ℝ) b)≤ENNReal.ofReal ((1-c) ^ k*(b-a)):=by
  intro k
  induction k with
  | zero=>
   intro a b _ _ _
   simp only [pow_zero,one_mul]
   exact (measure_mono inter_subset_right).trans (Real.volume_Icc).le
  | succ k ih=>
   intro a b ha hab hb
   rcases eq_or_lt_of_le hab with heq | mF
   ·subst heq
    refine le_of_eq_of_le ?_ (zero_le)
    exact CN (fun s hs=>by
     obtain ⟨-,h1,h2⟩:=hs; exact le_antisymm h2 h1) (measure_singleton (a:ℝ))
   obtain ⟨u,v,rf,m0,rt,hlen,oo⟩:=h a b ha mF hb
   have qD:(a:ℝ)≤u:=by exact_mod_cast rf
   have qF:(v:ℝ)≤b:=by exact_mod_cast rt
   have o4:(u:ℝ)<v:=by exact_mod_cast m0
   have my:E∩Icc (a:ℝ) b⊆(E∩Icc (a:ℝ) u∪E∩Ioo (u:ℝ) v)∪
     E∩Icc (v:ℝ) b:=by
    rintro s ⟨hs,h1,h2⟩
    by_cases Bd:s≤u
    ·exact Or.inl (Or.inl ⟨hs,h1,Bd⟩)
    ·by_cases hsv:s<v
     ·exact Or.inl (Or.inr ⟨hs,lt_of_not_ge Bd,hsv⟩)
     ·exact Or.inr ⟨hs,le_of_not_gt hsv,h2⟩
   have i1:=ih a u ha rf (lt_of_le_of_lt qF hb |>.trans_le' o4.le)
   have i2:=ih v b (lt_of_lt_of_le ha (qD.trans o4.le)) rt hb
   have hk:(0:ℝ)≤(1-c) ^ k:=pow_nonneg (by linarith) k
   calc volume (E∩Icc (a:ℝ) b)≤volume (E∩Icc (a:ℝ) u)+volume (E∩Ioo (u:ℝ) v)+
         volume (E∩Icc (v:ℝ) b):=
         (measure_mono my).trans ((measure_union_le _ _).trans
           (add_le_add (measure_union_le _ _) le_rfl))
    _≤ENNReal.ofReal ((1-c) ^ k*(u-a))+0+
         ENNReal.ofReal ((1-c) ^ k*(b-v)):=by
         rw [oo]; gcongr
    _=ENNReal.ofReal ((1-c) ^ k*(u-a)+(1-c) ^ k*(b-v)):=by
         rw [add_zero,ENNReal.ofReal_add (mul_nonneg hk (by linarith))
          (mul_nonneg hk (by linarith))]
    _≤ENNReal.ofReal ((1-c) ^ (k+1)*(b-a)):=by
         refine ENNReal.ofReal_le_ofReal ?_
         rw [pow_succ]
         nlinarith
 have oo:∀ a b:ℚ,nx<a→a≤b→(b:ℝ)< mH→volume (E∩Icc (a:ℝ) b)=0:=by
  intro a b ha hab hb
  have ht:Te (fun k:ℕ=>ENNReal.ofReal ((1-c) ^ k*(b-a))) AB
    (𝓝 (ENNReal.ofReal (0*(b-a)))):=
   ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith)
    (by linarith)).mul_const _)
  rw [zero_mul,ENNReal.ofReal_zero] at ht
  exact le_antisymm (ge_of_tendsto' ht (fun k=>key k a b ha hab hb)) (zero_le)
 have p9:E∩Ioo nx mH⊆⋃ a:ℚ,⋃ b:ℚ,
   (if nx<a∧a≤b∧(b:ℝ)< mH then E∩Icc (a:ℝ) b else ∅):=by
  rintro s ⟨hs,h1,h2⟩
  obtain ⟨a,x3,ha2⟩:=exists_rat_btwn h1
  obtain ⟨b,pY,yA⟩:=exists_rat_btwn h2
  simp only [mem_iUnion]
  refine ⟨a,b,?_⟩
  have hab:a≤b:=by exact_mod_cast (ha2.trans pY).le
  simp only [x3,hab,yA,and_self,ite_true]
  exact ⟨hs,ha2.le,pY.le⟩
 refine CN p9 (measure_iUnion_null (fun a=>measure_iUnion_null (fun b=>?_)))
 split_ifs with hab
 ·exact oo a b hab.1 hab.2.1 hab.2.2
 ·exact measure_empty
def cK (mv r:ℕ) (fK fL:ℝ→ℝ→ℝ→Prop) (a:ℕ):Prop:=
 ∀ i∈Finset.Ico 1 mv,
  (a/r< i→fK ((i:ℝ)/mv) ((a:ℝ)/((mv*r:ℕ):ℝ))
    (((a:ℝ)+1)/((mv*r:ℕ):ℝ)))∧
  (i≤a/r→fL ((i:ℝ)/mv) ((a:ℝ)/((mv*r:ℕ):ℝ))
    (((a:ℝ)+1)/((mv*r:ℕ):ℝ)))
noncomputable def gb (mv r:ℕ) (fK fL:ℝ→ℝ→ℝ→Prop):Set ℝ:=
 ⋃ a∈(CB (mv*r)).filter (fun a=>¬ cK mv r fK fL a),
  Ico ((a:ℝ)/((mv*r:ℕ):ℝ)) (((a:ℝ)+1)/((mv*r:ℕ):ℝ))
lemma eY {p m:ℝ} (hm:0< m) {a:ℕ} (hp:0≤p):
  p∈Ico ((a:ℝ)/m) (((a:ℝ)+1)/m)↔a=⌊p*m⌋₊:=by
 rw [mem_Ico,CA hm,lt_div_iff₀ hm,eq_comm,Nat.floor_eq_iff (by positivity)]
lemma kr (mv r:ℕ) (hm:0< mv*r) (fK fL:ℝ→ℝ→ℝ→Prop):
  volume (gb mv r fK fL)=ENNReal.ofReal
   ((((CB (mv * r)).filter (fun a => ¬ cK mv r fK fL a)).card : ℝ) /
     ((mv*r:ℕ):ℝ)):=by
 have nW:(0:ℝ)<((mv*r:ℕ):ℝ):=by exact_mod_cast hm
 unfold gb
 rw [measure_biUnion_finset]
 ·simp only [Real.volume_Ico]
  have:∀ a:ℕ,((a:ℝ)+1)/((mv*r:ℕ):ℝ)-(a:ℝ)/((mv*r:ℕ):ℝ)=
    1/((mv*r:ℕ):ℝ):=fun a=>by ring
  simp_rw [this]
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul
   (Cw _),mul_one_div]
 ·intro a _ b _ hab
  refine Set.disjoint_left.mpr (fun p mZ se=>hab ?_)
  have hp:0≤p:=le_trans (by positivity) mZ.1
  rw [eY nW hp] at mZ se
  rw [mZ,se]
 ·intro a _
  exact measurableSet_Ico
lemma eD (mv r:ℕ) (fK fL:ℝ→ℝ→ℝ→Prop):
  gb mv r fK fL⊆Icc 0 1:=by
 intro p hp
 unfold gb at hp
 simp only [mem_iUnion,rq,Finset.mem_range] at hp
 obtain ⟨a,⟨ha,-⟩,h1,h2⟩:=hp
 have hm:0< mv*r:=by omega
 have nW:(0:ℝ)<((mv*r:ℕ):ℝ):=by exact_mod_cast hm
 have ou:(a:ℝ)+1≤((mv*r:ℕ):ℝ):=by exact_mod_cast ha
 constructor
 ·exact le_trans (by positivity) h1
 ·refine (h2.trans_le ?_).le
  rw [div_le_one nW]; exact ou
lemma f5 {mv:ℕ} (mX:0< mv) {fK fL:ℝ→ℝ→ℝ→Prop}
  (wI:∀ t lo hi rZ nr,fK t lo hi→lo≤rZ→nr≤hi→fK t rZ nr)
  (w4:∀ t lo hi rZ nr,fL t lo hi→lo≤rZ→nr≤hi→fL t rZ nr)
  (hL:∀ i∈Finset.Ico 1 mv,volume (Ioo 0 ((i:ℝ)/mv) \
    {p | ∃ lo hi,lo<p∧p<hi∧fK ((i:ℝ)/mv) lo hi})=0)
  (hR:∀ i∈Finset.Ico 1 mv,volume (Ioo ((i:ℝ)/mv) 1 \
    {p | ∃ lo hi,lo<p∧p<hi∧fL ((i:ℝ)/mv) lo hi})=0)
  {δ:ℝ} (mI:0<δ):
  ∃ r:ℕ,0<r∧(((CB (mv*r)).filter
   (fun a=>¬ cK mv r fK fL a)).card:ℝ)≤δ*((mv*r:ℕ):ℝ):=by
 have pL:(0:ℝ)< mv:=by exact_mod_cast mX
 obtain ⟨Z,hZ⟩:∃ Z:Set ℝ,Z={0}∪⋃ i∈Finset.Ico 1 mv,
   ({(i : ℝ) / mv} ∪ (Ioo 0 ((i : ℝ) / mv) \
     {p | ∃ lo hi,lo<p∧p<hi∧fK ((i:ℝ)/mv) lo hi})∪
   (Ioo ((i:ℝ)/mv) 1 \ {p | ∃ lo hi,lo<p∧p<hi∧fL ((i:ℝ)/mv) lo hi})):=
  ⟨_,rfl⟩
 have hZ0:volume Z=0:=by
  rw [hZ]
  refine measure_union_null (measure_singleton 0) ?_
  refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr (fun i hi=>?_)
  refine measure_union_null (measure_union_null (measure_singleton _) (hL i hi)) (hR i hi)
 have hae:∀ᵐ p ∂volume,p∉Z:=measure_eq_zero_iff_ae_notMem.mp hZ0
 have mw:Te (fun r=>volume (gb mv r fK fL)) AB (𝓝 (volume (∅:Set ℝ))):=by
  refine tendsto_measure_of_ae_tendsto_indicator AB MeasurableSet.empty
   (fun r=>?_) measurableSet_Icc (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
   (Eventually.of_forall (fun r=>eD mv r fK fL)) ?_
  ·unfold gb
   exact Finset.measurableSet_biUnion _ (fun _ _=>measurableSet_Ico)
  filter_upwards [hae] with p hp
  simp only [mem_empty_iff_false,iff_false]
  by_cases xK:p∈Ico (0:ℝ) 1
  swap
  ·exact Eventually.of_forall (fun r h=>xK ⟨(eD mv r fK fL h).1,
    lt_of_le_of_ne (eD mv r fK fL h).2 (fun h1=>by
     unfold gb at h
     simp only [mem_iUnion,rq,Finset.mem_range] at h
     obtain ⟨a,⟨ha,-⟩,-,h2⟩:=h
     have hm:0< mv*r:=by omega
     have nW:(0:ℝ)<((mv*r:ℕ):ℝ):=by exact_mod_cast hm
     have ou:(a:ℝ)+1≤((mv*r:ℕ):ℝ):=by exact_mod_cast ha
     rw [h1,lt_div_iff₀ nW] at h2
     linarith)⟩)
  have BB:p≠0:=fun h=>hp (by rw [hZ]; exact Or.inl h)
  have hpZ:∀ i∈Finset.Ico 1 mv,p≠(i:ℝ)/mv∧
    (p∈Ioo 0 ((i:ℝ)/mv)→∃ lo hi,lo<p∧p<hi∧fK ((i:ℝ)/mv) lo hi)∧
    (p∈Ioo ((i:ℝ)/mv) 1→∃ lo hi,lo<p∧p<hi∧fL ((i:ℝ)/mv) lo hi):=by
   intro i hi
   have hn:p∉({(i:ℝ)/mv}∪(Ioo 0 ((i:ℝ)/mv) \
    {p | ∃ lo hi,lo<p∧p<hi∧fK ((i:ℝ)/mv) lo hi})∪
     (Ioo ((i:ℝ)/mv) 1 \ {p | ∃ lo hi,lo<p∧p<hi∧
       fL ((i:ℝ)/mv) lo hi})):=fun h=>hp (by
    rw [hZ]; exact Or.inr (mem_biUnion (x:=i) hi h))
   refine ⟨fun h=>hn (Or.inl (Or.inl (mem_singleton_iff.mpr h))),fun h=>?_,fun h=>?_⟩
   ·by_contra hc; exact hn (Or.inl (Or.inr ⟨h,hc⟩))
   ·by_contra hc; exact hn (Or.inr ⟨h,hc⟩)
  have mA:0<p:=lt_of_le_of_ne xK.1 (Ne.symm BB)
  have yd:∀ i∈Finset.Ico 1 mv,∀ᶠ r:ℕ in AB,
    (p<(i:ℝ)/mv→fK ((i:ℝ)/mv) ((⌊p*((mv*r:ℕ):ℝ)⌋₊:ℝ)/
      ((mv*r:ℕ):ℝ)) (((⌊p*((mv*r:ℕ):ℝ)⌋₊:ℝ)+1)/((mv*r:ℕ):ℝ)))∧
    ((i : ℝ) / mv < p → fL ((i : ℝ) / mv) ((⌊p * ((mv * r : ℕ) : ℝ)⌋₊ : ℝ) /
      ((mv*r:ℕ):ℝ)) (((⌊p*((mv*r:ℕ):ℝ)⌋₊:ℝ)+1)/((mv*r:ℕ):ℝ))):=by
   intro i hi
   obtain ⟨-,hLi,hRi⟩:=hpZ i hi
   have oU:∀ ρ>0,∀ᶠ r:ℕ in AB,p-ρ<(⌊p*((mv*r:ℕ):ℝ)⌋₊:ℝ)/
     ((mv * r : ℕ) : ℝ) ∧ (((⌊p * ((mv * r : ℕ) : ℝ)⌋₊ : ℝ) + 1) / ((mv * r : ℕ) : ℝ)) <
       p+ρ:=by
    intro ρ pb
    obtain ⟨R,hR⟩:=exists_nat_gt (1/(ρ*mv))
    filter_upwards [eventually_gt_atTop R] with r hr
    have tT:(R:ℝ)<r:=by exact_mod_cast hr
    have nW:(0:ℝ)<((mv*r:ℕ):ℝ):=by
     have:0< mv*r:=Nat.mul_pos mX (by omega)
     exact_mod_cast this
    have hinv:1/((mv*r:ℕ):ℝ)<ρ:=by
     rw [div_lt_iff₀ nW]
     push_cast
     rw [div_lt_iff₀ (by positivity)] at hR
     nlinarith
    have f1:=Nat.floor_le (by positivity:0≤p*((mv*r:ℕ):ℝ))
    have f2:=Nat.lt_floor_add_one (p*((mv*r:ℕ):ℝ))
    constructor
    ·rw [lt_div_iff₀ nW]
     have:1<ρ*((mv*r:ℕ):ℝ):=by rw [div_lt_iff₀ nW] at hinv; linarith
     nlinarith
    ·rw [div_lt_iff₀ nW]
     have:1<ρ*((mv*r:ℕ):ℝ):=by rw [div_lt_iff₀ nW] at hinv; linarith
     nlinarith
   rcases lt_or_gt_of_ne (hpZ i hi).1 with mF | xr
   ·obtain ⟨lo,nr,uE,u0,z8⟩:=hLi ⟨mA,mF⟩
    filter_upwards [oU (min (p-lo) (nr-p)) (lt_min (by linarith) (by linarith))]
     with r hr
    refine ⟨fun _=>wI _ _ _ _ _ z8 ?_ ?_,fun h=>absurd h (not_lt.mpr mF.le)⟩
    ·linarith [hr.1,min_le_left (p-lo) (nr-p)]
    ·linarith [hr.2,min_le_right (p-lo) (nr-p)]
   ·obtain ⟨lo,nr,uE,u0,hR'⟩:=hRi ⟨xr,xK.2⟩
    filter_upwards [oU (min (p-lo) (nr-p)) (lt_min (by linarith) (by linarith))]
     with r hr
    refine ⟨fun h=>absurd h (not_lt.mpr xr.le),fun _=>w4 _ _ _ _ _ hR' ?_ ?_⟩
    ·linarith [hr.1,min_le_left (p-lo) (nr-p)]
    ·linarith [hr.2,min_le_right (p-lo) (nr-p)]
  filter_upwards [(Filter.eventually_all_finset _).mpr yd,eventually_gt_atTop 0]
   with r hr nL ts
  unfold gb at ts
  simp only [mem_iUnion,rq,Finset.mem_range] at ts
  obtain ⟨a,⟨-,oC⟩,mZ⟩:=ts
  have hm:0< mv*r:=Nat.mul_pos mX nL
  have nW:(0:ℝ)<((mv*r:ℕ):ℝ):=by exact_mod_cast hm
  have ha:a=⌊p*((mv*r:ℕ):ℝ)⌋₊:=(eY nW mA.le).mp mZ
  have hdiv:a/r=⌊p*mv⌋₊:=by
   rw [ha,← Nat.floor_div_natCast]
   congr 1
   push_cast
   field_simp
  apply oC
  intro i hi
  obtain ⟨h1,h2⟩:=hr i hi
  rw [← ha] at h1 h2
  constructor
  ·intro qv
   rw [hdiv,Nat.floor_lt (by positivity)] at qv
   exact h1 (by rwa [lt_div_iff₀ pL])
  ·intro qv
   rw [hdiv,Nat.le_floor_iff (by positivity)] at qv
   have mC:=(hpZ i hi).1
   refine h2 (lt_of_le_of_ne ?_ (Ne.symm mC))
   rwa [CA pL]
 rw [measure_empty] at mw
 have ob:=(ENNReal.tendsto_nhds_zero.mp mw) (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr mI)
 obtain ⟨r,hr,nL⟩:=(ob.and (eventually_gt_atTop 0)).exists
 have hm:0< mv*r:=Nat.mul_pos mX nL
 have nW:(0:ℝ)<((mv*r:ℕ):ℝ):=by exact_mod_cast hm
 refine ⟨r,nL,?_⟩
 rw [kr mv r hm,ENNReal.ofReal_le_ofReal_iff mI.le,CA nW] at hr
 exact hr
lemma k7 {ι:Type*} [Countable ι] (F:ℕ→ι→ℝ) (hF:∀ n w,F n w∈Icc (0:ℝ) 1):
  ∃ ψ:ℕ→ℕ,StrictMono ψ∧∃ L:ι→ℝ,
   ∀ w,Te (fun n=>F (ψ n) w) AB (𝓝 (L w)):=by
 obtain ⟨L,-,ψ,o7,mw⟩:=(isCompact_univ_pi (fun _:ι=>
  isCompact_Icc (a:=(0:ℝ)) (b:=1))).tendsto_subseq (x:=F)
  (fun n=>by simp only [Set.mem_pi,mem_univ,forall_const]; exact hF n)
 exact ⟨ψ,o7,L,fun w=>(tendsto_pi_nhds.mp mw) w⟩
lemma bD {N:ℕ→ℕ} (hN:Te N AB AB):
  Te (fun n=>1/(N n:ℝ)) AB (𝓝 0):=
 tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)
lemma gB {N j₀ j₁:ℕ→ℕ} (hN:Te N AB AB) {a b c:ℝ}
  (ha:0≤a) (hab:a<b) (hc:0<c)
  (hw:∀ᶠ n in AB,⌈a*N n⌉₊≤j₀ n∧j₀ n≤j₁ n∧j₁ n≤⌈b*N n⌉₊∧
    c*((⌈b*N n⌉₊:ℝ)+1-⌈a*N n⌉₊)≤(j₁ n:ℝ)+1-j₀ n):
  ∃ u v:ℚ,a≤u∧u<v∧(v:ℝ)≤b∧c/2*(b-a)≤v-u∧
   ∃ θ:ℕ→ℕ,StrictMono θ∧∀ᶠ n in AB,
    j₀ (θ n)≤⌈(u:ℝ)*N (θ n)⌉₊∧⌈(v:ℝ)*N (θ n)⌉₊≤j₁ (θ n):=by
 have B6:∀ᶠ n in AB,(⌈a*N n⌉₊≤j₀ n∧j₀ n≤j₁ n∧j₁ n≤⌈b*N n⌉₊∧
   c*((⌈b*N n⌉₊:ℝ)+1-⌈a*N n⌉₊)≤(j₁ n:ℝ)+1-j₀ n)∧1≤N n:=
  hw.and (hN.eventually_ge_atTop 1)
 obtain ⟨z,-,θ,nh,mw⟩:=(isCompact_Icc (a:=(0:ℝ)) (b:=b+1)).prod
  (isCompact_Icc (a:=(0:ℝ)) (b:=b+1)) |>.tendsto_subseq'
  (x:=fun n=>((j₀ n:ℝ)/N n,(j₁ n:ℝ)/N n)) (by
    refine Eventually.frequently ?_
    filter_upwards [B6] with n ⟨⟨_,sh,ya,_⟩,sF⟩
    have o8:(1:ℝ)≤N n:=by exact_mod_cast sF
    have hj:(j₁ n:ℝ)≤⌈b*N n⌉₊:=by exact_mod_cast ya
    have hj':(j₀ n:ℝ)≤j₁ n:=by exact_mod_cast sh
    have rY:0≤b:=by linarith
    have vk:=Nat.ceil_lt_add_one (by positivity:(0:ℝ)≤b*N n)
    have h1:(j₁ n:ℝ)/N n≤b+1:=by
     rw [CA (by linarith)]; nlinarith
    have h0:(j₀ n:ℝ)/N n≤b+1:=
     (div_le_div_of_nonneg_right hj' (by linarith)).trans h1
    exact ⟨⟨by positivity,h0⟩,⟨by positivity,h1⟩⟩)
 obtain ⟨pT,oO⟩:=z
 have oI:Te (fun n=>(j₀ (θ n):ℝ)/N (θ n)) AB (𝓝 pT):=
  ((continuous_fst.tendsto _).comp mw)
 have qz:Te (fun n=>(j₁ (θ n):ℝ)/N (θ n)) AB (𝓝 oO):=
  ((continuous_snd.tendsto _).comp mw)
 have ue:Te (fun n=>N (θ n)) AB AB:=hN.comp nh.tendsto_atTop
 have hinv:=bD ue
 have uj:=nh.tendsto_atTop.eventually B6
 have hr₁:a≤pT:=by
  refine ge_of_tendsto oI ?_
  filter_upwards [uj] with n ⟨⟨h0,_⟩,sF⟩
  have o8:(0:ℝ)<N (θ n):=by exact_mod_cast sF
  rw [le_div_iff₀ o8]
  exact (Nat.le_ceil _).trans (by exact_mod_cast h0)
 have hr₂:oO≤b:=by
  have ht:Te (fun n=>(j₁ (θ n):ℝ)/N (θ n)-1/N (θ n)) AB (𝓝 (oO-0)):=
   qz.sub hinv
  rw [sub_zero] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [uj] with n ⟨⟨_,_,ya,_⟩,sF⟩
  have o8:(0:ℝ)<N (θ n):=by exact_mod_cast sF
  have hj:(j₁ (θ n):ℝ)≤⌈b*N (θ n)⌉₊:=by exact_mod_cast ya
  have rY:0≤b:=by linarith
  have vk:=Nat.ceil_lt_add_one (by positivity:(0:ℝ)≤b*N (θ n))
  rw [← sub_div,CA o8]
  linarith
 have hlen:c*(b-a)≤oO-pT:=by
  have ht:Te (fun n=>(j₁ (θ n):ℝ)/N (θ n)-(j₀ (θ n):ℝ)/N (θ n)+
    1/N (θ n)) AB (𝓝 (oO-pT+0)):=(qz.sub oI).add hinv
  rw [add_zero] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [uj] with n ⟨⟨_,_,_,hc'⟩,sF⟩
  have o8:(0:ℝ)<N (θ n):=by exact_mod_cast sF
  have e1:=Nat.le_ceil (b*N (θ n))
  have e2:=Nat.ceil_lt_add_one (by positivity:(0:ℝ)≤a*N (θ n))
  rw [← sub_div,← add_div,le_div_iff₀ o8]
  nlinarith
 have mA:0<oO-pT:=lt_of_lt_of_le (mul_pos hc (by linarith)) hlen
 obtain ⟨u,hu1,t8⟩:=exists_rat_btwn (show pT<pT+(oO-pT)/4 by linarith)
 obtain ⟨v,wM,hv2⟩:=exists_rat_btwn (show oO-(oO-pT)/4<oO by linarith)
 refine ⟨u,v,by linarith,by exact_mod_cast (show (u:ℝ)<v by linarith),by linarith,
  by linarith,θ,nh,?_⟩
 have ht2:Te (fun n=>(j₁ (θ n):ℝ)/N (θ n)-1/N (θ n)) AB (𝓝 (oO-0)):=
  qz.sub hinv
 rw [sub_zero] at ht2
 filter_upwards [uj,oI.eventually (gt_mem_nhds hu1),ht2.eventually (lt_mem_nhds hv2)]
  with n ⟨_,sF⟩ h1 h2
 have o8:(0:ℝ)<N (θ n):=by exact_mod_cast sF
 constructor
 ·rw [div_lt_iff₀ o8] at h1
  have:(j₀ (θ n):ℝ)≤⌈(u:ℝ)*N (θ n)⌉₊:=h1.le.trans (Nat.le_ceil _)
  exact_mod_cast this
 ·rw [← sub_div,lt_div_iff₀ o8] at h2
  have vk:=Nat.ceil_lt_add_one
   (mul_nonneg (by linarith:(0:ℝ)≤v) o8.le:(0:ℝ)≤(v:ℝ)*N (θ n))
  have:(⌈(v:ℝ)*N (θ n)⌉₊:ℝ)≤j₁ (θ n):=by linarith
  exact_mod_cast this
end bu
end aW
end
section
open Set
namespace aW
open scoped Classical Pointwise
namespace a7
def js (f:Pt→ℝ):Prop:=
 ∀ (z w:Pt) (a b:ℝ),a+b=1→f (a•z+b•w)=a*f z+b*f w
lemma fu (x:Pt →ᵃ[ℝ] ℝ):js (fun z=>x z):=by
 intro z w a b hab
 have:=Convex.combo_affine_apply (f:=x) (x:=z) (y:=w) hab
 simpa [CF] using this
lemma jn (c:ℝ):js (fun _=>c):=by
 intro z w a b hab
 simp only
 rw [← add_mul,hab,one_mul]
structure cG (Q:Fi Pt) (X Y:Pt→ℝ):Prop where
 pos:∀ p∈Q,0<X p
 inj:Set.InjOn X Q
 interp:∀ a∈Q,∀ r∈Q,∀ b∈Q,Sbtw ℝ a r b→∃ t:ℝ,0≤t∧t≤1∧
  X r=(1-t)*X a+t*X b∧Y r=(1-t)*Y a+t*Y b
 b9:∀ I₁ pc:Set ℝ,Convex ℝ I₁→ Convex ℝ pc→
  ∃ D:Set Pt,Convex ℝ D∧∀ p∈Q,(X p∈I₁∧Y p∈pc↔p∈D)
lemma fc {α l:Pt→ℝ} (nV:js α) (hl:js l) {z w:Pt} (hz:0<l z)
  (hw:0<l w) {a b:ℝ} (ha:0≤a) (hb:0≤b) (hab:a+b=1):
  0<l (a•z+b•w)∧
  α (a•z+b•w)/l (a•z+b•w)=
   (a*l z/(a*l z+b*l w))*(α z/l z)+
      (b*l w/(a*l z+b*l w))*(α w/l w):=by
 have hD:0<a*l z+b*l w:=by
  rcases ha.lt_or_eq with ou | ou
  ·have:=mul_pos ou hz
   have:=mul_nonneg hb hw.le
   linarith
  ·subst ou
   have pY:b=1:=by linarith
   subst pY
   simpa using hw
 rw [nV z w a b hab,hl z w a b hab]
 refine ⟨hD,?_⟩
 field_simp
lemma jr {Q:Fi Pt} {α β l:Pt→ℝ} (nV:js α) (nF:js β)
  (hl:js l) (hlQ:∀ p∈Q,0<l p) {X Y:Pt→ℝ} (hX:∀ p∈Q,X p=α p/l p)
  (hY:∀ p∈Q,Y p=β p/l p) (mA:∀ p∈Q,0<X p) (hinj:Set.InjOn X Q):
  cG Q X Y where
 pos:=mA
 inj:=hinj
 interp a ha r hr b hb h:=by
  obtain ⟨t,⟨os,sa⟩,BY⟩:=h.wbtw
  rw [AffineMap.lineMap_apply_module] at BY
  have hla:=hlQ a ha
  have hlb:=hlQ b hb
  obtain ⟨hlr,hXr⟩:=fc nV hl hla hlb (by linarith:(0:ℝ)≤1-t) os
   (by ring)
  obtain ⟨-,hYr⟩:=fc nF hl hla hlb (by linarith:(0:ℝ)≤1-t) os
   (by ring)
  set D:=(1-t)*l a+t*l b with hD
  have s8:0<D:=by
   rw [hD,← hl a b (1-t) t (by ring)]; exact hlr
  refine ⟨t*l b/D,by positivity,?_,?_,?_⟩
  ·rw [div_le_one s8]; nlinarith
  ·rw [hX r hr,hX a ha,hX b hb,← BY,hXr]
   have:(1-t)*l a/D=1-t*l b/D:=by
    field_simp; ring
   rw [this]
  ·rw [hY r hr,hY a ha,hY b hb,← BY,hYr]
   have:(1-t)*l a/D=1-t*l b/D:=by
    field_simp; ring
   rw [this]
 b9 I₁ pc h₁ h₂:=by
  refine ⟨{p | 0<l p∧α p/l p∈I₁∧β p/l p∈pc},?_,?_⟩
  ·intro z hz w hw a b ha hb hab
   obtain ⟨hlz,vl,vv⟩:=hz
   obtain ⟨hlw,za,BS⟩:=hw
   obtain ⟨tB,hαc⟩:=fc nV hl hlz hlw ha hb hab
   obtain ⟨-,hβc⟩:=fc nF hl hlz hlw ha hb hab
   have hD:0<a*l z+b*l w:=by rw [← hl z w a b hab]; exact tB
   have tI:0≤a*l z/(a*l z+b*l w):=by positivity
   have yw:0≤b*l w/(a*l z+b*l w):=by positivity
   have zV:a*l z/(a*l z+b*l w)+b*l w/(a*l z+b*l w)=1:=by
    field_simp
   refine ⟨tB,?_,?_⟩
   ·rw [hαc]; exact h₁ vl za tI yw zV
   ·rw [hβc]; exact h₂ vv BS tI yw zV
  ·intro p hp
   simp only [Cy,hX p hp,hY p hp,hlQ p hp,true_and]
namespace cG
variable {Q:Fi Pt} {X Y:Pt→ℝ}
lemma bw (hc:cG Q X Y) {A:Fi Pt} (hA:ak Q A) {I₁ pc:Set ℝ}
  (h₁:Convex ℝ I₁) (h₂:Convex ℝ pc) (P:Pt→Prop) [DecidablePred P]
  (hP:∀ p∈Q,P p↔X p∈I₁∧Y p∈pc):ak Q (A.filter P):=by
 obtain ⟨D,hD,hDQ⟩:=hc.b9 I₁ pc h₁ h₂
 have h:=hA.br hD
 have:A.filter P=A.filter (·∈D):=by
  apply Finset.filter_congr
  intro p hp
  rw [hP p (hA.1 hp),hDQ p (hA.1 hp)]
 rw [this]
 exact h
lemma neg (hc:cG Q X Y):cG Q X (fun p=>-Y p) where
 pos:=hc.pos
 inj:=hc.inj
 interp a ha r hr b hb h:=by
  obtain ⟨t,h0,h1,hx,hy⟩:=hc.interp a ha r hr b hb h
  exact ⟨t,h0,h1,hx,by rw [hy]; ring⟩
 b9 I₁ pc h₁ h₂:=by
  obtain ⟨D,hD,hDQ⟩:=hc.b9 I₁ (-pc) h₁ h₂.neg
  refine ⟨D,hD,fun p hp=>?_⟩
  rw [← hDQ p hp,Set.mem_neg]
lemma btw (hc:cG Q X Y) {a r b:Pt} (ha:a∈Q) (hr:r∈Q) (hb:b∈Q)
  (h:Sbtw ℝ a r b) (hab:X b<X a):X b<X r∧X r<X a:=by
 obtain ⟨t,h0,h1,hx,-⟩:=hc.interp a ha r hr b hb h
 have w6:X r≠X a:=fun e=>h.ne_left (hc.inj hr ha e)
 have A4:X r≠X b:=fun e=>h.ne_right (hc.inj hr hb e)
 have e1:X r-X b=(1-t)*(X a-X b):=by rw [hx]; ring
 have e2:X a-X r=t*(X a-X b):=by rw [hx]; ring
 have i1:0≤(1-t)*(X a-X b):=mul_nonneg (by linarith) (by linarith)
 have i2:0≤t*(X a-X b):=mul_nonneg h0 (by linarith)
 constructor
 ·exact lt_of_le_of_ne (by linarith) (fun e=>A4 e.symm)
 ·exact lt_of_le_of_ne (by linarith) w6
lemma gm (hc:cG Q X Y) {a r b:Pt} (ha:a∈Q) (hr:r∈Q) (hb:b∈Q)
  (h:Sbtw ℝ a r b):|Y r-Y b| *X a≤X r*|Y a-Y b|:=by
 obtain ⟨t,h0,h1,hx,hy⟩:=hc.interp a ha r hr b hb h
 have e:Y r-Y b=(1-t)*(Y a-Y b):=by rw [hy]; ring
 rw [e,abs_mul,abs_of_nonneg (by linarith:(0:ℝ)≤1-t)]
 have hXb:=hc.pos b hb
 have:(1-t)*X a≤X r:=by rw [hx]; nlinarith
 calc (1-t)*|Y a-Y b| *X a=((1-t)*X a)*|Y a-Y b|:=by ring
  _≤X r*|Y a-Y b|:=CK this (Cz _)
end cG
noncomputable def cq (Q:Fi Pt) (a b:Pt):Fi Pt:=
 Q.filter (fun r=>r≠a∧r≠b∧r∈line[ℝ,a,b])
lemma bs {k:ℕ} {Q:Fi Pt} (hQ:ao k Q) {a b:Pt} (ha:a∈Q)
  (hb:b∈Q):(cq Q a b).card≤k-3:=by
 by_cases hab:a=b
 ·subst hab
  have:cq Q a a=∅:=by
   rw [cq,Finset.filter_eq_empty_iff]
   intro r _ hr
   have h3:=hr.2.2
   rw [Set.pair_eq_singleton] at h3
   simp at h3
   exact hr.1 h3
  rw [this]; simp
 ·exact fh hQ ha hb hab
lemma gV {a r b:Pt} (h:Sbtw ℝ a r b):
  a∈line[ℝ,r,b]∧b∈line[ℝ,a,r]∧r∈line[ℝ,a,b]:=by
 have mE:Collinear ℝ ({a,r,b}:Set Pt):=h.wbtw.collinear
 refine ⟨mE.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) h.ne_right,
  mE.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) h.left_ne,
  h.wbtw.mem_affineSpan⟩
lemma bS {Q:Fi Pt} {a r b:Pt} (ha:a∈Q) (h:Sbtw ℝ a r b):
  a∈cq Q r b:=
 rq.mpr ⟨ha,h.left_ne,h.left_ne_right,(gV h).1⟩
lemma cm {Q:Fi Pt} {a r b:Pt} (hb:b∈Q) (h:Sbtw ℝ a r b):
  b∈cq Q a r:=
 rq.mpr ⟨hb,h.left_ne_right.symm,h.ne_right.symm,(gV h).2.1⟩
lemma bR {k M:ℕ} {P:Fi Pt} (hP:dU k M P) (hM:1≤M) {W:Fi Pt}
  (hW:ak P W) {p:Pt} (hp:p∈P) (o2:p∉W):
  W.card≤M*((W.filter (fun q=>¬ ba P p q)).card+1):=by
 have h1:=fo hP hW hp o2
 have h2:=Nat.lt_mul_div_succ W.card (show 0<M by omega)
 calc W.card≤M*(W.card/M+1):=h2.le
  _≤_:=Nat.mul_le_mul_left _ (by omega)
lemma aB {α β:Type*} (A:Fi α) (B:Fi β) (R:α×β→Prop)
  [DecidablePred R]:
  ((A ×ˢ B).filter R).card=∑ b∈B,(A.filter (fun a=>R (a,b))).card:=by
 rw [Finset.card_filter,Finset.sum_product_right]
 refine Finset.sum_congr rfl (fun b _=>?_)
 rw [Finset.card_filter]
lemma iU {A B:Fi Pt} {S:Fi (Pt×Pt)}
  (hS:S⊆A ×ˢ B):S.card=∑ b∈B,(A.filter (fun a=>(a,b)∈S)).card:=by
 have:S=(A ×ˢ B).filter (·∈S):=by
  ext z; simp only [rq]; exact ⟨fun h=>⟨hS h,h⟩,fun h=>h.2⟩
 conv_lhs=>rw [this]
 rw [aB]
lemma ax {α β:Type*} [DecidableEq β] {S:Fi β} {T:Fi α}
  {F:α→Fi β} {K:ℕ} (hS:S⊆T.biUnion F) (hF:∀ t∈T,(F t).card≤K):
  S.card≤T.card*K:=
 (AP hS).trans (Finset.card_biUnion_le_card_mul T F K hF)
lemma eL {S:Fi Pt} {X:Pt→ℝ} (hX:Set.InjOn X S) {m:ℕ}
  (hm:m≤S.card):∃ t:ℝ,(S.filter (fun p=>X p≤t)).card=m:=by
 obtain ⟨S',hS'S,xW,vO⟩:=a5 hX hm
 rcases S'.eq_empty_or_nonempty with h | mC
 ·subst h
  rcases S.eq_empty_or_nonempty with hS | hS
  ·exact ⟨0,by simp [hS,← xW]⟩
  ·obtain ⟨p₀,q8,m5⟩:=S.exists_min_image X hS
   refine ⟨X p₀-1,?_⟩
   rw [← xW,Finset.card_empty,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
   intro p hp hle
   have:=m5 p hp
   linarith
 ·obtain ⟨nx,px,n8⟩:=S'.exists_max_image X mC
  refine ⟨X nx,?_⟩
  rw [← xW]
  congr 1
  ext p
  simp only [rq]
  constructor
  ·rintro ⟨hp,hle⟩
   by_contra tV
   have:=vO nx px p (Finset.mem_sdiff.mpr ⟨hp,tV⟩)
   linarith
  ·intro hp
   exact ⟨hS'S hp,n8 p hp⟩
lemma kG {A:Fi Pt} {X:Pt→ℝ} (hX:Set.InjOn X A) (t:ℝ) (r:ℕ):
  (A.filter (fun a=>t<X a∧
    (A.filter (fun a'=>t<X a'∧X a'<X a)).card<r)).card≤r:=by
 set T:=A.filter (fun a=>t<X a∧
   (A.filter (fun a'=>t<X a'∧X a'<X a)).card<r) with hT
 by_contra mF
 push Not at mF
 have mC:T.Nonempty:=by rw [← Finset.card_pos]; omega
 obtain ⟨nx,px,n8⟩:=T.exists_max_image X mC
 have tG:=rq.mp px
 have my:T.erase nx⊆A.filter (fun a'=>t<X a'∧X a'<X nx):=by
  intro a ha
  obtain ⟨mC,haT⟩:=Finset.mem_erase.mp ha
  have w9:=rq.mp haT
  exact rq.mpr ⟨w9.1,w9.2.1,
   lt_of_le_of_ne (n8 a haT) (fun e=>mC (hX w9.1 tG.1 e))⟩
 have:=AP my
 rw [Finset.card_erase_of_mem px] at this
 have:=tG.2.2
 omega
def i3 (X:Pt→ℝ) (u v:Pt):Prop:=X u<16*X v∧X v<16*X u
noncomputable def aC (Q:Fi Pt) (X:Pt→ℝ):Fi (Pt×Pt):=
 (Q ×ˢ Q).filter (fun z=>∃ r∈Q,Sbtw ℝ z.1 r z.2∧i3 X z.1 r)
lemma jM (Q:Fi Pt) (X:Pt→ℝ):aC Q X⊆Q ×ˢ Q:=
 CM _ _
lemma gR {P Q:Fi Pt} {X X':Pt→ℝ} (pN:Q⊆P)
  (ub:∀ u∈Q,∀ v∈Q,i3 X u v→i3 X' u v):aC Q X⊆aC P X':=by
 intro z hz
 simp only [aC,rq,CE] at hz ⊢
 obtain ⟨⟨h1,h2⟩,r,hr,hb,hcl'⟩:=hz
 exact ⟨⟨pN h1,pN h2⟩,r,pN hr,hb,ub _ h1 _ hr hcl'⟩
lemma gQ {k:ℕ} {Q:Fi Pt} (hQ:ao k Q) {X:Pt→ℝ}
  (mA:∀ p∈Q,0<X p) {W:ℕ}
  (hW:∀ d:ℝ,0<d→(Q.filter (fun p=>d≤X p∧X p≤16*d)).card≤W):
  (aC Q X).card≤Q.card*(2*W)*(k-3):=by
 set CP:=(Q ×ˢ Q).filter (fun z=>i3 X z.1 z.2) with hCP
 have hCPc:CP.card≤Q.card*(2*W):=by
  rw [hCP,aB,← CF,← Finset.sum_const]
  refine CL (fun b hb=>?_)
  have hXb:=mA b hb
  have my:Q.filter (fun a=>i3 X (a,b).1 (a,b).2)⊆
    Q.filter (fun p=>X b/16≤X p∧X p≤16*(X b/16))∪
     Q.filter (fun p=>X b≤X p∧X p≤16*X b):=by
   intro a ha
   obtain ⟨t7,h1,h2⟩:=rq.mp ha
   simp only [Finset.mem_union,rq]
   rcases le_total (X a) (X b) with h | h
   ·left; exact ⟨t7,by linarith,by linarith⟩
   ·right; exact ⟨t7,h,by linarith⟩
  calc _≤_:=AP my
   _≤_:=CO _ _
   _≤W+W:=add_le_add (hW _ (by positivity)) (hW _ hXb)
   _=2*W:=by ring
 have my:aC Q X⊆
   CP.biUnion (fun z=>(cq Q z.1 z.2).image (fun h=>(z.1,h))):=by
  intro z hz
  simp only [aC,rq,CE] at hz
  obtain ⟨⟨h1,h2⟩,r,hr,hb,ub⟩:=hz
  simp only [Finset.mem_biUnion,CD]
  refine ⟨(z.1,r),?_,z.2,cm h2 hb,rfl⟩
  simp only [hCP,rq,CE]
  exact ⟨⟨h1,hr⟩,ub⟩
 calc (aC Q X).card ≤ CP.card * (k - 3) :=
       ax my (fun z hz=>by
        have m6:=CE.mp (rq.mp hz).1
        exact (Finset.card_image_le).trans (bs hQ m6.1 m6.2))
  _≤Q.card*(2*W)*(k-3):=Nat.mul_le_mul_right _ hCPc
lemma ec (Q:Fi Pt) (X:Pt→ℝ):
  ∑ h∈Q,(Q.filter (fun i=>(i,h)∈aC Q X)).card=(aC Q X).card:=
 (iU (jM Q X)).symm
end a7
end aW
end
section
open Set
namespace aW
open scoped Classical
namespace a7
lemma mb {xj xm pS xa g u v w t:ℝ} (wN:0<xj) (hja:xj<pS) (haa:pS<xa)
  (os:0≤t) (sa:t≤1) (hxm:xm=(1-t)*pS+t*xj) (oj:12*xj≤xm)
  (hg:0<g) (hu1:g≤|u|) (t8:|u|≤3*g) (hv:|v| *xa≤xj*(3*g))
  (hw:w=(1-t)*u+t*v):
  g*xm≤2*|w| *pS∧|w| *pS≤4*g*xm:=by
 have h1t:(0:ℝ)≤1-t:=by linarith
 have nA:(1-t)*|u|-t*|v|≤|w|:=by
  have:=abs_sub_abs_le_abs_sub ((1-t)*u) (-(t*v))
  rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg h1t,abs_of_nonneg os] at this
  have e:(1-t)*u- -(t*v)=w:=by rw [hw]; ring
  rw [e] at this; exact this
 have hup:|w|≤(1-t)*|u|+t*|v|:=by
  rw [hw]
  calc |(1-t)*u+t*v|≤|(1-t)*u|+|t*v|:=abs_add_le _ _
   _=_:=by rw [abs_mul,abs_mul,abs_of_nonneg h1t,abs_of_nonneg os]
 have uG:0<pS:=by linarith
 have zs:0<xm:=by linarith
 have hv0:=Cz v
 have hv':|v| *pS≤|v| *xa:=AE haa.le hv0
 have uF:(1-t)*pS≤xm:=by rw [hxm]; nlinarith
 have vC:xm-xj≤(1-t)*pS:=by rw [hxm]; nlinarith
 have htv:t*|v| *pS≤|v| *pS:=by nlinarith [mul_nonneg hv0 uG.le]
 have h4:12*xj*g≤xm*g:=CK oj hg.le
 have h5:xj*(3*g)*4≤g*xm:=by nlinarith
 constructor
 ·have h1:((1-t)*|u|-t*|v|)*pS≤|w| *pS:=
   CK nA uG.le
  have h2:(1-t)*pS*g≤(1-t)*pS*|u|:=
   AE hu1 (mul_nonneg h1t uG.le)
  have h3:(xm-xj)*g≤(1-t)*pS*g:=CK vC hg.le
  have:0<xm*g:=mul_pos zs hg
  nlinarith
 ·have h1:|w| *pS≤((1-t)*|u|+t*|v|)*pS:=
   CK hup uG.le
  have h2:(1-t)*pS*|u|≤xm*(3*g):=
   mul_le_mul uF t8 (Cz u) zs.le
  nlinarith
lemma jN {K M:ℕ} (hK:1≤K) (hM:1≤M) {α:ℝ} (nV:0<α):
  ∃ δ>0,∃ ny:ℝ,∀ n s W:ℕ,ny≤n→α*n≤ s→(W:ℝ)≤δ*n→
   (∀ r:ℕ,∃ J:ℕ,s*s≤M*(s*(K*J)+n*r*K+s)∧
     J*r≤M*(J*W*K+n*W*K+J))→False:=by
 have hK':(1:ℝ)≤K:=by exact_mod_cast hK
 have yD:(1:ℝ)≤M:=by exact_mod_cast hM
 set c:ℝ:=(K:ℝ)*M with hc
 have tI:1≤c:=by nlinarith
 have hc0:0<c:=by linarith
 refine ⟨min (α ^ 2/(8*c ^ 2)) (α ^ 3/(32*c ^ 3)),by positivity,
  max (4*M/α) (8*c*(M+1)/α ^ 2),?_⟩
 intro n s W hn hs hW H
 have pX:4*M≤α*n:=by
  have:=(le_max_left _ _).trans hn
  rw [CA nV] at this; linarith
 have ph:8*c*(M+1)≤α ^ 2*n:=by
  have:=(le_max_right _ _).trans hn
  rw [CA (by positivity)] at this; linarith
 have uL:(0:ℝ)<n:=by
  have:(0:ℝ)<α*n:=by linarith
  exact pos_of_mul_pos_right this nV.le
 have pG:(W:ℝ)≤α ^ 2/(8*c ^ 2)*n:=
  hW.trans (CK (min_le_left _ _) uL.le)
 have hδ2:(W:ℝ)≤α ^ 3/(32*c ^ 3)*n:=
  hW.trans (CK (min_le_right _ _) uL.le)
 have hW1:8*c*(c*W)≤α ^ 2*n:=by
  have:=AE pG (by positivity:(0:ℝ)≤8*c ^ 2)
  rw [show 8*c ^ 2*(α ^ 2/(8*c ^ 2)*n)=α ^ 2*n by field_simp] at this
  nlinarith
 have hW2:32*c ^ 3*W≤α ^ 3*n:=by
  have:=AE hδ2 (by positivity:(0:ℝ)≤32*c ^ 3)
  rw [show 32*c ^ 3*(α ^ 3/(32*c ^ 3)*n)=α ^ 3*n by field_simp] at this
  linarith
 set r:=⌊α ^ 2*n/(2*c)⌋₊ with hr
 have hr1:(r:ℝ)*(2*c)≤α ^ 2*n:=by
  have:=Nat.floor_le (by positivity:(0:ℝ)≤α ^ 2*n/(2*c))
  rw [← hr,le_div_iff₀ (by positivity)] at this; exact this
 have hr2:α ^ 2*n<((r:ℝ)+1)*(2*c):=by
  have:=Nat.lt_floor_add_one (α ^ 2*n/(2*c))
  rw [← hr,div_lt_iff₀ (by positivity)] at this; exact this
 obtain ⟨J,h1,h2⟩:=H r
 have qC:(s:ℝ)*s≤M*(s*(K*J)+n*r*K+s):=by exact_mod_cast h1
 have vS:(J:ℝ)*r≤M*(J*W*K+n*W*K+J):=by exact_mod_cast h2
 have rl:(0:ℝ)<s:=by nlinarith
 have zN:(0:ℝ)≤J:=Cw J
 have hW0:(0:ℝ)≤W:=Cw W
 have q2:2*(c*r*n)≤(s:ℝ)*s:=by
  have:=CK hr1 uL.le
  have p5:(α*n)*(α*n)≤(s:ℝ)*s:=mul_self_le_mul_self (by positivity) hs
  nlinarith
 have rV:(s:ℝ)*s≤c*s*J+c*r*n+M*s:=by
  have:(M:ℝ)*(s*(K*J)+n*r*K+s)=c*s*J+c*r*n+M*s:=by
   rw [hc]; ring
  linarith
 have hi3:(s:ℝ)≤2*(c*J+M):=by
  have:(s:ℝ)*s≤ s*(2*(c*J+M)):=by linarith
  exact le_of_mul_le_mul_left this rl
 have hJ:α*n≤4*c*J:=by linarith
 have hii1:(J:ℝ)*r≤c*J*W+c*n*W+M*J:=by
  have:(M:ℝ)*(J*W*K+n*W*K+J)=c*J*W+c*n*W+M*J:=by
   rw [hc]; ring
  linarith
 have hii2:2*(J*α ^ 2*n)≤8*c ^ 2*n*W:=by
  have a1:=AE hr2.le zN
  have a2:=AE hW1 zN
  have a3:=AE ph zN
  have a4:=AE hii1 (by positivity:(0:ℝ)≤8*c)
  linarith
 have hii3:8*c*J*(α ^ 2*n)≤α ^ 3*n*n:=by
  have a1:=AE hii2 (by positivity:(0:ℝ)≤4*c)
  have a2:=CK hW2 uL.le
  linarith
 have hii4:8*c*J≤α*n:=by
  have mA:0<α ^ 2*n:=by positivity
  have:8*c*J*(α ^ 2*n)≤(α*n)*(α ^ 2*n):=by linarith
  exact le_of_mul_le_mul_right this mA
 have:0≤c*J:=mul_nonneg hc0.le zN
 have:0<α*n:=by positivity
 linarith
lemma fF {a b s M X Y:ℕ} (hsa:s≤a) (n6:s≤b)
  (h:b*a≤M*(b*X+Y+b)):s*s≤M*(s*X+Y+s):=by
 have h':(b:ℝ)*a≤M*(b*X+Y+b):=by exact_mod_cast h
 have hsa':(s:ℝ)≤a:=by exact_mod_cast hsa
 have oq:(s:ℝ)≤b:=by exact_mod_cast n6
 suffices (s:ℝ)*s≤M*(s*X+Y+s) by exact_mod_cast this
 have xJ:(0:ℝ)≤M:=Cw M
 have hX0:(0:ℝ)≤X:=Cw X
 have hY0:(0:ℝ)≤M*Y:=by positivity
 have rl:(0:ℝ)≤ s:=Cw s
 set c:ℝ:=M*X+M with hc
 have e1:(M:ℝ)*(b*X+Y+b)=b*c+M*Y:=by rw [hc]; ring
 have e2:(M:ℝ)*(s*X+Y+s)=s*c+M*Y:=by rw [hc]; ring
 rw [e1] at h'
 rw [e2]
 by_cases hsc:(s:ℝ)≤c
 ·nlinarith
 ·push Not at hsc
  have h3:(s:ℝ)*(s-c)≤b*(s-c):=CK oq (by linarith)
  have h4:(b:ℝ)*(s-c)≤b*(a-c):=
   AE (by linarith) (by linarith)
  nlinarith
lemma kO {Q:Fi Pt} {X Y:Pt→ℝ} (hc:cG Q X Y)
  {mP nE:Fi Pt} (h₁:ak Q mP) (h₂:ak Q nE):
  ∃ A B:Fi Pt,ak Q A∧ak Q B∧
   ((A⊆mP∧B⊆nE)∨(A⊆nE∧B⊆mP))∧(∀ a∈A,∀ b∈B,X b<X a)∧
   min (mP.card/2) (nE.card/2)≤A.card∧
   min (mP.card/2) (nE.card/2)≤B.card:=by
 obtain ⟨t,ht⟩:=eL (hc.inj.mono (Finset.coe_subset.mpr h₁.1))
  (Nat.div_le_self mP.card 2)
 have hL:∀ S:Fi Pt,ak Q S→ak Q (S.filter (fun p=>X p≤t)):=
  fun S hS=>hc.bw hS (convex_Iic t) convex_univ _ (fun p _=>by simp)
 have hU:∀ S:Fi Pt,ak Q S→ak Q (S.filter (fun p=>¬ X p≤t)):=
  fun S hS=>hc.bw hS (convex_Ioi t) convex_univ _ (fun p _=>by simp)
 have pd:∀ S S':Fi Pt,∀ a∈S.filter (fun p=>¬ X p≤t),
   ∀ b∈S'.filter (fun p=>X p≤t),X b<X a:=by
  intro S S' a ha b hb
  have h1:=(rq.mp ha).2
  have h2:=(rq.mp hb).2
  push Not at h1
  linarith
 have c₁:(mP.filter (fun p=>X p≤t)).card+(mP.filter (fun p=>¬ X p≤t)).card=
   mP.card:=Finset.card_filter_add_card_filter_not _
 have c₂:(nE.filter (fun p=>X p≤t)).card+(nE.filter (fun p=>¬ X p≤t)).card=
   nE.card:=Finset.card_filter_add_card_filter_not _
 by_cases hcase:(nE.filter (fun p=>X p≤t)).card≤(nE.filter (fun p=>¬ X p≤t)).card
 ·refine ⟨nE.filter (fun p=>¬ X p≤t),mP.filter (fun p=>X p≤t),hU nE h₂,hL mP h₁,
   Or.inr ⟨CM _ _,CM _ _⟩,pd _ _,?_,?_⟩<;>omega
 ·refine ⟨mP.filter (fun p=>¬ X p≤t),nE.filter (fun p=>X p≤t),hU mP h₁,hL nE h₂,
   Or.inl ⟨CM _ _,CM _ _⟩,pd _ _,?_,?_⟩<;>omega
lemma jz {k M:ℕ} (hM:1≤M) {Q:Fi Pt} (hQ:dU k M Q) {X Y:Pt→ℝ}
  (hc:cG Q X Y) {W:ℕ}
  (hW:∀ d:ℝ,0<d→(Q.filter (fun p=>d≤X p∧X p≤16*d)).card≤W)
  {A B:Fi Pt} (hA:ak Q A) (hB:ak Q B) {g:ℝ} (hg:0<g)
  (tZ:∀ a∈A,∀ b∈B,X b<X a∧g≤|Y a-Y b|∧|Y a-Y b|≤3*g)
  (r:ℕ):
  ∃ J:ℕ,B.card*A.card≤M*(B.card*((k-3)*J)+Q.card*r*(k-3)+B.card)∧
   J*r≤M*(J*W*(k-3)+Q.card*W*(k-3)+J):=by
 set K:=k-3 with hK
 have tE:A⊆Q:=hA.1
 have AY:B⊆Q:=hB.1
 set I:Pt→Pt→Fi Pt:=fun j a=>A.filter (fun a'=>X j<X a'∧X a'<X a)
  with hI
 rcases B.eq_empty_or_nonempty with hBe | hBne
 ·exact ⟨0,by simp [hBe],by simp⟩
 set gc:Pt→ℕ:=fun b=>
  (A.filter (fun a=>¬ ba Q b a∧∃ j∈Q,Sbtw ℝ a j b∧r≤(I j a).card)).card
  with pW
 obtain ⟨mH,nN,n8⟩:=B.exists_max_image gc hBne
 have sV:mH∈Q:=AY nN
 set Jb:=Q.filter (fun j=>∃ a∈A,Sbtw ℝ a j mH∧r≤(I j a).card) with hJb
 refine ⟨Jb.card,?_,?_⟩
 ·
  have oC:((A ×ˢ B).filter (fun z=>¬ ba Q z.2 z.1∧
    ¬ ∃ j∈Q,Sbtw ℝ z.1 j z.2∧r≤(I j z.1).card)).card≤Q.card*r*K:=by
   set T:=(A ×ˢ Q).filter (fun z=>X z.2<X z.1∧(I z.2 z.1).card<r) with hT
   have Cd:T.card≤Q.card*r:=by
    rw [hT,aB,← CF,← Finset.sum_const]
    refine CL (fun j _=>?_)
    exact kG (hc.inj.mono (Finset.coe_subset.mpr tE)) (X j) r
   have my:(A ×ˢ B).filter (fun z=>¬ ba Q z.2 z.1∧
     ¬ ∃ j∈Q,Sbtw ℝ z.1 j z.2∧r≤(I j z.1).card)⊆
     T.biUnion (fun z=>(cq Q z.1 z.2).image (fun b=>(z.1,b))):=by
    intro z hz
    obtain ⟨hzAB,oZ,hng⟩:=rq.mp hz
    obtain ⟨ha,hb⟩:=CE.mp hzAB
    have mF:=(tZ _ ha _ hb).1
    have mC:z.2≠z.1:=fun e=>by rw [e] at mF; exact lt_irrefl _ mF
    obtain ⟨j,hj,hbj⟩:=aD mC oZ
    have uB:Sbtw ℝ z.1 j z.2:=sbtw_comm.mp hbj
    have hjr:(I j z.1).card<r:=by
     by_contra h
     push Not at h
     exact hng ⟨j,hj,uB,h⟩
    have yN:=(hc.btw (tE ha) hj (AY hb) uB mF).1
    simp only [Finset.mem_biUnion,CD]
    refine ⟨(z.1,j),?_,z.2,cm (AY hb) uB,rfl⟩
    rw [hT,rq,CE]
    exact ⟨⟨ha,hj⟩,(hc.btw (tE ha) hj (AY hb) uB mF).2,hjr⟩
   calc _≤T.card*K:=ax my (fun z hz=>by
         have m6:=CE.mp (rq.mp hz).1
         exact Finset.card_image_le.trans (bs hQ.1 (tE m6.1) m6.2))
    _≤Q.card*r*K:=Nat.mul_le_mul_right _ Cd
  have hg₀:gc mH≤Jb.card*K:=by
   have my:A.filter (fun a=>¬ ba Q mH a∧∃ j∈Q,Sbtw ℝ a j mH∧r≤(I j a).card)
     ⊆Jb.biUnion (fun j=>cq Q j mH):=by
    intro a ha
    obtain ⟨tR,-,j,hj,n6,hr⟩:=rq.mp ha
    simp only [Finset.mem_biUnion]
    exact ⟨j,rq.mpr ⟨hj,a,tR,n6,hr⟩,bS (tE tR) n6⟩
   exact ax my (fun j hj=>bs hQ.1
    (rq.mp hj).1 sV)
  have tP:∀ b∈B,A.card≤M*(gc b+(A.filter (fun a=>¬ ba Q b a∧
    ¬ ∃ j∈Q,Sbtw ℝ a j b∧r≤(I j a).card)).card+1):=by
   intro b hb
   have hbA:b∉A:=fun h=>lt_irrefl _ (tZ b h b hb).1
   have h1:=bR hQ hM hA (AY hb) hbA
   refine h1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _))
   calc (A.filter (fun q => ¬ ba Q b q)).card≤ ((A.filter (fun a => ¬ ba Q b a ∧ ∃ j ∈ Q, Sbtw ℝ a j b ∧ r ≤ (I j a).card)) ∪
         (A.filter (fun a=>¬ ba Q b a∧
         ¬ ∃ j∈Q,Sbtw ℝ a j b∧r≤(I j a).card))).card:=by
         apply AP
         intro a ha
         obtain ⟨tR,oZ⟩:=rq.mp ha
         by_cases ru:∃ j∈Q,Sbtw ℝ a j b∧r≤(I j a).card
         ·exact Finset.mem_union_left _ (rq.mpr ⟨tR,oZ,ru⟩)
         ·exact Finset.mem_union_right _ (rq.mpr ⟨tR,oZ,ru⟩)
    _≤_:=CO _ _
  have hsum:=CL tP
  rw [Finset.sum_const,CF,← Finset.mul_sum,CQ,
   CQ,Finset.sum_const,CF,mul_one] at hsum
  have Bb:=oC
  rw [aB] at Bb
  have hgsum:∑ b∈B,gc b≤B.card*(K*Jb.card):=by
   calc ∑ b∈B,gc b≤∑ _b∈B,gc mH:=CL (fun b hb=>n8 b hb)
    _=B.card*gc mH:=by rw [Finset.sum_const,CF]
    _≤B.card*(K*Jb.card):=Nat.mul_le_mul_left _ (by rw [mul_comm]; exact hg₀)
  calc B.card*A.card≤M*(∑ b∈B,gc b+∑ b∈B,(A.filter (fun a=>¬ ba Q b a∧
        ¬ ∃ j∈Q,Sbtw ℝ a j b∧r≤(I j a).card)).card+B.card):=hsum
   _≤M*(B.card*(K*Jb.card)+Q.card*r*K+B.card):=by
        gcongr
 ·
  set Tr:=(A ×ˢ Jb).filter (fun z=>¬ ba Q z.2 z.1∧
   ∃ a∈A,Sbtw ℝ a z.2 mH∧X z.2<X z.1∧X z.1<X a) with zU
  have nA:∀ j∈Jb,r≤M*((A.filter (fun a'=>¬ ba Q j a'∧
    ∃ a∈A,Sbtw ℝ a j mH∧X j<X a'∧X a'<X a)).card+1):=by
   intro j hj
   obtain ⟨nI,a,tR,n6,hr⟩:=rq.mp hj
   have hIi:ak Q (I j a):=
    hc.bw hA (convex_Ioo (X j) (X a)) convex_univ _
     (fun p _=>by simp [Set.mem_Ioo])
   have hjI:j∉I j a:=fun h=>lt_irrefl _ (rq.mp h).2.1
   have h1:=bR hQ hM hIi nI hjI
   refine hr.trans (h1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (AP ?_) _)))
   intro a' ou
   obtain ⟨ha'I,oZ⟩:=rq.mp ou
   obtain ⟨qL,qC,vS⟩:=rq.mp ha'I
   exact rq.mpr ⟨qL,oZ,a,tR,n6,qC,vS⟩
  have hTrc:Tr.card=∑ j∈Jb,(A.filter (fun a'=>¬ ba Q j a'∧
    ∃ a∈A,Sbtw ℝ a j mH∧X j<X a'∧X a'<X a)).card:=by
   rw [zU,aB]
  have uv:Jb.card*r≤M*(Tr.card+Jb.card):=by
   have:=CL nA
   rw [Finset.sum_const,CF,← Finset.mul_sum,CQ,
    Finset.sum_const,CF,mul_one,← hTrc] at this
   exact this
  set x2:=(Q ×ˢ Jb).filter (fun z=>X z.2<X z.1∧X z.1<12*X z.2) with vq
  set D:Pt→ℝ:=fun m=>g*X m/(2*|Y m-Y mH|) with hD
  set xR:=(A ×ˢ Q).filter (fun z=>Y z.2≠Y mH∧D z.2≤X z.1∧X z.1≤16*D z.2)
   with vr
  have hT₁c:x2.card≤Jb.card*W:=by
   rw [vq,aB,← CF,← Finset.sum_const]
   refine CL (fun j hj=>?_)
   have nI:=(rq.mp hj).1
   refine le_trans (AP ?_) (hW (X j) (hc.pos j nI))
   intro m hm
   obtain ⟨xU,h1,h2⟩:=rq.mp hm
   exact rq.mpr ⟨xU,h1.le,by linarith [hc.pos j nI]⟩
  have hT₂c:xR.card≤Q.card*W:=by
   rw [vr,aB,← CF,← Finset.sum_const]
   refine CL (fun m hm=>?_)
   by_cases xV:Y m=Y mH
   ·have:A.filter (fun a'=>Y (a',m).2≠Y mH∧D (a',m).2≤X (a',m).1∧
      X (a',m).1≤16*D (a',m).2)=∅:=by
     rw [Finset.filter_eq_empty_iff]
     intro a' _ h
     exact h.1 xV
    rw [this,Finset.card_empty]
    exact Nat.zero_le _
   ·have s8:0<D m:=by
     have:0< |Y m-Y mH|:=abs_pos.mpr (sub_ne_zero.mpr xV)
     have:=hc.pos m hm
     simp only [hD]
     positivity
    refine le_trans (AP ?_) (hW (D m) s8)
    intro a' ou
    obtain ⟨qL,-,h1,h2⟩:=rq.mp ou
    exact rq.mpr ⟨tE qL,h1,h2⟩
  have pJ:Tr⊆x2.biUnion (fun z=>(cq Q z.1 z.2).image (fun a'=>(a',z.2)))∪
    xR.biUnion (fun z=>(cq Q z.1 z.2).image (fun j=>(z.1,j))):=by
   intro z hz
   obtain ⟨hzAJ,oZ,a,tR,n6,uX,ha'a⟩:=rq.mp hz
   obtain ⟨qL,hjJ⟩:=CE.mp hzAJ
   have nI:z.2∈Q:=(rq.mp hjJ).1
   have uh:z.1∈Q:=tE qL
   have mC:z.2≠z.1:=fun e=>by rw [e] at uX; exact lt_irrefl _ uX
   obtain ⟨m,xU,hm⟩:=aD mC oZ
   have nW:Sbtw ℝ z.1 m z.2:=sbtw_comm.mp hm
   have hXm:=hc.btw uh xU nI nW uX
   by_cases oj:X m<12*X z.2
   ·refine Finset.mem_union_left _ ?_
    simp only [Finset.mem_biUnion,CD]
    refine ⟨(m,z.2),?_,z.1,bS uh nW,rfl⟩
    rw [vq,rq,CE]
    exact ⟨⟨xU,hjJ⟩,hXm.1,oj⟩
   ·push Not at oj
    refine Finset.mem_union_right _ ?_
    simp only [Finset.mem_biUnion,CD]
    refine ⟨(z.1,m),?_,z.2,cm nI nW,rfl⟩
    have hab:=tZ a tR mH nN
    have zM:=tZ z.1 qL mH nN
    have wd:=hc.gm (tE tR) nI sV n6
    obtain ⟨t,os,sa,BX,Bw⟩:=hc.interp z.1 uh m xU z.2 nI nW
    have hv:|Y z.2-Y mH| *X a≤X z.2*(3*g):=
     wd.trans (AE hab.2.2 (hc.pos _ nI).le)
    obtain ⟨k1,k2⟩:=mb (hc.pos _ nI) uX ha'a os sa BX oj hg zM.2.1
     zM.2.2 hv (w:=Y m-Y mH) (by rw [Bw]; ring)
    have hXm0:=hc.pos m xU
    have hXa'0:=hc.pos _ uh
    have t5:0< |Y m-Y mH|:=by
     by_contra h
     push Not at h
     have:|Y m-Y mH|=0:=le_antisymm h (Cz _)
     rw [this] at k1
     have:0<g*X m:=mul_pos hg hXm0
     linarith
    rw [vr,rq,CE]
    refine ⟨⟨qL,xU⟩,fun e=>by rw [e,sub_self,abs_zero] at t5; exact lt_irrefl _ t5,
     ?_,?_⟩
    ·show g*X m/(2*|Y m-Y mH|)≤X z.1
     rw [CA (by positivity)]
     linarith
    ·show X z.1≤16*(g*X m/(2*|Y m-Y mH|))
     rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
     nlinarith
  have hTrup:Tr.card≤Jb.card*W*K+Q.card*W*K:=by
   calc Tr.card≤_:=AP pJ
    _≤_:=CO _ _
    _≤x2.card*K+xR.card*K:=by
         gcongr
         ·exact ax subset_rfl (fun z hz=>by
           have m6:=CE.mp (rq.mp hz).1
           exact Finset.card_image_le.trans (bs hQ.1 m6.1
            (rq.mp m6.2).1))
         ·exact ax subset_rfl (fun z hz=>by
           have m6:=CE.mp (rq.mp hz).1
           exact Finset.card_image_le.trans (bs hQ.1 (tE m6.1) m6.2))
    _≤Jb.card*W*K+Q.card*W*K:=by gcongr
  calc Jb.card*r≤M*(Tr.card+Jb.card):=uv
   _≤M*(Jb.card*W*K+Q.card*W*K+Jb.card):=by gcongr
end a7
end aW
end
section
open Set
namespace aW
open scoped Classical
namespace a7
lemma jw {k M:ℕ} (hM:1≤M) {Q:Fi Pt} (hQ:dU k M Q) {X Y:Pt→ℝ}
  (hc:cG Q X Y) {q:Pt} (hq:q∈Q) (vX:Y q=0) (yo:∀ i∈Q,X q≤X i)
  {d:ℝ} (hd:0<d):
  (Q.filter (fun i=>d≤Y i∧Y i≤2*d)).card≤
    M*((Q.filter (fun i=>|Y i|≤d/8)).card*(k-3)+
     (Q.filter (fun i=>(i,q)∈aC Q X)).card+1):=by
 set S:=Q.filter (fun i=>d≤Y i∧Y i≤2*d) with hS
 set T:=Q.filter (fun i=>|Y i|≤d/8) with hT
 set E:=Q.filter (fun i=>(i,q)∈aC Q X) with hE
 have hSi:ak Q S:=
  hc.bw (aQ Q) convex_univ (convex_Icc d (2*d)) _
   (fun p _=>by simp [Set.mem_Icc])
 have vW:q∉S:=by
  intro h
  have:=(rq.mp h).2.1
  rw [vX] at this
  linarith
 have h1:=bR hQ hM hSi hq vW
 have p9:S.filter (fun i=>¬ ba Q q i∧(i,q)∉aC Q X)⊆
   T.biUnion (fun j=>cq Q j q):=by
  intro i hi
  obtain ⟨hiS,oZ,hnb⟩:=rq.mp hi
  obtain ⟨pj,hdi,rV⟩:=rq.mp hiS
  have mC:q≠i:=by
   intro e; rw [← e,vX] at hdi; linarith
  obtain ⟨j,nI,n6⟩:=aD mC oZ
  have oq:Sbtw ℝ i j q:=sbtw_comm.mp n6
  have hXqi:X q<X i:=lt_of_le_of_ne (yo i pj) (fun e=>mC (hc.inj hq pj e))
  have yc:¬ i3 X i j:=by
   intro ub
   apply hnb
   simp only [aC,rq,CE]
   exact ⟨⟨pj,hq⟩,j,nI,oq,ub⟩
  have yN:=hc.btw pj nI hq oq hXqi
  have hXi:=hc.pos i pj
  have xo:=hc.pos j nI
  have h16:16*X j≤X i:=by
   by_contra h
   push Not at h
   exact yc ⟨h,by linarith⟩
  have wd:=hc.gm pj nI hq oq
  rw [vX,sub_zero,sub_zero] at wd
  have hYi:|Y i|≤2*d:=by rw [abs_of_nonneg (by linarith)]; exact rV
  have hYj:|Y j|≤d/8:=by
   have a1:|Y j| *X i≤X j*(2*d):=
    wd.trans (AE hYi xo.le)
   have a2:X j*(2*d)*16≤X i*(2*d):=by nlinarith
   have a3:|Y j| *X i≤d/8*X i:=by linarith
   exact le_of_mul_le_mul_right a3 hXi
  simp only [Finset.mem_biUnion]
  exact ⟨j,rq.mpr ⟨nI,hYj⟩,bS pj oq⟩
 have nf:S.filter (fun i=>¬ ba Q q i)⊆
   S.filter (fun i=>¬ ba Q q i∧(i,q)∉aC Q X)∪E:=by
  intro i hi
  obtain ⟨hiS,oZ⟩:=rq.mp hi
  by_cases hb:(i,q)∈aC Q X
  ·exact Finset.mem_union_right _ (rq.mpr ⟨(rq.mp hiS).1,hb⟩)
  ·exact Finset.mem_union_left _ (rq.mpr ⟨hiS,oZ,hb⟩)
 have h2:(S.filter (fun i=>¬ ba Q q i)).card≤T.card*(k-3)+E.card:=by
  calc _≤_:=AP nf
   _≤_:=CO _ _
   _≤T.card*(k-3)+E.card:=by
    gcongr
    exact ax p9
        (fun j hj=>bs hQ.1 (rq.mp hj).1 hq)
 calc S.card≤M*((S.filter (fun i=>¬ ba Q q i)).card+1):=h1
  _≤_:=by gcongr
lemma jx {k M:ℕ} (hk:4≤k) (hM:1≤M) {β:ℝ} (nF:0<β):
  ∃ δ>0,∃ ny:ℝ,∀ (Q:Fi Pt) (X Y:Pt→ℝ) (q:Pt) (W e:ℕ),
   dU k M Q→cG Q X Y→
   (∀ d:ℝ,0<d→(Q.filter (fun p=>d≤X p∧X p≤16*d)).card≤W)→
   q∈Q→Y q=0→(∀ i∈Q,X q≤X i)→
   (Q.filter (fun i=>(i,q)∈aC Q X)).card≤e→
   ny≤Q.card→(W:ℝ)≤δ*Q.card→(e:ℝ)≤δ*Q.card→
   ∀ d:ℝ,0<d→((Q.filter (fun i=>d≤Y i∧Y i≤2*d)).card:ℝ)<β*Q.card:=by
 set K:=k-3 with zE
 have hK:1≤K:=by omega
 have hK':(1:ℝ)≤K:=by exact_mod_cast hK
 have yD:(1:ℝ)≤M:=by exact_mod_cast hM
 set α:ℝ:=β/(8*M*K) with nV
 have wB:0<α:=by positivity
 have si:β=α*(8*M*K):=by rw [nV]; field_simp
 obtain ⟨δs,hδs,Ns,hNs⟩:=jN hK hM wB
 refine ⟨min (β/(4*M)) δs,by positivity,max Ns (4*M*K/β),?_⟩
 intro Q X Y q W e hQ hc hW hq vX yo he hn yS hen d hd
 by_contra mR
 push Not at mR
 set n:=Q.card with vY
 set S:=Q.filter (fun i=>d≤Y i∧Y i≤2*d) with hS
 set T:=Q.filter (fun i=>|Y i|≤d/8) with hT
 have hmc:=jw hM hQ hc hq vX yo hd
 have hmc':(S.card:ℝ)≤M*(T.card*K+e+1):=by
  have:S.card≤M*(T.card*K+e+1):=hmc.trans (by gcongr)
  exact_mod_cast this
 have uL:(0:ℝ)≤n:=Cw n
 have hn4:4*M*K≤β*n:=by
  have:=(le_max_right _ _).trans hn
  rw [CA nF] at this; linarith
 have hMK:(M:ℝ)≤M*K:=by nlinarith
 have hen':M*(e:ℝ)≤β*n/4:=by
  have:=hen.trans (CK (min_le_left _ _) uL)
  calc M*(e:ℝ)≤M*(β/(4*M)*n):=AE this (by positivity)
   _=β*n/4:=by field_simp
 have Ag:4*α*n≤T.card:=by
  have h1:β*n≤2*(M*K*T.card):=by nlinarith
  have hMK0:(0:ℝ)<2*(M*K):=by positivity
  have:4*α*n*(2*(M*K))≤T.card*(2*(M*K)):=by
   rw [si] at h1; nlinarith
  exact le_of_mul_le_mul_right this hMK0
 have hSlow:4*α*n≤S.card:=by
  have:4*α≤β:=by rw [si]; nlinarith
  nlinarith
 have h2an:1≤2*α*n:=by
  have:1*(4*M*K)≤2*α*n*(4*M*K):=by
   rw [si] at hn4; nlinarith
  exact le_of_mul_le_mul_right this (by positivity)
 have hSi:ak Q S:=
  hc.bw (aQ Q) convex_univ (convex_Icc d (2*d)) _
   (fun p _=>by simp [Set.mem_Icc])
 have hTi:ak Q T:=
  hc.bw (aQ Q) convex_univ (convex_Icc (-(d/8)) (d/8)) _
   (fun p _=>by simp [Set.mem_Icc,abs_le])
 obtain ⟨A,B,hAi,hBi,my,tZ,pB,hBc⟩:=kO hc hTi hSi
 set s:=min (T.card/2) (S.card/2) with q7
 have hs:α*n≤ s:=by
  have yI:T.card≤2*(T.card/2)+1:=by omega
  have hS2:S.card≤2*(S.card/2)+1:=by omega
  have hT2':(T.card:ℝ)≤2*((T.card/2:ℕ):ℝ)+1:=by exact_mod_cast yI
  have hS2':(S.card:ℝ)≤2*((S.card/2:ℕ):ℝ)+1:=by exact_mod_cast hS2
  rw [q7,Nat.cast_min]
  exact le_min (by linarith) (by linarith)
 have wm:∀ a∈A,∀ b∈B,
   X b<X a∧7*d/8≤|Y a-Y b|∧|Y a-Y b|≤3*(7*d/8):=by
  intro a ha b hb
  refine ⟨tZ a ha b hb,?_⟩
  have key:∀ u v:ℝ,|u|≤d/8→d≤v→v≤2*d→
    7*d/8≤|u-v|∧|u-v|≤3*(7*d/8):=by
   intro u v hu wM hv2
   obtain ⟨hu1,t8⟩:=abs_le.mp hu
   constructor
   ·rw [abs_sub_comm]; exact le_abs.mpr (Or.inl (by linarith))
   ·exact abs_le.mpr ⟨by linarith,by linarith⟩
  rcases my with ⟨hAT,hBS⟩ | ⟨hAS,hBT⟩
  ·have ou:=(rq.mp (hAT ha)).2
   have v3:=(rq.mp (hBS hb)).2
   exact key _ _ ou v3.1 v3.2
  ·have ou:=(rq.mp (hAS ha)).2
   have v3:=(rq.mp (hBT hb)).2
   rw [abs_sub_comm]
   exact key _ _ v3 ou.1 ou.2
 apply hNs n s W ((le_max_left _ _).trans hn) hs
  (yS.trans (CK (min_le_right _ _) uL))
 intro r
 obtain ⟨J,h1,h2⟩:=
  jz hM hQ hc hW hAi hBi (by positivity:(0:ℝ)<7*d/8) wm r
 exact ⟨J,fF pB hBc h1,h2⟩
lemma km {k M:ℕ} (hM:1≤M) {Q:Fi Pt} (hQ:dU k M Q) {X Y:Pt→ℝ}
  (hc:cG Q X Y) {V:ℕ}
  (hV:∀ d:ℝ,0<d→(Q.filter (fun i=>d≤|Y i|∧|Y i|≤2*d)).card≤V)
  (hZ:(Q.filter (fun i=>Y i=0)).card≤V):
  ((Q ×ˢ Q).filter (fun z => X z.2 < X z.1 ∧ |Y z.1| ≤ 4 * |Y z.2|)).card ≤
    M*((aC Q X).card+Q.card*(V*(k-3)+1)):=by
 rw [aB,← ec]
 have tP:∀ h∈Q,(Q.filter (fun i=>X (i,h).2<X (i,h).1∧
   |Y (i,h).1|≤4*|Y (i,h).2|)).card≤
   M*((Q.filter (fun i=>(i,h)∈aC Q X)).card+(V*(k-3)+1)):=by
  intro h hh
  set Wh:=Q.filter (fun i=>X (i,h).2<X (i,h).1∧|Y (i,h).1|≤4*|Y (i,h).2|)
   with zK
  set E:=Q.filter (fun i=>(i,h)∈aC Q X) with hE
  have hWi:ak Q Wh:=
   hc.bw (aQ Q) (convex_Ioi (X h))
    (convex_Icc (-(4*|Y h|)) (4*|Y h|)) _ (fun p _=>by simp [Set.mem_Icc,abs_le])
  have hhW:h∉Wh:=fun hw=>lt_irrefl _ (rq.mp hw).2.1
  have h1:=bR hQ hM hWi hh hhW
  set Vh:=Q.filter (fun j=>11*|Y h|≤16*|Y j|∧16*|Y j|≤22*|Y h|) with hVh
  have hVhc:Vh.card≤V:=by
   by_cases hy:Y h=0
   ·refine le_trans (AP ?_) hZ
    intro j hj
    obtain ⟨nI,-,h2⟩:=rq.mp hj
    rw [hy,abs_zero] at h2
    exact rq.mpr
     ⟨nI,abs_eq_zero.mp (le_antisymm (by linarith) (Cz _))⟩
   ·have mA:0<11*|Y h|/16:=by have:=abs_pos.mpr hy; positivity
    refine le_trans (AP ?_) (hV _ mA)
    intro j hj
    obtain ⟨nI,h1,h2⟩:=rq.mp hj
    exact rq.mpr ⟨nI,by linarith,by linarith⟩
  have p9:Wh.filter (fun i=>¬ ba Q h i∧(i,h)∉aC Q X)⊆
    Vh.biUnion (fun j=>cq Q j h):=by
   intro i hi
   obtain ⟨hiW,oZ,hnb⟩:=rq.mp hi
   obtain ⟨pj,uu,hYi⟩:=rq.mp hiW
   simp only at uu hYi
   have mC:h≠i:=fun e=>by rw [e] at uu; exact lt_irrefl _ uu
   obtain ⟨j,nI,n6⟩:=aD mC oZ
   have oq:Sbtw ℝ i j h:=sbtw_comm.mp n6
   have yN:=hc.btw pj nI hh oq uu
   have yc:¬ i3 X i j:=by
    intro ub
    apply hnb
    simp only [aC,rq,CE]
    exact ⟨⟨pj,hh⟩,j,nI,oq,ub⟩
   have hXi:=hc.pos i pj
   have xo:=hc.pos j nI
   have h16:16*X j≤X i:=by
    by_contra hh'
    push Not at hh'
    exact yc ⟨hh',by linarith⟩
   have wd:=hc.gm pj nI hh oq
   have zn:|Y i-Y h|≤5*|Y h|:=by
    calc |Y i-Y h|≤|Y i|+|Y h|:=abs_sub _ _
     _≤5*|Y h|:=by linarith
   have hYh0:=Cz (Y h)
   have hjh:16*|Y j-Y h|≤5*|Y h|:=by
    have a1:|Y j-Y h| *X i≤X j*(5*|Y h|):=
     wd.trans (AE zn xo.le)
    have a2:16*(X j*(5*|Y h|))≤X i*(5*|Y h|):=by nlinarith
    have a3:(16*|Y j-Y h|)*X i≤(5*|Y h|)*X i:=by nlinarith
    exact le_of_mul_le_mul_right a3 hXi
   have pY:=abs_sub_abs_le_abs_sub (Y h) (Y j)
   have yA:=abs_sub_abs_le_abs_sub (Y j) (Y h)
   rw [abs_sub_comm (Y h) (Y j)] at pY
   simp only [Finset.mem_biUnion]
   exact ⟨j,rq.mpr ⟨nI,by linarith,by linarith⟩,
    bS pj oq⟩
  have nf:Wh.filter (fun i=>¬ ba Q h i)⊆
    Wh.filter (fun i=>¬ ba Q h i∧(i,h)∉aC Q X)∪E:=by
   intro i hi
   obtain ⟨hiW,oZ⟩:=rq.mp hi
   by_cases hb:(i,h)∈aC Q X
   ·exact Finset.mem_union_right _
     (rq.mpr ⟨(rq.mp hiW).1,hb⟩)
   ·exact Finset.mem_union_left _ (rq.mpr ⟨hiW,oZ,hb⟩)
  have h2:(Wh.filter (fun i=>¬ ba Q h i)).card≤E.card+V*(k-3):=by
   calc _≤_:=AP nf
    _≤_:=CO _ _
    _≤Vh.card*(k-3)+E.card:=by
     gcongr
     exact ax p9
         (fun j hj=>bs hQ.1 (rq.mp hj).1 hh)
    _≤V*(k-3)+E.card:=by gcongr
    _=E.card+V*(k-3):=by ring
  calc Wh.card≤M*((Wh.filter (fun q=>¬ ba Q h q)).card+1):=h1
   _≤M*((E.card+V*(k-3))+1):=Nat.mul_le_mul_left _ (Nat.add_le_add_right h2 1)
   _=M*(E.card+(V*(k-3)+1)):=by ring
 calc ∑ h∈Q,_≤∑ h∈Q,M*((Q.filter (fun i=>(i,h)∈aC Q X)).card+
       (V*(k-3)+1)):=CL tP
  _=M*(∑ h∈Q,(Q.filter (fun i=>(i,h)∈aC Q X)).card+
       Q.card*(V*(k-3)+1)):=by
   rw [← Finset.mul_sum,CQ,Finset.sum_const,CF]
lemma kt {k M:ℕ} (hk:4≤k) (hM:1≤M) {β:ℝ} (nF:0<β):
  ∃ δ>0,∃ ny:ℝ,∀ (Q:Fi Pt) (X Y:Pt→ℝ) (q:Pt) (W e:ℕ),
   dU k M Q→cG Q X Y→
   (∀ d:ℝ,0<d→(Q.filter (fun p=>d≤X p∧X p≤16*d)).card≤W)→
   q∈Q→Y q=0→(∀ i∈Q,X q≤X i)→
   (Q.filter (fun i=>(i,q)∈aC Q X)).card≤e→
   (Q.filter (fun i=>Y i=0)).card≤k→
   ny≤Q.card→(W:ℝ)≤δ*Q.card→(e:ℝ)≤δ*Q.card→
   (((Q ×ˢ Q).filter (fun z => X z.2 < X z.1 ∧ |Y z.1| ≤ 4 * |Y z.2|)).card : ℝ) ≤
     M*(Q.card*(2*W)*(k-3:ℕ)+
       Q.card*((2*β*Q.card+k)*(k-3:ℕ)+1)):=by
 obtain ⟨δ,mI,ny,H⟩:=jx hk hM nF
 refine ⟨δ,mI,ny,?_⟩
 intro Q X Y q W e hQ hc hW hq vX yo he hZ hn yS hen
 have BJ:=H Q X Y q W e hQ hc hW hq vX yo he hn yS hen
 have tw:=H Q X (fun p=>-Y p) q W e hQ hc.neg hW hq (by simp [vX]) yo he hn yS hen
 beta_reduce at tw
 set n:=Q.card with vY
 set V:=⌊2*β*n⌋₊+k with hV
 have hVb:∀ d:ℝ,0<d→(Q.filter (fun i=>d≤|Y i|∧|Y i|≤2*d)).card≤V:=by
  intro d hd
  have h1:=BJ d hd
  have h2:=tw d hd
  have my:Q.filter (fun i=>d≤|Y i|∧|Y i|≤2*d)⊆
    Q.filter (fun i=>d≤Y i∧Y i≤2*d)∪
     Q.filter (fun i=>d≤-Y i∧-Y i≤2*d):=by
   intro i hi
   obtain ⟨pj,h1,h2⟩:=rq.mp hi
   rcases le_total 0 (Y i) with hy | hy
   ·rw [abs_of_nonneg hy] at h1 h2
    exact Finset.mem_union_left _ (rq.mpr ⟨pj,h1,h2⟩)
   ·rw [abs_of_nonpos hy] at h1 h2
    exact Finset.mem_union_right _ (rq.mpr ⟨pj,h1,h2⟩)
  have hc':((Q.filter (fun i=>d≤|Y i|∧|Y i|≤2*d)).card:ℝ)≤2*β*n:=by
   have h3:=(AP my).trans (CO _ _)
   have h4:((Q.filter (fun i=>d≤|Y i|∧|Y i|≤2*d)).card:ℝ)≤
     (Q.filter (fun i=>d≤Y i∧Y i≤2*d)).card+
       (Q.filter (fun i=>d≤-Y i∧-Y i≤2*d)).card:=by exact_mod_cast h3
   linarith
  have:=Nat.le_floor hc'
  omega
 have hZV:(Q.filter (fun i=>Y i=0)).card≤V:=by omega
 have hF:=km hM hQ hc hVb hZV
 have hbp:=gQ hQ.1 hc.pos hW
 have hF':(((Q ×ˢ Q).filter (fun z=>X z.2<X z.1∧|Y z.1|≤4*|Y z.2|)).card:ℝ)≤
   M*(n*(2*W)*(k-3:ℕ)+n*(V*(k-3:ℕ)+1)):=by
  exact_mod_cast hF.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hbp _))
 have hVr:(V:ℝ)≤2*β*n+k:=by
  rw [hV]
  push_cast
  have:=Nat.floor_le (by positivity:(0:ℝ)≤2*β*n)
  linarith
 calc _≤_:=hF'
  _≤_:=by gcongr
end a7
end aW
end
section
namespace aW
open scoped Classical
namespace a7
lemma g4 {x:Pt→ℝ} {u v:Pt} (hu:0<x u) (hv:0<x v)
  (h:i3 (fun z=>1/x z) u v):i3 x u v:=by
 obtain ⟨h1,h2⟩:=h
 simp only at h1 h2
 rw [mul_one_div,div_lt_div_iff₀ hu hv] at h1
 rw [mul_one_div,div_lt_div_iff₀ hv hu] at h2
 exact ⟨by linarith,by linarith⟩
lemma l6 {P:Fi Pt} {x:Pt→ℝ} {w:ℕ}
  (hw:∀ d:ℝ,0<d→(P.filter (fun p=>d≤x p∧x p≤2*d)).card≤w):
  ∀ d:ℝ,0<d→(P.filter (fun p=>d≤x p∧x p≤16*d)).card≤4*w:=by
 intro d hd
 have my:P.filter (fun p=>d≤x p∧x p≤16*d)⊆
   ((P.filter (fun p => d ≤ x p ∧ x p ≤ 2 * d) ∪
     P.filter (fun p=>2*d≤x p∧x p≤2*(2*d)))∪
   (P.filter (fun p=>4*d≤x p∧x p≤2*(4*d))∪
     P.filter (fun p=>8*d≤x p∧x p≤2*(8*d)))):=by
  intro p hp
  obtain ⟨nb,h1,h2⟩:=rq.mp hp
  simp only [Finset.mem_union,rq]
  by_cases a:x p≤2*d
  ·exact Or.inl (Or.inl ⟨nb,h1,a⟩)
  by_cases b:x p≤4*d
  ·exact Or.inl (Or.inr ⟨nb,by linarith,by linarith⟩)
  by_cases c:x p≤8*d
  ·exact Or.inr (Or.inl ⟨nb,by linarith,by linarith⟩)
  ·exact Or.inr (Or.inr ⟨nb,by linarith,by linarith⟩)
 calc _≤_:=AP my
  _≤_:=CO _ _
  _ ≤ (w + w) + (w + w) := by
       gcongr
       ·exact (CO _ _).trans
         (add_le_add (hw d hd) (hw (2*d) (by positivity)))
       ·exact (CO _ _).trans
         (add_le_add (hw (4*d) (by positivity)) (hw (8*d) (by positivity)))
  _=4*w:=by ring
set_option maxHeartbeats 1600000 in
lemma gM {k M:ℕ} (hk:4≤k) (hM:1≤M):
  ∃ δ>0,∃ ny:ℝ,∀ P:Fi Pt,dU k M P→∀ x:Pt →ᵃ[ℝ] ℝ,
   (∀ p∈P,0<x p)→Set.InjOn x P→ny≤P.card→
   ∃ d:ℝ,0<d∧δ*P.card≤((P.filter (fun p=>d≤x p∧x p≤2*d)).card:ℝ):=by
 set K:=k-3 with zE
 have hK:1≤K:=by omega
 have hK':(1:ℝ)≤K:=by exact_mod_cast hK
 have yD:(1:ℝ)≤M:=by exact_mod_cast hM
 have hk':(0:ℝ)≤k:=Cw k
 set β:ℝ:=1/(64*K ^ 2*M ^ 2) with nF
 have pV:0<β:=by positivity
 obtain ⟨wW,hδF,NF,HF⟩:=kt hk hM pV
 set tF:ℝ:=2*K*M ^ 2*(k*K+1)+M with Bn
 have hC₁0:0≤tF:=by positivity
 set δ₀:ℝ:=min (wW/(128*K)) (1/(512*K ^ 2*M ^ 2)) with sQ
 have q6:0<δ₀:=by positivity
 have uo:δ₀*(128*K)≤wW:=by
  have:=min_le_left (wW/(128*K)) (1/(512*K ^ 2*M ^ 2))
  rw [← sQ,le_div_iff₀ (by positivity)] at this
  exact this
 have hδ₀2:δ₀*(512*K ^ 2*M ^ 2)≤1:=by
  have:=min_le_right (wW/(128*K)) (1/(512*K ^ 2*M ^ 2))
  rw [← sQ,le_div_iff₀ (by positivity)] at this
  exact this
 refine ⟨δ₀,q6,max (max (2*NF) (2*(8*tF+3))) 8,?_⟩
 intro P hP x mA hinj hn
 by_contra mR
 push Not at mR
 set n:=P.card with vY
 have hn8:(8:ℝ)≤n:=(le_max_right _ _).trans hn
 have hnF:2*NF≤n:=((le_max_left _ _).trans (le_max_left _ _)).trans hn
 have hnC:2*(8*tF+3)≤n:=((le_max_right _ _).trans (le_max_left _ _)).trans hn
 have hn8':8≤n:=by exact_mod_cast hn8
 set w₀:=⌊δ₀*n⌋₊ with hw₀
 have hw:∀ d:ℝ,0<d→(P.filter (fun p=>d≤x p∧x p≤2*d)).card≤w₀:=
  fun d hd=>Nat.le_floor (mR d hd).le
 have hw₀r:(w₀:ℝ)≤δ₀*n:=Nat.floor_le (by positivity)
 set W:=4*w₀ with nm
 have yg:∀ d:ℝ,0<d→(P.filter (fun p=>d≤x p∧x p≤16*d)).card≤W:=
  l6 hw
 set E:Pt→ℕ:=fun h=>(P.filter (fun i=>(i,h)∈aC P x)).card with hE
 have hbp:=gQ hP.1 mA yg
 have vc:∑ h∈P,E h=(aC P x).card:=ec P x
 set m:=n/4 with hm
 obtain ⟨Lo,x5,y5,hLo⟩:=a5 hinj (show m≤P.card by omega)
 have Bm:Set.InjOn (fun p=>-x p) ((P \ Lo:Fi Pt):Set Pt):=by
  intro a ha b hb hab
  exact hinj (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1 (neg_inj.mp hab)
 obtain ⟨Hi,BA,BG,hHi⟩:=a5 Bm
  (show m≤(P \ Lo).card by rw [Finset.card_sdiff_of_subset x5]; omega)
 have yY:Lo.Nonempty:=by rw [← Finset.card_pos]; omega
 have z7:Hi.Nonempty:=by rw [← Finset.card_pos]; omega
 obtain ⟨q,xw,Cg⟩:=Lo.exists_min_image E yY
 obtain ⟨p,zJ,yR⟩:=Hi.exists_min_image E z7
 have hEq:m*E q≤n*(2*W)*K:=by
  calc m*E q=∑ _h∈Lo,E q:=by rw [Finset.sum_const,CF,y5]
   _≤∑ h∈Lo,E h:=CL Cg
   _≤∑ h∈P,E h:=Finset.sum_le_sum_of_subset x5
   _=_:=vc
   _≤_:=hbp
 have hEp:m*E p≤n*(2*W)*K:=by
  calc m*E p=∑ _h∈Hi,E p:=by rw [Finset.sum_const,CF,BG]
   _≤∑ h∈Hi,E h:=CL yR
   _≤∑ h∈P,E h:=
        Finset.sum_le_sum_of_subset (BA.trans Finset.sdiff_subset)
   _=_:=vc
   _≤_:=hbp
 have hqP:q∈P:=x5 xw
 have Au:p∈P \ Lo:=BA zJ
 have nb:p∈P:=(Finset.mem_sdiff.mp Au).1
 have hqp:x q<x p:=hLo q xw p Au
 set Q:=P.filter (fun z=>x q≤x z∧x z≤x p) with oJ
 have pN:Q⊆P:=CM _ _
 have ps:ak P Q:=by
  refine ⟨pN,x ⁻¹' Set.Icc (x q) (x p),(convex_Icc _ _).affine_preimage x,?_⟩
  ext z
  simp [oJ,Set.mem_Icc]
 have rg:dU k M Q:=hP.b9 ps
 have hqQ:q∈Q:=rq.mpr ⟨hqP,le_rfl,hqp.le⟩
 have hpQ:p∈Q:=rq.mpr ⟨nb,hqp.le,le_rfl⟩
 have mL:n≤Q.card+2*m:=by
  have my:P⊆Q∪Lo∪Hi:=by
   intro z hz
   by_cases ys:z∈Lo
   ·exact Finset.mem_union_left _ (Finset.mem_union_right _ ys)
   by_cases hzH:z∈Hi
   ·exact Finset.mem_union_right _ hzH
   have AV:z∈P \ Lo:=Finset.mem_sdiff.mpr ⟨hz,ys⟩
   have h1:=hLo q xw z AV
   have h2:=hHi p zJ z (Finset.mem_sdiff.mpr ⟨AV,hzH⟩)
   exact Finset.mem_union_left _
    (Finset.mem_union_left _ (rq.mpr ⟨hz,h1.le,by linarith⟩))
  have:=(AP my).trans ((CO _ _).trans
   (Nat.add_le_add_right (CO _ _) _))
  rw [y5,BG] at this
  omega
 set N:=Q.card with Bv
 have hnN:n≤2*N:=by omega
 set yt:Pt→ℝ:=fun z=>(z.2-q.2)*(p.1-q.1)-(p.2-q.2)*(z.1-q.1) with Bw
 have vy:js yt:=by
  intro z w a b hab
  simp only [Bw,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,CF]
  have hb:b=1-a:=by linarith
  subst hb
  ring
 have hyq:yt q=0:=by simp [Bw]
 have hyp:yt p=0:=by simp only [Bw]; ring
 have hpq:p≠q:=fun e=>by rw [e] at hqp; exact lt_irrefl _ hqp
 have hZ:(Q.filter (fun i=>yt i=0)).card≤k:=by
  have mE:Collinear ℝ ((Q.filter (fun i=>yt i=0):Fi Pt):Set Pt):=by
   apply aK (p:=q) (q:=p)
   intro z hz
   exact en hpq (rq.mp hz).2
  exact (dv rg.1 (CM _ _) mE).le
 have sv:∀ z∈Q,0<x z:=fun z hz=>mA z (pN hz)
 have hcx:cG Q x yt:=
  jr (α:=fun z=>x z) (β:=yt) (l:=fun _=>1) (fu x) vy
   (jn 1) (fun _ _=>one_pos) (fun z _=>by simp) (fun z _=>by simp)
   sv (hinj.mono (Finset.coe_subset.mpr pN))
 have hcJ:cG Q (fun z=>1/x z) (fun z=>yt z/x z):=
  jr (α:=fun _=>1) (β:=yt) (l:=fun z=>x z) (jn 1) vy
   (fu x) sv (fun _ _=>rfl) (fun _ _=>rfl)
   (fun z hz=>by have:=sv z hz; positivity)
   (fun a ha b hb hab=>hinj (pN ha) (pN hb) (by simpa using hab))
 have hWx:∀ d:ℝ,0<d→(Q.filter (fun z=>d≤x z∧x z≤16*d)).card≤W:=
  fun d hd=>(AP (Finset.filter_subset_filter _ pN)).trans (yg d hd)
 have hWJ:∀ d:ℝ,0<d→
   (Q.filter (fun z=>d≤1/x z∧1/x z≤16*d)).card≤W:=by
  intro d hd
  refine le_trans (AP ?_) (yg (1/(16*d)) (by positivity))
  intro z hz
  obtain ⟨hzQ,h1,h2⟩:=rq.mp hz
  have ze:=sv z hzQ
  refine rq.mpr ⟨pN hzQ,?_,?_⟩
  ·rw [CA (by positivity)]
   rw [CA ze] at h2
   linarith
  ·rw [le_div_iff₀ ze] at h1
   have e:16*(1/(16*d))=1/d:=by field_simp
   rw [e,le_div_iff₀ hd]
   linarith
 have hEqQ:(Q.filter (fun i=>(i,q)∈aC Q x)).card≤E q:=by
  apply AP
  intro i hi
  obtain ⟨pj,hb⟩:=rq.mp hi
  exact rq.mpr ⟨pN pj,gR pN (fun _ _ _ _ h=>h) hb⟩
 have hEpQ:(Q.filter (fun i=>(i,p)∈aC Q (fun z=>1/x z))).card≤E p:=by
  apply AP
  intro i hi
  obtain ⟨pj,hb⟩:=rq.mp hi
  exact rq.mpr ⟨pN pj,gR pN
   (fun u hu v hv h=>g4 (sv u hu) (sv v hv) h) hb⟩
 have hZJ:(Q.filter (fun i=>yt i/x i=0)).card≤k:=by
  have:Q.filter (fun i=>yt i/x i=0)=Q.filter (fun i=>yt i=0):=
   Finset.filter_congr (fun i hi=>by
    rw [div_eq_zero_iff]
    exact ⟨fun h=>h.resolve_right (sv i hi).ne',fun h=>Or.inl h⟩)
  rw [this]
  exact hZ
 have o8:(n:ℝ)≤2*N:=by exact_mod_cast hnN
 have vZ:(0:ℝ)≤N:=Cw N
 have hWr:(W:ℝ)≤8*δ₀*N:=by
  rw [nm]
  push_cast
  nlinarith
 have hmr:(n:ℝ)≤8*m:=by
  have:n≤8*m:=by omega
  exact_mod_cast this
 have tM:(0:ℝ)< m:=by
  have:0< m:=by omega
  exact_mod_cast this
 have hW0:(0:ℝ)≤W:=Cw W
 have rh:∀ e:ℕ,m*e≤n*(2*W)*K→(e:ℝ)≤wW*N:=by
  intro e he
  have h1:(m:ℝ)*e≤n*(2*W)*K:=by exact_mod_cast he
  have h2:(n:ℝ)*(2*W)*K≤8*m*(2*W)*K:=by gcongr
  have h3:(m:ℝ)*e≤ m*(16*W*K):=by linarith
  have h4:(e:ℝ)≤16*W*K:=le_of_mul_le_mul_left h3 tM
  have h5:16*(W:ℝ)*K≤16*(8*δ₀*N)*K:=by gcongr
  have h6:16*(8*δ₀*N)*K=δ₀*(128*K)*N:=by ring
  have h7:δ₀*(128*K)*N≤wW*N:=CK uo vZ
  linarith
 have AZ:(W:ℝ)≤wW*N:=by
  have:8*δ₀*N≤δ₀*(128*K)*N:=by
   have:=AE hK' q6.le
   nlinarith
  nlinarith
 have hNF:NF≤N:=by linarith
 have hF:=HF Q x yt q W (E q) rg hcx hWx hqQ hyq
  (fun i hi=>(rq.mp hi).2.1) hEqQ hZ hNF AZ (rh _ hEq)
 have hR:=HF Q (fun z=>1/x z) (fun z=>yt z/x z) p W (E p) rg hcJ hWJ hpQ
  (by simp [hyp]) (fun i hi=>one_div_le_one_div_of_le (sv i hi)
    (rq.mp hi).2.2) hEpQ hZJ hNF AZ (rh _ hEp)
 beta_reduce at hR
 set F:=(Q ×ˢ Q).filter (fun z=>x z.2<x z.1∧|yt z.1|≤4*|yt z.2|) with Ah
 set R:=(Q ×ˢ Q).filter (fun z=>1/x z.2<1/x z.1∧
  |yt z.1/x z.1|≤4*|yt z.2/x z.2|) with qk
 set BP:=(Q ×ˢ Q).filter (fun z=>x z.2<x z.1∧¬ ba Q z.1 z.2) with hBPdef
 have pZ:BP.card≤F.card*K+R.card*K:=by
  have p9:BP⊆F.biUnion (fun z=>(cq Q z.1 z.2).image (fun a=>(a,z.2)))∪
    R.biUnion (fun z=>(cq Q z.2 z.1).image (fun b=>(z.2,b))):=by
   intro z hz
   obtain ⟨hzQQ,mF,oZ⟩:=rq.mp hz
   obtain ⟨t7,yu⟩:=CE.mp hzQQ
   have mC:z.1≠z.2:=fun e=>by rw [e] at mF; exact lt_irrefl _ mF
   obtain ⟨j,nI,n6⟩:=aD mC oZ
   have yN:=hcx.btw t7 nI yu n6 mF
   by_cases hFj:|yt j|≤4*|yt z.2|
   ·refine Finset.mem_union_left _ ?_
    simp only [Finset.mem_biUnion,CD]
    refine ⟨(j,z.2),?_,z.1,bS t7 n6,rfl⟩
    exact rq.mpr ⟨CE.mpr ⟨nI,yu⟩,yN.1,hFj⟩
   by_cases hRj:|yt j/x j|≤4*|yt z.1/x z.1|
   ·refine Finset.mem_union_right _ ?_
    simp only [Finset.mem_biUnion,CD]
    refine ⟨(j,z.1),?_,z.2,cm yu n6,rfl⟩
    exact rq.mpr ⟨CE.mpr ⟨nI,t7⟩,
     one_div_lt_one_div_of_lt (sv j nI) yN.2,hRj⟩
   exfalso
   push Not at hFj hRj
   have zi:=sv z.1 t7
   have wN:=sv j nI
   rw [abs_div,abs_div,abs_of_pos zi,abs_of_pos wN,mul_div_assoc',
    div_lt_div_iff₀ zi wN] at hRj
   have wd:=hcx.gm t7 nI yu n6
   have t1:|yt z.1-yt z.2|≤|yt z.1|+|yt z.2|:=abs_sub _ _
   have t2:|yt j|≤|yt j-yt z.2|+|yt z.2|:=by
    have:=abs_sub_abs_le_abs_sub (yt j) (yt z.2)
    linarith
   have hyb:=Cz (yt z.2)
   have e1:=CK t2 zi.le
   have e2:=AE t1 wN.le
   have e3:x j*|yt z.2|≤x z.1*|yt z.2|:=CK yN.2.le hyb
   have e4:=mul_lt_mul_of_pos_right hFj zi
   have e5:=mul_nonneg (Cz (yt j)) zi.le
   linarith
  calc BP.card≤_:=AP p9
   _≤_:=CO _ _
   _≤F.card*K+R.card*K:=by
    gcongr
    ·exact ax subset_rfl (fun z hz=>by
        have m6:=CE.mp (rq.mp hz).1
        exact Finset.card_image_le.trans (bs rg.1 m6.1 m6.2))
    ·exact ax subset_rfl (fun z hz=>by
        have m6:=CE.mp (rq.mp hz).1
        exact Finset.card_image_le.trans (bs rg.1 m6.2 m6.1))
 obtain ⟨t,ht⟩:=eL (X:=fun z=>x z)
  (hinj.mono (Finset.coe_subset.mpr pN)) (Nat.div_le_self N 2)
 set L:=Q.filter (fun z=>x z≤t) with hL
 set U:=Q.filter (fun z=>¬ x z≤t) with hU
 have hLU':L.card+U.card=N:=Finset.card_filter_add_card_filter_not _
 have hUi:ak Q U:=
  hcx.bw (aQ Q) (convex_Ioi t) convex_univ _ (fun z _=>by simp)
 have tP:∀ b∈L,U.card≤M*((U.filter (fun a=>¬ ba Q b a)).card+1):=by
  intro b hb
  have hbU:b∉U:=fun h=>(rq.mp h).2 (rq.mp hb).2
  exact bR rg hM hUi (rq.mp hb).1 hbU
 have hsum:=CL tP
 rw [Finset.sum_const,CF,← Finset.mul_sum,CQ,
  Finset.sum_const,CF,mul_one] at hsum
 have xh:∑ b∈L,(U.filter (fun a=>¬ ba Q b a)).card≤BP.card:=by
  calc ∑ b∈L,(U.filter (fun a=>¬ ba Q b a)).card= ((U ×ˢ L).filter (fun z => ¬ ba Q z.2 z.1)).card := by
        rw [aB]
   _≤BP.card:=by
        apply AP
        intro z hz
        obtain ⟨hzUL,oZ⟩:=rq.mp hz
        obtain ⟨haU,hbL⟩:=CE.mp hzUL
        obtain ⟨t7,o1⟩:=rq.mp haU
        obtain ⟨yu,wq⟩:=rq.mp hbL
        push Not at o1
        exact rq.mpr ⟨CE.mpr ⟨t7,yu⟩,by linarith,
         fun hs=>oZ hs.symm⟩
 have hLU:L.card*U.card≤M*(BP.card+L.card):=
  hsum.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right xh _))
 have hL2:2*L.card≤N:=by rw [hL,ht]; omega
 have hL3:N≤2*L.card+1:=by rw [hL,ht]; omega
 have hU2:N≤2*U.card:=by omega
 have hL2r:2*(L.card:ℝ)≤N:=by exact_mod_cast hL2
 have hL3r:(N:ℝ)≤2*L.card+1:=by exact_mod_cast hL3
 have hU2r:(N:ℝ)≤2*U.card:=by exact_mod_cast hU2
 have hLUr:(L.card:ℝ)*U.card≤M*(BP.card+L.card):=by exact_mod_cast hLU
 have hBPr:(BP.card:ℝ)≤F.card*K+R.card*K:=by exact_mod_cast pZ
 set A:ℝ:=N*(2*W)*K+N*((2*β*N+k)*K+1) with hA
 have hFr:(F.card:ℝ)≤M*A:=hF
 have hRr:(R.card:ℝ)≤M*A:=hR
 have s1:(BP.card:ℝ)≤2*M*A*K:=by
  have:((F.card:ℝ)+R.card)*K≤(2*M*A)*K:=
   CK (by linarith) (by positivity)
  linarith
 have s2:4*M ^ 2*K ^ 2*β=1/16:=by rw [nF]; field_simp; ring
 have s3:(4*M ^ 2*K ^ 2*W:ℝ)≤N/16:=by
  have a1:4*M ^ 2*K ^ 2*(W:ℝ)≤4*M ^ 2*K ^ 2*(8*δ₀*N):=
   AE hWr (by positivity)
  have a2:4*(M:ℝ) ^ 2*K ^ 2*(8*δ₀*N)=δ₀*(512*K ^ 2*M ^ 2)*N/16:=by
   ring
  have a3:δ₀*(512*K ^ 2*M ^ 2)*N/16≤1*N/16:=by gcongr
  linarith
 have s4:(M:ℝ)*BP.card≤N ^ 2/8+2*K*M ^ 2*(k*K+1)*N:=by
  have a1:(M:ℝ)*BP.card≤M*(2*M*A*K):=AE s1 (by positivity)
  have a2:(M:ℝ)*(2*M*A*K)=(4*M ^ 2*K ^ 2*W)*N+
    (4*M ^ 2*K ^ 2*β)*N ^ 2+2*K*M ^ 2*(k*K+1)*N:=by
   rw [hA]; ring
  have a3:(4*M ^ 2*K ^ 2*W:ℝ)*N≤N/16*N:=CK s3 vZ
  rw [s2] at a2
  nlinarith
 have s5:(L.card:ℝ)*U.card≤N ^ 2/8+tF*N:=by
  have a1:(M:ℝ)*L.card≤M*N:=AE (by linarith) (by positivity)
  have a2:(M:ℝ)*N≤M*N:=le_rfl
  rw [Bn]
  nlinarith
 have s6:((N:ℝ)-1)*N≤4*((L.card:ℝ)*U.card):=by
  have hL0:(0:ℝ)≤L.card:=Cw _
  nlinarith
 have hNbig:8*tF+3≤(N:ℝ):=by linarith
 nlinarith
end a7
open a7
lemma jk {k M:ℕ} (hk:4≤k) (hM:1≤M):
  ∃ c:ℝ,0<c∧∀ P:Fi Pt,dU k M P→∀ x:Pt →ᵃ[ℝ] ℝ,
   (∀ p∈P,0<x p)→Set.InjOn x P→
   ∃ d:ℝ,0<d∧c*P.card≤((P.filter (fun p=>d≤x p∧x p≤2*d)).card:ℝ):=by
 obtain ⟨δ,mI,ny,H⟩:=gM hk hM
 set N₁:ℝ:=max ny 1 with qc
 have qc:0<N₁:=lt_of_lt_of_le one_pos (le_max_right _ _)
 refine ⟨min δ (1/N₁),lt_min mI (by positivity),?_⟩
 intro P hP x mA hinj
 by_cases nJ:ny≤P.card
 ·obtain ⟨d,hd,hc⟩:=H P hP x mA hinj nJ
  exact ⟨d,hd,le_trans (CK (min_le_left _ _) (Cw _)) hc⟩
 push Not at nJ
 rcases P.eq_empty_or_nonempty with hPe | ⟨p₀,q8⟩
 ·exact ⟨1,one_pos,by simp [hPe]⟩
 refine ⟨x p₀,mA p₀ q8,?_⟩
 have h1:(1:ℝ)≤(P.filter (fun p=>x p₀≤x p∧x p≤2*x p₀)).card:=by
  have:1≤(P.filter (fun p=>x p₀≤x p∧x p≤2*x p₀)).card:=
   Finset.card_pos.mpr ⟨p₀,rq.mpr ⟨q8,le_rfl,by linarith [mA p₀ q8]⟩⟩
  exact_mod_cast this
 have h2:min δ (1/N₁)*P.card≤1/N₁*P.card:=
  CK (min_le_right _ _) (Cw _)
 have h3:1/N₁*P.card≤1:=by
  rw [one_div_mul_eq_div,div_le_one qc]
  exact (le_of_lt nJ).trans (le_max_left _ _)
 linarith
end aW
end
section
open Set
namespace aW
open scoped Classical
namespace dn
lemma kx (W:Fi Pt) (f:Pt→ℝ) {m:ℕ} (hm:m≤W.card):
  ∃ S⊆W,S.card=m∧∀ a∈S,∀ b∈W,b∉S→f a≤f b:=by
 induction m with
 | zero=>exact ⟨∅,Finset.empty_subset _,rfl,by simp⟩
 | succ m ih=>
  obtain ⟨S,oR,qA,hS⟩:=ih (by omega)
  have mC:(W \ S).Nonempty:=by
   rw [← Finset.card_pos,Finset.card_sdiff_of_subset oR]; omega
  obtain ⟨mH,nN,m5⟩:=(W \ S).exists_min_image f mC
  have qO:mH∉S:=(Finset.mem_sdiff.mp nN).2
  refine ⟨insert mH S,Finset.insert_subset (Finset.mem_sdiff.mp nN).1 oR,?_,?_⟩
  ·rw [Finset.card_insert_of_notMem qO,qA]
  ·intro a ha b yr xu
   have y7:b∉S:=fun h=>xu (Finset.mem_insert_of_mem h)
   rcases Finset.mem_insert.mp ha with rfl | ha
   ·exact m5 b (Finset.mem_sdiff.mpr ⟨yr,y7⟩)
   ·exact hS a ha b yr y7
lemma j5 (h:Pt →ᵃ[ℝ] ℝ) (q p:Pt) (θ:ℝ):
  h (AffineMap.lineMap q p θ)=h q+θ*(h p-h q):=by
 rw [AffineMap.apply_lineMap,AffineMap.lineMap_apply]
 simp only [vsub_eq_sub,CF,vadd_eq_add]
 ring
lemma ll (q p:Pt) (θ:ℝ):
  (AffineMap.lineMap q p θ:Pt).1=q.1+θ*(p.1-q.1):=by
 rw [AffineMap.lineMap_apply]
 simp only [vsub_eq_sub,vadd_eq_add,Prod.fst_add,Prod.smul_fst,Prod.fst_sub,CF]
 ring
lemma iO {p r q:Pt} (hs:Sbtw ℝ p r q):
  ∃ θ:ℝ,0<θ∧θ<1∧r=AffineMap.lineMap p q θ:=by
 obtain ⟨⟨θ,⟨h0,h1⟩,hr⟩,hrp,hrq⟩:=hs
 refine ⟨θ,lt_of_le_of_ne h0 ?_,lt_of_le_of_ne h1 ?_,hr.symm⟩
 ·rintro rfl; apply hrp; rw [← hr]; simp
 ·rintro rfl; apply hrq; rw [← hr]; simp
lemma dK {p r q:Pt} (hs:Sbtw ℝ p r q):q∈line[ℝ,p,r]:=
 hs.wbtw.collinear.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hs.left_ne
lemma ij {p r q:Pt} (hs:Sbtw ℝ p r q):p∈line[ℝ,q,r]:=
 dK hs.symm
lemma gS {k:ℕ} {P:Fi Pt} (hP:ao k P) {a b:Pt} (ha:a∈P)
  (hb:b∈P) (hab:a≠b) (X:Fi (Pt×Pt)) (g:Pt×Pt→Pt)
  (hX:∀ x∈X,g x∈P∧g x≠a∧g x≠b∧g x∈line[ℝ,a,b])
  (hinj:Set.InjOn g X):X.card≤k-3:=by
 refine le_trans ?_ (fh hP ha hb hab)
 refine Finset.card_le_card_of_injOn g (fun x hx=>?_) hinj
 obtain ⟨h1,h2,h3,h4⟩:=hX x hx
 simp only [Finset.coe_filter,Cy]
 exact ⟨h1,h2,h3,h4⟩
lemma gE {k M:ℕ} {P:Fi Pt} (hP:dU k M P) (h:Pt →ᵃ[ℝ] ℝ)
  {s t τ:ℝ} (yG:t<s) (p3:2*t≤τ*(s-t))
  (hx:∀ p∈P,p.1∈Icc (0:ℝ) 1)
  {T:Fi Pt} (yp:T⊆P)
  (q3:∀ p∈T,∀ r∈P,t<h r→h r<h p→ r∈T)
  (J:Fi ℕ) (W V:ℕ→Fi Pt) (hW:∀ j∈J,ak P (W j))
  (pF:(J:Set ℕ).PairwiseDisjoint W)
  (zK:∀ j∈J,∀ q∈W j,|h q|≤t)
  (hWV:∀ j∈J,∀ q∈W j,∀ r∈P,|h r|≤t→|r.1-q.1|≤τ→ r∈V j):
  (T.filter (fun p=>s<h p)).card*∑ j∈J,(W j).card/M≤
    (k-3)*(T.card*T.card)+(k-3)*∑ j∈J,(W j).card*(V j).card:=by
 set T':=T.filter (fun p=>s<h p) with hT'def
 set uk:=J.biUnion W with AJ
 set BP:=(T' ×ˢ uk).filter (fun x=>¬ ba P x.1 x.2) with pZ
 have o6:∀ j∈J,W j⊆P:=fun j hj=>(hW j hj).1
 have p8:∀ p∈T',p∈T∧s<h p:=fun p hp=>rq.mp hp
 have ro:∀ q∈uk,∃ j∈J,q∈W j:=fun q hq=>Finset.mem_biUnion.mp hq
 have yW:∀ p∈T',∀ j∈J,p∉W j:=by
  intro p hp j hj o2
  have h1:=zK j hj p o2
  have h2:=(p8 p hp).2
  have:=le_abs_self (h p)
  linarith
 have nA:T'.card*∑ j∈J,(W j).card/M≤BP.card:=by
  have hp:∀ p∈T',∑ j∈J,(W j).card/M≤(uk.filter (fun q=>¬ ba P p q)).card:=by
   intro p hp
   rw [AJ,Finset.filter_biUnion,Finset.card_biUnion]
   ·refine CL (fun j hj=>?_)
    exact fo hP (hW j hj) (yp (p8 p hp).1) (yW p hp j hj)
   ·intro i hi j hj hij
    exact Finset.disjoint_filter_filter (pF hi hj hij)
  calc T'.card*∑ j∈J,(W j).card/M=∑ _p∈T',∑ j∈J,(W j).card/M:=by
        rw [Finset.sum_const,CF]
   _≤∑ p∈T',(uk.filter (fun q=>¬ ba P p q)).card:=CL hp
   _=BP.card:=by
        rw [pZ,Finset.card_filter,Finset.sum_product]
        refine Finset.sum_congr rfl (fun p _=>?_)
        rw [Finset.card_filter]
 have mC:∀ x∈BP,x.1≠x.2:=by
  intro x hx he
  obtain ⟨tU,s7⟩:=CE.mp (rq.mp hx).1
  obtain ⟨j,hj,hq⟩:=ro x.2 s7
  exact yW x.1 tU j hj (he ▸ hq)
 have AI:∀ x∈BP,∃ r∈P,Sbtw ℝ x.1 r x.2:=
  fun x hx=>aD (mC x hx) (rq.mp hx).2
 let oE:Pt×Pt→Pt:=fun x=>
  if hb:∃ r∈P,Sbtw ℝ x.1 r x.2 then hb.choose else x.1
 have n7:∀ x∈BP,oE x∈P∧Sbtw ℝ x.1 (oE x) x.2:=by
  intro x hx
  have:=(AI x hx).choose_spec
  simp only [oE,dif_pos (AI x hx)]
  exact this
 have pv:∀ x∈BP,x.1∈T∧s<h x.1∧x.1∈P∧x.2∈P∧|h x.2|≤t∧
   ∃ j∈J,x.2∈W j:=by
  intro x hx
  obtain ⟨tU,s7⟩:=CE.mp (rq.mp hx).1
  obtain ⟨j,hj,hq⟩:=ro x.2 s7
  exact ⟨(p8 _ tU).1,(p8 _ tU).2,yp (p8 _ tU).1,o6 j hj hq,zK j hj _ hq,
   j,hj,hq⟩
 have rb:∀ x∈BP,∃ θ:ℝ,0<θ∧θ<1∧
   h (oE x)=h x.2+θ*(h x.1-h x.2)∧(oE x).1=x.2.1+θ*(x.1.1-x.2.1):=by
  intro x hx
  obtain ⟨θ,h0,h1,hr⟩:=iO (n7 x hx).2.symm
  exact ⟨θ,h0,h1,by rw [hr,j5],by rw [hr,ll]⟩
 set yP:=BP.filter (fun x=>t<h (oE x)) with hBPA
 set yO:=BP.filter (fun x=>¬ t<h (oE x)) with hBPB
 have nf:BP.card=yP.card+yO.card:=(Finset.card_filter_add_card_filter_not _).symm
 have hA:yP.card≤(k-3)*(T.card*T.card):=by
  let FA:Pt×Pt→Pt×Pt:=fun x=>(x.1,oE x)
  have q4:yP.image FA⊆T ×ˢ T:=by
   intro y hy
   obtain ⟨x,hx,rfl⟩:=CD.mp hy
   obtain ⟨nS,BX⟩:=rq.mp hx
   obtain ⟨h1T,h1s,-,-,h2t,-⟩:=pv x nS
   obtain ⟨θ,h0,h1,hh,-⟩:=rb x nS
   refine CE.mpr ⟨h1T,q3 x.1 h1T _ (n7 x nS).1 BX ?_⟩
   have:h x.2≤t:=(le_abs_self _).trans h2t
   rw [hh]
   nlinarith
  calc yP.card≤(k-3)*(yP.image FA).card:=by
        refine Finset.card_le_mul_card_image _ _ (fun y hy=>?_)
        obtain ⟨x₀,tD,rfl⟩:=CD.mp hy
        have nd:=(rq.mp tD).1
        refine gS hP.1 (pv x₀ nd).2.2.1 (n7 x₀ nd).1
         (n7 x₀ nd).2.left_ne _ Prod.snd (fun x hx=>?_) ?_
        ·obtain ⟨uR,yX⟩:=rq.mp hx
         have nS:=(rq.mp uR).1
         have e1:x.1=x₀.1:=(Prod.ext_iff.mp yX).1
         have e2:oE x=oE x₀:=(Prod.ext_iff.mp yX).2
         have hs:=(n7 x nS).2
         refine ⟨(pv x nS).2.2.2.1,?_,?_,?_⟩
         ·rw [← e1]; exact fun h'=>mC x nS h'.symm
         ·rw [← e2]; exact hs.ne_right.symm
         ·rw [← e1,← e2]; exact dK hs
        ·intro x hx x' qy he
         have e1:x.1=x₀.1:=(Prod.ext_iff.mp (rq.mp hx).2).1
         have yB:x'.1=x₀.1:=(Prod.ext_iff.mp (rq.mp qy).2).1
         exact Prod.ext (e1.trans yB.symm) he
   _ ≤ (k - 3) * (T.card * T.card) := by
        rw [← Finset.card_product]
        exact Nat.mul_le_mul_left _ (AP q4)
 have hB:yO.card≤(k-3)*∑ j∈J,(W j).card*(V j).card:=by
  let FB:Pt×Pt→Pt×Pt:=fun x=>(x.2,oE x)
  have q4:yO.image FB⊆J.biUnion (fun j=>W j ×ˢ V j):=by
   intro y hy
   obtain ⟨x,hxm,rfl⟩:=CD.mp hy
   obtain ⟨nS,BX⟩:=rq.mp hxm
   obtain ⟨-,h1s,h1P,-,h2t,j,hj,hq⟩:=pv x nS
   obtain ⟨θ,h0,h1,hh,hfst⟩:=rb x nS
   refine Finset.mem_biUnion.mpr ⟨j,hj,CE.mpr ⟨hq,?_⟩⟩
   have sJ:=abs_le.mp h2t
   have nq:s-t≤h x.1-h x.2:=by linarith
   have mA:0<s-t:=by linarith
   have hht:h (oE x)≤t:=not_lt.mp BX
   refine hWV j hj x.2 hq _ (n7 x nS).1 ?_ ?_
   ·rw [abs_le]; constructor
    ·rw [hh]; nlinarith
    ·exact hht
   ·
    have nh:θ*(s-t)≤τ*(s-t):=by
     have:θ*(h x.1-h x.2)≤2*t:=by rw [hh] at hht; linarith
     nlinarith
    have hθτ:θ≤τ:=le_of_mul_le_mul_right nh mA
    have tU:=hx _ h1P
    have s7:=hx _ (o6 j hj hq)
    have hd:|x.1.1-x.2.1|≤1:=by
     rw [abs_le]; constructor<;>linarith [tU.1,tU.2,s7.1,s7.2]
    rw [hfst,add_sub_cancel_left,abs_mul,abs_of_pos h0]
    calc θ*|x.1.1-x.2.1|≤θ*1:=by gcongr
     _≤τ:=by linarith
  calc yO.card≤(k-3)*(yO.image FB).card:=by
        refine Finset.card_le_mul_card_image _ _ (fun y hy=>?_)
        obtain ⟨x₀,tD,rfl⟩:=CD.mp hy
        have nd:=(rq.mp tD).1
        refine gS hP.1 (pv x₀ nd).2.2.2.1 (n7 x₀ nd).1
         (n7 x₀ nd).2.ne_right.symm _ Prod.fst (fun x hx=>?_) ?_
        ·obtain ⟨hxB,yX⟩:=rq.mp hx
         have nS:=(rq.mp hxB).1
         have e1:x.2=x₀.2:=(Prod.ext_iff.mp yX).1
         have e2:oE x=oE x₀:=(Prod.ext_iff.mp yX).2
         have hs:=(n7 x nS).2
         refine ⟨(pv x nS).2.2.1,?_,?_,?_⟩
         ·rw [← e1]; exact mC x nS
         ·rw [← e2]; exact hs.left_ne
         ·rw [← e1,← e2]; exact ij hs
        ·intro x hx x' qy he
         have e1:x.2=x₀.2:=(Prod.ext_iff.mp (rq.mp hx).2).1
         have yB:x'.2=x₀.2:=(Prod.ext_iff.mp (rq.mp qy).2).1
         exact Prod.ext he (e1.trans yB.symm)
   _ ≤ (k - 3) * ∑ j ∈ J, (W j).card * (V j).card := by
        refine Nat.mul_le_mul_left _ ((AP q4).trans ?_)
        refine Finset.card_biUnion_le.trans (le_of_eq ?_)
        exact Finset.sum_congr rfl (fun j _=>Finset.card_product _ _)
 calc T'.card*∑ j∈J,(W j).card/M≤BP.card:=nA
  _=yP.card+yO.card:=nf
  _≤_:=Nat.add_le_add hA hB
lemma lI (n M:ℕ) (hM:1≤M):(n:ℝ)/M-1≤((n/M:ℕ):ℝ):=by
 have yD:(0:ℝ)<M:=by exact_mod_cast hM
 have h1:=Nat.div_add_mod n M
 have h2:=Nat.mod_lt n (show 0<M by omega)
 have:(n:ℝ)=M*(n/M:ℕ)+(n % M:ℕ):=by exact_mod_cast h1.symm
 have h3:((n % M:ℕ):ℝ)<M:=by exact_mod_cast h2
 rw [div_sub_one yD.ne',CA yD,this]
 nlinarith
set_option maxHeartbeats 1000000 in
lemma gI {k M:ℕ} (hk:4≤k) (hM:1≤M) {P:Fi Pt}
  (hP:dU k M P) (hx:∀ p∈P,p.1∈Icc (0:ℝ) 1) (h:Pt →ᵃ[ℝ] ℝ)
  {t s τ mM δ η a:ℝ} {N:ℕ} (hN:0<N) (J:Fi ℕ) (c:ℕ→ℝ)
  (yG:t<s) (yl:2*t≤τ*(s-t)) (qH:t≤ mM)
  (pI:0<δ) (pr:0<a) (pM:δ≤a/(64*k*M))
  (zt:η≤δ/16) (qP:J.card*η≤a/16) (hc:a/2≤∑ i∈J,c i)
  (pX:4<δ*P.card) (ph:8*M*((J.card:ℝ)+1)<a*P.card)
  (e1:δ*P.card<(P.filter (fun p=>mM<h p)).card)
  (e2:∀ i∈J,(c i-η)*P.card<(P.filter (fun p=>(-t<h p∧h p<t)∧
    (i:ℝ)/N<p.1∧p.1<((i:ℝ)+1)/N)).card)
  (e3:∀ i∈J,((P.filter (fun p=>|h p|≤t∧(i:ℝ)/N-τ≤p.1∧
    p.1≤((i:ℝ)+1)/N+τ)).card:ℝ)<δ*a/(128*k*M)*P.card)
  (e4:((P.filter (fun p=>t<h p∧h p≤ s)).card:ℝ)<(δ/8+2*η)*P.card):
  False:=by
 set nP:ℝ:=(P.card:ℝ) with hnP
 have hnPpos:0<nP:=by
  by_contra h0
  push Not at h0
  nlinarith
 set K:ℝ:=(k:ℝ) with hK
 have sR:0<K:=by rw [hK]; exact_mod_cast (show 0<k by omega)
 have ra:(0:ℝ)<M:=by exact_mod_cast (show 0<M by omega)
 have pn:(0:ℝ)<N:=by exact_mod_cast hN
 set ζ:=δ*a/(128*K*M) with hζ
 set α:ℕ→ℝ:=fun i=>(i:ℝ)/N with nV
 set β:ℕ→ℝ:=fun i=>((i:ℝ)+1)/N with nF
 set U:=P.filter (fun p=>t<h p) with hU
 have u7:(P.filter (fun p=>mM<h p)).card≤U.card:=by
  refine AP (fun p hp=>?_)
  simp only [hU,rq] at hp ⊢
  exact ⟨hp.1,lt_of_le_of_lt qH hp.2⟩
 set mv:=⌊δ*nP⌋₊ with mX
 have yb:mv≤U.card:=by
  have h1:(mv:ℝ)≤δ*nP:=Nat.floor_le (by positivity)
  have h2:δ*nP<U.card:=lt_of_lt_of_le e1 (by exact_mod_cast u7)
  exact_mod_cast (h1.trans h2.le)
 obtain ⟨T,hTU,tk,Am⟩:=kx U h yb
 have yp:T⊆P:=hTU.trans (CM _ _)
 have q3:∀ p∈T,∀ r∈P,t<h r→h r<h p→ r∈T:=by
  intro p hp r hr htr hrp
  by_contra hrT
  have:=Am p hp r (rq.mpr ⟨hr,htr⟩) hrT
  linarith
 set C:ℕ→Set Pt:=fun i=>h ⁻¹' Icc (-t) t∩dM ⁻¹' Ico (α i) (β i) with hC
 have xQ:∀ i,Convex ℝ (C i):=fun i=>
  ((convex_Icc _ _).affine_preimage h).inter ((convex_Ico _ _).affine_preimage dM)
 set W:ℕ→Fi Pt:=fun i=>P.filter (·∈C i) with hW
 set V:ℕ→Fi Pt:=fun i=>
  P.filter (fun p=>|h p|≤t∧α i-τ≤p.1∧p.1≤β i+τ) with hV
 have nn:∀ i p,p∈W i↔p∈P∧(-t≤h p∧h p≤t)∧(α i≤p.1∧p.1<β i):=by
  intro i p
  simp only [hW,hC,rq,mem_inter_iff,mem_preimage,mem_Icc,mem_Ico,
   lF]
 have nk:∀ i∈J,ak P (W i):=fun i _=>(aQ P).br (xQ i)
 have pF:(J:Set ℕ).PairwiseDisjoint W:=by
  intro i _ j _ hij
  refine Finset.disjoint_left.mpr (fun p hpi hpj=>hij ?_)
  have h1:=((nn i p).mp hpi).2.2
  have h2:=((nn j p).mp hpj).2.2
  simp only [nV,nF] at h1 h2
  rcases lt_trichotomy i j with mF | heq | xr
  ·exfalso
   have:((i:ℝ)+1)/N≤(j:ℝ)/N:=by
    rw [div_le_div_iff_of_pos_right pn]; exact_mod_cast mF
   linarith [h1.2,h2.1]
  ·exact heq
  ·exfalso
   have:((j:ℝ)+1)/N≤(i:ℝ)/N:=by
    rw [div_le_div_iff_of_pos_right pn]; exact_mod_cast xr
   linarith [h2.2,h1.1]
 have zK:∀ i∈J,∀ q∈W i,|h q|≤t:=fun i _ q hq=>
  abs_le.mpr ((nn i q).mp hq).2.1
 have hWV:∀ i∈J,∀ q∈W i,∀ r∈P,|h r|≤t→|r.1-q.1|≤τ→ r∈V i:=by
  intro i _ q hq r hr BY hrq
  have tQ:=((nn i q).mp hq).2.2
  have:=abs_le.mp hrq
  exact rq.mpr ⟨hr,BY,by linarith [tQ.1],by linarith [tQ.2]⟩
 have key:=gE hP h yG yl hx yp q3 J W V nk pF zK hWV
 set T':=T.filter (fun p=>s<h p) with hT'
 set mid:=P.filter (fun p=>t<h p∧h p≤ s) with o5
 have BR:(T.card:ℝ)≤δ*nP:=by rw [tk]; exact Nat.floor_le (by positivity)
 have hTgt:δ*nP-1<T.card:=by rw [tk]; exact Nat.sub_one_lt_floor _
 have uN:T.card≤T'.card+mid.card:=by
  rw [← Finset.card_filter_add_card_filter_not (s:=T) (fun p=>s<h p)]
  refine Nat.add_le_add_left (AP (fun p hp=>?_)) _
  simp only [rq] at hp
  have hpU:=hTU hp.1
  simp only [hU,rq] at hpU
  rw [o5,rq]
  exact ⟨hpU.1,hpU.2,not_lt.mp hp.2⟩
 have hT':δ*nP/2<T'.card:=by
  have:(T.card:ℝ)≤T'.card+mid.card:=by exact_mod_cast uN
  nlinarith
 have hWO:∀ i∈J,(P.filter (fun p=>(-t<h p∧h p<t)∧
   (i:ℝ)/N<p.1∧p.1<((i:ℝ)+1)/N)).card≤(W i).card:=by
  intro i _
  refine AP (fun p hp=>?_)
  simp only [rq] at hp
  exact (nn i p).mpr ⟨hp.1,⟨hp.2.1.1.le,hp.2.1.2.le⟩,hp.2.2.1.le,hp.2.2.2⟩
 set qT:=∑ i∈J,((W i).card:ℝ) with vA
 have yH:(7*a/16)*nP≤qT:=by
  have h1:∑ i∈J,(c i-η)*nP≤qT:=
   CL (fun i hi=>(e2 i hi).le.trans (by exact_mod_cast hWO i hi))
  have h2:(a/2-J.card*η)*nP≤∑ i∈J,(c i-η)*nP:=by
   rw [← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
   gcongr
  nlinarith
 have z9:qT≤nP:=by
  have:∑ i∈J,(W i).card≤P.card:=by
   rw [← Finset.card_biUnion pF]
   exact AP (Finset.biUnion_subset.mpr (fun i _=>CM _ _))
  rw [vA,hnP]; exact_mod_cast this
 have wE:(a/(4*M))*nP≤∑ i∈J,(((W i).card/M:ℕ):ℝ):=by
  have h1:qT/M-J.card≤∑ i∈J,(((W i).card/M:ℕ):ℝ):=by
   calc qT/M-J.card=∑ i∈J,(((W i).card:ℝ)/M-1):=by
         rw [Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_const,nsmul_eq_mul,mul_one]
    _≤_:=CL (fun i _=>lI _ _ hM)
  have h2:(J.card:ℝ)≤a*nP/(8*M):=by
   rw [le_div_iff₀ (by positivity)]; nlinarith
  have h3:(7*a/16)*nP/M≤qT/M:=by gcongr
  have h4:(a/(4*M))*nP+a*nP/(8*M)≤(7*a/16)*nP/M:=by
   have e:(a/(4*M))*nP+a*nP/(8*M)=(3*a/8)*nP/M:=by
    field_simp; ring
   rw [e]
   apply div_le_div_of_nonneg_right _ ra.le
   nlinarith
  linarith
 have uq:∑ i∈J,((W i).card:ℝ)*(V i).card≤ζ*nP*nP:=by
  calc ∑ i∈J,((W i).card:ℝ)*(V i).card≤∑ i∈J,((W i).card:ℝ)*(ζ*nP):=
        CL (fun i hi=>by gcongr; exact (e3 i hi).le)
   _=qT*(ζ*nP):=by rw [vA,Finset.sum_mul]
   _≤nP*(ζ*nP):=by gcongr
   _=ζ*nP*nP:=by ring
 have hk3:((k-3:ℕ):ℝ)≤K:=by rw [hK]; exact_mod_cast Nat.sub_le k 3
 have keyR:(T'.card:ℝ)*∑ i∈J,(((W i).card/M:ℕ):ℝ)≤
   K*(δ*nP*(δ*nP))+K*(ζ*nP*nP):=by
  have h1:((T'.card*∑ i∈J,(W i).card/M:ℕ):ℝ)≤
    (((k - 3) * (T.card * T.card) + (k - 3) * ∑ i ∈ J, (W i).card * (V i).card : ℕ) :
      ℝ):=by
   exact_mod_cast key
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sum,
   Nat.cast_sum] at h1
  simp only [Nat.cast_mul] at h1
  have h2:((k-3:ℕ):ℝ)*((T.card:ℝ)*T.card)≤K*(δ*nP*(δ*nP)):=by
   have h0:(0:ℝ)≤T.card:=Cw _
   have:(T.card:ℝ)*T.card≤δ*nP*(δ*nP):=by gcongr
   exact mul_le_mul hk3 this (by positivity) sR.le
  have h3:((k-3:ℕ):ℝ)*∑ i∈J,((W i).card:ℝ)*(V i).card≤
    K*(ζ*nP*nP):=
   mul_le_mul hk3 uq (Finset.sum_nonneg (fun _ _=>by positivity)) sR.le
  linarith
 have nA:δ*nP/2*((a/(4*M))*nP)≤
   (T'.card:ℝ)*∑ i∈J,(((W i).card/M:ℕ):ℝ):=
  mul_le_mul hT'.le wE (by positivity) (Cw _)
 have hδK:K*δ≤a/(64*M):=by
  calc K*δ≤K*(a/(64*K*M)):=by gcongr
   _=a/(64*M):=by field_simp
 have hζK:K*ζ=δ*a/(128*M):=by rw [hζ]; field_simp
 have nK:δ*nP/2*((a/(4*M))*nP)≤
   (δ*nP*nP)*(a/(64*M))+(δ*nP*nP)*(a/(128*M)):=by
  calc δ*nP/2*((a/(4*M))*nP)≤K*(δ*nP*(δ*nP))+K*(ζ*nP*nP):=
        nA.trans keyR
   _=(δ*nP*nP)*(K*δ)+nP*nP*(K*ζ):=by ring
   _ ≤ (δ * nP * nP) * (a / (64 * M)) + nP * nP * (δ * a / (128 * M)) := by
        rw [hζK]; gcongr
   _=(δ*nP*nP)*(a/(64*M))+(δ*nP*nP)*(a/(128*M)):=by ring
 have tB:0<δ*nP*nP*(a/M):=by positivity
 have e5:δ*nP/2*((a/(4*M))*nP)=(δ*nP*nP*(a/M))/8:=by
  field_simp; ring
 have e6:(δ*nP*nP)*(a/(64*M))+(δ*nP*nP)*(a/(128*M))=
   (δ*nP*nP*(a/M))*(3/128):=by
  field_simp; ring
 rw [e5,e6] at nK
 linarith
end dn
end aW
end
section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace aW
open scoped Classical
namespace dn
lemma c4 {x:ER}
  (h:∀ m:ℕ,((-cX m:ℝ):ER)≤x∧x≤((cX m:ℝ):ER)):x=0:=by
 induction x using EReal.rec with
 | bot=>exact absurd (h 0).1 (by simp)
 | top=>exact absurd (h 0).2 (by simp)
 | coe r=>
  have hr:∀ m,|r|≤cX m:=fun m=>by
   obtain ⟨h1,h2⟩:=h m
   rw [EReal.coe_le_coe_iff] at h1 h2
   exact abs_le.mpr ⟨h1,h2⟩
  by_contra mC
  have uA:r≠0:=fun h0=>mC (by simp [h0])
  obtain ⟨m,hm⟩:=d6 (abs_pos.mpr uA)
  exact absurd (hr m) (not_le.mpr hm)
lemma ei {α y c:ℝ} (hc:0<c) (h:∀ m,α-c*cX m≤y):α≤y:=by
 by_contra mF
 push Not at mF
 obtain ⟨m,hm⟩:=d6 (div_pos (sub_pos.mpr mF) hc)
 have:=h m
 rw [lt_div_iff₀ hc] at hm
 linarith
lemma jf (ρ:Me ℝ) [IsFiniteMeasure ρ] (o1:∀ x,ρ {x}=0) {ε:ℝ}
  (hε:0<ε):∃ N:ℕ,0<N∧∀ i:ℕ,i<N→
    (ρ (Icc ((i:ℝ)/N) (((i:ℝ)+1)/N))).toReal<ε:=by
 have hr:∀ x:ℝ,∃ r>0,ρ (CI x r)<ENNReal.ofReal ε:=by
  intro x
  have ht:=tendsto_measure_cthickening_of_isCompact (μ:=ρ) (isCompact_singleton (x:=x))
  rw [o1 x] at ht
  have ob:=ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))
  obtain ⟨δ,mI,qh⟩:=Metric.eventually_nhds_iff.mp ob
  refine ⟨δ/2,by positivity,?_⟩
  have:=qh (y:=δ/2)
   (by rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]; linarith)
  rwa [Metric.cthickening_singleton _ (by positivity)] at this
 choose r nL hrε using hr
 obtain ⟨δ,mI,hleb⟩:=lebesgue_number_lemma_of_metric (s:=Icc (0:ℝ) 1)
  (c:=fun x=>AC x (r x)) isCompact_Icc (fun x=>Metric.isOpen_ball)
  (fun y _=>mem_iUnion.mpr ⟨y,Metric.mem_ball_self (nL y)⟩)
 obtain ⟨N,hN⟩:=exists_nat_one_div_lt mI
 refine ⟨N+1,Nat.succ_pos N,fun i hi=>?_⟩
 have sF:(0:ℝ)<((N+1:ℕ):ℝ):=by positivity
 have nr:(i:ℝ)+1≤((N+1:ℕ):ℝ):=by exact_mod_cast hi
 have na:(i:ℝ)/((N+1:ℕ):ℝ)∈Icc (0:ℝ) 1:=by
  refine ⟨by positivity,?_⟩
  rw [div_le_one sF]; linarith
 obtain ⟨x,hx⟩:=hleb _ na
 have my:Icc ((i:ℝ)/((N+1:ℕ):ℝ)) (((i:ℝ)+1)/((N+1:ℕ):ℝ))⊆
   CI x (r x):=by
  intro y hy
  apply Metric.ball_subset_closedBall
  apply hx
  rw [Metric.mem_ball,Real.dist_eq]
  have hlen:((i:ℝ)+1)/((N+1:ℕ):ℝ)-(i:ℝ)/((N+1:ℕ):ℝ)<δ:=by
   rw [← sub_div,add_sub_cancel_left]
   push_cast
   linarith
  rw [abs_lt]; constructor<;>linarith [hy.1,hy.2]
 have:=(measure_mono my).trans_lt (hrε x)
 exact (ENNReal.toReal_lt_toReal (Co _ _) ENNReal.ofReal_ne_top).mpr this |>.trans_le
  (le_of_eq (ENNReal.toReal_ofReal hε.le))
lemma eH {N:ℕ} (hN:0<N):
  Icc (0:ℝ) 1⊆⋃ i∈CB N,Icc ((i:ℝ)/N) (((i:ℝ)+1)/N):=by
 intro x hx
 have t6:(0:ℝ)<N:=by exact_mod_cast hN
 set i:=min ⌊x*N⌋₊ (N-1) with hi
 have hiN:i<N:=by omega
 refine mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hiN,?_,?_⟩
 ·rw [CA t6]
  calc (i:ℝ)≤⌊x*N⌋₊:=by exact_mod_cast min_le_left _ _
   _≤x*N:=Nat.floor_le (by nlinarith [hx.1])
 ·rw [le_div_iff₀ t6]
  rcases le_or_gt ⌊x*N⌋₊ (N-1) with h | h
  ·have:i=⌊x*N⌋₊:=min_eq_left h
   rw [this]
   exact (Nat.lt_floor_add_one _).le
  ·have:i=N-1:=min_eq_right h.le
   rw [this]
   have:((N-1:ℕ):ℝ)+1=N:=by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
   rw [this]
   nlinarith [hx.2]
lemma kY (ρ : Me ℝ) [IsFiniteMeasure ρ] {N : ℕ} (hN : 0 < N) :
  ∑ i∈CB N,ρ (Icc ((i:ℝ)/N) (((i:ℝ)+1)/N))≤2*ρ univ:=by
 have t6:(0:ℝ)<N:=by exact_mod_cast hN
 have nf:∀ i:ℕ,Icc ((i:ℝ)/N) (((i:ℝ)+1)/N)=
   Ico ((i:ℝ)/N) (((i:ℝ)+1)/N)∪{((i:ℝ)+1)/N}:=by
  intro i
  rw [Ico_union_right]
  rw [div_le_div_iff_of_pos_right t6]; linarith
 calc ∑ i∈CB N,ρ (Icc ((i:ℝ)/N) (((i:ℝ)+1)/N))≤∑ i∈CB N,(ρ (Ico ((i:ℝ)/N) (((i:ℝ)+1)/N))+
          ρ {((i:ℝ)+1)/N}):=by
       refine CL (fun i _=>?_)
       rw [nf i]
       exact measure_union_le _ _
  _ = ρ (⋃ i ∈ CB N, Ico ((i : ℝ) / N) (((i : ℝ) + 1) / N)) +
          ρ (⋃ i∈CB N,({((i:ℝ)+1)/N}:Set ℝ)):=by
       rw [CQ,measure_biUnion_finset,measure_biUnion_finset]
       ·intro i _ j _ hij
        refine disjoint_singleton.mpr (fun h=>hij ?_)
        have:=(div_left_inj' t6.ne').mp h
        exact_mod_cast (add_right_cancel this)
       ·exact fun _ _=>measurableSet_singleton _
       ·intro i _ j _ hij
        refine Set.disjoint_left.mpr (fun x hxi wN=>hij ?_)
        rcases lt_trichotomy i j with h | h | h
        ·have:((i:ℝ)+1)/N≤j/N:=by
           rw [div_le_div_iff_of_pos_right t6]; exact_mod_cast h
         linarith [hxi.2,wN.1]
        ·exact h
        ·have:((j:ℝ)+1)/N≤ i/N:=by
           rw [div_le_div_iff_of_pos_right t6]; exact_mod_cast h
         linarith [wN.2,hxi.1]
       ·exact fun _ _=>measurableSet_Ico
  _≤ρ univ+ρ univ:=add_le_add (measure_mono (subset_univ _)) (measure_mono (subset_univ _))
  _=2*ρ univ:=by rw [two_mul]
lemma iI (ρ nv : Me ℝ) [IsFiniteMeasure ρ] [IsFiniteMeasure nv]
  (o1:∀ x,nv {x}=0) (nC:nv (Icc 0 1)ᶜ=0) (pb:ρ univ≤1)
  {ζ:ℝ} (hζ:0<ζ):
  ∃ (N:ℕ) (J:Fi ℕ),0<N∧J⊆CB N∧
   (∀ i∈J,(ρ (Icc ((i:ℝ)/N) (((i:ℝ)+1)/N))).toReal<ζ)∧
   (nv univ).toReal/2≤∑ i∈J,(nv (Ioo ((i:ℝ)/N) (((i:ℝ)+1)/N))).toReal:=by
 set a:=(nv univ).toReal with ha
 have tW:0≤a:=ENNReal.toReal_nonneg
 rcases tW.eq_or_lt with ha0' | pr
 ·refine ⟨1,∅,one_pos,Finset.empty_subset _,by simp,?_⟩
  rw [← ha0']; simp
 obtain ⟨N,hN,Cc⟩:=jf nv o1 (ε:=a*ζ/4) (by positivity)
 set cell:ℕ→Set ℝ:=fun i=>Icc ((i:ℝ)/N) (((i:ℝ)+1)/N) with oU
 set J:=(CB N).filter (fun i=>(ρ (cell i)).toReal<ζ) with hJ
 set B:=(CB N).filter (fun i=>¬ (ρ (cell i)).toReal<ζ) with hB
 refine ⟨N,J,hN,CM _ _,fun i hi=>(rq.mp hi).2,?_⟩
 have hoc:∀ i:ℕ,(nv (Ioo ((i:ℝ)/N) (((i:ℝ)+1)/N))).toReal=
   (nv (cell i)).toReal:=by
  intro i
  congr 1
  refine le_antisymm (measure_mono Ioo_subset_Icc_self) ?_
  calc nv (cell i)≤nv (Ioo ((i:ℝ)/N) (((i:ℝ)+1)/N)∪
          ({(i:ℝ)/N}∪{((i:ℝ)+1)/N})):=by
          refine measure_mono (fun x hx=>?_)
          rcases eq_or_lt_of_le hx.1 with h | h
          ·exact Or.inr (Or.inl h.symm)
          rcases eq_or_lt_of_le hx.2 with h' | h'
          ·exact Or.inr (Or.inr h')
          exact Or.inl ⟨h,h'⟩
   _≤nv (Ioo ((i:ℝ)/N) (((i:ℝ)+1)/N))+
          (nv {(i:ℝ)/N}+nv {((i:ℝ)+1)/N}):=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
   _=_:=by rw [o1,o1]; simp
 have pJ:a≤∑ i∈CB N,(nv (cell i)).toReal:=by
  have h1:nv univ=nv (Icc 0 1):=by
   rw [← measure_add_measure_compl (s:=Icc (0:ℝ) 1) measurableSet_Icc,nC,add_zero]
  have h2:nv (Icc 0 1)≤∑ i∈CB N,nv (cell i):=
   (measure_mono (eH hN)).trans (measure_biUnion_finset_le _ _)
  rw [ha,h1,← ENNReal.toReal_sum (fun i _=>Co _ _)]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun i _=>Co _ _)) h2
 have hBcard:ζ*B.card≤2:=by
  have h1:∑ i∈B,(ρ (cell i)).toReal≤2:=by
   have hs:=kY ρ hN
   have hle2:∑ i∈CB N,ρ (cell i)≤2:=hs.trans (by
    calc 2*ρ univ≤2*1:=by gcongr
          _=2:=mul_one 2)
   calc ∑ i∈B,(ρ (cell i)).toReal≤∑ i∈CB N,(ρ (cell i)).toReal:=
           Finset.sum_le_sum_of_subset_of_nonneg (CM _ _)
            (fun _ _ _=>ENNReal.toReal_nonneg)
    _=(∑ i∈CB N,ρ (cell i)).toReal:=
           (ENNReal.toReal_sum (fun i _=>Co _ _)).symm
    _≤(2:ℝ≥0∞).toReal:=ENNReal.toReal_mono (by norm_num) hle2
    _=2:=by norm_num
  calc ζ*B.card=∑ _i∈B,ζ:=by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
   _≤∑ i∈B,(ρ (cell i)).toReal:=
          CL (fun i hi=>not_lt.mp (rq.mp hi).2)
   _≤2:=h1
 have hBmass:∑ i∈B,(nv (cell i)).toReal≤a/2:=by
  calc ∑ i∈B,(nv (cell i)).toReal≤∑ _i∈B,a*ζ/4:=
          CL (fun i hi=>(Cc i (Finset.mem_range.mp
           (rq.mp hi).1)).le)
   _=B.card*(a*ζ/4):=by rw [Finset.sum_const,nsmul_eq_mul]
   _≤a/2:=by nlinarith
 have hsum:=Finset.sum_filter_add_sum_filter_not (CB N)
  (fun i=>(ρ (cell i)).toReal<ζ) (fun i=>(nv (cell i)).toReal)
 rw [← hJ,← hB] at hsum
 simp_rw [hoc]
 linarith
set_option maxHeartbeats 4000000 in
lemma es {k M:ℕ} (hk:4≤k) (hM:1≤M) (S:a6 k M)
  (hx:∀ n,∀ p∈S.P n,p.1∈Icc (0:ℝ) 1)
  {lam:Pr (ℝ×ER)}
  (mw:Te (fun n=>ag bG (S.P n) (S.nonempty n)) AB (𝓝 lam))
  (h:Pt →ᵃ[ℝ] ℝ) (H:ℝ×ER→ER) (hH:Continuous H)
  (hHh:∀ p,H (bG p)=((h p:ℝ):ER))
  (rR:∀ x:ℝ,{z:ℝ×ER | H z=0∧z.1=x}.Subsingleton)
  (hL:aa (lam:Me (ℝ×ER)) {z | H z=0}≠0):
  (lam:Me (ℝ×ER)) {z | 0<H z}=0:=by
 by_contra mA
 set lm:Me (ℝ×ER):=(lam:Me (ℝ×ER)) with hlm
 have mY:Te (fun n=>ag ((fun _=>bG) n) (S.P n) (S.nonempty n)) AB
   (𝓝 lam):=mw
 obtain ⟨mM,nZ,BM⟩:∃ mM:ℝ,0< mM∧lm {z | ((mM:ℝ):ER)<H z}≠0:=by
  by_contra nR
  push Not at nR
  apply mA
  have my:{z | 0<H z}⊆⋃ m:ℕ,{z | ((cX m:ℝ):ER)<H z}:=by
   intro z hz
   obtain ⟨r,nL,hrz⟩:=EReal.lt_iff_exists_real_btwn.mp hz
   have hr0':0<r:=by exact_mod_cast nL
   obtain ⟨m,hm⟩:=d6 hr0'
   exact mem_iUnion.mpr ⟨m,lt_trans (EReal.coe_lt_coe_iff.mpr hm) hrz⟩
  exact CN my (measure_iUnion_null (fun m=>nR _ (dg m)))
 set c₁:=(lm {z | ((mM:ℝ):ER)<H z}).toReal with Cn
 have Ay:0<c₁:=ENNReal.toReal_pos BM (Co _ _)
 set Z:Set (ℝ×ER):={z | H z=0} with hZ
 have hZc:IsClosed Z:=isClosed_eq hH continuous_const
 have:IsFiniteMeasure (aa lm):=by unfold aa; infer_instance
 set ρ:Me ℝ:=(lm.restrict Z).map Prod.fst with pb
 set nv:Me ℝ:=((aa lm).restrict Z).map Prod.fst with hρ'
 have s9:∀ s:Set ℝ,MeasurableSet s→ρ s=lm (Prod.fst ⁻¹' s∩Z):=by
  intro s hs
  rw [pb,Measure.map_apply measurable_fst hs,Measure.restrict_apply (measurable_fst hs)]
 have oy:∀ s:Set ℝ,MeasurableSet s→nv s=aa lm (Prod.fst ⁻¹' s∩Z):=by
  intro s hs
  rw [hρ',Measure.map_apply measurable_fst hs,Measure.restrict_apply (measurable_fst hs)]
 have yi:∀ x,nv {x}=0:=by
  intro x
  rw [oy _ (measurableSet_singleton x)]
  have my:Prod.fst ⁻¹' {x}∩Z⊆{z:ℝ×ER | H z=0∧z.1=x}:=
   fun z hz=>⟨hz.2,hz.1⟩
  rcases (rR x).eq_empty_or_singleton with he | ⟨z0,rC⟩
  ·rw [he] at my; exact CN my measure_empty
  ·rw [rC] at my; exact CN my (c6 _ _)
 have hF:IsClosed (Prod.fst ⁻¹' Icc (0:ℝ) 1:Set (ℝ×ER)):=
  isClosed_Icc.preimage continuous_fst
 have A1:lm (Prod.fst ⁻¹' Icc (0:ℝ) 1)ᶜ=0:=
  cO mY hF
   (Eventually.of_forall fun n p hp=>hx n p hp)
 have nC:nv (Icc 0 1)ᶜ=0:=by
  rw [oy _ measurableSet_Icc.compl]
  refine CN inter_subset_left ?_
  exact le_antisymm ((Measure.le_iff'.mp (bx lm) _).trans (le_of_eq A1))
   zero_le
 have rP:ρ univ≤1:=by
  rw [s9 _ MeasurableSet.univ]
  exact prob_le_one
 set a:=(nv univ).toReal with ha
 have pr:0<a:=by
  rw [ha,oy _ MeasurableSet.univ,preimage_univ,univ_inter]
  exact ENNReal.toReal_pos hL (Co _ _)
 set K:ℝ:=(k:ℝ) with hK
 have sR:0<K:=by rw [hK]; exact_mod_cast (show 0<k by omega)
 have ra:(0:ℝ)<M:=by exact_mod_cast (show 0<M by omega)
 set δ:=min (c₁/2) (a/(64*K*M)) with mI
 have pI:0<δ:=lt_min (by positivity) (by positivity)
 have ug:δ<c₁:=lt_of_le_of_lt (min_le_left _ _) (by linarith)
 have pM:δ≤a/(64*K*M):=min_le_right _ _
 set ζ:=δ*a/(128*K*M) with hζ
 have tA:0<ζ:=by positivity
 obtain ⟨N,J,hN,-,uW,xt⟩:=iI ρ nv yi nC rP tA
 have pn:(0:ℝ)<N:=by exact_mod_cast hN
 set α:ℕ→ℝ:=fun i=>(i:ℝ)/N with nV
 set β:ℕ→ℝ:=fun i=>((i:ℝ)+1)/N with nF
 set As:ℕ→Set (ℝ×ER):=fun m=>
  H ⁻¹' Icc (((-(cX m) ^ 2:ℝ)):ER) ((cX m:ℝ):ER) with AG
 set Vs:ℕ→ℕ→Set (ℝ×ER):=fun i m=>
  H ⁻¹' Icc (((-(cX m) ^ 2:ℝ)):ER) (((cX m) ^ 2:ℝ):ER)∩
   Prod.fst ⁻¹' Icc (α i-4*cX m) (β i+4*cX m) with hVs
 have qZ:∀ m,(cX m) ^ 2≤cX m:=fun m=>by
  have:=dO m; have:=dg m; nlinarith
 have oP:∀ m,IsClosed (As m):=fun m=>isClosed_Icc.preimage hH
 have oN:∀ i m,IsClosed (Vs i m):=fun i m=>
  (isClosed_Icc.preimage hH).inter (isClosed_Icc.preimage continuous_fst)
 have qj:Antitone (fun m=>(cX m) ^ 2):=fun m m' pQ=>by
  have:=jd pQ; have:=dg m'
  simp only
  nlinarith
 have th:Antitone As:=by
  intro m m' pQ z hz
  simp only [AG,mem_preimage,mem_Icc] at hz ⊢
  refine ⟨le_trans ?_ hz.1,hz.2.trans ?_⟩
  ·exact EReal.coe_le_coe_iff.mpr (by have:=qj pQ; simp only at this; linarith)
  ·exact EReal.coe_le_coe_iff.mpr (jd pQ)
 have te:∀ i,Antitone (Vs i):=by
  intro i m m' pQ z hz
  simp only [hVs,mem_inter_iff,mem_preimage,mem_Icc] at hz ⊢
  have h1:=qj pQ
  have h2:=jd pQ
  simp only at h1
  refine ⟨⟨le_trans ?_ hz.1.1,hz.1.2.trans ?_⟩,⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩
  ·exact EReal.coe_le_coe_iff.mpr (by linarith)
  ·exact EReal.coe_le_coe_iff.mpr h1
 have rz:(⋂ m,As m)=Z:=by
  ext z
  simp only [AG,mem_iInter,mem_preimage,mem_Icc,hZ,Cy]
  constructor
  ·intro hz
   refine c4 (fun m=>⟨le_trans ?_ (hz m).1,(hz m).2⟩)
   exact EReal.coe_le_coe_iff.mpr (by linarith [qZ m])
  ·intro hz m
   rw [hz]
   exact ⟨EReal.coe_nonpos.mpr (by nlinarith [dg m]),
    EReal.coe_nonneg.mpr (dg m).le⟩
 have rK:∀ i,(⋂ m,Vs i m)=Prod.fst ⁻¹' Icc (α i) (β i)∩Z:=by
  intro i
  ext z
  simp only [hVs,mem_iInter,mem_inter_iff,mem_preimage,mem_Icc,hZ,Cy]
  constructor
  ·intro hz
   refine ⟨⟨?_,?_⟩,c4 (fun m=>⟨le_trans ?_ (hz m).1.1,
    (hz m).1.2.trans ?_⟩)⟩
   ·exact ei (c:=4) (by norm_num) (fun m=>(hz m).2.1)
   ·have:=ei (α:=-β i) (y:=-z.1) (c:=4) (by norm_num)
     (fun m=>by linarith [(hz m).2.2])
    linarith
   ·exact EReal.coe_le_coe_iff.mpr (by linarith [qZ m])
   ·exact EReal.coe_le_coe_iff.mpr (qZ m)
  ·rintro ⟨⟨h1,h2⟩,hz⟩ m
   rw [hz]
   have:=dg m
   exact ⟨⟨EReal.coe_nonpos.mpr (by nlinarith),EReal.coe_nonneg.mpr (by positivity)⟩,
    by linarith,by linarith⟩
 have zR:∀ᶠ m in AB,lm (As m)<lm Z+ENNReal.ofReal (δ/8):=by
  have ht:=tendsto_measure_iInter_atTop (μ:=lm)
   (fun m=>(oP m).measurableSet.nullMeasurableSet) th
   ⟨0,Co _ _⟩
  rw [rz] at ht
  exact ht.eventually (gt_mem_nhds (ENNReal.lt_add_right (Co _ _)
   (ENNReal.ofReal_pos.mpr (by positivity)).ne'))
 have y9:∀ i∈J,∀ᶠ m in AB,lm (Vs i m)<ENNReal.ofReal ζ:=by
  intro i hi
  have ht:=tendsto_measure_iInter_atTop (μ:=lm)
   (fun m=>(oN i m).measurableSet.nullMeasurableSet) (te i)
   ⟨0,Co _ _⟩
  rw [rK i] at ht
  refine ht.eventually (gt_mem_nhds ?_)
  rw [← s9 _ measurableSet_Icc]
  exact (ENNReal.lt_ofReal_iff_toReal_lt (Co _ _)).mpr (uW i hi)
 have BV:∀ᶠ m in AB,cX m< mM:=cU nZ
 obtain ⟨m,yx,htm,hVm⟩:=
  (zR.and (BV.and ((eventually_all_finset J).mpr y9))).exists
 set e:=cX m with he
 have hepos:0<e:=dg m
 have hehalf:e≤1/2:=dO m
 set t:=e ^ 2 with ht
 set s:=e with hs
 set τ:=4*e with p3
 have z4:0<t:=by positivity
 have yG:t<s:=by rw [ht,hs]; nlinarith
 have qH:t≤ mM:=by rw [ht]; nlinarith
 have yl:2*t≤τ*(s-t):=by rw [ht,hs,p3]; nlinarith
 set yV:Set (ℝ×ER):={z | ((mM:ℝ):ER)<H z} with zB
 set O:ℕ→Set (ℝ×ER):=fun i=>
  H ⁻¹' Ioo ((-t:ℝ):ER) ((t:ℝ):ER)∩Prod.fst ⁻¹' Ioo (α i) (β i) with hO
 set Bo:Set (ℝ×ER):=H ⁻¹' Ioo ((-t:ℝ):ER) ((t:ℝ):ER) with yE
 have rE:IsOpen yV:=isOpen_lt continuous_const hH
 have wu:∀ i,IsOpen (O i):=fun i=>
  (isOpen_Ioo.preimage hH).inter (isOpen_Ioo.preimage continuous_fst)
 have uY:IsOpen Bo:=isOpen_Ioo.preimage hH
 have Ae:Z⊆Bo:=by
  intro z hz
  simp only [hZ,Cy] at hz
  simp only [yE,mem_preimage,mem_Ioo,hz]
  exact ⟨EReal.coe_neg'.mpr (by linarith),EReal.coe_pos.mpr z4⟩
 have An:∀ i,(nv (Ioo (α i) (β i))).toReal≤(lm (O i)).toReal:=by
  intro i
  rw [oy _ measurableSet_Ioo]
  refine ENNReal.toReal_mono (Co _ _) ?_
  refine (Measure.le_iff'.mp (bx lm) _).trans (measure_mono ?_)
  rintro z ⟨oI,qz⟩
  exact ⟨Ae qz,oI⟩
 set η:=min (δ/16) (a/(16*((J.card:ℝ)+1))) with hη
 have hηpos:0<η:=lt_min (by positivity) (by positivity)
 have zt:η≤δ/16:=min_le_left _ _
 have qP:(J.card:ℝ)*η≤a/16:=by
  have:η≤a/(16*((J.card:ℝ)+1)):=min_le_right _ _
  have zN:(0:ℝ)≤J.card:=Cw _
  calc (J.card:ℝ)*η≤J.card*(a/(16*((J.card:ℝ)+1))):=by gcongr
   _≤a/16:=by
    rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
 obtain ⟨ny,rj⟩:=exists_nat_gt (max (4/δ) (8*M*((J.card:ℝ)+1)/a))
 have E1:=ah mY rE (r:=δ) ug
 have E2:∀ᶠ n in AB,∀ i∈J,((lm (O i)).toReal-η)*(S.P n).card<
   af bG (S.P n) (O i):=
  (eventually_all_finset J).mpr (fun i _=>
    ah mY (wu i) (by linarith))
 have E3:∀ᶠ n in AB,∀ i∈J,(af bG (S.P n) (Vs i m):ℝ)<ζ*(S.P n).card:=
  (eventually_all_finset J).mpr (fun i hi=>
    aj mY (oN i m)
     ((ENNReal.toReal_lt_toReal (Co _ _) ENNReal.ofReal_ne_top).mpr (hVm i hi)
       |>.trans_le (le_of_eq (ENNReal.toReal_ofReal tA.le))))
 have E4:=aj mY (oP m)
  (r:=(lm (As m)).toReal+η) (by linarith)
 have E5:=ah mY uY
  (r:=(lm Bo).toReal-η) (by linarith)
 have E6:∀ᶠ n in AB,ny≤(S.P n).card:=S.av.eventually_ge_atTop ny
 obtain ⟨n,e1,e2,e3,e4,e5,e6⟩:=
  (E1.and (E2.and (E3.and (E4.and (E5.and E6))))).exists
 set P:=S.P n with hPdef
 have yB:δ*P.card<(P.filter (fun p=>mM<h p)).card:=by
  rw [← aS bG P yV _ (fun p _=>by
   simp only [zB,Cy,hHh,EReal.coe_lt_coe_iff])]
  exact e1
 have e2':∀ i∈J,((lm (O i)).toReal-η)*P.card<(P.filter (fun p=>(-t<h p∧h p<t)∧
   (i:ℝ)/N<p.1∧p.1<((i:ℝ)+1)/N)).card:=by
  intro i hi
  rw [← aS bG P (O i) _ (fun p _=>by
   simp only [hO,yE,nV,nF,mem_inter_iff,mem_preimage,mem_Ioo,hHh,EReal.coe_lt_coe_iff,
    lj])]
  exact e2 i hi
 have e3':∀ i∈J,((P.filter (fun p=>|h p|≤t∧(i:ℝ)/N-τ≤p.1∧
   p.1≤((i:ℝ)+1)/N+τ)).card:ℝ)<δ*a/(128*k*M)*P.card:=by
  intro i hi
  rw [← aS bG P (Vs i m) _ (fun p _=>by
   simp only [hVs,nV,nF,mem_inter_iff,mem_preimage,mem_Icc,hHh,EReal.coe_le_coe_iff,
    lj,abs_le]
   constructor
   ·rintro ⟨⟨h1,h2⟩,h3,h4⟩; exact ⟨⟨h1,h2⟩,h3,h4⟩
   ·rintro ⟨⟨h1,h2⟩,h3,h4⟩; exact ⟨⟨h1,h2⟩,h3,h4⟩)]
  exact e3 i hi
 set Mid:Set (ℝ×ER):=H ⁻¹' Ioc ((t:ℝ):ER) ((s:ℝ):ER) with wU
 have rA:af bG P Mid=(P.filter (fun p=>t<h p∧h p≤ s)).card:=
  aS _ _ _ _ (fun p _=>by
   simp only [wU,mem_preimage,mem_Ioc,hHh,EReal.coe_lt_coe_iff,EReal.coe_le_coe_iff])
 have xB:af bG P Bo+af bG P Mid≤af bG P (As m):=by
  rw [← kB]
  ·refine cz _ _ (fun z hz=>?_)
   have hst':((-t:ℝ):ER)≤((t:ℝ):ER):=
    EReal.coe_le_coe_iff.mpr (by linarith)
   have B0:((t:ℝ):ER)≤((s:ℝ):ER):=EReal.coe_le_coe_iff.mpr yG.le
   simp only [AG,mem_preimage,mem_Icc]
   rcases hz with hz | hz
   ·simp only [yE,mem_preimage,mem_Ioo] at hz
    exact ⟨hz.1.le,hz.2.le.trans B0⟩
   ·simp only [wU,mem_preimage,mem_Ioc] at hz
    exact ⟨hst'.trans hz.1.le,hz.2⟩
  ·refine Set.disjoint_left.mpr (fun z oI qz=>?_)
   simp only [yE,wU,mem_preimage,mem_Ioo,mem_Ioc] at oI qz
   exact absurd (oI.2.trans qz.1) (lt_irrefl _)
 have hAZ:(lm (As m)).toReal<(lm Z).toReal+δ/8:=by
  have:=(ENNReal.toReal_lt_toReal (Co _ _)
   (ENNReal.add_ne_top.mpr ⟨Co _ _,ENNReal.ofReal_ne_top⟩)).mpr yx
  rwa [ENNReal.toReal_add (Co _ _) ENNReal.ofReal_ne_top,
   ENNReal.toReal_ofReal (by positivity)] at this
 have hBZ:(lm Z).toReal≤(lm Bo).toReal:=
  ENNReal.toReal_mono (Co _ _) (measure_mono Ae)
 have e4':((P.filter (fun p=>t<h p∧h p≤ s)).card:ℝ)<(δ/8+2*η)*P.card:=by
  have h1:(af bG P Bo:ℝ)+(P.filter (fun p=>t<h p∧h p≤ s)).card≤
    af bG P (As m):=by
   rw [← rA]; exact_mod_cast xB
  have hPc:(0:ℝ)≤P.card:=Cw _
  have h2:((lm (As m)).toReal+η)*P.card≤((lm Z).toReal+δ/8+η)*P.card:=by
   gcongr
  have h3:((lm Z).toReal-η)*P.card≤((lm Bo).toReal-η)*P.card:=by
   gcongr
  have e4'':(af bG P (As m):ℝ)<((lm (As m)).toReal+η)*P.card:=e4
  have e5'':((lm Bo).toReal-η)*P.card<af bG P Bo:=e5
  nlinarith
 have sG:max (4/δ) (8*M*((J.card:ℝ)+1)/a)<P.card:=
  lt_of_lt_of_le rj (by exact_mod_cast e6)
 have pX:4<δ*P.card:=by
  have:=lt_of_le_of_lt (le_max_left _ _) sG
  rw [div_lt_iff₀ pI] at this; linarith
 have ph:8*M*((J.card:ℝ)+1)<a*P.card:=by
  have:=lt_of_le_of_lt (le_max_right _ _) sG
  rw [div_lt_iff₀ pr] at this; linarith
 have hc:a/2≤∑ i∈J,(lm (O i)).toReal:=
  xt.trans (CL (fun i _=>An i))
 exact gI hk hM (S.gF n) (hx n) h hN J (fun i=>(lm (O i)).toReal) yG yl
  qH pI pr pM zt qP hc pX ph yB e2' e3' e4'
end dn
end aW
end
section
open MeasureTheory Set Filter Topology
namespace aW
open scoped Classical
namespace dn
lemma fI {y:ER} {c:ℝ}:
  y+(c:ER)=0↔y=((-c:ℝ):ER):=by
 induction y using EReal.rec with
 | bot=>exact ⟨fun h=>by simp at h,fun h=>absurd h (EReal.bot_ne_coe _)⟩
 | top=>exact ⟨fun h=>by simp at h,fun h=>absurd h (EReal.top_ne_coe _)⟩
 | coe r=>
  rw [← EReal.coe_add,EReal.coe_eq_zero,EReal.coe_eq_coe_iff]
  constructor<;>intro h<;>linarith
noncomputable def ee (a b:ℝ):Pt →ᵃ[ℝ] ℝ:=
 (LinearMap.snd ℝ ℝ ℝ-a•LinearMap.fst ℝ ℝ ℝ).toAffineMap+AffineMap.const ℝ Pt (-b)
lemma ji (a b:ℝ) (p:Pt):ee a b p=p.2-(a*p.1+b):=by
 simp [ee]
 ring
noncomputable def eQ (a b:ℝ) (z:ℝ×ER):ER:=
 z.2+((-(a*z.1+b):ℝ):ER)
lemma eS (a b:ℝ):Continuous (eQ a b):=by
 have hc:Continuous (fun z:ℝ×ER=>(z.2,((-(a*z.1+b):ℝ):ER))):=
  continuous_snd.prodMk (continuous_coe_real_ereal.comp (by fun_prop))
 refine continuous_iff_continuousAt.mpr (fun z=>?_)
 show ContinuousAt ((fun p:ER×ER=>p.1+p.2)∘
  (fun z:ℝ×ER=>(z.2,((-(a*z.1+b):ℝ):ER)))) z
 exact (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _))
  (Or.inr (EReal.coe_ne_top _))).comp hc.continuousAt
lemma ew (a b:ℝ) (z:ℝ×ER):
  eQ a b z=0↔z.2=((a*z.1+b:ℝ):ER):=by
 rw [eQ,fI,neg_neg]
lemma jR (a b:ℝ) (p:Pt):
  eQ a b (bG p)=((ee a b p:ℝ):ER):=by
 rw [eQ,ji,bG,← EReal.coe_add]
 rfl
lemma gH {R:ℝ} (hR:0<R) {L:Set Pt} (hL:IsLine L):
  ∃ (A:Pt ≃ᵃ[ℝ] Pt) (a b:ℝ),(∀ p∈square R,(A p).1∈Icc (0:ℝ) 1)∧
   ∀ p,p∈L↔(A p).2=a*(A p).1+b:=by
 obtain ⟨a',b',c',hab,rfl⟩:=hL
 have hR2:(2*R)≠0:=by positivity
 by_cases hb:b'=0
 ·have ha:a'≠0:=by
   rintro rfl; exact hab (by rw [hb])
  have nU:(0:ℝ)*0-1/(2*R)*1≠0:=by
   simp only [zero_mul,zero_sub,mul_one,neg_ne_zero,one_div,ne_eq,inv_eq_zero]
   exact hR2
  refine ⟨(bA 0 (1/(2*R)) 1 0 nU).toAffineEquiv.trans
   (AffineEquiv.constVAdd ℝ Pt ((1/2:ℝ),(0:ℝ))),0,c'/a',?_,?_⟩
  ·rintro p ⟨-,nG⟩
   simp only [AffineEquiv.trans_apply,LinearEquiv.coe_toAffineEquiv,aR,
    AffineEquiv.constVAdd_apply,vadd_eq_add,Prod.fst_add]
   obtain ⟨h1,h2⟩:=nG
   constructor
   ·have:0≤(p.2+R)/(2*R):=div_nonneg (by linarith) (by positivity)
    have e:(1/2:ℝ)+(0*p.1+1/(2*R)*p.2)=(p.2+R)/(2*R):=by
     field_simp; ring
    linarith
   ·have:(p.2+R)/(2*R)≤1:=by rw [div_le_one (by positivity)]; linarith
    have e:(1/2:ℝ)+(0*p.1+1/(2*R)*p.2)=(p.2+R)/(2*R):=by
     field_simp; ring
    linarith
  ·intro p
   simp only [Cy,AffineEquiv.trans_apply,LinearEquiv.coe_toAffineEquiv,
    aR,AffineEquiv.constVAdd_apply,vadd_eq_add,Prod.snd_add,hb]
   constructor
   ·intro h; field_simp; linarith
   ·intro h; field_simp at h; linarith
 ·have nU:1/(2*R)*1-0*0≠(0:ℝ):=by
   simp only [mul_one,mul_zero,sub_zero,one_div,ne_eq,inv_eq_zero]
   exact hR2
  refine ⟨(bA (1/(2*R)) 0 0 1 nU).toAffineEquiv.trans
   (AffineEquiv.constVAdd ℝ Pt ((1/2:ℝ),(0:ℝ))),-2*R*a'/b',
   (c'+a'*R)/b',?_,?_⟩
  ·rintro p ⟨np,-⟩
   simp only [AffineEquiv.trans_apply,LinearEquiv.coe_toAffineEquiv,aR,
    AffineEquiv.constVAdd_apply,vadd_eq_add,Prod.fst_add]
   obtain ⟨h1,h2⟩:=np
   have e:(1/2:ℝ)+(1/(2*R)*p.1+0*p.2)=(p.1+R)/(2*R):=by
    field_simp; ring
   rw [e]
   exact ⟨div_nonneg (by linarith) (by positivity),
    by rw [div_le_one (by positivity)]; linarith⟩
  ·intro p
   simp only [Cy,AffineEquiv.trans_apply,LinearEquiv.coe_toAffineEquiv,
    aR,AffineEquiv.constVAdd_apply,vadd_eq_add,Prod.snd_add,Prod.fst_add]
   constructor
   ·intro h; field_simp; linear_combination h
   ·intro h; field_simp at h; linear_combination h
end dn
open dn
lemma iK {k M:ℕ} (hk:4≤k) (hM:1≤M) (S:a6 k M)
  (hx:∀ n,∀ p∈S.P n,p.1∈Icc (0:ℝ) 1)
  {lam:Pr (ℝ×ER)}
  (mw:Te (fun n=>ag bG (S.P n) (S.nonempty n)) AB (𝓝 lam))
  (a b:ℝ)
  (hL:aa (lam:Me (ℝ×ER))
    {z | z.2=((a*z.1+b:ℝ):ER)}≠0):
  (lam:Me (ℝ×ER)) {z | z.2≠((a*z.1+b:ℝ):ER)}=0:=by
 have rR:∀ x:ℝ,{z:ℝ×ER | eQ a b z=0∧z.1=x}.Subsingleton:=by
  rintro x z ⟨hz,oI⟩ z' ⟨m6,BF⟩
  rw [ew] at hz m6
  exact Prod.ext (oI.trans BF.symm) (by rw [hz,m6,oI,BF])
 have hset:{z:ℝ×ER | eQ a b z=0}={z | z.2=((a*z.1+b:ℝ):ER)}:=by
  ext z; exact ew a b z
 have z8:aa (lam:Me (ℝ×ER)) {z | eQ a b z=0}≠0:=by
  rwa [hset]
 have h1:=es hk hM S hx mw (ee a b) (eQ a b) (eS a b)
  (jR a b) rR z8
 have Ch:{z:ℝ×ER | -eQ a b z=0}={z | eQ a b z=0}:=by
  ext z; simp only [Cy,EReal.neg_eq_zero_iff]
 have h2:=es hk hM S hx mw (-ee a b) (fun z=>-eQ a b z)
  (continuous_neg.comp (eS a b))
  (fun p=>by simp only [jR,AffineMap.coe_neg,Pi.neg_apply,EReal.coe_neg])
  (fun x=>by
    simp only [EReal.neg_eq_zero_iff]
    exact rR x)
  (by rwa [Ch])
 refine CN (fun z hz=>?_) (measure_union_null h1 h2)
 have mC:eQ a b z≠0:=fun h0=>hz ((ew a b z).mp h0)
 rcases lt_or_gt_of_ne mC with mF | xr
 ·exact Or.inr (EReal.neg_pos.mpr mF)
 ·exact Or.inl xr
lemma bQ {k M:ℕ} (hk:4≤k) (hM:1≤M) (S:a6 k M) (R:ℝ)
  (p5:∀ n,(S.P n:Set Pt)⊆square R) {μ:Pr Pt}
  (mw:Te (fun n=>ag id (S.P n) (S.nonempty n)) AB (𝓝 μ))
  {L:Set Pt} (hL:IsLine L) (mA:aa (μ:Me Pt) L≠0):
  (μ:Me Pt) Lᶜ=0:=by
 have hR:0<R:=by
  by_contra hR
  push Not at hR
  obtain ⟨n,hn⟩:=(S.av.eventually_ge_atTop 2).exists
  have my:S.P n⊆{((0:ℝ),(0:ℝ))}:=by
   intro p hp
   obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩:=p5 n hp
   have:p=(0,0):=Prod.ext (by linarith) (by linarith)
   simp [this]
  have:=AP my
  simp at this
  omega
 obtain ⟨A,a,b,hAsq,hAL⟩:=gH hR hL
 set S':=S.image A with vO
 have qy:∀ n,∀ p∈S'.P n,p.1∈Icc (0:ℝ) 1:=by
  intro n p hp
  obtain ⟨q,hq,rfl⟩:=CD.mp hp
  exact hAsq q (p5 n hq)
 set g:Pt→ℝ×ER:=bG∘A with hg
 have pW:Continuous g:=cS.comp (AffineMap.continuous_of_finiteDimensional
  (A:Pt →ᵃ[ℝ] Pt))
 have rk:Function.Injective g:=by
  intro p q hpq
  have h1:=congrArg Prod.fst hpq
  have h2:=congrArg Prod.snd hpq
  simp only [hg,Function.comp_apply,bG,EReal.coe_eq_coe_iff] at h1 h2
  exact A.injective (Prod.ext h1 h2)
 have mY:Te (fun n=>ag bG (S'.P n) (S'.nonempty n)) AB
   (𝓝 (μ.map pW.measurable.aemeasurable)):=by
  have:=aH mw pW
  refine this.congr (fun n=>?_)
  exact (aU bG A.injective.injOn (S.nonempty n) (S'.nonempty n)).symm
 set G:Set (ℝ×ER):={z | z.2=((a*z.1+b:ℝ):ER)} with sg
 have r6:IsClosed G:=isClosed_eq continuous_snd
  (continuous_coe_real_ereal.comp (by fun_prop))
 have y3:g ⁻¹' G=L:=by
  ext p
  simp only [sg,hg,mem_preimage,Function.comp_apply,Cy,bG,
   EReal.coe_eq_coe_iff]
  exact (hAL p).symm
 have z8:aa ((μ.map pW.measurable.aemeasurable:Pr (ℝ×ER)):Me (ℝ×ER))
   {z | z.2=((a*z.1+b:ℝ):ER)}≠0:=by
  rw [ProbabilityMeasure.toMeasure_map,cn _ pW.measurable rk
   r6.measurableSet,y3]
  exact mA
 have key:=iK hk hM S' qy mY a b z8
 have hm:MeasurableSet {z:ℝ×ER | z.2≠((a*z.1+b:ℝ):ER)}:=
  r6.measurableSet.compl
 rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply pW.measurable hm] at key
 have:g ⁻¹' {z:ℝ×ER | z.2≠((a*z.1+b:ℝ):ER)}=Lᶜ:=by
  rw [← y3]; rfl
 rwa [this] at key
end aW
end
section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace aW
open scoped Classical
namespace j3
lemma jJ (A:Pt ≃ᵃ[ℝ] Pt) {L:Set Pt} (hL:IsLine L):IsLine (A ⁻¹' L):=by
 obtain ⟨a,b,c,hab,rfl⟩:=hL
 set ψ:Pt →ₗ[ℝ] ℝ:=
  (a•LinearMap.fst ℝ ℝ ℝ+b•LinearMap.snd ℝ ℝ ℝ).comp (A.linear:Pt →ₗ[ℝ] Pt) with od
 have qK:∀ p:Pt,a*(A.linear p).1+b*(A.linear p).2=ψ p:=fun p=>by
  simp [od]
 have o7:∀ p:Pt,ψ p=ψ (1,0)*p.1+ψ (0,1)*p.2:=by
  intro p
  have:p=p.1•((1:ℝ),(0:ℝ))+p.2•((0:ℝ),(1:ℝ)):=by ext<;>simp
  conv_lhs=>rw [this]
  rw [map_add,map_smul,map_smul,CF,CF]
  ring
 have hA:∀ p,A p=A.linear p+A 0:=fun p=>by
  have:=congrFun (AffineMap.decomp (A:Pt →ᵃ[ℝ] Pt)) p
  simpa using this
 refine ⟨ψ (1,0),ψ (0,1),c-(a*(A 0).1+b*(A 0).2),?_,?_⟩
 ·intro h
  obtain ⟨h1,h2⟩:=Prod.ext_iff.mp h
  obtain ⟨p,hp⟩:=A.linear.surjective (a,b)
  have e:=qK p
  rw [o7,hp] at e
  simp only at h1 h2 e
  rw [h1,h2] at e
  have ha:a=0:=by nlinarith [sq_nonneg a,sq_nonneg b]
  have hb:b=0:=by nlinarith [sq_nonneg a,sq_nonneg b]
  exact hab (by rw [ha,hb])
 ·ext p
  simp only [mem_preimage,Cy,hA p,Prod.fst_add,Prod.snd_add]
  have e:=qK p
  rw [o7 p] at e
  constructor<;>intro h<;>linarith
def bk (C u:ℝ):Set Pt:={p | -u/2≤p.1∧|p.2|≤C*(p.1+u)}
lemma i4 (C u:ℝ):Convex ℝ (bk C u):=by
 intro p hp q hq a b ha hb hab
 simp only [bk,Cy,abs_le] at hp hq ⊢
 obtain ⟨np,nG,qx⟩:=hp
 obtain ⟨sJ,wA,yZ⟩:=hq
 simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,CF]
 have e1:a*u+b*u=u:=by rw [← add_mul,hab,one_mul]
 have e2:a*(C*u)+b*(C*u)=C*u:=by rw [← add_mul,hab,one_mul]
 refine ⟨?_,?_,?_⟩
 ·nlinarith [AE np ha,AE sJ hb]
 ·nlinarith [AE nG ha,AE wA hb]
 ·nlinarith [AE qx ha,AE yZ hb]
lemma eE {C u:ℝ} (hu:0<u):bk C u⊆ds u:=by
 intro p hp
 simp only [bk,ds,Cy] at hp ⊢
 linarith [hp.1]
lemma jQ {C u:ℝ} (hu:0<u) {p:Pt}
  (hp:p∈bk C u):i7 u p∈square (max 1 C):=by
 simp only [bk,Cy] at hp
 obtain ⟨np,nG⟩:=hp
 have hd:0<p.1+u:=by linarith
 simp only [i7,square,mem_prod,mem_Icc]
 refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
 ·have:-1≤p.1/(p.1+u):=by rw [le_div_iff₀ hd]; linarith
  linarith [le_max_left (1:ℝ) C]
 ·have:p.1/(p.1+u)≤1:=by rw [CA hd]; linarith
  linarith [le_max_left (1:ℝ) C]
 ·have h1:|p.2/(p.1+u)|≤C:=by
   rw [abs_div,abs_of_pos hd,CA hd]; linarith
  have:=(abs_le.mp h1).1
  linarith [le_max_right (1:ℝ) C]
 ·have h1:|p.2/(p.1+u)|≤C:=by
   rw [abs_div,abs_of_pos hd,CA hd]; linarith
  have:=(abs_le.mp h1).2
  linarith [le_max_right (1:ℝ) C]
lemma dd {C u:ℝ} (hu:0<u) (t8:u≤1/2) (huC:u≤C/2):
  AC (0:Pt) (u ^ 2)⊆bk C u:=by
 intro p hp
 rw [Metric.mem_ball,fa] at hp
 simp only [Prod.fst_zero,Prod.snd_zero,sub_zero,max_lt_iff] at hp
 obtain ⟨h1,h2⟩:=hp
 obtain ⟨h1a,ya⟩:=abs_lt.mp h1
 simp only [bk,Cy]
 have hd:u/2≤p.1+u:=by nlinarith
 have hC0:0≤C:=by linarith
 have h3:=AE hd hC0
 have h4:u*u≤C/2*u:=CK huC hu.le
 constructor
 ·nlinarith
 ·nlinarith
lemma gY {u δ:ℝ} (hu:0<u) (t8:u≤1/2) (mI:2*u≤δ) {p:Pt}
  (hp:p∈AC (0:Pt) (u ^ 2)):i7 u p∈CI (0:Pt) δ:=by
 rw [Metric.mem_ball,fa] at hp
 simp only [Prod.fst_zero,Prod.snd_zero,sub_zero,max_lt_iff] at hp
 obtain ⟨h1,h2⟩:=hp
 obtain ⟨h1a,ya⟩:=abs_lt.mp h1
 have hd:u/2≤p.1+u:=by nlinarith
 have vw:0<p.1+u:=by linarith
 rw [Metric.mem_closedBall,fa]
 simp only [i7,Prod.fst_zero,Prod.snd_zero,sub_zero,max_le_iff]
 constructor
 ·rw [abs_div,abs_of_pos vw,CA vw]; nlinarith [Cz p.1]
 ·rw [abs_div,abs_of_pos vw,CA vw]; nlinarith [Cz p.2]
lemma kd {c C u:ℝ} (hc:0<c) (hC:0≤C) (hu:0<u) {p:Pt}
  (np:c<p.1) (nG:|p.2|<C*p.1):
  dist (i7 u p) ((1:ℝ),p.2/p.1)≤(1+C)*u/c:=by
 have hx:0<p.1:=hc.trans np
 have hd:0<p.1+u:=by linarith
 have hud:u/(p.1+u)≤u/c:=div_le_div_of_nonneg_left hu.le hc (by linarith)
 have xS:|p.2/p.1|≤C:=by
  rw [abs_div,abs_of_pos hx,CA hx]; linarith
 rw [fa]
 simp only [i7]
 have hb:(1+C)*u/c=u/c+C*(u/c):=by ring
 have mA:0≤u/c:=by positivity
 apply max_le
 ·have e:p.1/(p.1+u)-1=-(u/(p.1+u)):=by field_simp; ring
  rw [e,abs_neg,abs_of_nonneg (by positivity)]
  nlinarith
 ·have e:p.2/(p.1+u)-p.2/p.1=-(p.2/p.1)*(u/(p.1+u)):=by
   field_simp; ring
  rw [e,abs_mul,abs_neg,abs_of_nonneg (by positivity:0≤u/(p.1+u))]
  have:=mul_le_mul xS hud (by positivity) hC
  nlinarith
lemma gg {s:ℝ} (hs:s≠0) (z0:Pt):
  ∃ A:Pt ≃ᵃ[ℝ] Pt,A z0=0∧∀ p,(A p).1=s*(p.1-z0.1):=by
 have nU:s*1-0*0≠(0:ℝ):=by simpa using hs
 refine ⟨(bA s 0 0 1 nU).toAffineEquiv.trans
  (AffineEquiv.constVAdd ℝ Pt (-(s*z0.1),-z0.2)),?_,?_⟩
 ·simp only [AffineEquiv.trans_apply,LinearEquiv.coe_toAffineEquiv,aR,
   AffineEquiv.constVAdd_apply,vadd_eq_add]
  ext<;>simp
 ·intro p
  simp only [AffineEquiv.trans_apply,LinearEquiv.coe_toAffineEquiv,aR,
   AffineEquiv.constVAdd_apply,vadd_eq_add,Prod.fst_add]
  ring
lemma jy (ν:Me Pt) (mA:ν {p | 0<p.1}≠0):
  ∃ c C:ℝ,0<c∧0<C∧ν {p:Pt | c<p.1∧|p.2|<C*p.1}≠0:=by
 by_contra mR
 push Not at mR
 apply mA
 have my:{p:Pt | 0<p.1}⊆
   ⋃ m:ℕ,{p:Pt | 1/((m:ℝ)+1)<p.1∧|p.2|<((m:ℝ)+1)*p.1}:=by
  intro p hp
  simp only [Cy] at hp
  obtain ⟨m,hm⟩:=exists_nat_gt (max (1/p.1) (|p.2|/p.1))
  have h1:1/p.1< m+1:=by linarith [le_max_left (1/p.1) (|p.2|/p.1)]
  have h2:|p.2|/p.1< m+1:=by linarith [le_max_right (1/p.1) (|p.2|/p.1)]
  rw [mem_iUnion]
  refine ⟨m,?_⟩
  simp only [Cy]
  constructor
  ·rw [div_lt_iff₀ (by positivity)]
   rw [div_lt_iff₀ hp] at h1
   linarith
  ·rwa [div_lt_iff₀ hp] at h2
 exact CN my
  (measure_iUnion_null (fun m=>mR _ _ (by positivity) (by positivity)))
set_option maxHeartbeats 2000000 in
lemma g8 {k M:ℕ} (hk:4≤k) (hM:1≤M) (S:a6 k M)
  {μ:Pr Pt}
  (mw:Te (fun n=>ag id (S.P n) (S.nonempty n)) AB (𝓝 μ))
  (h0:(μ:Me Pt) {0}≠0)
  (mV:∀ L,IsLine L→aa (μ:Me Pt) L=0)
  (mA:aa (μ:Me Pt) {p | 0<p.1}≠0):False:=by
 set mN:Me Pt:=(μ:Me Pt) with hμm
 have hnaF:IsFiniteMeasure (aa mN):=by unfold aa; infer_instance
 obtain ⟨c,C,hc,hC,hB⟩:=jy _ mA
 set B:Set Pt:={p:Pt | c<p.1∧|p.2|<C*p.1} with hBdef
 have yE:IsOpen B:=(isOpen_lt continuous_const continuous_fst).inter
  (isOpen_lt (continuous_abs.comp continuous_snd) (continuous_const.mul continuous_fst))
 set a:ℝ:=(mN {0}).toReal with ha
 have pr:0<a:=ENNReal.toReal_pos h0 (Co _ _)
 obtain ⟨u,hu⟩:∃ u:ℕ→ℝ,u=fun m=>cX m*min 1 C:=⟨_,rfl⟩
 have pH:∀ m,0<u m:=fun m=>by
  rw [hu]; exact mul_pos (dg m) (lt_min one_pos hC)
 have huE:∀ m,u m≤cX m:=fun m=>by
  rw [hu]
  calc cX m*min 1 C≤cX m*1:=
        AE (min_le_left 1 C) (dg m).le
   _=cX m:=mul_one _
 have t8:∀ m,u m≤1/2:=fun m=>(huE m).trans (dO m)
 have huC:∀ m,u m≤C/2:=fun m=>by
  rw [hu]
  calc cX m*min 1 C≤1/2*C:=
        mul_le_mul (dO m) (min_le_right 1 C) (le_min zero_le_one hC.le) (by norm_num)
   _=C/2:=by ring
 have va:∀ ε>0,∀ᶠ m in AB,u m<ε:=fun ε hε=>
  (cU hε).mono fun m hm=>(huE m).trans_lt hm
 have ob:∀ m,∀ᶠ n in AB,
   a/2*(S.P n).card<af id (S.P n) (AC 0 (u m ^ 2)):=by
  intro m
  refine ah mw Metric.isOpen_ball ?_
  have h1:mN {0}≤ mN (AC 0 (u m ^ 2)):=
   measure_mono (singleton_subset_iff.mpr (Metric.mem_ball_self (by have:=pH m; positivity)))
  have h2:a≤(mN (AC 0 (u m ^ 2))).toReal:=
   ENNReal.toReal_mono (Co _ _) h1
  linarith
 obtain ⟨φ₁,pE,rd⟩:=extraction_forall_of_eventually ob
 have x9:∀ m,∃ h,aA (i7 (u m)) h (ds (u m)) dT:=
  fun m=>d8 (pH m)
 choose hinv vQ using x9
 obtain ⟨W,hW⟩:∃ W:ℕ→Fi Pt,
   W=fun m=>(S.P (φ₁ m)).filter (fun p=>p∈bk C (u m)):=⟨_,rfl⟩
 obtain ⟨W',qe⟩:∃ W':ℕ→Fi Pt,W'=fun m=>(W m).image (i7 (u m)):=⟨_,rfl⟩
 have mW:∀ m p,p∈W m↔p∈S.P (φ₁ m)∧p∈bk C (u m):=fun m p=>by
  rw [hW]; exact rq
 have oS:∀ m,(W m:Set Pt)⊆ds (u m):=fun m p hp=>
  eE (pH m) ((mW m p).mp hp).2
 have hinj:∀ m,InjOn (i7 (u m)) (W m):=fun m=>(vQ m).injOn.mono (oS m)
 have nk:∀ m,ak (S.P (φ₁ m)) (W m):=fun m=>
  ⟨fun p hp=>((mW m p).mp hp).1,bk C (u m),i4 C (u m),by
    ext p; simp only [Finset.mem_coe,mem_inter_iff,mW]⟩
 have oz:∀ m,(W' m).card=(W m).card:=fun m=>by
  rw [qe]; exact CR (hinj m)
 have hWQ:∀ m,(W m).card≤(S.P (φ₁ m)).card:=fun m=>by
  rw [hW]; exact Finset.card_filter_le _ _
 have zT:∀ m,af id (S.P (φ₁ m)) (AC 0 (u m ^ 2))≤(W m).card:=fun m=>by
  refine (cz id _ (dd (pH m) (t8 m) (huC m))).trans (le_of_eq ?_)
  rw [hW]; rfl
 have vT:∀ m,a/2*(S.P (φ₁ m)).card<(W m).card:=fun m=>
  lt_of_lt_of_le (rd m) (by exact_mod_cast zT m)
 have vu:∀ m,(W' m).Nonempty:=fun m=>by
  rw [← Finset.card_pos,oz]
  have h1:=vT m
  have:(0:ℝ)≤a/2*(S.P (φ₁ m)).card:=by positivity
  exact_mod_cast this.trans_lt h1
 have hW'F:∀ m,dU k M (W' m):=fun m=>by
  rw [qe]; exact (vQ m).gp (oS m) ((S.gF (φ₁ m)).b9 (nk m))
 have hW't:Te (fun m=>(W' m).card) AB AB:=by
  have hQt:Te (fun m=>(S.P (φ₁ m)).card) AB AB:=
   S.av.comp pE.tendsto_atTop
  refine tendsto_atTop.2 (fun b=>?_)
  filter_upwards [tendsto_atTop.1 hQt ⌈2*(b:ℝ)/a⌉₊] with m hm
  rw [oz]
  have h1:2*(b:ℝ)/a≤(S.P (φ₁ m)).card:=(Nat.le_ceil _).trans (by exact_mod_cast hm)
  rw [CA pr] at h1
  have h2:=vT m
  have:(b:ℝ)<(W m).card:=by nlinarith
  exact_mod_cast this.le
 let S':a6 k M:=⟨W',hW'F,vu,hW't⟩
 have BW:∀ m,∀ p∈W' m,id p∈square (max 1 C):=fun m p hp=>by
  rw [qe] at hp
  obtain ⟨q,hq,rfl⟩:=CD.mp hp
  exact jQ (pH m) ((mW m q).mp hq).2
 obtain ⟨φ₂,lam,nT,sm⟩:=an (fun _=>id) W' vu
  (K:=square (max 1 C)) (by unfold square; exact isCompact_Icc.prod isCompact_Icc) BW
 have Av:∀ δ>0,a/2≤((lam:Me Pt) (CI 0 δ)).toReal:=by
  intro δ mI
  refine aE sm Metric.isClosed_closedBall ?_
  filter_upwards [nT.tendsto_atTop.eventually (va (δ/2) (by positivity))] with n hn
  have h1:af id (S.P (φ₁ (φ₂ n))) (AC 0 (u (φ₂ n) ^ 2))≤
    af id (W' (φ₂ n)) (CI 0 δ):=by
   rw [qe]
   refine cJ (hinj (φ₂ n)) (fun p hp se=>⟨(mW _ p).mpr
    ⟨hp,dd (pH _) (t8 _) (huC _) se⟩,
    gY (pH _) (t8 _) (by linarith) se⟩)
  have h2:=rd (φ₂ n)
  have h3:(W' (φ₂ n)).card≤(S.P (φ₁ (φ₂ n))).card:=(oz _).trans_le (hWQ _)
  have h4:a/2*(W' (φ₂ n)).card≤a/2*(S.P (φ₁ (φ₂ n))).card:=
   AE (by exact_mod_cast h3) (by positivity)
  have h5:(af id (S.P (φ₁ (φ₂ n))) (AC 0 (u (φ₂ n) ^ 2)):ℝ)≤
    af id (W' (φ₂ n)) (CI 0 δ):=by exact_mod_cast h1
  linarith
 have nj:(lam:Me Pt) {0}≠0:=by
  have ht:=tendsto_measure_cthickening_of_isClosed (μ:=(lam:Me Pt))
   (s:={(0:Pt)}) ⟨1,one_pos,Co _ _⟩ isClosed_singleton
  have wK:ENNReal.ofReal (a/2)≤(lam:Me Pt) {0}:=by
   refine ge_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))) ?_
   filter_upwards [self_mem_nhdsWithin] with δ (mI:0<δ)
   rw [Metric.cthickening_singleton _ mI.le,
    ENNReal.ofReal_le_iff_le_toReal (Co _ _)]
   exact Av δ mI
  intro h
  rw [h] at wK
  have:0<ENNReal.ofReal (a/2):=ENNReal.ofReal_pos.mpr (by positivity)
  exact absurd wK (not_le.mpr this)
 set fB:Pt→Pt:=fun p=>((1:ℝ),p.2/p.1) with hfB
 have zy:Measurable fB:=measurable_const.prodMk (measurable_snd.div measurable_fst)
 have hfBc:ContinuousOn fB B:=continuousOn_const.prodMk
  (continuousOn_snd.div continuousOn_fst (fun p hp=>(hc.trans hp.1).ne'))
 have Af:∀ F:Set Pt,∀ δ:ℝ,0<δ→
   aa mN (fB ⁻¹' F∩B)≤(lam:Me Pt) (Metric.cthickening δ F):=by
  intro F δ mI
  set G:Set Pt:=B∩fB ⁻¹' Metric.thickening (δ/2) F with hG
  have vE:IsOpen G:=hfBc.isOpen_inter_preimage yE Metric.isOpen_thickening
  have h1:aa mN (fB ⁻¹' F∩B)≤ mN G:=by
   refine (measure_mono ?_).trans (Measure.le_iff'.mp (bx mN) G)
   rintro p ⟨hpF,uC⟩
   exact ⟨uC,Metric.self_subset_thickening (by positivity) F hpF⟩
  have h2:(mN G).toReal≤((lam:Me Pt) (Metric.cthickening δ F)).toReal:=by
   refine le_of_forall_lt_imp_le_of_dense (fun r hr=>?_)
   rcases lt_or_ge r 0 with nL | nL
   ·exact nL.le.trans ENNReal.toReal_nonneg
   refine aE sm Metric.isClosed_cthickening ?_
   have hevG:=(pE.comp nT).tendsto_atTop.eventually
    (ah mw vE hr)
   have hevu:=nT.tendsto_atTop.eventually
    (va (c*δ/(2*(1+C))) (by positivity))
   filter_upwards [hevG,hevu] with n hnG hnu
   simp only [Function.comp_apply] at hnG
   have h1:af id (S.P (φ₁ (φ₂ n))) G≤
     af id (W' (φ₂ n)) (Metric.cthickening δ F):=by
    rw [qe]
    refine cJ (hinj (φ₂ n)) (fun p hp zw=>?_)
    obtain ⟨uC,hpF⟩:p∈B∧fB p∈Metric.thickening (δ/2) F:=zw
    have Bs:=pH (φ₂ n)
    refine ⟨(mW _ p).mpr ⟨hp,?_⟩,?_⟩
    ·obtain ⟨np,nG⟩:=uC
     simp only [bk,Cy]
     constructor
     ·linarith
     ·nlinarith
    ·obtain ⟨z,hzF,hz⟩:=Metric.mem_thickening_iff.mp hpF
     have hd:=kd hc hC.le Bs uC.1 uC.2
     have sH:(1+C)*u (φ₂ n)/c≤δ/2:=by
      rw [CA hc]
      rw [lt_div_iff₀ (by positivity)] at hnu
      nlinarith
     apply Metric.thickening_subset_cthickening
     rw [Metric.mem_thickening_iff]
     refine ⟨z,hzF,?_⟩
     calc dist (i7 (u (φ₂ n)) p) z≤dist (i7 (u (φ₂ n)) p) ((1:ℝ),p.2/p.1)+dist ((1:ℝ),p.2/p.1) z:=
              dist_triangle _ _ _
      _<δ/2+δ/2:=add_lt_add_of_le_of_lt (hd.trans sH) hz
      _=δ:=by ring
   have h3:(W' (φ₂ n)).card≤(S.P (φ₁ (φ₂ n))).card:=(oz _).trans_le (hWQ _)
   have h4:r*(W' (φ₂ n)).card≤r*(S.P (φ₁ (φ₂ n))).card:=
    AE (by exact_mod_cast h3) nL
   have h5:(af id (S.P (φ₁ (φ₂ n))) G:ℝ)≤
     af id (W' (φ₂ n)) (Metric.cthickening δ F):=by exact_mod_cast h1
   linarith
  calc aa mN (fB ⁻¹' F∩B)≤ mN G:=h1
   _≤(lam:Me Pt) (Metric.cthickening δ F):=
    (ENNReal.toReal_le_toReal (Co _ _) (Co _ _)).mp h2
 set ρ:Me Pt:=((aa mN).restrict B).map fB with pb
 have u9:∀ F,MeasurableSet F→ρ F=aa mN (fB ⁻¹' F∩B):=fun F hF=>by
  rw [pb,Measure.map_apply zy hF,Measure.restrict_apply (zy hF)]
 have A2:∀ F,IsClosed F→ρ F≤(lam:Me Pt) F:=by
  intro F hF
  rw [u9 F hF.measurableSet]
  have ht:=tendsto_measure_cthickening_of_isClosed (μ:=(lam:Me Pt))
   ⟨1,one_pos,Co _ _⟩ hF
  refine ge_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))) ?_
  filter_upwards [self_mem_nhdsWithin] with δ (mI:0<δ)
  exact Af F δ mI
 have sD:∀ z,ρ {z}=0:=by
  intro z
  rw [u9 _ (measurableSet_singleton z)]
  refine CN ?_ (mV {p | -z.2*p.1+1*p.2=0} ⟨-z.2,1,0,by simp,rfl⟩)
  rintro p ⟨hpz,uC⟩
  have hx:p.1≠0:=(hc.trans uC.1).ne'
  have h2:p.2/p.1=z.2:=congrArg Prod.snd (show fB p=z from hpz)
  simp only [Cy]
  field_simp at h2
  linarith
 set Lv:Set Pt:={p | p.1=1} with hLv
 have hLvl:IsLine Lv:=⟨1,0,1,by simp,by ext p; simp [hLv]⟩
 have xH:IsClosed Lv:=isClosed_eq continuous_fst continuous_const
 have hρL:ρ Lvᶜ=0:=by
  rw [u9 _ xH.measurableSet.compl]
  convert measure_empty (μ:=aa mN)
  ext p
  simp [hfB,hLv]
 have hρU:ρ univ≠0:=by
  rw [u9 _ MeasurableSet.univ,preimage_univ,univ_inter]
  exact hB
 set N:Set Pt:={z | (lam:Me Pt) {z}=0} with hN
 have rW:MeasurableSet N:=au _
 have hNc:Nᶜ.Countable:=by
  have:Nᶜ={z | 0<(lam:Me Pt) {z}}:=by
   ext z; simp [hN,pos_iff_ne_zero]
  rw [this]
  exact Measure.countable_meas_pos_of_disjoint_iUnion (fun z=>measurableSet_singleton z)
   (fun x y qB=>Set.disjoint_singleton.mpr qB)
 have hρsing:NullSingletonClass ρ:=⟨sD⟩
 have hρN:ρ Nᶜ=0:=hNc.measure_zero ρ
 have Ac:ρ univ≤ρ (Lv∩N):=by
  calc ρ univ≤ρ (Lv∩N)+ρ (Lv∩N)ᶜ:=measure_univ_le_add_compl _
   _≤ρ (Lv∩N)+(ρ Lvᶜ+ρ Nᶜ):=by
        gcongr
        rw [compl_inter]
        exact measure_union_le _ _
   _=ρ (Lv∩N):=by rw [hρL,hρN]; simp
 have hreg:ρ (Lv∩N)≤(lam:Me Pt) (Lv∩N):=by
  by_contra mF
  push Not at mF
  obtain ⟨K,hKE,BQ,hK⟩:=
   (xH.measurableSet.inter rW).exists_lt_isClosed_of_ne_top (Co ρ _) mF
  exact absurd ((A2 K BQ).trans (measure_mono hKE)) (not_le.mpr hK)
 have xZ:aa (lam:Me Pt) Lv≠0:=by
  unfold aa
  rw [Measure.restrict_apply xH.measurableSet]
  intro h
  exact hρU (nonpos_iff_eq_zero.mp (Ac.trans (hreg.trans h.le)))
 have hS'':=bQ hk hM (S'.comp φ₂ nT) (max 1 C)
  (fun n p hp=>BW (φ₂ n) p hp) sm hLvl xZ
 apply nj
 refine CN (fun z hz=>?_) hS''
 rw [mem_singleton_iff] at hz
 subst hz
 simp [hLv]
end j3
open j3
lemma la {k M:ℕ} (hk:4≤k) (hM:1≤M) (S:a6 k M) (R:ℝ)
  (p5:∀ n,(S.P n:Set Pt)⊆square R) {μ:Pr Pt}
  (mw:Te (fun n=>ag id (S.P n) (S.nonempty n)) AB (𝓝 μ))
  (vU:aa (μ:Me Pt)≠0):
  (∃ L,IsLine L∧(μ:Me Pt) Lᶜ=0)∨cw (μ:Me Pt):=by
 by_contra mR
 rw [not_or] at mR
 obtain ⟨hnl,o1⟩:=mR
 have mV:∀ L,IsLine L→aa (μ:Me Pt) L=0:=fun L hL=>by
  by_contra h
  exact hnl ⟨L,hL,bQ hk hM S R p5 mw hL h⟩
 obtain ⟨z0,rC⟩:∃ z0,(μ:Me Pt) {z0}≠0:=by
  unfold cw at o1
  push Not at o1
  exact o1
 have hV:=mV {p | p.1=z0.1} ⟨1,0,z0.1,by simp,by ext p; simp⟩
 have BZ:∃ s:ℝ,s≠0∧
   aa (μ:Me Pt) {p | 0<s*(p.1-z0.1)}≠0:=by
  by_contra h
  push Not at h
  have h1:=h 1 one_ne_zero
  have h2:=h (-1) (by norm_num)
  apply vU
  rw [← Measure.measure_univ_eq_zero]
  refine CN (fun p _=>?_) (measure_union_null (measure_union_null h1 h2) hV)
  simp only [mem_union,Cy]
  rcases lt_trichotomy p.1 z0.1 with mF | heq | xr
  ·left; right; linarith
  ·right; exact heq
  ·left; left; linarith
 obtain ⟨s,hs,hspos⟩:=BZ
 obtain ⟨A,vG,hA1⟩:=gg hs z0
 have pB:Continuous A:=AffineMap.continuous_of_finiteDimensional (A:Pt →ᵃ[ℝ] Pt)
 have yx:Measurable A:=pB.measurable
 have mY:Te (fun n=>ag id ((S.image A).P n) ((S.image A).nonempty n))
   AB (𝓝 (μ.map yx.aemeasurable)):=by
  have:=aH mw pB
  refine this.congr (fun n=>?_)
  exact (aU id A.injective.injOn (S.nonempty n)
   ((S.image A).nonempty n)).symm
 refine g8 hk hM (S.image A) mY ?_ ?_ ?_
 ·rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply yx (measurableSet_singleton 0)]
  have:A ⁻¹' {0}={z0}:=by
   ext p
   simp only [mem_preimage,mem_singleton_iff]
   constructor
   ·intro h; exact A.injective (h.trans vG.symm)
   ·rintro rfl; exact vG
  rwa [this]
 ·intro L hL
  rw [ProbabilityMeasure.toMeasure_map,
   cn _ yx A.injective hL.isClosed.measurableSet]
  exact mV _ (jJ A hL)
 ·rw [ProbabilityMeasure.toMeasure_map,cn _ yx A.injective
   (isOpen_lt continuous_const continuous_fst).measurableSet]
  have:A ⁻¹' {p:Pt | 0<p.1}={p | 0<s*(p.1-z0.1)}:=by
   ext p
   simp [hA1]
  rwa [this]
end aW
end
section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace aW
open scoped Classical
namespace eo
lemma iJ {s t H:ℝ} {p q z:Pt} (np:p.1∈Icc (0:ℝ) 1)
  (sJ:q.1∈Icc (0:ℝ) 1) (oI:z.1∈Icc (0:ℝ) 1) (hp:|p.2-s*p.1-t|≤H)
  (hq:|q.2-s*q.1-t|≤H) (hz:|z.2-s*z.1-t|≤H):
  |(z.2-q.2)*(p.1-q.1)-(p.2-q.2)*(z.1-q.1)|≤4*H:=by
 have e:(z.2-q.2)*(p.1-q.1)-(p.2-q.2)*(z.1-q.1)=
   ((z.2 - s * z.1 - t) - (q.2 - s * q.1 - t)) * (p.1 - q.1) -
     ((p.2-s*p.1-t)-(q.2-s*q.1-t))*(z.1-q.1):=by ring
 rw [e]
 obtain ⟨hp1a,hp1b⟩:=np
 obtain ⟨hq1a,hq1b⟩:=sJ
 obtain ⟨hz1a,hz1b⟩:=oI
 have h1:|p.1-q.1|≤1:=abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
 have h2:|z.1-q.1|≤1:=abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
 have h3:|(z.2-s*z.1-t)-(q.2-s*q.1-t)|≤2*H:=
  (abs_sub _ _).trans (by linarith)
 have h4:|(p.2-s*p.1-t)-(q.2-s*q.1-t)|≤2*H:=
  (abs_sub _ _).trans (by linarith)
 calc _≤|((z.2-s*z.1-t)-(q.2-s*q.1-t))*(p.1-q.1)|+
       |((p.2-s*p.1-t)-(q.2-s*q.1-t))*(z.1-q.1)|:=abs_sub _ _
  _=|(z.2-s*z.1-t)-(q.2-s*q.1-t)| *|p.1-q.1|+
       |(p.2-s*p.1-t)-(q.2-s*q.1-t)| *|z.1-q.1|:=by rw [abs_mul,abs_mul]
  _≤2*H*1+2*H*1:=by
       have hH:0≤H:=(Cz _).trans hp
       exact add_le_add (mul_le_mul h3 h1 (Cz _) (by linarith))
        (mul_le_mul h4 h2 (Cz _) (by linarith))
  _=4*H:=by ring
lemma fx {k:ℕ} (hk:2≤k) {P T:Fi Pt} (hP:ao k P)
  (yp:T⊆P) (hT:k≤T.card):
  ∃ p∈T,∃ q∈T,∃ z∈T,(z.2-q.2)*(p.1-q.1)-(p.2-q.2)*(z.1-q.1)≠0:=by
 by_contra h
 push Not at h
 obtain ⟨p,hp,q,hq,hpq⟩:=Finset.one_lt_card.mp (by omega:1<T.card)
 have my:(T:Set Pt)⊆line[ℝ,q,p]:=fun z hz=>en hpq (h p hp q hq z hz)
 have:=dv hP yp (aK my)
 omega
noncomputable def ie (w:Pt×Pt×Pt):ℝ:=
 |(w.2.2.2-w.2.1.2)*(w.1.1-w.2.1.1)-(w.1.2-w.2.1.2)*(w.2.2.1-w.2.1.1)|
lemma i6 {k:ℕ} (hk:2≤k) {P:Fi Pt} (hP:ao k P)
  (hx:∀ p∈P,p.1∈Icc (0:ℝ) 1) {δ:ℝ} (pe:0≤δ)
  (nJ:(k:ℝ)≤(1-δ)*P.card):
  ∃ s t H:ℝ,0<H∧
   (1-δ)*P.card≤(P.filter (fun p=>|p.2-s*p.1-t|≤H)).card∧
   ∀ s' t':ℝ,
    ((P.filter (fun p=>|p.2-s'*p.1-t'|≤H/2)).card:ℝ)<(1-δ)*P.card:=by
 have hPk:k≤P.card:=by
  have:(1-δ)*(P.card:ℝ)≤P.card:=by nlinarith [(Cw P.card:(0:ℝ)≤_)]
  exact_mod_cast nJ.trans this
 set Tr:=(P ×ˢ P ×ˢ P).filter (fun w=>ie w≠0) with zU
 have sM:∀ p∈P,∀ q∈P,∀ z∈P,
   (z.2-q.2)*(p.1-q.1)-(p.2-q.2)*(z.1-q.1)≠0→(p,q,z)∈Tr:=by
  intro p hp q hq z hz mC
  rw [zU,rq]
  refine ⟨by simp [hp,hq,hz],?_⟩
  simp only [ie,ne_eq,abs_eq_zero]
  exact mC
 have zo:Tr.Nonempty:=by
  obtain ⟨p,hp,q,hq,z,hz,mC⟩:=fx hk hP (subset_refl P) hPk
  exact ⟨_,sM p hp q hq z hz mC⟩
 obtain ⟨w0,t5,m5⟩:=Tr.exists_min_image ie zo
 have hD:0< ie w0:=by
  have:=(rq.mp t5).2
  exact lt_of_le_of_ne (Cz _) (Ne.symm this)
 set Fe:Set ℝ:={H | 0≤H∧∃ s t:ℝ,
  (1-δ)*P.card≤(P.filter (fun p=>|p.2-s*p.1-t|≤H)).card} with hFe
 have nA:∀ H∈Fe,ie w0/4≤H:=by
  rintro H ⟨-,s,t,uO⟩
  have hT:k≤(P.filter (fun p=>|p.2-s*p.1-t|≤H)).card:=by
   exact_mod_cast nJ.trans uO
  obtain ⟨p,hp,q,hq,z,hz,mC⟩:=fx hk hP (CM _ _) hT
  obtain ⟨nb,wa⟩:=rq.mp hp
  obtain ⟨hqP,hqs⟩:=rq.mp hq
  obtain ⟨hzP,hzs⟩:=rq.mp hz
  have h1:=m5 _ (sM p nb q hqP z hzP mC)
  have h2:=iJ (hx p nb) (hx q hqP) (hx z hzP) wa hqs hzs
  simp only [ie] at h1 ⊢
  linarith
 have mC:Fe.Nonempty:=by
  refine ⟨∑ p∈P,|p.2|,Finset.sum_nonneg (fun p _=>Cz _),0,0,?_⟩
  have:P.filter (fun p=>|p.2-0*p.1-0|≤∑ p∈P,|p.2|)=P:=by
   apply Finset.filter_true_of_mem
   intro p hp
   simp only [zero_mul,sub_zero]
   exact Finset.single_le_sum (f:=fun p:Pt=>|p.2|) (fun p _=>Cz _) hp
  rw [this]
  nlinarith [(Cw P.card:(0:ℝ)≤_)]
 have uz:BddBelow Fe:=⟨0,fun H hH=>hH.1⟩
 have nY:ie w0/4≤ sInf Fe:=le_csInf mC nA
 obtain ⟨H,Ao,hHlt⟩:=exists_lt_of_csInf_lt mC
  (by linarith:sInf Fe<2*sInf Fe)
 have y6:0<H:=by linarith [nA H Ao]
 obtain ⟨-,s,t,uO⟩:=Ao
 refine ⟨s,t,H,y6,uO,fun s' t'=>?_⟩
 by_contra mR
 push Not at mR
 have:sInf Fe≤H/2:=csInf_le uz ⟨by linarith,s',t',mR⟩
 linarith
noncomputable def jY (s t H:ℝ) (hH:H≠0):Pt ≃ᵃ[ℝ] Pt:=
 (bA 1 0 (-s/H) (1/H) (by simpa using hH)).toAffineEquiv.trans
   (AffineEquiv.constVAdd ℝ Pt ((0:ℝ),-t/H))
lemma kb (s t H:ℝ) (hH:H≠0) (p:Pt):
  jY s t H hH p=(p.1,(p.2-s*p.1-t)/H):=by
 simp only [jY,AffineEquiv.trans_apply,LinearEquiv.coe_toAffineEquiv,aR,
  AffineEquiv.constVAdd_apply,vadd_eq_add]
 ext
 ·simp
 ·simp only [Prod.snd_add]
  field_simp
  ring
lemma kX (s t H:ℝ):Convex ℝ {p:Pt | |p.2-s*p.1-t|≤H}:=by
 intro p hp q hq a b ha hb hab
 simp only [Cy,abs_le] at hp hq ⊢
 simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,CF]
 have e1:a*t+b*t=t:=by rw [← add_mul,hab,one_mul]
 have e2:a*H+b*H=H:=by rw [← add_mul,hab,one_mul]
 constructor
 ·nlinarith [AE hp.1 ha,AE hq.1 hb]
 ·nlinarith [AE hp.2 ha,AE hq.2 hb]
lemma eZ {α:Type*} (f:Pt→α) (P:Fi Pt) (s:Set α)
  (Q:Pt→Prop) [DecidablePred Q] (h:∀ p∈P,f p∈s→Q p):
  af f P s≤(P.filter Q).card:=by
 unfold af
 refine AP (fun p hp=>?_)
 simp only [rq] at hp ⊢
 exact ⟨hp.1,h p hp.1 hp.2⟩
lemma bB {α:Type*} [MeasurableSpace α] (μ:Pr α) {s:Set α}
  (hs:MeasurableSet s):((μ:Me α) s).toReal+((μ:Me α) sᶜ).toReal=1:=by
 rw [← ENNReal.toReal_add (Co _ _) (Co _ _),
  measure_add_measure_compl hs,measure_univ,ENNReal.toReal_one]
set_option maxHeartbeats 4000000 in
lemma d4 {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) (S : a6 k M)
  (hx:∀ n,∀ p∈S.P n,p.1∈Icc (0:ℝ) 1) {ν:Pr ℝ}
  (mw:Te (fun n=>ag Prod.fst (S.P n) (S.nonempty n)) AB (𝓝 ν))
  {δ:ℝ} (mI:0<δ) (pM:2*δ<(aa (ν:Me ℝ) univ).toReal)
  (nJ:∀ n,(k:ℝ)≤(1-δ)*(S.P n).card):
  (∀ t,((ν:Me ℝ) {t}).toReal≤δ)∧
  ∃ (φ:ℕ→ℕ) (W:ℕ→Fi Pt) (A:ℕ→Pt ≃ᵃ[ℝ] Pt)
   (μ:Pr Pt) (hW:∀ n,(W n).Nonempty),
   StrictMono φ∧(∀ n,ak (S.P (φ n)) (W n))∧
   (∀ n,(1-δ)*(S.P (φ n)).card≤(W n).card)∧
   (∀ n,((W n).image (A n):Set Pt)⊆square 1)∧
   Te (fun n=>ag (A n) (W n) (hW n)) AB (𝓝 μ)∧
   ∀ L,IsLine L→(μ:Me Pt) L=0:=by
 set vz:Me ℝ:=(ν:Me ℝ) with hνm
 set N:Set ℝ:={t | vz {t}=0} with hN
 have rW:MeasurableSet N:=au vz
 have haN:(aa vz univ).toReal=(vz N).toReal:=by
  unfold aa; rw [Measure.restrict_apply_univ]
 have pG:δ<1/2:=by
  have h1:(vz N).toReal≤1:=by
   rw [← bB ν rW]; linarith [ENNReal.toReal_nonneg (a:=vz Nᶜ)]
  linarith
 have nQ:=fun n=>i6 (by omega:2≤k) (S.gF n).1 (hx n) mI.le (nJ n)
 choose s t H hH hHin zO using nQ
 obtain ⟨A,zC⟩:∃ A:ℕ→Pt ≃ᵃ[ℝ] Pt,
   A=fun n=>jY (s n) (t n) (H n) (hH n).ne':=⟨_,rfl⟩
 have hA:∀ n p,A n p=(p.1,(p.2-s n*p.1-t n)/H n):=fun n p=>by
  rw [zC]; exact kb _ _ _ _ p
 obtain ⟨W,nm⟩:∃ W:ℕ→Fi Pt,
   W=fun n=>(S.P n).filter (fun p=>|p.2-s n*p.1-t n|≤H n):=⟨_,rfl⟩
 have mW:∀ n p,p∈W n↔p∈S.P n∧|p.2-s n*p.1-t n|≤H n:=fun n p=>by
  rw [nm]; exact rq
 have oS:∀ n,W n⊆S.P n:=fun n p hp=>((mW n p).mp hp).1
 have ng:∀ n,(1-δ)*(S.P n).card≤(W n).card:=fun n=>by rw [nm]; exact hHin n
 have qg:∀ n,(0:ℝ)<(S.P n).card:=fun n=>by exact_mod_cast (S.nonempty n).card_pos
 have q0:∀ n,(W n).Nonempty:=fun n=>by
  rw [← Finset.card_pos]
  have h1:=ng n
  have h2:=qg n
  have:(0:ℝ)<(W n).card:=by nlinarith
  exact_mod_cast this
 have nk:∀ n,ak (S.P n) (W n):=fun n=>
  ⟨oS n,{p:Pt | |p.2-s n*p.1-t n|≤H n},kX _ _ _,by
    ext p; simp only [Finset.mem_coe,mem_inter_iff,mW,Cy]⟩
 have s0:∀ n,∀ p∈W n,A n p∈square 1:=fun n p hp=>by
  obtain ⟨nb,wa⟩:=(mW n p).mp hp
  obtain ⟨h1,h2⟩:=hx n p nb
  rw [hA]
  simp only [square,mem_prod,mem_Icc]
  refine ⟨⟨by linarith,h2⟩,?_⟩
  rw [← abs_le,abs_div,abs_of_pos (hH n),div_le_one (hH n)]
  exact wa
 obtain ⟨φ₁,lam,pE,sm⟩:=an (fun n=>bG∘A n) S.P
  S.nonempty (K:=Icc (0:ℝ) 1 ×ˢ (univ:Set ER)) (isCompact_Icc.prod isCompact_univ)
  (fun n p hp=>⟨by simp only [Function.comp_apply,bG,hA]; exact hx n p hp,mem_univ _⟩)
 obtain ⟨β,hβI,φ₂,nT,nF⟩:=(isCompact_Icc (a:=(0:ℝ)) (b:=1)).tendsto_subseq
  (x:=fun n=>((W (φ₁ n)).card:ℝ)/(S.P (φ₁ n)).card) (fun n=>
    ⟨by positivity,(div_le_one (qg _)).mpr (by exact_mod_cast AP (oS _))⟩)
 obtain ⟨zG,μ,qI,og⟩:=an (fun n=>⇑(A (φ₁ (φ₂ n))))
  (fun n=>W (φ₁ (φ₂ n))) (fun n=>q0 _) (i9 1) (fun n p hp=>s0 _ p hp)
 obtain ⟨ψ,od⟩:∃ ψ:ℕ→ℕ,ψ=fun n=>φ₁ (φ₂ (zG n)):=⟨_,rfl⟩
 have uS:StrictMono ψ:=by rw [od]; exact pE.comp (nT.comp qI)
 have q5:Te (fun n=>ag (bG∘A (ψ n)) (S.P (ψ n)) (S.nonempty _)) AB
   (𝓝 lam):=by
  rw [od]; exact sm.comp (nT.comp qI).tendsto_atTop
 have tz:Te (fun n=>((W (ψ n)).card:ℝ)/(S.P (ψ n)).card) AB (𝓝 β):=by
  rw [od]; exact nF.comp qI.tendsto_atTop
 have zm:Te (fun n=>ag Prod.fst (S.P (ψ n)) (S.nonempty _)) AB (𝓝 ν):=
  mw.comp uS.tendsto_atTop
 have rm:Te (fun n=>ag (A (ψ n)) (W (ψ n)) (q0 _)) AB (𝓝 μ):=by
  rw [od]; exact og
 have hβ1:1-δ≤β:=ge_of_tendsto tz (Eventually.of_forall fun n=>
  (le_div_iff₀ (qg _)).mpr (ng _))
 have hβpos:0<β:=by linarith
 set mN:Me Pt:=(μ:Me Pt) with hμm
 have hμx:Te (fun n=>ag Prod.fst (W (ψ n)) (q0 _)) AB
   (𝓝 (μ.map measurable_fst.aemeasurable)):=by
  refine (aH rm continuous_fst).congr (fun n=>?_)
  congr 1
  funext p
  simp only [Function.comp_apply,hA]
 have zH:∀ E,MeasurableSet E→
   (((μ.map measurable_fst.aemeasurable:Pr ℝ):Me ℝ) E)=mN (Prod.fst ⁻¹' E):=
  fun E hE=>by rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply measurable_fst hE]
 have sP:∀ E,MeasurableSet E→
   β*(mN (Prod.fst ⁻¹' E)).toReal≤(vz E).toReal:=fun E hE=>by
  rw [← zH E hE]
  exact cH (fun n=>oS (ψ n)) hμx zm tz hE
 have AQ:Te (fun n=>ag (bG∘A (ψ n)) (W (ψ n)) (q0 _)) AB
   (𝓝 (μ.map cS.measurable.aemeasurable)):=aH rm cS
 have xM:∀ E,MeasurableSet E→
   β*(mN (bG ⁻¹' E)).toReal≤((lam:Me (ℝ×ER)) E).toReal:=fun E hE=>by
  have:=cH (fun n=>oS (ψ n)) AQ q5 tz hE
  rwa [ProbabilityMeasure.toMeasure_map,Measure.map_apply cS.measurable hE]
   at this
 have Bx:∀ x:ℝ,x∈N→mN (Prod.fst ⁻¹' {x})=0:=by
  intro x hxN
  have h:=sP {x} (measurableSet_singleton x)
  rw [show vz {x}=0 from hxN,ENNReal.toReal_zero] at h
  have h0:(mN (Prod.fst ⁻¹' {x})).toReal=0:=
   le_antisymm (by nlinarith [ENNReal.toReal_nonneg (a:=mN (Prod.fst ⁻¹' {x}))])
    ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (Co _ _)
 have By:0<(mN (Prod.fst ⁻¹' N)).toReal:=by
  have e1:=bB ν rW
  have e2:=bB μ (measurable_fst rW)
  have h1:=sP Nᶜ rW.compl
  rw [preimage_compl] at h1
  by_contra hle
  push Not at hle
  have:(mN (Prod.fst ⁻¹' N)).toReal=0:=le_antisymm hle ENNReal.toReal_nonneg
  rw [haN] at pM
  nlinarith
 have hF3:aa mN univ≠0:=by
  unfold aa
  rw [Measure.restrict_apply_univ]
  intro h
  have my:Prod.fst ⁻¹' N⊆{z:Pt | mN {z}=0}:=by
   intro z hz
   exact CN (fun w hw=>by
    rw [mem_singleton_iff] at hw; subst hw; exact mem_singleton _) (Bx z.1 hz)
  have:=CN my h
  rw [this,ENNReal.toReal_zero] at By
  exact lt_irrefl _ By
 let SP:a6 k M:=S.l8 ψ uS (fun n=>A (ψ n))
 let SW:a6 k M:={
  P:=fun n=>(W (ψ n)).image (A (ψ n))
  gF:=fun n=>aL _ ((S.gF _).b9 (nk _))
  nonempty:=fun n=>(q0 _).image _
  av:=by
   refine a9 (by linarith:(0:ℝ)<1-δ)
    (S.av.comp uS.tendsto_atTop) (fun n=>?_)
   rw [Finset.card_image_of_injective _ (A _).injective]
   exact ng _ }
 have vI:Te (fun n=>ag id (SW.P n) (SW.nonempty n)) AB (𝓝 μ):=
  rm.congr (fun n=>(aU id (A (ψ n)).injective.injOn (q0 _) _).symm)
 have Cu:Te (fun n=>ag bG (SP.P n) (SP.nonempty n)) AB (𝓝 lam):=
  q5.congr (fun n=>(aU bG (A (ψ n)).injective.injOn (S.nonempty _) _).symm)
 have Cv:∀ n,(SW.P n:Set Pt)⊆square 1:=fun n z hz=>by
  obtain ⟨p,hp,rfl⟩:=CD.mp hz
  exact s0 _ p hp
 have hxP:∀ n,∀ p∈SP.P n,p.1∈Icc (0:ℝ) 1:=fun n z hz=>by
  obtain ⟨p,hp,rfl⟩:=CD.mp hz
  rw [hA]; exact hx _ p hp
 have hF4:∀ L,IsLine L→aa mN L=0:=by
  intro L hL
  by_contra A5
  have nC:=bQ hk hM SW 1 Cv vI hL A5
  obtain ⟨a',b',c',hab,vK⟩:=hL
  by_cases hb:b'=0
  ·
   have ou:a'≠0:=by rintro rfl; exact hab (by rw [hb])
   set x0:=c'/a'
   have hLx:L=Prod.fst ⁻¹' {x0}:=by
    rw [vK]; ext p
    simp only [Cy,hb,zero_mul,add_zero,mem_preimage,mem_singleton_iff,x0]
    constructor
    ·intro h; field_simp; linarith
    ·intro h; rw [h]; field_simp
   have hx0:x0∉N:=by
    intro hx0N
    have h1:=Bx x0 hx0N
    have h2:mN univ=0:=by
     have:mN univ≤ mN L+mN Lᶜ:=measure_univ_le_add_compl L
     rw [nC,add_zero,hLx,h1] at this
     exact le_antisymm this zero_le
    simp [mN] at h2
   have Ad:Prod.fst ⁻¹' N⊆Lᶜ:=by
    intro z hz ys
    rw [hLx] at ys
    simp only [mem_preimage,mem_singleton_iff] at ys
    exact hx0 (ys ▸ hz)
   have:=CN Ad nC
   rw [this,ENNReal.toReal_zero] at By
   exact lt_irrefl _ By
  ·
   set g1:=-a'/b'
   set g0:=c'/b'
   have hLg:∀ p:Pt,p∈L↔p.2=g1*p.1+g0:=by
    intro p
    rw [vK]
    simp only [Cy,g1,g0]
    constructor
    ·intro h; field_simp; linarith
    ·intro h; rw [h]; field_simp; ring
   set G:Set (ℝ×ER):={z | z.2=((g1*z.1+g0:ℝ):ER)} with hG
   have r6:IsClosed G:=isClosed_eq continuous_snd
    (continuous_coe_real_ereal.comp (by fun_prop))
   have zP:bG ⁻¹' G=L:=by
    ext p
    simp only [hG,mem_preimage,Cy,bG,EReal.coe_eq_coe_iff]
    exact (hLg p).symm
   set Nl:Set (ℝ×ER):={z | (lam:Me (ℝ×ER)) {z}=0} with hNl
   have hNlm:MeasurableSet Nl:=au _
   have hNlc:Nlᶜ.Countable:=by
    have:Nlᶜ={z | 0<(lam:Me (ℝ×ER)) {z}}:=by
     ext z; simp [hNl,pos_iff_ne_zero]
    rw [this]
    exact Measure.countable_meas_pos_of_disjoint_iUnion
     (fun z=>measurableSet_singleton z) (fun x y qB=>Set.disjoint_singleton.mpr qB)
   have hnaF:IsFiniteMeasure (aa mN):=by unfold aa; infer_instance
   have oo:NullSingletonClass (aa mN):=
    ⟨fun z=>c6 mN z⟩
   have tI:aa mN (bG ⁻¹' Nlᶜ)=0:=
    (hNlc.preimage (fun p q hpq=>by
      simp only [bG,Prod.mk.injEq,EReal.coe_eq_coe_iff] at hpq
      exact Prod.ext hpq.1 hpq.2)).measure_zero _
   have yw:aa mN L≤ mN (bG ⁻¹' (G∩Nl)):=by
    rw [preimage_inter,zP]
    calc aa mN L≤aa mN (L∩bG ⁻¹' Nl)+
          aa mN (bG ⁻¹' Nlᶜ):=by
          refine (measure_mono (fun p hp=>?_)).trans (measure_union_le _ _)
          by_cases hpN:bG p∈Nl
          ·exact Or.inl ⟨hp,hpN⟩
          ·exact Or.inr hpN
     _=aa mN (L∩bG ⁻¹' Nl):=by rw [tI,add_zero]
     _≤ mN (L∩bG ⁻¹' Nl):=Measure.le_iff'.mp (bx mN) _
   have hc3:=xM (G∩Nl) (r6.measurableSet.inter hNlm)
   have mA:0<(aa mN L).toReal:=
    ENNReal.toReal_pos A5 (Co _ _)
   have hc4:(aa mN L).toReal≤(mN (bG ⁻¹' (G∩Nl))).toReal:=
    ENNReal.toReal_mono (Co _ _) yw
   have hGna:aa (lam:Me (ℝ×ER))
     {z | z.2=((g1*z.1+g0:ℝ):ER)}≠0:=by
    unfold aa
    rw [Measure.restrict_apply r6.measurableSet]
    intro h0
    rw [show {z:ℝ×ER | z.2=((g1*z.1+g0:ℝ):ER)}∩
     {z | (lam:Me (ℝ×ER)) {z}=0}=G∩Nl from rfl,h0,
     ENNReal.toReal_zero] at hc3
    nlinarith
   have AD:=iK hk hM SP hxP Cu g1 g0 hGna
   set O:Set (ℝ×ER):={z | (((g1*z.1+g0-1/2:ℝ)):ER)<z.2∧
    z.2<(((g1*z.1+g0+1/2:ℝ)):ER)} with hO
   have hOo:IsOpen O:=by
    refine (isOpen_lt (continuous_coe_real_ereal.comp (by fun_prop)) continuous_snd).inter
     (isOpen_lt continuous_snd (continuous_coe_real_ereal.comp (by fun_prop)))
   have zv:((lam:Me (ℝ×ER)) O).toReal=1:=by
    have my:Oᶜ⊆{z | z.2≠((g1*z.1+g0:ℝ):ER)}:=by
     intro z hz hzG
     apply hz
     simp only [hO,Cy]
     rw [hzG]
     exact ⟨EReal.coe_lt_coe_iff.mpr (by linarith),
      EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    have h0:=CN my AD
    have e:=bB lam hOo.measurableSet
    rw [h0,ENNReal.toReal_zero,add_zero] at e
    exact e
   have ob:=ah q5 hOo
    (show 1-δ<((lam:Me (ℝ×ER)) O).toReal by rw [zv]; linarith)
   obtain ⟨n,hn⟩:=ob.exists
   have mG:af (bG∘A (ψ n)) (S.P (ψ n)) O≤
     ((S.P (ψ n)).filter (fun p => |p.2 - (s (ψ n) + H (ψ n) * g1) * p.1 -
       (t (ψ n)+H (ψ n)*g0)|≤H (ψ n)/2)).card:=by
    refine eZ _ _ _ _ (fun p nb hpO=>?_)
    simp only [Function.comp_apply,hA,bG,hO,Cy,
     EReal.coe_lt_coe_iff] at hpO
    obtain ⟨h1,h2⟩:=hpO
    have hHn:=hH (ψ n)
    have hY:H (ψ n)*((p.2-s (ψ n)*p.1-t (ψ n))/H (ψ n))=
      p.2-s (ψ n)*p.1-t (ψ n):=mul_div_cancel₀ _ hHn.ne'
    have qC:=mul_lt_mul_of_pos_left h1 hHn
    have vS:=mul_lt_mul_of_pos_left h2 hHn
    rw [abs_le]
    constructor<;>nlinarith
   have:=zO (ψ n) (s (ψ n)+H (ψ n)*g1) (t (ψ n)+H (ψ n)*g0)
   have ud:(af (bG∘A (ψ n)) (S.P (ψ n)) O:ℝ)≤
     ((S.P (ψ n)).filter (fun p => |p.2 - (s (ψ n) + H (ψ n) * g1) * p.1 -
       (t (ψ n)+H (ψ n)*g0)|≤H (ψ n)/2)).card:=by exact_mod_cast mG
   linarith
 have hF5:¬ ∃ L,IsLine L∧mN Lᶜ=0:=by
  rintro ⟨L,hL,hLc⟩
  apply hF3
  have h1:aa mN Lᶜ=0:=
   CN (fun _ h=>h) (le_antisymm
    ((Measure.le_iff'.mp (bx mN) _).trans (le_of_eq hLc)) zero_le)
  exact le_antisymm ((measure_univ_le_add_compl L).trans (by rw [hF4 L hL,h1,add_zero]))
   zero_le
 have hF6:cw mN:=by
  rcases la hk hM SW 1 Cv vI (fun h=>hF3 (by rw [h]; rfl)) with h | h
  ·exact absurd h hF5
  ·exact h
 have hF7:∀ L,IsLine L→mN L=0:=by
  intro L hL
  have:=hF4 L hL
  unfold aa at this
  have nR:{z:Pt | mN {z}=0}=univ:=by
   ext z; simp only [Cy,mem_univ,iff_true]; exact hF6 z
  rwa [nR,Measure.restrict_univ] at this
 refine ⟨fun x0=>?_,ψ,fun n=>W (ψ n),fun n=>A (ψ n),μ,fun n=>q0 _,uS,
  fun n=>nk _,fun n=>ng _,fun n=>?_,rm,hF7⟩
 ·have hv:mN (Prod.fst ⁻¹' {x0})=0:=
   hF7 _ ⟨1,0,x0,by simp,by ext p; simp⟩
  have h1:=sP {x0}ᶜ (measurableSet_singleton x0).compl
  have e1:=bB ν (measurableSet_singleton x0)
  have e2:=bB μ (measurable_fst (measurableSet_singleton x0))
  rw [preimage_compl] at h1
  rw [hv,ENNReal.toReal_zero,zero_add] at e2
  rw [e2] at h1
  linarith
 ·intro z hz
  obtain ⟨p,hp,rfl⟩:=CD.mp hz
  exact s0 _ p hp
instance jq {α:Type*} [MeasurableSpace α] (μ:Me α)
  [IsFiniteMeasure μ]:IsFiniteMeasure (aa μ):=by
 unfold aa; infer_instance
lemma bK {α:Type*} [MeasurableSpace α]
  (ν:Pr α):(aa (ν:Me α) univ).toReal≤1:=by
 have h:aa (ν:Me α) univ≤1:=
  (Measure.le_iff'.mp (bx _) univ).trans prob_le_one
 exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
lemma dc {k M:ℕ} (S:a6 k M) (x:ℕ→Pt →ᵃ[ℝ] ℝ)
  (R:ℝ) (hR:∀ n,∀ p∈S.P n,x n p∈Icc (-R) R) {ν:Pr ℝ}
  (mw:Te (fun n=>ag (x n) (S.P n) (S.nonempty n)) AB (𝓝 ν))
  (zq:∃ᶠ n in AB,(x n).linear=0):aF (ν:Me ℝ):=by
 obtain ⟨φ,mU,hφl⟩:=extraction_of_frequently_atTop zq
 have hconst:∀ n,∀ p,x (φ n) p=x (φ n) 0:=fun n p=>by
  have:=congrFun (AffineMap.decomp (x (φ n))) p
  rw [this]
  simp [hφl n]
 have hcR:∀ n,x (φ n) 0∈Icc (-R) R:=fun n=>by
  obtain ⟨p,hp⟩:=S.nonempty (φ n)
  rw [← hconst n p]; exact hR _ p hp
 obtain ⟨c0,-,vd,xx,hc⟩:=(isCompact_Icc (a:=-R) (b:=R)).tendsto_subseq hcR
 have mY:Te (fun n=>ag (x (φ (vd n))) (S.P (φ (vd n))) (S.nonempty _))
   AB (𝓝 ν):=mw.comp (mU.comp xx).tendsto_atTop
 have qh:∀ ε>0,(ν:Me ℝ) (CI c0 ε)=1:=by
  intro ε hε
  refine ck mY Metric.isClosed_closedBall ?_
  filter_upwards [hc (Metric.closedBall_mem_nhds c0 hε)] with n hn p _
  rw [hconst]
  exact hn
 have o1:(ν:Me ℝ) {c0}=1:=by
  have ht:=tendsto_measure_cthickening_of_isClosed (μ:=(ν:Me ℝ)) (s:={c0})
   ⟨1,one_pos,Co _ _⟩ isClosed_singleton
  have p4:=ht.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  refine tendsto_nhds_unique p4 (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε (hε:0<ε)
  rw [Metric.cthickening_singleton _ hε.le,qh ε hε]
 unfold aF aa
 rw [Measure.restrict_eq_zero]
 have my:{z:ℝ | (ν:Me ℝ) {z}=0}⊆{c0}ᶜ:=by
  intro z hz hzc
  rw [mem_singleton_iff] at hzc
  rw [Cy,hzc,o1] at hz
  exact one_ne_zero hz
 refine CN my ?_
 rw [prob_compl_eq_one_sub (measurableSet_singleton c0),o1,tsub_self]
lemma il (f:Pt →ᵃ[ℝ] ℝ) (hf:f.linear≠0) {R:ℝ} (hR:0<R):
  ∃ A:Pt ≃ᵃ[ℝ] Pt,∀ p,(A p).1=(f p+R)/(2*R):=by
 obtain ⟨v,hv⟩:∃ v,f.linear v≠0:=by
  by_contra h
  push Not at h
  exact hf (LinearMap.ext h)
 let s:Pt →ᵃ[ℝ] ℝ:=(2*R)⁻¹•(f+AffineMap.const ℝ Pt R)
 have hs:∀ p,s p=(f p+R)/(2*R):=fun p=>by
  simp [s,div_eq_inv_mul]
  ring
 have mC:s v≠s 0:=by
  rw [hs,hs]
  have h2R:(2*R)≠0:=by positivity
  intro h
  apply hv
  have:=f.linearMap_vsub v 0
  simp only [vsub_eq_sub,sub_zero] at this
  rw [this]
  field_simp at h
  linarith
 obtain ⟨T,hT⟩:=bZ s mC
 exact ⟨T,fun p=>(hT p).trans (hs p)⟩
lemma dA {k M:ℕ} (hk:4≤k) (hM:1≤M) (S:a6 k M)
  (x:ℕ→Pt →ᵃ[ℝ] ℝ) (R:ℝ) (hR:∀ n,∀ p∈S.P n,x n p∈Icc (-R) R)
  {ν:Pr ℝ}
  (mw:Te (fun n=>ag (x n) (S.P n) (S.nonempty n)) AB (𝓝 ν))
  {δ:ℝ} (mI:0<δ) (pM:2*δ<(aa (ν:Me ℝ) univ).toReal):
  (∀ t,((ν:Me ℝ) {t}).toReal≤δ)∧
  ∃ (φ:ℕ→ℕ) (W:ℕ→Fi Pt) (A:ℕ→Pt ≃ᵃ[ℝ] Pt)
   (μ:Pr Pt) (hW:∀ n,(W n).Nonempty),
   StrictMono φ∧(∀ n,ak (S.P (φ n)) (W n))∧
   (∀ n,(1-δ)*(S.P (φ n)).card≤(W n).card)∧
   (∀ n,((W n).image (A n):Set Pt)⊆square 1)∧
   Te (fun n=>ag (A n) (W n) (hW n)) AB (𝓝 μ)∧
   ∀ L,IsLine L→(μ:Me Pt) L=0:=by
 have ob:∀ᶠ n in AB,(x n).linear≠0:=by
  by_contra h
  rw [not_eventually] at h
  simp only [ne_eq,not_not] at h
  have:=dc S x R hR mw h
  unfold aF at this
  rw [this] at pM
  simp at pM
  linarith
 have pG:δ<1:=by
  have:=bK ν
  linarith
 have mz:∀ᶠ n in AB,(k:ℝ)≤(1-δ)*(S.P n).card:=by
  have h1:Te (fun n=>((S.P n).card:ℝ)) AB AB:=
   tendsto_natCast_atTop_atTop.comp S.av
  exact (h1.const_mul_atTop (by linarith)).eventually_ge_atTop _
 obtain ⟨N0,vZ⟩:=eventually_atTop.mp (ob.and mz)
 set R':=max R 1 with hR'
 have wL:0<R':=lt_of_lt_of_le one_pos (le_max_right _ _)
 have pD:∀ m,∃ A:Pt ≃ᵃ[ℝ] Pt,∀ p,(A p).1=(x (m+N0) p+R')/(2*R'):=
  fun m=>il _ (vZ (m+N0) (by omega)).1 wL
 choose A0 vG using pD
 have sA:StrictMono (fun m:ℕ=>m+N0):=fun a b h=>by simp only; omega
 set S':=S.l8 (fun m=>m+N0) sA A0 with vO
 have qy:∀ m,∀ p∈S'.P m,p.1∈Icc (0:ℝ) 1:=by
  intro m z hz
  obtain ⟨p,hp,rfl⟩:=CD.mp hz
  rw [vG]
  obtain ⟨h1,h2⟩:=hR _ p hp
  have qC:-R'≤x (m+N0) p:=le_trans (neg_le_neg (le_max_left R 1)) h1
  have vS:x (m+N0) p≤R':=h2.trans (le_max_left R 1)
  constructor
  ·exact div_nonneg (by linarith) (by positivity)
  ·rw [div_le_one (by positivity)]; linarith
 set g:ℝ→ℝ:=fun u=>(u+R')/(2*R') with hg
 have pW:Continuous g:=by fun_prop
 have rk:Function.Injective g:=by
  intro u v m0
  simp only [hg] at m0
  field_simp at m0
  linarith
 have mY:Te (fun m=>ag Prod.fst (S'.P m) (S'.nonempty m)) AB
   (𝓝 (ν.map pW.measurable.aemeasurable)):=by
  have h0:Te (fun m=>ag (x (m+N0)) (S.P (m+N0)) (S.nonempty _)) AB
    (𝓝 ν):=mw.comp sA.tendsto_atTop
  have h1:=aH h0 pW
  refine h1.congr (fun m=>?_)
  refine Eq.trans ?_ (aU Prod.fst (A0 m).injective.injOn
   (S.nonempty _) (S'.nonempty m)).symm
  congr 1
  funext p
  simp only [Function.comp_apply,vG,hg]
 have Ci:2*δ<(aa ((ν.map pW.measurable.aemeasurable:Pr ℝ):Me ℝ)
   univ).toReal:=by
  rw [ProbabilityMeasure.toMeasure_map,cn _ pW.measurable rk
   MeasurableSet.univ,preimage_univ]
  exact pM
 have AW:∀ m,(k:ℝ)≤(1-δ)*(S'.P m).card:=by
  intro m
  rw [show S'.P m=(S.P (m+N0)).image (A0 m) from rfl,
   Finset.card_image_of_injective _ (A0 m).injective]
  exact (vZ (m+N0) (by omega)).2
 obtain ⟨o1,φ,W',A',μ,qe,mU,wg,ui,p5,og,hL⟩:=
  d4 hk hM S' qy mY mI Ci AW
 refine ⟨fun u=>?_,fun n=>φ n+N0,fun n=>(W' n).image (A0 (φ n)).symm,
  fun n=>(A0 (φ n)).trans (A' n),μ,fun n=>(qe n).image _,fun a b h=>?_,
  fun n=>?_,fun n=>?_,fun n=>?_,?_,hL⟩
 ·have:=o1 (g u)
  rwa [ProbabilityMeasure.toMeasure_map,Measure.map_apply pW.measurable
   (measurableSet_singleton _),show g ⁻¹' {g u}={u} by
     ext v; simp only [mem_preimage,mem_singleton_iff,rk.eq_iff]] at this
 ·simp only; have:=mU h; omega
 ·have h1:=(bX (A0 (φ n)).symm).fU (subset_univ _) (wg n)
  have h2:((S'.P (φ n)).image (A0 (φ n)).symm)=S.P (φ n+N0):=by
   rw [show S'.P (φ n)=(S.P (φ n+N0)).image (A0 (φ n)) from rfl,Finset.image_image]
   have:((A0 (φ n)).symm∘(A0 (φ n)))=id:=by funext p; simp
   rw [this,Finset.image_id]
  rwa [h2] at h1
 ·rw [Finset.card_image_of_injective _ (A0 (φ n)).symm.injective]
  have:=ui n
  rwa [show S'.P (φ n)=(S.P (φ n+N0)).image (A0 (φ n)) from rfl,
   Finset.card_image_of_injective _ (A0 (φ n)).injective] at this
 ·rw [Finset.image_image]
  convert p5 n using 3
  funext w
  simp
 ·refine og.congr (fun n=>?_)
  rw [aU _ (A0 (φ n)).symm.injective.injOn (qe n)]
  congr 1
  funext w
  simp
end eo
open eo
lemma d3 {k M:ℕ} (hk:4≤k) (hM:1≤M) (S:a6 k M)
  (x:ℕ→Pt →ᵃ[ℝ] ℝ) (R:ℝ) (hR:∀ n,∀ p∈S.P n,x n p∈Icc (-R) R)
  {ν:Pr ℝ}
  (mw:Te (fun n=>ag (x n) (S.P n) (S.nonempty n)) AB (𝓝 ν)):
  aF (ν:Me ℝ)∨cw (ν:Me ℝ):=by
 by_cases mZ:aF (ν:Me ℝ)
 ·exact Or.inl mZ
 right
 have mA:0<(aa (ν:Me ℝ) univ).toReal:=by
  refine ENNReal.toReal_pos (fun h=>mZ ?_) (Co _ _)
  unfold aF
  exact Measure.measure_univ_eq_zero.mp h
 intro u
 have hle:∀ δ,0<δ→δ<(aa (ν:Me ℝ) univ).toReal/2→
   ((ν:Me ℝ) {u}).toReal≤δ:=
  fun δ mI pM=>(dA hk hM S x R hR mw mI (by linarith)).1 u
 have h0:((ν:Me ℝ) {u}).toReal≤0:=by
  refine le_of_forall_gt_imp_ge_of_dense (fun δ mI=>?_)
  rcases lt_or_ge δ ((aa (ν:Me ℝ) univ).toReal/2) with h | h
  ·exact hle δ mI h
  ·exact (hle ((aa (ν:Me ℝ) univ).toReal/4) (by linarith)
    (by linarith)).trans (by linarith)
 have:=le_antisymm h0 ENNReal.toReal_nonneg
 exact (ENNReal.toReal_eq_zero_iff _).mp this |>.resolve_right (Co _ _)
lemma dW {k M:ℕ} (hk:4≤k) (hM:1≤M) (S:a6 k M)
  (x:ℕ→Pt →ᵃ[ℝ] ℝ) (R:ℝ) (hR:∀ n,∀ p∈S.P n,x n p∈Icc (-R) R)
  {ν:Pr ℝ}
  (mw:Te (fun n=>ag (x n) (S.P n) (S.nonempty n)) AB (𝓝 ν))
  (vU:¬ aF (ν:Me ℝ)):
  ∃ (c R':ℝ) (φ:ℕ→ℕ) (W:ℕ→Fi Pt) (A:ℕ→Pt ≃ᵃ[ℝ] Pt)
   (μ:Pr Pt) (hW:∀ n,(W n).Nonempty),
   0<c∧StrictMono φ∧(∀ n,ak (S.P (φ n)) (W n))∧
   (∀ n,c*(S.P (φ n)).card≤(W n).card)∧
   (∀ n,((W n).image (A n):Set Pt)⊆square R')∧
   Te (fun n=>ag (A n) (W n) (hW n)) AB (𝓝 μ)∧
   ∀ L,IsLine L→(μ:Me Pt) L=0:=by
 have mA:0<(aa (ν:Me ℝ) univ).toReal:=by
  refine ENNReal.toReal_pos (fun h=>vU ?_) (Co _ _)
  unfold aF
  exact Measure.measure_univ_eq_zero.mp h
 set a:=(aa (ν:Me ℝ) univ).toReal
 have x3:a≤1:=bK ν
 obtain ⟨-,φ,W,A,μ,hW,mU,wg,ui,p5,og,hL⟩:=
  dA hk hM S x R hR mw (δ:=a/4) (by positivity) (by linarith)
 exact ⟨1-a/4,1,φ,W,A,μ,hW,by linarith,mU,wg,ui,p5,og,hL⟩
end aW
end
section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace aW
open scoped Classical
namespace bu
section Ceil
variable {Ns:ℕ→ℕ}
lemma cA (hN:Te Ns AB AB) {a:ℝ} (ha:0≤a):
  Te (fun n=>(⌈a*Ns n⌉₊:ℝ)/Ns n) AB (𝓝 a):=by
 have h1:Te (fun n=>a+1/(Ns n:ℝ)) AB (𝓝 (a+0)):=
  tendsto_const_nhds.add (bD hN)
 rw [add_zero] at h1
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
 ·filter_upwards [hN.eventually_ge_atTop 1] with n hn
  have o8:(0:ℝ)<Ns n:=by exact_mod_cast hn
  rw [le_div_iff₀ o8]
  exact Nat.le_ceil _
 ·filter_upwards [hN.eventually_ge_atTop 1] with n hn
  have o8:(0:ℝ)<Ns n:=by exact_mod_cast hn
  rw [CA o8,add_mul,one_div_mul_cancel o8.ne']
  exact (Nat.ceil_lt_add_one (by positivity)).le
lemma bF (hN:Te Ns AB AB) {b:ℝ} (rY:0≤b) (hb:b<1):
  ∀ᶠ n in AB,⌈b*Ns n⌉₊<Ns n:=by
 filter_upwards [hN.eventually_ge_atTop ⌈1/(1-b)⌉₊] with n hn
 have h1:1/(1-b)≤Ns n:=(Nat.le_ceil _).trans (by exact_mod_cast hn)
 rw [CA (by linarith)] at h1
 have h2:=Nat.ceil_lt_add_one (by positivity:0≤b*Ns n)
 have:(⌈b*Ns n⌉₊:ℝ)<Ns n:=by nlinarith
 exact_mod_cast this
lemma bf (hN:Te Ns AB AB) {a b:ℝ} (ha:0≤a)
  (hab:a<b):∀ᶠ n in AB,⌈a*Ns n⌉₊<⌈b*Ns n⌉₊:=by
 filter_upwards [hN.eventually_ge_atTop ⌈1/(b-a)⌉₊] with n hn
 have h1:1/(b-a)≤Ns n:=(Nat.le_ceil _).trans (by exact_mod_cast hn)
 rw [CA (by linarith)] at h1
 have h2:=Nat.ceil_lt_add_one (by positivity:0≤a*Ns n)
 have h3:=Nat.le_ceil (b*Ns n)
 have:(⌈a*Ns n⌉₊:ℝ)<⌈b*Ns n⌉₊:=by nlinarith
 exact_mod_cast this
lemma cP {a b:ℝ} (hab:a≤b) (N:ℕ):⌈a*N⌉₊≤⌈b*N⌉₊:=
 Nat.ceil_mono (CK hab (Cw _))
lemma gP (hN:Te Ns AB AB) {a s b:ℝ} (ha:0≤a) (hs:0≤ s)
  (hab:a<b) (e:ℝ):
  Te (fun n=>((⌈s*Ns n⌉₊:ℝ)+e-⌈a*Ns n⌉₊)/
   ((⌈b*Ns n⌉₊:ℝ)+1-⌈a*Ns n⌉₊)) AB (𝓝 ((s-a)/(b-a))):=by
 have hb:0≤b:=by linarith
 have hinv:=bD hN
 have AH:Te (fun n=>(⌈s*Ns n⌉₊:ℝ)/Ns n+e*(1/Ns n)-
   (⌈a*Ns n⌉₊:ℝ)/Ns n) AB (𝓝 (s+e*0-a)):=
  ((cA hN hs).add (hinv.const_mul e)).sub (cA hN ha)
 have tp:Te (fun n=>(⌈b*Ns n⌉₊:ℝ)/Ns n+1*(1/Ns n)-
   (⌈a*Ns n⌉₊:ℝ)/Ns n) AB (𝓝 (b+1*0-a)):=
  ((cA hN hb).add (hinv.const_mul 1)).sub (cA hN ha)
 rw [mul_zero,add_zero] at AH tp
 refine (AH.div tp (by linarith)).congr' ?_
 filter_upwards [hN.eventually_ge_atTop 1] with n hn
 have o8:(Ns n:ℝ)≠0:=by
  have:(0:ℝ)<Ns n:=by exact_mod_cast hn
  exact this.ne'
 have e1:(⌈s*Ns n⌉₊:ℝ)/Ns n+e*(1/Ns n)-(⌈a*Ns n⌉₊:ℝ)/Ns n=
   ((⌈s*Ns n⌉₊:ℝ)+e-⌈a*Ns n⌉₊)/Ns n:=by ring
 have e2:(⌈b*Ns n⌉₊:ℝ)/Ns n+1*(1/Ns n)-(⌈a*Ns n⌉₊:ℝ)/Ns n=
   ((⌈b*Ns n⌉₊:ℝ)+1-⌈a*Ns n⌉₊)/Ns n:=by ring
 simp only [Pi.div_apply]
 rw [e1,e2,div_div_div_cancel_right₀ o8]
end Ceil
lemma dq {P:Fi Pt} {x:Pt→ℝ} (hx:InjOn x P) {i j:ℕ} (hij:i≤j)
  (hj:j<P.card):
  (P.filter (fun p=>val (P.image x) i≤x p∧x p≤val (P.image x) j)).card=j+1-i:=
 (cy hx (fun y=>val (P.image x) i≤y∧y≤val (P.image x) j)).trans
   (gu hij (by rw [CR hx]; exact hj))
lemma gz {P:Fi Pt} {x:Pt→ℝ} (hx:InjOn x P) {i j:ℕ}
  (hij:i≤j) (hj:j<P.card):
  (P.filter (fun p=>val (P.image x) i≤x p∧x p<val (P.image x) j)).card=j-i:=
 (cy hx (fun y=>val (P.image x) i≤y∧y<val (P.image x) j)).trans
   (gJ hij (by rw [CR hx]; exact hj))
lemma iE {P:Fi Pt} {x:Pt →ᵃ[ℝ] ℝ} {α β y:ℝ} (mS:α<β)
  (hy:y≤β):
  af (fun p=>(x p-α)/(β-α)) (cu P x α β)
   (Iic ((y-α)/(β-α)))=(P.filter (fun p=>α≤x p∧x p≤y)).card:=by
 unfold af cu
 rw [Finset.filter_filter]
 congr 1
 refine Finset.filter_congr (fun p _=>?_)
 rw [mem_Iic,div_le_div_iff_of_pos_right (sub_pos.mpr mS)]
 constructor
 ·rintro ⟨⟨h1,_⟩,h3⟩; exact ⟨h1,by linarith⟩
 ·rintro ⟨h1,h2⟩; exact ⟨⟨h1,h2.trans hy⟩,by linarith⟩
lemma iP {P:Fi Pt} {x:Pt →ᵃ[ℝ] ℝ} {α β y:ℝ} (mS:α<β)
  (hy:y≤β):
  af (fun p=>(x p-α)/(β-α)) (cu P x α β)
   (Iio ((y-α)/(β-α)))=(P.filter (fun p=>α≤x p∧x p<y)).card:=by
 unfold af cu
 rw [Finset.filter_filter]
 congr 1
 refine Finset.filter_congr (fun p _=>?_)
 rw [mem_Iio,div_lt_div_iff_of_pos_right (sub_pos.mpr mS)]
 constructor
 ·rintro ⟨⟨h1,_⟩,h3⟩; exact ⟨h1,by linarith⟩
 ·rintro ⟨h1,h2⟩; exact ⟨⟨h1,(h2.trans_le hy).le⟩,by linarith⟩
variable {k M:ℕ}
noncomputable def Vs (S:a6 k M) (x:ℕ→Pt →ᵃ[ℝ] ℝ) (n:ℕ):Fi ℝ:=
 (S.P n).image (x n)
noncomputable def Qs (S:a6 k M) (x:ℕ→Pt →ᵃ[ℝ] ℝ) (n:ℕ) (s:ℝ):ℝ:=
 Qf (Vs S x n) s
noncomputable def Rs (S:a6 k M) (x:ℕ→Pt →ᵃ[ℝ] ℝ) (n:ℕ) (a b s:ℝ):ℝ:=
 (Qs S x n s-Qs S x n a)/(Qs S x n b-Qs S x n a)
section Sequence
variable {S:a6 k M} {x:ℕ→Pt →ᵃ[ℝ] ℝ}
lemma iR (hinj:∀ n,InjOn (x n) (S.P n)) (n:ℕ):(Vs S x n).card=(S.P n).card:=
 CR (hinj n)
lemma ek (hinj:∀ n,InjOn (x n) (S.P n)) (n:ℕ) (s:ℝ):
  Qs S x n s=val (Vs S x n) ⌈s*(S.P n).card⌉₊:=by
 rw [Qs,Qf,iR hinj]
lemma cp (n:ℕ):Monotone (Qs S x n):=me _
lemma fi (n:ℕ) (s:ℝ):∃ p∈S.P n,x n p=Qs S x n s:=by
 have hV:0<(Vs S x n).card:=Finset.card_pos.mpr ((S.nonempty n).image _)
 obtain ⟨p,hp,tY⟩:=CD.mp (mn hV s)
 exact ⟨p,hp,tY⟩
lemma aT {φ:ℕ→ℕ} (mU:StrictMono φ):
  Te (fun n=>(S.P (φ n)).card) AB AB:=
 S.av.comp mU.tendsto_atTop
lemma bz (hinj:∀ n,InjOn (x n) (S.P n)) {φ:ℕ→ℕ} (mU:StrictMono φ)
  {a b:ℝ} (ha:0≤a) (hab:a<b) (hb:b<1):
  ∀ᶠ n in AB,Qs S x (φ n) a<Qs S x (φ n) b:=by
 filter_upwards [bf (aT mU) ha hab,
  bF (aT mU) (ha.trans hab.le) hb] with n h1 h2
 rw [ek hinj,ek hinj]
 exact val_lt h1 (by rw [iR hinj]; exact h2)
lemma kK (hinj:∀ n,InjOn (x n) (S.P n)) {n:ℕ} {a b:ℝ} (hab:a≤b)
  (hb:⌈b*(S.P n).card⌉₊<(S.P n).card):
  (cu (S.P n) (x n) (Qs S x n a) (Qs S x n b)).card=
    ⌈b*(S.P n).card⌉₊+1-⌈a*(S.P n).card⌉₊:=by
 unfold cu
 rw [ek hinj,ek hinj]
 exact dq (hinj n) (cP hab _) hb
def IsDiag (S:a6 k M) (x:ℕ→Pt →ᵃ[ℝ] ℝ) (ψ:ℕ→ℕ) (Rl:ℚ×ℚ×ℚ→ℝ):Prop:=
 StrictMono ψ∧∀ w:ℚ×ℚ×ℚ,
  Te (fun n=>max 0 (min 1 (Rs S x (ψ n) w.1 w.2.1 w.2.2))) AB (𝓝 (Rl w))
lemma ks (S:a6 k M) (x:ℕ→Pt →ᵃ[ℝ] ℝ):∃ ψ Rl,IsDiag S x ψ Rl:=by
 obtain ⟨ψ,o7,Rl,h⟩:=k7
  (fun n (w:ℚ×ℚ×ℚ)=>max 0 (min 1 (Rs S x n w.1 w.2.1 w.2.2)))
  (fun n w=>⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩)
 exact ⟨ψ,Rl,o7,h⟩
lemma cY (hinj:∀ n,InjOn (x n) (S.P n)) {ψ:ℕ→ℕ} {Rl:ℚ×ℚ×ℚ→ℝ}
  (hD:IsDiag S x ψ Rl) {a s b:ℚ} (ha:0≤a) (tK:a≤ s) (n6:s≤b) (hab:a<b)
  (hb:b<1):
  Te (fun n=>Rs S x (ψ n) a b s) AB (𝓝 (Rl (a,b,s))):=by
 refine (hD.2 (a,b,s)).congr' ?_
 filter_upwards [bz hinj hD.1 (a:=(a:ℝ)) (b:=(b:ℝ)) (by exact_mod_cast ha)
  (by exact_mod_cast hab) (by exact_mod_cast hb)] with n hn
 have h1:=cp (S:=S) (x:=x) (ψ n) (show (a:ℝ)≤ s by exact_mod_cast tK)
 have h2:=cp (S:=S) (x:=x) (ψ n) (show (s:ℝ)≤b by exact_mod_cast n6)
 have hd:0<Qs S x (ψ n) b-Qs S x (ψ n) a:=sub_pos.mpr hn
 have t4:0≤Rs S x (ψ n) a b s:=div_nonneg (by linarith) hd.le
 have yM:Rs S x (ψ n) a b s≤1:=by
  rw [Rs,div_le_one hd]; linarith
 rw [min_eq_right yM,max_eq_right t4]
lemma dD (hinj:∀ n,InjOn (x n) (S.P n)) {ψ:ℕ→ℕ} {Rl:ℚ×ℚ×ℚ→ℝ}
  (hD:IsDiag S x ψ Rl) {a s b:ℚ} (ha:0≤a) (tK:a≤ s) (n6:s≤b) (hab:a<b)
  (hb:b<1) {θ:ℕ→ℕ} (nh:StrictMono θ):
  Te (fun n=>Rs S x (ψ (θ n)) a b s) AB (𝓝 (Rl (a,b,s))):=
 (cY hinj hD ha tK n6 hab hb).comp nh.tendsto_atTop
def bI (S:a6 k M) (x:ℕ→Pt →ᵃ[ℝ] ℝ):Prop:=
 ∃ (c:ℝ) (φ:ℕ→ℕ) (α β:ℕ→ℝ) (ν:Pr ℝ)
  (hB:∀ n,(cu (S.P (φ n)) (x (φ n)) (α n) (β n)).Nonempty),
  0<c∧StrictMono φ∧(∀ n,α n<β n)∧
  (∀ n,∃ p∈S.P (φ n),x (φ n) p=α n)∧(∀ n,∃ p∈S.P (φ n),x (φ n) p=β n)∧
  (∀ n,c*(S.P (φ n)).card≤
     (cu (S.P (φ n)) (x (φ n)) (α n) (β n)).card)∧
  Te (fun n=>ag (fun p=>(x (φ n) p-α n)/(β n-α n))
     (cu (S.P (φ n)) (x (φ n)) (α n) (β n)) (hB n)) AB (𝓝 ν)∧
  cw (ν:Me ℝ)
lemma gw (hk : 4 ≤ k) (hM : 1 ≤ M) (H : ¬ bI S x) {c : ℝ}
  {φ:ℕ→ℕ} {α β:ℕ→ℝ} {ν:Pr ℝ}
  (hB:∀ n,(cu (S.P (φ n)) (x (φ n)) (α n) (β n)).Nonempty)
  (hc:0<c) (mU:StrictMono φ) (mS:∀ n,α n<β n)
  (nV:∀ n,∃ p∈S.P (φ n),x (φ n) p=α n) (nF:∀ n,∃ p∈S.P (φ n),x (φ n) p=β n)
  (mz:∀ n,c*(S.P (φ n)).card≤
    (cu (S.P (φ n)) (x (φ n)) (α n) (β n)).card)
  (yy:Te (fun n=>ag (fun p=>(x (φ n) p-α n)/(β n-α n))
    (cu (S.P (φ n)) (x (φ n)) (α n) (β n)) (hB n)) AB (𝓝 ν)):
  aF (ν:Me ℝ):=by
 have sY:∀ n,ak (S.P (φ n))
   (cu (S.P (φ n)) (x (φ n)) (α n) (β n)):=fun n=>
  ⟨CM _ _,(x (φ n)) ⁻¹' Icc (α n) (β n),
    (convex_Icc _ _).affine_preimage _,by
      ext p
      simp only [cu,Finset.coe_filter,Cy,mem_inter_iff,
          Finset.mem_coe,mem_preimage,mem_Icc]⟩
 let mP:a6 k M:=⟨fun n=>cu (S.P (φ n)) (x (φ n)) (α n) (β n),
  fun n=>(S.gF _).b9 (sY n),hB,
  a9 (g:=fun n=>(S.P (φ n)).card) hc
   (S.av.comp mU.tendsto_atTop) mz⟩
 have hy:∀ n,∃ y:Pt →ᵃ[ℝ] ℝ,∀ p,y p=(x (φ n) p-α n)/(β n-α n):=fun n=>
  ⟨(β n - α n)⁻¹ • (x (φ n) - AffineMap.const ℝ Pt (α n)), fun p => by
    simp [div_eq_inv_mul]⟩
 choose y hy using hy
 have tg:Te (fun n=>ag (y n) (mP.P n) (mP.nonempty n)) AB (𝓝 ν):=by
  refine yy.congr (fun n=>?_)
  have:(fun p=>(x (φ n) p-α n)/(β n-α n))=⇑(y n):=
   funext (fun p=>(hy n p).symm)
  simp only [this]
  rfl
 have hyR:∀ n,∀ p∈mP.P n,y n p∈Icc (-1:ℝ) 1:=by
  intro n p hp
  have sO:p∈cu (S.P (φ n)) (x (φ n)) (α n) (β n):=hp
  simp only [cu,rq] at sO
  obtain ⟨-,h1,h2⟩:=sO
  have hd:0<β n-α n:=sub_pos.mpr (mS n)
  rw [hy n p]
  constructor
  ·have:0≤(x (φ n) p-α n)/(β n-α n):=div_nonneg (by linarith) hd.le
   linarith
  ·rw [div_le_one hd]; linarith
 rcases d3 hk hM mP y 1 hyR tg with h | h
 ·exact h
 ·exact absurd ⟨c,φ,α,β,ν,hB,hc,mU,mS,nV,nF,mz,yy,h⟩ H
lemma e7 (hinj:∀ n,InjOn (x n) (S.P n)) {n:ℕ} {a s b:ℝ} (tK:a≤ s)
  (n6:s≤b) (mF:Qs S x n a<Qs S x n b)
  (hb:⌈b*(S.P n).card⌉₊<(S.P n).card):
  ((cu (S.P n) (x n) (Qs S x n a) (Qs S x n b)).card:ℝ)=
     (⌈b*(S.P n).card⌉₊:ℝ)+1-⌈a*(S.P n).card⌉₊∧
  (af (fun p=>(x n p-Qs S x n a)/(Qs S x n b-Qs S x n a))
    (cu (S.P n) (x n) (Qs S x n a) (Qs S x n b))
    (Iic (Rs S x n a b s)):ℝ)=(⌈s*(S.P n).card⌉₊:ℝ)+1-⌈a*(S.P n).card⌉₊∧
  (af (fun p=>(x n p-Qs S x n a)/(Qs S x n b-Qs S x n a))
    (cu (S.P n) (x n) (Qs S x n a) (Qs S x n b))
    (Iio (Rs S x n a b s)):ℝ)=(⌈s*(S.P n).card⌉₊:ℝ)+0-⌈a*(S.P n).card⌉₊:=by
 have wT:=cP tK (S.P n).card
 have oq:=cP n6 (S.P n).card
 have hQ:Qs S x n s≤Qs S x n b:=cp n n6
 refine ⟨?_,?_,?_⟩
 ·rw [kK hinj (tK.trans n6) hb,Nat.cast_sub (by omega)]
  push_cast; ring
 ·rw [Rs,iE mF hQ,ek hinj,ek hinj,Vs,
   dq (hinj n) wT (by omega),Nat.cast_sub (by omega)]
  push_cast; ring
 ·rw [Rs,iP mF hQ,ek hinj,ek hinj,Vs,
   gz (hinj n) wT (by omega),Nat.cast_sub wT]
  ring
lemma lk (hk : 4 ≤ k) (hM : 1 ≤ M) (hinj : ∀ n, InjOn (x n) (S.P n))
  (H:¬ bI S x) {ψ:ℕ→ℕ} (o7:StrictMono ψ) {a b:ℝ} (ha:0≤a)
  (hab:a<b) (hb:b<1):
  ∃ θ:ℕ→ℕ,StrictMono θ∧∃ ν:Pr ℝ,aF (ν:Me ℝ)∧
   ∀ s z:ℝ,a≤ s→s≤b→((ν:Me ℝ) (Iio z)).toReal<(s-a)/(b-a)→
    (s-a)/(b-a)<((ν:Me ℝ) (Iic z)).toReal→
    Te (fun n=>Rs S x (ψ (θ n)) a b s) AB (𝓝 z):=by
 have hN:=aT (S:=S) o7
 obtain ⟨n₀,BC⟩:=eventually_atTop.mp ((bf hN ha hab).and
  (bF hN (ha.trans hab.le) hb))
 obtain ⟨φ,we⟩:∃ φ:ℕ→ℕ,φ=fun n=>ψ (n+n₀):=⟨_,rfl⟩
 have mU:StrictMono φ:=by
  rw [we]; exact o7.comp (strictMono_id.add_const n₀)
 have nw:∀ n,⌈a*(S.P (φ n)).card⌉₊<⌈b*(S.P (φ n)).card⌉₊∧
   ⌈b*(S.P (φ n)).card⌉₊<(S.P (φ n)).card:=fun n=>by
  rw [we]; exact BC (n+n₀) (by omega)
 have mF:∀ n,Qs S x (φ n) a<Qs S x (φ n) b:=fun n=>by
  rw [ek hinj,ek hinj]
  exact val_lt (nw n).1 (by rw [iR hinj]; exact (nw n).2)
 have hB:∀ n,(cu (S.P (φ n)) (x (φ n)) (Qs S x (φ n) a)
   (Qs S x (φ n) b)).Nonempty:=fun n=>by
  obtain ⟨p,hp,tY⟩:=fi (S:=S) (x:=x) (φ n) a
  exact ⟨p,rq.mpr ⟨hp,tY.ge,tY.le.trans (mF n).le⟩⟩
 have mz:∀ n,(b-a)/2*(S.P (φ n)).card≤(cu (S.P (φ n)) (x (φ n))
   (Qs S x (φ n) a) (Qs S x (φ n) b)).card:=fun n=>by
  rw [(e7 hinj (n:=φ n) (s:=a) le_rfl hab.le (mF n) (nw n).2).1]
  have h1:=Nat.le_ceil (b*(S.P (φ n)).card)
  have h2:=Nat.ceil_lt_add_one (by positivity:0≤a*(S.P (φ n)).card)
  have:(0:ℝ)≤(S.P (φ n)).card:=Cw _
  nlinarith
 obtain ⟨θ,ν,nh,mw⟩:=an
  (fun n p=>(x (φ n) p-Qs S x (φ n) a)/(Qs S x (φ n) b-Qs S x (φ n) a))
  (fun n=>cu (S.P (φ n)) (x (φ n)) (Qs S x (φ n) a) (Qs S x (φ n) b)) hB
  (K:=Icc (0:ℝ) 1) isCompact_Icc (fun n p hp=>by
    simp only [cu,rq] at hp
    have hd:=sub_pos.mpr (mF n)
    exact ⟨div_nonneg (by linarith [hp.2.1]) hd.le,by rw [div_le_one hd]; linarith [hp.2.2]⟩)
 have mZ:aF (ν:Me ℝ):=
  gw hk hM H (φ:=fun n=>φ (θ n)) (fun n=>hB (θ n))
   (by linarith:0<(b-a)/2) (mU.comp nh) (fun n=>mF (θ n))
   (fun n=>fi _ _) (fun n=>fi _ _) (fun n=>mz (θ n)) mw
 refine ⟨fun n=>θ n+n₀,(strictMono_id.add_const n₀).comp nh,ν,mZ,?_⟩
 intro s z tK n6 oI qz
 have ue:=aT (S:=S) (mU.comp nh)
 have key:Te (fun n=>Rs S x (φ (θ n)) a b s) AB (𝓝 z):=by
  refine gv mw
   (lo:=fun i=>((⌈s*(S.P (φ (θ i))).card⌉₊:ℝ)+1-⌈a*(S.P (φ (θ i))).card⌉₊)/
     ((⌈b*(S.P (φ (θ i))).card⌉₊:ℝ)+1-⌈a*(S.P (φ (θ i))).card⌉₊))
   (hi:=fun i=>((⌈s*(S.P (φ (θ i))).card⌉₊:ℝ)+0-⌈a*(S.P (φ (θ i))).card⌉₊)/
     ((⌈b*(S.P (φ (θ i))).card⌉₊:ℝ)+1-⌈a*(S.P (φ (θ i))).card⌉₊))
   (gP ue ha (ha.trans tK) hab 1) (gP ue ha (ha.trans tK) hab 0)
   (Eventually.of_forall (fun i=>?_)) (Eventually.of_forall (fun i=>?_)) oI qz
  ·obtain ⟨e1,e2,-⟩:=e7 hinj (n:=φ (θ i)) tK n6 (mF (θ i)) (nw (θ i)).2
   rw [e1,e2]
   have mA:(0:ℝ)<(⌈b*(S.P (φ (θ i))).card⌉₊:ℝ)+1-
          ⌈a*(S.P (φ (θ i))).card⌉₊:=by
    have:(⌈a*(S.P (φ (θ i))).card⌉₊:ℝ)<⌈b*(S.P (φ (θ i))).card⌉₊:=by
          exact_mod_cast (nw (θ i)).1
    linarith
   rw [div_mul_cancel₀ _ mA.ne']
  ·obtain ⟨e1,-,e3⟩:=e7 hinj (n:=φ (θ i)) tK n6 (mF (θ i)) (nw (θ i)).2
   rw [e1,e3]
   have mA:(0:ℝ)<(⌈b*(S.P (φ (θ i))).card⌉₊:ℝ)+1-
          ⌈a*(S.P (φ (θ i))).card⌉₊:=by
    have:(⌈a*(S.P (φ (θ i))).card⌉₊:ℝ)<⌈b*(S.P (φ (θ i))).card⌉₊:=by
          exact_mod_cast (nw (θ i)).1
    linarith
   rw [div_mul_cancel₀ _ mA.ne']
 subst we
 exact key
def l7 (Rl:ℚ×ℚ×ℚ→ℝ) (u v:ℚ):Set ℝ:=
 {s | ∃ p₁ p₂:ℚ,u≤p₁∧(p₁:ℝ)<s∧s<p₂∧p₂≤v∧Rl (u,v,p₁)=Rl (u,v,p₂)}
lemma eM (hk:4≤k) (hM:1≤M) (hinj:∀ n,InjOn (x n) (S.P n))
  (H:¬ bI S x) {ψ:ℕ→ℕ} {Rl:ℚ×ℚ×ℚ→ℝ} (hD:IsDiag S x ψ Rl)
  {u v:ℚ} (hu:0≤u) (m0:u<v) (hv:v<1):
  volume (Ioo (u:ℝ) v \ l7 Rl u v)=0:=by
 have Bs:(0:ℝ)≤u:=by exact_mod_cast hu
 have o4:(u:ℝ)<v:=by exact_mod_cast m0
 obtain ⟨θ,nh,ν,mZ,hq⟩:=lk hk hM hinj H hD.1 Bs o4
  (by exact_mod_cast hv)
 refine CN ?_ (fE mZ o4.le)
 rintro s ⟨hs,oZ⟩
 refine ⟨hs,fun hsJ=>oZ ?_⟩
 rw [mem_iUnion₂] at hsJ
 obtain ⟨z,-,yF⟩:=hsJ
 have hvu:(0:ℝ)<v-u:=by linarith
 have tO:∀ p:ℚ,(u:ℝ)+(v-u)*((ν:Me ℝ) (Iio z)).toReal<p→
   (p:ℝ)<u+(v-u)*((ν:Me ℝ) (Iic z)).toReal→u≤p→p≤v→
   Rl (u,v,p)=z:=by
  intro p h1 h2 h3 h4
  have h3':(u:ℝ)≤p:=by exact_mod_cast h3
  have h4':(p:ℝ)≤v:=by exact_mod_cast h4
  have m6:=hq p z h3' h4' (by rw [lt_div_iff₀ hvu]; linarith)
   (by rw [div_lt_iff₀ hvu]; linarith)
  exact tendsto_nhds_unique (dD hinj hD hu h3 h4 m0 hv nh) m6
 obtain ⟨p₁,yh,sn⟩:=exists_rat_btwn (max_lt yF.1 hs.1)
 obtain ⟨p₂,sj,yf⟩:=exists_rat_btwn (lt_min yF.2 hs.2)
 have e1:=le_max_left (u+(v-u)*((ν:Me ℝ) (Iio z)).toReal) (u:ℝ)
 have e2:=le_max_right (u+(v-u)*((ν:Me ℝ) (Iio z)).toReal) (u:ℝ)
 have e3:=min_le_left (u+(v-u)*((ν:Me ℝ) (Iic z)).toReal) (v:ℝ)
 have e4:=min_le_right (u+(v-u)*((ν:Me ℝ) (Iic z)).toReal) (v:ℝ)
 have su:u≤p₁:=by exact_mod_cast (e2.trans yh.le)
 have ta:p₂≤v:=by exact_mod_cast (yf.le.trans e4)
 have x4:p₁≤v:=by exact_mod_cast (sn.trans hs.2).le
 have wX:u≤p₂:=by exact_mod_cast (hs.1.trans sj).le
 refine ⟨p₁,p₂,su,sn,sj,ta,?_⟩
 rw [tO p₁ (by linarith) (by linarith [yF.2]) su x4,
  tO p₂ (by linarith [yF.1]) (by linarith) wX ta]
def fK (S:a6 k M) (x:ℕ→Pt →ᵃ[ℝ] ℝ) (ψ:ℕ→ℕ) (t lo hi:ℝ):Prop:=
 ∀ η:ℝ,0<η→∀ᶠ n in AB,0<Qs S x (ψ n) t-Qs S x (ψ n) hi∧
  Qs S x (ψ n) hi-Qs S x (ψ n) lo≤η*(Qs S x (ψ n) t-Qs S x (ψ n) hi)
def fL (S:a6 k M) (x:ℕ→Pt →ᵃ[ℝ] ℝ) (ψ:ℕ→ℕ) (t lo hi:ℝ):Prop:=
 ∀ η:ℝ,0<η→∀ᶠ n in AB,0<Qs S x (ψ n) lo-Qs S x (ψ n) t∧
  Qs S x (ψ n) hi-Qs S x (ψ n) lo≤η*(Qs S x (ψ n) lo-Qs S x (ψ n) t)
lemma ma {ψ:ℕ→ℕ} {t lo hi rZ nr:ℝ} (h:fK S x ψ t lo hi) (uE:lo≤rZ)
  (u0:nr≤hi):fK S x ψ t rZ nr:=by
 intro η hη
 filter_upwards [h η hη] with n ⟨h1,h2⟩
 have e1:=cp (S:=S) (x:=x) (ψ n) uE
 have e2:=cp (S:=S) (x:=x) (ψ n) u0
 refine ⟨by linarith,?_⟩
 have:=AE (show Qs S x (ψ n) t-Qs S x (ψ n) hi≤
  Qs S x (ψ n) t-Qs S x (ψ n) nr by linarith) hη.le
 linarith
lemma l2 {ψ:ℕ→ℕ} {t lo hi rZ nr:ℝ} (h:fL S x ψ t lo hi) (uE:lo≤rZ)
  (u0:nr≤hi):fL S x ψ t rZ nr:=by
 intro η hη
 filter_upwards [h η hη] with n ⟨h1,h2⟩
 have e1:=cp (S:=S) (x:=x) (ψ n) uE
 have e2:=cp (S:=S) (x:=x) (ψ n) u0
 refine ⟨by linarith,?_⟩
 have:=AE (show Qs S x (ψ n) lo-Qs S x (ψ n) t≤
  Qs S x (ψ n) rZ-Qs S x (ψ n) t by linarith) hη.le
 linarith
lemma kL (hinj:∀ n,InjOn (x n) (S.P n)) {ψ:ℕ→ℕ} {Rl:ℚ×ℚ×ℚ→ℝ}
  (hD:IsDiag S x ψ Rl) {u v t p₁ p₂:ℚ} (hu:0≤u) (m0:u<v) (rT:v<t)
  (ht:t<1) (hR:Rl (u,t,v)≤1/2) (h1:u≤p₁) (oj:p₁≤p₂) (h2:p₂≤v)
  (hc:Rl (u,v,p₁)=Rl (u,v,p₂)):fK S x ψ t p₁ p₂:=by
 intro η hη
 have e1:=(cY hinj hD hu m0.le rT.le (m0.trans rT) ht).eventually
  (gt_mem_nhds (show Rl (u,t,v)<2/3 by linarith))
 have qi:Te (fun n=>Rs S x (ψ n) u v p₂-Rs S x (ψ n) u v p₁) AB
   (𝓝 (Rl (u,v,p₂)-Rl (u,v,p₁))):=
  (cY hinj hD hu (h1.trans oj) h2 m0 (rT.trans ht)).sub
    (cY hinj hD hu h1 (oj.trans h2) m0 (rT.trans ht))
 rw [hc,sub_self] at qi
 have e2:=qi.eventually (gt_mem_nhds (show (0:ℝ)<η/2 by positivity))
 have e3:=bz hinj hD.1 (a:=(u:ℝ)) (b:=(v:ℝ)) (by exact_mod_cast hu)
  (by exact_mod_cast m0) (by exact_mod_cast (rT.trans ht))
 filter_upwards [e1,e2,e3] with n pX ph y4
 have m1:=cp (S:=S) (x:=x) (ψ n) (show (u:ℝ)≤p₁ by exact_mod_cast h1)
 have m2:=cp (S:=S) (x:=x) (ψ n) (show (p₁:ℝ)≤p₂ by exact_mod_cast oj)
 have m3:=cp (S:=S) (x:=x) (ψ n) (show (p₂:ℝ)≤v by exact_mod_cast h2)
 have m4:=cp (S:=S) (x:=x) (ψ n) (show (v:ℝ)≤t by exact_mod_cast rT.le)
 have hA:0<Qs S x (ψ n) v-Qs S x (ψ n) u:=sub_pos.mpr y4
 have hT:0<Qs S x (ψ n) t-Qs S x (ψ n) u:=by linarith
 rw [Rs,div_lt_iff₀ hT] at pX
 rw [Rs,Rs,← sub_div,div_lt_iff₀ hA] at ph
 refine ⟨by linarith,?_⟩
 have r8:(Qs S x (ψ n) v-Qs S x (ψ n) u)/2≤Qs S x (ψ n) t-Qs S x (ψ n) p₂:=by
  linarith
 have:=AE r8 hη.le
 nlinarith
lemma kT (hinj:∀ n,InjOn (x n) (S.P n)) {ψ:ℕ→ℕ} {Rl:ℚ×ℚ×ℚ→ℝ}
  (hD:IsDiag S x ψ Rl) {t u v p₁ p₂:ℚ} (ht:0≤t) (rG:t<u) (m0:u<v)
  (hv:v<1) (hR:1/2≤Rl (t,v,u)) (h1:u≤p₁) (oj:p₁≤p₂) (h2:p₂≤v)
  (hc:Rl (u,v,p₁)=Rl (u,v,p₂)):fL S x ψ t p₁ p₂:=by
 intro η hη
 have hu:0≤u:=ht.trans rG.le
 have e1:=(cY hinj hD ht rG.le m0.le (rG.trans m0) hv).eventually
  (lt_mem_nhds (show 1/3<Rl (t,v,u) by linarith))
 have qi:Te (fun n=>Rs S x (ψ n) u v p₂-Rs S x (ψ n) u v p₁) AB
   (𝓝 (Rl (u,v,p₂)-Rl (u,v,p₁))):=
  (cY hinj hD hu (h1.trans oj) h2 m0 hv).sub
    (cY hinj hD hu h1 (oj.trans h2) m0 hv)
 rw [hc,sub_self] at qi
 have e2:=qi.eventually (gt_mem_nhds (show (0:ℝ)<η/2 by positivity))
 have e3:=bz hinj hD.1 (a:=(t:ℝ)) (b:=(u:ℝ)) (by exact_mod_cast ht)
  (by exact_mod_cast rG) (by exact_mod_cast (m0.trans hv))
 have e4:=bz hinj hD.1 (a:=(u:ℝ)) (b:=(v:ℝ)) (by exact_mod_cast hu)
  (by exact_mod_cast m0) (by exact_mod_cast hv)
 filter_upwards [e1,e2,e3,e4] with n pX ph y4 hn4
 have m1:=cp (S:=S) (x:=x) (ψ n) (show (u:ℝ)≤p₁ by exact_mod_cast h1)
 have hA:0<Qs S x (ψ n) v-Qs S x (ψ n) u:=sub_pos.mpr hn4
 have hT:0<Qs S x (ψ n) v-Qs S x (ψ n) t:=by linarith
 rw [Rs,lt_div_iff₀ hT] at pX
 rw [Rs,Rs,← sub_div,div_lt_iff₀ hA] at ph
 refine ⟨by linarith,?_⟩
 have r8:(Qs S x (ψ n) v-Qs S x (ψ n) u)/2≤Qs S x (ψ n) p₁-Qs S x (ψ n) t:=by
  linarith
 have:=AE r8 hη.le
 nlinarith
lemma gh {P:Fi Pt} {x:Pt→ℝ} (hx:InjOn x P) {ia ib:ℕ}
  (hab:ia≤ ib) (hb:ib<P.card) (g:ℝ→Prop) [DecidablePred g]
  (hg:∀ wO w5 y,g wO→ g w5→wO≤y→y≤w5→ g y) {c:ℝ} (hc:0<c)
  (mG:c*((ib:ℝ)+1-ia)≤(P.filter (fun p=>
    (val (P.image x) ia≤x p∧x p≤val (P.image x) ib)∧g (x p))).card):
  ∃ j₀ j₁,ia≤j₀∧j₀≤j₁∧j₁≤ ib∧c*((ib:ℝ)+1-ia)≤(j₁:ℝ)+1-j₀∧
   ∀ i,j₀≤ i→i≤j₁→ g (val (P.image x) i):=by
 have tX:(P.image x).card=P.card:=CR hx
 obtain ⟨I,hI⟩:∃ I,I=(CB (P.image x).card).filter (fun i=>
   (val (P.image x) ia≤val (P.image x) i∧val (P.image x) i≤val (P.image x) ib)∧
     g (val (P.image x) i)):=⟨_,rfl⟩
 have hIc:(P.filter (fun p=>(val (P.image x) ia≤x p∧x p≤val (P.image x) ib)∧
   g (x p))).card=I.card:=by
  rw [cy hx (fun y=>(val (P.image x) ia≤y∧y≤val (P.image x) ib)∧g y),
   bb,hI]
 rw [hIc] at mG
 have mA:(0:ℝ)<I.card:=by
  have:(0:ℝ)<(ib:ℝ)+1-ia:=by
   have:(ia:ℝ)≤ ib:=by exact_mod_cast hab
   linarith
  exact lt_of_lt_of_le (mul_pos hc this) mG
 have oK:I.Nonempty:=Finset.card_pos.mp (by exact_mod_cast mA)
 have na:∀ j∈I,j<P.card∧ia≤j∧j≤ ib∧g (val (P.image x) j):=by
  intro j hj
  rw [hI] at hj
  simp only [rq,Finset.mem_range] at hj
  obtain ⟨hj,⟨h1,h2⟩,h3⟩:=hj
  rw [tX] at hj
  refine ⟨hj,(val_le_iff (by rw [tX]; omega) (by rw [tX]; exact hj)).mp h1,
   (val_le_iff (by rw [tX]; exact hj) (by rw [tX]; exact hb)).mp h2,h3⟩
 obtain ⟨-,h0a,-,yL⟩:=na _ (I.min'_mem oK)
 obtain ⟨-,-,ya,hg1⟩:=na _ (I.max'_mem oK)
 have sh:I.min' oK≤I.max' oK:=I.min'_le _ (I.max'_mem oK)
 refine ⟨I.min' oK,I.max' oK,h0a,sh,ya,?_,?_⟩
 ·have my:I⊆Finset.Icc (I.min' oK) (I.max' oK):=fun j hj=>
   Finset.mem_Icc.mpr ⟨I.min'_le j hj,I.le_max' j hj⟩
  have:=AP my
  rw [Nat.card_Icc] at this
  have h':(I.card:ℝ)≤((I.max' oK+1-I.min' oK:ℕ):ℝ):=by exact_mod_cast this
  rw [Nat.cast_sub (by omega)] at h'
  push_cast at h'
  linarith
 ·intro i hi0 q2
  exact hg _ _ _ yL hg1 (eT _ hi0) (eT _ q2)
def kC (k M : ℕ) (c : ℝ) : Prop :=
 ∀ P:Fi Pt,dU k M P→∀ x:Pt →ᵃ[ℝ] ℝ,InjOn x P→∀ ia ib:ℕ,ia≤ ib→
  ib<P.card→∀ T σ:ℝ,(σ=1∨σ=-1)→
  (∀ i,ia≤ i→i≤ ib→0<σ*(val (P.image x) i-T))→
  ∃ j₀ j₁,ia≤j₀∧j₀≤j₁∧j₁≤ ib∧c*((ib:ℝ)+1-ia)≤(j₁:ℝ)+1-j₀∧
   ∀ i i',j₀≤ i→i≤j₁→j₀≤ i'→i'≤j₁→
        |val (P.image x) i'-val (P.image x) i|≤σ*(val (P.image x) i-T)
lemma kM (hk:4≤k) (hM:1≤M):∃ c,0<c∧kC k M c:=by
 obtain ⟨c,hc,hdy⟩:=jk hk hM
 refine ⟨c,hc,?_⟩
 intro P hP x hx ia ib hab hb T σ hσ mA
 have tX:(P.image x).card=P.card:=CR hx
 obtain ⟨P',rU⟩:∃ P',P'=P.filter (fun p=>val (P.image x) ia≤x p∧
   x p≤val (P.image x) ib):=⟨_,rfl⟩
 have qN:ak P P':=by
  refine ⟨by rw [rU]; exact CM _ _,
   x ⁻¹' Icc (val (P.image x) ia) (val (P.image x) ib),(convex_Icc _ _).affine_preimage _,
   ?_⟩
  rw [rU]
  ext p
  simp only [Finset.coe_filter,Cy,mem_inter_iff,Finset.mem_coe,mem_preimage,
   mem_Icc]
 have um:P'.card=ib+1-ia:=by rw [rU]; exact dq hx hab hb
 obtain ⟨y,hy⟩:∃ y:Pt →ᵃ[ℝ] ℝ,∀ p,y p=σ*(x p-T):=
  ⟨σ•(x-AffineMap.const ℝ Pt T),fun p=>by simp⟩
 have nM:σ≠0:=by rcases hσ with rfl | rfl<;>norm_num
 have BT:∀ p∈P',0<y p:=by
  intro p hp
  rw [rU] at hp
  simp only [rq] at hp
  obtain ⟨nb,h1,h2⟩:=hp
  obtain ⟨i,hi,hix⟩:=eG (Finset.mem_image_of_mem x nb)
  rw [hy,← hix]
  rw [← hix] at h1 h2
  refine mA i ?_ ?_
  ·exact (val_le_iff (by rw [tX]; omega) hi).mp h1
  ·exact (val_le_iff hi (by rw [tX]; exact hb)).mp h2
 have B7:InjOn y P':=by
  intro p hp q hq hpq
  rw [hy,hy] at hpq
  have hxpq:x p=x q:=by
   have:=mul_left_cancel₀ nM hpq
   linarith
  exact hx (qN.1 hp) (qN.1 hq) hxpq
 obtain ⟨d,hd,mG⟩:=hdy P' (hP.b9 qN) y BT B7
 have Br:P'.filter (fun p=>d≤y p∧y p≤2*d)=P.filter (fun p=>
   (val (P.image x) ia≤x p∧x p≤val (P.image x) ib)∧
     (d≤σ*(x p-T)∧σ*(x p-T)≤2*d)):=by
  ext p
  simp only [rU,rq,hy]
  tauto
 rw [Br,um,Nat.cast_sub (by omega)] at mG
 push_cast at mG
 obtain ⟨j₀,j₁,h0,sh,h1,hlen,hg⟩:=gh hx hab hb
  (fun z=>d≤σ*(z-T)∧σ*(z-T)≤2*d) (by
    intro wO w5 z vx vV vl vv
    rcases hσ with rfl | rfl
    ·constructor<;>linarith [vx.1,vV.2]
    ·constructor<;>linarith [vV.1,vx.2]) hc mG
 refine ⟨j₀,j₁,h0,sh,h1,hlen,fun i i' hi0 q2 hi0' hi1'=>?_⟩
 obtain ⟨g1,g2⟩:=hg i hi0 q2
 obtain ⟨g1',g2'⟩:=hg i' hi0' hi1'
 rw [abs_le]
 rcases hσ with rfl | rfl
 ·constructor<;>linarith
 ·constructor<;>linarith
lemma el {c:ℝ} (hc:0<c) (r9:kC k M c)
  (hinj:∀ n,InjOn (x n) (S.P n)) {ψ:ℕ→ℕ} (o7:StrictMono ψ) {a b t σ:ℝ}
  (hσ:σ=1∨σ=-1) (ha:0≤a) (hab:a<b) (hb:b<1)
  (mA:∀ᶠ n in AB,∀ i,⌈a*(S.P (ψ n)).card⌉₊≤ i→i≤⌈b*(S.P (ψ n)).card⌉₊→
    0<σ*(val (Vs S x (ψ n)) i-Qs S x (ψ n) t)):
  ∃ u v:ℚ,a≤u∧u<v∧(v:ℝ)≤b∧c/2*(b-a)≤v-u∧
   ∃ θ:ℕ→ℕ,StrictMono θ∧∀ᶠ n in AB,
    |Qs S x (ψ (θ n)) v-Qs S x (ψ (θ n)) u|≤
     σ*(Qs S x (ψ (θ n)) u-Qs S x (ψ (θ n)) t)∧
    |Qs S x (ψ (θ n)) u-Qs S x (ψ (θ n)) v|≤
     σ*(Qs S x (ψ (θ n)) v-Qs S x (ψ (θ n)) t):=by
 have hN:=aT (S:=S) o7
 have hex:∀ n,∃ j₀ j₁:ℕ,(⌈b*(S.P (ψ n)).card⌉₊<(S.P (ψ n)).card∧
   ∀ i,⌈a*(S.P (ψ n)).card⌉₊≤ i→i≤⌈b*(S.P (ψ n)).card⌉₊→
    0<σ*(val (Vs S x (ψ n)) i-Qs S x (ψ n) t))→
   ⌈a*(S.P (ψ n)).card⌉₊≤j₀∧j₀≤j₁∧j₁≤⌈b*(S.P (ψ n)).card⌉₊∧
   c*((⌈b*(S.P (ψ n)).card⌉₊:ℝ)+1-⌈a*(S.P (ψ n)).card⌉₊)≤(j₁:ℝ)+1-j₀∧
   ∀ i i',j₀≤ i→i≤j₁→j₀≤ i'→i'≤j₁→
    |val (Vs S x (ψ n)) i'-val (Vs S x (ψ n)) i|≤
     σ*(val (Vs S x (ψ n)) i-Qs S x (ψ n) t):=by
  intro n
  by_cases nw:⌈b*(S.P (ψ n)).card⌉₊<(S.P (ψ n)).card∧
    ∀ i,⌈a*(S.P (ψ n)).card⌉₊≤ i→i≤⌈b*(S.P (ψ n)).card⌉₊→
     0<σ*(val (Vs S x (ψ n)) i-Qs S x (ψ n) t)
  ·obtain ⟨j₀,j₁,h⟩:=r9 (S.P (ψ n)) (S.gF _) (x (ψ n)) (hinj _) _ _
    (cP hab.le _) nw.1 (Qs S x (ψ n) t) σ hσ nw.2
   exact ⟨j₀,j₁,fun _=>h⟩
  ·exact ⟨0,0,fun h=>absurd h nw⟩
 choose j₀ j₁ hj using hex
 have hw:=((bF hN (ha.trans hab.le) hb).and mA).mono (fun n hn=>hj n hn)
 obtain ⟨u,v,rf,m0,rt,hlen,θ,nh,Ce⟩:=gB
  (N:=fun n=>(S.P (ψ n)).card) (j₀:=j₀) (j₁:=j₁) hN ha hab hc
  (hw.mono fun n h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
 refine ⟨u,v,rf,m0,rt,hlen,θ,nh,?_⟩
 filter_upwards [Ce,nh.tendsto_atTop.eventually hw] with n hn hwn
 obtain ⟨h1,h2⟩:=hn
 obtain ⟨-,-,-,-,oG⟩:=hwn
 have o4:=cP (show (u:ℝ)≤v by exact_mod_cast m0.le) (S.P (ψ (θ n))).card
 rw [ek hinj _ (u:ℝ),ek hinj _ (v:ℝ)]
 exact ⟨oG _ _ h1 (o4.trans h2) (h1.trans o4) h2,
  oG _ _ (h1.trans o4) h2 h1 (o4.trans h2)⟩
variable {ψ:ℕ→ℕ} {Rl:ℚ×ℚ×ℚ→ℝ}
lemma ig {c:ℝ} (hc:0<c) (r9:kC k M c)
  (hinj:∀ n,InjOn (x n) (S.P n)) (hD:IsDiag S x ψ Rl) {a b t:ℚ} (ha:0≤a)
  (hab:a<b) (wq:b<t) (ht:t<1):
  ∃ u v:ℚ,a≤u∧u<v∧v≤b∧c/2*((b:ℝ)-a)≤(v:ℝ)-u∧
   Rl (u,t,v)≤1/2:=by
 have hN:=aT (S:=S) hD.1
 have rY:(0:ℝ)≤b:=by exact_mod_cast (ha.trans hab.le)
 have os:(0:ℝ)≤t:=by exact_mod_cast (ha.trans (hab.trans wq).le)
 obtain ⟨u,v,rf,m0,rt,hlen,θ,nh,ob⟩:=el hc r9 hinj hD.1
  (a:=a) (b:=b) (t:=t) (σ:=-1) (Or.inr rfl) (by exact_mod_cast ha)
  (by exact_mod_cast hab) (by exact_mod_cast (wq.trans ht)) (by
    filter_upwards [bf hN rY (show (b:ℝ)<t by exact_mod_cast wq),
      bF hN os (show (t:ℝ)<1 by exact_mod_cast ht)] with n h1 h2
    intro i _ hi
    rw [ek hinj]
    have:=val_lt (V:=Vs S x (ψ n)) (show i<⌈(t:ℝ)*(S.P (ψ n)).card⌉₊ by omega)
      (by rw [iR hinj]; exact h2)
    linarith)
 have qD:a≤u:=by exact_mod_cast rf
 have qF:v≤b:=by exact_mod_cast rt
 have pH:0≤u:=ha.trans qD
 have rT:v<t:=qF.trans_lt wq
 refine ⟨u,v,qD,m0,qF,hlen,?_⟩
 refine le_of_tendsto (dD hinj hD pH m0.le rT.le (m0.trans rT) ht nh) ?_
 filter_upwards [ob,bz hinj (hD.1.comp nh) (a:=(u:ℝ)) (b:=(t:ℝ))
  (by exact_mod_cast pH) (by exact_mod_cast (m0.trans rT)) (by exact_mod_cast ht)]
  with n hn mF
 obtain ⟨-,h2⟩:=hn
 have rL:Qs S x (ψ (θ n)) u<Qs S x (ψ (θ n)) t:=mF
 rw [Rs,CA (sub_pos.mpr rL)]
 have:=le_abs_self (Qs S x (ψ (θ n)) u-Qs S x (ψ (θ n)) v)
 have:=neg_abs_le (Qs S x (ψ (θ n)) u-Qs S x (ψ (θ n)) v)
 linarith
lemma gC {c:ℝ} (hc:0<c) (r9:kC k M c)
  (hinj:∀ n,InjOn (x n) (S.P n)) (hD:IsDiag S x ψ Rl) {t a b:ℚ} (ht:0≤t)
  (hta:t<a) (hab:a<b) (hb:b<1):
  ∃ u v:ℚ,a≤u∧u<v∧v≤b∧c/2*((b:ℝ)-a)≤(v:ℝ)-u∧
   1/2≤Rl (t,v,u):=by
 have hN:=aT (S:=S) hD.1
 have tW:(0:ℝ)≤a:=by exact_mod_cast (ht.trans hta.le)
 have os:(0:ℝ)≤t:=by exact_mod_cast ht
 obtain ⟨u, v, rf, m0, rt, hlen, θ, nh, ob⟩ := el hc r9 hinj hD.1
  (a:=a) (b:=b) (t:=t) (σ:=1) (Or.inl rfl) tW
  (by exact_mod_cast hab) (by exact_mod_cast hb) (by
    filter_upwards [bf hN os (show (t:ℝ)<a by exact_mod_cast hta),
      bF hN (tW.trans (show (a:ℝ)≤b by exact_mod_cast hab.le))
         (show (b:ℝ)<1 by exact_mod_cast hb)] with n h1 h2
    intro i hi hib
    rw [ek hinj]
    have:=val_lt (V:=Vs S x (ψ n)) (show ⌈(t:ℝ)*(S.P (ψ n)).card⌉₊< i by omega)
      (by rw [iR hinj]; omega)
    linarith)
 have qD:a≤u:=by exact_mod_cast rf
 have qF:v≤b:=by exact_mod_cast rt
 have rG:t<u:=hta.trans_le qD
 have wM:v<1:=qF.trans_lt hb
 refine ⟨u,v,qD,m0,qF,hlen,?_⟩
 refine ge_of_tendsto (dD hinj hD ht rG.le m0.le (rG.trans m0) wM nh) ?_
 filter_upwards [ob,bz hinj (hD.1.comp nh) (a:=(t:ℝ)) (b:=(u:ℝ))
  (by exact_mod_cast ht) (by exact_mod_cast rG) (by exact_mod_cast (m0.trans wM))]
  with n hn mF
 obtain ⟨h1,-⟩:=hn
 have rL:Qs S x (ψ (θ n)) t<Qs S x (ψ (θ n)) u:=mF
 have m:=cp (S:=S) (x:=x) (ψ (θ n)) (show (u:ℝ)≤v by exact_mod_cast m0.le)
 have mA:0<Qs S x (ψ (θ n)) v-Qs S x (ψ (θ n)) t:=by linarith
 rw [Rs,le_div_iff₀ mA]
 have:=le_abs_self (Qs S x (ψ (θ n)) v-Qs S x (ψ (θ n)) u)
 linarith
lemma jW (hk:4≤k) (hM:1≤M) {c:ℝ} (hc:0<c) (r9:kC k M c)
  (hinj:∀ n,InjOn (x n) (S.P n)) (H:¬ bI S x) (hD:IsDiag S x ψ Rl) {t:ℚ}
  (sa:t<1):
  volume (Ioo 0 (t:ℝ) \ {p | ∃ lo hi,lo<p∧p<hi∧fK S x ψ t lo hi})=0:=by
 obtain ⟨E,hE⟩:∃ E,E=Ioo 0 (t:ℝ) \ {p | ∃ lo hi,lo<p∧p<hi∧fK S x ψ t lo hi}:=
  ⟨_,rfl⟩
 rw [← hE]
 have sC:E=E∩Ioo 0 (t:ℝ):=by
  rw [hE]; exact (inter_eq_left.mpr sdiff_subset).symm
 rw [sC]
 refine fT (c:=min c 1/2) (by positivity) (by linarith [min_le_right c 1]) ?_
 intro a b ha hab wq
 have ou:(0:ℚ)<a:=by exact_mod_cast ha
 have A8:b<t:=by exact_mod_cast wq
 obtain ⟨u,v,rf,m0,rt,hlen,hR⟩:=ig hc r9 hinj hD ou.le hab A8 sa
 have pH:0≤u:=ou.le.trans rf
 have rT:v<t:=rt.trans_lt A8
 refine ⟨u,v,rf,m0,rt,?_,?_⟩
 ·have xl:(a:ℝ)<b:=by exact_mod_cast hab
  have:min c 1/2*((b:ℝ)-a)≤c/2*((b:ℝ)-a):=
   CK (by linarith [min_le_left c 1]) (by linarith)
  linarith
 ·refine CN ?_ (eM hk hM hinj H hD pH m0 (rT.trans sa))
  rintro s ⟨y8,ym⟩
  refine ⟨ym,fun hsC=>?_⟩
  obtain ⟨p₁,p₂,h1,td,sU,h2,hc'⟩:=hsC
  rw [hE] at y8
  have oj:p₁≤p₂:=by exact_mod_cast (td.trans sU).le
  exact y8.2 ⟨p₁,p₂,td,sU,
   kL hinj hD pH m0 rT sa hR h1 oj h2 hc'⟩
lemma ki (hk:4≤k) (hM:1≤M) {c:ℝ} (hc:0<c) (r9:kC k M c)
  (hinj:∀ n,InjOn (x n) (S.P n)) (H:¬ bI S x) (hD:IsDiag S x ψ Rl) {t:ℚ}
  (os:0<t):
  volume (Ioo (t:ℝ) 1 \ {p | ∃ lo hi,lo<p∧p<hi∧fL S x ψ t lo hi})=0:=by
 obtain ⟨E,hE⟩:∃ E,E=Ioo (t:ℝ) 1 \ {p | ∃ lo hi,lo<p∧p<hi∧fL S x ψ t lo hi}:=
  ⟨_,rfl⟩
 rw [← hE]
 have sC:E=E∩Ioo (t:ℝ) 1:=by
  rw [hE]; exact (inter_eq_left.mpr sdiff_subset).symm
 rw [sC]
 refine fT (c:=min c 1/2) (by positivity) (by linarith [min_le_right c 1]) ?_
 intro a b ha hab pY
 have ou:t<a:=by exact_mod_cast ha
 have wJ:b<1:=by exact_mod_cast pY
 obtain ⟨u,v,rf,m0,rt,hlen,hR⟩:=
  gC hc r9 hinj hD os.le ou hab wJ
 have rG:t<u:=ou.trans_le rf
 have wM:v<1:=rt.trans_lt wJ
 refine ⟨u,v,rf,m0,rt,?_,?_⟩
 ·have xl:(a:ℝ)<b:=by exact_mod_cast hab
  have:min c 1/2*((b:ℝ)-a)≤c/2*((b:ℝ)-a):=
   CK (by linarith [min_le_left c 1]) (by linarith)
  linarith
 ·refine CN ?_
   (eM hk hM hinj H hD (os.le.trans rG.le) m0 wM)
  rintro s ⟨y8,ym⟩
  refine ⟨ym,fun hsC=>?_⟩
  obtain ⟨p₁,p₂,h1,td,sU,h2,hc'⟩:=hsC
  rw [hE] at y8
  have oj:p₁≤p₂:=by exact_mod_cast (td.trans sU).le
  exact y8.2 ⟨p₁,p₂,td,sU,
   kT hinj hD os.le rG m0 wM hR h1 oj h2 hc'⟩
end Sequence
end bu
end aW
end
section
open Finset
namespace aW
namespace bt
lemma ku (z z':Fin 3→ℝ) (hz:z 0+z 1+z 2=0)
  (m6:z' 0+z' 1+z' 2=0):
  Cx (z 0-z' 0)*Cx (z 1-z' 1)+
    Cx (z 0-z' 0)*Cx (z 2-z' 2)+
    Cx (z 1-z' 1)*Cx (z 2-z' 2)=
   if z=z' then 0 else -1:=by
 have h3:z 2-z' 2=-((z 0-z' 0)+(z 1-z' 1)):=by linarith
 split_ifs with h
 ·subst h; simp
 have mC:z 0-z' 0≠0∨z 1-z' 1≠0:=by
  by_contra mR
  push Not at mR
  apply h
  funext i
  fin_cases i<;>simp<;>linarith [mR.1,mR.2]
 rw [h3]
 set a:=z 0-z' 0
 set b:=z 1-z' 1
 rcases lt_trichotomy a 0 with ha | ha | ha<;>rcases lt_trichotomy b 0 with hb | hb | hb<;>
  rcases lt_trichotomy (a+b) 0 with hab | hab | hab
 all_goals
  first
  | (exfalso; linarith)
  | (simp only [ha,hb,Real.sign_zero] at mC ⊢; exact absurd rfl (by tauto))
  | (simp [Real.sign_of_neg,Real.sign_of_pos,ha,hb,hab,Real.sign_zero,neg_pos.mpr]; done)
  | (rw [Real.sign_of_neg ha,Real.sign_of_neg hb,Real.sign_of_pos (by linarith)]; norm_num)
  | (rw [Real.sign_of_pos ha,Real.sign_of_pos hb,Real.sign_of_neg (by linarith)]; norm_num)
lemma lu {x y z:ℝ} (hx:0≤x) (hy:0≤y) (hz:0≤z):
  27*(x*y*z)≤(x+y+z) ^ 3:=by
 nlinarith [mul_nonneg hx (sq_nonneg (y-z)),mul_nonneg hy (sq_nonneg (z-x)),
  mul_nonneg hz (sq_nonneg (x-y)),mul_nonneg (add_nonneg (add_nonneg hx hy) hz)
   (add_nonneg (add_nonneg (sq_nonneg (x-y)) (sq_nonneg (y-z))) (sq_nonneg (z-x)))]
lemma mq {u x y z:ℝ} (hx:0≤x) (hy:0≤y) (hz:0≤z)
  (h:u ^ 3≤x*y*z):3*u≤x+y+z:=by
 by_contra mF
 push Not at mF
 have h0:0≤x+y+z:=by positivity
 have h1:(x+y+z) ^ 3<(3*u) ^ 3:=by
  exact pow_lt_pow_left₀ mF h0 (by norm_num)
 nlinarith [lu hx hy hz]
lemma lZ {u a b c:ℝ} (hu:0≤u) (ha:0≤a) (hb:0≤b) (hc:0≤c)
  (h:u ^ 3≤a*b*c):4*u≤a+b+2*Real.sqrt (c*u):=by
 set s:=Real.sqrt (c*u) with hs
 set t:=Real.sqrt (a*b) with ht
 have rl:0≤ s:=Real.sqrt_nonneg _
 have os:0≤t:=Real.sqrt_nonneg _
 have vC:s ^ 2=c*u:=Real.sq_sqrt (by positivity)
 have ht2:t ^ 2=a*b:=Real.sq_sqrt (by positivity)
 have hab:2*t≤a+b:=by
  have:=Real.sqrt_le_sqrt (show a*b≤((a+b)/2) ^ 2 by nlinarith [sq_nonneg (a-b)])
  rw [Real.sqrt_sq (by positivity)] at this
  linarith
 have h4:(u ^ 2) ^ 2≤(t*s) ^ 2:=by
  have:u ^ 4≤u*(a*b*c):=by
   have:=AE h hu
   nlinarith
  calc (u ^ 2) ^ 2=u ^ 4:=by ring
   _≤u*(a*b*c):=this
   _=t ^ 2*s ^ 2:=by rw [ht2,vC]; ring
   _=(t*s) ^ 2:=by ring
 have h2:u ^ 2≤t*s:=by
  by_contra mF
  push Not at mF
  have h0:0≤t*s:=by positivity
  nlinarith
 have yG:2*u≤t+s:=by nlinarith [sq_nonneg (t-s)]
 linarith
section Pair
variable {ι:Type*}
lemma sum_push (T:Fi ι) (D:Fi (ℝ×ℝ)) (q:ι→ℝ×ℝ) (hq:∀ z∈T,q z∈D)
  (u:ι→ℝ) (G:ℝ×ℝ→ℝ):
  ∑ p∈D,(∑ z∈T with q z=p,u z)*G p=∑ z∈T,u z*G (q z):=by
 rw [← Finset.sum_fiberwise_of_maps_to hq (fun z=>u z*G (q z))]
 refine Finset.sum_congr rfl (fun p _=>?_)
 rw [Finset.sum_mul]
 refine Finset.sum_congr rfl (fun z hz=>?_)
 rw [(rq.mp hz).2]
noncomputable def aI (D:Fi (ℝ×ℝ)) (φ ψ:ℝ×ℝ→ℝ):ℝ:=
 ∑ p∈D,∑ p'∈D,φ p*ψ p'*(Cx (p.1-p'.1)*Cx (p.2-p'.2))
lemma jI (a b:ℝ):|Cx a*Cx b|≤1:=by
 rw [abs_mul]
 have h1:|Cx a|≤1:=by
  rcases Real.sign_apply_eq a with h | h | h<;>rw [h]<;>norm_num
 have h2:|Cx b|≤1:=by
  rcases Real.sign_apply_eq b with h | h | h<;>rw [h]<;>norm_num
 calc |Cx a| *|Cx b|≤1*1:=by
       exact mul_le_mul h1 h2 (Cz _) zero_le_one
  _=1:=by norm_num
lemma fv (D:Fi (ℝ×ℝ)) (φ ψ:ℝ×ℝ→ℝ):
  |aI D φ ψ|≤(∑ p∈D,|φ p|)*∑ p∈D,|ψ p|:=by
 unfold aI
 rw [Finset.sum_mul_sum]
 refine (Finset.abs_sum_le_sum_abs _ _).trans (CL (fun p _=>?_))
 refine (Finset.abs_sum_le_sum_abs _ _).trans (CL (fun p' _=>?_))
 rw [abs_mul,abs_mul]
 have:=jI (p.1-p'.1) (p.2-p'.2)
 have h0:0≤|φ p| *|ψ p'|:=by positivity
 nlinarith
lemma iB (D:Fi (ℝ×ℝ)) (φ vd ψ:ℝ×ℝ→ℝ):
  aI D (fun p=>φ p-vd p) ψ=aI D φ ψ-aI D vd ψ:=by
 unfold aI
 rw [← Finset.sum_sub_distrib]
 refine Finset.sum_congr rfl (fun p _=>?_)
 rw [← Finset.sum_sub_distrib]
 refine Finset.sum_congr rfl (fun p' _=>?_)
 ring
lemma iz (D:Fi (ℝ×ℝ)) (φ ψ ψ':ℝ×ℝ→ℝ):
  aI D φ (fun p=>ψ p-ψ' p)=aI D φ ψ-aI D φ ψ':=by
 unfold aI
 rw [← Finset.sum_sub_distrib]
 refine Finset.sum_congr rfl (fun p _=>?_)
 rw [← Finset.sum_sub_distrib]
 refine Finset.sum_congr rfl (fun p' _=>?_)
 ring
lemma iY (S:Fi ℝ) (β:ℝ→ℝ):
  ∑ a∈S,∑ a'∈S,β a*β a'*Cx (a-a')=0:=by
 have h:∑ a∈S,∑ a'∈S,β a*β a'*Cx (a-a')=
   -∑ a∈S,∑ a'∈S,β a*β a'*Cx (a-a'):=by
  conv_rhs=>rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun a _=>?_)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun a' _=>?_)
  rw [show a'-a=-(a-a') by ring,Real.sign_neg]
  ring
 linarith
lemma jc (S S':Fi ℝ) (β nO:ℝ→ℝ):
  aI (S ×ˢ S') (fun p=>β p.1*nO p.2) (fun p=>β p.1*nO p.2)=0:=by
 unfold aI
 have:∀ p∈S ×ˢ S',∑ p'∈S ×ˢ S',β p.1*nO p.2*(β p'.1*nO p'.2)*
   (Cx (p.1-p'.1)*Cx (p.2-p'.2))=
   ∑ a'∈S,∑ b'∈S',(β p.1*β a'*Cx (p.1-a'))*
    (nO p.2*nO b'*Cx (p.2-b')):=by
  intro p _
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl (fun a' _=>Finset.sum_congr rfl (fun b' _=>?_))
  ring
 rw [Finset.sum_congr rfl this,Finset.sum_product]
 have h2:∀ a∈S,∀ b∈S',∑ a'∈S,∑ b'∈S',(β a*β a'*Cx (a-a'))*
   (nO b*nO b'*Cx (b-b'))=
   (∑ a'∈S,β a*β a'*Cx (a-a'))*
     (∑ b'∈S',nO b*nO b'*Cx (b-b')):=by
  intro a _ b _
  rw [Finset.sum_mul_sum]
 rw [Finset.sum_congr rfl (fun a ha=>Finset.sum_congr rfl (fun b hb=>h2 a ha b hb))]
 simp_rw [← Finset.sum_mul_sum]
 rw [iY,zero_mul]
lemma dY {ι:Type*} (T:Fi ι) (S S':Fi ℝ) (β nO:ℝ→ℝ)
  (nF:∀ a,0≤β a) (uV:∀ b,0≤nO b) (hS:∑ a∈S,β a≤1)
  (vO:∑ b∈S',nO b≤1)
  (q:ι→ℝ×ℝ) (hq:∀ z∈T,q z∈S ×ˢ S') (hinj:Set.InjOn q T)
  (u:ι→ℝ) (hu:∀ z,0≤u z) (pg:∑ z∈T,u z≤1)
  (h4:4*∑ z∈T,u z≤2+2*∑ z∈T,Real.sqrt (β (q z).1*nO (q z).2*u z)):
  |∑ z∈T,∑ z'∈T,u z*u z'*
    (Cx ((q z).1-(q z').1)*Cx ((q z).2-(q z').2))|
   ≤4*Real.sqrt (3*(1-∑ z∈T,u z)):=by
 classical
 set D:=S ×ˢ S' with hD
 set m:=∑ z∈T,u z with hm
 set ν:ℝ×ℝ→ℝ:=fun p=>∑ z∈T with q z=p,u z with yy
 set ρ:ℝ×ℝ→ℝ:=fun p=>β p.1*nO p.2 with pb
 have tL:∀ p,0≤ν p:=fun p=>Finset.sum_nonneg (fun z _=>hu z)
 have uH:∀ p,0≤ρ p:=fun p=>mul_nonneg (nF _) (uV _)
 have tM:0≤ m:=Finset.sum_nonneg (fun z _=>hu z)
 have qJ:∑ p∈D,ν p=m:=by
  have:=sum_push T D q hq u (fun _=>1)
  simpa using this
 have xI:∑ p∈D,ρ p≤1:=by
  rw [hD,Finset.sum_product]
  have:∑ a∈S,∑ b∈S',ρ (a,b)=(∑ a∈S,β a)*∑ b∈S',nO b:=by
   rw [Finset.sum_mul_sum]
  rw [this]
  calc (∑ a ∈ S, β a) * ∑ b ∈ S', nO b ≤ 1 * 1 :=
        mul_le_mul hS vO (Finset.sum_nonneg (fun b _=>uV b)) zero_le_one
   _=1:=one_mul 1
 have hνq:∀ z∈T,ν (q z)=u z:=by
  intro z hz
  have:T.filter (fun z'=>q z'=q z)={z}:=by
   ext z'
   simp only [rq,Finset.mem_singleton]
   constructor
   ·rintro ⟨m6,h⟩; exact hinj m6 hz h
   ·rintro rfl; exact ⟨hz,rfl⟩
  simp only [yy,this,Finset.sum_singleton]
 have p5:∑ z∈T,Real.sqrt (β (q z).1*nO (q z).2*u z)≤
   ∑ p∈D,Real.sqrt (ν p*ρ p):=by
  have q4:T.image q⊆D:=by
   intro p hp
   obtain ⟨z,hz,rfl⟩:=CD.mp hp
   exact hq z hz
  calc ∑ z∈T,Real.sqrt (β (q z).1*nO (q z).2*u z)=∑ z∈T,Real.sqrt (ν (q z)*ρ (q z)):=by
        refine Finset.sum_congr rfl (fun z hz=>?_)
        rw [hνq z hz,pb]
        ring_nf
   _=∑ p∈T.image q,Real.sqrt (ν p*ρ p):=by rw [Finset.sum_image hinj]
   _≤∑ p∈D,Real.sqrt (ν p*ρ p):=
        Finset.sum_le_sum_of_subset_of_nonneg q4 (fun _ _ _=>Real.sqrt_nonneg _)
 have hH:∑ p∈D,(Real.sqrt (ν p)-Real.sqrt (ρ p)) ^ 2≤3*(1-m):=by
  have e:∀ p,(Real.sqrt (ν p)-Real.sqrt (ρ p)) ^ 2=
    ν p+ρ p-2*Real.sqrt (ν p*ρ p):=by
   intro p
   rw [sub_sq,Real.sq_sqrt (tL p),Real.sq_sqrt (uH p),Real.sqrt_mul (tL p)]
   ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib,CQ,← Finset.mul_sum,qJ]
  linarith
 have hL1:∑ p∈D,|ν p-ρ p|≤2*Real.sqrt (3*(1-m)):=by
  have hfac:∀ p,|ν p-ρ p|=
    |Real.sqrt (ν p)-Real.sqrt (ρ p)| *(Real.sqrt (ν p)+Real.sqrt (ρ p)):=by
   intro p
   have h1:ν p-ρ p=(Real.sqrt (ν p)-Real.sqrt (ρ p))*
     (Real.sqrt (ν p)+Real.sqrt (ρ p)):=by
    have:=Real.sq_sqrt (tL p); have:=Real.sq_sqrt (uH p); nlinarith
   rw [h1,abs_mul,abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hCS:=Finset.sum_mul_sq_le_sq_mul_sq D
   (fun p=>|Real.sqrt (ν p)-Real.sqrt (ρ p)|) (fun p=>Real.sqrt (ν p)+Real.sqrt (ρ p))
  have hP:∑ p∈D,(Real.sqrt (ν p)+Real.sqrt (ρ p)) ^ 2≤4:=by
   have:∀ p,(Real.sqrt (ν p)+Real.sqrt (ρ p)) ^ 2≤2*(ν p+ρ p):=by
    intro p
    have:=Real.sq_sqrt (tL p); have:=Real.sq_sqrt (uH p)
    nlinarith [sq_nonneg (Real.sqrt (ν p)-Real.sqrt (ρ p))]
   calc ∑ p∈D,(Real.sqrt (ν p)+Real.sqrt (ρ p)) ^ 2≤∑ p∈D,2*(ν p+ρ p):=
         CL (fun p _=>this p)
    _=2*(∑ p∈D,ν p+∑ p∈D,ρ p):=by
         rw [← Finset.mul_sum,CQ]
    _≤4:=by rw [qJ]; linarith
  have hsq2:∑ p∈D,|Real.sqrt (ν p)-Real.sqrt (ρ p)| ^ 2≤3*(1-m):=by
   simp_rw [sq_abs]; exact hH
  have oj:(∑ p∈D,|ν p-ρ p|) ^ 2≤2 ^ 2*(3*(1-m)):=by
   simp_rw [hfac]
   refine hCS.trans ?_
   have h0:0≤∑ p∈D,|Real.sqrt (ν p)-Real.sqrt (ρ p)| ^ 2:=
    Finset.sum_nonneg (fun _ _=>sq_nonneg _)
   have h0':0≤3*(1-m):=by linarith
   nlinarith
  have h0:0≤∑ p∈D,|ν p-ρ p|:=Finset.sum_nonneg (fun _ _=>Cz _)
  calc ∑ p∈D,|ν p-ρ p|=Real.sqrt ((∑ p∈D,|ν p-ρ p|) ^ 2):=(Real.sqrt_sq h0).symm
   _≤Real.sqrt (2 ^ 2*(3*(1-m))):=Real.sqrt_le_sqrt oj
   _=2*Real.sqrt (3*(1-m)):=by
        rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]
 have hI:aI D ν ν=∑ z∈T,∑ z'∈T,u z*u z'*
   (Cx ((q z).1-(q z').1)*Cx ((q z).2-(q z').2)):=by
  have e1:aI D ν ν=∑ p∈D,ν p*∑ p'∈D,ν p'*
    (Cx (p.1-p'.1)*Cx (p.2-p'.2)):=by
   unfold aI
   refine Finset.sum_congr rfl (fun p _=>?_)
   rw [Finset.mul_sum]
   refine Finset.sum_congr rfl (fun p' _=>?_)
   ring
  rw [e1,sum_push T D q hq u]
  refine Finset.sum_congr rfl (fun z _=>?_)
  rw [sum_push T D q hq u (fun p'=>Cx ((q z).1-p'.1)*Cx ((q z).2-p'.2)),
   Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z' _=>?_)
  ring
 rw [← hI]
 have ux:aI D ν ν=aI D (fun p=>ν p-ρ p) ν+
   aI D ρ (fun p=>ν p-ρ p)+aI D ρ ρ:=by
  rw [iB,iz]; ring
 have Bq:aI D ρ ρ=0:=jc S S' β nO
 have hA:=fv D (fun p=>ν p-ρ p) ν
 have hB:=fv D ρ (fun p=>ν p-ρ p)
 have xg:∑ p∈D,|ν p|=m:=by
  rw [← qJ]; exact Finset.sum_congr rfl (fun p _=>abs_of_nonneg (tL p))
 have hρabs:∑ p∈D,|ρ p|≤1:=by
  rw [Finset.sum_congr rfl (fun p _=>abs_of_nonneg (uH p))]; exact xI
 rw [xg] at hA
 have hL0:0≤∑ p∈D,|ν p-ρ p|:=Finset.sum_nonneg (fun _ _=>Cz _)
 have yk:|aI D (fun p=>ν p-ρ p) ν|≤∑ p∈D,|ν p-ρ p|:=by
  refine hA.trans ?_
  nlinarith
 have hB':|aI D ρ (fun p=>ν p-ρ p)|≤∑ p∈D,|ν p-ρ p|:=by
  refine hB.trans ?_
  nlinarith
 rw [ux,Bq,add_zero]
 calc |aI D (fun p=>ν p-ρ p) ν+aI D ρ (fun p=>ν p-ρ p)|≤|aI D (fun p=>ν p-ρ p) ν|+|aI D ρ (fun p=>ν p-ρ p)|:=
       abs_add_le _ _
  _≤2*∑ p∈D,|ν p-ρ p|:=by linarith
  _≤4*Real.sqrt (3*(1-m)):=by linarith
end Pair
noncomputable def aG (S0 S1 S2:Fi ℝ):Fi (ℝ×ℝ×ℝ):=
 (S0 ×ˢ S1 ×ˢ S2).filter (fun z=>z.1+z.2.1+z.2.2=0)
lemma bj {S0 S1 S2:Fi ℝ} {z:ℝ×ℝ×ℝ}:
  z∈aG S0 S1 S2↔
   (z.1∈S0∧z.2.1∈S1∧z.2.2∈S2)∧z.1+z.2.1+z.2.2=0:=by
 simp [aG,CE]
lemma fY {ι:Type*} (T:Fi ι) (S S':Fi ℝ) (β nO:ℝ→ℝ)
  (nF:∀ a,0≤β a) (uV:∀ b,0≤nO b) (q:ι→ℝ×ℝ) (hq:∀ z∈T,q z∈S ×ˢ S')
  (hinj:Set.InjOn q T):
  ∑ z∈T,β (q z).1*nO (q z).2≤(∑ a∈S,β a)*∑ b∈S',nO b:=by
 classical
 have q4:T.image q⊆S ×ˢ S':=by
  intro p hp
  obtain ⟨z,hz,rfl⟩:=CD.mp hp
  exact hq z hz
 calc ∑ z∈T,β (q z).1*nO (q z).2=∑ p∈T.image q,β p.1*nO p.2:=by
       rw [Finset.sum_image hinj]
  _≤∑ p∈S ×ˢ S',β p.1*nO p.2:=
       Finset.sum_le_sum_of_subset_of_nonneg q4
        (fun p _ _=>mul_nonneg (nF _) (uV _))
  _ = (∑ a ∈ S, β a) * ∑ b ∈ S', nO b := by
       rw [Finset.sum_product,Finset.sum_mul_sum]
lemma di {s s' f f':ℝ} (hs:0≤ s) (r7:0≤ s') (hf:0≤f)
  (hf':0≤f') (h:s≤1-f) (h':s'≤1-f'):s*s'≤1-f∧s*s'≤1-f':=by
 constructor<;>nlinarith
lemma kn (S0 S1 S2 : Fi ℝ) (oY o0 o3 : ℝ → ℝ)
  (h0:∀ a,0≤oY a) (h1:∀ a,0≤o0 a) (h2:∀ a,0≤o3 a)
  (f0 f1 f2:ℝ) (q1:0≤f0) (uw:0≤f1) (hf2:0≤f2)
  (rl:∑ a∈S0,oY a≤1-f0) (uF:∑ a∈S1,o0 a≤1-f1)
  (vC:∑ a∈S2,o3 a≤1-f2)
  (u:ℝ×ℝ×ℝ→ℝ) (hu:∀ z,0≤u z)
  (pk:∀ z∈aG S0 S1 S2,u z ^ 3≤(oY z.1*o0 z.2.1*o3 z.2.2) ^ 2):
  (∑ z∈aG S0 S1 S2,u z≤1-2/3*f0)∧
  (∑ z∈aG S0 S1 S2,u z≤1-2/3*f1)∧
  (∑ z∈aG S0 S1 S2,u z≤1-2/3*f2)∧
  (∑ z∈aG S0 S1 S2,u z) ^ 2-∑ z∈aG S0 S1 S2,u z ^ 2≤
    12*Real.sqrt (3*(1-∑ z∈aG S0 S1 S2,u z)):=by
 classical
 set T:=aG S0 S1 S2 with hT
 set m:=∑ z∈T,u z with hm
 have pC:∀ z∈T,z.2.2=-z.1-z.2.1:=by
  intro z hz; have:=(bj.mp hz).2; linarith
 have pl:∀ z∈T,z.1∈S0∧z.2.1∈S1∧z.2.2∈S2:=fun z hz=>
  (bj.mp hz).1
 have vh:Set.InjOn (fun z:ℝ×ℝ×ℝ=>(z.1,z.2.1)) T:=by
  intro z hz z' m6 h
  simp only [Prod.mk.injEq] at h
  have:=pC z hz; have:=pC z' m6
  exact Prod.ext h.1 (Prod.ext h.2 (by linarith))
 have vg:Set.InjOn (fun z:ℝ×ℝ×ℝ=>(z.1,z.2.2)) T:=by
  intro z hz z' m6 h
  simp only [Prod.mk.injEq] at h
  have:=pC z hz; have:=pC z' m6
  exact Prod.ext h.1 (Prod.ext (by linarith) h.2)
 have vN:Set.InjOn (fun z:ℝ×ℝ×ℝ=>(z.2.1,z.2.2)) T:=by
  intro z hz z' m6 h
  simp only [Prod.mk.injEq] at h
  have:=pC z hz; have:=pC z' m6
  exact Prod.ext (by linarith) (Prod.ext h.1 h.2)
 have m01:∀ z∈T,(z.1,z.2.1)∈S0 ×ˢ S1:=fun z hz=>
  CE.mpr ⟨(pl z hz).1,(pl z hz).2.1⟩
 have m02:∀ z∈T,(z.1,z.2.2)∈S0 ×ˢ S2:=fun z hz=>
  CE.mpr ⟨(pl z hz).1,(pl z hz).2.2⟩
 have m12:∀ z∈T,(z.2.1,z.2.2)∈S1 ×ˢ S2:=fun z hz=>
  CE.mpr ⟨(pl z hz).2.1,(pl z hz).2.2⟩
 have sb0:0≤∑ a∈S0,oY a:=Finset.sum_nonneg (fun a _=>h0 a)
 have sb1:0≤∑ a∈S1,o0 a:=Finset.sum_nonneg (fun a _=>h1 a)
 have sb2:0≤∑ a∈S2,o3 a:=Finset.sum_nonneg (fun a _=>h2 a)
 have P01:=fY T S0 S1 oY o0 h0 h1 _ m01 vh
 have P02:=fY T S0 S2 oY o3 h0 h2 _ m02 vg
 have P12:=fY T S1 S2 o0 o3 h1 h2 _ m12 vN
 simp only at P01 P02 P12
 obtain ⟨Q01a,Q01b⟩:=di sb0 sb1 q1 uw rl uF
 obtain ⟨Q02a,Q02b⟩:=di sb0 sb2 q1 hf2 rl vC
 obtain ⟨Q12a,Q12b⟩:=di sb1 sb2 uw hf2 uF vC
 have pK:∀ z∈T,u z ^ 3≤
   (oY z.1*o0 z.2.1)*(oY z.1*o3 z.2.2)*(o0 z.2.1*o3 z.2.2):=by
  intro z hz
  have:=pk z hz
  calc u z ^ 3≤(oY z.1*o0 z.2.1*o3 z.2.2) ^ 2:=this
   _=_:=by ring
 have hA3:3*m≤∑ z∈T,oY z.1*o0 z.2.1+∑ z∈T,oY z.1*o3 z.2.2+
   ∑ z∈T,o0 z.2.1*o3 z.2.2:=by
  rw [hm,Finset.mul_sum,← CQ,← CQ]
  refine CL (fun z hz=>?_)
  exact mq (mul_nonneg (h0 _) (h1 _)) (mul_nonneg (h0 _) (h2 _))
   (mul_nonneg (h1 _) (h2 _)) (pK z hz)
 have tM:0≤ m:=Finset.sum_nonneg (fun z _=>hu z)
 have rY:∑ a∈S0,oY a≤1:=by linarith
 have pY:∑ a∈S1,o0 a≤1:=by linarith
 have yA:∑ a∈S2,o3 a≤1:=by linarith
 have T01:∑ z∈T,oY z.1*o0 z.2.1≤1:=by nlinarith
 have T02:∑ z∈T,oY z.1*o3 z.2.2≤1:=by nlinarith
 have T12:∑ z∈T,o0 z.2.1*o3 z.2.2≤1:=by nlinarith
 have r0:m≤1-2/3*f0:=by linarith
 have r1:m≤1-2/3*f1:=by linarith
 have r2:m≤1-2/3*f2:=by linarith
 refine ⟨r0,r1,r2,?_⟩
 have pg:m≤1:=by linarith
 have I01:=dY T S0 S1 oY o0 h0 h1 rY pY _ m01 vh u hu pg (by
  have:∀ z∈T,4*u z≤oY z.1*o3 z.2.2+o0 z.2.1*o3 z.2.2+
    2*Real.sqrt (oY z.1*o0 z.2.1*u z):=fun z hz=>
   lZ (hu z) (mul_nonneg (h0 _) (h2 _)) (mul_nonneg (h1 _) (h2 _))
    (mul_nonneg (h0 _) (h1 _)) (by have:=pK z hz; nlinarith)
  have hs:=CL this
  rw [← Finset.mul_sum,CQ,CQ,
   ← Finset.mul_sum] at hs
  simp only
  linarith)
 have I02:=dY T S0 S2 oY o3 h0 h2 rY yA _ m02 vg u hu pg (by
  have:∀ z∈T,4*u z≤oY z.1*o0 z.2.1+o0 z.2.1*o3 z.2.2+
    2*Real.sqrt (oY z.1*o3 z.2.2*u z):=fun z hz=>
   lZ (hu z) (mul_nonneg (h0 _) (h1 _)) (mul_nonneg (h1 _) (h2 _))
    (mul_nonneg (h0 _) (h2 _)) (by have:=pK z hz; nlinarith)
  have hs:=CL this
  rw [← Finset.mul_sum,CQ,CQ,
   ← Finset.mul_sum] at hs
  simp only
  linarith)
 have I12:=dY T S1 S2 o0 o3 h1 h2 pY yA _ m12 vN u hu pg (by
  have:∀ z∈T,4*u z≤oY z.1*o0 z.2.1+oY z.1*o3 z.2.2+
    2*Real.sqrt (o0 z.2.1*o3 z.2.2*u z):=fun z hz=>
   lZ (hu z) (mul_nonneg (h0 _) (h1 _)) (mul_nonneg (h0 _) (h2 _))
    (mul_nonneg (h1 _) (h2 _)) (by have:=pK z hz; nlinarith)
  have hs:=CL this
  rw [← Finset.mul_sum,CQ,CQ,
   ← Finset.mul_sum] at hs
  simp only
  linarith)
 simp only at I01 I02 I12
 have AS:∀ z∈T,∀ z'∈T,
   Cx (z.1-z'.1)*Cx (z.2.1-z'.2.1)+
    Cx (z.1-z'.1)*Cx (z.2.2-z'.2.2)+
    Cx (z.2.1-z'.2.1)*Cx (z.2.2-z'.2.2)=
   -1+if z=z' then 1 else 0:=by
  intro z hz z' m6
  have yF:=(bj.mp hz).2
  have hsz':=(bj.mp m6).2
  have:=ku ![z.1,z.2.1,z.2.2] ![z'.1,z'.2.1,z'.2.2]
   (by simpa using yF) (by simpa using hsz')
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
   Matrix.head_cons,Matrix.tail_cons] at this
  rw [this]
  by_cases AU:z=z'
  ·subst AU; simp
  ·have hv:¬ (![z.1,z.2.1,z.2.2]=![z'.1,z'.2.1,z'.2.2]):=by
    intro hv
    apply AU
    have e0:=congrFun hv 0
    have e1:=congrFun hv 1
    have e2:=congrFun hv 2
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
          Matrix.head_cons,Matrix.tail_cons] at e0 e1 e2
    exact Prod.ext e0 (Prod.ext e1 e2)
   simp [hv,AU]
 have hsum:∑ z∈T,∑ z'∈T,u z*u z'*
   (Cx (z.1-z'.1)*Cx (z.2.1-z'.2.1))+
   ∑ z∈T,∑ z'∈T,u z*u z'*
   (Cx (z.1-z'.1)*Cx (z.2.2-z'.2.2))+
   ∑ z∈T,∑ z'∈T,u z*u z'*
   (Cx (z.2.1-z'.2.1)*Cx (z.2.2-z'.2.2))=
   -(m ^ 2-∑ z∈T,u z ^ 2):=by
  rw [← CQ,← CQ]
  have:∀ z∈T,(∑ z'∈T,u z*u z'*
    (Cx (z.1-z'.1)*Cx (z.2.1-z'.2.1))+
    ∑ z'∈T,u z*u z'*(Cx (z.1-z'.1)*Cx (z.2.2-z'.2.2))+
    ∑ z'∈T,u z*u z'*(Cx (z.2.1-z'.2.1)*Cx (z.2.2-z'.2.2)))=
    -(u z*m)+u z ^ 2:=by
   intro z hz
   rw [← CQ,← CQ]
   have e:∀ z'∈T,u z*u z'*(Cx (z.1-z'.1)*Cx (z.2.1-z'.2.1))+
          u z*u z'*(Cx (z.1-z'.1)*Cx (z.2.2-z'.2.2))+
          u z*u z'*(Cx (z.2.1-z'.2.1)*Cx (z.2.2-z'.2.2))=
          -(u z*u z')+u z*(if z=z' then u z' else 0):=by
    intro z' m6
    rw [← mul_add,← mul_add,AS z hz z' m6]
    split_ifs with AU
    ·subst AU; ring
    ·ring
   rw [Finset.sum_congr rfl e,CQ,Finset.sum_neg_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,Finset.sum_ite_eq]
   simp [hz]
   ring
  rw [Finset.sum_congr rfl this,CQ,Finset.sum_neg_distrib,
   ← Finset.sum_mul]
  ring
 have key:m ^ 2-∑ z∈T,u z ^ 2≤|∑ z∈T,∑ z'∈T,u z*u z'*
   (Cx (z.1-z'.1)*Cx (z.2.1-z'.2.1))|+
   |∑ z∈T,∑ z'∈T,u z*u z'*(Cx (z.1-z'.1)*Cx (z.2.2-z'.2.2))|+
   |∑ z∈T,∑ z'∈T,u z*u z'*
    (Cx (z.2.1-z'.2.1)*Cx (z.2.2-z'.2.2))|:=by
  have a1:=neg_abs_le (∑ z∈T,∑ z'∈T,u z*u z'*
   (Cx (z.1-z'.1)*Cx (z.2.1-z'.2.1)))
  have a2:=neg_abs_le (∑ z∈T,∑ z'∈T,u z*u z'*
   (Cx (z.1-z'.1)*Cx (z.2.2-z'.2.2)))
  have a3:=neg_abs_le (∑ z∈T,∑ z'∈T,u z*u z'*
   (Cx (z.2.1-z'.2.1)*Cx (z.2.2-z'.2.2)))
  linarith
 linarith
end bt
end aW
end
section
open Set
namespace aW
open scoped Classical
namespace bt
noncomputable def eJ (A:Fin 3→Fi Pt):ℕ:=(ai (A 0) (A 1) (A 2)).card
structure ka (k M:ℕ) (c η:ℝ) (P:Fi Pt) (A:Fin 3→Fi Pt) (X r:Fin 3→ℝ):
  Prop where
 gF:dU k M P
 sub:∀ i,A i⊆P
 dens:∀ i,c*P.card≤(A i).card
 strip:∀ i,∀ p∈A i,|p.1-X i|≤r i
 ne:∀ i j,i≠j→X i≠X j
 ratio:∀ i j,i≠j→ r i≤η*|X i-X j|
noncomputable def wt (X:Fin 3→ℝ):Fin 3→ℝ:=![X 1-X 2,X 2-X 0,X 0-X 1]
@[simp] lemma gq (X:Fin 3→ℝ):wt X 0=X 1-X 2:=rfl
@[simp] lemma jm (X:Fin 3→ℝ):wt X 1=X 2-X 0:=rfl
@[simp] lemma i8 (X:Fin 3→ℝ):wt X 2=X 0-X 1:=rfl
noncomputable def Yh (X:Fin 3→ℝ) (l0 l1 H:ℝ) (i:Fin 3) (p:Pt):ℝ:=
 wt X i*(p.2-(l0+l1*p.1))/H
def l4 (A:Fin 3→Fi Pt) (X:Fin 3→ℝ) (δ H l0 l1:ℝ):Prop:=
 ∀ i,(1-δ)*(A i).card≤
  (((A i).filter (fun p=>|wt X i*(p.2-(l0+l1*p.1))|≤H)).card:ℝ)
lemma b5 {X:Fin 3→ℝ} (mC:∀ i j,i≠j→X i≠X j) (i:Fin 3):wt X i≠0:=by
 fin_cases i<;>simp only [Fin.zero_eta,Fin.isValue,Fin.mk_one,Fin.reduceFinMk,gq,
  jm,i8,ne_eq,sub_eq_zero]
 ·exact mC 1 2 (by decide)
 ·exact mC 2 0 (by decide)
 ·exact mC 0 1 (by decide)
lemma i5 {X:Fin 3→ℝ} {l0 l1 H:ℝ} (hH:0<H) (i:Fin 3) (p:Pt):
  |Yh X l0 l1 H i p|≤1↔|wt X i*(p.2-(l0+l1*p.1))|≤H:=by
 rw [Yh,abs_div,abs_of_pos hH,div_le_one hH]
def ja (p q s:Pt):ℝ:=(q.1-p.1)*(s.2-p.2)-(s.1-p.1)*(q.2-p.2)
lemma eg {p q s:Pt} (h:Collinear ℝ ({p,q,s}:Set Pt)):
  ja p q s=0:=by
 obtain ⟨v,hv⟩:=(collinear_iff_of_mem (p₀:=p) (by simp)).mp h
 obtain ⟨a,ha⟩:=hv q (by simp)
 obtain ⟨b,hb⟩:=hv s (by simp)
 have sJ:q.1=a*v.1+p.1:=by rw [ha]; simp
 have wA:q.2=a*v.2+p.2:=by rw [ha]; simp
 have uF:s.1=b*v.1+p.1:=by rw [hb]; simp
 have vC:s.2=b*v.2+p.2:=by rw [hb]; simp
 unfold ja
 rw [sJ,wA,uF,vC]
 ring
lemma eA {p q s:Pt} (hpq:p≠q) (h:ja p q s=0):
  s∈line[ℝ,p,q]:=by
 unfold ja at h
 by_cases h1:p.1=q.1
 ·have h2:p.2≠q.2:=fun h2=>hpq (Prod.ext h1 h2)
  have vS:q.2-p.2≠0:=sub_ne_zero.mpr (Ne.symm h2)
  have uF:s.1=p.1:=by
   rw [← h1,sub_self,zero_mul,zero_sub,neg_eq_zero] at h
   rcases mul_eq_zero.mp h with h | h
   ·linarith
   ·exact absurd h vS
  have:s=AffineMap.lineMap p q ((s.2-p.2)/(q.2-p.2)):=by
   rw [AffineMap.lineMap_apply]
   refine Prod.ext ?_ ?_
   ·simp [← h1,uF]
   ·simp only [vsub_eq_sub,vadd_eq_add,Prod.snd_add,Prod.smul_snd,Prod.snd_sub,
     CF]
    rw [div_mul_cancel₀ _ vS]
    ring
  rw [this]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
 ·have qC:q.1-p.1≠0:=sub_ne_zero.mpr (Ne.symm h1)
  have:s=AffineMap.lineMap p q ((s.1-p.1)/(q.1-p.1)):=by
   rw [AffineMap.lineMap_apply]
   refine Prod.ext ?_ ?_
   ·simp only [vsub_eq_sub,vadd_eq_add,Prod.fst_add,Prod.smul_fst,Prod.fst_sub,
     CF]
    rw [div_mul_cancel₀ _ qC]
    ring
   ·simp only [vsub_eq_sub,vadd_eq_add,Prod.snd_add,Prod.smul_snd,Prod.snd_sub,
     CF]
    have key:(s.1-p.1)/(q.1-p.1)*(q.2-p.2)=s.2-p.2:=by
     rw [div_mul_eq_mul_div,div_eq_iff qC]
     linarith
    linarith
  rw [this]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
lemma jS {k:ℕ} (hk:2≤k) {P B:Fi Pt} (hP:ao k P)
  (hB:B⊆P) (mz:k≤B.card):∃ p∈B,∃ q∈B,∃ s∈B,ja p q s≠0:=by
 by_contra h
 push Not at h
 obtain ⟨S,hSB,qA⟩:=Finset.exists_subset_card_eq mz
 obtain ⟨p,hp,q,hq,hpq⟩:=Finset.one_lt_card.mp (by omega:1<S.card)
 apply hP S (hSB.trans hB) qA
 apply aK (p:=p) (q:=q)
 intro s hs
 exact eA hpq (h p (hSB hp) q (hSB hq) s (hSB hs))
lemma iS (p q s:Pt) (l0 l1:ℝ):
  ja p q s=-((q.1-s.1)*(p.2-(l0+l1*p.1))+(s.1-p.1)*(q.2-(l0+l1*q.1))+
   (p.1-q.1)*(s.2-(l0+l1*s.1))):=by
 unfold ja; ring
lemma lS {X r:Fin 3→ℝ} {η:ℝ} (mC:∀ i j,i≠j→X i≠X j)
  (mD:∀ i j,i≠j→ r i≤η*|X i-X j|) {p q s:Pt} (hp:|p.1-X 0|≤r 0)
  (hq:|q.1-X 1|≤r 1) (hs:|s.1-X 2|≤r 2) (mE:ja p q s=0)
  (l0 l1 H:ℝ) (hH:H≠0):
  ∃ om ov ot:ℝ,|om-1|≤2*η∧|ov-1|≤2*η∧|ot-1|≤2*η∧
   om*Yh X l0 l1 H 0 p+ov*Yh X l0 l1 H 1 q+ot*Yh X l0 l1 H 2 s=0:=by
 have w0:=b5 mC 0
 have w1:=b5 mC 1
 have w2:=b5 mC 2
 simp only [gq,jm,i8] at w0 w1 w2
 have t5:X 1-X 2≠0:=w0
 have B6:X 2-X 0≠0:=w1
 have hw2:X 0-X 1≠0:=w2
 refine ⟨(q.1-s.1)/(X 1-X 2),(s.1-p.1)/(X 2-X 0),(p.1-q.1)/(X 0-X 1),
  ?_,?_,?_,?_⟩
 ·have h1:=mD 1 2 (by decide)
  have h2:=mD 2 1 (by decide)
  rw [abs_sub_comm (X 2)] at h2
  rw [div_sub_one t5,abs_div,CA (abs_pos.mpr t5)]
  calc |q.1-s.1-(X 1-X 2)|=|(q.1-X 1)-(s.1-X 2)|:=by ring_nf
   _≤|q.1-X 1|+|s.1-X 2|:=abs_sub _ _
   _≤2*η*|X 1-X 2|:=by linarith
 ·have h1:=mD 2 0 (by decide)
  have h2:=mD 0 2 (by decide)
  rw [abs_sub_comm (X 0)] at h2
  rw [div_sub_one B6,abs_div,CA (abs_pos.mpr B6)]
  calc |s.1-p.1-(X 2-X 0)|=|(s.1-X 2)-(p.1-X 0)|:=by ring_nf
   _≤|s.1-X 2|+|p.1-X 0|:=abs_sub _ _
   _≤2*η*|X 2-X 0|:=by linarith
 ·have h1:=mD 0 1 (by decide)
  have h2:=mD 1 0 (by decide)
  rw [abs_sub_comm (X 1)] at h2
  rw [div_sub_one hw2,abs_div,CA (abs_pos.mpr hw2)]
  calc |p.1-q.1-(X 0-X 1)|=|(p.1-X 0)-(q.1-X 1)|:=by ring_nf
   _≤|p.1-X 0|+|q.1-X 1|:=abs_sub _ _
   _≤2*η*|X 0-X 1|:=by linarith
 ·have:=iS p q s l0 l1
  rw [mE] at this
  simp only [Yh,gq,jm,i8]
  have t0:(q.1-s.1)/(X 1-X 2)*((X 1-X 2)*(p.2-(l0+l1*p.1))/H)=
    (q.1-s.1)*(p.2-(l0+l1*p.1))/H:=by field_simp
  have t1:(s.1-p.1)/(X 2-X 0)*((X 2-X 0)*(q.2-(l0+l1*q.1))/H)=
    (s.1-p.1)*(q.2-(l0+l1*q.1))/H:=by field_simp
  have t2:(p.1-q.1)/(X 0-X 1)*((X 0-X 1)*(s.2-(l0+l1*s.1))/H)=
    (p.1-q.1)*(s.2-(l0+l1*s.1))/H:=by field_simp
  rw [t0,t1,t2,← add_div,← add_div,div_eq_zero_iff]
  left
  linarith
lemma cW {k:ℕ} {P:Fi Pt} (hP:ao k P)
  (Tr:Fi (Pt×Pt×Pt)) (f:Pt×Pt×Pt→Pt×Pt) (g:Pt×Pt×Pt→Pt)
  (hfg:∀ t∈Tr,∀ t'∈Tr,f t=f t'→ g t=g t'→t=t')
  (na:∀ t∈Tr,(f t).1∈P∧(f t).2∈P∧(f t).1≠(f t).2∧g t∈P∧
    g t≠(f t).1∧g t≠(f t).2∧g t∈line[ℝ,(f t).1,(f t).2])
  (C D:Fi Pt):
  ((Tr.filter (fun t=>(f t).1∈C∧(f t).2∈D)).card:ℝ)≤k*C.card*D.card:=by
 have key:(Tr.filter (fun t=>(f t).1∈C∧(f t).2∈D)).card≤
   ∑ x∈C ×ˢ D,(Tr.filter (fun t=>f t=x)).card:=by
  rw [← Finset.card_biUnion]
  ·refine AP (fun t ht=>?_)
   simp only [rq] at ht
   simp only [Finset.mem_biUnion,rq,CE]
   exact ⟨f t,⟨ht.2.1,ht.2.2⟩,ht.1,rfl⟩
  ·intro x _ y _ qB
   simp only [Function.onFun]
   rw [Finset.disjoint_filter]
   intro t _ h1 h2
   exact qB (h1.symm.trans h2)
 have rR:∀ x∈C ×ˢ D,(Tr.filter (fun t=>f t=x)).card≤k:=by
  intro x _
  by_cases mC:(Tr.filter (fun t=>f t=x)).Nonempty
  ·obtain ⟨mM,nZ⟩:=mC
   have tx:=rq.mp nZ
   obtain ⟨h1,h2,h3,-⟩:=na mM tx.1
   rw [tx.2] at h1 h2 h3
   have:=fh hP h1 h2 h3
   refine le_trans ?_ (this.trans (Nat.sub_le k 3))
   refine Finset.card_le_card_of_injOn g (fun t ht=>?_) (fun t ht t' p4 h=>?_)
   ·have p4:=rq.mp ht
    obtain ⟨-,-,-,h4,h5,h6,h7⟩:=na t p4.1
    rw [p4.2] at h5 h6 h7
    simp only [Finset.coe_filter,Cy]
    exact ⟨h4,h5,h6,h7⟩
   ·have h1:=rq.mp ht
    have h2:=rq.mp p4
    exact hfg t h1.1 t' h2.1 (h1.2.trans h2.2.symm) h
  ·rw [Finset.not_nonempty_iff_eq_empty.mp mC]; simp
 have:((Tr.filter (fun t=>(f t).1∈C∧(f t).2∈D)).card:ℝ)≤
   ∑ _x∈C ×ˢ D,(k:ℝ):=by
  have:=key.trans (CL rR)
  exact_mod_cast this
 rw [Finset.sum_const,Finset.card_product,nsmul_eq_mul] at this
 push_cast at this
 linarith
lemma aq {oa oe n9:Fi Pt} {t:Pt×Pt×Pt}:
  t∈ai oa oe n9↔(t.1∈oa∧t.2.1∈oe∧t.2.2∈n9)∧t.1≠t.2.1∧t.1≠t.2.2∧
   t.2.1≠t.2.2∧Collinear ℝ ({t.1,t.2.1,t.2.2}:Set Pt):=by
 simp [ai,CE]
lemma f3 {a b c:Pt} (h:Collinear ℝ ({a,b,c}:Set Pt)):
  Collinear ℝ ({a,c,b}:Set Pt)∧Collinear ℝ ({b,c,a}:Set Pt):=by
 constructor
 ·refine h.subset ?_
  intro x hx; simp only [mem_insert_iff,mem_singleton_iff] at hx ⊢; tauto
 ·refine h.subset ?_
  intro x hx; simp only [mem_insert_iff,mem_singleton_iff] at hx ⊢; tauto
lemma cT {k:ℕ} {P:Fi Pt} (hP:ao k P) {oa oe n9:Fi Pt}
  (h₁:oa⊆P) (h₂:oe⊆P) (h₃:n9⊆P) (C D:Fi Pt):
  (((ai oa oe n9).filter (fun t => t.1 ∈ C ∧ t.2.1 ∈ D)).card : ℝ) ≤
    k*C.card*D.card:=by
 refine cW hP _ (fun t=>(t.1,t.2.1)) (fun t=>t.2.2) ?_ ?_ C D
 ·intro t _ t' _ h1 h2
  simp only [Prod.mk.injEq] at h1
  exact Prod.ext h1.1 (Prod.ext h1.2 h2)
 ·intro t ht
  obtain ⟨⟨m1,m2,m3⟩,oW,oT,oH,mE⟩:=aq.mp ht
  exact ⟨h₁ m1,h₂ m2,oW,h₃ m3,Ne.symm oT,Ne.symm oH,
   mE.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) oW⟩
lemma dF {k:ℕ} {P:Fi Pt} (hP:ao k P) {oa oe n9:Fi Pt}
  (h₁:oa⊆P) (h₂:oe⊆P) (h₃:n9⊆P) (C D:Fi Pt):
  (((ai oa oe n9).filter (fun t => t.1 ∈ C ∧ t.2.2 ∈ D)).card : ℝ) ≤
    k*C.card*D.card:=by
 refine cW hP _ (fun t=>(t.1,t.2.2)) (fun t=>t.2.1) ?_ ?_ C D
 ·intro t _ t' _ h1 h2
  simp only [Prod.mk.injEq] at h1
  exact Prod.ext h1.1 (Prod.ext h2 h1.2)
 ·intro t ht
  obtain ⟨⟨m1,m2,m3⟩,oW,oT,oH,mE⟩:=aq.mp ht
  exact ⟨h₁ m1,h₃ m3,oT,h₂ m2,Ne.symm oW,oH,
   (f3 mE).1.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) oT⟩
lemma fp {k:ℕ} {P:Fi Pt} (hP:ao k P) {oa oe n9:Fi Pt}
  (h₁:oa⊆P) (h₂:oe⊆P) (h₃:n9⊆P) (C D:Fi Pt):
  (((ai oa oe n9).filter (fun t => t.2.1 ∈ C ∧ t.2.2 ∈ D)).card : ℝ) ≤
    k*C.card*D.card:=by
 refine cW hP _ (fun t=>(t.2.1,t.2.2)) (fun t=>t.1) ?_ ?_ C D
 ·intro t _ t' _ h1 h2
  simp only [Prod.mk.injEq] at h1
  exact Prod.ext h2 (Prod.ext h1.1 h1.2)
 ·intro t ht
  obtain ⟨⟨m1,m2,m3⟩,oW,oT,oH,mE⟩:=aq.mp ht
  exact ⟨h₂ m2,h₃ m3,oH,h₁ m1,oW,oT,
   (f3 mE).2.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) oH⟩
lemma iH {k:ℕ} {P:Fi Pt} (hP:ao k P) {A:Fin 3→Fi Pt}
  (hA:∀ i,A i⊆P):
  (eJ A:ℝ)≤k*(A 0).card*(A 1).card∧(eJ A:ℝ)≤k*(A 0).card*(A 2).card∧
    (eJ A:ℝ)≤k*(A 1).card*(A 2).card:=by
 have e01:=cT hP (hA 0) (hA 1) (hA 2) (A 0) (A 1)
 have e02:=dF hP (hA 0) (hA 1) (hA 2) (A 0) (A 2)
 have e12:=fp hP (hA 0) (hA 1) (hA 2) (A 1) (A 2)
 have f01:(ai (A 0) (A 1) (A 2)).filter (fun t=>t.1∈A 0∧t.2.1∈A 1)=
   ai (A 0) (A 1) (A 2):=
  Finset.filter_true_of_mem
   (fun t ht=>⟨(aq.mp ht).1.1,(aq.mp ht).1.2.1⟩)
 have f02:(ai (A 0) (A 1) (A 2)).filter (fun t=>t.1∈A 0∧t.2.2∈A 2)=
   ai (A 0) (A 1) (A 2):=
  Finset.filter_true_of_mem
   (fun t ht=>⟨(aq.mp ht).1.1,(aq.mp ht).1.2.2⟩)
 have f12:(ai (A 0) (A 1) (A 2)).filter (fun t=>t.2.1∈A 1∧t.2.2∈A 2)=
   ai (A 0) (A 1) (A 2):=
  Finset.filter_true_of_mem (fun t ht=>
   ⟨(aq.mp ht).1.2.1,(aq.mp ht).1.2.2⟩)
 rw [f01] at e01; rw [f02] at e02; rw [f12] at e12
 exact ⟨e01,e02,e12⟩
lemma ld {k:ℕ} {P:Fi Pt} (hP:ao k P) {A:Fin 3→Fi Pt}
  (hA:∀ i,A i⊆P):
  (eJ A:ℝ) ^ 3≤(k:ℝ) ^ 3*((A 0).card*(A 1).card*(A 2).card:ℝ) ^ 2:=by
 obtain ⟨h1,h2,h3⟩:=iH hP hA
 have e0:(0:ℝ)≤eJ A:=Cw _
 calc (eJ A : ℝ) ^ 3 = eJ A * eJ A * eJ A := by ring
  _ ≤ (k * (A 0).card * (A 1).card) * (k * (A 0).card * (A 2).card) *
       (k*(A 1).card*(A 2).card):=by
       gcongr
  _=(k:ℝ) ^ 3*((A 0).card*(A 1).card*(A 2).card:ℝ) ^ 2:=by ring
lemma iM (P:Fi Pt):
  ∃ d>0,∀ p∈P,∀ q∈P,∀ s∈P,ja p q s≠0→d≤|ja p q s|:=by
 by_cases mC:((P ×ˢ P ×ˢ P).filter (fun t=>ja t.1 t.2.1 t.2.2≠0)).Nonempty
 ·obtain ⟨mM,nZ,m5⟩:=Finset.exists_min_image _ (fun t=>|ja t.1 t.2.1 t.2.2|) mC
  refine ⟨|ja mM.1 mM.2.1 mM.2.2|,abs_pos.mpr (rq.mp nZ).2,?_⟩
  intro p hp q hq s hs h
  exact m5 (p,q,s)
   (rq.mpr ⟨CE.mpr ⟨hp,CE.mpr ⟨hq,hs⟩⟩,h⟩)
 ·refine ⟨1,one_pos,fun p hp q hq s hs h=>?_⟩
  exact absurd ⟨(p,q,s),rq.mpr
   ⟨CE.mpr ⟨hp,CE.mpr ⟨hq,hs⟩⟩,h⟩⟩ mC
lemma jV {k:ℕ} (hk:2≤k) {P:Fi Pt} (hP:ao k P)
  {A:Fin 3→Fi Pt} (vG:A 0⊆P) {X:Fin 3→ℝ} (hw:wt X 0≠0) {δ:ℝ}
  (vR:(k:ℝ)≤(1-δ)*(A 0).card):
  ∃ h>0,∀ H l0 l1,l4 A X δ H l0 l1→h≤H:=by
 set D:ℝ:=2*∑ p∈P,|p.1|+1 with hD
 have hD0:0<D:=by
  have:0≤∑ p∈P,|p.1|:=Finset.sum_nonneg (fun p _=>Cz _)
  linarith
 have wx:∀ p∈P,∀ q∈P,|p.1-q.1|≤D:=by
  intro p hp q hq
  have h1:|p.1|≤∑ p∈P,|p.1|:=
   Finset.single_le_sum (f:=fun p:Pt=>|p.1|) (fun p _=>Cz _) hp
  have h2:|q.1|≤∑ p∈P,|p.1|:=
   Finset.single_le_sum (f:=fun p:Pt=>|p.1|) (fun p _=>Cz _) hq
  have:=abs_sub p.1 q.1
  linarith
 obtain ⟨d,hd,hdle⟩:=iM P
 have t5:0< |wt X 0|:=abs_pos.mpr hw
 refine ⟨|wt X 0| *d/(3*D),by positivity,fun H l0 l1 hW=>?_⟩
 set B:=(A 0).filter (fun p=>|wt X 0*(p.2-(l0+l1*p.1))|≤H) with hB
 have hBk:k≤B.card:=by
  have:=vR.trans (hW 0)
  exact_mod_cast this
 have pZ:B⊆P:=(CM _ _).trans vG
 obtain ⟨p,hp,q,hq,s,hs,nU⟩:=jS hk hP pZ hBk
 have he:∀ x∈B,|x.2-(l0+l1*x.1)|≤H/|wt X 0|:=by
  intro x hx
  have:=(rq.mp hx).2
  rw [abs_mul] at this
  rw [le_div_iff₀ t5]
  linarith
 have h1:=hdle p (pZ hp) q (pZ hq) s (pZ hs) nU
 rw [iS p q s l0 l1,abs_neg] at h1
 have hHw:0≤H/|wt X 0|:=le_trans (Cz _) (he p hp)
 have b1:|(q.1-s.1)*(p.2-(l0+l1*p.1))|≤D*(H/|wt X 0|):=by
  rw [abs_mul]
  exact mul_le_mul (wx q (pZ hq) s (pZ hs)) (he p hp) (Cz _) hD0.le
 have b2:|(s.1-p.1)*(q.2-(l0+l1*q.1))|≤D*(H/|wt X 0|):=by
  rw [abs_mul]
  exact mul_le_mul (wx s (pZ hs) p (pZ hp)) (he q hq) (Cz _) hD0.le
 have b3:|(p.1-q.1)*(s.2-(l0+l1*s.1))|≤D*(H/|wt X 0|):=by
  rw [abs_mul]
  exact mul_le_mul (wx p (pZ hp) q (pZ hq)) (he s hs) (Cz _) hD0.le
 have BE:=(abs_add_three _ _ _).trans (add_le_add (add_le_add b1 b2) b3)
 have:d≤3*D*(H/|wt X 0|):=by linarith
 rw [CA (by positivity)]
 rw [mul_div_assoc'] at this
 rw [le_div_iff₀ t5] at this
 linarith
lemma kq {k:ℕ} (hk:2≤k) {P:Fi Pt} (hP:ao k P)
  {A:Fin 3→Fi Pt} (hA:∀ i,A i⊆P) {X:Fin 3→ℝ} (hw:wt X 0≠0) {δ:ℝ}
  (pe:0≤δ) (vR:(k:ℝ)≤(1-δ)*(A 0).card):
  ∃ H l0 l1:ℝ,0<H∧l4 A X δ H l0 l1∧∀ rJ rH,¬ l4 A X δ (H/2) rJ rH:=by
 set H0:ℝ:=1+∑ i:Fin 3,∑ p∈P,|wt X i*p.2| with hH0
 have wP:0<H0:=by
  have:0≤∑ i:Fin 3,∑ p∈P,|wt X i*p.2|:=
   Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun p _=>Cz _))
  linarith
 have hW0:l4 A X δ H0 0 0:=by
  intro i
  have hfil:(A i).filter (fun p=>|wt X i*(p.2-(0+0*p.1))|≤H0)=A i:=by
   refine Finset.filter_true_of_mem (fun p hp=>?_)
   simp only [zero_mul,add_zero,sub_zero]
   have h1:|wt X i*p.2|≤∑ p∈P,|wt X i*p.2|:=
    Finset.single_le_sum (f:=fun p:Pt=>|wt X i*p.2|) (fun p _=>Cz _)
     (hA i hp)
   have h2:∑ p∈P,|wt X i*p.2|≤∑ i:Fin 3,∑ p∈P,|wt X i*p.2|:=
    Finset.single_le_sum (f:=fun i:Fin 3=>∑ p∈P,|wt X i*p.2|)
     (fun i _=>Finset.sum_nonneg (fun p _=>Cz _)) (Finset.mem_univ i)
   linarith
  rw [hfil]
  have:(0:ℝ)≤(A i).card:=Cw _
  nlinarith
 obtain ⟨h,hh,nA⟩:=jV hk hP (hA 0) hw vR
 have hex:∃ t:ℕ,∀ l0 l1,¬ l4 A X δ (H0/2 ^ (t+1)) l0 l1:=by
  obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (H0/h) (one_lt_two:(1:ℝ)<2)
  refine ⟨n,fun l0 l1 hW=>?_⟩
  have h1:=nA _ _ _ hW
  have h2:H0<2 ^ n*h:=by rwa [div_lt_iff₀ hh] at hn
  have h3:H0/2 ^ (n+1)<h:=by
   rw [div_lt_iff₀ (by positivity),pow_succ]
   nlinarith [pow_pos (two_pos:(0:ℝ)<2) n]
  linarith
 classical
 refine ⟨H0/2 ^ (Nat.find hex),?_⟩
 have vF:=Nat.find_spec hex
 rcases v9:Nat.find hex with _ | s
 ·refine ⟨0,0,by simpa using wP,by simpa using hW0,fun rJ rH=>?_⟩
  have:=vF rJ rH
  rw [v9] at this
  simpa using this
 ·have m5:=Nat.find_min hex (show s<Nat.find hex by omega)
  push Not at m5
  obtain ⟨l0,l1,hW⟩:=m5
  refine ⟨l0,l1,by positivity,hW,fun rJ rH=>?_⟩
  have:=vF rJ rH
  rw [v9] at this
  rw [div_div,← pow_succ]
  exact this
end bt
end aW
end
section
open Set
namespace aW
open scoped Classical
namespace bt
noncomputable def bm (A:Fi Pt) (Y:Pt→ℝ) (τ a:ℝ):Fi Pt:=
 A.filter (fun p=>|Y p-a|<τ)
noncomputable def fG (A:Fi Pt) (Y:Pt→ℝ) (S:Fi ℝ) (τ R:ℝ):Fi Pt:=
 A.filter (fun p=>|Y p|≤R∧∀ a∈S,τ≤|Y p-a|)
noncomputable def cf (A:Fi Pt) (Y:Pt→ℝ) (R:ℝ):Fi Pt:=
 A.filter (fun p=>R< |Y p|)
lemma fM (A:Fi Pt) (Y:Pt→ℝ) (τ a:ℝ):bm A Y τ a⊆A:=
 CM _ _
lemma fR (A:Fi Pt) (Y:Pt→ℝ) (S:Fi ℝ) (τ R:ℝ) {p:Pt}
  (hp:p∈A):(∃ a∈S,|Y p-a|<τ)∨p∈fG A Y S τ R∨p∈cf A Y R:=by
 by_cases hf:R< |Y p|
 ·exact Or.inr (Or.inr (rq.mpr ⟨hp,hf⟩))
 by_cases hc:∃ a∈S,|Y p-a|<τ
 ·exact Or.inl hc
 push Not at hf hc
 exact Or.inr (Or.inl (rq.mpr ⟨hp,hf,hc⟩))
lemma lr (A:Fi Pt) (Y:Pt→ℝ) (S:Fi ℝ) (τ R:ℝ)
  (nq:∀ a∈S,∀ b∈S,a≠b→2*τ≤|a-b|) (hSR:∀ a∈S,|a|+τ≤R):
  ∑ a∈S,((bm A Y τ a).card:ℝ)+(cf A Y R).card≤A.card:=by
 have nX:(S:Set ℝ).PairwiseDisjoint (bm A Y τ):=by
  intro a ha b hb hab
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro p mZ se
  have h1:=(rq.mp mZ).2
  have h2:=(rq.mp se).2
  have:=nq a ha b hb hab
  have:|a-b|<2*τ:=by
   calc |a-b|=|(Y p-b)-(Y p-a)|:=by ring_nf
    _≤|Y p-b|+|Y p-a|:=abs_sub _ _
    _<2*τ:=by linarith
  linarith
 have mz:=Finset.card_biUnion nX
 have wk:Disjoint (S.biUnion (bm A Y τ)) (cf A Y R):=by
  rw [Finset.disjoint_left]
  intro p hp uI
  obtain ⟨a,ha,mZ⟩:=Finset.mem_biUnion.mp hp
  have h1:=(rq.mp mZ).2
  have h2:=(rq.mp uI).2
  have:=hSR a ha
  have:|Y p|< |a|+τ:=by
   calc |Y p|=|(Y p-a)+a|:=by ring_nf
    _≤|Y p-a|+|a|:=abs_add_le _ _
    _< |a|+τ:=by linarith
  linarith
 have my:S.biUnion (bm A Y τ)∪cf A Y R⊆A:=by
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  ·obtain ⟨a,_,mZ⟩:=Finset.mem_biUnion.mp hp
   exact fM A Y τ a mZ
  ·exact CM _ _ hp
 have:=AP my
 rw [Finset.card_union_of_disjoint wk,mz] at this
 exact_mod_cast this
lemma cI {κ y K B:ℝ} (qQ:|κ|≤K) (hy:|y|≤B):|κ*y|≤K*B:=by
 rw [abs_mul]
 exact mul_le_mul qQ hy (Cz _) ((Cz _).trans qQ)
lemma fD {y0 y1 y2 a b d om ov ot τ η mB:ℝ}
  (vR:|om-1|≤2*η) (Bt:|ov-1|≤2*η) (hk2:|ot-1|≤2*η)
  (qu:om*y0+ov*y1+ot*y2=0) (h0:|y0-a|<τ) (h1:|y1-b|<τ)
  (h2:|y2-d|<τ) (ha:|a|≤ mB) (hb:|b|≤ mB) (hd:|d|≤ mB)
  (hη:6*η*(mB+τ)≤τ):|a+b+d|<4*τ:=by
 have hy0:|y0|≤ mB+τ:=by
  have:=abs_sub_abs_le_abs_sub y0 a; linarith
 have AT:|y1|≤ mB+τ:=by
  have:=abs_sub_abs_le_abs_sub y1 b; linarith
 have z5:|y2|≤ mB+τ:=by
  have:=abs_sub_abs_le_abs_sub y2 d; linarith
 have e0:=cI (abs_sub_comm om 1 ▸ vR) hy0
 have e1:=cI (abs_sub_comm ov 1 ▸ Bt) AT
 have e2:=cI (abs_sub_comm ot 1 ▸ hk2) z5
 have hsum:a+b+d=(a-y0)+(b-y1)+(d-y2)+
   ((1-om)*y0+(1-ov)*y1+(1-ot)*y2):=by linear_combination qu
 rw [hsum]
 have t1:=abs_add_three (a-y0) (b-y1) (d-y2)
 have t2:=abs_add_three ((1-om)*y0) ((1-ov)*y1) ((1-ot)*y2)
 have t3:=abs_add_le ((a-y0)+(b-y1)+(d-y2))
  ((1-om)*y0+(1-ov)*y1+(1-ot)*y2)
 rw [abs_sub_comm a,abs_sub_comm b,abs_sub_comm d] at t1
 linarith
lemma b8 {y0 y1 y2 b d om ov ot τ η mB R:ℝ}
  (vR:|om-1|≤2*η) (Bt:|ov-1|≤2*η) (hk2:|ot-1|≤2*η)
  (qu:om*y0+ov*y1+ot*y2=0) (h1:|y1-b|<τ) (h2:|y2-d|<τ)
  (hb:|b|≤ mB) (hd:|d|≤ mB) (hη:η≤1/8) (hR:6*(mB+τ)≤R)
  (p3:0<τ) (hS:0≤ mB):|y0|≤R:=by
 have AT:|y1|≤ mB+τ:=by
  have:=abs_sub_abs_le_abs_sub y1 b; linarith
 have z5:|y2|≤ mB+τ:=by
  have:=abs_sub_abs_le_abs_sub y2 d; linarith
 have hκ1:|ov|≤5/4:=by
  have:=abs_sub_abs_le_abs_sub ov 1; rw [abs_one] at this; linarith
 have hκ2:|ot|≤5/4:=by
  have:=abs_sub_abs_le_abs_sub ot 1; rw [abs_one] at this; linarith
 have qY:3/4≤|om|:=by
  have:=abs_sub_abs_le_abs_sub 1 om; rw [abs_one,abs_sub_comm] at this; linarith
 have e1:=cI hκ1 AT
 have e2:=cI hκ2 z5
 have:om*y0=-(ov*y1+ot*y2):=by linarith
 have h3:|om| *|y0|≤5/4*(mB+τ)+5/4*(mB+τ):=by
  rw [← abs_mul,this,abs_neg]
  exact (abs_add_le _ _).trans (add_le_add e1 e2)
 by_contra mF
 push Not at mF
 have:3/4*|y0|≤|om| *|y0|:=CK qY (Cz _)
 nlinarith
lemma fk {wi wj wh cj ch f1 x Xi ri η mB:ℝ} (hwj:wj≠0) (hwh:wh≠0)
  (hf:wi*f1=cj/wj-ch/wh) (hx:|x-Xi|≤ri) (hrj:ri≤η*|wj|)
  (hrh:ri≤η*|wh|) (hcj:|cj|≤ mB) (hch:|ch|≤ mB) (_hη:0≤η):
  |wi*f1*(x-Xi)|≤2*η*mB:=by
 have hri:0≤ri:=(Cz _).trans hx
 have hj:ri/|wj|≤η:=by rw [CA (abs_pos.mpr hwj)]; exact hrj
 have hh:ri/|wh|≤η:=by rw [CA (abs_pos.mpr hwh)]; exact hrh
 rw [hf,abs_mul]
 have h1:|cj/wj-ch/wh|≤|cj|/|wj|+|ch|/|wh|:=by
  rw [← abs_div,← abs_div]; exact abs_sub _ _
 have h2:(|cj|/|wj|+|ch|/|wh|)*ri=|cj| *(ri/|wj|)+|ch| *(ri/|wh|):=by
  ring
 have h3:|cj| *(ri/|wj|)≤ mB*η:=
  mul_le_mul hcj hj (div_nonneg hri (Cz _)) ((Cz _).trans hcj)
 have h4:|ch| *(ri/|wh|)≤ mB*η:=
  mul_le_mul hch hh (div_nonneg hri (Cz _)) ((Cz _).trans hch)
 calc |cj/wj-ch/wh| *|x-Xi|≤(|cj|/|wj|+|ch|/|wh|)*ri:=
       mul_le_mul h1 hx (Cz _) (by positivity)
  _≤2*η*mB:=by rw [h2]; linarith
lemma lh {X r:Fin 3→ℝ} {η mB:ℝ} (mC:∀ i j,i≠j→X i≠X j)
  (mD:∀ i j,i≠j→ r i≤η*|X i-X j|) (nt:0≤η) (c:Fin 3→ℝ)
  (hc:c 0+c 1+c 2=0) (hS:∀ i,|c i|≤ mB):
  ∃ f0 f1:ℝ,∀ i,∀ x:ℝ,|x-X i|≤r i→
   |wt X i*(f0+f1*x)-c i|≤2*η*mB:=by
 have w0:=b5 mC 0
 have w1:=b5 mC 1
 have w2:=b5 mC 2
 simp only [gq,jm,i8] at w0 w1 w2
 have w01:X 0-X 1≠0:=w2
 obtain ⟨f1,uw⟩:∃ f1:ℝ,f1=(c 0/(X 1-X 2)-c 1/(X 2-X 0))/(X 0-X 1):=
  ⟨_,rfl⟩
 obtain ⟨f0,q1⟩:∃ f0:ℝ,f0=c 0/(X 1-X 2)-f1*X 0:=⟨_,rfl⟩
 have E0:f0+f1*X 0=c 0/(X 1-X 2):=by rw [q1]; ring
 have E1:f0+f1*X 1=c 1/(X 2-X 0):=by
  rw [q1,uw]; field_simp; ring
 have E2:f0+f1*X 2=c 2/(X 0-X 1):=by
  have yw:c 2=-(c 0+c 1):=by linarith
  rw [q1,uw,yw]
  field_simp
  ring
 refine ⟨f0,f1,fun i x hx=>?_⟩
 fin_cases i
 ·simp only [Fin.zero_eta,Fin.isValue,gq]
  have:(X 1-X 2)*(f0+f1*x)-c 0=(X 1-X 2)*f1*(x-X 0):=by
   have:(X 1-X 2)*(f0+f1*X 0)=c 0:=by rw [E0]; field_simp
   linear_combination this
  rw [this]
  refine fk (wj:=X 2-X 0) (wh:=X 0-X 1) (cj:=c 1) (ch:=c 2) w1 w01 ?_ hx
   ?_ ?_ (hS 1) (hS 2) nt
  ·rw [← E1,← E2]; ring
  ·have:=mD 0 2 (by decide); rwa [abs_sub_comm] at this
  ·exact mD 0 1 (by decide)
 ·simp only [Fin.mk_one,Fin.isValue,jm]
  have:(X 2-X 0)*(f0+f1*x)-c 1=(X 2-X 0)*f1*(x-X 1):=by
   have:(X 2-X 0)*(f0+f1*X 1)=c 1:=by rw [E1]; field_simp
   linear_combination this
  rw [this]
  refine fk (wj:=X 0-X 1) (wh:=X 1-X 2) (cj:=c 2) (ch:=c 0) w01 w0 ?_ hx
   ?_ ?_ (hS 2) (hS 0) nt
  ·rw [← E2,← E0]; ring
  ·have:=mD 1 0 (by decide); rwa [abs_sub_comm] at this
  ·exact mD 1 2 (by decide)
 ·simp only [Fin.reduceFinMk,Fin.isValue,i8]
  have:(X 0-X 1)*(f0+f1*x)-c 2=(X 0-X 1)*f1*(x-X 2):=by
   have:(X 0-X 1)*(f0+f1*X 2)=c 2:=by rw [E2]; field_simp
   linear_combination this
  rw [this]
  refine fk (wj:=X 1-X 2) (wh:=X 2-X 0) (cj:=c 0) (ch:=c 1) w0 w1 ?_ hx
   ?_ ?_ (hS 0) (hS 1) nt
  ·rw [← E0,← E1]; ring
  ·have:=mD 2 1 (by decide); rwa [abs_sub_comm] at this
  ·exact mD 2 0 (by decide)
lemma kN (A : Fin 3 → Fi Pt) (Y : Fin 3 → Pt → ℝ) (Sb : Fin 3 → Fi ℝ)
  (τ R:ℝ)
  (hsum:∀ t∈ai (A 0) (A 1) (A 2),∀ a∈Sb 0,∀ b∈Sb 1,∀ d∈Sb 2,
    |Y 0 t.1-a|<τ→|Y 1 t.2.1-b|<τ→|Y 2 t.2.2-d|<τ→a+b+d=0)
  (Cl:∀ t∈ai (A 0) (A 1) (A 2),R< |Y 0 t.1|→∀ b∈Sb 1,∀ d∈Sb 2,
    |Y 1 t.2.1-b|<τ→|Y 2 t.2.2-d|<τ→False)
  (Ca:∀ t∈ai (A 0) (A 1) (A 2),R< |Y 1 t.2.1|→∀ a∈Sb 0,∀ d∈Sb 2,
    |Y 0 t.1-a|<τ→|Y 2 t.2.2-d|<τ→False)
  (Cs:∀ t∈ai (A 0) (A 1) (A 2),R< |Y 2 t.2.2|→∀ a∈Sb 0,∀ b∈Sb 1,
    |Y 0 t.1-a|<τ→|Y 1 t.2.1-b|<τ→False):
  (eJ A:ℝ)≤∑ z∈aG (Sb 0) (Sb 1) (Sb 2),
    ((ai (bm (A 0) (Y 0) τ z.1) (bm (A 1) (Y 1) τ z.2.1)
      (bm (A 2) (Y 2) τ z.2.2)).card:ℝ)+
    ((((ai (A 0) (A 1) (A 2)).filter
      (fun t=>t.1∈fG (A 0) (Y 0) (Sb 0) τ R∧t.2.1∈A 1)).card:ℝ)+
    (((ai (A 0) (A 1) (A 2)).filter
      (fun t=>t.1∈A 0∧t.2.1∈fG (A 1) (Y 1) (Sb 1) τ R)).card:ℝ)+
    (((ai (A 0) (A 1) (A 2)).filter
      (fun t=>t.1∈A 0∧t.2.2∈fG (A 2) (Y 2) (Sb 2) τ R)).card:ℝ))+
    ((((ai (A 0) (A 1) (A 2)).filter
      (fun t=>t.1∈cf (A 0) (Y 0) R∧t.2.1∈cf (A 1) (Y 1) R)).card:ℝ)+
    (((ai (A 0) (A 1) (A 2)).filter
      (fun t=>t.1∈cf (A 0) (Y 0) R∧t.2.2∈cf (A 2) (Y 2) R)).card:ℝ)+
    (((ai (A 0) (A 1) (A 2)).filter
      (fun t=>t.2.1∈cf (A 1) (Y 1) R∧t.2.2∈cf (A 2) (Y 2) R)).card:ℝ)):=by
 set Tr:=ai (A 0) (A 1) (A 2) with zU
 set Bi:=(aG (Sb 0) (Sb 1) (Sb 2)).biUnion (fun z=>
  ai (bm (A 0) (Y 0) τ z.1) (bm (A 1) (Y 1) τ z.2.1) (bm (A 2) (Y 2) τ z.2.2))
  with hBi
 set R0:=Tr.filter (fun t=>t.1∈fG (A 0) (Y 0) (Sb 0) τ R∧t.2.1∈A 1) with t4
 set R1:=Tr.filter (fun t=>t.1∈A 0∧t.2.1∈fG (A 1) (Y 1) (Sb 1) τ R) with yM
 set R2:=Tr.filter (fun t=>t.1∈A 0∧t.2.2∈fG (A 2) (Y 2) (Sb 2) τ R) with hR2
 set Bg:=Tr.filter (fun t=>t.1∈cf (A 0) (Y 0) R∧t.2.1∈cf (A 1) (Y 1) R)
  with hF01
 set F02:=Tr.filter (fun t=>t.1∈cf (A 0) (Y 0) R∧t.2.2∈cf (A 2) (Y 2) R)
  with hF02
 set F12:=Tr.filter (fun t=>t.2.1∈cf (A 1) (Y 1) R∧t.2.2∈cf (A 2) (Y 2) R)
  with hF12
 have my:Tr⊆Bi∪R0∪R1∪R2∪Bg∪F02∪F12:=by
  rintro ⟨p,q,s⟩ ht
  have p4:=aq.mp ht
  obtain ⟨⟨hp,hq,hs⟩,-,-,-,-⟩:=p4
  simp only at hp hq hs
  simp only [Finset.mem_union]
  by_cases r0:p∈fG (A 0) (Y 0) (Sb 0) τ R
  ·exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
    (rq.mpr ⟨ht,r0,hq⟩))))))
  by_cases r1:q∈fG (A 1) (Y 1) (Sb 1) τ R
  ·exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (rq.mpr ⟨ht,hp,r1⟩)))))
  by_cases r2:s∈fG (A 2) (Y 2) (Sb 2) τ R
  ·exact Or.inl (Or.inl (Or.inl (Or.inr (rq.mpr ⟨ht,hp,r2⟩))))
  by_cases f01:p∈cf (A 0) (Y 0) R∧q∈cf (A 1) (Y 1) R
  ·exact Or.inl (Or.inl (Or.inr (rq.mpr ⟨ht,f01⟩)))
  by_cases f02:p∈cf (A 0) (Y 0) R∧s∈cf (A 2) (Y 2) R
  ·exact Or.inl (Or.inr (rq.mpr ⟨ht,f02⟩))
  by_cases f12:q∈cf (A 1) (Y 1) R∧s∈cf (A 2) (Y 2) R
  ·exact Or.inr (rq.mpr ⟨ht,f12⟩)
  have T0:=fR (A 0) (Y 0) (Sb 0) τ R hp
  have T1:=fR (A 1) (Y 1) (Sb 1) τ R hq
  have T2:=fR (A 2) (Y 2) (Sb 2) τ R hs
  have xk:∀ {i:Fin 3} {x:Pt},x∈cf (A i) (Y i) R→R< |Y i x|:=
   fun hx=>(rq.mp hx).2
  have c0:∃ a∈Sb 0,|Y 0 p-a|<τ:=by
   rcases T0 with h | h | h
   ·exact h
   ·exact absurd h r0
   ·exfalso
    have g1:∃ b∈Sb 1,|Y 1 q-b|<τ:=by
          rcases T1 with h' | h' | h'
          ·exact h'
          ·exact absurd h' r1
          ·exact absurd ⟨h,h'⟩ f01
    have g2:∃ d∈Sb 2,|Y 2 s-d|<τ:=by
          rcases T2 with h' | h' | h'
          ·exact h'
          ·exact absurd h' r2
          ·exact absurd ⟨h,h'⟩ f02
    obtain ⟨b,hb,yJ⟩:=g1
    obtain ⟨d,hd,yC⟩:=g2
    exact Cl _ ht (xk h) b hb d hd yJ yC
  have c1:∃ b∈Sb 1,|Y 1 q-b|<τ:=by
   rcases T1 with h | h | h
   ·exact h
   ·exact absurd h r1
   ·exfalso
    have g0:∃ a∈Sb 0,|Y 0 p-a|<τ:=c0
    have g2:∃ d∈Sb 2,|Y 2 s-d|<τ:=by
          rcases T2 with h' | h' | h'
          ·exact h'
          ·exact absurd h' r2
          ·exact absurd ⟨h,h'⟩ f12
    obtain ⟨a,ha,mZ⟩:=g0
    obtain ⟨d,hd,yC⟩:=g2
    exact Ca _ ht (xk h) a ha d hd mZ yC
  have c2:∃ d∈Sb 2,|Y 2 s-d|<τ:=by
   rcases T2 with h | h | h
   ·exact h
   ·exact absurd h r2
   ·exfalso
    obtain ⟨a,ha,mZ⟩:=c0
    obtain ⟨b,hb,yJ⟩:=c1
    exact Cs _ ht (xk h) a ha b hb mZ yJ
  obtain ⟨a,ha,mZ⟩:=c0
  obtain ⟨b,hb,yJ⟩:=c1
  obtain ⟨d,hd,yC⟩:=c2
  refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ?_)))))
  refine Finset.mem_biUnion.mpr ⟨(a,b,d),?_,?_⟩
  ·exact bj.mpr ⟨⟨ha,hb,hd⟩,hsum _ ht a ha b hb d hd mZ yJ yC⟩
  ·obtain ⟨-,n1,n2,n3,mE⟩:=aq.mp ht
   exact aq.mpr ⟨⟨rq.mpr ⟨hp,mZ⟩,rq.mpr ⟨hq,yJ⟩,
    rq.mpr ⟨hs,yC⟩⟩,n1,n2,n3,mE⟩
 have mz:=AP my
 have u1:=CO (Bi∪R0∪R1∪R2∪Bg∪F02) F12
 have u2:=CO (Bi∪R0∪R1∪R2∪Bg) F02
 have u3:=CO (Bi∪R0∪R1∪R2) Bg
 have u4:=CO (Bi∪R0∪R1) R2
 have u5:=CO (Bi∪R0) R1
 have u6:=CO Bi R0
 have xf:=Finset.card_biUnion_le (s:=aG (Sb 0) (Sb 1) (Sb 2)) (t:=fun z=>
  ai (bm (A 0) (Y 0) τ z.1) (bm (A 1) (Y 1) τ z.2.1) (bm (A 2) (Y 2) τ z.2.2))
 rw [← hBi] at xf
 have BE:Tr.card≤∑ z∈aG (Sb 0) (Sb 1) (Sb 2),
   (ai (bm (A 0) (Y 0) τ z.1) (bm (A 1) (Y 1) τ z.2.1)
     (bm (A 2) (Y 2) τ z.2.2)).card+
   (R0.card+R1.card+R2.card)+(Bg.card+F02.card+F12.card):=by omega
 unfold eJ
 rw [← zU]
 exact_mod_cast BE
lemma kZ (A : Fi Pt) (Y : Pt → ℝ) (S : Fi ℝ) (τ R ϖ θ : ℝ)
  (rx:((A.filter (fun p=>|Y p|≤R∧∀ a∈S,τ≤|Y p-a|)).card:ℝ)≤θ*A.card)
  (hϖ:0≤ϖ) (uQ:ϖ*S.card≤θ):
  ((fG A Y (S.filter (fun x => ϖ * A.card ≤ ((bm A Y τ x).card : ℝ))) τ R).card : ℝ) ≤
    2*θ*A.card:=by
 set Sb:=S.filter (fun x=>ϖ*A.card≤((bm A Y τ x).card:ℝ)) with Cr
 set Sm:=S.filter (fun x=>¬ ϖ*A.card≤((bm A Y τ x).card:ℝ)) with hSm
 have my:fG A Y Sb τ R⊆
   A.filter (fun p=>|Y p|≤R∧∀ a∈S,τ≤|Y p-a|)∪Sm.biUnion (bm A Y τ):=by
  intro p hp
  obtain ⟨sb,Aa,tV⟩:=rq.mp hp
  rw [Finset.mem_union]
  by_cases nR:∀ a∈S,τ≤|Y p-a|
  ·exact Or.inl (rq.mpr ⟨sb,Aa,nR⟩)
  ·push Not at nR
   obtain ⟨a,haS,mZ⟩:=nR
   have A6:a∉Sb:=fun h=>absurd (tV a h) (not_le.mpr mZ)
   have haSm:a∈Sm:=by
    rw [hSm,rq]
    rw [Cr,rq] at A6
    exact ⟨haS,fun h=>A6 ⟨haS,h⟩⟩
   exact Or.inr (Finset.mem_biUnion.mpr ⟨a,haSm,rq.mpr ⟨sb,mZ⟩⟩)
 have h1:=(AP my).trans (CO _ _)
 have h2:=Finset.card_biUnion_le (s:=Sm) (t:=bm A Y τ)
 have h3:∑ x∈Sm,((bm A Y τ x).card:ℝ)≤∑ _x∈S,ϖ*A.card:=by
  calc ∑ x∈Sm,((bm A Y τ x).card:ℝ)≤∑ _x∈Sm,ϖ*A.card:=
          CL (fun x hx=>le_of_lt (not_le.mp (rq.mp hx).2))
   _≤∑ _x∈S,ϖ*A.card:=by
          rw [Finset.sum_const,Finset.sum_const]
          have hc:Sm.card≤S.card:=Finset.card_filter_le _ _
          have:(0:ℝ)≤ϖ*A.card:=mul_nonneg hϖ (Cw _)
          simp only [nsmul_eq_mul]
          have:(Sm.card:ℝ)≤S.card:=by exact_mod_cast hc
          nlinarith
 rw [Finset.sum_const,nsmul_eq_mul] at h3
 have h4:((fG A Y Sb τ R).card:ℝ)≤
   ((A.filter (fun p => |Y p| ≤ R ∧ ∀ a ∈ S, τ ≤ |Y p - a|)).card : ℝ) +
     ∑ x∈Sm,((bm A Y τ x).card:ℝ):=by
  have:=h1.trans (Nat.add_le_add_left h2 _)
  exact_mod_cast this
 have vG:(0:ℝ)≤A.card:=Cw _
 nlinarith
lemma kP {A:Fi Pt} {Y:Pt→ℝ} {R δ:ℝ} (hR:1≤R)
  (oM:(1-δ)*A.card≤((A.filter (fun p=>|Y p|≤1)).card:ℝ)):
  ((cf A Y R).card:ℝ)≤δ*A.card:=by
 have nX:Disjoint (cf A Y R) (A.filter (fun p=>|Y p|≤1)):=by
  rw [Finset.disjoint_left]
  intro p hp sO
  have:=(rq.mp hp).2
  have:=(rq.mp sO).2
  linarith
 have my:cf A Y R∪A.filter (fun p=>|Y p|≤1)⊆A:=
  Finset.union_subset (CM _ _) (CM _ _)
 have:=AP my
 rw [Finset.card_union_of_disjoint nX] at this
 have:((cf A Y R).card:ℝ)+((A.filter (fun p=>|Y p|≤1)).card:ℝ)≤A.card:=by
  exact_mod_cast this
 linarith
lemma jT {e K L x y z:ℝ} (hx:0<x) (hy:0<y) (hz:0<z) (he:0<e)
  (hL:0<L) (hK:0<K) (h1:e≤K*x*z) (h2:e≤K*y*z)
  (h3:L ^ 3*(x*y*z) ^ 2≤e ^ 3):K*x*y≤(K/L) ^ 3*e:=by
 have h4:e ^ 3≤e*(K*x*z)*(K*y*z):=by
  have:=mul_le_mul h1 h2 he.le (by positivity)
  have:=AE this he.le
  nlinarith
 have h5:L ^ 3*(x*y)*(x*y*z ^ 2)≤K ^ 2*e*(x*y*z ^ 2):=by nlinarith
 have h6:L ^ 3*(x*y)≤K ^ 2*e:=le_of_mul_le_mul_right h5 (by positivity)
 rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 nlinarith
lemma lL {m9 κ Λ e ez c0 c1 c2 a0 a1 a2:ℝ} (nM:0≤ m9) (qQ:0≤κ)
  (he:0<e) (_hc0:0≤c0) (_hc1:0≤c1) (_hc2:0≤c2)
  (tW:0<a0) (x3:0<a1) (ha2:0<a2)
  (my:ez ^ 3≤(Λ*(1+κ)) ^ 3*(c0*c1*c2) ^ 2)
  (hext:(m9*Λ) ^ 3*(a0*a1*a2) ^ 2≤e ^ 3):
  (m9/(1+κ)*ez/e) ^ 3≤(c0/a0*(c1/a1)*(c2/a2)) ^ 2:=by
 have Bt:0<1+κ:=by linarith
 have e1:(m9/(1+κ)*ez/e) ^ 3=(m9*ez) ^ 3/((1+κ) ^ 3*e ^ 3):=by
  field_simp
 have e2:(c0/a0*(c1/a1)*(c2/a2)) ^ 2=(c0*c1*c2) ^ 2/(a0*a1*a2) ^ 2:=by
  field_simp
 rw [e1,e2,div_le_div_iff₀ (by positivity) (by positivity)]
 calc (m9 * ez) ^ 3 * (a0 * a1 * a2) ^ 2 = m9 ^ 3 * ez ^ 3 * (a0 * a1 * a2) ^ 2 := by ring
  _≤ m9 ^ 3*((Λ*(1+κ)) ^ 3*(c0*c1*c2) ^ 2)*(a0*a1*a2) ^ 2:=by
       gcongr
  _=(c0*c1*c2) ^ 2*(1+κ) ^ 3*((m9*Λ) ^ 3*(a0*a1*a2) ^ 2):=by ring
  _≤(c0*c1*c2) ^ 2*(1+κ) ^ 3*e ^ 3:=by gcongr
  _=(c0*c1*c2) ^ 2*((1+κ) ^ 3*e ^ 3):=by ring
lemma lJ {u b0 b1 b2 δ:ℝ} (h:1-δ/2<u) (pe:0<δ) (pG:δ≤1)
  (rY:0≤b0) (pY:0≤b1) (yA:0≤b2) (hb0':b0≤1) (wJ:b1≤1) (hb2':b2≤1)
  (pk:u ^ 3≤(b0*b1*b2) ^ 2):1-δ<b0∧1-δ<b1∧1-δ<b2:=by
 have h1:(1-δ) ^ 2≤(1-δ/2) ^ 3:=by nlinarith [sq_nonneg δ]
 have h2:(1-δ/2) ^ 3<u ^ 3:=pow_lt_pow_left₀ h (by linarith) (by norm_num)
 have hp:0≤b0*b1*b2:=by positivity
 have h3:1-δ<b0*b1*b2:=by
  by_contra hle
  push Not at hle
  have:(b0*b1*b2) ^ 2≤(1-δ) ^ 2:=pow_le_pow_left₀ hp hle 2
  linarith
 have oj:b1*b2≤1:=by nlinarith
 have h02:b0*b2≤1:=by nlinarith
 have sh:b0*b1≤1:=by nlinarith
 refine ⟨?_,?_,?_⟩<;>nlinarith
lemma dC {C δ ξ σ' m g Q:ℝ} (hC:8≤C) (mI:δ=1/(9*C))
  (pw:ξ=δ ^ 2/10000) (tn:1-ξ/8≤σ') (tl:σ'≤1) (yL:0≤g) (xC:g≤δ)
  (n1:σ'*(1-ξ/4-3*C*g ^ 2)≤ m) (n2:m≤1-2/3*g)
  (n4:m ^ 2-Q≤12*Real.sqrt (3*(1-m))) (n5:Q≤(1-δ/2)*m):False:=by
 have rn:0<C:=by linarith
 have pI:0<δ:=by rw [mI]; positivity
 have Bk:C*δ=1/9:=by rw [mI]; field_simp
 have hδle:δ≤1/72:=by
  rw [mI,div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
 have hξpos:0<ξ:=by rw [pw]; positivity
 have zh:ξ≤δ/720000:=by rw [pw]; nlinarith
 have nM:0≤σ':=by nlinarith
 have hg2:3*C*g ^ 2≤g/3:=by
  have:3*C*g ^ 2≤3*C*δ*g:=by
   have:=AE xC (by positivity:0≤3*C*g)
   nlinarith
  rw [show 3*C*δ*g=3*(C*δ)*g by ring,Bk] at this
  linarith
 have pg:σ'*(1-ξ/4)-g/3≤ m:=by
  have:σ'*(3*C*g ^ 2)≤g/3:=by
   have h0:0≤3*C*g ^ 2:=by positivity
   nlinarith
  nlinarith
 have hg98:g≤9*ξ/8:=by nlinarith
 have hg2':3*C*g ^ 2≤ξ/1000:=by
  have h1:g ^ 2≤(9*ξ/8) ^ 2:=pow_le_pow_left₀ yL hg98 2
  have h2:3*C*g ^ 2≤3*C*(9*ξ/8) ^ 2:=by nlinarith
  have h3:C*ξ≤1/6480000:=by
   have:C*ξ≤C*(δ/720000):=AE zh rn.le
   rw [show C*(δ/720000)=C*δ/720000 by ring,Bk] at this
   linarith
  nlinarith
 have hmlow:1-ξ/2≤ m:=by nlinarith
 have hm1':m≤1:=by linarith
 have p5:Real.sqrt (3*(1-m))≤δ/50:=by
  have:3*(1-m)≤(δ/50) ^ 2:=by nlinarith
  calc Real.sqrt (3*(1-m))≤Real.sqrt ((δ/50) ^ 2):=Real.sqrt_le_sqrt this
   _=δ/50:=Real.sqrt_sq (by positivity)
 have hA:m*(m-1+δ/2)≤12*(δ/50):=by nlinarith
 have hB1:99/100≤ m:=by nlinarith
 have hB2:49/100*δ≤ m-1+δ/2:=by nlinarith
 have hB:99/100*(49/100*δ)≤ m*(m-1+δ/2):=
  mul_le_mul hB1 hB2 (by positivity) (by linarith)
 nlinarith
lemma dQ {k M:ℕ} {c η:ℝ} {P:Fi Pt} {A:Fin 3→Fi Pt}
  {X r:Fin 3→ℝ} (mx:ka k M c η P A X r) (l0 l1 H:ℝ) (hH:H≠0)
  {t:Pt×Pt×Pt} (ht:t∈ai (A 0) (A 1) (A 2)):
  ∃ om ov ot:ℝ,|om-1|≤2*η∧|ov-1|≤2*η∧|ot-1|≤2*η∧
   om*Yh X l0 l1 H 0 t.1+ov*Yh X l0 l1 H 1 t.2.1+ot*Yh X l0 l1 H 2 t.2.2=0:=by
 obtain ⟨⟨m1,m2,m3⟩,-,-,-,mE⟩:=aq.mp ht
 exact lS mx.ne mx.ratio (mx.strip 0 _ m1) (mx.strip 1 _ m2)
  (mx.strip 2 _ m3) (eg mE) l0 l1 H hH
lemma lE {k M:ℕ} {c η:ℝ} {P:Fi Pt} {A:Fin 3→Fi Pt}
  {X r:Fin 3→ℝ} (mx:ka k M c η P A X r) {l0 l1 H:ℝ} (hH:H≠0)
  {S:Fin 3→Fi ℝ} {τ mB:ℝ} (mO:∀ i,∀ a∈S i,|a|≤ mB)
  (pd:∀ a∈S 0,∀ b∈S 1,∀ d∈S 2,a+b+d≠0→4*τ≤|a+b+d|)
  (oA:6*η*(mB+τ)≤τ):
  ∀ t∈ai (A 0) (A 1) (A 2),∀ a∈S 0,∀ b∈S 1,∀ d∈S 2,
   |Yh X l0 l1 H 0 t.1-a|<τ→|Yh X l0 l1 H 1 t.2.1-b|<τ→
   |Yh X l0 l1 H 2 t.2.2-d|<τ→a+b+d=0:=by
 intro t ht a ha b hb d hd h0 h1 h2
 obtain ⟨om,ov,ot,k0,k1,k2,qu⟩:=dQ mx l0 l1 H hH ht
 have:=fD k0 k1 k2 qu h0 h1 h2 (mO 0 a ha) (mO 1 b hb)
  (mO 2 d hd) oA
 by_contra mC
 have:=pd a ha b hb d hd mC
 linarith
lemma lz {k M:ℕ} {c η:ℝ} {P:Fi Pt} {A:Fin 3→Fi Pt}
  {X r:Fin 3→ℝ} (mx:ka k M c η P A X r) {l0 l1 H:ℝ} (hH:H≠0)
  {S:Fin 3→Fi ℝ} {τ mB R:ℝ} (mO:∀ i,∀ a∈S i,|a|≤ mB)
  (hη:η≤1/8) (hR:6*(mB+τ)≤R) (p3:0<τ) (hS:0≤ mB):
  (∀ t∈ai (A 0) (A 1) (A 2),R< |Yh X l0 l1 H 0 t.1|→∀ b∈S 1,∀ d∈S 2,
    |Yh X l0 l1 H 1 t.2.1-b|<τ→|Yh X l0 l1 H 2 t.2.2-d|<τ→False)∧
  (∀ t∈ai (A 0) (A 1) (A 2),R< |Yh X l0 l1 H 1 t.2.1|→∀ a∈S 0,∀ d∈S 2,
    |Yh X l0 l1 H 0 t.1-a|<τ→|Yh X l0 l1 H 2 t.2.2-d|<τ→False)∧
  (∀ t∈ai (A 0) (A 1) (A 2),R< |Yh X l0 l1 H 2 t.2.2|→∀ a∈S 0,∀ b∈S 1,
    |Yh X l0 l1 H 0 t.1-a|<τ→|Yh X l0 l1 H 1 t.2.1-b|<τ→False):=by
 refine ⟨?_,?_,?_⟩
 ·intro t ht oD b hb d hd h1 h2
  obtain ⟨om,ov,ot,k0,k1,k2,qu⟩:=dQ mx l0 l1 H hH ht
  have:=b8 k0 k1 k2 qu h1 h2 (mO 1 b hb) (mO 2 d hd) hη hR p3 hS
  linarith
 ·intro t ht oD a ha d hd h0 h2
  obtain ⟨om,ov,ot,k0,k1,k2,qu⟩:=dQ mx l0 l1 H hH ht
  have sS:ov*Yh X l0 l1 H 1 t.2.1+om*Yh X l0 l1 H 0 t.1+
    ot*Yh X l0 l1 H 2 t.2.2=0:=by linarith
  have:=b8 k1 k0 k2 sS h0 h2 (mO 0 a ha) (mO 2 d hd) hη hR p3 hS
  linarith
 ·intro t ht oD a ha b hb h0 h1
  obtain ⟨om,ov,ot,k0,k1,k2,qu⟩:=dQ mx l0 l1 H hH ht
  have sS:ot*Yh X l0 l1 H 2 t.2.2+om*Yh X l0 l1 H 0 t.1+
    ov*Yh X l0 l1 H 1 t.2.1=0:=by linarith
  have:=b8 k2 k0 k1 sS h0 h1 (mO 0 a ha) (mO 1 b hb) hη hR p3 hS
  linarith
lemma k4 {k:ℕ} {A:Fin 3→Fi Pt} {P:Fi Pt} (hP:ao k P)
  (hA:∀ i,A i⊆P) (ha:∀ i,0<(A i).card) {L C:ℝ} (hL:0<L) (hk:0<k)
  (hLC:((k:ℝ)/L) ^ 3≤C)
  (hext:L ^ 3*(((A 0).card:ℝ)*(A 1).card*(A 2).card) ^ 2≤(eJ A:ℝ) ^ 3):
  0<(eJ A:ℝ)∧
  (k:ℝ)*(A 0).card*(A 1).card≤C*eJ A∧
  (k:ℝ)*(A 0).card*(A 2).card≤C*eJ A∧
  (k:ℝ)*(A 1).card*(A 2).card≤C*eJ A:=by
 obtain ⟨sh,h02,oj⟩:=iH hP hA
 have a0:(0:ℝ)<(A 0).card:=by exact_mod_cast ha 0
 have a1:(0:ℝ)<(A 1).card:=by exact_mod_cast ha 1
 have a2:(0:ℝ)<(A 2).card:=by exact_mod_cast ha 2
 have hk':(0:ℝ)<k:=by exact_mod_cast hk
 have he:0<(eJ A:ℝ):=by
  have h1:0<L ^ 3*(((A 0).card:ℝ)*(A 1).card*(A 2).card) ^ 2:=by positivity
  have h2:0<(eJ A:ℝ) ^ 3:=lt_of_lt_of_le h1 hext
  by_contra hle
  push Not at hle
  have:(eJ A:ℝ)=0:=le_antisymm hle (Cw _)
  rw [this] at h2; norm_num at h2
 refine ⟨he,?_,?_,?_⟩
 ·have:=jT a0 a1 a2 he hL hk' h02 oj hext
  nlinarith
 ·have h3:L ^ 3*(((A 0).card:ℝ)*(A 2).card*(A 1).card) ^ 2≤(eJ A:ℝ) ^ 3:=by
   have:(((A 0).card:ℝ)*(A 2).card*(A 1).card)=
    ((A 0).card:ℝ)*(A 1).card*(A 2).card:=by ring
   rw [this]; exact hext
  have h12':(eJ A:ℝ)≤k*(A 2).card*(A 1).card:=by linarith [oj]
  have:=jT a0 a2 a1 he hL hk' sh h12' h3
  nlinarith
 ·have h3:L ^ 3*(((A 1).card:ℝ)*(A 2).card*(A 0).card) ^ 2≤(eJ A:ℝ) ^ 3:=by
   have:(((A 1).card:ℝ)*(A 2).card*(A 0).card)=
    ((A 0).card:ℝ)*(A 1).card*(A 2).card:=by ring
   rw [this]; exact hext
  have h01':(eJ A:ℝ)≤k*(A 1).card*(A 0).card:=by linarith [sh]
  have h02':(eJ A:ℝ)≤k*(A 2).card*(A 0).card:=by linarith [h02]
  have:=jT a1 a2 a0 he hL hk' h01' h02' h3
  nlinarith
lemma gn {K u v a b s t D:ℝ} (hK:0≤K) (_hu0:0≤u) (hv0:0≤v)
  (hu:u≤ s*a) (hv:v≤t*b) (hs:0≤ s) (ht:0≤t) (ha:0≤a)
  (hD:K*a*b≤D):K*u*v≤ s*t*D:=by
 calc K*u*v≤K*(s*a)*v:=
       CK (AE hu hK) hv0
  _≤K*(s*a)*(t*b):=AE hv (by positivity)
  _=s*t*(K*a*b):=by ring
  _≤ s*t*D:=AE hD (by positivity)
lemma ea {k M:ℕ} {c η:ℝ} {P:Fi Pt} {A:Fin 3→Fi Pt}
  {X r:Fin 3→ℝ} (mx:ka k M c η P A X r) {l0 l1 H:ℝ} (hH:H≠0)
  (Sb:Fin 3→Fi ℝ) {τ mB R θ g C:ℝ} (mO:∀ i,∀ a∈Sb i,|a|≤ mB)
  (pd:∀ a∈Sb 0,∀ b∈Sb 1,∀ d∈Sb 2,a+b+d≠0→4*τ≤|a+b+d|)
  (oA:6*η*(mB+τ)≤τ) (hη:η≤1/8) (hR:6*(mB+τ)≤R) (p3:0<τ)
  (hS0:0≤ mB) (nh:0≤θ) (hg:0≤g)
  (rx:∀ i,((fG (A i) (Yh X l0 l1 H i) (Sb i) τ R).card:ℝ)≤2*θ*(A i).card)
  (oD:∀ i,((cf (A i) (Yh X l0 l1 H i) R).card:ℝ)≤g*(A i).card)
  (AK:(k:ℝ)*(A 0).card*(A 1).card≤C*eJ A)
  (d02:(k:ℝ)*(A 0).card*(A 2).card≤C*eJ A)
  (d12:(k:ℝ)*(A 1).card*(A 2).card≤C*eJ A):
  (eJ A:ℝ)*(1-6*θ*C-3*C*g ^ 2)≤∑ z∈aG (Sb 0) (Sb 1) (Sb 2),
    ((ai (bm (A 0) (Yh X l0 l1 H 0) τ z.1) (bm (A 1) (Yh X l0 l1 H 1) τ z.2.1)
      (bm (A 2) (Yh X l0 l1 H 2) τ z.2.2)).card:ℝ):=by
 have hP:=mx.gF.1
 have hA:=mx.sub
 obtain ⟨f0,f1,f2⟩:=lz mx hH mO hη hR p3 hS0
 have p9:=kN A (Yh X l0 l1 H) Sb τ R
  (lE mx hH mO pd oA) f0 f1 f2
 have hk:(0:ℝ)≤k:=Cw _
 have n:∀ (B:Fi Pt),(0:ℝ)≤B.card:=fun B=>Cw _
 have r0:=cT hP (hA 0) (hA 1) (hA 2)
  (fG (A 0) (Yh X l0 l1 H 0) (Sb 0) τ R) (A 1)
 have r1:=cT hP (hA 0) (hA 1) (hA 2) (A 0)
  (fG (A 1) (Yh X l0 l1 H 1) (Sb 1) τ R)
 have r2:=dF hP (hA 0) (hA 1) (hA 2) (A 0)
  (fG (A 2) (Yh X l0 l1 H 2) (Sb 2) τ R)
 have e01:=cT hP (hA 0) (hA 1) (hA 2)
  (cf (A 0) (Yh X l0 l1 H 0) R) (cf (A 1) (Yh X l0 l1 H 1) R)
 have e02:=dF hP (hA 0) (hA 1) (hA 2)
  (cf (A 0) (Yh X l0 l1 H 0) R) (cf (A 2) (Yh X l0 l1 H 2) R)
 have e12:=fp hP (hA 0) (hA 1) (hA 2)
  (cf (A 1) (Yh X l0 l1 H 1) R) (cf (A 2) (Yh X l0 l1 H 2) R)
 have xN:0≤2*θ:=by linarith
 have b0:=gn hk (n _) (n _) (rx 0) (le_of_eq (one_mul _).symm) xN zero_le_one
  (n _) AK
 have b1:=gn hk (n _) (n _) (le_of_eq (one_mul _).symm) (rx 1) zero_le_one xN
  (n _) AK
 have b2:=gn hk (n _) (n _) (le_of_eq (one_mul _).symm) (rx 2) zero_le_one xN
  (n _) d02
 have c01:=gn hk (n _) (n _) (oD 0) (oD 1) hg hg (n _) AK
 have c02:=gn hk (n _) (n _) (oD 0) (oD 2) hg hg (n _) d02
 have c12:=gn hk (n _) (n _) (oD 1) (oD 2) hg hg (n _) d12
 nlinarith
lemma kH {w y x l0 l1 H f0 f1 c τ η mB:ℝ} (hH:0<H)
  (hY:|w*(y-(l0+l1*x))/H-c|<τ) (hF:|w*(f0+f1*x)-c|≤2*η*mB)
  (p3:τ≤1/4) (rQ:2*η*mB≤1/4):
  |w*(y-((l0+H*f0)+(l1+H*f1)*x))|≤H/2:=by
 have e:w*(y-((l0+H*f0)+(l1+H*f1)*x))=
   H*((w*(y-(l0+l1*x))/H-c)-(w*(f0+f1*x)-c)):=by
  field_simp; ring
 rw [e,abs_mul,abs_of_pos hH]
 have:=abs_sub (w*(y-(l0+l1*x))/H-c) (w*(f0+f1*x)-c)
 have h2:|w*(y-(l0+l1*x))/H-c-(w*(f0+f1*x)-c)|≤1/2:=by linarith
 calc H*|w*(y-(l0+l1*x))/H-c-(w*(f0+f1*x)-c)|≤H*(1/2):=
       AE h2 hH.le
  _=H/2:=by ring
lemma fO {A:Fin 3→Fi Pt} {X r:Fin 3→ℝ}
  {η δ H l0 l1 τ mB:ℝ} (nQ:∀ i,∀ p∈A i,|p.1-X i|≤r i)
  (mC:∀ i j,i≠j→X i≠X j) (mD:∀ i j,i≠j→ r i≤η*|X i-X j|)
  (nt:0≤η) (hH:0<H) (p3:τ≤1/4) (rQ:2*η*mB≤1/4)
  (c:Fin 3→ℝ) (hc:c 0+c 1+c 2=0) (hS:∀ i,|c i|≤ mB)
  (nJ:∀ i,(1-δ)*(A i).card≤((bm (A i) (Yh X l0 l1 H i) τ (c i)).card:ℝ)):
  ∃ rJ rH,l4 A X δ (H/2) rJ rH:=by
 obtain ⟨f0,f1,hf⟩:=lh mC mD nt c hc hS
 refine ⟨l0+H*f0,l1+H*f1,fun i=>(nJ i).trans ?_⟩
 refine Nat.cast_le.mpr (AP ?_)
 intro p hp
 obtain ⟨sb,hpc⟩:=rq.mp hp
 refine rq.mpr ⟨sb,?_⟩
 exact kH hH hpc (hf i p.1 (nQ i p sb)) p3 rQ
lemma lg (A:Fi Pt) (Y:Pt→ℝ) (S:Fi ℝ) (τ R:ℝ) (hA:0<A.card)
  (nq:∀ a∈S,∀ b∈S,a≠b→2*τ≤|a-b|) (hSR:∀ a∈S,|a|+τ≤R):
  ∑ a∈S,((bm A Y τ a).card:ℝ)/A.card≤1-((cf A Y R).card:ℝ)/A.card:=by
 have h:=lr A Y S τ R nq hSR
 have yk:(0:ℝ)<A.card:=by exact_mod_cast hA
 rw [← Finset.sum_div,CA yk,sub_mul,div_mul_cancel₀ _ yk.ne',one_mul]
 linarith
lemma ln {A:Fi Pt} {X:Fin 3→ℝ} {l0 l1 H R δ:ℝ} {i:Fin 3} (hH:0<H)
  (hR:1≤R) (hA:0<A.card)
  (oM:(1-δ)*A.card≤
    ((A.filter (fun p=>|wt X i*(p.2-(l0+l1*p.1))|≤H)).card:ℝ)):
  ((cf A (Yh X l0 l1 H i) R).card:ℝ)/A.card≤δ:=by
 have yk:(0:ℝ)<A.card:=by exact_mod_cast hA
 rw [CA yk]
 refine kP hR ?_
 have:A.filter (fun p=>|Yh X l0 l1 H i p|≤1)=
   A.filter (fun p=>|wt X i*(p.2-(l0+l1*p.1))|≤H):=
  Finset.filter_congr (fun p _=>i5 hH i p)
 rw [this]; exact oM
lemma dH {k:ℕ} {Λ C δ ξ m9 κ θ:ℝ} (rv:0<Λ) (rM:Λ≤k)
  (hC:C=(2*k/Λ) ^ 3) (mI:δ=1/(9*C)) (pw:ξ=δ ^ 2/10000)
  (nM:m9=1-ξ/16) (qQ:κ=ξ/16) (nh:θ=ξ/(24*C)):
  0<k∧8≤C∧0<δ∧δ≤1/72∧0<ξ∧ξ≤1∧1/2≤ m9∧m9≤1∧0≤κ∧
   0≤θ∧6*θ*C=ξ/4∧((k:ℝ)/(m9*Λ)) ^ 3≤C∧
   1-ξ/8≤ m9/(1+κ)∧m9/(1+κ)≤1:=by
 have hk:(0:ℝ)<k:=lt_of_lt_of_le rv rM
 have hkn:0<k:=by exact_mod_cast hk
 have h1:1≤k/Λ:=by rw [le_div_iff₀ rv]; linarith
 have zz:8≤C:=by
  rw [hC,mul_div_assoc]
  have:(2:ℝ)≤2*(k/Λ):=by linarith
  calc (8:ℝ)=2 ^ 3:=by norm_num
   _≤(2*(k/Λ)) ^ 3:=pow_le_pow_left₀ (by norm_num) this 3
 have pe:0<δ:=by rw [mI]; positivity
 have pG:δ≤1/72:=by
  rw [mI,div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
 have uD:0<ξ:=by rw [pw]; positivity
 have uP:ξ≤1:=by rw [pw]; nlinarith
 have tn:1/2≤ m9:=by rw [nM]; linarith
 have tl:m9≤1:=by rw [nM]; linarith
 have qY:0≤κ:=by rw [qQ]; positivity
 refine ⟨hkn,zz,pe,pG,uD,uP,tn,tl,qY,?_,?_,?_,?_,?_⟩
 ·rw [nh]; positivity
 ·rw [nh]; field_simp; ring
 ·rw [hC]
  have:(k:ℝ)/(m9*Λ)≤2*k/Λ:=by
   rw [div_le_div_iff₀ (by positivity) rv]
   nlinarith [mul_nonneg (mul_pos hk rv).le (by linarith:(0:ℝ)≤2*m9-1)]
  exact pow_le_pow_left₀ (by positivity) this 3
 ·rw [le_div_iff₀ (by linarith),nM,qQ]
  nlinarith
 ·rw [div_le_one (by linarith)]; linarith
lemma jF {ι:Type*} (T:Fi ι) (u:ι→ℝ) (b:ℝ) (hu:∀ z,0≤u z)
  (hb:∀ z∈T,u z≤b):∑ z∈T,u z ^ 2≤b*∑ z∈T,u z:=by
 rw [Finset.mul_sum]
 refine CL (fun z hz=>?_)
 have:=hb z hz
 have:=hu z
 nlinarith
set_option maxHeartbeats 800000 in
lemma gf {k M:ℕ} {c η:ℝ} {P:Fi Pt} {A:Fin 3→Fi Pt}
  {X r:Fin 3→ℝ}
  (mx:ka k M c η P A X r) (ha:∀ i,0<(A i).card)
  {Λ C δ ξ m9 κ θ:ℝ} (rv:0<Λ) (rM:Λ≤k)
  (hC:C=(2*k/Λ) ^ 3) (mI:δ=1/(9*C)) (pw:ξ=δ ^ 2/10000)
  (nM:m9=1-ξ/16) (qQ:κ=ξ/16) (nh:θ=ξ/(24*C))
  (hext:(m9*Λ) ^ 3*(((A 0).card:ℝ)*(A 1).card*(A 2).card) ^ 2≤(eJ A:ℝ) ^ 3)
  {H l0 l1:ℝ} (hH:0<H) (oM:l4 A X δ H l0 l1)
  (m5:∀ rJ rH,¬ l4 A X δ (H/2) rJ rH)
  (S:Fin 3→Fi ℝ) {τ mB R ϖ:ℝ} (p3:0<τ) (xc:τ≤1/4)
  (mO:∀ i,∀ a∈S i,|a|≤ mB) (qX:0≤ mB)
  (nq:∀ i,∀ a∈S i,∀ b∈S i,a≠b→2*τ≤|a-b|)
  (pd:∀ a∈S 0,∀ b∈S 1,∀ d∈S 2,a+b+d≠0→4*τ≤|a+b+d|)
  (hR:6*(mB+τ)≤R) (yM:1≤R)
  (nt:0≤η) (hη8:η≤1/8) (oA:6*η*(mB+τ)≤τ)
  (rQ:2*η*mB≤1/4)
  (rx:∀ i,(((A i).filter (fun p=>|Yh X l0 l1 H i p|≤R∧
    ∀ a∈S i,τ≤|Yh X l0 l1 H i p-a|)).card:ℝ)≤θ*(A i).card)
  (hϖ:0≤ϖ) (uQ:∀ i,ϖ*(S i).card≤θ)
  (my:∀ B:Fin 3→Fi Pt,(∀ i,B i⊆A i)→(∀ i,ϖ*(A i).card≤(B i).card)→
    (eJ B:ℝ) ^ 3≤(Λ*(1+κ)) ^ 3*(((B 0).card:ℝ)*(B 1).card*(B 2).card) ^ 2):
  False:=by
 obtain ⟨hk,zz,pe,pG,uD,uP,tn,tl,qY,ur,hθC,hLC,zL,Ar⟩:=
  dH rv rM hC mI pw nM qQ nh
 have hP:=mx.gF.1
 have hA:=mx.sub
 have x7:(0:ℝ)< m9:=by linarith
 have Cp:0< m9*Λ:=mul_pos x7 rv
 obtain ⟨he,AK,d02,d12⟩:=k4 hP hA ha Cp hk hLC hext
 have qv:∀ i,(0:ℝ)<(A i).card:=fun i=>by exact_mod_cast ha i
 obtain ⟨Sb,Cr⟩:∃ Sb:Fin 3→Fi ℝ,Sb=fun i=>(S i).filter
   (fun x=>ϖ*(A i).card≤((bm (A i) (Yh X l0 l1 H i) τ x).card:ℝ)):=⟨_,rfl⟩
 have rO:∀ i,Sb i⊆S i:=fun i=>by rw [Cr]; exact CM _ _
 have qG:∀ i,∀ x∈Sb i,
   ϖ*(A i).card≤((bm (A i) (Yh X l0 l1 H i) τ x).card:ℝ):=
  fun i x hx=>by rw [Cr] at hx; exact (rq.mp hx).2
 obtain ⟨f,hf⟩:∃ f:Fin 3→ℝ,
   f=fun i=>((cf (A i) (Yh X l0 l1 H i) R).card:ℝ)/(A i).card:=⟨_,rfl⟩
 have wz:∀ i,f i≤δ:=fun i=>by rw [hf]; exact ln hH yM (ha i) (oM i)
 have q1:∀ i,0≤f i:=fun i=>by rw [hf]; positivity
 obtain ⟨g,hg⟩:∃ g:ℝ,g=max (f 0) (max (f 1) (f 2)):=⟨_,rfl⟩
 have yL:0≤g:=hg ▸ le_max_of_le_left (q1 0)
 have xC:g≤δ:=hg ▸ max_le (wz 0) (max_le (wz 1) (wz 2))
 have hfg:∀ i,f i≤g:=by
  intro i; fin_cases i
  ·exact hg ▸ le_max_left _ _
  ·exact hg ▸ (le_max_left _ _).trans (le_max_right _ _)
  ·exact hg ▸ (le_max_right _ _).trans (le_max_right _ _)
 have oD:∀ i,((cf (A i) (Yh X l0 l1 H i) R).card:ℝ)≤g*(A i).card:=by
  intro i
  have:=hfg i
  rw [hf] at this
  simp only at this
  rwa [CA (qv i)] at this
 have zI:∀ i,
   ((fG (A i) (Yh X l0 l1 H i) (Sb i) τ R).card:ℝ)≤2*θ*(A i).card:=by
  intro i
  rw [Cr]
  exact kZ (A i) (Yh X l0 l1 H i) (S i) τ R ϖ θ (rx i) hϖ (uQ i)
 have oL:∀ i,∀ a∈Sb i,|a|≤ mB:=fun i a ha=>mO i a (rO i ha)
 have Ct:∀ a∈Sb 0,∀ b∈Sb 1,∀ d∈Sb 2,a+b+d≠0→4*τ≤|a+b+d|:=
  fun a ha b hb d hd=>pd a (rO 0 ha) b (rO 1 hb) d (rO 2 hd)
 have nA:=ea mx hH.ne' Sb oL Ct oA hη8 hR p3 qX ur
  yL zI oD AK d02 d12
 rw [hθC] at nA
 have hs:∀ i,∑ a∈Sb i,((bm (A i) (Yh X l0 l1 H i) τ a).card:ℝ)/(A i).card≤
   1-f i:=by
  intro i
  rw [hf]
  exact lg (A i) (Yh X l0 l1 H i) (Sb i) τ R (ha i)
   (fun a ha b hb hab=>nq i a (rO i ha) b (rO i hb) hab)
   (fun a ha=>by have:=oL i a ha; linarith)
 obtain ⟨u,hu⟩:∃ u:ℝ×ℝ×ℝ→ℝ,u=fun z=>m9/(1+κ)*
   ((ai (bm (A 0) (Yh X l0 l1 H 0) τ z.1) (bm (A 1) (Yh X l0 l1 H 1) τ z.2.1)
     (bm (A 2) (Yh X l0 l1 H 2) τ z.2.2)).card:ℝ)/eJ A:=⟨_,rfl⟩
 have pH:∀ z,0≤u z:=fun z=>by
  rw [hu]
  have:0≤ m9/(1+κ):=by
   have:(0:ℝ)< m9:=by linarith
   positivity
  positivity
 have pk:∀ z∈aG (Sb 0) (Sb 1) (Sb 2),u z ^ 3≤
   (((bm (A 0) (Yh X l0 l1 H 0) τ z.1).card : ℝ) / (A 0).card *
     (((bm (A 1) (Yh X l0 l1 H 1) τ z.2.1).card:ℝ)/(A 1).card)*
     (((bm (A 2) (Yh X l0 l1 H 2) τ z.2.2).card:ℝ)/(A 2).card)) ^ 2:=by
  intro z hz
  obtain ⟨⟨rC,oI,qz⟩,-⟩:=bj.mp hz
  have hB:=my ![bm (A 0) (Yh X l0 l1 H 0) τ z.1,bm (A 1) (Yh X l0 l1 H 1) τ z.2.1,
   bm (A 2) (Yh X l0 l1 H 2) τ z.2.2] (fun i=>by
    fin_cases i<;>exact fM _ _ _ _) (fun i=>by
    fin_cases i
    ·exact qG 0 _ rC
    ·exact qG 1 _ oI
    ·exact qG 2 _ qz)
  rw [hu]
  exact lL (by linarith) qY he (Cw _)
   (Cw _) (Cw _) (qv 0) (qv 1) (qv 2) hB hext
 have conc:=kn (Sb 0) (Sb 1) (Sb 2)
  (fun a=>((bm (A 0) (Yh X l0 l1 H 0) τ a).card:ℝ)/(A 0).card)
  (fun a=>((bm (A 1) (Yh X l0 l1 H 1) τ a).card:ℝ)/(A 1).card)
  (fun a=>((bm (A 2) (Yh X l0 l1 H 2) τ a).card:ℝ)/(A 2).card)
  (fun _=>div_nonneg (Cw _) (Cw _))
  (fun _=>div_nonneg (Cw _) (Cw _))
  (fun _=>div_nonneg (Cw _) (Cw _))
  (f 0) (f 1) (f 2) (q1 0) (q1 1) (q1 2) (hs 0) (hs 1) (hs 2) u pH pk
 obtain ⟨c0,c1,c2,c3⟩:=conc
 set m:=∑ z∈aG (Sb 0) (Sb 1) (Sb 2),u z with hm
 have n1:m9/(1+κ)*(1-ξ/4-3*C*g ^ 2)≤ m:=by
  have e1:m=m9/(1+κ)*(∑ z∈aG (Sb 0) (Sb 1) (Sb 2),
    ((ai (bm (A 0) (Yh X l0 l1 H 0) τ z.1) (bm (A 1) (Yh X l0 l1 H 1) τ z.2.1)
      (bm (A 2) (Yh X l0 l1 H 2) τ z.2.2)).card:ℝ))/eJ A:=by
   rw [hm,hu,Finset.mul_sum,Finset.sum_div]
  rw [e1,le_div_iff₀ he]
  have zl:0≤ m9/(1+κ):=by
   have:(0:ℝ)< m9:=by linarith
   positivity
  have:=AE nA zl
  linarith
 have n2:m≤1-2/3*g:=by
  have:g≤3/2*(1-m):=by
   rw [hg]
   refine max_le ?_ (max_le ?_ ?_)<;>linarith
  linarith
 by_cases hex:∃ z∈aG (Sb 0) (Sb 1) (Sb 2),1-δ/2<u z
 ·obtain ⟨z,hz,hzu⟩:=hex
  obtain ⟨⟨rC,oI,qz⟩,hzs⟩:=bj.mp hz
  have hle:∀ i (a:ℝ),((bm (A i) (Yh X l0 l1 H i) τ a).card:ℝ)/(A i).card≤1:=
   fun i a=>by
    rw [div_le_one (qv i)]
    exact_mod_cast AP (fM _ _ _ _)
  obtain ⟨b0,b1,b2⟩:=lJ hzu pe (by linarith)
   (div_nonneg (Cw _) (Cw _))
   (div_nonneg (Cw _) (Cw _))
   (div_nonneg (Cw _) (Cw _))
   (hle 0 z.1) (hle 1 z.2.1) (hle 2 z.2.2) (pk z hz)
  have nJ:∀ i,(1-δ)*(A i).card≤
    ((bm (A i) (Yh X l0 l1 H i) τ (![z.1,z.2.1,z.2.2] i)).card:ℝ):=by
   intro i
   fin_cases i
   ·have:=(lt_div_iff₀ (qv 0)).mp b0; exact this.le
   ·have:=(lt_div_iff₀ (qv 1)).mp b1; exact this.le
   ·have:=(lt_div_iff₀ (qv 2)).mp b2; exact this.le
  obtain ⟨rJ,rH,hw⟩:=fO mx.strip mx.ne mx.ratio nt hH xc
   rQ ![z.1,z.2.1,z.2.2] hzs (fun i=>by
    fin_cases i
    ·exact oL 0 _ rC
    ·exact oL 1 _ oI
    ·exact oL 2 _ qz) nJ
  exact m5 rJ rH hw
 ·push Not at hex
  exact dC zz mI pw zL Ar yL xC n1 n2 c3
   (jF _ u _ pH hex)
end bt
end aW
end
section
open Set Filter Topology MeasureTheory
namespace aW
open scoped Classical
namespace bt
lemma gK {Q:ℕ→Fi Pt} (hQ:∀ n,(Q n).Nonempty)
  {μ:Pr Pt} (og:Te (fun n=>ag id (Q n) (hQ n)) AB (𝓝 μ))
  {F:Set Pt} (hF:IsClosed F) {c:ℝ}
  (mG:∀ n,c*(Q n).card≤af id (Q n) F):
  c≤((μ:Me Pt) F).toReal:=by
 by_contra h
 push Not at h
 obtain ⟨n,hn⟩:=(aj og hF h).exists
 linarith [mG n]
lemma iC {Q A:ℕ→Fi Pt} (hQ:∀ n,(Q n).Nonempty)
  (hA:∀ n,(A n).Nonempty) {μ:Pr Pt}
  (og:Te (fun n=>ag id (Q n) (hQ n)) AB (𝓝 μ))
  (f:ℕ→Pt→Pt) (hinj:∀ n,Function.Injective (f n))
  {α:Pr ER}
  (nV:Te (fun n=>ag (fun p=>((f n p).2:ER)) (A n) (hA n)) AB
    (𝓝 α))
  {c:ℝ} (hc:0<c) (mz:∀ n,c*(Q n).card≤(A n).card)
  (ε:ℕ→ℝ) (hε:Te ε AB (𝓝 0)) (yv:∀ n,∀ p∈A n,|(f n p).1|≤ε n)
  {R:ℝ} (tE:∀ n,∀ p∈A n,|(f n p).2|≤R→f n p∈Q n)
  {K:Set ℝ} (hK:IsCompact K) (AN:K⊆Icc (-(R-1)) (R-1)):
  ENNReal.ofReal c*(α:Me ER) ((↑) '' K)≤
   (μ:Me Pt) ({(0:ℝ)} ×ˢ K):=by
 have key:∀ ρ:ℝ,0<ρ→ρ≤1→
   ENNReal.ofReal c*(α:Me ER) ((↑) '' K)≤
    (μ:Me Pt) (Metric.cthickening ρ ({(0:ℝ)} ×ˢ K)):=by
  intro ρ pb rP
  by_contra mF
  push Not at mF
  have vE:IsOpen (((↑):ℝ→ER) '' Metric.thickening ρ K):=
   EReal.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_thickening
  have hKG:(α:Me ER) ((↑) '' K)≤
    (α:Me ER) (((↑):ℝ→ER) '' Metric.thickening ρ K):=
   measure_mono (image_mono (Metric.self_subset_thickening pb K))
  have yq:IsClosed (Metric.cthickening ρ ({(0:ℝ)} ×ˢ K)):=Metric.isClosed_cthickening
  obtain ⟨m,hm⟩:∃ m:ℝ,
    m=((μ:Me Pt) (Metric.cthickening ρ ({(0:ℝ)} ×ˢ K))).toReal:=⟨_,rfl⟩
  obtain ⟨a,ha⟩:∃ a:ℝ,
    a=((α:Me ER) (((↑):ℝ→ER) '' Metric.thickening ρ K)).toReal:=
   ⟨_,rfl⟩
  have rL:m<c*a:=by
   have h1:(μ:Me Pt) (Metric.cthickening ρ ({(0:ℝ)} ×ˢ K))<
     ENNReal.ofReal c*(α:Me ER) (((↑):ℝ→ER) '' Metric.thickening ρ K):=
    lt_of_lt_of_le mF (mul_le_mul_right hKG _)
   have h2:=(ENNReal.toReal_lt_toReal (Co _ _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Co _ _))).mpr h1
   rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le,← hm,← ha] at h2
  have tM:0≤ m:=by rw [hm]; exact ENNReal.toReal_nonneg
  have hmc:m/c<a:=by rw [div_lt_iff₀ hc]; linarith
  obtain ⟨r,hr⟩:∃ r:ℝ,r=(m/c+a)/2:=⟨_,rfl⟩
  have nL:0≤r:=by
   have:0≤ m/c:=div_nonneg tM hc.le
   rw [hr]; linarith
  have w6:r<a:=by rw [hr]; linarith
  have hmr:m<c*r:=by
   have:c*r=(m+c*a)/2:=by rw [hr]; field_simp
   rw [this]; linarith
  have e1:=ah nV vE (ha ▸ w6)
  have e2:=aj og yq (hm ▸ hmr)
  have e3:∀ᶠ n in AB,ε n<ρ:=hε.eventually_lt_const pb
  obtain ⟨n,h1,h2,h3⟩:=(e1.and (e2.and e3)).exists
  have mG:af (fun p=>((f n p).2:ER)) (A n)
    (((↑):ℝ→ER) '' Metric.thickening ρ K)≤
    af id (Q n) (Metric.cthickening ρ ({(0:ℝ)} ×ˢ K)):=by
   unfold af
   refine Finset.card_le_card_of_injOn (f n) (fun p hp=>?_) ((hinj n).injOn)
   have sO:=rq.mp hp
   obtain ⟨sb,zw⟩:=sO
   obtain ⟨v,hv,hve⟩:=zw
   have hv':v=(f n p).2:=EReal.coe_injective hve
   rw [hv'] at hv
   obtain ⟨w,hwK,pA⟩:=Metric.mem_thickening_iff.mp hv
   rw [Real.dist_eq] at pA
   have hw:=AN hwK
   refine rq.mpr ⟨tE n p sb ?_,?_⟩
   ·have:=abs_sub_abs_le_abs_sub (f n p).2 w
    have:|w|≤R-1:=abs_le.mpr ⟨hw.1,hw.2⟩
    linarith
   ·refine Metric.mem_cthickening_of_dist_le _ ((0:ℝ),w) _ _ ⟨rfl,hwK⟩ ?_
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero]
    exact max_le ((yv n p sb).trans h3.le) pA.le
  have hc':=mz n
  have ud:(af (fun p=>((f n p).2:ER)) (A n)
    (((↑):ℝ→ER) '' Metric.thickening ρ K):ℝ)≤
    af id (Q n) (Metric.cthickening ρ ({(0:ℝ)} ×ˢ K)):=by exact_mod_cast mG
  have:r*(c*(Q n).card)≤r*(A n).card:=AE hc' nL
  nlinarith
 have hs:IsClosed ({(0:ℝ)} ×ˢ K):=isClosed_singleton.prod hK.isClosed
 have ht:=tendsto_measure_cthickening_of_isClosed (μ:=(μ:Me Pt))
  ⟨1,one_pos,Co _ _⟩ hs
 have p4:=ht.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
 refine ge_of_tendsto p4 ?_
 filter_upwards [Ioc_mem_nhdsGT one_pos] with ρ pb
 exact key ρ pb.1 pb.2
lemma dI {β:Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
  (ν:Me β) [IsFiniteMeasure ν]:{z:β | ν {z}≠0}.Countable:=by
 have hc:=Measure.countable_meas_pos_of_disjoint_iUnion (μ:=ν)
  (As:=fun z:β=>({z}:Set β)) (fun z=>measurableSet_singleton z)
  (fun x y qB=>disjoint_singleton.mpr qB)
 refine hc.mono (fun z hz=>?_)
 exact pos_iff_ne_zero.mpr hz
lemma iv {α:Me ER} [IsFiniteMeasure α] {μ:Me Pt}
  [IsFiniteMeasure μ] {c R:ℝ} (hc:0<c)
  (hcomp:∀ K:Set ℝ,IsCompact K→K⊆Icc (-(R-1)) (R-1)→
    ENNReal.ofReal c*α ((↑) '' K)≤μ ({(0:ℝ)} ×ˢ K))
  (vU:aa α ((↑) '' Ioo (-(R-1)) (R-1))≠0):
  aa μ {z:Pt | z.1=0}≠0:=by
 have hNc:({v:ℝ | α {(v:ER)}=0})ᶜ.Countable:=by
  refine ((dI α).preimage EReal.coe_injective).mono (fun v hv=>?_)
  simpa using hv
 have rW:MeasurableSet {v:ℝ | α {(v:ER)}=0}:=by
  have:=hNc.measurableSet.compl
  rwa [compl_compl] at this
 have hDc:{v:ℝ | μ {((0:ℝ),v)}≠0}.Countable:=by
  have hinj:Function.Injective (fun v:ℝ=>((0:ℝ),v)):=fun x y h=>(Prod.mk.inj h).2
  exact (dI μ).preimage hinj
 set I:Set ℝ:=Ioo (-(R-1)) (R-1) with hI
 set N:Set ℝ:={v:ℝ | α {(v:ER)}=0} with hN
 set D:Set ℝ:={v:ℝ | μ {((0:ℝ),v)}≠0} with hD
 set B:Set ℝ:=(I∩N) \ D with hB
 have hBm:MeasurableSet B:=(measurableSet_Ioo.inter rW).diff hDc.measurableSet
 have h1:aa α ((↑) '' I)=α ((↑) '' (I∩N)):=by
  unfold aa
  rw [Measure.restrict_apply (EReal.measurableEmbedding_coe.measurableSet_image'
   measurableSet_Ioo)]
  congr 1
  ext z
  constructor
  ·rintro ⟨⟨v,hv,rfl⟩,hz⟩
   exact ⟨v,⟨hv,hz⟩,rfl⟩
  ·rintro ⟨v,⟨hv,hz⟩,rfl⟩
   exact ⟨⟨v,hv,rfl⟩,hz⟩
 have h2:α ((↑) '' (I∩N))≤α ((↑) '' B):=by
  have my:((↑) '' (I∩N):Set ER)⊆
    (↑) '' B∪⋃ v∈N∩D,({(v:ER)}:Set ER):=by
   rintro _ ⟨v,hv,rfl⟩
   by_cases hvD:v∈D
   ·exact Or.inr (mem_biUnion ⟨hv.2,hvD⟩ rfl)
   ·exact Or.inl ⟨v,⟨hv,hvD⟩,rfl⟩
  have oo:α (⋃ v∈N∩D,({(v:ER)}:Set ER))=0:=
   (measure_biUnion_null_iff (hDc.mono inter_subset_right)).mpr (fun v hv=>hv.1)
  calc α ((↑) '' (I∩N))≤α ((↑) '' B∪⋃ v∈N∩D,({(v:ER)}:Set ER)):=
        measure_mono my
   _≤α ((↑) '' B)+α (⋃ v∈N∩D,({(v:ER)}:Set ER)):=measure_union_le _ _
   _=α ((↑) '' B):=by rw [oo,add_zero]
 have BD:0<α ((↑) '' B):=by
  rw [h1] at vU
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr vU) h2
 obtain ⟨F,hFB,yq,hF0⟩:=(EReal.measurableEmbedding_coe.measurableSet_image' hBm)
  |>.exists_lt_isClosed_of_ne_top (Co _ _) BD
 set K:Set ℝ:=((↑):ℝ→ER) ⁻¹' F with hK
 have hKF:((↑) '' K:Set ER)=F:=
  image_preimage_eq_of_subset (hFB.trans (image_subset_range _ _))
 have hKB:K⊆B:=fun v hv=>by
  obtain ⟨w,hw,hwv⟩:=hFB hv
  rwa [EReal.coe_injective hwv] at hw
 have BQ:IsCompact K:=
  Metric.isCompact_of_isClosed_isBounded (yq.preimage continuous_coe_real_ereal)
   ((Metric.isBounded_Ioo _ _).subset (fun v hv=>(hKB hv).1.1))
 have AN:K⊆Icc (-(R-1)) (R-1):=fun v hv=>Ioo_subset_Icc_self (hKB hv).1.1
 have h3:=hcomp K BQ AN
 rw [hKF] at h3
 have mA:0<μ ({(0:ℝ)} ×ˢ K):=
  lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne' hF0.ne') h3
 intro h0
 have hle:μ ({(0:ℝ)} ×ˢ K)≤aa μ {z:Pt | z.1=0}:=by
  unfold aa
  rw [Measure.restrict_apply (measurableSet_eq_fun measurable_fst measurable_const)]
  refine measure_mono ?_
  rintro ⟨x,v⟩ ⟨hx,hv⟩
  simp only [mem_singleton_iff] at hx
  subst hx
  refine ⟨rfl,?_⟩
  have:=(hKB hv).2
  simpa [hD] using this
 rw [h0] at hle
 exact absurd (lt_of_lt_of_le mA hle) (lt_irrefl _)
lemma ho:IsLine {z:Pt | z.1=0}:=
 ⟨1,0,0,by simp,by ext z; simp⟩
lemma ey {k M:ℕ} (hk:4≤k) (hM:1≤M) (P:ℕ→Fi Pt)
  (hP:∀ n,dU k M (P n)) (mz:Te (fun n=>(P n).card) AB AB)
  (T:ℕ→Pt ≃ᵃ[ℝ] Pt) (A G:ℕ→Fi Pt) (v7:∀ n,A n⊆P n)
  (hGP:∀ n,G n⊆P n) {c:ℝ} (hc:0<c) (pB:∀ n,c*(P n).card≤(A n).card)
  (r6:∀ n,c*(P n).card≤(G n).card) (hA:∀ n,(A n).Nonempty)
  (ε:ℕ→ℝ) (hε:Te ε AB (𝓝 0)) (tC:∀ n,ε n≤1)
  (yv:∀ n,∀ p∈A n,|(T n p).1|≤ε n)
  (hGx:∀ n,∀ p∈G n,|(T n p).1-1|≤1/2∧|(T n p).2|≤2)
  {α:Pr ER}
  (mw:Te (fun n=>ag (fun p=>((T n p).2:ER)) (A n) (hA n)) AB
    (𝓝 α))
  (R:ℝ) (hR:2≤R):
  aa (α:Me ER) ((↑) '' Ioo (-(R-1)) (R-1))=0:=by
 by_contra vU
 obtain ⟨box,uM⟩:∃ box:Set Pt,box=Icc (-1:ℝ) 2 ×ˢ Icc (-R) R:=⟨_,rfl⟩
 obtain ⟨W,hW⟩:∃ W:ℕ→Fi Pt,W=fun n=>(P n).filter (fun p=>T n p∈box):=
  ⟨_,rfl⟩
 obtain ⟨Q,hQ⟩:∃ Q:ℕ→Fi Pt,Q=fun n=>(W n).image (T n):=⟨_,rfl⟩
 have nn:∀ n p,p∈W n↔p∈P n∧T n p∈box:=fun n p=>by
  rw [hW]; exact rq
 have nk:∀ n,ak (P n) (W n):=by
  intro n
  refine ⟨fun p hp=>((nn n p).mp hp).1,T n ⁻¹' box,?_,?_⟩
  ·rw [uM]
   exact ((convex_Icc _ _).prod (convex_Icc _ _)).affine_preimage (T n).toAffineMap
  ·ext p
   simp only [Finset.mem_coe,mem_inter_iff,mem_preimage]
   exact nn n p
 have zg:∀ n,dU k M (Q n):=fun n=>by
  rw [hQ]; exact aL (T n) ((hP n).b9 (nk n))
 have mL:∀ n,(Q n).card=(W n).card:=fun n=>by
  rw [hQ]; exact Finset.card_image_of_injective _ (T n).injective
 have hGW:∀ n,G n⊆W n:=by
  intro n p hp
  refine (nn n p).mpr ⟨hGP n hp,?_⟩
  obtain ⟨h1,h2⟩:=hGx n p hp
  rw [uM]
  rw [abs_le] at h1 h2
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
 have o6:∀ n,(W n).card≤(P n).card:=fun n=>
  AP (fun p hp=>((nn n p).mp hp).1)
 have hGQ:∀ n,c*(P n).card≤(Q n).card:=fun n=>by
  rw [mL]
  exact (r6 n).trans (by exact_mod_cast AP (hGW n))
 have pN:∀ n,((Q n).card:ℝ)≤(P n).card:=fun n=>by
  rw [mL]; exact_mod_cast o6 n
 have m7:∀ n,(Q n).Nonempty:=by
  intro n
  have h1:(1:ℝ)≤(P n).card:=by
   have:=AP (v7 n)
   have h2:=(hA n).card_pos
   exact_mod_cast le_trans h2 this
  have:0<((Q n).card:ℝ):=lt_of_lt_of_le (by nlinarith) (hGQ n)
  exact Finset.card_pos.mp (by exact_mod_cast this)
 have yj:Te (fun n=>(Q n).card) AB AB:=by
  refine tendsto_atTop.mpr (fun b=>?_)
  filter_upwards [mz.eventually_ge_atTop ⌈(b:ℝ)/c⌉₊] with n hn
  have h1:(b:ℝ)/c≤(P n).card:=(Nat.ceil_le.mp hn)
  have h2:(b:ℝ)≤c*(P n).card:=by rw [CA hc] at h1; linarith
  exact_mod_cast h2.trans (hGQ n)
 have p5:∀ n,∀ z∈Q n,z∈square R:=by
  intro n z hz
  rw [hQ] at hz
  obtain ⟨p,hp,rfl⟩:=CD.mp hz
  have:=((nn n p).mp hp).2
  rw [uM] at this
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩:=this
  exact ⟨⟨by linarith,by linarith⟩,⟨h3,h4⟩⟩
 obtain ⟨φ,μ,mU,og⟩:=an (fun _=>id) Q m7
  (K:=square R) (isCompact_Icc.prod isCompact_Icc) (fun n z hz=>p5 n z hz)
 let S:a6 k M:=
  { P := fun n => Q (φ n)
    gF:=fun n=>zg (φ n)
    nonempty:=fun n=>m7 (φ n)
    av:=yj.comp mU.tendsto_atTop }
 have hcomp:∀ K:Set ℝ,IsCompact K→K⊆Icc (-(R-1)) (R-1)→
   ENNReal.ofReal c*(α:Me ER) ((↑) '' K)≤
    (μ:Me Pt) ({(0:ℝ)} ×ˢ K):=by
  intro K hK AN
  refine iC (Q:=fun n=>Q (φ n)) (A:=fun n=>A (φ n))
   (fun n=>m7 (φ n)) (fun n=>hA (φ n)) og (fun n=>T (φ n))
   (fun n=>(T (φ n)).injective) (mw.comp mU.tendsto_atTop) hc
   (fun n=>?_) (fun n=>ε (φ n)) (hε.comp mU.tendsto_atTop)
   (fun n p hp=>yv (φ n) p hp) (R:=R) (fun n p hp Aa=>?_) hK AN
  ·exact (AE (pN (φ n)) hc.le).trans (pB (φ n))
  ·rw [hQ]
   refine Finset.mem_image_of_mem _ ((nn (φ n) p).mpr ⟨v7 (φ n) hp,?_⟩)
   rw [uM]
   have h1:=(yv (φ n) p hp).trans (tC (φ n))
   rw [abs_le] at h1 Aa
   exact ⟨⟨by linarith,by linarith⟩,⟨Aa.1,Aa.2⟩⟩
 have mA:=iv hc hcomp vU
 have oo:=bQ hk hM S R (fun n z hz=>p5 (φ n) z hz) og
  ho mA
 have Bx:IsClosed {z:Pt | |z.1-1|≤1/2}:=
  isClosed_le (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
 have mG:∀ n,c*(Q (φ n)).card≤af id (Q (φ n)) {z:Pt | |z.1-1|≤1/2}:=by
  intro n
  refine le_trans (AE (pN (φ n)) hc.le) ((r6 (φ n)).trans ?_)
  unfold af
  refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (T (φ n)) (fun p hp=>?_)
   ((T (φ n)).injective.injOn))
  refine rq.mpr ⟨?_,(hGx (φ n) p hp).1⟩
  rw [hQ]
  exact Finset.mem_image_of_mem _ (hGW (φ n) hp)
 have wK:=gK (fun n=>m7 (φ n)) og Bx mG
 have my:{z:Pt | |z.1-1|≤1/2}⊆{z:Pt | z.1=0}ᶜ:=by
  intro z hz h0
  simp only [Cy] at hz h0
  rw [h0,abs_le] at hz
  linarith [hz.2]
 have:=CN my oo
 rw [this,ENNReal.toReal_zero] at wK
 linarith
lemma f9 {k M:ℕ} (hk:4≤k) (hM:1≤M) (P:ℕ→Fi Pt)
  (hP:∀ n,dU k M (P n)) (mz:Te (fun n=>(P n).card) AB AB)
  (T:ℕ→Pt ≃ᵃ[ℝ] Pt) (A G:ℕ→Fi Pt) (v7:∀ n,A n⊆P n)
  (hGP:∀ n,G n⊆P n) {c:ℝ} (hc:0<c) (pB:∀ n,c*(P n).card≤(A n).card)
  (r6:∀ n,c*(P n).card≤(G n).card) (hA:∀ n,(A n).Nonempty)
  (ε:ℕ→ℝ) (hε:Te ε AB (𝓝 0)) (tC:∀ n,ε n≤1)
  (yv:∀ n,∀ p∈A n,|(T n p).1|≤ε n)
  (hGx:∀ n,∀ p∈G n,|(T n p).1-1|≤1/2∧|(T n p).2|≤2)
  {α:Pr ER}
  (mw:Te (fun n=>ag (fun p=>((T n p).2:ER)) (A n) (hA n)) AB
    (𝓝 α)):
  aa (α:Me ER) (range ((↑):ℝ→ER))=0:=by
 have my:range ((↑):ℝ→ER)⊆
   ⋃ n:ℕ,((↑):ℝ→ER) '' Ioo (-((n:ℝ)+2-1)) ((n:ℝ)+2-1):=by
  rintro _ ⟨v,rfl⟩
  obtain ⟨n,hn⟩:=exists_nat_gt |v|
  refine mem_iUnion.mpr ⟨n,v,?_,rfl⟩
  rw [abs_lt] at hn
  exact ⟨by linarith [hn.1],by linarith [hn.2]⟩
 refine CN my (measure_iUnion_null (fun n=>?_))
 exact ey hk hM P hP mz T A G v7 hGP hc pB r6 hA ε hε tC yv hGx mw
  ((n:ℝ)+2) (by linarith [(Cw n:(0:ℝ)≤n)])
lemma gA (α:Me ER) [IsFiniteMeasure α]
  (h:aa α (range ((↑):ℝ→ER))=0) {θ:ℝ} (nh:0<θ):
  ∃ S:Fi ℝ,(α (range ((↑):ℝ→ER) \ (↑) '' (S:Set ℝ))).toReal<θ:=by
 have hrm:MeasurableSet (range ((↑):ℝ→ER)):=
  EReal.measurableEmbedding_coe.measurableSet_range
 have h':α (range ((↑):ℝ→ER)∩{z | α {z}=0})=0:=by
  have:=h
  unfold aa at this
  rwa [Measure.restrict_apply hrm] at this
 set At:Set ℝ:={v:ℝ | α {(v:ER)}≠0} with hAt
 have hAtc:At.Countable:=(dI α).preimage EReal.coe_injective
 rcases At.eq_empty_or_nonempty with rI | mC
 ·refine ⟨∅,?_⟩
  have:range ((↑):ℝ→ER) \ (↑) '' ((∅:Fi ℝ):Set ℝ)⊆
    range ((↑):ℝ→ER)∩{z | α {z}=0}:=by
   rintro _ ⟨⟨v,rfl⟩,-⟩
   refine ⟨⟨v,rfl⟩,?_⟩
   by_contra hv
   have:v∈At:=hv
   rw [rI] at this
   exact this
  rw [CN this h',ENNReal.toReal_zero]
  exact nh
 obtain ⟨e,he⟩:=hAtc.exists_eq_range mC
 set s:ℕ→Set ER:=fun n=>
  range ((↑):ℝ→ER) \ (↑) '' ((Finset.image e (CB n):Fi ℝ):Set ℝ)
  with hs
 have hsm:∀ n,MeasurableSet (s n):=fun n=>
  hrm.diff ((Finset.finite_toSet _).image _).measurableSet
 have z1:Antitone s:=by
  intro m n hmn z hz
  refine ⟨hz.1,fun m6=>hz.2 ?_⟩
  obtain ⟨v,hv,rfl⟩:=m6
  refine ⟨v,?_,rfl⟩
  simp only [Finset.coe_image,Finset.coe_range,mem_image,mem_Iio] at hv ⊢
  obtain ⟨i,hi,rfl⟩:=hv
  exact ⟨i,lt_of_lt_of_le hi hmn,rfl⟩
 have wV:⋂ n,s n⊆range ((↑):ℝ→ER)∩{z | α {z}=0}:=by
  intro z hz
  have rC:=mem_iInter.mp hz 0
  obtain ⟨v,rfl⟩:=rC.1
  refine ⟨⟨v,rfl⟩,?_⟩
  by_contra hv
  have hvA:v∈At:=hv
  rw [he] at hvA
  obtain ⟨i,rfl⟩:=hvA
  have:=(mem_iInter.mp hz (i+1)).2
  apply this
  refine ⟨e i,?_,rfl⟩
  simp only [Finset.coe_image,Finset.coe_range,mem_image,mem_Iio]
  exact ⟨i,Nat.lt_succ_self i,rfl⟩
 have mw:=tendsto_measure_iInter_atTop (μ:=α) (fun n=>(hsm n).nullMeasurableSet)
  z1 ⟨0,Co _ _⟩
 rw [CN wV h'] at mw
 have ob:=(ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp mw
 rw [ENNReal.toReal_zero] at ob
 obtain ⟨n,hn⟩:=(ob.eventually_lt_const nh).exists
 exact ⟨Finset.image e (CB n),hn⟩
end bt
end aW
end
section
open Set Filter Topology MeasureTheory
namespace aW
open scoped Classical
namespace bt
def UpperBound (k M:ℕ) (lam:ℝ):Prop:=
 ∀ c:ℝ,0<c→∀ ε:ℝ,0<ε→∃ η:ℝ,0<η∧∃ N:ℕ,
  ∀ (P:Fi Pt) (A:Fin 3→Fi Pt) (X r:Fin 3→ℝ),
   ka k M c η P A X r→N≤P.card→
   (eJ A:ℝ) ^ 3≤(lam+ε) ^ 3*(((A 0).card:ℝ)*(A 1).card*(A 2).card) ^ 2
lemma e8 (k M:ℕ):UpperBound k M k:=by
 intro c _ ε hε
 refine ⟨1,one_pos,0,fun P A X r mx _=>?_⟩
 refine (ld mx.gF.1 mx.sub).trans ?_
 have hk:(0:ℝ)≤k:=Cw _
 gcongr
 linarith
noncomputable def lW (k M:ℕ):ℝ:=sInf {lam:ℝ | 0≤lam∧UpperBound k M lam}
lemma lB (k M:ℕ):0≤lW k M:=
 le_csInf ⟨k,Cw _,e8 k M⟩
  (fun x (hx:x∈{lam:ℝ | 0≤lam∧UpperBound k M lam})=>hx.1)
lemma lM (k M:ℕ):BddBelow {lam:ℝ | 0≤lam∧UpperBound k M lam}:=
 ⟨0,fun x (hx:x∈{lam:ℝ | 0≤lam∧UpperBound k M lam})=>hx.1⟩
lemma l5 (k M:ℕ):lW k M≤k:=
 csInf_le (lM k M) ⟨Cw _,e8 k M⟩
lemma f4 (k M:ℕ):UpperBound k M (lW k M):=by
 intro c hc ε hε
 obtain ⟨lam,⟨hl0,hlU⟩,mF⟩:=exists_lt_of_csInf_lt
  (s:={lam:ℝ | 0≤lam∧UpperBound k M lam}) ⟨k,Cw _,e8 k M⟩
  (show lW k M<lW k M+ε/2 by linarith)
 obtain ⟨η,hη,N,hN⟩:=hlU c hc (ε/2) (by linarith)
 refine ⟨η,hη,N,fun P A X r mx mz=>(hN P A X r mx mz).trans ?_⟩
 have h1:lam+ε/2≤lW k M+ε:=by linarith
 have h2:0≤lam+ε/2:=by linarith
 exact CK (pow_le_pow_left₀ h2 h1 3) (sq_nonneg _)
lemma ga {k M:ℕ} {lam:ℝ} (h0:0≤lam) (mF:lam<lW k M):
  ¬ UpperBound k M lam:=
 fun hU=>absurd (csInf_le (lM k M) ⟨h0,hU⟩) (not_le.mpr mF)
lemma jA (a0 a1 b0 b1 b2:ℝ) (ha:a1≠0) (hb:b2≠0):
  ∃ T:Pt ≃ᵃ[ℝ] Pt,∀ p,(T p).1=a0+a1*p.1∧(T p).2=b0+(b1*p.1+b2*p.2):=by
 have nU:a1*b2-0*b1≠0:=by simp [ha,hb]
 refine ⟨(bA a1 0 b1 b2 nU).toAffineEquiv.trans
  (AffineEquiv.constVAdd ℝ Pt (a0,b0)),fun p=>?_⟩
 rw [AffineEquiv.trans_apply,LinearEquiv.coe_toAffineEquiv,aR,
  AffineEquiv.constVAdd_apply,vadd_eq_add]
 exact ⟨by simp only [Prod.fst_add]; ring,by simp only [Prod.snd_add]⟩
lemma iG (X:Fin 3→ℝ) (i:Fin 3):
  ∃ j,j≠i∧|wt X i|≤2*|wt X j|:=by
 have hsum:wt X 0+wt X 1+wt X 2=0:=by simp only [gq,jm,i8]; ring
 fin_cases i
 ·rcases le_total |wt X 1| |wt X 2| with h | h
  ·refine ⟨2,by decide,?_⟩
   have:|wt X 0|≤|wt X 1|+|wt X 2|:=by
    rw [show wt X 0=-(wt X 1+wt X 2) by linarith,abs_neg]; exact abs_add_le _ _
   simp only [Fin.zero_eta,Fin.isValue]; linarith
  ·refine ⟨1,by decide,?_⟩
   have:|wt X 0|≤|wt X 1|+|wt X 2|:=by
    rw [show wt X 0=-(wt X 1+wt X 2) by linarith,abs_neg]; exact abs_add_le _ _
   simp only [Fin.zero_eta,Fin.isValue]; linarith
 ·rcases le_total |wt X 0| |wt X 2| with h | h
  ·refine ⟨2,by decide,?_⟩
   have:|wt X 1|≤|wt X 0|+|wt X 2|:=by
    rw [show wt X 1=-(wt X 0+wt X 2) by linarith,abs_neg]; exact abs_add_le _ _
   simp only [Fin.mk_one,Fin.isValue]; linarith
  ·refine ⟨0,by decide,?_⟩
   have:|wt X 1|≤|wt X 0|+|wt X 2|:=by
    rw [show wt X 1=-(wt X 0+wt X 2) by linarith,abs_neg]; exact abs_add_le _ _
   simp only [Fin.mk_one,Fin.isValue]; linarith
 ·rcases le_total |wt X 0| |wt X 1| with h | h
  ·refine ⟨1,by decide,?_⟩
   have:|wt X 2|≤|wt X 0|+|wt X 1|:=by
    rw [show wt X 2=-(wt X 0+wt X 1) by linarith,abs_neg]; exact abs_add_le _ _
   simp only [Fin.reduceFinMk,Fin.isValue]; linarith
  ·refine ⟨0,by decide,?_⟩
   have:|wt X 2|≤|wt X 0|+|wt X 1|:=by
    rw [show wt X 2=-(wt X 0+wt X 1) by linarith,abs_neg]; exact abs_add_le _ _
   simp only [Fin.reduceFinMk,Fin.isValue]; linarith
lemma et {X r:Fin 3→ℝ} {η:ℝ} (mC:∀ i j,i≠j→X i≠X j)
  (mD:∀ i j,i≠j→ r i≤η*|X i-X j|) {i j:Fin 3} (hij:j≠i) {x:ℝ}
  (hx:|x-X i|≤r i):|(x-X i)/(X j-X i)|≤η:=by
 have hd:X j-X i≠0:=sub_ne_zero.mpr (mC j i hij)
 rw [abs_div,CA (abs_pos.mpr hd),abs_sub_comm (X j)]
 exact hx.trans (mD i j (Ne.symm hij))
lemma je {k M:ℕ} (hk:4≤k) (hM:1≤M) {c δ:ℝ} (hc:0<c)
  (mI:δ≤1/2) (P:ℕ→Fi Pt) (A:ℕ→Fin 3→Fi Pt) (X r:ℕ→Fin 3→ℝ)
  (η:ℕ→ℝ) (mx:∀ n,ka k M c (η n) (P n) (A n) (X n) (r n))
  (hη:Te η AB (𝓝 0)) (qP:∀ n,η n≤1/2)
  (mz:Te (fun n=>(P n).card) AB AB)
  (H l0 l1:ℕ→ℝ) (hH:∀ n,0<H n) (oM:∀ n,l4 (A n) (X n) δ (H n) (l0 n) (l1 n))
  (hA:∀ n i,(A n i).Nonempty) (i:Fin 3) {α:Pr ER}
  (mw:Te (fun n=>ag (fun p=>((Yh (X n) (l0 n) (l1 n) (H n) i p:ℝ):
    ER)) (A n i) (hA n i)) AB (𝓝 α)):
  aa (α:Me ER) (range ((↑):ℝ→ER))=0:=by
 choose j hj using fun n=>iG (X n) i
 have hXd:∀ n,X n (j n)-X n i≠0:=fun n=>sub_ne_zero.mpr ((mx n).ne _ _ (hj n).1)
 have hwi:∀ n,wt (X n) i≠0:=fun n=>b5 (mx n).ne i
 have hwj:∀ n,wt (X n) (j n)≠0:=fun n=>b5 (mx n).ne (j n)
 choose T hT using fun n=>jA (-(X n i)/(X n (j n)-X n i))
  (1/(X n (j n)-X n i)) (-(wt (X n) i*l0 n)/H n) (-(wt (X n) i*l1 n)/H n)
  (wt (X n) i/H n) (one_div_ne_zero (hXd n)) (div_ne_zero (hwi n) (hH n).ne')
 have hT1:∀ n p,(T n p).1=(p.1-X n i)/(X n (j n)-X n i):=fun n p=>by
  rw [(hT n p).1]; field_simp; ring
 have yI:∀ n p,(T n p).2=Yh (X n) (l0 n) (l1 n) (H n) i p:=fun n p=>by
  rw [(hT n p).2,Yh]; field_simp; ring
 set G:ℕ→Fi Pt:=fun n=>(A n (j n)).filter
  (fun p=>|wt (X n) (j n)*(p.2-(l0 n+l1 n*p.1))|≤H n) with sg
 have rD:1/2≤1-δ:=by linarith
 refine f9 hk hM P (fun n=>(mx n).gF) mz T (fun n=>A n i) G
  (fun n=>(mx n).sub i) (fun n=>(CM _ _).trans ((mx n).sub (j n)))
  (c:=c/2) (by linarith) (fun n=>?_) (fun n=>?_) (fun n=>hA n i) η hη
  (fun n=>(qP n).trans (by norm_num)) (fun n p hp=>?_) (fun n p hp=>?_)
  (mw.congr (fun n=>?_))
 ·have:=(mx n).dens i
  have h0:(0:ℝ)≤(P n).card:=Cw _
  linarith
 ·have h1:=(mx n).dens (j n)
  have h2:=oM n (j n)
  have h0:(0:ℝ)≤(P n).card:=Cw _
  have h3:(1/2)*((A n (j n)).card:ℝ)≤(1-δ)*(A n (j n)).card:=
   CK rD (Cw _)
  simp only [sg]
  nlinarith
 ·rw [hT1]
  exact et (mx n).ne (mx n).ratio (hj n).1 ((mx n).strip i p hp)
 ·obtain ⟨sb,hpH⟩:=rq.mp hp
  constructor
  ·rw [hT1]
   have e:(p.1-X n i)/(X n (j n)-X n i)-1=
     -((p.1-X n (j n))/(X n i-X n (j n))):=by
    have:X n i-X n (j n)≠0:=sub_ne_zero.mpr ((mx n).ne _ _ (hj n).1.symm)
    have h2:=hXd n
    field_simp
    ring
   rw [e,abs_neg]
   exact (et (mx n).ne (mx n).ratio (hj n).1.symm
    ((mx n).strip (j n) p sb)).trans (qP n)
  ·rw [yI,Yh,abs_div,abs_of_pos (hH n),CA (hH n),abs_mul]
   have h2:=(hj n).2
   rw [abs_mul] at hpH
   have:|wt (X n) i| *|p.2-(l0 n+l1 n*p.1)|≤
     2*|wt (X n) (j n)| *|p.2-(l0 n+l1 n*p.1)|:=
    CK h2 (Cz _)
   linarith
 ·show ag _ _ _=ag _ _ _
  congr 1
  funext p
  rw [yI]
lemma iT (F:Fi ℝ) (hF:∀ x∈F,0<x):
  ∃ m:ℝ,0< m∧m≤1∧∀ x∈F,m≤x:=by
 obtain ⟨x0,hx0,m5⟩:=(insert 1 F).exists_min_image id (Finset.insert_nonempty 1 F)
 refine ⟨x0,?_,m5 1 (Finset.mem_insert_self _ _),
  fun x hx=>m5 x (Finset.mem_insert_of_mem hx)⟩
 rcases Finset.mem_insert.mp hx0 with h | h
 ·rw [h]; norm_num
 ·exact hF x0 h
lemma lG (S:Fin 3→Fi ℝ):∃ τ:ℝ,0<τ∧τ≤1/4∧
  (∀ i,∀ a∈S i,∀ b∈S i,a≠b→2*τ≤|a-b|)∧
  (∀ a∈S 0,∀ b∈S 1,∀ d∈S 2,a+b+d≠0→4*τ≤|a+b+d|):=by
 set F1:Fi ℝ:=Finset.univ.biUnion (fun i:Fin 3=>
  ((S i ×ˢ S i).filter (fun z=>z.1≠z.2)).image (fun z=>|z.1-z.2|)) with Bx
 set F2:Fi ℝ:=((S 0 ×ˢ S 1 ×ˢ S 2).filter (fun z=>z.1+z.2.1+z.2.2≠0)).image
  (fun z=>|z.1+z.2.1+z.2.2|) with By
 obtain ⟨m,tM,pg,hm⟩:=iT (F1∪F2) (by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  ·obtain ⟨i,-,hx⟩:=Finset.mem_biUnion.mp hx
   obtain ⟨z,hz,rfl⟩:=CD.mp hx
   exact abs_pos.mpr (sub_ne_zero.mpr (rq.mp hz).2)
  ·obtain ⟨z,hz,rfl⟩:=CD.mp hx
   exact abs_pos.mpr (rq.mp hz).2)
 refine ⟨m/4,by positivity,by linarith,fun i a ha b hb hab=>?_,
  fun a ha b hb d hd hs=>?_⟩
 ·have:|a-b|∈F1∪F2:=Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,
   Finset.mem_univ _,CD.mpr ⟨(a,b),rq.mpr
    ⟨CE.mpr ⟨ha,hb⟩,hab⟩,rfl⟩⟩)
  have:=hm _ this
  linarith
 ·have:|a+b+d|∈F1∪F2:=Finset.mem_union_right _ (CD.mpr
   ⟨(a, b, d), rq.mpr ⟨CE.mpr ⟨ha,
     CE.mpr ⟨hb,hd⟩⟩,hs⟩,rfl⟩)
  have:=hm _ this
  linarith
lemma gd {A:ℕ→Fi Pt} (hA:∀ n,(A n).Nonempty) (Y:ℕ→Pt→ℝ)
  {α:Pr ER}
  (mw:Te (fun n=>ag (fun p=>((Y n p:ℝ):ER)) (A n) (hA n)) AB
    (𝓝 α))
  (S:Fi ℝ) {θ τ R:ℝ} (p3:0<τ)
  (hS:((α:Me ER) (range ((↑):ℝ→ER) \ (↑) '' (S:Set ℝ))).toReal<θ):
  ∀ᶠ n in AB,(((A n).filter (fun p=>|Y n p|≤R∧∀ a∈S,τ≤|Y n p-a|)).card:ℝ)<
   θ*(A n).card:=by
 set E:Set ℝ:={y | |y|≤R∧∀ a∈S,τ≤|y-a|} with hE
 have hEc:IsClosed E:=by
  have h1:IsClosed {y:ℝ | |y|≤R}:=isClosed_le continuous_abs continuous_const
  have h2:IsClosed {y:ℝ | ∀ a∈S,τ≤|y-a|}:=by
   have:{y:ℝ | ∀ a∈S,τ≤|y-a|}=⋂ a∈S,{y:ℝ | τ≤|y-a|}:=by
    ext y; simp
   rw [this]
   exact isClosed_biInter (fun a _=>isClosed_le continuous_const
    (continuous_abs.comp (continuous_id.sub continuous_const)))
  exact h1.inter h2
 have Bl:IsCompact E:=Metric.isCompact_of_isClosed_isBounded hEc
  ((Metric.isBounded_Icc (-R) R).subset (fun y hy=>abs_le.mp hy.1))
 have hF:IsClosed (((↑):ℝ→ER) '' E):=
  (Bl.image continuous_coe_real_ereal).isClosed
 have my:((↑):ℝ→ER) '' E⊆range ((↑):ℝ→ER) \ (↑) '' (S:Set ℝ):=by
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨⟨y,rfl⟩,?_⟩
  rintro ⟨a,ha,hay⟩
  have hay':a=y:=EReal.coe_injective hay
  have:=hy.2 a ha
  rw [hay',sub_self,abs_zero] at this
  linarith
 have hle:((α:Me ER) ((↑) '' E)).toReal<θ:=
  lt_of_le_of_lt (ENNReal.toReal_mono (Co _ _) (measure_mono my)) hS
 filter_upwards [aj mw hF hle] with n hn
 have e:af (fun p=>((Y n p:ℝ):ER)) (A n) ((↑) '' E)=
   ((A n).filter (fun p=>|Y n p|≤R∧∀ a∈S,τ≤|Y n p-a|)).card:=by
  unfold af
  congr 1
  exact Finset.filter_congr (fun p _=>EReal.coe_injective.mem_set_image)
 rw [e] at hn
 exact hn
set_option maxHeartbeats 800000 in
lemma gy {k M:ℕ} {Λ C δ ξ m9 κ θ:ℝ} (rv:0<Λ) (rM:Λ≤k)
  (hUB:UpperBound k M Λ)
  (hC:C=(2*k/Λ) ^ 3) (mI:δ=1/(9*C)) (pw:ξ=δ ^ 2/10000)
  (nM:m9=1-ξ/16) (qQ:κ=ξ/16) (nh:θ=ξ/(24*C))
  {c:ℝ} (hc:0<c)
  (P:ℕ→Fi Pt) (A:ℕ→Fin 3→Fi Pt) (X r:ℕ→Fin 3→ℝ) (η:ℕ→ℝ)
  (mx:∀ n,ka k M c (η n) (P n) (A n) (X n) (r n))
  (hη:Te η AB (𝓝 0)) (nt:∀ n,0≤η n)
  (mz:Te (fun n=>(P n).card) AB AB)
  (hext:∀ n,(m9*Λ) ^ 3*(((A n 0).card:ℝ)*(A n 1).card*(A n 2).card) ^ 2≤
    (eJ (A n):ℝ) ^ 3)
  (H l0 l1:ℕ→ℝ) (hH:∀ n,0<H n) (oM:∀ n,l4 (A n) (X n) δ (H n) (l0 n) (l1 n))
  (m5:∀ n rJ rH,¬ l4 (A n) (X n) δ (H n/2) rJ rH)
  (hA:∀ n i,(A n i).Nonempty) (α:Fin 3→Pr ER)
  (mw:∀ i,Te (fun n=>ag (fun p=>((Yh (X n) (l0 n) (l1 n) (H n) i p:ℝ):
    ER)) (A n i) (hA n i)) AB (𝓝 (α i)))
  (nj:∀ i,aa (α i:Me ER) (range ((↑):ℝ→ER))=0):
  False:=by
 obtain ⟨vR,zz,pe,pG,uD,uP,tn,tl,qY,ur,-,-,-,-⟩:=
  dH rv rM hC mI pw nM qQ nh
 have rn:0<C:=by linarith
 have tH:0<θ:=by rw [nh]; positivity
 have xY:0<κ:=by rw [qQ]; positivity
 choose S hS using fun i=>gA (α i:Me ER) (nj i) tH
 obtain ⟨τ,p3,xc,nq,pd⟩:=lG S
 obtain ⟨mB,p7⟩:∃ mB:ℝ,mB=∑ i,∑ a∈S i,|a|:=⟨_,rfl⟩
 have mO:∀ i,∀ a∈S i,|a|≤ mB:=fun i a ha=>by
  rw [p7]
  exact (Finset.single_le_sum (fun a _=>Cz a) ha).trans
   (Finset.single_le_sum (f:=fun i=>∑ a∈S i,|a|)
     (fun i _=>Finset.sum_nonneg (fun a _=>Cz a)) (Finset.mem_univ i))
 have qX:0≤ mB:=by
  rw [p7]; exact Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun a _=>Cz a))
 obtain ⟨R,qk⟩:∃ R:ℝ,R=6*(mB+τ)+1:=⟨_,rfl⟩
 obtain ⟨ϖ,tJ⟩:∃ ϖ:ℝ,ϖ=θ/(∑ i,((S i).card:ℝ)+1):=⟨_,rfl⟩
 have tp:0<∑ i,((S i).card:ℝ)+1:=by
  have:0≤∑ i,((S i).card:ℝ):=Finset.sum_nonneg (fun i _=>Cw _)
  linarith
 have xG:0<ϖ:=by rw [tJ]; exact div_pos tH tp
 have uQ:∀ i,ϖ*(S i).card≤θ:=by
  intro i
  have hsum:((S i).card:ℝ)≤∑ i,((S i).card:ℝ)+1:=by
   have:=Finset.single_le_sum (f:=fun i=>((S i).card:ℝ))
    (fun i _=>Cw _) (Finset.mem_univ i)
   linarith
  rw [tJ,div_mul_eq_mul_div,CA tp]
  exact AE hsum ur
 obtain ⟨η0,ua,N0,vZ⟩:=hUB (c*ϖ) (mul_pos hc xG) (κ*Λ) (mul_pos xY rv)
 have hE:∀ᶠ n in AB,∀ i,(((A n i).filter (fun p=>|Yh (X n) (l0 n) (l1 n) (H n) i p|≤R∧
   ∀ a∈S i,τ≤|Yh (X n) (l0 n) (l1 n) (H n) i p-a|)).card:ℝ)<θ*(A n i).card:=
  eventually_all.mpr (fun i=>gd (fun n=>hA n i)
   (fun n=>Yh (X n) (l0 n) (l1 n) (H n) i) (mw i) (S i) p3 (hS i))
 have hST:0< mB+τ:=by linarith
 have e1:=hη.eventually_lt_const ua
 have e2:=hη.eventually_lt_const (show (0:ℝ)<1/8 by norm_num)
 have e3:=hη.eventually_lt_const (show (0:ℝ)<τ/(6*(mB+τ)) by positivity)
 have e4:=hη.eventually_lt_const (show (0:ℝ)<1/(8*(mB+1)) by positivity)
 have e5:=mz.eventually_ge_atTop N0
 obtain ⟨n,hEn,h1,h2,h3,h4,h5⟩:=(hE.and (e1.and (e2.and (e3.and (e4.and e5))))).exists
 have oA:6*η n*(mB+τ)≤τ:=by
  have:=(lt_div_iff₀ (by positivity:(0:ℝ)<6*(mB+τ))).mp h3
  linarith
 have rQ:2*η n*mB≤1/4:=by
  have:=(lt_div_iff₀ (by positivity:(0:ℝ)<8*(mB+1))).mp h4
  nlinarith [nt n]
 refine gf (mx n) (fun i=>(hA n i).card_pos) rv rM hC mI pw nM qQ nh
  (hext n) (hH n)
  (oM n) (m5 n) S p3 xc mO qX nq pd (by rw [qk]; linarith)
  (by rw [qk]; linarith) (nt n) h2.le oA rQ (fun i=>(hEn i).le) xG.le uQ
  (fun B hB hBd=>?_)
 have wy:ka k M (c*ϖ) η0 (P n) B (X n) (r n):=
  { gF := (mx n).gF
    sub:=fun i=>(hB i).trans ((mx n).sub i)
    dens:=fun i=>by
     have h6:=(mx n).dens i
     have h7:=hBd i
     have:c*ϖ*(P n).card=ϖ*(c*(P n).card):=by ring
     rw [this]
     exact (AE h6 xG.le).trans h7
    strip:=fun i p hp=>(mx n).strip i p (hB i hp)
    ne:=(mx n).ne
    ratio:=fun i j hij=>((mx n).ratio i j hij).trans
     (CK h1.le (Cz _)) }
 have:=vZ (P n) B (X n) (r n) wy h5
 calc (eJ B : ℝ) ^ 3 ≤ (Λ + κ * Λ) ^ 3 * (((B 0).card : ℝ) * (B 1).card * (B 2).card) ^ 2 :=
       this
  _=(Λ*(1+κ)) ^ 3*(((B 0).card:ℝ)*(B 1).card*(B 2).card) ^ 2:=by ring
lemma gG:Te (fun m:ℕ=>1/((m:ℝ)+2)) AB (𝓝 0):=
 tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
set_option maxHeartbeats 800000 in
lemma k8 {k M:ℕ} (hk:4≤k) (hM:1≤M):lW k M=0:=by
 by_contra mC
 have rv:0<lW k M:=lt_of_le_of_ne (lB k M) (Ne.symm mC)
 obtain ⟨C,hC⟩:∃ C:ℝ,C=(2*k/lW k M) ^ 3:=⟨_,rfl⟩
 obtain ⟨δ,mI⟩:∃ δ:ℝ,δ=1/(9*C):=⟨_,rfl⟩
 obtain ⟨ξ,pw⟩:∃ ξ:ℝ,ξ=δ ^ 2/10000:=⟨_,rfl⟩
 obtain ⟨m9,nM⟩:∃ m9:ℝ,m9=1-ξ/16:=⟨_,rfl⟩
 obtain ⟨κ,qQ⟩:∃ κ:ℝ,κ=ξ/16:=⟨_,rfl⟩
 obtain ⟨θ,nh⟩:∃ θ:ℝ,θ=ξ/(24*C):=⟨_,rfl⟩
 obtain ⟨vR,zz,pe,pG,uD,uP,tn,tl,qY,ur,-,-,-,-⟩:=
  dH rv (l5 k M) hC mI pw nM qQ nh
 have Cj:m9*lW k M<lW k M:=by
  have:m9<1:=by rw [nM]; linarith
  nlinarith
 have hnot:=ga (by positivity) Cj
 unfold UpperBound at hnot
 push Not at hnot
 obtain ⟨c,hc,ε',w7,hseq⟩:=hnot
 have ug:0<(1-δ)*c:=mul_pos (by linarith) hc
 obtain ⟨N₁,qc⟩:∃ N₁:ℕ,N₁=⌈(k:ℝ)/((1-δ)*c)⌉₊:=⟨_,rfl⟩
 choose P A X r mx qE zS using fun m:ℕ=>
  hseq (1/((m:ℝ)+2)) (by positivity) (m+N₁)
 have hkA:∀ m,(k:ℝ)≤(1-δ)*(A m 0).card:=by
  intro m
  have h1:(k:ℝ)/((1-δ)*c)≤N₁:=by rw [qc]; exact Nat.le_ceil _
  have h2:(N₁:ℝ)≤(P m).card:=by exact_mod_cast (Nat.le_add_left N₁ m).trans (qE m)
  have h3:=(mx m).dens 0
  rw [CA ug] at h1
  have h4:(1-δ)*(c*(P m).card)≤(1-δ)*(A m 0).card:=
   AE h3 (by linarith)
  nlinarith
 have tf:∀ m i,(A m i).Nonempty:=by
  intro m i
  have h1:(k:ℝ)/((1-δ)*c)≤N₁:=by rw [qc]; exact Nat.le_ceil _
  have h2:(N₁:ℝ)≤(P m).card:=by exact_mod_cast (Nat.le_add_left N₁ m).trans (qE m)
  have h3:=(mx m).dens i
  have hk4:(4:ℝ)≤k:=by exact_mod_cast hk
  rw [CA ug] at h1
  have:(0:ℝ)<(A m i).card:=by nlinarith
  exact Finset.card_pos.mp (by exact_mod_cast this)
 have hext:∀ m,(m9*lW k M) ^ 3*
   (((A m 0).card:ℝ)*(A m 1).card*(A m 2).card) ^ 2≤(eJ (A m):ℝ) ^ 3:=by
  intro m
  refine le_trans ?_ (zS m).le
  refine CK (pow_le_pow_left₀ (by positivity) (by linarith) 3)
   (sq_nonneg _)
 choose H l0 l1 hH oM m5 using fun m=>
  kq (by omega:2≤k) (mx m).gF.1 (mx m).sub
   (b5 (mx m).ne 0) pe.le (hkA m)
 obtain ⟨α,φ,mU,xb⟩:=CompactSpace.tendsto_subseq (fun m (i:Fin 3)=>
  ag (fun p=>((Yh (X m) (l0 m) (l1 m) (H m) i p:ℝ):ER)) (A m i) (tf m i))
 have mw:=tendsto_pi_nhds.mp xb
 have hη:Te (fun n=>1/((φ n:ℕ)+2:ℝ)) AB (𝓝 0):=
  gG.comp mU.tendsto_atTop
 have mz:Te (fun n=>(P (φ n)).card) AB AB:=by
  refine tendsto_atTop_mono (fun n=>?_) tendsto_id
  exact (mU.id_le n).trans ((Nat.le_add_right _ _).trans (qE (φ n)))
 have qP:∀ n,1/((φ n:ℕ)+2:ℝ)≤1/2:=fun n=>by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have:(0:ℝ)≤(φ n:ℕ):=Cw _
  linarith
 have nj:∀ i,aa (α i:Me ER) (range ((↑):ℝ→ER))=0:=
  fun i=>je hk hM hc (by linarith) (fun n=>P (φ n)) (fun n=>A (φ n))
   (fun n=>X (φ n)) (fun n=>r (φ n)) (fun n=>1/((φ n:ℕ)+2:ℝ))
   (fun n=>mx (φ n)) hη qP mz (fun n=>H (φ n)) (fun n=>l0 (φ n))
   (fun n=>l1 (φ n)) (fun n=>hH (φ n)) (fun n=>oM (φ n))
   (fun n i=>tf (φ n) i) i (mw i)
 exact gy rv (l5 k M) (f4 k M) hC mI pw nM qQ nh hc
  (fun n=>P (φ n)) (fun n=>A (φ n)) (fun n=>X (φ n)) (fun n=>r (φ n))
  (fun n=>1/((φ n:ℕ)+2:ℝ)) (fun n=>mx (φ n)) hη (fun n=>by positivity)
  mz (fun n=>hext (φ n)) (fun n=>H (φ n)) (fun n=>l0 (φ n)) (fun n=>l1 (φ n))
  (fun n=>hH (φ n)) (fun n=>oM (φ n)) (fun n=>m5 (φ n)) (fun n i=>tf (φ n) i)
  α mw nj
lemma iN {k M:ℕ} (hk:4≤k) (hM:1≤M):
  ∀ c:ℝ,0<c→∀ ε:ℝ,0<ε→∃ η:ℝ,0<η∧∃ N:ℕ,
   ∀ (P:Fi Pt) (A:Fin 3→Fi Pt) (X r:Fin 3→ℝ),
    ka k M c η P A X r→N≤P.card→(eJ A:ℝ)≤ε*(P.card:ℝ) ^ 2:=by
 intro c hc ε hε
 have hU:=f4 k M
 rw [k8 hk hM] at hU
 obtain ⟨η,hη,N,hN⟩:=hU c hc ε hε
 refine ⟨η,hη,N,fun P A X r mx mz=>?_⟩
 have h:=hN P A X r mx mz
 rw [zero_add] at h
 have ha:∀ i,((A i).card:ℝ)≤P.card:=fun i=>by
  exact_mod_cast AP (mx.sub i)
 have Az:((A 0).card:ℝ)*(A 1).card*(A 2).card≤(P.card:ℝ) ^ 3:=by
  have h0:(0:ℝ)≤(A 0).card:=Cw _
  have h1:(0:ℝ)≤(A 1).card:=Cw _
  have h2:(0:ℝ)≤(A 2).card:=Cw _
  calc ((A 0).card : ℝ) * (A 1).card * (A 2).card ≤ (P.card : ℝ) * P.card * P.card := by
        gcongr
        ·exact mx.sub 0
        ·exact mx.sub 1
        ·exact mx.sub 2
   _=(P.card:ℝ) ^ 3:=by ring
 have p5:(((A 0).card:ℝ)*(A 1).card*(A 2).card) ^ 2≤((P.card:ℝ) ^ 3) ^ 2:=
  pow_le_pow_left₀ (by positivity) Az 2
 have pk:(eJ A:ℝ) ^ 3≤(ε*(P.card:ℝ) ^ 2) ^ 3:=by
  calc (eJ A:ℝ) ^ 3≤ε ^ 3*(((A 0).card:ℝ)*(A 1).card*(A 2).card) ^ 2:=h
   _≤ε ^ 3*((P.card:ℝ) ^ 3) ^ 2:=AE p5 (by positivity)
   _=(ε*(P.card:ℝ) ^ 2) ^ 3:=by ring
 by_contra mF
 push Not at mF
 have:=pow_lt_pow_left₀ mF (by positivity) (by norm_num:(3:ℕ)≠0)
 linarith
lemma f7 (E:Pt ≃ᵃ[ℝ] Pt) {a b c:Pt} (h:Collinear ℝ ({a,b,c}:Set Pt)):
  Collinear ℝ ({E a,E b,E c}:Set Pt):=by
 have:=(bX E).fy (subset_univ _) h
 simpa [image_insert_eq,image_singleton] using this
lemma lP (E:Pt ≃ᵃ[ℝ] Pt) (A:Fin 3→Fi Pt):
  eJ (fun i=>(A i).image E)=eJ A:=by
 unfold eJ
 symm
 refine Finset.card_nbij' (fun t=>(E t.1,E t.2.1,E t.2.2))
  (fun t=>(E.symm t.1,E.symm t.2.1,E.symm t.2.2)) (fun t ht=>?_) (fun t ht=>?_)
  (fun t _=>?_) (fun t _=>?_)
 ·obtain ⟨⟨m1,m2,m3⟩,oW,oT,oH,mE⟩:=aq.mp (Finset.mem_coe.mp ht)
  refine Finset.mem_coe.mpr (aq.mpr ⟨⟨Finset.mem_image_of_mem _ m1,
   Finset.mem_image_of_mem _ m2,Finset.mem_image_of_mem _ m3⟩,E.injective.ne oW,
   E.injective.ne oT,E.injective.ne oH,f7 E mE⟩)
 ·obtain ⟨⟨m1,m2,m3⟩,oW,oT,oH,mE⟩:=aq.mp (Finset.mem_coe.mp ht)
  obtain ⟨a,ha,hae⟩:=CD.mp m1
  obtain ⟨b,hb,hbe⟩:=CD.mp m2
  obtain ⟨d,hd,hde⟩:=CD.mp m3
  refine Finset.mem_coe.mpr (aq.mpr ⟨⟨?_,?_,?_⟩,E.symm.injective.ne oW,
   E.symm.injective.ne oT,E.symm.injective.ne oH,f7 E.symm mE⟩)
  ·show E.symm t.1∈A 0
   rw [← hae,E.symm_apply_apply]; exact ha
  ·show E.symm t.2.1∈A 1
   rw [← hbe,E.symm_apply_apply]; exact hb
  ·show E.symm t.2.2∈A 2
   rw [← hde,E.symm_apply_apply]; exact hd
 ·simp only [AffineEquiv.symm_apply_apply]
 ·simp only [AffineEquiv.apply_symm_apply]
lemma ix (x:Pt →ᵃ[ℝ] ℝ) (p:Pt):
  x p=x.linear ((1:ℝ),(0:ℝ))*p.1+x.linear ((0:ℝ),(1:ℝ))*p.2+x 0:=by
 have h1:x p=x.linear p+x 0:=by
  have:=congrFun (AffineMap.decomp x) p
  simpa using this
 have h2:p=p.1•((1:ℝ),(0:ℝ))+p.2•((0:ℝ),(1:ℝ)):=by ext<;>simp
 rw [h1]
 conv_lhs=>rw [h2]
 rw [map_add,map_smul,map_smul,CF,CF]
 ring
end bt
open bt
lemma kS {k M:ℕ} (hk:4≤k) (hM:1≤M):
  ∀ c:ℝ,0<c→∀ ε:ℝ,0<ε→∃ η:ℝ,0<η∧∃ N:ℕ,
   ∀ P:Fi Pt,dU k M P→N≤P.card→
   ∀ (x:Pt →ᵃ[ℝ] ℝ) (A:Fin 3→Fi Pt) (X r:Fin 3→ℝ),
    (∀ i,A i⊆P)→(∀ i,c*P.card≤(A i).card)→
    (∀ i,∀ p∈A i,|x p-X i|≤r i)→
    (∀ i j,i≠j→X i≠X j)→(∀ i j,i≠j→ r i≤η*|X i-X j|)→
    ((ai (A 0) (A 1) (A 2)).card:ℝ)≤ε*(P.card:ℝ) ^ 2:=by
 intro c hc ε hε
 obtain ⟨η,hη,N,hN⟩:=iN hk hM c hc ε hε
 refine ⟨min η (1/4),lt_min hη (by norm_num),N,
  fun P hP hNP x A X r hA Ai nQ mC mD=>?_⟩
 have uf:∀ i j,i≠j→ r i≤η*|X i-X j|:=fun i j hij=>
  (mD i j hij).trans (CK (min_le_left _ _) (Cz _))
 have rr:∀ i j,i≠j→ r i≤1/4*|X i-X j|:=fun i j hij=>
  (mD i j hij).trans (CK (min_le_right _ _) (Cz _))
 have qm:(0:ℝ)≤ε*(P.card:ℝ) ^ 2:=by positivity
 by_cases rI:∀ i,(A i).Nonempty
 swap
 ·push Not at rI
  obtain ⟨i,hi⟩:=rI
  have nr:A i=∅:=by simpa [Finset.not_nonempty_iff_eq_empty] using hi
  have:ai (A 0) (A 1) (A 2)=∅:=by
   refine Finset.eq_empty_of_forall_notMem (fun t ht=>?_)
   obtain ⟨⟨m1,m2,m3⟩,-⟩:=aq.mp ht
   have nR:∀ j:Fin 3,∃ q,q∈A j:=by
    intro j
    fin_cases j
    exacts [⟨_,m1⟩,⟨_,m2⟩,⟨_,m3⟩]
   obtain ⟨q,hq⟩:=nR i
   rw [nr] at hq
   simp at hq
  rw [this]
  simpa using qm
 obtain ⟨a1,x3⟩:∃ a1:ℝ,a1=x.linear ((1:ℝ),(0:ℝ)):=⟨_,rfl⟩
 obtain ⟨b1,pY⟩:∃ b1:ℝ,b1=x.linear ((0:ℝ),(1:ℝ)):=⟨_,rfl⟩
 have hx:∀ p,x p=a1*p.1+b1*p.2+x 0:=fun p=>by
  rw [x3,pY]; exact ix x p
 have nU:a1*a1-b1*(-b1)≠0:=by
  intro h0
  have hab:a1 ^ 2+b1 ^ 2=0:=by linarith
  have nV:a1=0:=by nlinarith [sq_nonneg a1,sq_nonneg b1]
  have nF:b1=0:=by nlinarith [sq_nonneg a1,sq_nonneg b1]
  obtain ⟨p0,BB⟩:=rI 0
  obtain ⟨p1,np⟩:=rI 1
  have h0:=nQ 0 p0 BB
  have h1:=nQ 1 p1 np
  rw [hx,nV,nF] at h0 h1
  simp only [zero_mul,add_zero,zero_add] at h0 h1
  have r0:=rr 0 1 (by decide)
  have r1:=rr 1 0 (by decide)
  rw [abs_sub_comm (X 1)] at r1
  have:|X 0-X 1|≤|x 0-X 0|+|x 0-X 1|:=by
   calc |X 0-X 1|=|(x 0-X 1)-(x 0-X 0)|:=by ring_nf
    _≤|x 0-X 1|+|x 0-X 0|:=abs_sub _ _
    _=|x 0-X 0|+|x 0-X 1|:=by ring
  have mA:0< |X 0-X 1|:=abs_pos.mpr (sub_ne_zero.mpr (mC 0 1 (by decide)))
  linarith
 set E:Pt ≃ᵃ[ℝ] Pt:=(bA a1 b1 (-b1) a1 nU).toAffineEquiv.trans
  (AffineEquiv.constVAdd ℝ Pt (x 0,(0:ℝ))) with vP
 have hE1:∀ p,(E p).1=x p:=by
  intro p
  rw [vP,AffineEquiv.trans_apply,LinearEquiv.coe_toAffineEquiv,aR,
   AffineEquiv.constVAdd_apply,vadd_eq_add,Prod.fst_add,hx p]
  ring
 have mx:ka k M c η (P.image E) (fun i=>(A i).image E) X r:=
  { gF := aL E hP
    sub:=fun i=>Finset.image_subset_image (hA i)
    dens:=fun i=>by
     rw [Finset.card_image_of_injective _ E.injective,
      Finset.card_image_of_injective _ E.injective]
     exact Ai i
    strip:=fun i q hq=>by
     obtain ⟨p,hp,rfl⟩:=CD.mp hq
     rw [hE1]
     exact nQ i p hp
    ne:=mC
    ratio:=uf }
 have sN:(P.image E).card=P.card:=Finset.card_image_of_injective _ E.injective
 have:=hN _ _ _ _ mx (by rw [sN]; exact hNP)
 rw [lP,sN] at this
 exact this
end aW
end
section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace aW
open scoped Classical
namespace bu
lemma mc {qa sK qb vb qt η:ℝ} (hη:0<η) (ha:qa≤ sK) (hb:qb≤vb)
  (hL1:0<qt-sK) (hL2:sK-qa≤η*(qt-sK)) (yM:0<qb-qt)
  (hR2:vb-qb≤η*(qb-qt)):
  (qa+sK)/2<(qb+vb)/2∧(sK-qa)/2≤η*((qb+vb)/2-(qa+sK)/2)∧
    (vb-qb)/2≤η*((qb+vb)/2-(qa+sK)/2):=by
 have h1:qt-sK≤(qb+vb)/2-(qa+sK)/2:=by linarith
 have h2:qb-qt≤(qb+vb)/2-(qa+sK)/2:=by linarith
 have e1:=AE h1 hη.le
 have e2:=AE h2 hη.le
 have p1:=mul_pos hη hL1
 have p2:=mul_pos hη yM
 exact ⟨by linarith,by linarith,by linarith⟩
variable {k M:ℕ}
lemma jZ {S:a6 k M} {x:ℕ→Pt →ᵃ[ℝ] ℝ} {n m a:ℕ} (hm:0< m) {p:Pt}
  (hp:p∈b6 (S.P n) (x n) m a):
  Qs S x n ((a:ℝ)/(m:ℝ))≤x n p∧x n p≤Qs S x n (((a:ℝ)+1)/(m:ℝ)):=
 ic hm hp
lemma ff (hk : 4 ≤ k) (hM : 1 ≤ M) {S : a6 k M}
  {x:ℕ→Pt →ᵃ[ℝ] ℝ} (hinj:∀ n,InjOn (x n) (S.P n)) {ψ:ℕ→ℕ} (o7:StrictMono ψ)
  {mv r:ℕ} (hr:0<r) (mX:256*(k-3)*M≤ mv)
  (oC:(((CB (mv*r)).filter
    (fun a=>¬ cK mv r (fK S x ψ) (fL S x ψ) a)).card:ℝ)≤
      1/(384*((k-3:ℕ):ℝ)*M)*((mv*r:ℕ):ℝ)):False:=by
 have hK:(0:ℝ)<((k-3:ℕ):ℝ):=by exact_mod_cast (show 0<k-3 by omega)
 have xJ:(0:ℝ)<M:=by exact_mod_cast hM
 have m8:0< mv:=
  lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)) mX
 have oh:0< mv*r:=Nat.mul_pos m8 hr
 have nW:(0:ℝ)<((mv*r:ℕ):ℝ):=by exact_mod_cast oh
 obtain ⟨η,hη,ny,H8⟩:=kS hk hM (1/(2*((mv*r:ℕ):ℝ))) (by positivity)
  (1/(64*(M:ℝ)*((mv*r:ℕ):ℝ) ^ 3)) (by positivity)
 have hN:=aT (S:=S) o7
 have ru:∀ᶠ n in AB,∀ a∈CB (mv*r),
   cK mv r (fK S x ψ) (fL S x ψ) a→∀ i∈Finset.Ico 1 mv,
   (a/r< i→0<Qs S x (ψ n) ((i:ℝ)/mv)-
          Qs S x (ψ n) (((a:ℝ)+1)/((mv*r:ℕ):ℝ))∧
     Qs S x (ψ n) (((a:ℝ)+1)/((mv*r:ℕ):ℝ))-
          Qs S x (ψ n) ((a:ℝ)/((mv*r:ℕ):ℝ))≤
     η*(Qs S x (ψ n) ((i:ℝ)/mv)-Qs S x (ψ n) (((a:ℝ)+1)/((mv*r:ℕ):ℝ))))∧
   (i≤a/r→0<Qs S x (ψ n) ((a:ℝ)/((mv*r:ℕ):ℝ))-
          Qs S x (ψ n) ((i:ℝ)/mv)∧
     Qs S x (ψ n) (((a:ℝ)+1)/((mv*r:ℕ):ℝ))-
          Qs S x (ψ n) ((a:ℝ)/((mv*r:ℕ):ℝ))≤
     η*(Qs S x (ψ n) ((a:ℝ)/((mv*r:ℕ):ℝ))-Qs S x (ψ n) ((i:ℝ)/mv))):=by
  rw [Filter.eventually_all_finset]
  intro a _
  by_cases hga:cK mv r (fK S x ψ) (fL S x ψ) a
  ·have nR:∀ᶠ n in AB,∀ i∈Finset.Ico 1 mv,
          (a/r< i→0<Qs S x (ψ n) ((i:ℝ)/mv)-
            Qs S x (ψ n) (((a:ℝ)+1)/((mv*r:ℕ):ℝ))∧
            Qs S x (ψ n) (((a:ℝ)+1)/((mv*r:ℕ):ℝ))-
             Qs S x (ψ n) ((a:ℝ)/((mv*r:ℕ):ℝ))≤
            η*(Qs S x (ψ n) ((i:ℝ)/mv)-
             Qs S x (ψ n) (((a:ℝ)+1)/((mv*r:ℕ):ℝ))))∧
          (i≤a/r→0<Qs S x (ψ n) ((a:ℝ)/((mv*r:ℕ):ℝ))-
            Qs S x (ψ n) ((i:ℝ)/mv)∧
            Qs S x (ψ n) (((a:ℝ)+1)/((mv*r:ℕ):ℝ))-
             Qs S x (ψ n) ((a:ℝ)/((mv*r:ℕ):ℝ))≤
            η*(Qs S x (ψ n) ((a:ℝ)/((mv*r:ℕ):ℝ))-
             Qs S x (ψ n) ((i:ℝ)/mv))):=by
    rw [Filter.eventually_all_finset]
    intro i hi
    obtain ⟨hL,hR⟩:=hga i hi
    by_cases qv:a/r< i
    ·filter_upwards [hL qv η hη] with n hn
     exact ⟨fun _=>hn,fun h=>absurd h (not_le.mpr qv)⟩
    ·filter_upwards [hR (not_lt.mp qv) η hη] with n hn
     exact ⟨fun h=>absurd h qv,fun _=>hn⟩
   filter_upwards [nR] with n hn _
   exact hn
  ·exact Eventually.of_forall (fun n h=>absurd h hga)
 obtain ⟨n,hgn,rj,h8M,h2m⟩:=(ru.and ((hN.eventually_ge_atTop ny).and
  ((hN.eventually_ge_atTop (8*M)).and (hN.eventually_ge_atTop (2*(mv*r)))))).exists
 obtain ⟨a,b,c,ha,hb,hc,hga,hgb,pW,hab,hbc,zn⟩:=ik hk hM
  (S.gF (ψ n)) (hinj (ψ n)) hr mX (cK mv r (fK S x ψ) (fL S x ψ))
  (δ:=1/(384*((k-3:ℕ):ℝ)*M))
  (le_of_eq (one_div_mul_cancel (ne_of_gt (mul_pos (mul_pos (by norm_num) hK) xJ))))
  oC h8M (by omega)
 obtain ⟨Xc,hXc⟩:∃ Xc:ℕ→ℝ,Xc=fun j:ℕ=>(Qs S x (ψ n) ((j:ℝ)/((mv*r:ℕ):ℝ))+
   Qs S x (ψ n) (((j:ℝ)+1)/((mv*r:ℕ):ℝ)))/2:=⟨_,rfl⟩
 obtain ⟨rc,yK⟩:∃ rc:ℕ→ℝ,rc=fun j:ℕ=>
   (Qs S x (ψ n) (((j:ℝ)+1)/((mv*r:ℕ):ℝ))-
     Qs S x (ψ n) ((j:ℝ)/((mv*r:ℕ):ℝ)))/2:=⟨_,rfl⟩
 have pz:∀ j:ℕ,Qs S x (ψ n) ((j:ℝ)/((mv*r:ℕ):ℝ))≤
   Qs S x (ψ n) (((j:ℝ)+1)/((mv*r:ℕ):ℝ)):=fun j=>
  cp _ (div_le_div_of_nonneg_right (by linarith) nW.le)
 have oG:∀ j j',j< mv*r→j'< mv*r→cK mv r (fK S x ψ) (fL S x ψ) j→
   cK mv r (fK S x ψ) (fL S x ψ) j'→j/r<j'/r→
   Xc j<Xc j'∧rc j≤η*(Xc j'-Xc j)∧rc j'≤η*(Xc j'-Xc j):=by
  intro j j' hj hj' hgj hgj' hjj'
  have hj'm:j'/r< mv:=Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj')
  have hi:j/r+1∈Finset.Ico 1 mv:=Finset.mem_Ico.mpr ⟨Nat.le_add_left 1 _,by omega⟩
  have hL:=(hgn j (Finset.mem_range.mpr hj) hgj (j/r+1) hi).1 (by omega)
  have hR:=(hgn j' (Finset.mem_range.mpr hj') hgj' (j/r+1) hi).2 (by omega)
  simp only [hXc,yK]
  exact mc hη (pz j) (pz j') hL.1 hL.2 hR.1 hR.2
 have mT:∀ i:Fin 3,![a,b,c] i< mv*r:=by
  intro i; fin_cases i<;>simp [ha,hb,hc]
 have mK:∀ i:Fin 3,cK mv r (fK S x ψ) (fL S x ψ) (![a,b,c] i):=by
  intro i; fin_cases i<;>simp [hga,hgb,pW]
 have nH:∀ i j:Fin 3,i<j→![a,b,c] i/r<![a,b,c] j/r:=by
  intro i j hij
  fin_cases i<;>fin_cases j<;>simp at hij ⊢<;>omega
 have pn:(0:ℝ)<(S.P (ψ n)).card:=by exact_mod_cast (S.nonempty (ψ n)).card_pos
 have h2m':(2*((mv*r:ℕ):ℝ))≤(S.P (ψ n)).card:=by exact_mod_cast h2m
 have H8':=H8 (S.P (ψ n)) (S.gF _) rj (x (ψ n))
  (fun i=>b6 (S.P (ψ n)) (x (ψ n)) (mv*r) (![a,b,c] i))
  (fun i=>Xc (![a,b,c] i)) (fun i=>rc (![a,b,c] i))
  (fun i=>CM _ _)
  (fun i => by
    have h:=(fj (hinj (ψ n)) oh (mT i)).2
    have e:1/(2*((mv*r:ℕ):ℝ))*(S.P (ψ n)).card≤
          ((S.P (ψ n)).card:ℝ)/((mv*r:ℕ):ℝ)-1:=by
     rw [div_sub_one nW.ne',le_div_iff₀ nW]
     have:1/(2*((mv*r:ℕ):ℝ))*(S.P (ψ n)).card*((mv*r:ℕ):ℝ)=
           ((S.P (ψ n)).card:ℝ)/2:=by
          field_simp
     rw [this]
     linarith
    exact e.trans h)
  (fun i p hp=>by
    have h:=jZ (S:=S) (x:=x) (n:=ψ n) oh hp
    simp only [hXc,yK]
    rw [abs_le]
    constructor<;>linarith [h.1,h.2])
  (fun i j hij=>by
    rcases lt_or_gt_of_ne hij with h | h
    ·exact (oG _ _ (mT i) (mT j) (mK i) (mK j)
          (nH i j h)).1.ne
    ·exact (oG _ _ (mT j) (mT i) (mK j) (mK i)
          (nH j i h)).1.ne')
  (fun i j hij=>by
    rcases lt_or_gt_of_ne hij with h | h
    ·obtain ⟨h1,h2,-⟩:=oG _ _ (mT i) (mT j) (mK i) (mK j)
          (nH i j h)
     rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h1)]
     exact h2
    ·obtain ⟨h1,-,h3⟩:=oG _ _ (mT j) (mT i) (mK j) (mK i)
          (nH j i h)
     rw [abs_of_pos (sub_pos.mpr h1)]
     exact h3)
 have H8'':((ai (b6 (S.P (ψ n)) (x (ψ n)) (mv*r) a)
   (b6 (S.P (ψ n)) (x (ψ n)) (mv*r) b)
   (b6 (S.P (ψ n)) (x (ψ n)) (mv*r) c)).card:ℝ)≤
   1/(64*(M:ℝ)*((mv*r:ℕ):ℝ) ^ 3)*((S.P (ψ n)).card:ℝ) ^ 2:=H8'
 have mA:0<1/(64*(M:ℝ)*((mv*r:ℕ):ℝ) ^ 3)*((S.P (ψ n)).card:ℝ) ^ 2:=by
  positivity
 have heq:((S.P (ψ n)).card:ℝ) ^ 2/(32*M*((mv*r:ℕ):ℝ) ^ 3)=
   2*(1/(64*(M:ℝ)*((mv*r:ℕ):ℝ) ^ 3)*((S.P (ψ n)).card:ℝ) ^ 2):=by
  field_simp
  ring
 linarith
lemma eB (hk:4≤k) (hM:1≤M) (S:a6 k M)
  (x:ℕ→Pt →ᵃ[ℝ] ℝ) (hinj:∀ n,InjOn (x n) (S.P n)):bI S x:=by
 by_contra H
 obtain ⟨c,hc,r9⟩:=kM hk hM
 obtain ⟨ψ,Rl,hD⟩:=ks S x
 obtain ⟨mv,sI⟩:∃ mv:ℕ,mv=256*(k-3)*M:=⟨_,rfl⟩
 have mX:0< mv:=by
  rw [sI]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)
 have pL:(0:ℚ)< mv:=by exact_mod_cast mX
 have hK:(0:ℝ)<((k-3:ℕ):ℝ):=by exact_mod_cast (show 0<k-3 by omega)
 have xJ:(0:ℝ)<M:=by exact_mod_cast hM
 have hL:∀ i∈Finset.Ico 1 mv,volume (Ioo 0 ((i:ℝ)/mv) \
   {p | ∃ lo hi,lo<p∧p<hi∧fK S x ψ ((i:ℝ)/mv) lo hi})=0:=by
  intro i hi
  have nr:=Finset.mem_Ico.mp hi
  have sa:(i:ℚ)/mv<1:=by
   rw [div_lt_one pL]; exact_mod_cast nr.2
  have h:=jW hk hM hc r9 hinj H hD sa
  have e:(((i:ℚ)/mv:ℚ):ℝ)=(i:ℝ)/mv:=by push_cast; rfl
  rw [e] at h
  exact h
 have hR:∀ i∈Finset.Ico 1 mv,volume (Ioo ((i:ℝ)/mv) 1 \
   {p | ∃ lo hi,lo<p∧p<hi∧fL S x ψ ((i:ℝ)/mv) lo hi})=0:=by
  intro i hi
  have nr:=Finset.mem_Ico.mp hi
  have os:0<(i:ℚ)/mv:=by
   have:(0:ℚ)< i:=by exact_mod_cast nr.1
   positivity
  have h:=ki hk hM hc r9 hinj H hD os
  have e:(((i:ℚ)/mv:ℚ):ℝ)=(i:ℝ)/mv:=by push_cast; rfl
  rw [e] at h
  exact h
 obtain ⟨r,hr,oC⟩:=f5 mX (fK:=fK S x ψ) (fL:=fL S x ψ)
  (fun _ _ _ _ _ h h1 h2=>ma h h1 h2) (fun _ _ _ _ _ h h1 h2=>l2 h h1 h2)
  hL hR (δ:=1/(384*((k-3:ℕ):ℝ)*M))
  (one_div_pos.mpr (mul_pos (mul_pos (by norm_num) hK) xJ))
 exact ff hk hM hinj hD.1 hr sI.ge oC
end bu
lemma f6 {k M:ℕ} (hk:4≤k) (hM:1≤M) (S:a6 k M)
  (x:ℕ→Pt →ᵃ[ℝ] ℝ) (hinj:∀ n,Set.InjOn (x n) (S.P n)):
  ∃ (c:ℝ) (φ:ℕ→ℕ) (α β:ℕ→ℝ) (ν:Pr ℝ)
   (hB:∀ n,(cu (S.P (φ n)) (x (φ n)) (α n) (β n)).Nonempty),
   0<c∧StrictMono φ∧(∀ n,α n<β n)∧
   (∀ n,∃ p∈S.P (φ n),x (φ n) p=α n)∧(∀ n,∃ p∈S.P (φ n),x (φ n) p=β n)∧
   (∀ n,c*(S.P (φ n)).card≤(cu (S.P (φ n)) (x (φ n)) (α n) (β n)).card)∧
   Te (fun n=>ag (fun p=>(x (φ n) p-α n)/(β n-α n))
      (cu (S.P (φ n)) (x (φ n)) (α n) (β n)) (hB n)) AB (𝓝 ν)∧
   cw (ν:Me ℝ):=
 bu.eB hk hM S x hinj
end aW
end
section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace aW
open scoped Classical
namespace gT
noncomputable def squash (t:ℝ):ℝ:=t/(1+|t|)
lemma bg:Continuous squash:=
 continuous_id.div (continuous_const.add continuous_abs)
  (fun t=>(by positivity:(0:ℝ)<1+|t|).ne')
lemma jg:Function.Injective squash:=by
 intro t s h
 simp only [squash] at h
 have ht:0<1+|t|:=by positivity
 have hs:0<1+|s|:=by positivity
 rw [div_eq_div_iff ht.ne' hs.ne'] at h
 rcases abs_cases t with ⟨h1,h2⟩ | ⟨h1,h2⟩<;>rcases abs_cases s with ⟨h3,h4⟩ | ⟨h3,h4⟩<;>
  rw [h1,h3] at h<;>nlinarith
lemma gr {ν:Pr ℝ} (h:cw (ν:Me ℝ)):
  cw ((ν.map bg.measurable.aemeasurable:Pr ℝ):Me ℝ):=by
 intro t
 rw [ProbabilityMeasure.toMeasure_map,
  Measure.map_apply bg.measurable (measurableSet_singleton t)]
 rcases (squash ⁻¹' {t}).eq_empty_or_nonempty with h0 | ⟨s,hs⟩
 ·rw [h0,measure_empty]
 ·refine CN (fun s' r7=>?_) (h s)
  exact jg ((show squash s'=t from r7).trans (show squash s=t from hs).symm)
lemma ep {u:ℕ→ℝ} {a:ℝ} {ψ:ℕ→ℕ} (o7:StrictMono ψ)
  (h:∀ n,|u n-a|<1/((ψ n:ℝ)+1)):Te u AB (𝓝 a):=by
 refine Metric.tendsto_atTop.2 (fun ε hε=>?_)
 obtain ⟨K,hK⟩:=exists_nat_one_div_lt hε
 refine ⟨K,fun n hn=>?_⟩
 rw [Real.dist_eq]
 have hKn:(K:ℝ)≤ψ n:=by exact_mod_cast hn.trans (o7.id_le n)
 calc |u n-a|<1/((ψ n:ℝ)+1):=h n
  _≤1/((K:ℝ)+1):=one_div_le_one_div_of_le (by positivity) (by linarith)
  _<ε:=hK
lemma h9 (P:Fi Pt) (x:Pt →ᵃ[ℝ] ℝ) {δ:ℝ} (mI:0<δ):
  ∃ f:Pt →ᵃ[ℝ] ℝ,InjOn f P∧∀ p∈P,|f p-x p|≤δ:=by
 obtain ⟨t,ht⟩:=bT P
 obtain ⟨C,hC⟩:∃ C:ℝ,C=∑ p∈P,|lin t p|+1:=⟨_,rfl⟩
 have rn:0<C:=by rw [hC]; positivity
 have hCge:∀ p∈P,|lin t p|≤C:=fun p hp=>by
  have:=Finset.single_le_sum (f:=fun p=>|lin t p|) (fun q _=>Cz _) hp
  linarith
 obtain ⟨η,⟨nt,BL⟩,xp⟩:=Set.Infinite.exists_notMem_finset
  (Set.Ioo_infinite (show (0:ℝ)<δ/C by positivity))
    ((P ×ˢ P).image (fun pq=>(x pq.2-x pq.1)/(lin t pq.1-lin t pq.2)))
 have hf:∀ p,(x+η•(lin t).toAffineMap) p=x p+η*lin t p:=fun p=>by
  simp only [AffineMap.coe_add,Pi.add_apply,AffineMap.coe_smul,Pi.smul_apply,
   LinearMap.coe_toAffineMap,CF]
 refine ⟨x+η•(lin t).toAffineMap,fun p hp q hq hpq=>?_,fun p hp=>?_⟩
 ·rw [hf,hf] at hpq
  by_contra mC
  have hl:lin t p-lin t q≠0:=sub_ne_zero.mpr (fun h=>mC (ht hp hq h))
  apply xp
  refine CD.mpr ⟨(p,q),CE.mpr ⟨hp,hq⟩,?_⟩
  simp only
  rw [div_eq_iff hl]
  linear_combination (-1:ℝ)*hpq
 ·rw [hf,add_sub_cancel_left,abs_mul,abs_of_pos nt]
  rw [lt_div_iff₀ rn] at BL
  nlinarith [hCge p hp]
lemma ed {P:ℕ→Fi Pt} {hP:∀ n,(P n).Nonempty}
  {x f:ℕ→Pt→ℝ} {ν:Pr ℝ}
  (mw:Te (fun n=>ag (x n) (P n) (hP n)) AB (𝓝 ν))
  (xe:∀ n,∀ p∈P n,|f n p-x n p|≤1/((n:ℝ)+1)) {z:ℝ}
  (hz:0<(ν:Me ℝ) {z}) {r:ℝ} (hr:0<r):
  ∀ᶠ n in AB,((ν:Me ℝ) {z}).toReal/2*(P n).card≤
   af (f n) (P n) (AC z r):=by
 have m6:0<((ν:Me ℝ) {z}).toReal:=ENNReal.toReal_pos hz.ne' (Co _ _)
 have mF:((ν:Me ℝ) {z}).toReal/2<
   ((ν:Me ℝ) (AC z (r/2))).toReal:=by
  have:((ν:Me ℝ) {z}).toReal≤((ν:Me ℝ) (AC z (r/2))).toReal:=
   ENNReal.toReal_mono (Co _ _)
    (measure_mono (singleton_subset_iff.mpr (Metric.mem_ball_self (by linarith))))
  linarith
 filter_upwards [ah mw Metric.isOpen_ball mF,
  da (e:=1) (show 0<r/2 by linarith)] with n hn hn'
 refine hn.le.trans ?_
 exact_mod_cast cE (fun p hp hpz=>⟨hp,by
  simp only [Metric.mem_ball,Real.dist_eq] at hpz ⊢
  have:=xe n p hp
  calc |f n p-z|≤|f n p-x n p|+|x n p-z|:=abs_sub_le _ _ _
   _<r:=by linarith⟩)
set_option maxHeartbeats 1000000 in
lemma jE {k M:ℕ} (hk:4≤k) (hM:1≤M) (S:a6 k M) {N:ℕ→ℕ}
  (hN:StrictMono N) (F:ℕ→Pt →ᵃ[ℝ] ℝ) (B:ℕ→Fi Pt) (pZ:∀ n,B n⊆S.P (N n))
  (hB:∀ n,(B n).Nonempty) (α β:ℕ→ℝ) (mS:∀ n,α n<β n)
  (tb:∀ n,∀ p∈B n,α n≤F n p∧F n p≤β n)
  (uK:∀ n,∃ p∈S.P (N n),F n p=α n) (uZ:∀ n,∃ p∈S.P (N n),F n p=β n)
  {c:ℝ} (hc:0<c) (mz:∀ n,c*(S.P (N n)).card≤(B n).card)
  {xd:Pr ℝ}
  (sE:Te (fun n=>ag (fun p=>(F n p-α n)/(β n-α n)) (B n) (hB n))
    AB (𝓝 xd)) (wR:cw (xd:Me ℝ))
  {a b cb:ℝ} (hab:a<b) (hcb:0<cb)
  (nV:Te α AB (𝓝 a)) (hd:Te (fun n=>β n-α n) AB (𝓝 0))
  (hb:∀ n,cb*(S.P (N n)).card≤
    af (F n) (S.P (N n)) (AC b ((b-a)/4))):
  False:=by
 have qw:∀ n,0<β n-α n:=fun n=>sub_pos.mpr (mS n)
 have hT:∀ n,∃ T:Pt ≃ᵃ[ℝ] Pt,∀ z,(T z).1=F n z-α n:=by
  intro n
  obtain ⟨p,-,hp⟩:=uK n
  obtain ⟨q,-,hq⟩:=uZ n
  obtain ⟨T,hT⟩:=bZ (F n) (p:=p) (q:=q)
   (by rw [hp,hq]; exact (mS n).ne)
  refine ⟨T.trans (AffineEquiv.constVAdd ℝ Pt ((-α n,0):Pt)),fun z=>?_⟩
  simp only [AffineEquiv.trans_apply,AffineEquiv.constVAdd_apply,vadd_eq_add,Prod.fst_add,
   hT]
  ring
 choose T hT using hT
 have x9:∀ n,∃ h:Pt→Pt,aA (i7 (β n-α n)) h (ds (β n-α n)) dT:=
  fun n=>d8 (qw n)
 choose hinv e using x9
 obtain ⟨V,wc⟩:∃ V:ℕ→Fi Pt,
   V=fun n=>(S.P (N n)).filter (fun p=>α n≤F n p):=⟨_,rfl⟩
 have qn:∀ n p,p∈V n↔p∈S.P (N n)∧α n≤F n p:=fun n p=>by
  rw [wc]; simp only [rq]
 have hVP:∀ n,V n⊆S.P (N n):=fun n p hp=>((qn n p).1 hp).1
 have hBV:∀ n,B n⊆V n:=fun n p hp=>(qn n p).2 ⟨pZ n hp,(tb n p hp).1⟩
 have zc:∀ n,ak (S.P (N n)) (V n):=fun n=>by
  rw [wc]
  exact (aQ _).br ((convex_Ici (α n)).affine_preimage (F n))
 have hTV:∀ n,∀ p∈V n,T n p∈ds (β n-α n):=fun n p hp=>by
  have h1:=((qn n p).1 hp).2
  have h2:=qw n
  show -(β n-α n)<(T n p).1
  rw [hT]
  linarith
 have qs:∀ n,InjOn (fun p=>i7 (β n-α n) (T n p)) (V n):=fun n p hp q hq h=>
  (T n).injective ((e n).injOn (hTV n p hp) (hTV n q hq) h)
 obtain ⟨Q,oJ⟩:∃ Q:ℕ→Fi Pt,
   Q=fun n=>(V n).image (fun p=>i7 (β n-α n) (T n p)):=⟨_,rfl⟩
 have rg:∀ n,dU k M (Q n):=fun n=>by
  have h1:dU k M ((V n).image (T n)):=
   aL (T n) ((S.gF (N n)).b9 (zc n))
  have h2:=(e n).gp (P:=(V n).image (T n)) (fun z hz=>by
   obtain ⟨p,hp,rfl⟩:=CD.mp hz
   exact hTV n p hp) h1
  rw [Finset.image_image] at h2
  rw [oJ]
  exact h2
 have mL:∀ n,(Q n).card=(V n).card:=fun n=>by
  rw [oJ]; exact CR (qs n)
 have uT:∀ n,(B n).card≤(Q n).card:=fun n=>by
  rw [mL]; exact AP (hBV n)
 have t9:∀ n,(Q n).card≤(S.P (N n)).card:=fun n=>by
  rw [mL]; exact AP (hVP n)
 let SQ:a6 k M:=a6.iZ S hN Q rg hc
  (fun n=>(mz n).trans (by exact_mod_cast uT n))
 have m7:∀ n,(Q n).Nonempty:=SQ.nonempty
 have hX:∀ n,∀ p,(i7 (β n-α n) (T n p)).1=
   (F n p-α n)/(F n p-α n+(β n-α n)):=fun n p=>by
  simp only [i7,hT]
 have vL:∀ n,∀ q∈Q n,q.1∈Icc (0:ℝ) 1:=fun n q hq=>by
  rw [oJ] at hq
  obtain ⟨p,hp,rfl⟩:=CD.mp hq
  rw [hX n p]
  have h0:=((qn n p).1 hp).2
  have vw:=qw n
  constructor
  ·exact div_nonneg (by linarith) (by linarith)
  ·rw [div_le_one (by linarith)]; linarith
 obtain ⟨χ,μ,hχ,sX⟩:=an (fun _=>Prod.fst) Q m7
  isCompact_Icc vL
 obtain ⟨Bi,pR⟩:∃ Bi:ℕ→Fi Pt,
   Bi=fun n=>(B n).image (fun p=>i7 (β n-α n) (T n p)):=⟨_,rfl⟩
 have A9:∀ n,Bi n⊆Q n:=fun n=>by
  rw [pR,oJ]; exact Finset.image_subset_image (hBV n)
 have vi:∀ n,(Bi n).Nonempty:=fun n=>by rw [pR]; exact (hB n).image _
 have uy:∀ n,(Bi n).card=(B n).card:=fun n=>by
  rw [pR]; exact CR ((qs n).mono (hBV n))
 have qR:∀ n,((Bi (χ n)).card:ℝ)/(Q (χ n)).card∈Icc (0:ℝ) 1:=fun n=>by
  have sL:(0:ℝ)<(Q (χ n)).card:=by exact_mod_cast (m7 _).card_pos
  refine ⟨by positivity,?_⟩
  rw [div_le_one sL]
  exact_mod_cast AP (A9 _)
 obtain ⟨nO,-,rN,Ap,mD⟩:=isCompact_Icc.tendsto_subseq qR
 have hβ'pos:c≤nO:=by
  refine ge_of_tendsto mD (Eventually.of_forall (fun n=>?_))
  have sL:(0:ℝ)<(Q (χ (rN n))).card:=by exact_mod_cast (m7 _).card_pos
  simp only [Function.comp_apply]
  rw [le_div_iff₀ sL,uy]
  calc c*((Q (χ (rN n))).card:ℝ)≤c*(S.P (N (χ (rN n)))).card:=
        AE (by exact_mod_cast t9 _) hc.le
   _≤_:=mz _
 have zd:∀ m,ag Prod.fst (Bi m) (vi m)=
   ag (squash∘fun p=>(F m p-α m)/(β m-α m)) (B m) (hB m):=by
  intro m
  have key:∀ (X:Fi Pt) (wQ:X.Nonempty),
    X=(B m).image (fun p=>i7 (β m-α m) (T m p))→
    ag Prod.fst X wQ=
     ag (squash∘fun p=>(F m p-α m)/(β m-α m)) (B m) (hB m):=by
   rintro X wQ rfl
   refine (aU _ ((qs m).mono (hBV m)) (hB m) wQ).trans
    (i0 (fun p hp=>?_) (hB m))
   simp only [Function.comp_apply,squash]
   rw [hX m p]
   have h0:0≤F m p-α m:=by linarith [(tb m p hp).1]
   have hdm:=qw m
   have rC:0≤(F m p-α m)/(β m-α m):=div_nonneg h0 hdm.le
   rw [abs_of_nonneg rC]
   field_simp
   ring
  exact key _ _ (by rw [pR])
 have h0:Te (fun n=>ag
   (fun p=>(F (χ (rN n)) p-α (χ (rN n)))/(β (χ (rN n))-α (χ (rN n))))
   (B (χ (rN n))) (hB (χ (rN n)))) AB (𝓝 xd):=
  sE.comp (hχ.comp Ap).tendsto_atTop
 have Ak:Te (fun n=>ag Prod.fst (Bi (χ (rN n))) (vi _)) AB
   (𝓝 (xd.map bg.measurable.aemeasurable)):=
  (aH h0 bg).congr (fun n=>(zd _).symm)
 have yU:Te (fun n=>ag Prod.fst (Q (χ (rN n))) (m7 _)) AB (𝓝 μ):=
  sX.comp Ap.tendsto_atTop
 have hdom:∀ E:Set ℝ,MeasurableSet E→
   nO*(((xd.map bg.measurable.aemeasurable:Pr ℝ):Me ℝ) E).toReal≤
    ((μ:Me ℝ) E).toReal:=fun E hE=>
  cH (f:=fun _=>Prod.fst) (W:=fun n=>Bi (χ (rN n)))
   (P:=fun n=>Q (χ (rN n))) (fun n=>A9 _) Ak yU mD hE
 have xO:¬ aF (μ:Me ℝ):=by
  intro mZ
  set ρ:Pr ℝ:=xd.map bg.measurable.aemeasurable with pb
  have sD:cw (ρ:Me ℝ):=gr wR
  set C:={z:ℝ | (μ:Me ℝ) {z}=0} with hC
  have hCm:MeasurableSet C:=au _
  have hμC:(μ:Me ℝ) C=0:=by
   unfold aF aa at mZ
   rw [← Measure.restrict_eq_zero]
   exact mZ
  have h1:=hdom C hCm
  rw [hμC,ENNReal.toReal_zero] at h1
  have hρC:(ρ:Me ℝ) C=0:=by
   have h2:((ρ:Me ℝ) C).toReal=0:=
    le_antisymm (by nlinarith [ENNReal.toReal_nonneg (a:=(ρ:Me ℝ) C)])
     ENNReal.toReal_nonneg
   exact ((ENNReal.toReal_eq_zero_iff _).mp h2).resolve_right (Co _ _)
  have hCc:Cᶜ.Countable:=by
   have:Cᶜ={z | 0<(μ:Me ℝ) {z}}:=by
    ext z; simp [hC,pos_iff_ne_zero]
   rw [this]
   exact Measure.countable_meas_pos_of_disjoint_iUnion (fun z=>measurableSet_singleton z)
    (fun x y qB=>Set.disjoint_singleton.mpr qB)
  have:NullSingletonClass (ρ:Me ℝ):=⟨sD⟩
  have Cm:(ρ:Me ℝ) Cᶜ=0:=hCc.measure_zero _
  have h3:(ρ:Me ℝ) univ≤(ρ:Me ℝ) C+(ρ:Me ℝ) Cᶜ:=by
   rw [← union_compl_self C]; exact measure_union_le _ _
  rw [hρC,Cm,measure_univ] at h3
  simp at h3
 have hev1:∀ δ>0,∀ᶠ n in AB,
   cb*(Q n).card≤af Prod.fst (Q n) (CI 1 δ):=by
  intro δ mI
  have hα':∀ᶠ n in AB,|α n-a|<(b-a)/4:=by
   have:=(Metric.tendsto_nhds.mp nV) ((b-a)/4) (by linarith)
   simpa [Real.dist_eq] using this
  have hd':∀ᶠ n in AB,β n-α n≤δ*((b-a)/2):=
   hd.eventually (eventually_le_nhds (by nlinarith))
  filter_upwards [hα',hd'] with n pX ph
  rw [oJ]
  simp only
  rw [CR (qs n),cR _ (qs n)]
  calc cb*((V n).card:ℝ)≤cb*(S.P (N n)).card:=
        AE (by exact_mod_cast AP (hVP n)) hcb.le
   _≤af (F n) (S.P (N n)) (AC b ((b-a)/4)):=hb n
   _≤_:=by
    refine Nat.cast_le.mpr (cE (fun p hp se=>?_))
    simp only [Metric.mem_ball,Real.dist_eq] at se
    rw [abs_lt] at se pX
    have hu:(b-a)/2<F n p-α n:=by linarith
    refine ⟨(qn n p).2 ⟨hp,by linarith⟩,?_⟩
    simp only [Function.comp_apply,Metric.mem_closedBall,Real.dist_eq]
    rw [hX n p]
    have vw:=qw n
    have hud:0<F n p-α n+(β n-α n):=by linarith
    have:(F n p-α n)/(F n p-α n+(β n-α n))-1=
        -((β n-α n)/(F n p-α n+(β n-α n))):=by
        field_simp; ring
    rw [this,abs_neg,abs_of_nonneg (div_nonneg vw.le hud.le),CA hud]
    nlinarith
 have hμ1:0<(μ:Me ℝ) {1}:=
  dj (f:=fun _=>Prod.fst) (P:=fun n=>Q (χ n)) sX hcb
   (fun δ mI=>hχ.tendsto_atTop.eventually (hev1 δ mI))
 have x1:Te (fun n=>ag ((fun _:ℕ=>(AffineMap.fst:Pt →ᵃ[ℝ] ℝ)) n)
   ((SQ.comp χ hχ).P n) ((SQ.comp χ hχ).nonempty n)) AB (𝓝 μ):=sX
 rcases d3 hk hM (SQ.comp χ hχ) (fun _=>AffineMap.fst) 1
   (fun n q hq=>by
     have:=vL (χ n) q hq
     exact ⟨by simp; linarith [this.1],by simpa using this.2⟩) x1 with mZ | hal
 ·exact xO mZ
 ·exact hμ1.ne' (hal 1)
lemma d5 {k M:ℕ} (hk:4≤k) (hM:1≤M) (S:a6 k M)
  (f:ℕ→Pt →ᵃ[ℝ] ℝ) (hinj:∀ n,InjOn (f n) (S.P n)) {a b ca cb:ℝ} (hab:a<b)
  (hca:0<ca) (hcb:0<cb)
  (ha:∀ r>0,∀ᶠ n in AB,ca*(S.P n).card≤af (f n) (S.P n) (AC a r))
  (hb:∀ᶠ n in AB,
    cb*(S.P n).card≤af (f n) (S.P n) (AC b ((b-a)/4))):False:=by
 have ob:∀ m:ℕ,∀ᶠ n in AB,
   ca*(S.P n).card≤af (f n) (S.P n) (AC a (1/((m:ℝ)+1)))∧
   cb*(S.P n).card≤af (f n) (S.P n) (AC b ((b-a)/4)):=
  fun m=>(ha _ (by positivity)).and hb
 obtain ⟨φ,mU,BH⟩:=Filter.extraction_forall_of_eventually ob
 obtain ⟨W,nm⟩:∃ W:ℕ→Fi Pt,W=fun m=>
   (S.P (φ m)).filter (fun p=>f (φ m) p∈AC a (1/((m:ℝ)+1))):=⟨_,rfl⟩
 have mW:∀ m p,p∈W m↔p∈S.P (φ m)∧|f (φ m) p-a|<1/((m:ℝ)+1):=by
  intro m p; rw [nm]; simp only [rq,Metric.mem_ball,Real.dist_eq]
 have o6:∀ m,W m⊆S.P (φ m):=fun m p hp=>((mW m p).1 hp).1
 have ng:∀ m,ca*(S.P (φ m)).card≤(W m).card:=fun m=>by
  have:=(BH m).1
  rw [bq] at this
  rw [nm]; exact this
 have nk:∀ m,ak (S.P (φ m)) (W m):=fun m=>by
  rw [nm]
  exact (aQ _).br ((convex_ball a _).affine_preimage (f (φ m)))
 have hWF:∀ m,dU k M (W m):=fun m=>(S.gF (φ m)).b9 (nk m)
 let SW:a6 k M:=a6.iZ S mU W hWF hca ng
 have zY:∀ m,InjOn (f (φ m)) (SW.P m):=fun m=>(hinj (φ m)).mono (o6 m)
 obtain ⟨c,ψ,α,β,xd,hB,hc,o7,mS,uK,uZ,mz,sE,wR⟩:=
  f6 hk hM SW (fun m=>f (φ m)) zY
 have vn:∀ n p,p∈cu (W (ψ n)) (f (φ (ψ n))) (α n) (β n)↔
   p∈W (ψ n)∧α n≤f (φ (ψ n)) p∧f (φ (ψ n)) p≤β n:=by
  intro n p; simp only [cu,rq]
 have hαa:∀ n,|α n-a|<1/((ψ n:ℝ)+1):=fun n=>by
  obtain ⟨p,hp,hpα⟩:=uK n
  have BI:f (φ (ψ n)) p=α n:=hpα
  rw [← BI]
  exact ((mW (ψ n) p).1 hp).2
 have hβa:∀ n,|β n-a|<1/((ψ n:ℝ)+1):=fun n=>by
  obtain ⟨p,hp,hpβ⟩:=uZ n
  have AL:f (φ (ψ n)) p=β n:=hpβ
  rw [← AL]
  exact ((mW (ψ n) p).1 hp).2
 have nV:=ep o7 hαa
 have hd:Te (fun n=>β n-α n) AB (𝓝 0):=by
  simpa using (ep o7 hβa).sub nV
 refine jE hk hM S (mU.comp o7) (fun n=>f (φ (ψ n)))
  (fun n=>cu (W (ψ n)) (f (φ (ψ n))) (α n) (β n))
  (fun n p hp=>o6 _ ((vn n p).1 hp).1) hB α β mS
  (fun n p hp=>((vn n p).1 hp).2)
  (fun n=>let ⟨p,hp,h⟩:=uK n; ⟨p,o6 _ hp,h⟩)
  (fun n=>let ⟨p,hp,h⟩:=uZ n; ⟨p,o6 _ hp,h⟩)
  (c:=c*ca) (by positivity) (fun n=>?_) sE wR hab hcb nV hd
  (fun n=>(BH (ψ n)).2)
 calc c*ca*((S.P (φ (ψ n))).card:ℝ)=c*(ca*(S.P (φ (ψ n))).card):=by ring
  _≤c*(W (ψ n)).card:=AE (ng (ψ n)) hc.le
  _≤_:=mz n
end gT
open gT
lemma jh {k M:ℕ} (hk:4≤k) (hM:1≤M) (S:a6 k M)
  (x:ℕ→Pt →ᵃ[ℝ] ℝ) {ν:Pr ℝ}
  (mw:Te (fun n=>ag (x n) (S.P n) (S.nonempty n)) AB (𝓝 ν))
  (a b:ℝ) (ha:0<(ν:Me ℝ) {a}) (hb:0<(ν:Me ℝ) {b}):a=b:=by
 by_contra mC
 have hf:∀ n,∃ f:Pt →ᵃ[ℝ] ℝ,
   InjOn f (S.P n)∧∀ p∈S.P n,|f p-x n p|≤1/((n:ℝ)+1):=
  fun n=>h9 (S.P n) (x n) (by positivity)
 choose f oX uJ using hf
 have key:∀ z,0<(ν:Me ℝ) {z}→∀ r>0,∀ᶠ n in AB,
   ((ν:Me ℝ) {z}).toReal/2*(S.P n).card≤af (f n) (S.P n) (AC z r):=
  fun z hz r hr=>ed (x:=fun n=>x n) (f:=fun n=>f n) mw
   uJ hz hr
 have mA:∀ z,0<(ν:Me ℝ) {z}→0<((ν:Me ℝ) {z}).toReal/2:=
  fun z hz=>by
   have:=ENNReal.toReal_pos hz.ne' (Co _ _)
   positivity
 rcases lt_or_gt_of_ne mC with h | h
 ·exact d5 hk hM S f oX h (mA a ha) (mA b hb) (key a ha)
   (key b hb _ (by linarith))
 ·exact d5 hk hM S f oX h (mA b hb) (mA a ha) (key b hb)
   (key a ha _ (by linarith))
end aW
end
section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace aW
open scoped Classical
namespace lv
lemma lx {μ:Me ℝ} {a b t:ℝ} (ha:ar μ a) (hb:ar μ b)
  (o1:a≤t) (htb:t≤b) (ht:¬ ar μ t):
  ∃ a' b',a'<b'∧ar μ a'∧ar μ b'∧∀ z∈Ioo a' b',¬ ar μ z:=by
 set T:={z | ar μ z} with hTdef
 have hT:IsClosed T:=eC μ
 have hne1:(T∩Icc a t).Nonempty:=⟨a,ha,le_refl a,o1⟩
 have hne2:(T∩Icc t b).Nonempty:=⟨b,hb,htb,le_refl b⟩
 have v5:BddAbove (T∩Icc a t):=⟨t,fun z hz=>hz.2.2⟩
 have vj:BddBelow (T∩Icc t b):=⟨t,fun z hz=>hz.2.1⟩
 have pg:=(hT.inter isClosed_Icc).csSup_mem hne1 v5
 have Aw:=(hT.inter isClosed_Icc).csInf_mem hne2 vj
 have Bj:sSup (T∩Icc a t)≠t:=by
  intro h; apply ht; have:=pg.1; rw [h] at this; exact this
 have Aj:sInf (T∩Icc t b)≠t:=by
  intro h; apply ht; have:=Aw.1; rw [h] at this; exact this
 refine ⟨sSup (T∩Icc a t),sInf (T∩Icc t b),
  (lt_of_le_of_ne pg.2.2 Bj).trans (lt_of_le_of_ne Aw.2.1 (Ne.symm Aj)),
  pg.1,Aw.1,?_⟩
 intro z hz hzT
 rcases le_or_gt z t with hzt | hzt
 ·have:z≤ sSup (T∩Icc a t):=le_csSup v5 ⟨hzT,pg.2.1.trans hz.1.le,hzt⟩
  linarith [hz.1]
 ·have:sInf (T∩Icc t b)≤z:=csInf_le vj ⟨hzT,hzt.le,hz.2.le.trans Aw.2.2⟩
  linarith [hz.2]
lemma gN (P : Fi Pt) (x : Pt →ᵃ[ℝ] ℝ) :
  ∃ f:Pt →ᵃ[ℝ] ℝ,InjOn f P∧∀ p∈P,∀ q∈P,x p<x q→f p<f q:=by
 obtain ⟨t,ht⟩:=bT P
 have ob:∀ᶠ η in 𝓝 (0:ℝ),∀ pq∈P ×ˢ P,
   x pq.1<x pq.2→x pq.1+η*lin t pq.1<x pq.2+η*lin t pq.2:=by
  rw [eventually_all_finset]
  intro pq _
  by_cases mF:x pq.1<x pq.2
  ·have hc:Te (fun η:ℝ=>x pq.2+η*lin t pq.2-(x pq.1+η*lin t pq.1))
          (𝓝 0) (𝓝 (x pq.2-x pq.1)):=
    (by fun_prop:Continuous
          (fun η:ℝ=>x pq.2+η*lin t pq.2-(x pq.1+η*lin t pq.1))).tendsto' 0 _
          (by simp)
   filter_upwards [hc.eventually_const_lt (sub_pos.mpr mF)] with η hη _
   linarith
  ·exact Eventually.of_forall (fun _ h=>absurd h mF)
 obtain ⟨η,hη,nt⟩:=((ob.filter_mono nhdsWithin_le_nhds).and
  (self_mem_nhdsWithin:Ioi (0:ℝ)∈𝓝[>] 0)).exists
 have Ck:0<η:=nt
 have hf:∀ p,(x+η•(lin t).toAffineMap) p=x p+η*lin t p:=fun p=>by
  simp only [AffineMap.coe_add,Pi.add_apply,AffineMap.coe_smul,Pi.smul_apply,
   LinearMap.coe_toAffineMap,CF]
 refine ⟨x+η•(lin t).toAffineMap,fun p hp q hq hpq=>?_,fun p hp q hq mF=>?_⟩
 ·rw [hf,hf] at hpq
  rcases lt_trichotomy (x p) (x q) with h | h | h
  ·have:=hη (p,q) (CE.mpr ⟨hp,hq⟩) h
   simp only at this
   linarith
  ·have:η*lin t p=η*lin t q:=by linarith
   exact ht hp hq (mul_left_cancel₀ Ck.ne' this)
  ·have:=hη (q,p) (CE.mpr ⟨hq,hp⟩) h
   simp only at this
   linarith
 ·rw [hf,hf]
  exact hη (p,q) (CE.mpr ⟨hp,hq⟩) mF
lemma cx {W:Fi Pt} {f:Pt→ℝ} (hf:InjOn f W) {m:ℕ} (pg:1≤ m)
  (hm:m≤W.card):∃ r∈W,(W.filter (fun p=>f p≤f r)).card=m:=by
 obtain ⟨S,oR,qA,hS⟩:=a5 hf hm
 have mC:S.Nonempty:=by rw [← Finset.card_pos]; omega
 obtain ⟨r,hr,n8⟩:=S.exists_max_image f mC
 refine ⟨r,oR hr,?_⟩
 rw [← qA]
 congr 1
 ext p
 simp only [rq]
 constructor
 ·rintro ⟨o2,hpr⟩
  by_contra tV
  have:=hS r hr p (Finset.mem_sdiff.mpr ⟨o2,tV⟩)
  linarith
 ·intro tV
  exact ⟨oR tV,n8 p tV⟩
lemma gX {W:Fi Pt} {f:Pt→ℝ} (hf:InjOn f W) {m:ℕ} (pg:1≤ m)
  (hm:m≤W.card):∃ r∈W,(W.filter (fun p=>f r≤f p)).card=m:=by
 have hf':InjOn (fun p=>-f p) W:=fun p hp q hq h=>hf hp hq (neg_inj.mp h)
 obtain ⟨r,hr,hc⟩:=cx hf' pg hm
 refine ⟨r,hr,?_⟩
 simpa using hc
lemma iF (P:Fi Pt) (x:Pt →ᵃ[ℝ] ℝ) {a b ε:ℝ} (hab:a+ε≤b-ε)
  {m:ℕ} (pg:1≤ m) (hma:m≤af x P (AC a ε))
  (hmb:m≤af x P (AC b ε)):
  ∃ Q:Fi Pt,ak P Q∧m≤af x Q (AC a ε)∧
   m≤af x Q (AC b ε)∧
   Q.card≤2*m+af x P (Icc (a+ε) (b-ε)):=by
 obtain ⟨f,oX,oc⟩:=gN P x
 have zQ:((P.filter (fun p=>x p∈AC a ε):Fi Pt):Set Pt)⊆P:=
  Finset.coe_subset.mpr (CM _ _)
 have zk:((P.filter (fun p=>x p∈AC b ε):Fi Pt):Set Pt)⊆P:=
  Finset.coe_subset.mpr (CM _ _)
 obtain ⟨ry,B9,hqc⟩:=gX (oX.mono zQ) pg hma
 obtain ⟨o9,ti,yK⟩:=cx (oX.mono zk) pg hmb
 obtain ⟨tj,xD⟩:=rq.mp B9
 obtain ⟨pP,xy⟩:=rq.mp ti
 rw [Real.ball_eq_Ioo,mem_Ioo] at xD xy
 set D:Set Pt:=f ⁻¹' Icc (f ry) (f o9) with hD
 have oV:∀ p,p∈P.filter (·∈D)↔p∈P∧f ry≤f p∧f p≤f o9:=by
  intro p
  rw [rq,hD,mem_preimage,mem_Icc]
 refine ⟨P.filter (·∈D),(aQ P).br ((convex_Icc _ _).affine_preimage f),
  ?_,?_,?_⟩
 ·rw [← hqc]
  refine AP (fun p hp=>?_)
  obtain ⟨sb,uI⟩:=rq.mp hp
  obtain ⟨nb,tY⟩:=rq.mp sb
  have wG:=tY
  rw [Real.ball_eq_Ioo,mem_Ioo] at wG
  refine rq.mpr ⟨(oV p).mpr ⟨nb,uI,?_⟩,tY⟩
  exact (oc p nb o9 pP (by linarith)).le
 ·rw [← yK]
  refine AP (fun p hp=>?_)
  obtain ⟨uC,uI⟩:=rq.mp hp
  obtain ⟨nb,tY⟩:=rq.mp uC
  have wG:=tY
  rw [Real.ball_eq_Ioo,mem_Ioo] at wG
  refine rq.mpr ⟨(oV p).mpr ⟨nb,?_,uI⟩,tY⟩
  exact (oc ry tj p nb (by linarith)).le
 ·have my:P.filter (·∈D)⊆
    ((P.filter (fun p => x p ∈ AC a ε)).filter (fun p => f ry ≤ f p) ∪
      P.filter (fun p=>x p∈Icc (a+ε) (b-ε)))∪
    (P.filter (fun p=>x p∈AC b ε)).filter (fun p=>f p≤f o9):=by
   intro p hp
   obtain ⟨nb,np,nG⟩:=(oV p).mp hp
   have uE:a-ε<x p:=by
    by_contra h
    have:=oc p nb ry tj (by linarith)
    linarith
   have u0:x p<b+ε:=by
    by_contra h
    have:=oc o9 pP p nb (by linarith)
    linarith
   simp only [Finset.mem_union,rq,Real.ball_eq_Ioo,mem_Ioo,mem_Icc]
   by_cases h1:x p<a+ε
   ·exact Or.inl (Or.inl ⟨⟨nb,uE,h1⟩,np⟩)
   ·by_cases h2:x p≤b-ε
    ·exact Or.inl (Or.inr ⟨nb,by linarith,h2⟩)
    ·exact Or.inr ⟨⟨nb,by linarith,u0⟩,nG⟩
  refine (AP my).trans ?_
  refine (CO _ _).trans ?_
  have:=CO ((P.filter (fun p=>x p∈AC a ε)).filter
   (fun p=>f ry≤f p)) (P.filter (fun p=>x p∈Icc (a+ε) (b-ε)))
  rw [bq]
  omega
lemma gs (P : Fi Pt) (s : Pt →ᵃ[ℝ] ℝ)
  (h1:1≤(P.filter (fun p=>s p< -1/2)).card)
  (hle:(P.filter (fun p=>s p< -1/2)).card≤(P.filter (fun p=>1/2<s p)).card):
  ∃ Q:Fi Pt,ak P Q∧P.filter (fun p=>s p< -1/2)⊆Q∧
   (P.filter (fun p=>s p< -1/2)).card≤(Q.filter (fun p=>1/2<s p)).card∧
   Q.card≤2*(P.filter (fun p=>s p< -1/2)).card+
    (P.filter (fun p=>|s p|≤1/2)).card:=by
 obtain ⟨f,oX,oc⟩:=gN P s
 have A3:((P.filter (fun p=>1/2<s p):Fi Pt):Set Pt)⊆P:=
  Finset.coe_subset.mpr (CM _ _)
 obtain ⟨o9,ti,yK⟩:=cx (oX.mono A3) h1 hle
 obtain ⟨pP,hr₀s⟩:=rq.mp ti
 set D:Set Pt:=f ⁻¹' Iic (f o9) with hD
 have oV:∀ p,p∈P.filter (·∈D)↔p∈P∧f p≤f o9:=by
  intro p
  rw [rq,hD,mem_preimage,mem_Iic]
 refine ⟨P.filter (·∈D),(aQ P).br ((convex_Iic _).affine_preimage f),
  ?_,?_,?_⟩
 ·intro p hp
  obtain ⟨nb,wa⟩:=rq.mp hp
  exact (oV p).mpr ⟨nb,(oc p nb o9 pP (by linarith)).le⟩
 ·conv_lhs=>rw [← yK]
  refine AP (fun p hp=>?_)
  obtain ⟨o2,uI⟩:=rq.mp hp
  obtain ⟨nb,wa⟩:=rq.mp o2
  exact rq.mpr ⟨(oV p).mpr ⟨nb,uI⟩,wa⟩
 ·have my:P.filter (·∈D)⊆
    (P.filter (fun p=>s p< -1/2)∪P.filter (fun p=>|s p|≤1/2))∪
          (P.filter (fun p=>1/2<s p)).filter (fun p=>f p≤f o9):=by
   intro p hp
   obtain ⟨nb,uI⟩:=(oV p).mp hp
   simp only [Finset.mem_union,rq]
   by_cases h1:s p< -1/2
   ·exact Or.inl (Or.inl ⟨nb,h1⟩)
   ·by_cases h2:|s p|≤1/2
    ·exact Or.inl (Or.inr ⟨nb,h2⟩)
    ·refine Or.inr ⟨⟨nb,?_⟩,uI⟩
     rw [abs_le] at h2
     push Not at h1
     by_contra h3
     exact h2 ⟨by linarith,not_lt.mp h3⟩
  refine (AP my).trans ?_
  refine (CO _ _).trans ?_
  have:=CO (P.filter (fun p=>s p< -1/2))
   (P.filter (fun p=>|s p|≤1/2))
  omega
lemma fW {u:ℝ} (hu:-3≤u):-3≤u/(u+4)∧u/(u+4)≤1:=by
 have h:0<u+4:=by linarith
 constructor
 ·rw [le_div_iff₀ h]; linarith
 ·rw [CA h]; linarith
lemma lU {u:ℝ} (hu:-3≤u) (Bs:u< -1/2):u/(u+4)≤-1/7:=by
 have h:0<u+4:=by linarith
 rw [CA h]; linarith
lemma lC {u:ℝ} (Bs:1/2<u):1/9≤u/(u+4):=by
 have h:0<u+4:=by linarith
 rw [le_div_iff₀ h]; linarith
lemma l3 {u:ℝ} (hu:-3≤u) (h:u/(u+4)∈AC (0:ℝ) (1/10)):
  |u|≤1/2:=by
 have h4:0<u+4:=by linarith
 rw [Real.ball_eq_Ioo,mem_Ioo,zero_sub,zero_add] at h
 obtain ⟨h1,h2⟩:=h
 rw [lt_div_iff₀ h4] at h1
 rw [div_lt_iff₀ h4] at h2
 rw [abs_le]
 constructor<;>linarith
lemma k6 {k M:ℕ} (hk:4≤k) (hM:1≤M) (S:a6 k M)
  (x:ℕ→Pt →ᵃ[ℝ] ℝ) (R:ℝ) (hR:∀ n,∀ p∈S.P n,x n p∈Icc (-R) R)
  {ν:Pr ℝ}
  (mw:Te (fun n=>ag (x n) (S.P n) (S.nonempty n)) AB (𝓝 ν))
  {a b:ℝ} (hab:a<b) (ha:ar (ν:Me ℝ) a)
  (hb:ar (ν:Me ℝ) b) (nq:∀ z∈Ioo a b,¬ ar (ν:Me ℝ) z):
  False:=by
 set e:=(b-a)/4 with he
 have he0:0<e:=by rw [he]; linarith
 set ε:ℕ→ℝ:=fun j=>e/((j:ℝ)+1) with nD
 have qm:∀ j,0<ε j:=fun j=>by simp only [nD]; positivity
 have hεe:∀ j,ε j≤e:=fun j=>by
  simp only [nD]
  rw [CA (by positivity)]
  have:(0:ℝ)≤j:=Cw j
  nlinarith
 have zr:∀ j,a+ε j≤b-ε j:=fun j=>by
  have:=hεe j
  rw [he] at this
  linarith
 have step:∀ j:ℕ,∃ n m:ℕ,j+1≤ m∧m≤af (x n) (S.P n) (AC a (ε j))∧
   m≤af (x n) (S.P n) (AC b (ε j))∧
   af (x n) (S.P n) (Icc (a+ε j) (b-ε j))≤ m:=by
  intro j
  have mZ:=ENNReal.toReal_pos (ha (ε j) (qm j)).ne' (Co _ _)
  have se:=ENNReal.toReal_pos (hb (ε j) (qm j)).ne' (Co _ _)
  set r:=min ((ν:Me ℝ) (AC a (ε j))).toReal
   ((ν:Me ℝ) (AC b (ε j))).toReal/2 with hr
  have nL:0<r:=by rw [hr]; exact half_pos (lt_min mZ se)
  have w6:r<((ν:Me ℝ) (AC a (ε j))).toReal:=by
   rw [hr]; linarith [min_le_left ((ν:Me ℝ) (AC a (ε j))).toReal
    ((ν:Me ℝ) (AC b (ε j))).toReal]
  have A4:r<((ν:Me ℝ) (AC b (ε j))).toReal:=by
   rw [hr]; linarith [min_le_right ((ν:Me ℝ) (AC a (ε j))).toReal
    ((ν:Me ℝ) (AC b (ε j))).toReal]
  have o5:((ν:Me ℝ) (Icc (a+ε j) (b-ε j))).toReal<r:=by
   rw [aM _ (fun z hz=>nq z
    ⟨by linarith [hz.1,qm j],by linarith [hz.2,qm j]⟩)]
   simpa using nL
  have e1:=ah mw Metric.isOpen_ball w6
  have e2:=ah mw Metric.isOpen_ball A4
  have e3:=aj mw isClosed_Icc o5
  have e4:∀ᶠ n in AB,((j:ℝ)+1)/r≤(S.P n).card:=
   (tendsto_natCast_atTop_atTop.comp S.av).eventually_ge_atTop _
  obtain ⟨n,h1,h2,h3,h4⟩:=(e1.and (e2.and (e3.and e4))).exists
  rw [CA nL] at h4
  refine ⟨n,min (af (x n) (S.P n) (AC a (ε j)))
   (af (x n) (S.P n) (AC b (ε j))),?_,min_le_left _ _,min_le_right _ _,?_⟩
  ·apply le_min
   ·have:((j+1:ℕ):ℝ)<af (x n) (S.P n) (AC a (ε j)):=by
     push_cast; linarith
    exact_mod_cast this.le
   ·have:((j+1:ℕ):ℝ)<af (x n) (S.P n) (AC b (ε j)):=by
     push_cast; linarith
    exact_mod_cast this.le
  ·apply le_min
   ·have:(af (x n) (S.P n) (Icc (a+ε j) (b-ε j)):ℝ)<
      af (x n) (S.P n) (AC a (ε j)):=by linarith
    exact_mod_cast this.le
   ·have:(af (x n) (S.P n) (Icc (a+ε j) (b-ε j)):ℝ)<
      af (x n) (S.P n) (AC b (ε j)):=by linarith
    exact_mod_cast this.le
 choose n m pg hma hmb o5 using step
 have step2:∀ j,∃ Q:Fi Pt,ak (S.P (n j)) Q∧
   m j≤af (x (n j)) Q (AC a (ε j))∧
   m j≤af (x (n j)) Q (AC b (ε j))∧Q.card≤3*m j:=by
  intro j
  obtain ⟨Q,hQ,h1,h2,h3⟩:=iF (S.P (n j)) (x (n j)) (zr j)
   (by have:=pg j; omega) (hma j) (hmb j)
  exact ⟨Q,hQ,h1,h2,by have:=o5 j; omega⟩
 choose Q ps hQa hQb hQc using step2
 have mL:∀ j,j+1≤(Q j).card:=fun j=>by
  have:=hQa j
  have:=ft (x (n j)) (Q j) (AC a (ε j))
  have:=pg j
  omega
 have m7:∀ j,(Q j).Nonempty:=fun j=>Finset.card_pos.mp (by have:=mL j; omega)
 have rg:∀ j,dU k M (Q j):=fun j=>(S.gF (n j)).b9 (ps j)
 have hQR:∀ j,∀ p∈Q j,x (n j) p∈Icc (-R) R:=fun j p hp=>
  hR (n j) p ((ps j).1 hp)
 obtain ⟨φ,μ,mU,og⟩:=an (fun j=>⇑(x (n j))) Q m7
  isCompact_Icc hQR
 let S':a6 k M:=⟨fun j=>Q (φ j),fun j=>rg (φ j),fun j=>m7 (φ j),
  tendsto_atTop_mono (fun j=>le_trans (mU.id_le j) (by have:=mL (φ j); omega))
   tendsto_id⟩
 have nj:∀ c,(c=a∨c=b)→0<(μ:Me ℝ) {c}:=by
  intro c hc
  refine dj og (c:=1/3) (by norm_num) (fun δ mI=>?_)
  filter_upwards [mU.tendsto_atTop.eventually (da (e:=e) mI)] with j hj
  have my:AC c (ε (φ j))⊆CI c δ:=
   Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hj)
  have h1:=cz (x (n (φ j))) (Q (φ j)) my
  have h2:m (φ j)≤af (x (n (φ j))) (Q (φ j)) (AC c (ε (φ j))):=by
   rcases hc with rfl | rfl
   ·exact hQa (φ j)
   ·exact hQb (φ j)
  have h3:=hQc (φ j)
  have h4:((Q (φ j)).card:ℝ)≤
    3*af (x (n (φ j))) (Q (φ j)) (CI c δ):=by
   exact_mod_cast (show (Q (φ j)).card≤3*af (x (n (φ j))) (Q (φ j))
    (CI c δ) by omega)
  linarith
 exact hab.ne (jh hk hM S' (fun j=>x (n (φ j))) og a b
  (nj a (Or.inl rfl)) (nj b (Or.inr rfl)))
lemma g7 {k M:ℕ} {P:Fi Pt} (hP:dU k M P) (s:Pt →ᵃ[ℝ] ℝ)
  (vo:∀ p∈P,-3≤ s p)
  (h1:1≤(P.filter (fun p=>s p< -1/2)).card)
  (hle:(P.filter (fun p=>s p< -1/2)).card≤(P.filter (fun p=>1/2<s p)).card):
  ∃ Q:Fi Pt,dU k M Q∧(P.filter (fun p=>s p< -1/2)).card≤Q.card∧
   Q.card≤2*(P.filter (fun p=>s p< -1/2)).card+
    (P.filter (fun p=>|s p|≤1/2)).card∧
   (∀ p∈Q,dM p∈Icc (-3) 1)∧
   (P.filter (fun p=>s p< -1/2)).card≤af dM Q (Icc (-3) (-1/7))∧
   (P.filter (fun p=>s p< -1/2)).card≤af dM Q (Icc (1/9) 1)∧
   af dM Q (AC 0 (1/10))≤(P.filter (fun p=>|s p|≤1/2)).card:=by
 obtain ⟨Q₀,qo,my,xq,mz⟩:=gs P s h1 hle
 have oQ:Q₀⊆P:=qo.1
 obtain ⟨p,hp⟩:=Finset.card_pos.mp
  (show 0<(P.filter (fun p=>s p< -1/2)).card by omega)
 obtain ⟨q,hq⟩:=Finset.card_pos.mp
  (show 0<(P.filter (fun p=>1/2<s p)).card by omega)
 have hpq:s p≠s q:=by
  have h1:=(rq.mp hp).2
  have h2:=(rq.mp hq).2
  intro h
  linarith
 obtain ⟨T,hT⟩:=bZ s hpq
 obtain ⟨g,e⟩:=d8 (show (0:ℝ)<4 by norm_num)
 have hTH:((Q₀.image T:Fi Pt):Set Pt)⊆ds 4:=by
  intro z hz
  obtain ⟨w,hw,rfl⟩:=CD.mp hz
  show -4<(T w).1
  rw [hT]
  linarith [vo w (oQ hw)]
 have AX:InjOn (⇑T) (Q₀:Set Pt):=T.injective.injOn
 have rp:InjOn (i7 4) ((Q₀.image T:Fi Pt):Set Pt):=e.injOn.mono hTH
 have tO:∀ w,(i7 4 (T w)).1=s w/(s w+4):=fun w=>by
  simp only [i7,hT]
 have mG:∀ S:Set ℝ,af dM ((Q₀.image T).image (i7 4)) S=
   af (fun w=>s w/(s w+4)) Q₀ S:=by
  intro S
  rw [cR _ rp,cR _ AX]
  exact gU (fun w _=>tO w) S
 have sW:((Q₀.image T).image (i7 4)).card=Q₀.card:=by
  rw [CR rp,Finset.card_image_of_injective _ T.injective]
 refine ⟨(Q₀.image T).image (i7 4),
  e.gp hTH (aL T (hP.b9 qo)),?_,?_,?_,?_,?_,?_⟩
 ·rw [sW]; exact AP my
 ·rw [sW]; exact mz
 ·intro z hz
  obtain ⟨y,hy,rfl⟩:=CD.mp hz
  obtain ⟨w,hw,rfl⟩:=CD.mp hy
  show (i7 4 (T w)).1∈Icc (-3) 1
  rw [tO]
  exact fW (vo w (oQ hw))
 ·rw [mG,bq]
  refine AP (fun w hw=>?_)
  obtain ⟨vJ,hws⟩:=rq.mp hw
  refine rq.mpr ⟨my hw,?_⟩
  exact ⟨(fW (vo w vJ)).1,lU (vo w vJ) hws⟩
 ·rw [mG,bq]
  refine xq.trans (AP (fun w hw=>?_))
  obtain ⟨x6,hws⟩:=rq.mp hw
  refine rq.mpr ⟨x6,?_⟩
  exact ⟨lC hws,(fW (vo w (oQ x6))).2⟩
 ·rw [mG]
  refine AP (fun w hw=>?_)
  obtain ⟨x6,sf⟩:=rq.mp hw
  exact rq.mpr ⟨oQ x6,l3 (vo w (oQ x6)) sf⟩
end lv
open lv
lemma eK {k M:ℕ} (hk:4≤k) (hM:1≤M) (S:a6 k M)
  (x:ℕ→Pt →ᵃ[ℝ] ℝ) (R:ℝ) (hR:∀ n,∀ p∈S.P n,x n p∈Icc (-R) R)
  {ν:Pr ℝ}
  (mw:Te (fun n=>ag (x n) (S.P n) (S.nonempty n)) AB (𝓝 ν))
  {a b t:ℝ} (ha:ar (ν:Me ℝ) a) (hb:ar (ν:Me ℝ) b)
  (o1:a≤t) (htb:t≤b):ar (ν:Me ℝ) t:=by
 by_contra ht
 obtain ⟨a',b',xl,ou,v3,nq⟩:=lx ha hb o1 htb ht
 exact k6 hk hM S x R hR mw xl ou v3 nq
lemma lT {k M:ℕ} (hk:4≤k) (hM:1≤M):
  ∃ A:ℕ,1≤A∧∀ P:Fi Pt,dU k M P→∀ s:Pt →ᵃ[ℝ] ℝ,
   (∀ p∈P,-3≤ s p)→
   (P.filter (fun p=>s p< -1/2)).card≤(P.filter (fun p=>1/2<s p)).card→
   (P.filter (fun p=>s p< -1/2)).card≤
     A*(1+(P.filter (fun p=>|s p|≤1/2)).card):=by
 by_contra mR
 push Not at mR
 choose P hPF s vo hle mF using fun j:ℕ=>mR (j+1) (by omega)
 have step:∀ j:ℕ,∃ Q:Fi Pt,dU k M Q∧j+1≤Q.card∧
   (∀ p∈Q,dM p∈Icc (-3) 1)∧
   Q.card≤3*af dM Q (Icc (-3) (-1/7))∧
   Q.card≤3*af dM Q (Icc (1/9) 1)∧
   (j+1)*af dM Q (AC 0 (1/10))≤Q.card:=by
  intro j
  have hl:=mF j
  set Nm:=((P j).filter (fun p=>s j p< -1/2)).card with rW
  set N0:=((P j).filter (fun p=>|s j p|≤1/2)).card with hN0def
  have vZ:(j+1)*N0<Nm:=by nlinarith
  have hN0':N0<Nm:=by nlinarith
  have hj:j+1≤Nm:=by nlinarith
  obtain ⟨Q,rg,hQ1,hQ2,hQ3,hQ4,hQ5,hQ6⟩:=
   g7 (hPF j) (s j) (vo j) (by omega) (hle j)
  refine ⟨Q,rg,by omega,hQ3,by omega,by omega,?_⟩
  calc (j + 1) * af dM Q (AC 0 (1/10)) ≤ (j + 1) * N0 :=
        Nat.mul_le_mul_left _ hQ6
   _≤Q.card:=by omega
 choose Q rg mL n0 hQl hQr hQm using step
 have m7:∀ j,(Q j).Nonempty:=fun j=>
  Finset.card_pos.mp (by have:=mL j; omega)
 obtain ⟨φ,μ,mU,og⟩:=an (fun _=>⇑dM) Q m7
  (isCompact_Icc (a:=(-3:ℝ)) (b:=1)) n0
 let S':a6 k M:=⟨fun j=>Q (φ j),fun j=>rg (φ j),fun j=>m7 (φ j),
  tendsto_atTop_mono (fun j=>le_trans (mU.id_le j) (by have:=mL (φ j); omega))
   tendsto_id⟩
 have mA:∀ F:Set ℝ,IsClosed F→(∀ j,(Q j).card≤3*af dM (Q j) F)→
   0<(μ:Me ℝ) F:=by
  intro F hF A7
  have:=aE og hF (r:=1/3) (Eventually.of_forall (fun j=>by
   have:((Q (φ j)).card:ℝ)≤3*af dM (Q (φ j)) F:=by
    exact_mod_cast A7 (φ j)
   linarith))
  exact (ENNReal.toReal_pos_iff.mp (by linarith)).1
 obtain ⟨a,ha,haS⟩:=aZ _ (mA _ isClosed_Icc hQl)
 obtain ⟨b,hb,xu⟩:=aZ _ (mA _ isClosed_Icc hQr)
 have h0:(μ:Me ℝ) (AC 0 (1/10))=0:=by
  refine cD og Metric.isOpen_ball (fun r hr=>?_)
  obtain ⟨N,hN⟩:=exists_nat_gt (1/r)
  filter_upwards [mU.tendsto_atTop.eventually (eventually_ge_atTop N)] with j hj
  have h1:(((φ j+1)*af dM (Q (φ j)) (AC 0 (1/10)):ℕ):ℝ)≤
    (Q (φ j)).card:=by exact_mod_cast hQm (φ j)
  push_cast at h1
  have h2:(N:ℝ)≤φ j:=by exact_mod_cast hj
  rw [div_lt_iff₀ hr] at hN
  have h3:(0:ℝ)≤af dM (Q (φ j)) (AC 0 (1/10)):=Cw _
  have h4:1≤((φ j:ℝ)+1)*r:=by nlinarith [CK h2 hr.le]
  show (af dM (Q (φ j)) (AC 0 (1/10)):ℝ)≤r*(Q (φ j)).card
  calc (af dM (Q (φ j)) (AC 0 (1/10)) : ℝ)=af dM (Q (φ j)) (AC 0 (1/10))*1:=(mul_one _).symm
   _≤af dM (Q (φ j)) (AC 0 (1/10))*(((φ j:ℝ)+1)*r):=
        AE h4 h3
   _=(((φ j:ℝ)+1)*af dM (Q (φ j)) (AC 0 (1/10)))*r:=by ring
   _≤(Q (φ j)).card*r:=CK h1 hr.le
   _=r*(Q (φ j)).card:=mul_comm _ _
 have hS0:=eK hk hM S' (fun _=>dM) 3
  (fun j p hp=>by
    have:=n0 (φ j) p hp
    exact ⟨by linarith [this.1],by linarith [this.2]⟩)
  og haS xu (show a≤0 by linarith [ha.2]) (show (0:ℝ)≤b by linarith [hb.1])
 have:=hS0 (1/10) (by norm_num)
 rw [h0] at this
 exact lt_irrefl 0 this
end aW
end
section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace aW
open scoped Classical
namespace fw
lemma eI {μ:Me Pt} {f:Pt→Pt} (hf:Continuous f) {z:Pt}
  (hz:ar μ z):ar (μ.map f) (f z):=by
 intro ε hε
 rw [Measure.map_apply hf.measurable Metric.isOpen_ball.measurableSet]
 obtain ⟨δ,mI,hδf⟩:=Metric.continuous_iff.mp hf z ε hε
 exact (hz δ mI).trans_le (measure_mono (fun w hw=>hδf w hw))
lemma e9 {p q:Pt} (hpq:p≠q):
  ∃ A:Pt ≃ᵃ[ℝ] Pt,A p=0∧A q=(1,0):=by
 obtain ⟨d1,hd1⟩:∃ d1:ℝ,d1=q.1-p.1:=⟨_,rfl⟩
 obtain ⟨d2,hd2⟩:∃ d2:ℝ,d2=q.2-p.2:=⟨_,rfl⟩
 have hD:d1 ^ 2+d2 ^ 2≠0:=by
  intro h0
  apply hpq
  have h1:d1=0:=by nlinarith [sq_nonneg d1,sq_nonneg d2]
  have h2:d2=0:=by nlinarith [sq_nonneg d1,sq_nonneg d2]
  ext<;>linarith
 have nU:d1/(d1 ^ 2+d2 ^ 2)*(-d1/(d1 ^ 2+d2 ^ 2))-
   d2/(d1 ^ 2+d2 ^ 2)*(d2/(d1 ^ 2+d2 ^ 2))≠0:=by
  have e:d1/(d1 ^ 2+d2 ^ 2)*(-d1/(d1 ^ 2+d2 ^ 2))-
    d2/(d1 ^ 2+d2 ^ 2)*(d2/(d1 ^ 2+d2 ^ 2))=-(1/(d1 ^ 2+d2 ^ 2)):=by
   field_simp
   ring
  rw [e]
  simpa using hD
 refine ⟨(AffineEquiv.constVAdd ℝ Pt (-p)).trans (bA _ _ _ _ nU).toAffineEquiv,?_,?_⟩
 ·simp
 ·simp only [AffineEquiv.trans_apply,AffineEquiv.constVAdd_apply,vadd_eq_add,
   LinearEquiv.coe_toAffineEquiv,aR,Prod.fst_add,Prod.snd_add,Prod.fst_neg,
   Prod.snd_neg]
  have e1:-p.1+q.1=d1:=by rw [hd1]; ring
  have e2:-p.2+q.2=d2:=by rw [hd2]; ring
  rw [e1,e2]
  ext
  ·field_simp
  ·field_simp
   ring
lemma dP {μ:Me Pt} [IsProbabilityMeasure μ]
  (AR:Convex ℝ {z | ar μ z}) (mV:∀ L,IsLine L→μ L=0):
  (interior {z | ar μ z}).Nonempty:=by
 rw [AR.interior_nonempty_iff_affineSpan_eq_top]
 by_contra mC
 obtain ⟨z0,-,rC⟩:=aZ μ (s:=univ) (by simp)
 have hdir:vectorSpan ℝ {z | ar μ z}≠⊤:=by
  intro h
  apply mC
  rw [← AffineSubspace.direction_eq_top_iff_of_nonempty
   ⟨z0,subset_affineSpan ℝ _ rC⟩,direction_affineSpan]
  exact h
 obtain ⟨f,q1,hfle⟩:=Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hdir)
 have hfw:∀ w:Pt,f w=f (1,0)*w.1+f (0,1)*w.2:=by
  intro w
  have:w=w.1•((1:ℝ),(0:ℝ))+w.2•((0:ℝ),(1:ℝ)):=by ext<;>simp
  conv_lhs=>rw [this]
  rw [map_add,map_smul,map_smul,CF,CF]
  ring
 have hL:IsLine {w:Pt | f (1,0)*w.1+f (0,1)*w.2=f z0}:=by
  refine ⟨f (1,0),f (0,1),f z0,?_,rfl⟩
  intro h
  obtain ⟨h1,h2⟩:=Prod.ext_iff.mp h
  apply q1
  ext
  ·simp only at h1; simp [h1]
  ·simp only at h2; simp [h2]
 have hTL:{z | ar μ z}⊆{w:Pt | f (1,0)*w.1+f (0,1)*w.2=f z0}:=by
  intro w hw
  have na:=hfle (vsub_mem_vectorSpan ℝ hw rC)
  rw [LinearMap.mem_ker,vsub_eq_sub,map_sub,sub_eq_zero] at na
  simp only [Cy]
  rw [← hfw w,na]
 have Cd:μ {z | ar μ z}ᶜ=0:=
  aM μ (fun z hz=>hz)
 have hLc:=CN (compl_subset_compl.mpr hTL) Cd
 have h1:μ univ≤0:=by
  calc μ univ≤μ _+μ _:=
        measure_univ_le_add_compl {w:Pt | f (1,0)*w.1+f (0,1)*w.2=f z0}
   _=0:=by rw [mV _ hL,hLc,add_zero]
 simp at h1
set_option maxHeartbeats 1000000 in
lemma kp {k M:ℕ} (hk:4≤k) (hM:1≤M) (S:a6 k M) (A:Pt ≃ᵃ[ℝ] Pt)
  {ν:Pr Pt}
  (mw:Te (fun n=>ag A (S.P n) (S.nonempty n)) AB (𝓝 ν))
  {s:ℝ} (rl:0<s) (uF:s<1)
  (h0:ar (ν:Me Pt) 0) (h1:ar (ν:Me Pt) (1,0)):
  ar (ν:Me Pt) (s,0):=by
 by_contra hs
 obtain ⟨ε,hε,qm⟩:=(db _ _).mp hs
 obtain ⟨η,hη⟩:∃ η:ℝ,η=min (ε/2) (min (s/2) ((1-s)/2)):=⟨_,rfl⟩
 have nt:0<η:=by
  rw [hη]; exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
 have hηε:η≤ε/2:=by rw [hη]; exact min_le_left _ _
 have hηs:η≤ s/2:=by rw [hη]; exact (min_le_right _ _).trans (min_le_left _ _)
 have hηs':η≤(1-s)/2:=by rw [hη]; exact (min_le_right _ _).trans (min_le_right _ _)
 obtain ⟨C,hC⟩:∃ C:Set Pt,C={w | -1≤w.1∧w.1≤2∧|w.2|≤η}:=⟨_,rfl⟩
 have hCc:Convex ℝ C:=by
  rw [hC]
  intro p hp q hq a b ha hb hab
  simp only [Cy,abs_le] at hp hq ⊢
  obtain ⟨np,nG,qx,hp4⟩:=hp
  obtain ⟨sJ,wA,yZ,hq4⟩:=hq
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,CF]
  refine ⟨?_,?_,?_,?_⟩
  ·nlinarith [AE np ha,AE sJ hb]
  ·nlinarith [AE nG ha,AE wA hb]
  ·nlinarith [AE qx ha,AE yZ hb]
  ·nlinarith [AE hp4 ha,AE hq4 hb]
 obtain ⟨xA,uR⟩:∃ xA:Pt →ᵃ[ℝ] ℝ,∀ w,xA w=(A w).1:=
  ⟨(AffineMap.fst:Pt →ᵃ[ℝ] ℝ).comp (A:Pt →ᵃ[ℝ] Pt),fun w=>rfl⟩
 obtain ⟨Q,hQ⟩:∃ Q:ℕ→Fi Pt,Q=fun n=>(S.P n).filter (fun w=>A w∈C):=
  ⟨_,rfl⟩
 have n0:∀ n w,w∈Q n↔w∈S.P n∧A w∈C:=fun n w=>by
  rw [hQ]; exact rq
 have ps:∀ n,ak (S.P n) (Q n):=fun n=>
  ⟨fun w hw=>((n0 n w).mp hw).1,(A:Pt →ᵃ[ℝ] Pt) ⁻¹' C,hCc.affine_preimage _,by
    ext w
    simp only [Finset.mem_coe,mem_inter_iff,n0,mem_preimage,AffineEquiv.coe_toAffineMap]⟩
 have mL:∀ n,(Q n).card≤(S.P n).card:=fun n=>by
  rw [hQ]; exact Finset.card_filter_le _ _
 have hQR:∀ n,∀ w∈Q n,xA w∈Icc (-2:ℝ) 2:=fun n w hw=>by
  have hC':=((n0 n w).mp hw).2
  rw [hC] at hC'
  obtain ⟨h1,h2,-⟩:=hC'
  rw [uR]
  exact ⟨by linarith,h2⟩
 have hc0:∀ n,af A (S.P n) (AC 0 η)≤
   af xA (Q n) (CI 0 η):=by
  intro n
  unfold af
  refine AP (fun w hw=>?_)
  obtain ⟨vJ,sf⟩:=rq.mp hw
  rw [Metric.mem_ball,fa] at sf
  simp only [Prod.fst_zero,Prod.snd_zero,sub_zero,max_lt_iff,abs_lt] at sf
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩:=sf
  refine rq.mpr ⟨(n0 n w).mpr ⟨vJ,?_⟩,?_⟩
  ·rw [hC]
   refine ⟨by linarith,by linarith,?_⟩
   rw [abs_le]
   exact ⟨by linarith,by linarith⟩
  ·rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,uR,abs_le]
   exact ⟨by linarith,by linarith⟩
 have tI:∀ n,af A (S.P n) (AC (1,0) η)≤
   af xA (Q n) (CI 1 η):=by
  intro n
  unfold af
  refine AP (fun w hw=>?_)
  obtain ⟨vJ,sf⟩:=rq.mp hw
  rw [Metric.mem_ball,fa] at sf
  simp only [sub_zero,max_lt_iff,abs_lt] at sf
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩:=sf
  refine rq.mpr ⟨(n0 n w).mpr ⟨vJ,?_⟩,?_⟩
  ·rw [hC]
   refine ⟨by linarith,by linarith,?_⟩
   rw [abs_le]
   exact ⟨by linarith,by linarith⟩
  ·rw [Metric.mem_closedBall,Real.dist_eq,uR,abs_le]
   exact ⟨by linarith,by linarith⟩
 have hcm:∀ n,af xA (Q n) (AC s η)≤
   af A (S.P n) (CI (s,0) η):=by
  intro n
  unfold af
  refine AP (fun w hw=>?_)
  obtain ⟨x6,sf⟩:=rq.mp hw
  obtain ⟨vJ,hwC⟩:=(n0 n w).mp x6
  rw [hC] at hwC
  obtain ⟨-,-,h3⟩:=hwC
  rw [Metric.mem_ball,Real.dist_eq,uR] at sf
  refine rq.mpr ⟨vJ,?_⟩
  rw [Metric.mem_closedBall,fa]
  simp only [sub_zero]
  exact max_le sf.le h3
 have xX:(ν:Me Pt) (CI (s,0) η)=0:=
  CN (Metric.closedBall_subset_ball (by linarith)) qm
 have BB:=ENNReal.toReal_pos (h0 η nt).ne' (Co _ _)
 have np:=ENNReal.toReal_pos (h1 η nt).ne' (Co _ _)
 obtain ⟨r,hr⟩:∃ r:ℝ,r=min ((ν:Me Pt) (AC 0 η)).toReal
   ((ν:Me Pt) (AC (1,0) η)).toReal/2:=⟨_,rfl⟩
 have nL:0<r:=by rw [hr]; exact half_pos (lt_min BB np)
 have w6:r<((ν:Me Pt) (AC 0 η)).toReal:=by
  rw [hr]; linarith [min_le_left ((ν:Me Pt) (AC 0 η)).toReal
   ((ν:Me Pt) (AC (1,0) η)).toReal]
 have A4:r<((ν:Me Pt) (AC (1,0) η)).toReal:=by
  rw [hr]; linarith [min_le_right ((ν:Me Pt) (AC 0 η)).toReal
   ((ν:Me Pt) (AC (1,0) η)).toReal]
 obtain ⟨N,hN⟩:=eventually_atTop.mp
  ((ah mw Metric.isOpen_ball w6).and
    (ah mw Metric.isOpen_ball A4))
 have vs:∀ n,r*(S.P (n+N)).card<
   af xA (Q (n+N)) (CI 0 η):=fun n=>by
  have h:=(hN (n+N) (Nat.le_add_left N n)).1
  have h':(af A (S.P (n+N)) (AC 0 η):ℝ)≤
    af xA (Q (n+N)) (CI 0 η):=by exact_mod_cast hc0 (n+N)
  linarith
 have yQ:∀ n,r*(S.P (n+N)).card<
   af xA (Q (n+N)) (CI 1 η):=fun n=>by
  have h:=(hN (n+N) (Nat.le_add_left N n)).2
  have h':(af A (S.P (n+N)) (AC (1,0) η):ℝ)≤
    af xA (Q (n+N)) (CI 1 η):=by exact_mod_cast tI (n+N)
  linarith
 have sT:∀ n,r*(S.P (n+N)).card<(Q (n+N)).card:=fun n=>by
  have h:=vs n
  have h':(af xA (Q (n+N)) (CI 0 η):ℝ)≤(Q (n+N)).card:=by
   exact_mod_cast ft _ _ _
  linarith
 have m7:∀ n,(Q (n+N)).Nonempty:=fun n=>by
  rw [← Finset.card_pos]
  have h:=sT n
  have:(0:ℝ)≤r*(S.P (n+N)).card:=by positivity
  exact_mod_cast this.trans_lt h
 obtain ⟨ψ,ν1,o7,wF⟩:=an (fun _=>⇑xA)
  (fun n=>Q (n+N)) m7 (K:=Icc (-2:ℝ) 2) isCompact_Icc
  (fun n w hw=>hQR (n+N) w hw)
 have zF:Te (fun n=>ψ n+N) AB AB:=
  (tendsto_add_atTop_nat N).comp o7.tendsto_atTop
 let S':a6 k M:=⟨fun n=>Q (ψ n+N),fun n=>(S.gF _).b9 (ps _),
  fun n=>m7 (ψ n),
  a9 (g:=fun n=>(S.P (ψ n+N)).card) nL (S.av.comp zF)
   (fun n=>(sT (ψ n)).le)⟩
 have hQrS:∀ n,r*(Q (ψ n+N)).card≤r*(S.P (ψ n+N)).card:=fun n=>
  AE (by exact_mod_cast mL _) nL.le
 have mA:∀ c:ℝ,(∀ n,r*(S.P (ψ n+N)).card≤
   af xA (Q (ψ n+N)) (CI c η))→
   0<(ν1:Me ℝ) (CI c η):=by
  intro c hc
  have hle:=aE wF Metric.isClosed_closedBall (r:=r)
   (Eventually.of_forall (fun n=>(hQrS n).trans (hc n)))
  refine pos_iff_ne_zero.mpr (fun h=>?_)
  rw [h,ENNReal.toReal_zero] at hle
  linarith
 obtain ⟨a,xE,ha⟩:=aZ _
  (mA 0 (fun n=>(vs (ψ n)).le))
 obtain ⟨b,wv,hb⟩:=aZ _
  (mA 1 (fun n=>(yQ (ψ n)).le))
 rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at xE wv
 have o5:(ν1:Me ℝ) (AC s η)=0:=by
  refine cD wF Metric.isOpen_ball (fun r' tT=>?_)
  have e:=aj mw Metric.isClosed_closedBall
   (r:=r'*r) (by rw [xX,ENNReal.toReal_zero]; positivity)
  filter_upwards [zF.eventually e] with n hn
  have h1:(af xA (Q (ψ n+N)) (AC s η):ℝ)≤
    af A (S.P (ψ n+N)) (CI (s,0) η):=by exact_mod_cast hcm _
  have h2:=sT (ψ n)
  have h3:r'*(r*(S.P (ψ n+N)).card)≤r'*(Q (ψ n+N)).card:=
   AE h2.le tT.le
  show (af xA (Q (ψ n+N)) (AC s η):ℝ)≤r'*(Q (ψ n+N)).card
  nlinarith
 have uO:=eK hk hM S' (fun _=>xA) 2 (fun n w hw=>hQR _ w hw) wF (t:=s)
  ha hb (by linarith) (by linarith)
 exact (uO η nt).ne' o5
lemma j1 {k M:ℕ} (hk:4≤k) (hM:1≤M) (S:a6 k M)
  {μ:Pr Pt}
  (mw:Te (fun n=>ag id (S.P n) (S.nonempty n)) AB (𝓝 μ)):
  Convex ℝ {z | ar (μ:Me Pt) z}:=by
 intro p hp q hq a b ha hb hab
 by_cases hpq:p=q
 ·rw [hpq,← add_smul,hab,one_smul]; exact hq
 obtain ⟨A,hAp,hAq⟩:=e9 hpq
 have pB:Continuous A:=AffineMap.continuous_of_finiteDimensional (A:Pt →ᵃ[ℝ] Pt)
 have zD:Continuous A.symm:=
  AffineMap.continuous_of_finiteDimensional (A.symm:Pt →ᵃ[ℝ] Pt)
 have AF:Te (fun n=>ag A (S.P n) (S.nonempty n)) AB
   (𝓝 (μ.map pB.measurable.aemeasurable)):=aH mw pB
 have qM:((μ.map pB.measurable.aemeasurable:Pr Pt):Me Pt)=(μ:Me Pt).map A:=
  ProbabilityMeasure.toMeasure_map _ _
 have h0:ar ((μ.map pB.measurable.aemeasurable:Pr Pt):Me Pt) 0:=by
  rw [qM,← hAp]; exact eI pB hp
 have h1:ar ((μ.map pB.measurable.aemeasurable:Pr Pt):Me Pt) (1,0):=by
  rw [qM,← hAq]; exact eI pB hq
 have xi:A (a•p+b•q)=(b,0):=by
  have:=Convex.combo_affine_apply (f:=(A:Pt →ᵃ[ℝ] Pt)) (x:=p) (y:=q) hab
  rw [AffineEquiv.coe_toAffineMap] at this
  rw [this,hAp,hAq]
  ext<;>simp
 show ar _ (a•p+b•q)
 rcases hb.lt_or_eq with rY | rY
 ·rcases (show b≤1 by linarith).lt_or_eq with pY | pY
  ·have key:=kp hk hM S A AF rY pY h0 h1
   rw [qM,← xi] at key
   have h2:=eI zD key
   have hid:(A.symm∘A:Pt→Pt)=id:=funext A.symm_apply_apply
   rwa [Measure.map_map zD.measurable pB.measurable,hid,Measure.map_id,
    A.symm_apply_apply] at h2
  ·have tW:a=0:=by linarith
   rw [tW,pY,zero_smul,one_smul,zero_add]
   exact hq
 ·have x3:a=1:=by linarith
  rw [x3,← rY,zero_smul,one_smul,add_zero]
  exact hp
lemma dE {ν:Pr ℝ} (h:cw (ν:Me ℝ)):
  ¬ aF (ν:Me ℝ):=by
 intro mZ
 have h1:aa (ν:Me ℝ)=(ν:Me ℝ):=by
  unfold aa
  have:{z | (ν:Me ℝ) {z}=0}=univ:=eq_univ_of_forall h
  rw [this,Measure.restrict_univ]
 unfold aF at mZ
 rw [h1] at mZ
 have h2:=measure_univ (μ:=(ν:Me ℝ))
 rw [mZ] at h2
 simp at h2
lemma eN {k M:ℕ} (hk:4≤k) (hM:1≤M)
  (sx:∀ N:ℕ,∃ P:Fi Pt,dU k M P∧N≤P.card):
  ∃ (S:a6 k M) (R:ℝ) (μ:Pr Pt),
   (∀ n,(S.P n:Set Pt)⊆square R)∧
   Te (fun n=>ag id (S.P n) (S.nonempty n)) AB (𝓝 μ)∧
   (∀ L,IsLine L→(μ:Me Pt) L=0):=by
 choose P hP using sx
 let pa:a6 k M:=⟨fun n=>P (n+1),fun n=>(hP (n+1)).1,
  fun n=>Finset.card_pos.mp (by have:=(hP (n+1)).2; omega),
  tendsto_atTop_mono (fun n=>le_trans (Nat.le_succ n) (hP (n+1)).2) tendsto_id⟩
 have hx:∀ n,∃ x:Pt →ᵃ[ℝ] ℝ,InjOn x (pa.P n):=fun n=>by
  obtain ⟨t,ht⟩:=bT (pa.P n)
  exact ⟨(lin t).toAffineMap,ht⟩
 choose x Ba using hx
 obtain ⟨c,φ,α,β,ν,hB,hc,mU,mS,-,-,mz,yy,o1⟩:=f6 hk hM pa x Ba
 have sY:∀ n,ak (pa.P (φ n)) (cu (pa.P (φ n)) (x (φ n)) (α n) (β n)):=fun n=>
  ⟨CM _ _,(x (φ n)) ⁻¹' Icc (α n) (β n),
    (convex_Icc _ _).affine_preimage _,by
      ext p
      simp only [cu,Finset.coe_filter,Cy,mem_inter_iff,Finset.mem_coe,
       mem_preimage,mem_Icc]⟩
 let mP:a6 k M:=⟨fun n=>cu (pa.P (φ n)) (x (φ n)) (α n) (β n),
  fun n=>(pa.gF _).b9 (sY n),hB,
  a9 (g:=fun n=>(pa.P (φ n)).card) hc (pa.av.comp mU.tendsto_atTop)
   mz⟩
 have hy:∀ n,∃ y:Pt →ᵃ[ℝ] ℝ,∀ p,y p=(x (φ n) p-α n)/(β n-α n):=fun n=>
  ⟨(β n - α n)⁻¹ • (x (φ n) - AffineMap.const ℝ Pt (α n)), fun p => by
    simp [div_eq_inv_mul]⟩
 choose y hy using hy
 have tg:Te (fun n=>ag (y n) (mP.P n) (mP.nonempty n)) AB (𝓝 ν):=by
  refine yy.congr (fun n=>?_)
  have:(fun p=>(x (φ n) p-α n)/(β n-α n))=⇑(y n):=funext (fun p=>(hy n p).symm)
  simp only [this]
  rfl
 have hyR:∀ n,∀ p∈mP.P n,y n p∈Icc (-1:ℝ) 1:=by
  intro n p hp
  have sO:p∈cu (pa.P (φ n)) (x (φ n)) (α n) (β n):=hp
  simp only [cu,rq] at sO
  obtain ⟨-,h1,h2⟩:=sO
  have hd:0<β n-α n:=sub_pos.mpr (mS n)
  rw [hy n p]
  constructor
  ·have:0≤(x (φ n) p-α n)/(β n-α n):=div_nonneg (by linarith) hd.le
   linarith
  ·rw [div_le_one hd]; linarith
 obtain ⟨c',R',vd,W,A,μ,hW,hc',xx,nk,ng,s0,og,mV⟩:=
  dW hk hM mP y 1 hyR tg (dE o1)
 let nE:a6 k M:=⟨fun n=>(W n).image (A n),
  fun n=>aL (A n) ((mP.gF (vd n)).b9 (nk n)),
  fun n=>(hW n).image _,
  Tendsto.congr (fun n=>(Finset.card_image_of_injective _ (A n).injective).symm)
   (a9 (g:=fun n=>(mP.P (vd n)).card) hc'
     (mP.av.comp xx.tendsto_atTop) ng)⟩
 refine ⟨nE,R',μ,fun n=>s0 n,?_,mV⟩
 refine og.congr (fun n=>?_)
 exact (aU id (A n).injective.injOn (hW n) (nE.nonempty n)).symm
end fw
open fw
lemma jb {k M:ℕ} (hk:4≤k) (hM:1≤M)
  (sx:∀ N:ℕ,∃ P:Fi Pt,dU k M P∧N≤P.card):
  ∃ (S:a6 k M) (R:ℝ) (μ:Pr Pt),
   (∀ n,(S.P n:Set Pt)⊆square R)∧
   Te (fun n=>ag id (S.P n) (S.nonempty n)) AB (𝓝 μ)∧
   (∀ L,IsLine L→(μ:Me Pt) L=0)∧
   (interior {z | ar (μ:Me Pt) z}).Nonempty:=by
 obtain ⟨S,R,μ,p5,mw,mV⟩:=eN hk hM sx
 exact ⟨S,R,μ,p5,mw,mV,
  dP (j1 hk hM S mw) mV⟩
end aW
end
section
open Set Filter Topology
namespace aW
def qf (v:Pt):ℝ:=v.1 ^ 2+v.2 ^ 2
lemma kE (v:Pt):0≤qf v:=by unfold qf; positivity
lemma lA {v:Pt} (hv:v≠0):0<qf v:=by
 unfold qf
 rcases (kE v).lt_or_eq with h | h
 ·exact h
 ·exfalso; apply hv
  have h1:v.1 ^ 2=0:=by unfold qf at h; nlinarith [sq_nonneg v.1,sq_nonneg v.2]
  have h2:v.2 ^ 2=0:=by unfold qf at h; nlinarith [sq_nonneg v.1,sq_nonneg v.2]
  exact Prod.ext (pow_eq_zero_iff two_ne_zero |>.mp h1) (pow_eq_zero_iff two_ne_zero |>.mp h2)
lemma kR (r:ℝ) (v:Pt):qf (r•v)=r ^ 2*qf v:=by
 simp only [qf,Prod.smul_fst,Prod.smul_snd,CF]; ring
lemma gO:Continuous qf:=by unfold qf; fun_prop
lemma jL {v:Pt} {r:ℝ} (hr:0≤r) (h:qf v≤r ^ 2):
  |v.1|≤r∧|v.2|≤r:=by
 unfold qf at h
 constructor
 ·exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg v.2]) hr |> fun h'=>abs_le.mpr h'
 ·exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg v.1]) hr |> fun h'=>abs_le.mpr h'
lemma aw {A:Pt ≃ₗ[ℝ] Pt} {c p:Pt} {ρ:ℝ}:
  p∈al A c ρ↔qf (A.symm (p-c))≤ρ ^ 2:=by
 constructor
 ·rintro ⟨v,hv,rfl⟩; simpa [qf] using hv
 ·intro h; exact ⟨A.symm (p-c),h,by simp⟩
lemma dN (A:Pt ≃ₗ[ℝ] Pt) (c:Pt) {ρ nv:ℝ} (h0:0≤ρ) (h:ρ≤nv):
  al A c ρ⊆al A c nv:=fun p hp=>by
 rw [aw] at hp ⊢
 exact hp.trans (pow_le_pow_left₀ h0 h 2)
lemma b4 (A:Pt ≃ₗ[ℝ] Pt):Continuous A:=
 LinearMap.continuous_of_finiteDimensional (A:Pt →ₗ[ℝ] Pt)
lemma bJ (A:Pt ≃ₗ[ℝ] Pt) (c:Pt) (ρ:ℝ):IsCompact (al A c ρ):=by
 have qr:IsCompact {v:Pt | qf v≤ρ ^ 2}:=by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le gO continuous_const) ?_
  refine (Metric.isBounded_closedBall (x:=(0:Pt)) (r:=|ρ|)).subset fun v hv=>?_
  rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  have:=jL (Cz ρ) (by rwa [sq_abs])
  exact max_le this.1 this.2
 have:al A c ρ=(fun v=>c+A v) '' {v:Pt | qf v≤ρ ^ 2}:=by
  ext p
  simp only [al,mem_image,Cy]
  constructor<;>rintro ⟨v,hv,h⟩<;>exact ⟨v,hv,h.symm⟩
 rw [this]
 exact qr.image (continuous_const.add (b4 A))
lemma ay (A:Pt ≃ₗ[ℝ] Pt) (c:Pt) (ρ:ℝ):
  Bornology.IsBounded (al A c ρ):=
 (bJ A c ρ).isBounded
def c7 (A:Pt ≃ₗ[ℝ] Pt) (c:Pt) (ρ:ℝ):Set Pt:=
 {p | qf (A.symm (p-c))<ρ ^ 2}
lemma iw (A:Pt ≃ₗ[ℝ] Pt) (c:Pt) (ρ:ℝ):IsOpen (c7 A c ρ):=
 isOpen_lt (gO.comp ((b4 A.symm).comp
  (continuous_id.sub continuous_const))) continuous_const
lemma dZ (A:Pt ≃ₗ[ℝ] Pt) (c:Pt) (ρ:ℝ):
  c7 A c ρ⊆al A c ρ:=fun _ hp=>aw.mpr (le_of_lt hp)
lemma d7 (A:Pt ≃ₗ[ℝ] Pt) (c:Pt) {ρ nv:ℝ} (h0:0≤ρ)
  (h:ρ<nv):al A c ρ⊆c7 A c nv:=fun p hp=>by
 rw [aw] at hp
 exact hp.trans_lt (pow_lt_pow_left₀ h h0 two_ne_zero)
lemma dt (A:Pt ≃ₗ[ℝ] Pt) (c:Pt) {r:ℝ} (hr:0<r) (ρ:ℝ):
  al ((LinearEquiv.smulOfNeZero ℝ Pt r hr.ne').trans A) c ρ=al A c (r*ρ):=by
 ext p
 simp only [al,Cy,LinearEquiv.trans_apply,LinearEquiv.smulOfNeZero_apply]
 constructor
 ·rintro ⟨v,hv,rfl⟩
  refine ⟨r•v,?_,rfl⟩
  show qf (r•v)≤(r*ρ) ^ 2
  have:qf v≤ρ ^ 2:=hv
  rw [kR,mul_pow]
  exact AE this (sq_nonneg r)
 ·rintro ⟨w,hw,rfl⟩
  refine ⟨r⁻¹•w,?_,by rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]⟩
  have h1:qf w≤(r*ρ) ^ 2:=hw
  show qf (r⁻¹•w)≤ρ ^ 2
  rw [kR,inv_pow]
  rw [mul_pow] at h1
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith
def disk (ρ:ℝ):Set Pt:=al (LinearEquiv.refl ℝ Pt) 0 ρ
lemma kg {p:Pt} {ρ:ℝ}:p∈disk ρ↔qf p≤ρ ^ 2:=by
 simp [disk,aw]
lemma aN {S:Set ℝ} (hS:S.Finite) (mA:∀ y∈S,0<y):
  ∃ δ>0,∀ y∈S,δ<y:=by
 rcases S.eq_empty_or_nonempty with rfl | mC
 ·exact ⟨1,one_pos,by simp⟩
 ·have uA:hS.toFinset.Nonempty:=by simpa using mC
  set m:=hS.toFinset.min' uA
  have hm:m∈S:=by simpa using hS.toFinset.min'_mem uA
  refine ⟨m/2,by linarith [mA m hm],fun y hy=>?_⟩
  have:m≤y:=hS.toFinset.min'_le y (by simpa using hy)
  linarith [mA m hm]
namespace ab
variable (ξ:ab)
lemma cZ {s:Set Pt} (hs:(s∩CJ ξ.mult).Finite):
  ξ.mass s=∑ p∈hs.toFinset,ξ.mult p:=
 finsum_mem_eq_sum _ hs
lemma bo {s t:Set Pt} (h:s∩CJ ξ.mult⊆t)
  (ht:(t∩CJ ξ.mult).Finite):ξ.mass s≤ξ.mass t:=by
 have hs:(s∩CJ ξ.mult).Finite:=
  ht.subset fun x hx=>⟨h hx,hx.2⟩
 rw [cZ ξ hs,cZ ξ ht]
 refine Finset.sum_le_sum_of_subset fun x hx=>?_
 rw [Set.Finite.mem_toFinset] at hx ⊢
 exact ⟨h hx,hx.2⟩
lemma dS {s t:Set Pt} (h:s⊆t) (ht:Bornology.IsBounded t):
  ξ.mass s≤ξ.mass t:=
 ξ.bo (fun _ hx=>h hx.1) (ξ.bH t ht)
lemma du (F:Fi Pt) {s:Set Pt} (hF:(F:Set Pt)⊆s)
  (hs:(s∩CJ ξ.mult).Finite):∑ p∈F,ξ.mult p≤ξ.mass s:=by
 rw [cZ ξ hs,← Finset.sum_filter_ne_zero]
 refine Finset.sum_le_sum_of_subset fun x hx=>?_
 rw [rq] at hx
 rw [Set.Finite.mem_toFinset]
 exact ⟨hF hx.1,hx.2⟩
lemma jv (F:Fi Pt) (hF:∀ p∈F,ξ.mult p≠0):
  F.card≤∑ p∈F,ξ.mult p:=by
 rw [Finset.card_eq_sum_ones]
 exact CL fun p hp=>Nat.one_le_iff_ne_zero.mpr (hF p hp)
lemma d0 (p:Pt):ξ.mass {p}=ξ.mult p:=finsum_mem_singleton
lemma fm {s:Set Pt} (h:∀ p∈s,ξ.mult p=0):ξ.mass s=0:=
 finsum_mem_of_eqOn_zero h
lemma dR (B:Pt ≃ᵃ[ℝ] Pt) {s:Set Pt}
  (hs:Bornology.IsBounded s):Bornology.IsBounded (B '' s):=by
 obtain ⟨r,hr⟩:=hs.subset_closedBall 0
 exact ((isCompact_closedBall (0:Pt) r).image
  (AffineMap.continuous_of_finiteDimensional B.toAffineMap)).isBounded.subset (image_mono hr)
noncomputable def map (B:Pt ≃ᵃ[ℝ] Pt):ab where
 mult q:=ξ.mult (B.symm q)
 bH s hs:=by
  refine ((ξ.bH _ (dR B.symm hs)).image B).subset ?_
  rintro q ⟨hq,tQ⟩
  exact ⟨B.symm q,⟨⟨q,hq,rfl⟩,tQ⟩,by simp⟩
@[simp] lemma lX (B:Pt ≃ᵃ[ℝ] Pt) (q:Pt):(ξ.map B).mult q=ξ.mult (B.symm q):=
 rfl
lemma iW (B:Pt ≃ᵃ[ℝ] Pt) (s:Set Pt):(ξ.map B).mass s=ξ.mass (B.symm '' s):=
 (finsum_mem_image B.symm.injective.injOn).symm
lemma support_map (B:Pt ≃ᵃ[ℝ] Pt):
  CJ (ξ.map B).mult=B '' CJ ξ.mult:=by
 ext q
 simp only [Function.mem_support,lX,mem_image]
 exact ⟨fun h=>⟨B.symm q,h,by simp⟩,by rintro ⟨p,hp,rfl⟩; simpa using hp⟩
lemma aY.map {ξ:ab} (h:ξ.aY) (B:Pt ≃ᵃ[ℝ] Pt):
  (ξ.map B).aY:=by
 unfold aY
 rw [support_map]
 exact h.image B.injective.injOn
lemma dV (B:Pt ≃ᵃ[ℝ] Pt) (A:Pt ≃ₗ[ℝ] Pt) (c:Pt) (ρ:ℝ):
  B.symm '' al A c ρ=al (A.trans B.symm.linear) (B.symm c) ρ:=by
 have key:∀ v,B.symm (c+A v)=B.symm c+B.symm.linear (A v):=by
  intro v
  have:=B.symm.map_vadd c (A v)
  simpa [vadd_eq_add,add_comm] using this
 ext p
 simp only [al,mem_image,Cy,LinearEquiv.trans_apply]
 constructor
 ·rintro ⟨q,⟨v,hv,rfl⟩,rfl⟩; exact ⟨v,hv,key v⟩
 ·rintro ⟨v,hv,rfl⟩; exact ⟨c+A v,⟨v,hv,rfl⟩,key v⟩
lemma Doubling.map {ξ:ab} {D:ℕ} (hD:ξ.Doubling D) (B:Pt ≃ᵃ[ℝ] Pt):
  (ξ.map B).Doubling D:=by
 intro A c
 rw [iW,iW,dV,dV]
 exact hD _ _
lemma Doubling.radius {ξ:ab} {D:ℕ} (hD:ξ.Doubling D) (A:Pt ≃ₗ[ℝ] Pt)
  (c:Pt) {r:ℝ} (hr:0<r):
  ξ.mass (al A c (2*r))≤D*(1+ξ.mass (al A c r)):=by
 have:=hD ((LinearEquiv.smulOfNeZero ℝ Pt r hr.ne').trans A) c
 rwa [dt A c hr,dt A c hr,mul_one,mul_comm r 2] at this
end ab
def j4:Set Pt:={p | p.2=0}
lemma fC {p q:Pt} (h:p≠q):
  (q-p).1*(q-p).1- -(q-p).2*(q-p).2≠0:=by
 have h':=lA (sub_ne_zero.mpr h.symm)
 simp only [qf] at h'
 exact ne_of_gt (by nlinarith)
noncomputable def eU (p q:Pt) (h:p≠q):Pt ≃ᵃ[ℝ] Pt:=
 (bA (q-p).1 (-(q-p).2) (q-p).2 (q-p).1
   (fC h)).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ Pt p)
lemma fq (p q:Pt) (h:p≠q) (v:Pt):
  eU p q h v=
   p+((q-p).1*v.1+-(q-p).2*v.2,(q-p).2*v.1+(q-p).1*v.2):=by
 simp [eU,vadd_eq_add]
lemma dw (p q:Pt) (h:p≠q):
  eU p q h '' j4=(line[ℝ,p,q]:Set Pt):=by
 ext x
 rw [SetLike.mem_coe,mem_affineSpan_pair_iff_exists_lineMap_eq]
 constructor
 ·rintro ⟨v,hv,rfl⟩
  refine ⟨v.1,?_⟩
  have hv2:v.2=0:=hv
  rw [AffineMap.lineMap_apply,fq,hv2,vsub_eq_sub,vadd_eq_add]
  ext<;>simp<;>ring
 ·rintro ⟨r,rfl⟩
  refine ⟨(r,0),rfl,?_⟩
  rw [AffineMap.lineMap_apply,fq,vsub_eq_sub,vadd_eq_add]
  ext<;>simp<;>ring
lemma gW {x a:ℝ} (ha:0<a) (h:(x/a) ^ 2≤1):-a≤x∧x≤a:=by
 rw [div_pow,div_le_one (by positivity)] at h
 exact abs_le_of_sq_le_sq' h ha.le
namespace ab
variable (ξ:ab)
lemma dX {s:Set Pt} {D:ℕ}
  (h:∀ F:Fi Pt,(F:Set Pt)⊆s∩CJ ξ.mult→∑ p∈F,ξ.mult p≤D):
  (s∩CJ ξ.mult).Finite∧ξ.mass s≤D:=by
 have nK:(s∩CJ ξ.mult).Finite:=by
  by_contra nY
  obtain ⟨F,hF,mz⟩:=Set.Infinite.exists_subset_card_eq nY (D+1)
  have h1:=ξ.jv F (fun p hp=>(hF hp).2)
  have h2:=h F hF
  omega
 refine ⟨nK,?_⟩
 rw [ξ.cZ nK]
 exact h _ nK.coe_toFinset.subset
lemma ej {D:ℕ} (hD:ξ.Doubling D) (nK:(CJ ξ.mult).Finite)
  (s:Set Pt):ξ.mass s≤D:=by
 obtain ⟨R0,t4⟩:=nK.isBounded.subset_closedBall 0
 set R:ℝ:=|R0|+1 with qk
 have hR:0<R:=by positivity
 have vt:∀ p∈CJ ξ.mult,-R<p.1∧p.1<R∧-R<p.2∧p.2<R:=by
  intro p hp
  have h1:=t4 hp
  rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at h1
  have h2:=le_abs_self R0
  have h3:=(le_max_left _ _).trans h1
  have h4:=(le_max_right _ _).trans h1
  rw [abs_le] at h3 h4
  refine ⟨?_,?_,?_,?_⟩<;>linarith
 have r8:=hD.radius (LinearEquiv.refl ℝ Pt) ((5*R,0):Pt) (r:=7*R/2) (by positivity)
 have hin:ξ.mass (al (LinearEquiv.refl ℝ Pt) ((5*R,0):Pt) (7*R/2))=0:=by
  apply fm
  intro p hp
  by_contra mC
  obtain ⟨h1,h2,h3,h4⟩:=vt p mC
  rw [aw] at hp
  simp only [LinearEquiv.refl_symm,LinearEquiv.refl_apply,qf,Prod.fst_sub,Prod.snd_sub,
   sub_zero] at hp
  nlinarith [mul_pos (show 0<R-p.1 by linarith) (show 0<9*R-p.1 by linarith),
   sq_nonneg p.2]
 have hout:ξ.mass s≤
   ξ.mass (al (LinearEquiv.refl ℝ Pt) ((5*R,0):Pt) (2*(7*R/2))):=by
  refine ξ.bo (fun p hp=>?_) (ξ.bH _ (ay _ _ _))
  obtain ⟨h1,h2,h3,h4⟩:=vt p hp.2
  rw [aw]
  simp only [LinearEquiv.refl_symm,LinearEquiv.refl_apply,qf,Prod.fst_sub,Prod.snd_sub,
   sub_zero]
  nlinarith [mul_pos (show 0<R+p.1 by linarith) (show 0<11*R-p.1 by linarith),
   mul_pos (show 0<R-p.2 by linarith) (show 0<R+p.2 by linarith)]
 rw [hin] at r8
 omega
lemma jt {D:ℕ} (hD:ξ.Doubling D) (F:Fi Pt) (hF:(F:Set Pt)⊆j4):
  ∑ p∈F,ξ.mult p≤D:=by
 obtain ⟨R0,t4⟩:=F.finite_toSet.isBounded.subset_closedBall 0
 set R:ℝ:=|R0|+1 with qk
 have hR:0<R:=by positivity
 have hFR:∀ p∈F,-R<p.1∧p.1<R:=by
  intro p hp
  have h1:=t4 hp
  rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at h1
  have h2:=le_abs_self R0
  have h3:=(le_max_left _ _).trans h1
  rw [abs_le] at h3
  constructor<;>linarith
 have hS:=ξ.bH (CI (0:Pt) (2*R+1)) Metric.isBounded_closedBall
 obtain ⟨δ,mI,nB⟩:=aN
  (S:=(fun p:Pt=>|p.2|) ''
    ((CI (0:Pt) (2*R+1)∩CJ ξ.mult)∩{p | p.2≠0}))
  ((hS.subset inter_subset_left).image _)
  (by rintro _ ⟨p,hp,rfl⟩; exact abs_pos.mpr hp.2)
 set ε:ℝ:=min δ 1/3 with nD
 have hε:0<ε:=by positivity
 have Bz:ε≤δ/3:=by have:=min_le_left δ 1; rw [nD]; linarith
 have tC:ε≤1/3:=by have:=min_le_right δ 1; rw [nD]; linarith
 have h2R:(2*R)≠0:=by positivity
 set A:=bC (2*R) ε h2R hε.ne'
 have hin:ξ.mass (al A ((0,3*ε/2):Pt) 1)=0:=by
  apply fm
  intro p hp
  by_contra mC
  rw [aw] at hp
  simp only [A,bc,Prod.fst_sub,Prod.snd_sub,qf,sub_zero,
   one_pow] at hp
  have hu:=gW (by positivity) (by nlinarith [sq_nonneg ((p.2-3*ε/2)/ε)]:
   (p.1/(2*R)) ^ 2≤1)
  have hv:=gW hε (by nlinarith [sq_nonneg (p.1/(2*R))]:
   ((p.2-3*ε/2)/ε) ^ 2≤1)
  have nG:p.2≠0:=by intro h0; rw [h0] at hv; linarith [hv.2]
  have na:p∈(CI (0:Pt) (2*R+1)∩CJ ξ.mult)∩
    {p | p.2≠0}:=by
   refine ⟨⟨?_,mC⟩,nG⟩
   rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
   exact max_le (abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩)
    (abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩)
  have h1:δ< |p.2|:=nB _ ⟨p,na,rfl⟩
  rw [abs_of_pos (by linarith [hv.1])] at h1
  linarith [hv.2]
 have hout:∑ p∈F,ξ.mult p≤ξ.mass (al A ((0,3*ε/2):Pt) 2):=by
  refine ξ.du F (fun p hp=>?_) (ξ.bH _ (ay _ _ _))
  have nG:p.2=0:=hF hp
  obtain ⟨h1,h2⟩:=hFR p hp
  rw [aw]
  simp only [A,bc,Prod.fst_sub,Prod.snd_sub,qf,sub_zero,nG]
  have e1:(0-3*ε/2)/ε=-3/2:=by field_simp; ring
  have e2:(p.1/(2*R)) ^ 2≤1/4:=by
   rw [div_pow,CA (by positivity)]
   nlinarith [mul_pos (show 0<R-p.1 by linarith) (show 0<R+p.1 by linarith)]
  rw [e1]
  nlinarith
 have:=hD A ((0,3*ε/2):Pt)
 rw [hin] at this
 omega
lemma c5 {D:ℕ} (hD:ξ.Doubling D) {p q:Pt} (h:p≠q):
  ((line[ℝ, p, q] : Set Pt) ∩ CJ ξ.mult).Finite ∧
    ξ.mass (line[ℝ,p,q]:Set Pt)≤D:=by
 apply ξ.dX
 intro F hF
 set C:=eU p q h
 have key:=(ξ.map C.symm).jt (hD.map C.symm) (F.image C.symm) (by
  intro y hy
  rw [Finset.coe_image] at hy
  obtain ⟨x,hx,rfl⟩:=hy
  have qy:=(hF hx).1
  rw [← dw p q h] at qy
  obtain ⟨v,hv,rfl⟩:=qy
  simpa [C] using hv)
 rw [Finset.sum_image (fun x _ y _ qB=>C.symm.injective qB)] at key
 simpa using key
lemma dx (A:Pt ≃ₗ[ℝ] Pt) (c:Pt):
  ∃ r>0,r≤1∧al A c r∩CJ ξ.mult⊆{c}:=by
 have hS:=ξ.bH _ (ay A c 1)
 obtain ⟨δ,mI,nB⟩:=aN
  (S:=(fun p=>qf (A.symm (p-c))) '' ((al A c 1∩CJ ξ.mult) \ {c}))
  ((hS.sdiff (t:={c})).image _)
  (by
    rintro _ ⟨p,hp,rfl⟩
    exact lA ((LinearEquiv.map_ne_zero_iff A.symm).mpr (sub_ne_zero.mpr hp.2)))
 have pg:=min_le_left δ 1
 have Aw:=min_le_right δ 1
 have tM:0< min δ 1:=lt_min mI one_pos
 refine ⟨min δ 1/2,by positivity,by linarith,fun p hp=>?_⟩
 by_contra hpc
 have np:p∈al A c 1:=dN A c (by positivity) (by linarith) hp.1
 have h1:=nB _ ⟨p,⟨⟨np,hp.2⟩,hpc⟩,rfl⟩
 have h2:=aw.mp hp.1
 nlinarith
lemma ky (nY : ξ.aY) (A : Pt ≃ₗ[ℝ] Pt) (c : Pt) {T : ℕ}
  (hT:ξ.mult c<T):
  ∃ a>0,ξ.mass (al A c (a/2))<T∧T≤ξ.mass (al A c a):=by
 let f:ℤ→ℕ:=fun k=>ξ.mass (al A c ((2:ℝ) ^ k))
 have tN:∀ j k:ℤ,j≤k→f j≤f k:=fun j k hjk=>
  ξ.dS (dN A c (by positivity) (zpow_le_zpow_right₀ one_le_two hjk))
   (ay _ _ _)
 obtain ⟨r,hr,-,my⟩:=ξ.dx A c
 obtain ⟨n,hn⟩:=exists_pow_lt_of_lt_one hr (show (1/2:ℝ)<1 by norm_num)
 have sH:f (-(n:ℤ))<T:=by
  have e:(2:ℝ) ^ (-(n:ℤ))=(1/2) ^ n:=by
   rw [zpow_neg,zpow_natCast,one_div,inv_pow]
  calc f (-(n : ℤ)) ≤ ξ.mass {c} :=
          ξ.bo (fun p hp=>my ⟨dN A c (by positivity)
          (by rw [e]; exact hn.le) hp.1,hp.2⟩) (Set.toFinite _)
   _=ξ.mult c:=ξ.d0 c
   _<T:=hT
 obtain ⟨F,hF,mz⟩:=nY.exists_subset_card_eq T
 set ρ:ℝ:=1+∑ p∈F,qf (A.symm (p-c)) with pb
 obtain ⟨N,hN⟩:=pow_unbounded_of_one_lt ρ (show (1:ℝ)<2 by norm_num)
 have qU:T≤f N:=by
  calc T=F.card:=mz.symm
   _≤∑ p∈F,ξ.mult p:=ξ.jv F (fun p hp=>hF hp)
   _≤f N:=ξ.du F (fun p hp=>?_) (ξ.bH _ (ay _ _ _))
  rw [aw,zpow_natCast]
  have h1:qf (A.symm (p-c))≤∑ p∈F,qf (A.symm (p-c)):=
   Finset.single_le_sum (fun p _=>kE (A.symm (p-c))) hp
  have h3:(1:ℝ)≤2 ^ N:=one_le_pow₀ (by norm_num)
  nlinarith
 obtain ⟨k,hk,Cf⟩:=Int.exists_least_of_bdd (P:=fun k=>T≤f k)
  ⟨-(n:ℤ),fun z hz=>by
    by_contra mF
    have:=tN z (-(n:ℤ)) (not_le.mp mF).le
    omega⟩ ⟨N,qU⟩
 refine ⟨2 ^ k,by positivity,?_,hk⟩
 have Bt:¬ T≤f (k-1):=fun h=>by have:=Cf _ h; omega
 have e:(2:ℝ) ^ k/2=2 ^ (k-1):=by rw [zpow_sub_one₀ two_ne_zero,div_eq_mul_inv]
 rw [e]
 exact not_le.mp Bt
def bU (D b:ℕ):ℕ→ℕ
 | 0=>b
 | j+1=>D*(1+bU D b j)
lemma Doubling.iX {ξ:ab} {D b:ℕ} (hD:ξ.Doubling D)
  (A:Pt ≃ₗ[ℝ] Pt) (c:Pt) {r:ℝ} (hr:0<r) (hb:ξ.mass (al A c r)≤b) (j:ℕ):
  ξ.mass (al A c (2 ^ j*r))≤bU D b j:=by
 induction j with
 | zero=>simpa [bU] using hb
 | succ j ih=>
  have:=hD.radius A c (r:=2 ^ j*r) (by positivity)
  rw [show 2*(2 ^ j*r)=2 ^ (j+1)*r by ring] at this
  simp only [bU]
  calc _≤D*(1+ξ.mass (al A c (2 ^ j*r))):=this
   _≤D*(1+bU D b j):=by gcongr
end ab
end aW
end
section
open Set Filter Topology
namespace aW
namespace ab
noncomputable def lY {I:Type*} (e:I→Bool×Pt)
  (nK:∀ s,Bornology.IsBounded s→{i | (e i).1=true∧(e i).2∈s}.Finite):
  ab where
 mult q:={i | e i=(true,q)}.ncard
 bH s hs:=by
  refine ((nK s hs).image fun i=>(e i).2).subset ?_
  rintro q ⟨hq,tQ⟩
  obtain ⟨i,hi⟩:=Set.nonempty_of_ncard_ne_zero tQ
  have nr:e i=(true,q):=hi
  exact ⟨i,⟨by rw [nr],by rw [nr]; exact hq⟩,show (e i).2=q by rw [nr]⟩
def box (B:ℕ→ℕ) (N:ℕ):Set (ℕ×ℕ):={i | i.1≤N∧i.2<B i.1}
lemma fe (B:ℕ→ℕ) (N:ℕ):(box B N).Finite:=by
 refine ((Set.finite_Iic N).prod (Set.finite_Iio (∑ j∈CB (N+1),B j))).subset ?_
 rintro i ⟨q2,rV⟩
 refine ⟨q2,?_⟩
 simp only [Set.mem_Iio]
 exact rV.trans_le (Finset.single_le_sum (fun j _=>Nat.zero_le _)
  (Finset.mem_range.mpr (by omega)))
def ct (e:ℕ×ℕ→Bool×Pt) (B:ℕ→ℕ):Prop:=
 ∀ i,(e i).1=true→(i.1:ℝ)≤‖(e i).2‖∧i.2<B i.1
lemma ct.mem_box {e:ℕ×ℕ→Bool×Pt} {B:ℕ→ℕ} (he:ct e B)
  {i:ℕ×ℕ} (hi:(e i).1=true) {R:ℝ} (hR:‖(e i).2‖≤R):i∈box B ⌈R⌉₊:=by
 obtain ⟨h1,h2⟩:=he i hi
 refine ⟨?_,h2⟩
 have:(i.1:ℝ)≤⌈R⌉₊:=h1.trans (hR.trans (Nat.le_ceil R))
 exact_mod_cast this
lemma ct.finite {e:ℕ×ℕ→Bool×Pt} {B:ℕ→ℕ} (he:ct e B)
  {s:Set Pt} (hs:Bornology.IsBounded s):
  {i | (e i).1=true∧(e i).2∈s}.Finite:=by
 obtain ⟨R,hR⟩:=hs.subset_closedBall 0
 exact (fe B ⌈R⌉₊).subset fun i hi=>
  he.mem_box hi.1 (mem_closedBall_zero_iff.mp (hR hi.2))
variable (ξ:ab)
lemma cF {p:Pt} {j:ℕ} (h:⌊‖p‖⌋₊=j):‖p‖<j+1:=by
 rw [← h]; exact Nat.lt_floor_add_one _
noncomputable def jP (j:ℕ):Fi Pt:=
 (Set.Finite.subset (ξ.bH (CI (0:Pt) (j+1)) Metric.isBounded_closedBall)
   (show {p:Pt | ⌊‖p‖⌋₊=j}∩CJ ξ.mult⊆_ from fun _ hp=>
     ⟨mem_closedBall_zero_iff.mpr (cF hp.1).le,hp.2⟩)).toFinset
lemma iL {j:ℕ} {p:Pt}:p∈ξ.jP j↔⌊‖p‖⌋₊=j∧ξ.mult p≠0:=by
 simp [jP]
noncomputable def dr (j:ℕ):Fi (Σ _:Pt,ℕ):=
 (ξ.jP j).sigma fun q=>CB (ξ.mult q)
lemma h8 {j:ℕ} {x:Σ _:Pt,ℕ}:
  x∈ξ.dr j↔(⌊‖x.1‖⌋₊=j∧ξ.mult x.1≠0)∧x.2<ξ.mult x.1:=by
 rw [dr,Finset.mem_sigma,iL,Finset.mem_range]
lemma kl (j:ℕ):
  (ξ.dr j).card≤ξ.mass (CI (0:Pt) (j+1)):=by
 rw [dr,Finset.card_sigma]
 simp only [Finset.card_range]
 refine ξ.du _ (fun p hp=>?_) (ξ.bH _ Metric.isBounded_closedBall)
 rw [Finset.mem_coe,iL] at hp
 exact mem_closedBall_zero_iff.mpr (cF hp.1).le
noncomputable def enum (i:ℕ×ℕ):Bool×Pt:=
 if h:i.2<(ξ.dr i.1).card then
  (true,((ξ.dr i.1).equivFin.symm ⟨i.2,h⟩).1.1)
 else (false,0)
lemma jX {i:ℕ×ℕ} (hi:(ξ.enum i).1=true):
  ⌊‖(ξ.enum i).2‖⌋₊=i.1∧i.2<(ξ.dr i.1).card:=by
 unfold enum at hi ⊢
 split_ifs at hi ⊢ with h
 ·have hm:=ξ.h8.mp ((ξ.dr i.1).equivFin.symm ⟨i.2,h⟩).2
  exact ⟨hm.1.1,h⟩
lemma k5 (i:ℕ×ℕ):‖(ξ.enum i).2‖≤ i.1+1:=by
 by_cases hi:(ξ.enum i).1=true
 ·exact (cF (ξ.jX hi).1).le
 ·have:ξ.enum i=(false,0):=by
   unfold enum at hi ⊢
   split_ifs at hi ⊢
   ·simp at hi
   ·rfl
  rw [this,norm_zero]; positivity
lemma jC {B:ℕ→ℕ}
  (hB:∀ j:ℕ,ξ.mass (CI (0:Pt) (j+1))≤B j):
  ct ξ.enum B:=fun i hi=>by
 obtain ⟨h1,h2⟩:=ξ.jX hi
 refine ⟨?_,h2.trans_le ((ξ.kl _).trans (hB _))⟩
 rw [← h1]
 exact Nat.floor_le (norm_nonneg _)
lemma g6 (q:Pt):ξ.mult q={i | ξ.enum i=(true,q)}.ncard:=by
 set j0:=⌊‖q‖⌋₊
 have BU:∀ c,c<ξ.mult q→(⟨q,c⟩:Σ _:Pt,ℕ)∈ξ.dr j0:=by
  intro c hc
  exact ξ.h8.mpr ⟨⟨rfl,Nat.ne_zero_of_lt hc⟩,hc⟩
 calc ξ.mult q=(↑(CB (ξ.mult q)):Set ℕ).ncard:=by simp
  _ = {i | ξ.enum i = (true, q)}.ncard := by
   apply Set.ncard_congr (fun c hc=>
       (j0,((ξ.dr j0).equivFin ⟨⟨q,c⟩,BU c (by simpa using hc)⟩:ℕ)))
   ·intro c hc
    simp only [Cy,enum]
    rw [dif_pos (Fin.isLt _)]
    simp
   ·intro c c' hc hc' h
    simp only [Prod.mk.injEq,true_and] at h
    have:=(ξ.dr j0).equivFin.injective (Fin.ext h)
    simpa using this
   ·rintro ⟨j,k⟩ hi
    simp only [Cy,enum] at hi
    split_ifs at hi with h
    ·simp only [Prod.mk.injEq,true_and] at hi
     set y:=(ξ.dr j).equivFin.symm ⟨k,h⟩ with hy
     have xV:=y.2
     obtain ⟨⟨q',c'⟩,hy'⟩:=y
     simp only at hi
     subst q'
     replace xV:=ξ.h8.mp xV
     have hj:j0=j:=xV.1.1
     subst hj
     refine ⟨c',by simpa using xV.2,?_⟩
     have hk:((ξ.dr j0).equivFin ⟨⟨q,c'⟩,hy'⟩:ℕ)=k:=by
           rw [hy,Equiv.apply_symm_apply]
     simp only [Prod.mk.injEq,true_and]
     exact hk
    ·simp at hi
noncomputable def integral (ξ:ab) (f:Pt→ℝ):ℝ:=
 ∑ᶠ p,(ξ.mult p:ℝ)*f p
def cd (ξ:ℕ→ab) (η:ab):Prop:=
 ∀ f:Pt→ℝ,Continuous f→HasCompactSupport f→
  Te (fun n=>(ξ n).integral f) AB (𝓝 (η.integral f))
lemma support_mul_subset (ξ:ab) (f:Pt→ℝ):
  CJ (fun p=>(ξ.mult p:ℝ)*f p)⊆
   CJ ξ.mult∩CJ f:=by
 intro p hp
 rw [Function.mem_support] at hp
 exact ⟨fun h=>hp (by simp [h]),fun h=>hp (by simp [h])⟩
lemma eP (ξ:ab) {s:Set Pt}
  (hs:(s∩CJ ξ.mult).Finite):
  (ξ.mass s:ℝ)=∑ p∈hs.toFinset,(ξ.mult p:ℝ):=by
 rw [ξ.cZ hs,Nat.cast_sum]
lemma eR (ξ : ab) {f : Pt → ℝ} {K S : Set Pt}
  (q1:∀ p,0≤f p) (uw:∀ p∈K,1≤f p) (hK:Bornology.IsBounded K)
  (hS:Bornology.IsBounded S) (hfS:CJ f⊆S):
  (ξ.mass K:ℝ)≤ξ.integral f:=by
 classical
 have hU:=ξ.bH (K∪S) (hK.union hS)
 have hKf:=ξ.bH K hK
 have my:CJ (fun p=>(ξ.mult p:ℝ)*f p)⊆↑hU.toFinset:=by
  intro p hp
  have:=support_mul_subset ξ f hp
  rw [Set.Finite.coe_toFinset]
  exact ⟨Or.inr (hfS this.2),this.1⟩
 rw [integral,finsum_eq_sum_of_support_subset _ my,ξ.eP hKf]
 calc ∑ p∈hKf.toFinset,(ξ.mult p:ℝ)≤∑ p∈hKf.toFinset,(ξ.mult p:ℝ)*f p:=by
       refine CL fun p hp=>?_
       rw [Set.Finite.mem_toFinset] at hp
       have:=uw p hp.1
       have h0:(0:ℝ)≤ξ.mult p:=Cw _
       nlinarith
  _≤∑ p∈hU.toFinset,(ξ.mult p:ℝ)*f p:=by
       refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp=>?_) fun p _ _=>
          mul_nonneg (Cw _) (q1 p)
       rw [Set.Finite.mem_toFinset] at hp ⊢
       exact ⟨Or.inl hp.1,hp.2⟩
lemma eX (ξ:ab) {f:Pt→ℝ} {S:Set Pt}
  (uw:∀ p,f p≤1) (hS:Bornology.IsBounded S)
  (hfS:CJ f⊆S):ξ.integral f≤ξ.mass S:=by
 have hSf:=ξ.bH S hS
 have my:CJ (fun p=>(ξ.mult p:ℝ)*f p)⊆↑hSf.toFinset:=by
  intro p hp
  have:=support_mul_subset ξ f hp
  rw [Set.Finite.coe_toFinset]
  exact ⟨hfS this.2,this.1⟩
 rw [integral,finsum_eq_sum_of_support_subset _ my,ξ.eP hSf]
 refine CL fun p _=>?_
 have h0:(0:ℝ)≤ξ.mult p:=Cw _
 nlinarith [uw p]
lemma dL {e:ℕ×ℕ→Bool×Pt} {B:ℕ→ℕ} (ζ:ab)
  (he:∀ q,ζ.mult q={i | e i=(true,q)}.ncard) (hB:ct e B)
  {f:Pt→ℝ} {R:ℝ} (hf:CJ f⊆CI 0 R):
  ζ.integral f=
   ∑ i∈(fe B ⌈R⌉₊).toFinset,if (e i).1=true then f (e i).2 else 0:=by
 classical
 set I:=(fe B ⌈R⌉₊).toFinset with hI
 set J:=I.filter (fun i=>(e i).1=true) with hJ
 rw [← Finset.sum_filter,← hJ,Finset.sum_comp f (fun i=>(e i).2)]
 rw [integral,finsum_eq_sum_of_support_subset _ (s:=J.image (fun i=>(e i).2)) ?_]
 ·refine Finset.sum_congr rfl fun q _=>?_
  by_cases hfq:f q=0
  ·simp [hfq]
  have hqR:‖q‖≤R:=mem_closedBall_zero_iff.mp (hf hfq)
  have mG:{i | e i=(true,q)}.ncard=(J.filter (fun i=>(e i).2=q)).card:=by
   rw [← Set.ncard_coe_finset]
   congr 1
   ext i
   simp only [Cy,Finset.mem_coe,rq,hJ,hI,
    Set.Finite.mem_toFinset]
   constructor
   ·intro h
    have q2:(e i).1=true:=by rw [h]
    have rV:(e i).2=q:=by rw [h]
    exact ⟨⟨hB.mem_box q2 (rV ▸ hqR),q2⟩,rV⟩
   ·rintro ⟨⟨-,h1⟩,h2⟩
    exact Prod.ext h1 h2
  rw [nsmul_eq_mul,he,mG]
 ·intro q hq
  have tQ:=support_mul_subset ζ f hq
  have h1:=tQ.1
  rw [Function.mem_support,he] at h1
  obtain ⟨i,hi⟩:=Set.nonempty_of_ncard_ne_zero h1
  have nr:e i=(true,q):=hi
  have q2:(e i).1=true:=by rw [nr]
  have rV:(e i).2=q:=by rw [nr]
  rw [Finset.coe_image]
  refine ⟨i,?_,rV⟩
  rw [Finset.mem_coe,hJ,rq,hI,Set.Finite.mem_toFinset]
  exact ⟨hB.mem_box q2 (rV ▸ mem_closedBall_zero_iff.mp (hf tQ.2)),q2⟩
noncomputable def g9 (S:Set Pt) (ε:ℝ) (p:Pt):ℝ:=max 0 (1-Metric.infDist p S/ε)
lemma fA (S:Set Pt) (ε:ℝ):Continuous (g9 S ε):=
 continuous_const.max (continuous_const.sub ((Metric.continuous_infDist_pt S).div_const ε))
lemma gj (S:Set Pt) (ε:ℝ) (p:Pt):0≤g9 S ε p:=le_max_left _ _
lemma ju (S:Set Pt) {ε:ℝ} (hε:0<ε) (p:Pt):g9 S ε p≤1:=by
 refine max_le zero_le_one ?_
 have:=div_nonneg (Metric.infDist_nonneg (x:=p) (s:=S)) hε.le
 linarith
lemma jo {S:Set Pt} (ε:ℝ) {p:Pt} (hp:p∈S):g9 S ε p=1:=by
 simp [g9,Metric.infDist_zero_of_mem hp]
lemma bn (S:Set Pt) {ε:ℝ} (hε:0<ε):
  CJ (g9 S ε)⊆{p | Metric.infDist p S≤ε}:=by
 intro p hp
 rw [Function.mem_support] at hp
 by_contra h
 apply hp
 rw [Cy,not_le] at h
 refine le_antisymm (max_le le_rfl ?_) (gj _ _ _)
 rw [sub_nonpos,le_div_iff₀ hε]
 linarith
lemma cv {S:Set Pt} (hS:IsCompact S) (mC:S.Nonempty) (ε:ℝ):
  IsCompact {p | Metric.infDist p S≤ε}:=by
 refine (hS.cthickening (r:=ε)).of_isClosed_subset
  (isClosed_le (Metric.continuous_infDist_pt S) continuous_const) fun p hp=>?_
 obtain ⟨y,hy,pA⟩:=hS.exists_infDist_eq_dist mC p
 exact Metric.mem_cthickening_of_dist_le p y ε S hy (pA ▸ hp)
lemma df {S:Set Pt} (hS:IsCompact S) (mC:S.Nonempty) {ε:ℝ}
  (hε:0<ε):HasCompactSupport (g9 S ε):=
 HasCompactSupport.intro (cv hS mC ε) fun p hp=>by
  by_contra h
  exact hp (bn S hε h)
lemma cd.cr {ξ:ℕ→ab} {η:ab}
  (hv:cd ξ η) {K:Set Pt} (hK:IsCompact K):
  ∀ᶠ n in AB,(ξ n).mass K≤η.mass K:=by
 rcases K.eq_empty_or_nonempty with rfl | mC
 ·exact Eventually.of_forall fun n=>by simp [mass]
 have hS:=η.bH _ (cv hK mC 1).isBounded
 obtain ⟨δ,mI,nB⟩:=aN
  (S:=(fun p=>Metric.infDist p K) '' (({p | Metric.infDist p K≤1}∩
    CJ η.mult) \ K))
  ((hS.sdiff (t:=K)).image _)
  (by
    rintro _ ⟨p,hp,rfl⟩
    exact (hK.isClosed.notMem_iff_infDist_pos mC).mp hp.2)
 set ε:=min δ 1 with nD
 have hε:0<ε:=lt_min mI one_pos
 have hT:Bornology.IsBounded {p | Metric.infDist p K≤ε}:=
  (cv hK mC ε).isBounded
 have hηT:η.mass {p | Metric.infDist p K≤ε}≤η.mass K:=by
  refine η.bo (fun p hp=>?_) (η.bH K hK.isBounded)
  by_contra hpK
  have h1:Metric.infDist p K≤1:=hp.1.trans (min_le_right _ _)
  have:=nB _ ⟨p,⟨⟨h1,hp.2⟩,hpK⟩,rfl⟩
  have h2:Metric.infDist p K≤ε:=hp.1
  linarith [min_le_left δ 1]
 have mw:=hv _ (fA K ε) (df hK mC hε)
 have hup:η.integral (g9 K ε)≤η.mass K:=
  (η.eX (ju K hε) hT
    (bn K hε)).trans (by exact_mod_cast hηT)
 filter_upwards [mw.eventually (gt_mem_nhds (show η.integral (g9 K ε)<
  η.integral (g9 K ε)+1/2 by linarith))] with n hn
 have nA:((ξ n).mass K:ℝ)≤(ξ n).integral (g9 K ε):=
  (ξ n).eR (gj K ε) (fun p hp=>(jo ε hp).ge)
    hK.isBounded hT (bn K hε)
 have:((ξ n).mass K:ℝ)<η.mass K+1:=by linarith
 exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
lemma cd.iD {ξ:ℕ→ab} {η:ab}
  (hv:cd ξ η) {G:Set Pt} (hG:IsOpen G) (xF:Bornology.IsBounded G):
  ∀ᶠ n in AB,η.mass G≤(ξ n).mass G:=by
 have hF:=η.bH G xF
 set F:=G∩CJ η.mult with Ah
 rcases F.eq_empty_or_nonempty with hF0 | mC
 ·refine Eventually.of_forall fun n=>?_
  rw [show η.mass G=0 from η.fm fun p hp=>by
   by_contra h; exact (hF0 ▸ (⟨hp,h⟩:p∈F):p∈(∅:Set Pt))]
  exact Nat.zero_le _
 obtain ⟨R,hR⟩:=xF.subset_closedBall 0
 have r6:(Gᶜ).Nonempty:=by
  refine ⟨((|R|+1:ℝ),(0:ℝ)),fun h=>?_⟩
  have:=mem_closedBall_zero_iff.mp (hR h)
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_zero,
   abs_of_pos (by positivity:(0:ℝ)< |R|+1)] at this
  have:=(le_max_left _ _).trans this
  linarith [le_abs_self R]
 obtain ⟨δ,mI,nB⟩:=aN (S:=(fun q=>Metric.infDist q Gᶜ) '' F)
  (hF.image _)
  (by
    rintro _ ⟨q,hq,rfl⟩
    exact (hG.isClosed_compl.notMem_iff_infDist_pos r6).mp (by simpa using hq.1))
 set ε:=δ/2 with nD
 have hε:0<ε:=by positivity
 have yq:IsCompact F:=hF.isCompact
 have vH:{p | Metric.infDist p F≤ε}⊆G:=by
  intro p hp
  obtain ⟨q,hq,pA⟩:=yq.exists_infDist_eq_dist mC p
  by_contra zw
  have h1:=nB _ ⟨q,hq,rfl⟩
  have h2:Metric.infDist q Gᶜ≤dist q p:=Metric.infDist_le_dist_of_mem zw
  have h3:dist p q≤ε:=pA ▸ hp
  rw [dist_comm] at h3
  linarith
 have mw:=hv _ (fA F ε) (df yq mC hε)
 have nA:(η.mass G:ℝ)≤η.integral (g9 F ε):=by
  have h1:η.mass G≤η.mass F:=
   η.bo (fun p hp=>hp) (hF.subset inter_subset_left)
  exact (by exact_mod_cast h1:(η.mass G:ℝ)≤η.mass F).trans
   (η.eR (gj F ε) (fun p hp=>(jo ε hp).ge)
     (hF.isBounded) xF ((bn F hε).trans vH))
 filter_upwards [mw.eventually (lt_mem_nhds (show η.integral (g9 F ε)-1/2<
  η.integral (g9 F ε) by linarith))] with n hn
 have hup:(ξ n).integral (g9 F ε)≤(ξ n).mass G:=
  (ξ n).eX (ju F hε) xF
    ((bn F hε).trans vH)
 have:(η.mass G:ℝ)<(ξ n).mass G+1:=by linarith
 exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
def a8 (ξ:ℕ→ab) (D:ℕ):Prop:=
 ∀ (A:Pt ≃ₗ[ℝ] Pt) (c:Pt),∀ᶠ n in AB,
  (ξ n).mass (al A c 2)≤D*(1+(ξ n).mass (al A c 1))
lemma a8.of_forall {ξ:ℕ→ab} {D:ℕ}
  (hD:∀ n,(ξ n).Doubling D):a8 ξ D:=fun A c=>
 Eventually.of_forall fun n=>hD n A c
end ab
open ab
lemma dm (ξ:ℕ→ab)
  (vt:∀ K:Set Pt,IsCompact K→∃ B:ℕ,∀ n,(ξ n).mass K≤B):
  ∃ (φ:ℕ→ℕ) (η:ab),StrictMono φ∧cd (fun n=>ξ (φ n)) η:=by
 choose B hB using fun j:ℕ=>vt (CI (0:Pt) (j+1)) (isCompact_closedBall _ _)
 set E:ℕ→(ℕ×ℕ→Bool×Pt):=fun n=>(ξ n).enum with vP
 set S:Set (ℕ×ℕ→Bool×Pt):=
  Set.pi univ (fun i=>univ ×ˢ CI (0:Pt) (i.1+1)) with hSdef
 have hS:IsCompact S:=
  isCompact_univ_pi fun i=>isCompact_univ.prod (isCompact_closedBall _ _)
 have hES:∀ n,E n∈S:=fun n i _=>
  ⟨trivial,mem_closedBall_zero_iff.mpr ((ξ n).k5 i)⟩
 obtain ⟨e,-,φ,mU,mw⟩:=hS.tendsto_subseq hES
 have pD:∀ i,Te (fun n=>E (φ n) i) AB (𝓝 (e i)):=fun i=>
  tendsto_pi_nhds.mp mw i
 have ss:∀ i,∀ᶠ n in AB,(E (φ n) i).1=(e i).1:=fun i=>by
  have h:=(continuous_fst.tendsto _).comp (pD i)
  rw [nhds_discrete Bool] at h
  exact tendsto_pure.mp h
 have hpt:∀ i,Te (fun n=>(E (φ n) i).2) AB (𝓝 (e i).2):=fun i=>
  (continuous_snd.tendsto _).comp (pD i)
 have hEB:∀ n,ct (E n) B:=fun n=>(ξ n).jC fun j=>hB j n
 have heB:ct e B:=by
  intro i hi
  have ob:∀ᶠ n in AB,(E (φ n) i).1=true:=(ss i).mono fun n hn=>hn.trans hi
  obtain ⟨n,hn⟩:=ob.exists
  refine ⟨?_,(hEB (φ n) i hn).2⟩
  exact (isClosed_le continuous_const continuous_norm).mem_of_tendsto (hpt i)
   (ob.mono fun n hn=>(hEB (φ n) i hn).1)
 let η:=lY e fun s hs=>heB.finite hs
 refine ⟨φ,η,mU,fun f hf hfc=>?_⟩
 obtain ⟨R,hR⟩:=hfc.isCompact.isBounded.subset_closedBall 0
 have hfR:CJ f⊆CI 0 R:=(subset_tsupport f).trans hR
 have hη:=dL η (fun q=>rfl) heB hfR
 have pw:∀ n,(ξ (φ n)).integral f=∑ i∈(fe B ⌈R⌉₊).toFinset,
   if (E (φ n) i).1=true then f (E (φ n) i).2 else 0:=fun n=>
  dL (ξ (φ n)) (ξ (φ n)).g6 (hEB (φ n)) hfR
 simp only [pw,hη]
 refine tendsto_finsetSum _ fun i _=>?_
 by_cases hi:(e i).1=true
 ·simp only [hi,ite_true]
  refine ((hf.tendsto _).comp (hpt i)).congr' ?_
  filter_upwards [ss i] with n hn
  simp [hn.trans hi]
 ·simp only [hi]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ss i] with n hn
  simp [hn,hi]
lemma dG {ξ:ℕ→ab} {η:ab} {D:ℝ}
  (hv:cd ξ η)
  (hD:∀ (A:Pt ≃ₗ[ℝ] Pt) (c:Pt),∀ᶠ n in AB,
    ((ξ n).mass (al A c 2):ℝ)≤D*(1+(ξ n).mass (al A c 1)))
  (A:Pt ≃ₗ[ℝ] Pt) (c:Pt):
  (η.mass (al A c 2):ℝ)≤D*(1+η.mass (al A c 1)):=by
 have hS:=η.bH _ (ay A c 2)
 obtain ⟨δ,mI,nB⟩:=aN
  (S:=(fun p=>qf (A.symm (p-c))-1) ''
    ((al A c 2∩CJ η.mult) \ al A c 1))
  ((hS.sdiff (t:=al A c 1)).image _)
  (by
    rintro _ ⟨p,hp,rfl⟩
    have:=hp.2
    rw [aw] at this
    simp only [one_pow,not_le] at this
    linarith)
 set ε:ℝ:=min (δ/3) 1 with nD
 have hε:0<ε:=by positivity
 have tC:ε≤1:=min_le_right _ _
 have Bz:ε≤δ/3:=min_le_left _ _
 have yT:η.mass (al A c (1+ε))≤η.mass (al A c 1):=by
  refine η.bo (fun p hp=>?_) (η.bH _ (ay A c 1))
  by_contra np
  have nG:p∈al A c 2:=dN A c (by positivity) (by linarith) hp.1
  have h1:=nB _ ⟨p,⟨⟨nG,hp.2⟩,np⟩,rfl⟩
  have h2:=aw.mp hp.1
  nlinarith
 have w7:(0:ℝ)<1+ε:=by positivity
 have r8:∀ᶠ n in AB,((ξ n).mass (al A c (2*(1+ε))):ℝ)≤
   D*(1+(ξ n).mass (al A c (1+ε))):=by
  have:=hD ((LinearEquiv.smulOfNeZero ℝ Pt (1+ε) w7.ne').trans A) c
  simpa only [dt A c w7,mul_one,mul_comm (1+ε) 2] using this
 have xF:Bornology.IsBounded (c7 A c (2*(1+ε))):=
  (ay A c (2*(1+ε))).subset (dZ _ _ _)
 obtain ⟨n,⟨pX,ph⟩,y4⟩:=((hv.cr (bJ A c (1+ε))).and
  (hv.iD (iw A c (2*(1+ε))) xF) |>.and r8).exists
 have hD0:0≤D:=by
  by_contra w3
  have h1:(0:ℝ)≤(ξ n).mass (al A c (2*(1+ε))):=Cw _
  have h2:(0:ℝ)<1+(ξ n).mass (al A c (1+ε)):=by positivity
  nlinarith [not_le.mp w3]
 have h2E:η.mass (al A c 2)≤(ξ n).mass (al A c (2*(1+ε))):=
  calc η.mass (al A c 2)≤η.mass (c7 A c (2*(1+ε))):=
        η.dS (d7 A c (by norm_num) (by linarith)) xF
   _≤(ξ n).mass (c7 A c (2*(1+ε))):=ph
   _ ≤ (ξ n).mass (al A c (2 * (1 + ε))) :=
        (ξ n).dS (dZ _ _ _) (ay _ _ _)
 have hn1':((ξ n).mass (al A c (1+ε)):ℝ)≤η.mass (al A c (1+ε)):=by
  exact_mod_cast pX
 have hmass':(η.mass (al A c (1+ε)):ℝ)≤η.mass (al A c 1):=by
  exact_mod_cast yT
 calc (η.mass (al A c 2) : ℝ) ≤ (ξ n).mass (al A c (2 * (1 + ε))) := by
       exact_mod_cast h2E
  _≤D*(1+(ξ n).mass (al A c (1+ε))):=y4
  _≤D*(1+η.mass (al A c (1+ε))):=by gcongr
  _≤D*(1+η.mass (al A c 1)):=by gcongr
lemma c8 {ξ:ℕ→ab} {η:ab} {D:ℕ}
  (hv:cd ξ η) (hD:a8 ξ D):η.Doubling D:=by
 intro A c
 have h:=dG (D:=D) hv
  (fun A c=>(hD A c).mono fun n hn=>by exact_mod_cast hn) A c
 exact_mod_cast h
end aW
end
section
open MeasureTheory Set Filter Topology
namespace aW
namespace fP
noncomputable def sig (θ:ℝ) (u:Pt):ℝ:=-(Real.cos θ*u.1+Real.sin θ*u.2)
noncomputable def tau (θ:ℝ) (u:Pt):ℝ:=-(Real.sin θ*u.1)+Real.cos θ*u.2
def cone (θ:ℝ):Set Pt:={u | |tau θ u|≤(sig θ u+3)/5}
def dJ (θ:ℝ):Set Pt:={u | u∈cone θ∧sig θ u< -1/2}
lemma eh (θ:ℝ) (u:Pt):sig θ u ^ 2+tau θ u ^ 2=qf u:=by
 simp only [sig,tau,qf]
 linear_combination (u.1 ^ 2+u.2 ^ 2)*Real.sin_sq_add_cos_sq θ
lemma mi (θ:ℝ) (u v:Pt):sig θ (u+v)=sig θ u+sig θ v:=by
 simp only [sig,Prod.fst_add,Prod.snd_add]; ring
lemma mg (θ:ℝ) (u v:Pt):tau θ (u+v)=tau θ u+tau θ v:=by
 simp only [tau,Prod.fst_add,Prod.snd_add]; ring
lemma kk (θ a:ℝ) (u:Pt):sig θ (a•u)=a*sig θ u:=by
 simp only [sig,Prod.smul_fst,Prod.smul_snd,CF]; ring
lemma j6 (θ a:ℝ) (u:Pt):tau θ (a•u)=a*tau θ u:=by
 simp only [tau,Prod.smul_fst,Prod.smul_snd,CF]; ring
lemma mf (θ:ℝ) (u v:Pt):sig θ (u-v)=sig θ u-sig θ v:=by
 simp only [sig,Prod.fst_sub,Prod.snd_sub]; ring
lemma mh (θ:ℝ) (u v:Pt):tau θ (u-v)=tau θ u-tau θ v:=by
 simp only [tau,Prod.fst_sub,Prod.snd_sub]; ring
noncomputable def ly (θ:ℝ):Pt →ₗ[ℝ] ℝ:=
 -(Real.cos θ•LinearMap.fst ℝ ℝ ℝ+Real.sin θ•LinearMap.snd ℝ ℝ ℝ)
lemma kW (θ:ℝ) (u:Pt):ly θ u=sig θ u:=by
 simp [ly,sig]
lemma lf (θ:ℝ):Convex ℝ (cone θ):=by
 intro x hx y hy a b ha hb hab
 simp only [cone,Cy] at hx hy ⊢
 rw [mi,mg,kk,kk,j6,j6]
 rw [abs_le] at hx hy ⊢
 obtain ⟨tU,s7⟩:=hx
 obtain ⟨AT,z5⟩:=hy
 constructor
 ·nlinarith [AE tU ha,AE AT hb]
 ·nlinarith [AE s7 ha,AE z5 hb]
lemma eO {θ:ℝ} {u:Pt} (hu:u∈cone θ):-3≤ sig θ u:=by
 have:=(Cz (tau θ u)).trans hu
 linarith
lemma fH {θ:ℝ} {u:Pt} (hu:u∈cone θ) (hs:|sig θ u|≤1/2):
  qf u≤1:=by
 rw [← eh θ u]
 have h1:=abs_le.mp hs
 have h2:=abs_le.mp (show |tau θ u|≤(sig θ u+3)/5 from hu)
 nlinarith
lemma gx {θ:ℝ} {u:Pt} (hu:u∈dJ θ):qf u≤4 ^ 2:=by
 rw [← eh θ u]
 have h0:=eO hu.1
 have h1:=hu.2
 have h2:=abs_le.mp (show |tau θ u|≤(sig θ u+3)/5 from hu.1)
 nlinarith
noncomputable def jD:Fi ℤ:=Finset.Icc (-16) 16
noncomputable def lH (j:ℤ):ℝ:=j*Real.pi/16
lemma kz {u:Pt} (h1:1<qf u) (h2:qf u≤2 ^ 2):
  ∃ j∈jD,u∈dJ (lH j):=by
 set z:ℂ:=⟨u.1,u.2⟩ with hz
 have pH:z≠0:=by
  intro h
  have e1:u.1=0:=by simpa [hz] using congrArg Complex.re h
  have e2:u.2=0:=by simpa [hz] using congrArg Complex.im h
  simp [qf,e1,e2] at h1
  linarith
 have hnorm:‖z‖ ^ 2=qf u:=by
  rw [Complex.sq_norm,Complex.normSq_apply]; simp [hz,qf]; ring
 have uL:0≤‖z‖:=norm_nonneg _
 have pX:1<‖z‖:=by nlinarith
 have ph:‖z‖≤2:=by nlinarith
 set α:=Complex.arg z with nV
 have AO:u.1=‖z‖*Real.cos α:=by
  rw [nV,Complex.cos_arg pH]; field_simp; rfl
 have BO:u.2=‖z‖*Real.sin α:=by
  rw [nV,Complex.sin_arg]; field_simp; rfl
 set j:ℤ:=round (α*16/Real.pi) with hj
 have hpi:=Real.pi_pos
 have x8:=abs_sub_round (α*16/Real.pi)
 rw [← hj] at x8
 have Be:=Complex.neg_pi_lt_arg z
 have Bc:=Complex.arg_le_pi z
 rw [← nV] at Be Bc
 have hx:|α-lH j|≤Real.pi/32:=by
  have e:α-lH j=(Real.pi/16)*(α*16/Real.pi-j):=by
   simp only [lH]; field_simp
  rw [e,abs_mul,abs_of_pos (by positivity)]
  calc Real.pi/16*|α*16/Real.pi-j|≤Real.pi/16*(1/2):=by gcongr
   _=Real.pi/32:=by ring
 refine ⟨j,?_,?_⟩
 ·have hb:|(j:ℝ)|≤33/2:=by
   have hy:|α*16/Real.pi|≤16:=by
    rw [abs_le]; constructor
    ·rw [le_div_iff₀ hpi]; linarith
    ·rw [CA hpi]; linarith
   have:=abs_sub_abs_le_abs_sub (j:ℝ) (α*16/Real.pi)
   rw [abs_sub_comm] at this
   linarith
  have hj1:j≤16:=by
   have:(j:ℝ)<17:=by linarith [(abs_le.mp hb).2]
   have:j<17:=by exact_mod_cast this
   omega
  have hj2:-16≤j:=by
   have:(-17:ℝ)<j:=by linarith [(abs_le.mp hb).1]
   have:(-17:ℤ)<j:=by exact_mod_cast this
   omega
  simp only [jD,Finset.mem_Icc]
  exact ⟨hj2,hj1⟩
 ·set x:=α-lH j with vB
  have zX:sig (lH j) u=-(‖z‖*Real.cos x):=by
   rw [vB,Real.cos_sub,sig,AO,BO]; ring
  have htau:tau (lH j) u=‖z‖*Real.sin x:=by
   rw [vB,Real.sin_sub,tau,AO,BO]; ring
  have hpi':Real.pi<3.15:=Real.pi_lt_d2
  have hxs:|x|≤1/10:=by linarith
  have s7:x ^ 2≤1/100:=by
   have:=sq_abs x
   nlinarith [Cz x]
  have hc:=Real.one_sub_sq_div_two_le_cos (x:=x)
  have tI:=Real.cos_le_one x
  have hs:=(Real.abs_sin_le_abs (x:=x)).trans hxs
  refine ⟨?_,?_⟩
  ·simp only [cone,Cy]
   rw [zX,htau,abs_mul,abs_of_nonneg uL]
   nlinarith [Cz (Real.sin x)]
  ·rw [zX]
   nlinarith
noncomputable def jB (L:Pt ≃ₗ[ℝ] Pt) (c p:Pt) (r:ℝ):Pt →ᵃ[ℝ] Pt where
 toFun z:=L.symm (r⁻¹•(z-p)-c)
 linear:=L.symm.toLinearMap ∘ₗ (r⁻¹•LinearMap.id)
 map_vadd' z v:=by
  simp only [vadd_eq_add,LinearMap.coe_comp,LinearEquiv.coe_coe,Function.comp_apply,
   LinearMap.smul_apply,LinearMap.id_coe,id_eq]
  rw [← map_add]
  congr 1
  rw [add_sub_assoc,smul_sub,smul_add,smul_sub]
  abel
lemma gZ (L:Pt ≃ₗ[ℝ] Pt) (c p:Pt) (r:ℝ) (z:Pt):
  jB L c p r z=L.symm (r⁻¹•(z-p)-c):=rfl
open scoped Classical
def iu (k M A : ℕ) : Prop :=
 ∀ P:Fi Pt,dU k M P→∀ s:Pt →ᵃ[ℝ] ℝ,
   (∀ p∈P,-3≤ s p)→
   (P.filter (fun p=>s p< -1/2)).card≤(P.filter (fun p=>1/2<s p)).card→
   (P.filter (fun p=>s p< -1/2)).card≤
        A*(1+(P.filter (fun p=>|s p|≤1/2)).card)
lemma lD {k M A:ℕ} (hA:iu k M A) {P:Fi Pt} (hP:dU k M P)
  (f:Pt →ᵃ[ℝ] Pt) (θ:ℝ)
  (nq:(P.filter (fun z=>f z∈dJ θ)).card≤
    (P.filter (fun z=>f z∈cone θ∧1/2<sig θ (f z))).card):
  (P.filter (fun z=>f z∈dJ θ)).card≤
    A*(1+(P.filter (fun z=>qf (f z)≤1 ^ 2)).card):=by
 set W:=P.filter (fun z=>z∈f ⁻¹' cone θ) with nm
 have hW:dU k M W:=
  hP.b9 ((aQ P).br ((lf θ).affine_preimage f))
 set s:Pt →ᵃ[ℝ] ℝ:=(ly θ).toAffineMap.comp f with q7
 have hs:∀ z,s z=sig θ (f z):=fun z=>kW θ (f z)
 have e1:W.filter (fun z=>s z< -1/2)=P.filter (fun z=>f z∈dJ θ):=by
  ext z
  simp only [nm,rq,hs,mem_preimage]
  simp only [dJ,Cy]
  tauto
 have e2:W.filter (fun z=>1/2<s z)=
   P.filter (fun z=>f z∈cone θ∧1/2<sig θ (f z)):=by
  ext z
  simp only [nm,rq,hs,mem_preimage]
  tauto
 have e3:(W.filter (fun z=>|s z|≤1/2)).card≤
   (P.filter (fun z=>qf (f z)≤1 ^ 2)).card:=by
  refine AP fun z hz=>?_
  simp only [nm,rq,hs,mem_preimage] at hz ⊢
  exact ⟨hz.1.1,by rw [one_pow]; exact fH hz.1.2 hz.2⟩
 have key:=hA W hW s (fun z hz=>by
   rw [hs]; exact eO (rq.mp hz).2) (by rw [e1,e2]; exact nq)
 rw [e1] at key
 exact key.trans (by gcongr)
lemma j7 {k M A:ℕ} (hA:iu k M A) {P:Fi Pt} (hP:dU k M P)
  (f:Pt →ᵃ[ℝ] Pt)
  (nq:∀ j∈jD,(P.filter (fun z=>f z∈dJ (lH j))).card≤
    (P.filter (fun z=>f z∈cone (lH j)∧1/2<sig (lH j) (f z))).card):
  (P.filter (fun z=>qf (f z)≤2 ^ 2)).card≤
    (1+jD.card*A)*(1+(P.filter (fun z=>qf (f z)≤1 ^ 2)).card):=by
 set N:=(P.filter (fun z=>qf (f z)≤1 ^ 2)).card with hN
 have my:P.filter (fun z=>qf (f z)≤2 ^ 2)⊆P.filter (fun z=>qf (f z)≤1 ^ 2)∪
   jD.biUnion (fun j=>P.filter (fun z=>f z∈dJ (lH j))):=by
  intro z hz
  rw [rq] at hz
  rw [Finset.mem_union]
  by_cases h1:qf (f z)≤1 ^ 2
  ·exact Or.inl (rq.mpr ⟨hz.1,h1⟩)
  ·right
   obtain ⟨j,hj,hjs⟩:=kz (by rw [one_pow] at h1; linarith) hz.2
   exact Finset.mem_biUnion.mpr ⟨j,hj,rq.mpr ⟨hz.1,hjs⟩⟩
 calc (P.filter (fun z => qf (f z) ≤ 2 ^ 2)).card≤N+(jD.biUnion (fun j=>P.filter (fun z=>f z∈dJ (lH j)))).card:=
       (AP my).trans (CO _ _)
  _≤N+∑ j∈jD,(P.filter (fun z=>f z∈dJ (lH j))).card:=by
       gcongr; exact Finset.card_biUnion_le
  _≤N+∑ j∈jD,A*(1+N):=by
       gcongr with j hj
       exact lD hA hP f (lH j) (nq j hj)
  _ ≤ (1 + jD.card * A) * (1 + N) := by
       rw [Finset.sum_const,CF]
       nlinarith
noncomputable def ofFinset (Q:Fi Pt):ab where
 mult w:=if w∈Q then 1 else 0
 bH s _:=Q.finite_toSet.subset fun w hw=>by
  by_contra h
  have h':w∉Q:=fun hq=>h hq
  exact hw.2 (by simp [h'])
lemma ko (Q:Fi Pt) (s:Set Pt):
  (ofFinset Q).mass s=(Q.filter (·∈s)).card:=by
 unfold ab.mass
 rw [finsum_mem_eq_sum_of_inter_support_eq _ (t:=Q.filter (·∈s)),Finset.card_eq_sum_ones]
 ·refine Finset.sum_congr rfl fun w hw=>?_
  simp [ofFinset,(rq.mp hw).1]
 ·ext w
  simp only [ofFinset,mem_inter_iff,Function.mem_support,ne_eq,ite_eq_right_iff,
   Classical.not_imp,Finset.coe_filter,Cy]
  tauto
noncomputable def lV (Q:Fi Pt) (p:Pt) (r:ℝ):ab:=
 ofFinset (Q.image (fun z=>r⁻¹•(z-p)))
lemma kD (Q:Fi Pt) (p:Pt) {r:ℝ} (hr:r≠0) (s:Set Pt):
  (lV Q p r).mass s=(Q.filter (fun z=>r⁻¹•(z-p)∈s)).card:=by
 rw [lV,ko,Finset.filter_image,Finset.card_image_of_injective]
 intro a b h
 have:=smul_right_injective Pt (inv_ne_zero hr) h
 simpa using this
lemma dh (Q:Fi Pt) (p:Pt) {r:ℝ} (hr:r≠0) (L:Pt ≃ₗ[ℝ] Pt)
  (c:Pt) (ρ:ℝ):
  (lV Q p r).mass (al L c ρ)=(Q.filter (fun z=>qf (jB L c p r z)≤ρ ^ 2)).card:=by
 rw [kD Q p hr]
 congr 1
 refine Finset.filter_congr fun z _=>?_
 rw [aw,gZ]
lemma iq {r:ℝ} (hr:0<r) (v:Pt) (ρ:ℝ):
  qf (r⁻¹•v)≤ρ ^ 2↔qf v≤(r*ρ) ^ 2:=by
 rw [kR,inv_pow,inv_mul_le_iff₀ (by positivity),mul_pow]
lemma fN (Q:Fi Pt) (p:Pt) {r:ℝ} (hr:0<r) (ρ:ℝ):
  (lV Q p r).mass (disk ρ)=(Q.filter (fun z=>qf (z-p)≤(r*ρ) ^ 2)).card:=by
 rw [disk,dh Q p hr.ne']
 congr 1
 refine Finset.filter_congr fun z _=>?_
 rw [gZ,LinearEquiv.refl_symm,LinearEquiv.refl_apply,sub_zero,
  iq hr]
lemma k3 (Q:Fi Pt) (p:Pt) {r:ℝ} (hr:r≠0) (s:Set Pt):
  (lV Q p r).mass s≤Q.card:=by
 rw [kD Q p hr]
 exact Finset.card_filter_le _ _
lemma fS (Q:Fi Pt) (p:Pt) {T:ℕ} (hT:2≤T) (hQ:T≤Q.card):
  ∃ r>0,(Q.filter (fun z=>qf (z-p)≤(r/2) ^ 2)).card<T∧
   T≤(Q.filter (fun z=>qf (z-p)≤r ^ 2)).card∧
   ∀ ε>0,T≤(Q.filter (fun z=>qf (z-p)≤ε ^ 2)).card→ r≤ε:=by
 have m7:Q.Nonempty:=Finset.card_pos.mp (by omega)
 set V:=(Q.image (fun z=>qf (z-p))).filter
  (fun v=>T≤(Q.filter (fun z=>qf (z-p)≤v)).card) with hV
 have zj:V.Nonempty:=by
  set vm:=(Q.image (fun z=>qf (z-p))).max' (m7.image _)
  refine ⟨vm,rq.mpr ⟨Finset.max'_mem _ _,?_⟩⟩
  rw [Finset.filter_true_of_mem fun z hz=>
   Finset.le_max' _ _ (Finset.mem_image_of_mem (fun z=>qf (z-p)) hz)]
  exact hQ
 set nc:=V.min' zj
 have z6:∀ v,T≤(Q.filter (fun z=>qf (z-p)≤v)).card→nc≤v:=by
  intro v hv
  set F:=Q.filter (fun z=>qf (z-p)≤v) with hF
  have zu:F.Nonempty:=Finset.card_pos.mp (by omega)
  set v':=(F.image (fun z=>qf (z-p))).max' (zu.image _)
  obtain ⟨AA,ve,tv⟩:=CD.mp (Finset.max'_mem (F.image (fun z=>qf (z-p)))
   (zu.image _))
  have hv'v:v'≤v:=by
   calc v'=qf (AA-p):=tv.symm
    _≤v:=(rq.mp ve).2
  have A7:F.card≤(Q.filter (fun z=>qf (z-p)≤v')).card:=by
   refine AP fun z hz=>rq.mpr
    ⟨(rq.mp hz).1,
      Finset.le_max' _ _ (Finset.mem_image_of_mem (fun z=>qf (z-p)) hz)⟩
  have hv'V:v'∈V:=by
   refine rq.mpr ⟨?_,by omega⟩
   exact CD.mpr ⟨AA,(rq.mp ve).1,tv⟩
  exact (Finset.min'_le V v' hv'V).trans hv'v
 have wY:nc∈V:=Finset.min'_mem V zj
 have hTv₀:T≤(Q.filter (fun z=>qf (z-p)≤nc)).card:=(rq.mp wY).2
 have oB:0<nc:=by
  by_contra w3
  push Not at w3
  have:(Q.filter (fun z=>qf (z-p)≤nc)).card≤1:=by
   calc (Q.filter (fun z => qf (z - p) ≤ nc)).card ≤ ({p} : Fi Pt).card := by
         refine AP fun z hz=>?_
         have h:=(rq.mp hz).2
         have:z-p=0:=by
           by_contra mC
           have:=lA mC
           linarith
         simp [sub_eq_zero.mp this]
    _=1:=Finset.card_singleton p
  omega
 refine ⟨Real.sqrt nc,Real.sqrt_pos.mpr oB,?_,?_,?_⟩
 ·have e:(Real.sqrt nc/2) ^ 2=nc/4:=by
   rw [div_pow,Real.sq_sqrt oB.le]; ring
  rw [e]
  by_contra h
  push Not at h
  have:=z6 _ h
  linarith
 ·rwa [Real.sq_sqrt oB.le]
 ·intro ε hε h
  calc Real.sqrt nc≤Real.sqrt (ε ^ 2):=Real.sqrt_le_sqrt (z6 _ h)
   _=ε:=Real.sqrt_sq hε.le
lemma jj {z p:Pt} {ε:ℝ} (h:dist z p<ε/2):qf (z-p)≤ε ^ 2:=by
 rw [dist_eq_norm] at h
 have h1:|(z-p).1|<ε/2:=by
  have:=norm_fst_le (z-p); rw [Real.norm_eq_abs] at this; linarith
 have h2:|(z-p).2|<ε/2:=by
  have:=norm_snd_le (z-p); rw [Real.norm_eq_abs] at this; linarith
 have h0:0≤‖z-p‖:=norm_nonneg _
 unfold qf
 have e1:=sq_abs (z-p).1
 have e2:=sq_abs (z-p).2
 nlinarith [Cz (z-p).1,Cz (z-p).2]
lemma fQ {P:ℕ→Fi Pt} {hP:∀ n,(P n).Nonempty}
  {μ:Pr Pt}
  (mw:Te (fun n=>ag id (P n) (hP n)) AB (𝓝 μ))
  (mz:Te (fun n=>(P n).card) AB AB) {p:Pt}
  (hp:ar (μ:Me Pt) p) (T:ℕ) {ε:ℝ} (hε:0<ε):
  ∀ᶠ n in AB,T≤((P n).filter (fun z=>qf (z-p)≤ε ^ 2)).card:=by
 set m:=((μ:Me Pt) (AC p (ε/2))).toReal with hm
 have tM:0< m:=ENNReal.toReal_pos (hp _ (by positivity)).ne' (Co _ _)
 have h1:=ah (f:=fun _=>id) mw Metric.isOpen_ball
  (show m/2< m by linarith)
 have h2:=mz.eventually_ge_atTop ⌈2*T/m⌉₊
 filter_upwards [h1,h2] with n pX ph
 have h3:(2*T/m:ℝ)≤(P n).card:=(Nat.le_ceil _).trans (by exact_mod_cast ph)
 have h4:(T:ℝ)≤ m/2*(P n).card:=by
  rw [CA tM] at h3; linarith
 have h5:af id (P n) (AC p (ε/2))≤
   ((P n).filter (fun z=>qf (z-p)≤ε ^ 2)).card:=
  AP fun z hz=>by
   rw [rq] at hz ⊢
   exact ⟨hz.1,jj (Metric.mem_ball.mp hz.2)⟩
 have:(T:ℝ)<af id (P n) (AC p (ε/2)):=by
  have:=pX; linarith
 exact_mod_cast (show (T:ℝ)≤((P n).filter (fun z=>qf (z-p)≤ε ^ 2)).card by
  exact this.le.trans (by exact_mod_cast h5))
lemma ke (L:Pt →ₗ[ℝ] Pt) (v:Pt):
  ‖L v‖≤(‖L ((1:ℝ),(0:ℝ))‖+‖L ((0:ℝ),(1:ℝ))‖)*‖v‖:=by
 have hv:v=v.1•((1:ℝ),(0:ℝ))+v.2•((0:ℝ),(1:ℝ)):=by
  ext<;>simp
 have h1:|v.1|≤‖v‖:=by have:=norm_fst_le v; rwa [Real.norm_eq_abs] at this
 have h2:|v.2|≤‖v‖:=by have:=norm_snd_le v; rwa [Real.norm_eq_abs] at this
 calc ‖L v‖=‖v.1•L ((1:ℝ),(0:ℝ))+v.2•L ((0:ℝ),(1:ℝ))‖:=by
       conv_lhs=>rw [hv]
       rw [map_add,map_smul,map_smul]
  _≤|v.1| *‖L ((1:ℝ),(0:ℝ))‖+|v.2| *‖L ((0:ℝ),(1:ℝ))‖:=by
       refine (norm_add_le _ _).trans ?_
       rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  _≤‖v‖*‖L ((1:ℝ),(0:ℝ))‖+‖v‖*‖L ((0:ℝ),(1:ℝ))‖:=by gcongr
  _=_:=by ring
open scoped ENNReal in
lemma j8 {P:ℕ→Fi Pt} {hP:∀ n,(P n).Nonempty}
  {μ:Pr Pt}
  (mw:Te (fun n=>ag id (P n) (hP n)) AB (𝓝 μ))
  {p:Pt} {ρ:ℝ} (pb:0<ρ)
  (nC:∀ q∈AC p ρ,ar (μ:Me Pt) q)
  (nj:(μ:Me Pt) {p}=0)
  {r:ℕ→ℝ} (oi:∀ n,0<r n) (nL:∀ ε>0,∀ᶠ n in AB,r n≤ε)
  (L:Pt ≃ₗ[ℝ] Pt) (c:Pt) (θ:ℝ):
  ∀ᶠ n in AB,((P n).filter (fun z=>jB L c p (r n) z∈dJ θ)).card≤
   ((P n).filter (fun z => jB L c p (r n) z ∈ cone θ ∧
     1/2<sig θ (jB L c p (r n) z))).card:=by
 set cL:=‖L ((1:ℝ),(0:ℝ))‖+‖L ((0:ℝ),(1:ℝ))‖ with hcL
 have hcL0:0≤cL:=by positivity
 set d:=ρ/(4*(cL+1)) with hd
 have vw:0<d:=by positivity
 set g:Pt→Pt:=fun z=>L.symm (z-p) with hg
 have pW:Continuous g:=
  (b4 L.symm).comp (continuous_id.sub continuous_const)
 have vM:Continuous (sig θ):=by unfold sig; fun_prop
 have BK:Continuous (tau θ):=by unfold tau; fun_prop
 obtain ⟨G,hG⟩:∃ G:Set Pt,G={z | d<sig θ (g z)∧6*|tau θ (g z)|<sig θ (g z)}:=
  ⟨_,rfl⟩
 have vE:IsOpen G:=hG ▸
  (isOpen_lt continuous_const (vM.comp pW)).inter
    (isOpen_lt (continuous_const.mul (BK.comp pW).abs) (vM.comp pW))
 set nc:Pt:=(-(2*d)*Real.cos θ,-(2*d)*Real.sin θ) with vD
 set q:Pt:=p+L nc with hq
 have hqG:q∈G:=by
  have hgq:g q=nc:=by simp [hg,hq]
  have hs:sig θ nc=2*d:=by
   simp only [vD,sig]
   linear_combination (2*d)*Real.sin_sq_add_cos_sq θ
  have ht:tau θ nc=0:=by simp only [vD,tau]; ring
  rw [hG]
  show d<sig θ (g q)∧6*|tau θ (g q)|<sig θ (g q)
  rw [hgq,hs,ht,abs_zero,mul_zero]
  constructor<;>linarith
 have wZ:q∈AC p ρ:=by
  rw [Metric.mem_ball,dist_eq_norm,hq,add_sub_cancel_left]
  have h1:=ke L.toLinearMap nc
  have h2:‖nc‖≤2*d:=by
   rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
   have hc:=Real.abs_cos_le_one θ
   have hs:=Real.abs_sin_le_one θ
   refine max_le ?_ ?_
   ·rw [abs_mul,abs_neg,abs_of_pos (by positivity:(0:ℝ)<2*d)]
    nlinarith
   ·rw [abs_mul,abs_neg,abs_of_pos (by positivity:(0:ℝ)<2*d)]
    nlinarith
  calc ‖L nc‖≤cL*‖nc‖:=h1
   _≤cL*(2*d):=by gcongr
   _<ρ:=by
    rw [hd]
    have:cL*(2*(ρ/(4*(cL+1))))=ρ*cL/(2*(cL+1)):=by
        field_simp; ring
    rw [this,div_lt_iff₀ (by positivity)]
    nlinarith
 have BN:0<(μ:Me Pt) G:=by
  obtain ⟨ε,hε,hεG⟩:=Metric.isOpen_iff.mp vE q hqG
  exact (nC q wZ ε hε).trans_le (measure_mono hεG)
 set m:=((μ:Me Pt) G).toReal with hm
 have tM:0< m:=ENNReal.toReal_pos BN.ne' (Co _ _)
 obtain ⟨δ,mI,hδm⟩:∃ δ>0,((μ:Me Pt) (CI p δ)).toReal< m/2:=by
  have ht:=tendsto_measure_cthickening_of_isClosed (μ:=(μ:Me Pt)) (s:={p})
   ⟨1,one_pos,Co _ _⟩ isClosed_singleton
  rw [nj] at ht
  have ob:=ht.eventually (gt_mem_nhds (show (0:ℝ≥0∞)<ENNReal.ofReal (m/2) from
   ENNReal.ofReal_pos.mpr (by positivity)))
  obtain ⟨ε,hε,hεb⟩:=Metric.eventually_nhds_iff.mp ob
  refine ⟨ε/2,by positivity,?_⟩
  have:=hεb (show dist (ε/2) 0<ε by
   rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]; linarith)
  rw [Metric.cthickening_singleton _ (by positivity)] at this
  exact ENNReal.toReal_lt_of_lt_ofReal this
 obtain ⟨R0,t4⟩:=(ay L c 4).subset_closedBall 0
 set a:=sig θ (L.symm c) with ha
 set b:=tau θ (L.symm c) with hb
 have h1:=nL (δ/(|R0|+1)) (by positivity)
 have h2:=nL (d/(30*(|a|+|b|+1))) (by positivity)
 have h3:=aj (f:=fun _=>id) mw Metric.isClosed_closedBall
  hδm
 have h4:=ah (f:=fun _=>id) mw vE
  (show m/2< m by linarith)
 filter_upwards [h1,h2,h3,h4] with n pX ph y4 hn4
 have hr:=oi n
 have hA:((P n).filter (fun z=>jB L c p (r n) z∈dJ θ)).card≤
   af id (P n) (CI p δ):=by
  refine AP fun z hz=>?_
  rw [rq] at hz ⊢
  refine ⟨hz.1,?_⟩
  have hw:(r n)⁻¹•(z-p)∈al L c 4:=
   aw.mpr (gx hz.2)
  have hn:=mem_closedBall_zero_iff.mp (t4 hw)
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,inv_mul_le_iff₀ hr] at hn
  rw [id,Metric.mem_closedBall,dist_eq_norm]
  have:r n*R0≤δ:=by
   calc r n*R0≤r n*(|R0|+1):=by gcongr; linarith [le_abs_self R0]
    _≤δ/(|R0|+1)*(|R0|+1):=by gcongr
    _=δ:=div_mul_cancel₀ _ (by positivity)
  linarith
 have hB:af id (P n) G≤((P n).filter (fun z=>jB L c p (r n) z∈cone θ∧
    1/2<sig θ (jB L c p (r n) z))).card:=by
  refine AP fun z hz=>?_
  have m6:=rq.mp hz
  refine rq.mpr ⟨m6.1,?_⟩
  have hzG:=m6.2
  rw [hG] at hzG
  obtain ⟨hS,hU⟩:d<sig θ (g z)∧6*|tau θ (g z)|<sig θ (g z):=hzG
  have hu:jB L c p (r n) z=(r n)⁻¹•g z-L.symm c:=by
   simp [gZ,hg,map_sub,map_smul]
  have Bd:sig θ (jB L c p (r n) z)=(r n)⁻¹*sig θ (g z)-a:=by
   rw [hu,mf,kk]
  have rG:tau θ (jB L c p (r n) z)=(r n)⁻¹*tau θ (g z)-b:=by
   rw [hu,mh,j6]
  set ι:=(r n)⁻¹ with xT
  have hι:0<ι:=inv_pos.mpr hr
  have hιd:30*(|a|+|b|+1)≤ι*d:=by
   rw [le_div_iff₀ (by positivity)] at ph
   calc 30*(|a|+|b|+1)=ι*(r n*(30*(|a|+|b|+1))):=by
         rw [xT,← mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]
    _≤ι*d:=by gcongr
  have hιS:ι*d≤ι*sig θ (g z):=by gcongr
  have hιU:6*(ι*|tau θ (g z)|)<ι*sig θ (g z):=by nlinarith
  have habs:|ι*tau θ (g z)-b|≤ι*|tau θ (g z)|+|b|:=by
   calc |ι*tau θ (g z)-b|≤|ι*tau θ (g z)|+|b|:=abs_sub _ _
    _=ι*|tau θ (g z)|+|b|:=by rw [abs_mul,abs_of_pos hι]
  have e1:=le_abs_self a
  have e2:=neg_abs_le a
  have e3:=Cz b
  refine ⟨?_,?_⟩
  ·show |tau θ _|≤(sig θ _+3)/5
   rw [Bd,rG]
   linarith
  ·rw [Bd]
   linarith
 have mF:(af id (P n) (CI p δ):ℝ)<af id (P n) G:=by
  linarith
 have rL:af id (P n) (CI p δ)<af id (P n) G:=by
  exact_mod_cast mF
 omega
lemma ef {ξ:ℕ→ab} {D:ℕ}
  (hD:ab.a8 ξ D) (A:Pt ≃ₗ[ℝ] Pt) (c:Pt) {r:ℝ}
  (hr:0<r):
  ∀ᶠ n in AB,(ξ n).mass (al A c (2*r))≤D*(1+(ξ n).mass (al A c r)):=by
 have:=hD ((LinearEquiv.smulOfNeZero ℝ Pt r hr.ne').trans A) c
 simpa only [dt A c hr,mul_one,mul_comm r 2] using this
lemma fb {R:ℝ} {i:ℕ} (hi:4*(|R|+1)<2 ^ i):
  CI (0:Pt) R⊆disk (2 ^ i*(1/2)):=by
 intro x hx
 rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hx
 have hR:=le_abs_self R
 have h1:|x.1|≤|R|+1:=by linarith [(le_max_left _ _).trans hx]
 have h2:|x.2|≤|R|+1:=by linarith [(le_max_right _ _).trans hx]
 have qC:=pow_le_pow_left₀ (Cz _) h1 2
 have vS:=pow_le_pow_left₀ (Cz _) h2 2
 have h3:2*(|R|+1)≤2 ^ i*(1/2):=by linarith
 have h3':=pow_le_pow_left₀ (by positivity) h3 2
 rw [kg,qf,← sq_abs x.1,← sq_abs x.2]
 nlinarith
end fP
open fP
lemma jG {k M:ℕ} (hk:4≤k) (hM:1≤M)
  (sx:∀ N:ℕ,∃ P:Fi Pt,dU k M P∧N≤P.card):
  ∃ (D:ℕ) (ξ:ab),ξ.aY∧ξ.Doubling D:=by
 obtain ⟨A,hA1,hA⟩:=lT hk hM
 have yk:iu k M A:=hA
 obtain ⟨S,-,μ,-,mw,py,hint⟩:=jb hk hM sx
 set D:=1+jD.card*A with hD
 set T:=D+1 with hT
 have Bp:jD.card=33:=by rfl
 have yI:2≤T:=by rw [hT,hD,Bp]; omega
 obtain ⟨p,hp⟩:=hint
 obtain ⟨ρ,pb,qh⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
 have nC:∀ q∈AC p ρ,ar (μ:Me Pt) q:=fun q hq=>qh hq
 have nj:(μ:Me Pt) {p}=0:=by
  refine CN (t:={z:Pt | 1*z.1+0*z.2=p.1}) ?_
   (py _ ⟨1,0,p.1,by simp,rfl⟩)
  intro z hz
  rw [Set.mem_singleton_iff] at hz
  subst hz
  simp
 have hrad:∀ n,∃ r>0,T≤(S.P n).card→
   ((S.P n).filter (fun z=>qf (z-p)≤(r/2) ^ 2)).card<T∧
   T≤((S.P n).filter (fun z=>qf (z-p)≤r ^ 2)).card∧
   ∀ ε>0,T≤((S.P n).filter (fun z=>qf (z-p)≤ε ^ 2)).card→ r≤ε:=by
  intro n
  by_cases h:T≤(S.P n).card
  ·obtain ⟨r,hr,h1,h2,h3⟩:=fS (S.P n) p yI h
   exact ⟨r,hr,fun _=>⟨h1,h2,h3⟩⟩
  ·exact ⟨1,one_pos,fun h'=>absurd h' h⟩
 choose r oi qW using hrad
 have nJ:∀ᶠ n in AB,T≤(S.P n).card:=S.av.eventually_ge_atTop T
 have nL:∀ ε>0,∀ᶠ n in AB,r n≤ε:=fun ε hε=>by
  filter_upwards [nJ,fQ mw S.av
   (nC p (Metric.mem_ball_self pb)) T hε] with n h1 h2
  exact (qW n h1).2.2 ε hε h2
 set ξ:ℕ→ab:=fun n=>lV (S.P n) p (r n) with pw
 have hED:ab.a8 ξ D:=by
  intro L c
  have nq:=(Finset.eventually_all jD).2 fun j _=>
   j8 mw pb nC nj oi nL L c (lH j)
  filter_upwards [nq] with n hn
  simp only [pw]
  rw [dh _ _ (oi n).ne',dh _ _ (oi n).ne']
  exact j7 yk (S.gF n) (jB L c p (r n)) hn
 have Cq:∀ i:ℕ,∀ᶠ n in AB,
   (ξ n).mass (disk (2 ^ i*(1/2)))≤ab.bU D (T-1) i:=by
  intro i
  induction i with
  | zero=>
   filter_upwards [nJ] with n hn
   have:=(qW n hn).1
   simp only [pw,ab.bU,pow_zero,one_mul]
   rw [fN _ _ (oi n),show r n*(1/2)=r n/2 by ring]
   omega
  | succ i ih=>
   filter_upwards [ih,ef hED (LinearEquiv.refl ℝ Pt) 0
    (r:=2 ^ i*(1/2)) (by positivity)] with n h1 h2
   rw [show (2:ℝ) ^ (i+1)*(1/2)=2*(2 ^ i*(1/2)) by ring]
   simp only [ab.bU]
   exact h2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left h1 _))
 have vt:∀ K:Set Pt,IsCompact K→∃ B:ℕ,∀ n,(ξ n).mass K≤B:=by
  intro K hK
  obtain ⟨R0,t4⟩:=hK.isBounded.subset_closedBall 0
  obtain ⟨i,hi⟩:=pow_unbounded_of_one_lt (4*(|R0|+1)) (one_lt_two:(1:ℝ)<2)
  obtain ⟨N,hN⟩:=eventually_atTop.mp (Cq i)
  refine ⟨ab.bU D (T-1) i+∑ m∈CB N,(S.P m).card,
   fun n=>?_⟩
  by_cases hn:N≤n
  ·have h1:=(ξ n).dS (t4.trans (fb hi))
    (ay _ _ _)
   have h2:=hN n hn
   omega
  ·have h1:(ξ n).mass K≤(S.P n).card:=k3 _ _ (oi n).ne' _
   have h2:(S.P n).card≤∑ m∈CB N,(S.P m).card:=
    Finset.single_le_sum (f:=fun m=>(S.P m).card) (fun _ _=>Nat.zero_le _)
     (Finset.mem_range.mpr (by omega))
   omega
 obtain ⟨φ,η,mU,hv⟩:=dm ξ vt
 have qd:η.Doubling D:=c8 hv
  (fun L c=>mU.tendsto_atTop.eventually (hED L c))
 have hT1:T≤η.mass (disk 1):=by
  obtain ⟨n,pX,ph⟩:=((mU.tendsto_atTop.eventually nJ).and
   (hv.cr (bJ (LinearEquiv.refl ℝ Pt) 0 1))).exists
  have h:=(qW (φ n) pX).2.1
  have e:(ξ (φ n)).mass (disk 1)=
    ((S.P (φ n)).filter (fun z=>qf (z-p)≤r (φ n) ^ 2)).card:=by
   simp only [pw]
   rw [fN _ _ (oi _),mul_one]
  have hn2':(ξ (φ n)).mass (disk 1)≤η.mass (disk 1):=ph
  omega
 refine ⟨D,η,?_,qd⟩
 by_contra h
 have:=η.ej qd (Set.not_infinite.mp h) (disk 1)
 omega
end aW
end
section
open Set Filter Topology
namespace aW
namespace ab
lemma j2 (B:Pt ≃ᵃ[ℝ] Pt) {s:Set Pt} {p:Pt}:p∈B.symm '' s↔B p∈s:=by
 constructor
 ·rintro ⟨x,hx,rfl⟩; simpa using hx
 ·intro h; exact ⟨B p,h,by simp⟩
lemma kJ (s a ρ:ℝ) (hs:0<s) (ha:0<a) (p:Pt):
  qf ((bC (s*a) a (by positivity) ha.ne').symm p)≤ρ ^ 2↔
   qf ((bC s 1 hs.ne' one_ne_zero).symm p)≤(a*ρ) ^ 2:=by
 simp only [bc,qf,div_one]
 have e:(p.1/(s*a)) ^ 2+(p.2/a) ^ 2=((p.1/s) ^ 2+p.2 ^ 2)/a ^ 2:=by
  field_simp
 rw [e,CA (by positivity),mul_pow]
 constructor<;>intro h<;>linarith
lemma eW (ξ:ab) {D:ℕ} (hD:ξ.Doubling D):
  (j4∩CJ ξ.mult).Finite∧ξ.mass j4≤D:=
 ξ.dX fun F hF=>ξ.jt hD F fun _ hx=>(hF hx).1
lemma jH {D:ℕ} (sZ:ab) (u8:sZ.aY)
  (z3:sZ.Doubling D):
  ∃ ξ:ab,ξ.aY∧ξ.Doubling D∧
   ∀ η:ab,η.aY→η.Doubling D→∀ p q:Pt,p≠q→
    η.mass (line[ℝ,p,q]:Set Pt)≤ξ.mass j4:=by
 set LM:Set ℕ:={m | ∃ ξ:ab,ξ.aY∧ξ.Doubling D∧
  ∃ p q:Pt,p≠q∧ξ.mass (line[ℝ,p,q]:Set Pt)=m} with hLM
 have mC:LM.Nonempty:=by
  refine ⟨_,sZ,u8,z3,(0:Pt),((1,0):Pt),?_,rfl⟩
  intro h
  have:=congrArg Prod.fst h
  simp at this
 have uz:BddAbove LM:=by
  refine ⟨D,?_⟩
  rintro m ⟨ξ,-,hD,p,q,hpq,rfl⟩
  exact (ξ.c5 hD hpq).2
 obtain ⟨ξ,nY,hD,p,q,hpq,hm⟩:=Nat.sSup_mem mC uz
 set C:=eU p q hpq
 refine ⟨ξ.map C.symm,nY.map _,hD.map _,fun η pO qd p' q' hpq'=>?_⟩
 have h1:(ξ.map C.symm).mass j4=sSup LM:=by
  have hCC:C.symm.symm=C:=AffineEquiv.ext fun _=>rfl
  rw [iW,hCC,dw,hm]
 rw [h1]
 exact le_csSup uz ⟨η,pO,qd,p',q',hpq',rfl⟩
lemma kQ (ξ:ab) (nY:ξ.aY) {T:ℕ} (hT:ξ.mult 0<T):
  ∃ a:ℕ→ℝ,∀ n:ℕ,0<a n∧
   ξ.mass (al (bC ((n:ℝ)+1) 1 (by positivity) one_ne_zero) 0 (a n/2))<T∧
   T≤ξ.mass (al (bC ((n:ℝ)+1) 1 (by positivity) one_ne_zero) 0 (a n)):=by
 have:=fun n:ℕ=>ξ.ky nY
  (bC ((n:ℝ)+1) 1 (by positivity) one_ne_zero) 0 hT
 choose a ha h1 h2 using this
 exact ⟨a,fun n=>⟨ha n,h1 n,h2 n⟩⟩
lemma kv (ξ:ab) {T:ℕ} (a:ℕ→ℝ) (mA:∀ n,0<a n)
  (qU:∀ n:ℕ,
    T≤ξ.mass (al (bC ((n:ℝ)+1) 1 (by positivity) one_ne_zero) 0 (a n)))
  (nK:(j4∩CJ ξ.mult).Finite) (haxis:ξ.mass j4<T)
  (C:ℝ) (hC:0<C):∀ᶠ n:ℕ in AB,C<((n:ℝ)+1)*a n:=by
 have hS:=ξ.bH (CI (0:Pt) C) Metric.isBounded_closedBall
 obtain ⟨δ,mI,nB⟩:=aN
  (S:=(fun p:Pt=>|p.2|) ''
    ((CI (0:Pt) C∩CJ ξ.mult)∩{p | p.2≠0}))
  ((hS.subset inter_subset_left).image _)
  (by rintro _ ⟨p,hp,rfl⟩; exact abs_pos.mpr hp.2)
 obtain ⟨N,hN⟩:=exists_nat_gt (C/δ)
 filter_upwards [eventually_ge_atTop N] with n hn
 by_contra hle
 rw [not_lt] at hle
 set s:ℝ:=(n:ℝ)+1 with q7
 have hs:1≤ s:=by rw [q7]; linarith [(n.cast_nonneg:(0:ℝ)≤n)]
 have rl:0<s:=by linarith
 have hNs:C/δ<s:=by
  have:(N:ℝ)≤n:=by exact_mod_cast hn
  linarith
 have hsδ:C/s<δ:=by
  rw [div_lt_iff₀ rl]
  rw [div_lt_iff₀ mI] at hNs
  linarith
 have my:al (bC s 1 rl.ne' one_ne_zero) 0 (a n)∩CJ ξ.mult⊆
   j4:=by
  rintro p ⟨hp,xv⟩
  by_contra nG
  have hp2':p.2≠0:=nG
  rw [aw] at hp
  simp only [bc,qf,sub_zero,div_one] at hp
  have tW:0≤a n:=(mA n).le
  have h1:=abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg p.2]:(p.1/s) ^ 2≤a n ^ 2) tW
  have h2:=abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (p.1/s)]:p.2 ^ 2≤a n ^ 2) tW
  have qC:-(s*a n)≤p.1∧p.1≤ s*a n:=by
   constructor
   ·have:=h1.1; rw [le_div_iff₀ rl] at this; linarith
   ·have:=h1.2; rw [CA rl] at this; linarith
  have han:a n≤C/s:=by rw [le_div_iff₀ rl]; linarith
  have hCs:C/s≤C:=div_le_self hC.le hs
  have na:p∈(CI (0:Pt) C∩CJ ξ.mult)∩
    {p | p.2≠0}:=by
   refine ⟨⟨?_,xv⟩,hp2'⟩
   rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
   exact max_le (abs_le.mpr ⟨by linarith [qC.1],by linarith [qC.2]⟩)
    (abs_le.mpr ⟨by linarith [h2.1],by linarith [h2.2]⟩)
  have h3:δ< |p.2|:=nB _ ⟨p,na,rfl⟩
  have h4:|p.2|≤a n:=abs_le.mpr h2
  linarith
 have h5:=ξ.bo my nK
 have h6:T≤ξ.mass (al (bC s 1 rl.ne' one_ne_zero) 0 (a n)):=qU n
 omega
lemma lq {D:ℕ} (ξ:ab) (nY:ξ.aY) (hD:ξ.Doubling D)
  (n8:∀ η:ab,η.aY→η.Doubling D→∀ p q:Pt,p≠q→
    η.mass (line[ℝ,p,q]:Set Pt)≤ξ.mass j4):False:=by
 set m:=ξ.mass j4 with hm
 obtain ⟨nK,hmD⟩:=ξ.eW hD
 set T:=D+1 with hT
 have hT0:ξ.mult 0<T:=by
  have:ξ.mass {0}≤ m:=
   ξ.bo (fun p hp=>by rw [hp.1]; rfl) nK
  rw [d0] at this
  omega
 obtain ⟨a,ha⟩:=ξ.kQ nY hT0
 have hs:∀ n:ℕ,(0:ℝ)<(n:ℝ)+1:=fun n=>by positivity
 let K:ℕ→Pt ≃ᵃ[ℝ] Pt:=fun n=>
  (bC (((n:ℝ)+1)*a n) (a n) (by have:=(ha n).1; positivity)
    (ha n).1.ne').symm.toAffineEquiv
 let rX:ℕ→ab:=fun n=>ξ.map (K n)
 have qr:∀ n ρ,(rX n).mass (disk ρ)=
   ξ.mass (al (bC ((n:ℝ)+1) 1 (by positivity) one_ne_zero) 0 (a n*ρ)):=by
  intro n ρ
  simp only [rX]
  rw [iW]
  congr 1
  ext p
  rw [j2,kg,aw,sub_zero,LinearEquiv.coe_toAffineEquiv]
  exact kJ _ _ _ (hs n) (ha n).1 p
 have v8:∀ n,(rX n).Doubling D:=fun n=>hD.map (K n)
 have uU:∀ j:ℕ,CI (0:Pt) (j+1)⊆disk (2 ^ (j+2)*(1/2)):=by
  intro j p hp
  rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hp
  have h1:=abs_le.mp ((le_max_left _ _).trans hp)
  have h2:=abs_le.mp ((le_max_right _ _).trans hp)
  have hj:(j:ℝ)+1≤2 ^ j:=by
   have:j+1≤2 ^ j:=Nat.lt_two_pow_self
   exact_mod_cast this
  have e:(2:ℝ) ^ (j+2)*(1/2)=2*2 ^ j:=by ring
  rw [kg,e]
  unfold qf
  have np:p.1 ^ 2≤(2 ^ j) ^ 2:=by nlinarith
  have nG:p.2 ^ 2≤(2 ^ j) ^ 2:=by nlinarith
  nlinarith [pow_pos (show (0:ℝ)<2 by norm_num) j]
 have hB:∀ n (j:ℕ),(rX n).mass (CI (0:Pt) (j+1))≤
   bU D D (j+2):=by
  intro n j
  have hb:(rX n).mass (al (LinearEquiv.refl ℝ Pt) 0 (1/2))≤D:=by
   have:=(ha n).2.1
   rw [← mul_one_div,← qr] at this
   exact Nat.lt_succ_iff.mp this
  exact ((rX n).dS (uU j) (ay _ _ _)).trans
   ((v8 n).iX _ _ (by norm_num) hb (j+2))
 have vt:∀ K:Set Pt,IsCompact K→∃ B:ℕ,∀ n,(rX n).mass K≤B:=by
  intro K hK
  obtain ⟨R,hR⟩:=hK.isBounded.subset_closedBall 0
  refine ⟨bU D D (⌈R⌉₊+2),fun n=>le_trans ?_ (hB n ⌈R⌉₊)⟩
  refine (rX n).dS (hR.trans (Metric.closedBall_subset_closedBall ?_))
   Metric.isBounded_closedBall
  linarith [Nat.le_ceil R]
 obtain ⟨φ,η,mU,hv⟩:=dm rX vt
 have qd:η.Doubling D:=
  c8 hv (a8.of_forall fun n=>v8 (φ n))
 have hK:∀ K,IsCompact K→∀ᶠ n in AB,(rX (φ n)).mass K≤η.mass K:=fun K hK=>
  hv.cr hK
 have hT1:T≤η.mass (disk 1):=by
  obtain ⟨n,hn⟩:=(hK (disk 1) (bJ _ _ _)).exists
  refine le_trans ?_ hn
  rw [qr,mul_one]
  exact (ha (φ n)).2.2
 have pO:η.aY:=by
  by_contra h
  have:=η.ej qd (Set.not_infinite.mp h) (disk 1)
  omega
 obtain ⟨r,hr,-,my⟩:=η.dx (LinearEquiv.refl ℝ Pt) 0
 have ob:∀ᶠ n:ℕ in AB,m≤(rX n).mass (disk r):=by
  set F:=nK.toFinset
  set C:ℝ:=(∑ x∈F,|x.1|)/r+1
  have hC:0<C:=by positivity
  filter_upwards [ξ.kv a (fun n=>(ha n).1) (fun n=>(ha n).2.2) nK (by omega)
   C hC] with n hn
  rw [qr,hm,ξ.cZ nK]
  refine ξ.du F (fun x hx=>?_) (ξ.bH _ (ay _ _ _))
  rw [Finset.mem_coe,Set.Finite.mem_toFinset] at hx
  have s7:x.2=0:=hx.1
  rw [aw,sub_zero]
  simp only [bc,qf,div_one,s7]
  have hxF:|x.1|≤∑ x∈F,|x.1|:=
   Finset.single_le_sum (f:=fun x:Pt=>|x.1|) (fun _ _=>Cz _)
    (by rw [Set.Finite.mem_toFinset]; exact hx)
  have hCr:(∑ x∈F,|x.1|)<C*r:=by
   have:C*r=(∑ x∈F,|x.1|)+r:=by
    simp only [C]; rw [add_mul,div_mul_cancel₀ _ hr.ne',one_mul]
   linarith
  have h1:|x.1|/((n:ℝ)+1)≤a n*r:=by
   rw [CA (hs n)]
   nlinarith
  have h2:(x.1/((n:ℝ)+1)) ^ 2≤(a n*r) ^ 2:=by
   rw [← sq_abs,abs_div,abs_of_pos (hs n)]
   exact pow_le_pow_left₀ (by positivity) h1 2
  linarith
 have tM:m≤η.mult 0:=by
  obtain ⟨n,pX,ph⟩:=((mU.tendsto_atTop.eventually ob).and
   (hK _ (bJ (LinearEquiv.refl ℝ Pt) 0 r))).exists
  have:η.mass (disk r)≤η.mass {0}:=
   η.bo my (Set.toFinite _)
  rw [d0] at this
  have hn2':(rX (φ n)).mass (disk r)≤η.mass (disk r):=ph
  omega
 obtain ⟨q,hq,hq0⟩:=(pO.sdiff (Set.finite_singleton (0:Pt))).nonempty
 have ye:(0:Pt)≠q:=fun h=>hq0 h.symm
 have py:=η.c5 qd ye
 have hsum:η.mult 0+η.mult q≤η.mass (line[ℝ,(0:Pt),q]:Set Pt):=by
  rw [← Finset.sum_pair ye]
  refine η.du _ ?_ py.1
  intro x hx
  simp only [Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,
   Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  ·exact left_mem_affineSpan_pair ℝ _ _
  ·exact right_mem_affineSpan_pair ℝ _ _
 have hmax':=n8 η pO qd 0 q ye
 have sJ:1≤η.mult q:=Nat.one_le_iff_ne_zero.mpr hq
 omega
end ab
open ab
lemma iy (D:ℕ) (ξ:ab) (nY:ξ.aY):
  ¬ ξ.Doubling D:=by
 intro hD
 obtain ⟨ξ',zW,r8,n8⟩:=jH ξ nY hD
 exact lq ξ' zW r8 n8
end aW
end
section
namespace aW
def cB (k M:ℕ):Prop:=
 ∃ N:ℕ,∀ P:Fi Pt,N≤P.card→ao k P→
  ∃ W:Fi Pt,∃ p:Pt,ak P W∧W.card=M∧p∈P∧p∉W∧∀ q∈W,ba P p q
lemma dB (k M:ℕ):
  cB k M↔∃ N:ℕ,∀ P:Fi Pt,dU k M P→P.card<N:=by
 constructor
 ·rintro ⟨N,hN⟩
  refine ⟨N,fun P hP=>?_⟩
  by_contra mF
  push Not at mF
  obtain ⟨W,p,hW,ui,hp,o2,p6⟩:=hN P mF hP.1
  obtain ⟨q,hq,hnot⟩:=hP.2 W hW ui p hp o2
  exact hnot (p6 q hq)
 ·rintro ⟨N,hN⟩
  refine ⟨N,fun P hP hno=>?_⟩
  by_contra mR
  have hF:dU k M P:=by
   refine ⟨hno,fun W hW ui p hp o2=>?_⟩
   by_contra nR
   push Not at nR
   exact mR ⟨W,p,hW,ui,hp,o2,nR⟩
  exact absurd (hN P hF) (not_lt.mpr hP)
def eV (k ℓ:ℕ):Prop:=
 ∃ N:ℕ,∀ P:Fi Pt,N≤P.card→
  aV k P∨∃ S:Fi Pt,aX P S∧S.card=ℓ
lemma fJ (P:Fi Pt):aX P ∅:=
 ⟨Finset.empty_subset _,by simp⟩
lemma aX.insert {P S:Fi Pt} (hS:aX P S) {p:Pt}
  (hp:p∈P) (p6:∀ q∈S,ba P p q):aX P (insert p S):=by
 refine ⟨Finset.insert_subset hp hS.1,?_⟩
 rw [Finset.coe_insert]
 exact Set.pairwise_insert.mpr ⟨hS.2,fun q hq _=>⟨p6 q hq,(p6 q hq).symm⟩⟩
lemma eb {k:ℕ} (hI:∀ M,1≤M→cB k M):
  ∀ ℓ,eV k ℓ:=by
 intro ℓ
 induction ℓ with
 | zero=>exact ⟨0,fun P _=>Or.inr ⟨∅,fJ P,rfl⟩⟩
 | succ ℓ ih=>
  obtain ⟨N',t6⟩:=ih
  obtain ⟨N,hN⟩:=hI (max N' 1) (le_max_right _ _)
  refine ⟨N,fun P hP=>?_⟩
  by_cases hc:aV k P
  ·exact Or.inl hc
  right
  obtain ⟨W,p,hW,ui,hp,o2,p6⟩:=hN P hP ((f8 k P).mpr hc)
  rcases t6 W (by rw [ui]; exact le_max_left _ _) with mE | ⟨S,hS,qA⟩
  ·exact absurd (mE.mono hW.1) hc
  have rS:aX P S:=(hW.gL hS.1).mp hS
  have tV:p∉S:=fun h=>o2 (hS.1 h)
  refine ⟨insert p S,rS.insert hp (fun q hq=>p6 q (hS.1 hq)),?_⟩
  rw [Finset.card_insert_of_notMem tV,qA]
lemma c9 (hI:∀ k M,4≤k→1≤M→cB k M)
  (k ℓ:ℕ):eV k ℓ:=by
 obtain ⟨N,hN⟩:=eb (hI (max k 4) · (le_max_right _ _)) ℓ
 exact ⟨N,fun P hP=>(hN P hP).imp_left (fun h=>h.of_le (le_max_left _ _))⟩
end aW
end
section
open MeasureTheory Set Filter Topology
namespace aW
lemma kj {k M:ℕ} (hk:4≤k) (hM:1≤M):cB k M:=by
 rw [dB]
 by_contra mR
 push Not at mR
 obtain ⟨D,ξ,nY,hD⟩:=jG hk hM mR
 exact iy D ξ nY hD
lemma gD (k ℓ:ℕ):
  ∃ N:ℕ,∀ P:Fi Pt,N≤P.card→
   aV k P∨∃ S:Fi Pt,aX P S∧S.card=ℓ:=
 c9 (fun _ _ hk hM=>kj hk hM) k ℓ
end aW
end
section
open Set
namespace aW.mo
lemma cM {p q r:ℝ×ℝ} (hpq:p≠q):
  Sbtw ℝ p r q↔r∈openSegment ℝ p q:=by
 rw [sbtw_iff_mem_image_Ioo_and_ne,openSegment_eq_image_lineMap]
 simp [hpq]
lemma gk (P:Fi (ℝ×ℝ)) (p q:ℝ×ℝ):
  ba P p q↔p≠q∧∀ r∈P,r∉openSegment ℝ p q:=by
 unfold ba
 constructor
 ·rintro ⟨hpq,h⟩
  exact ⟨hpq,fun r hr hro=>h r hr ((cM hpq).mpr hro)⟩
 ·rintro ⟨hpq,h⟩
  exact ⟨hpq,fun r hr hb=>h r hr ((cM hpq).mp hb)⟩
lemma jO (k ℓ:ℕ):
  ∃ N:ℕ,∀ P:Fi (ℝ×ℝ),N≤P.card→
   (∃ S⊆P,S.card=k∧Collinear ℝ (S:Set (ℝ×ℝ)))∨
   (∃ S⊆P,S.card=ℓ∧
     ∀ p∈S,∀ q∈S,p≠q→∀ r∈P,r∉openSegment ℝ p q):=by
 obtain ⟨N,hN⟩:=gD k ℓ
 refine ⟨N,fun P hP=>?_⟩
 rcases hN P hP with h | ⟨S,⟨rS,hS⟩,mz⟩
 ·exact Or.inl h
 ·exact Or.inr ⟨S,rS,mz,fun p hp q hq hpq=>((gk P p q).mp (hS hp hq hpq)).2⟩
end aW.mo
end
theorem OMA.solution : type_of% @Green70.green_70 := fun k l => by
  obtain ⟨N, hN⟩ := aW.mo.jO k l
  refine ⟨N, fun P hP => ?_⟩
  rcases hN P hP with h | ⟨S, h, hc, hS⟩
  · exact Or.inl h
  · exact Or.inr ⟨S, h, hc, fun p hp q hq hpq r hr => hS p hp q hq hpq r hr⟩
