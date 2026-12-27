import OMAReductions.R_wp_whitehead_conjecture_R2
/-
Credit: @GusEllerm for this adaptation, https://github.com/GusEllerm

Adapted from the Lean formalization by Vasily Ionin of a proof of Whitehead's asphericity conjecture,
https://github.com/madoka-wizard/whitehead-conjecture at commit 1aae4aa7968e74661330b5635e371ce66493bca1,
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Paper: Laurent Bartholdi, Vasily Ionin, Artem Kuzminskiy, Roman Mikhailov, arXiv:2612.22493.
Contains code adapted from OpenAI Math, https://github.com/openai/math at commit 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache License, Version 2.0: CyclicTowers/{DiskPort, CWStage, Collar, LiftedCW} in the source, after
lean/OAI/GroupTheory/FiniteType/{DiskHEP, RelativeChains}.lean and lean/OAI/AlgebraicTopology/CWComplex/{Collar, Cover, CoverTopology}.lean.
Contains code adapted from Tau Ceti, https://github.com/TauCetiProject/TauCeti at commit 22551463964c5558f34eb05c0bf847b3daa36760,
TauCeti/AlgebraicTopology/UniversalCover/Covering.lean by Kim Morrison, Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License, Version 2.0: the local sheets in CyclicTowers/CyclicCover.lean in the source.
Changes: ported from Lean 4.36.0 to Lean 4.33.1 and the Mathlib used here (some lemma names and calls), cut into four steps,
the part needed for this step joined into one file with a short new proof that links it to the step's statement; comments and
unused declarations removed, local notation and instance attributes written out, names and spacing shortened by script to fit the size limit.
-/
noncomputable section
universe u v
namespace ab
namespace cR
open Set Topology Metric
open scoped unitInterval
abbrev aE (n:ℕ):=closedBall (0:Fin n→ℝ) 1
abbrev bo (n:ℕ):=sphere (0:Fin n→ℝ) 1
abbrev l3 (n:ℕ):={z:I×aE n//z.1=0∨ ‖z.2.1‖ =1}
def den{n:ℕ}(z:I×aE n):ℝ:=max (2-(z.1:ℝ)) (2*‖z.2.1‖)
def gy{n:ℕ}(z:I×aE n):ℝ:=2/den z
lemma rH{n:ℕ}(x:aE n): ‖x.1‖ ≤1:=by
 simpa only[mem_closedBall,dist_zero_right]using x.2
lemma nm{n:ℕ}(z:I×aE n):0<den z:=
 lt_of_lt_of_le (by linarith[z.1.2.2]:0<2-(z.1:ℝ)) (le_max_left _ _)
lemma uJ{n:ℕ}(z:I×aE n):den z≤2:=by
 apply max_le<;>linarith[z.1.2.1,rH z.2]
lemma jM{n:ℕ}(z:I×aE n):0<gy z:=div_pos (by norm_num) (nm z)
lemma sQ{n:ℕ}(z:I×aE n):1≤gy z:=
 (le_div_iff₀ (nm z)).mpr (by simpa using uJ z)
lemma fe{n:ℕ}(z:I×aE n):gy z*den z=2:=
 div_mul_cancel₀ _ (ne_of_gt (nm z))
lemma pZ{n:ℕ}(z:I×aE n):
  2-gy z*(2-(z.1:ℝ))∈Icc (0:ℝ) 1:=by
 have uK:2-(z.1:ℝ)≤den z:=le_max_left _ _
 have uL:=mul_le_mul_of_nonneg_left uK (jM z).le
 rw[fe]at uL
 have ht:1≤2-(z.1:ℝ):=by linarith[z.1.2.2]
 constructor
 ·linarith
 ·nlinarith[sQ z]
lemma p0{n:ℕ}(z:I×aE n): ‖gy z•z.2.1‖ ≤1:=by
 rw[norm_smul,Real.norm_of_nonneg (jM z).le]
 have uK:2*‖z.2.1‖ ≤den z:=le_max_right _ _
 have uL:=mul_le_mul_of_nonneg_left uK (jM z).le
 rw[fe]at uL
 nlinarith
lemma p3{n:ℕ}(z:I×aE n):
  2-gy z*(2-(z.1:ℝ))=0∨ ‖gy z•z.2.1‖ =1:=by
 rcases le_total (2*‖z.2.1‖) (2-(z.1:ℝ))with h | h
 ·left
  have he:den z=2-(z.1:ℝ):=max_eq_left h
  have hm:=fe z
  rw[he]at hm
  linarith
 ·right
  have he:den z=2*‖z.2.1‖ :=max_eq_right h
  have hm:=fe z
  rw[he]at hm
  rw[norm_smul,Real.norm_of_nonneg (jM z).le]
  nlinarith
lemma gW(n:ℕ):Continuous (gy (n:=n)):=by
 apply Continuous.div continuous_const
 ·exact(continuous_const.sub (continuous_subtype_val.comp continuous_fst)).max
   (continuous_const.mul (continuous_subtype_val.comp continuous_snd).norm)
 ·intro z
  exact ne_of_gt (nm z)
def pq(n:ℕ):C(I×aE n,l3 n):=
 ⟨fun z=>⟨(⟨2-gy z*(2-(z.1:ℝ)),pZ z⟩,
   ⟨gy z•z.2.1,by simpa only[mem_closedBall,dist_zero_right]using p0 z⟩),
   (p3 z).imp (fun h=>Subtype.ext h) id⟩,
   (((continuous_const.sub ((gW n).mul
     (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))).subtype_mk _).prodMk
   (((gW n).smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _)).subtype_mk _⟩
lemma lb{n:ℕ}(z:l3 n):gy z.1=1:=by
 have hd:den z.1=2:=by
  rcases z.2 with h | h
  ·change max (2-(z.1.1:ℝ)) (2* ‖z.1.2.1‖)=2
   rw[h]
   change max (2-(0:ℝ)) (2* ‖z.1.2.1‖)=2
   rw[sub_zero]
   exact max_eq_left (by linarith[rH z.1.2])
  ·simp only[den,h,mul_one]
   exact max_eq_right (by linarith[z.1.1.2.1])
 simp[gy,hd]
@[simp] lemma nx {n : ℕ} (z : l3 n) : pq n z.1 = z := by
 apply Subtype.ext
 apply Prod.ext
 ·apply Subtype.ext
  change 2-gy z.1*(2-(z.1.1:ℝ))=_
  rw[lb]
  ring
 ·apply Subtype.ext
  change gy z.1•z.1.2.1=_
  rw[lb,one_smul]
def av(n:ℕ):C(bo n,aE n):=
 ⟨fun x=>⟨x.1,sphere_subset_closedBall x.2⟩,continuous_subtype_val.subtype_mk _⟩
def a8(n:ℕ):C(aE n,l3 n):=
 ⟨fun x=>⟨(0,x),Or.inl rfl⟩,(continuous_const.prodMk continuous_id).subtype_mk _⟩
def eu(n:ℕ):C(I×bo n,l3 n):=
 ⟨fun z=>⟨(z.1,av n z.2),Or.inr (by
   simpa only[mem_sphere,dist_zero_right,av,ContinuousMap.coe_mk]using z.2.2)⟩,
   (continuous_fst.prodMk ((av n).continuous.comp continuous_snd)).subtype_mk _⟩
def e5(n:ℕ):C(aE n⊕(I×bo n),l3 n):=
 ⟨Sum.elim (a8 n) (eu n),continuous_sum_dom.mpr ⟨(a8 n).continuous,(eu n).continuous⟩⟩
lemma i0(n:ℕ):Function.Surjective (e5 n):=by
 intro z
 rcases z.2 with h | h
 ·refine⟨Sum.inl z.1.2,Subtype.ext ?_⟩
  exact Prod.ext h.symm rfl
 ·let b:bo n:=⟨z.1.2.1,by simpa only[mem_sphere,dist_zero_right]using h⟩
  exact⟨Sum.inr (z.1.1,b),Subtype.ext (Prod.ext rfl (Subtype.ext rfl))⟩
lemma dc(n:ℕ):IsQuotientMap (e5 n):=
 IsQuotientMap.of_surjective_continuous (i0 n) (e5 n).continuous
variable{Y:Type u}[TopologicalSpace Y]
def f6{n:ℕ}(f:C(aE n,Y))(h:C(I×bo n,Y)):
  C(aE n⊕(I×bo n),Y):=
 ⟨Sum.elim f h,continuous_sum_dom.mpr ⟨f.continuous,h.continuous⟩⟩
lemma ew{n:ℕ}(f:C(aE n,Y))(h:C(I×bo n,Y))
  (h0:∀b,h (0,b)=f (av n b)):
  Function.FactorsThrough (f6 f h) (e5 n):=by
 intro a b rI
 have he:=congrArg Subtype.val rI
 cases a with
 | inl a=>
  cases b with
  | inl b=>exact congrArg f (congrArg Prod.snd he)
  | inr b=>
   have ht:b.1=0:=(congrArg Prod.fst he).symm
   have hx:a=av n b.2:=congrArg Prod.snd he
   change f a=h b
   rw[hx,←h0]
   exact congrArg h (Prod.ext ht.symm rfl)
 | inr a=>
  cases b with
  | inl b=>
   have ht:a.1=0:=congrArg Prod.fst he
   have hx:av n a.2=b:=congrArg Prod.snd he
   change h a=f b
   rw[←hx,←h0]
   exact congrArg h (Prod.ext ht rfl)
  | inr b=>
   apply congrArg h
   refine Prod.ext (show a.1=b.1 from congrArg (fun z:I×aE n=>z.1) he) ?_
   apply Subtype.ext
   exact congrArg (fun z:I×aE n=>z.2.1) he
def b9{n:ℕ}(f:C(aE n,Y))(h:C(I×bo n,Y))
  (h0:∀b,h (0,b)=f (av n b)):C(I×aE n,Y):=
 ((dc n).lift (f6 f h) (ew f h h0)).comp (pq n)
lemma kk{n:ℕ}(f:C(aE n,Y))(h:C(I×bo n,Y))
  (h0:∀b,h (0,b)=f (av n b))
  (z:aE n⊕(I×bo n)):
  b9 f h h0 (e5 n z).1=f6 f h z:=by
 change(dc n).lift (f6 f h) (ew f h h0) (pq n (e5 n z).1)=_
 rw[nx]
 exact DFunLike.congr_fun ((dc n).lift_comp (f6 f h) (ew f h h0)) z
@[simp] lemma mE {n : ℕ} (f : C(aE n,Y)) (h : C(I × bo n,Y))
  (h0:∀b,h (0,b)=f (av n b))(x:aE n):
  b9 f h h0 (0,x)=f x:=
 kk f h h0 (Sum.inl x)
@[simp] lemma je {n : ℕ} (f : C(aE n,Y)) (h : C(I × bo n,Y))
  (h0:∀b,h (0,b)=f (av n b))(t:I)(b:bo n):
  b9 f h h0 (t,av n b)=h (t,b):=
 kk f h h0 (Sum.inr (t,b))
end cR
end ab
section
open Set Topology Metric
namespace ab.cY
section
variable{X Y:Type*}[TopologicalSpace X][T2Space X][TopologicalSpace Y]{C D:Set X}[RelCWComplex C D]
abbrev aE (n:ℕ):=closedBall (0:Fin n→ℝ) 1
abbrev bo (n:ℕ):=sphere (0:Fin n→ℝ) 1
abbrev e6 (C:Set X) {D:Set X} [RelCWComplex C D] (n:ℕ):=
 (RelCWComplex.skeletonLT C (n:ℕ∞):Set X)
def f7(n:ℕ):C(e6 C n,e6 C (n+1)):=
 ⟨fun x=>⟨x,RelCWComplex.skeletonLT_mono (by exact_mod_cast Nat.le_succ n) x.2⟩,
   continuous_subtype_val.subtype_mk _⟩
def cH(n:ℕ)(i:RelCWComplex.cell C n):C(aE n,e6 C (n+1)):=
 ⟨fun v=>⟨RelCWComplex.map n i v,
   RelCWComplex.closedCell_subset_skeletonLT n i ⟨v,v.2,rfl⟩⟩,
   (continuousOn_iff_continuous_domRestrict.mp (RelCWComplex.continuousOn n i)).subtype_mk _⟩
def bZ(n:ℕ)(i:RelCWComplex.cell C n):C(bo n,e6 C n):=
 ⟨fun v=>⟨RelCWComplex.map n i v,
   RelCWComplex.cellFrontier_subset_skeletonLT n i ⟨v,v.2,rfl⟩⟩,
   (continuousOn_iff_continuous_domRestrict.mp
     ((RelCWComplex.continuousOn n i).mono sphere_subset_closedBall)).subtype_mk _⟩
def gX(n:ℕ):C(e6 C n⊕(Σ _i:RelCWComplex.cell C n,aE n),e6 C (n+1)):=
 ⟨Sum.elim (f7 n) (fun z=>cH n z.1 z.2),
   continuous_sum_dom.mpr ⟨(f7 n).continuous,continuous_sigma (fun i=>(cH n i).continuous)⟩⟩
lemma cZ(n:ℕ):Function.Surjective (gX (C:=C) n):=by
 intro x
 have hx:=x.2
 change(x:X)∈(RelCWComplex.skeletonLT C ((n:ℕ∞)+1):Set X)at hx
 rw[←RelCWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ]at hx
 rcases hx with hx | hx
 ·exact⟨Sum.inl ⟨x,hx⟩,rfl⟩
 ·rcases mem_iUnion.mp hx with⟨i,v,hv,w1⟩
  exact⟨Sum.inr ⟨i,⟨v,hv⟩⟩,Subtype.ext w1⟩
variable[CompactSpace X][RelCWComplex.FiniteType C]
lemma dk(n:ℕ):IsQuotientMap (gX (C:=C) n):=by
 let:CompactSpace (e6 C n):=
  isCompact_iff_compactSpace.mp (RelCWComplex.skeletonLT C n).closed.isCompact
 let:Finite (RelCWComplex.cell C n):=RelCWComplex.FiniteType.finite_cell n
 exact IsQuotientMap.of_surjective_continuous (cZ n) (gX n).continuous
omit [CompactSpace X] [RelCWComplex.FiniteType C]in theorem c0 (n:ℕ) (i:RelCWComplex.cell C n) (v:aE n)
  (hv:RelCWComplex.map n i v∈e6 C n):(v:Fin n→ℝ)∈sphere 0 1:=by
 have hn:(v:Fin n→ℝ)∉ball 0 1:=by
  intro hb
  exact(RelCWComplex.disjoint_skeletonLT_openCell (C:=C) (j:=i) le_rfl).notMem_of_mem_left hv
   ⟨v,hb,rfl⟩
 rw[mem_sphere]
 exact le_antisymm v.2 (le_of_not_gt hn)
def jN(n:ℕ)(f:C(e6 C n,Y))
  (g:∀_:RelCWComplex.cell C n,C(aE n,Y)):
  C(e6 C n⊕(Σ _i:RelCWComplex.cell C n,aE n),Y):=
 ⟨Sum.elim f (fun z=>g z.1 z.2),continuous_sum_dom.mpr
   ⟨f.continuous,continuous_sigma (fun i=>(g i).continuous)⟩⟩
omit [CompactSpace X] [RelCWComplex.FiniteType C] in theorem eG (n : ℕ) (f : C(e6 C n,Y))
  (g:∀_:RelCWComplex.cell C n,C(aE n,Y))
  (hg:∀i (v:bo n),g i ⟨v,sphere_subset_closedBall v.2⟩=f (bZ n i v)):
  Function.FactorsThrough (jN n f g) (gX n):=by
 intro a b rI
 have gz:=congrArg Subtype.val rI
 simp only[gX,f7,cH,ContinuousMap.coe_mk]at gz
 cases a with
 | inl a=>
  cases b with
  | inl b=>exact congrArg f (Subtype.ext gz)
  | inr b=>
   change(a:X)=RelCWComplex.map n b.1 b.2 at gz
   have hv:(b.2:Fin n→ℝ)∈sphere 0 1:=
    c0 n b.1 b.2 (gz▸a.2)
   exact(congrArg f (Subtype.ext gz)).trans (hg b.1 ⟨b.2,hv⟩).symm
 | inr a=>
  cases b with
  | inl b=>
   change RelCWComplex.map n a.1 a.2=(b:X)at gz
   have hv:(a.2:Fin n→ℝ)∈sphere 0 1:=
    c0 n a.1 a.2 (gz.symm▸b.2)
   exact(hg a.1 ⟨a.2,hv⟩).trans (congrArg f (Subtype.ext gz))
  | inr b=>
   change RelCWComplex.map n a.1 a.2=RelCWComplex.map n b.1 b.2 at gz
   by_cases ha:(a.2:Fin n→ℝ)∈sphere 0 1
   ·have hb:(b.2:Fin n→ℝ)∈sphere 0 1:=
     c0 n b.1 b.2 (gz▸
      RelCWComplex.cellFrontier_subset_skeletonLT n a.1 ⟨a.2,ha,rfl⟩)
    exact(hg a.1 ⟨a.2,ha⟩).trans
     ((congrArg f (Subtype.ext gz)).trans (hg b.1 ⟨b.2,hb⟩).symm)
   ·have wL:(a.2:Fin n→ℝ)∈ball 0 1:=lt_of_le_of_ne a.2.2 ha
    have hb:(b.2:Fin n→ℝ)∉sphere 0 1:=by
     intro hb
     exact ha (c0 n a.1 a.2 (gz.symm▸
      RelCWComplex.cellFrontier_subset_skeletonLT n b.1 ⟨b.2,hb,rfl⟩))
    have wM:(b.2:Fin n→ℝ)∈ball 0 1:=lt_of_le_of_ne b.2.2 hb
    have hi:a.1=b.1:=by
     by_contra hi
     exact(RelCWComplex.disjoint_openCell_of_ne (C:=C) (by simp[hi]:
      (⟨n,a.1⟩ : Σ n,RelCWComplex.cell C n) ≠ ⟨n,b.1⟩)).notMem_of_mem_left
        ⟨a.2,wL,rfl⟩ ⟨b.2,wM,gz.symm⟩
    rcases a with⟨i,v⟩
    rcases b with⟨j,w⟩
    dsimp at hi
    subst j
    have he:v=w:=Subtype.ext ((RelCWComplex.map n i).injOn
     (by simpa[RelCWComplex.source_eq]using wL)
     (by simpa[RelCWComplex.source_eq]using wM) gz)
    exact congrArg (g i) he
def f8(n:ℕ)(f:C(e6 C n,Y))
  (g:∀_:RelCWComplex.cell C n,C(aE n,Y))
  (hg:∀i (v:bo n),g i ⟨v,sphere_subset_closedBall v.2⟩=f (bZ n i v)):
  C(e6 C (n+1),Y):=
 (dk n).lift (jN n f g) (eG n f g hg)
@[simp] lemma d0 (n : ℕ) (f : C(e6 C n,Y))
  (g:∀_:RelCWComplex.cell C n,C(aE n,Y))
  (hg:∀i (v:bo n),g i ⟨v,sphere_subset_closedBall v.2⟩=f (bZ n i v))
  (x:e6 C n):f8 n f g hg (f7 n x)=f x:=
 DFunLike.congr_fun ((dk n).lift_comp (jN n f g) (eG n f g hg)) (Sum.inl x)
@[simp] lemma fO (n : ℕ) (f : C(e6 C n,Y))
  (g:∀_:RelCWComplex.cell C n,C(aE n,Y))
  (hg:∀i (v:bo n),g i ⟨v,sphere_subset_closedBall v.2⟩=f (bZ n i v))
  (i:RelCWComplex.cell C n)(v:aE n):f8 n f g hg (cH n i v)=g i v:=
 DFunLike.congr_fun ((dk n).lift_comp (jN n f g) (eG n f g hg)) (Sum.inr (⟨i,v⟩:Σ _j:RelCWComplex.cell C n,aE n))
end
end ab.cY
end
section
open scoped unitInterval
open Topology
namespace ab.p4
variable{X Y Z B W:Type*}[TopologicalSpace X][TopologicalSpace Y][TopologicalSpace Z][TopologicalSpace B][TopologicalSpace W]
variable{q:C(Y,B)}{s:C(Z,B)}{b:B}{r:C(W,Y)}{p:C(W,Z)}
section tQ
variable[CompactSpace W][T2Space Z]
lemma tR(p:C(W,Z))(dL:Function.Surjective p)
  (H:C(I×W,W))(zero:∀w,H (0,w)=w)
  (rW:∀w w',p w=p w'→H (1,w)=H (1,w'))
  (vf:∀t w w',p w=p w'→p (H (t,w))=p (H (t,w'))):
  ∃e:ContinuousMap.HomotopyEquiv W Z,e.toFun=p:=by
 have qp:=p.continuous.isClosedMap.isQuotientMap p.continuous dL
 let h:C(W,W):=⟨fun w=>H (1,w),H.continuous.comp
  (continuous_const.prodMk continuous_id)⟩
 have nn:Function.FactorsThrough h p:=fun _ _ he=>rW _ _ he
 let g:=qp.lift h nn
 have hg:g.comp p=h:=qp.lift_comp h nn
 let a:=(ContinuousMap.id I).prodMap p
 have vW:Function.Surjective a:=by
  rintro⟨t,z⟩
  obtain⟨w,rfl⟩:=dL z
  exact⟨(t,w),rfl⟩
 have qa:=a.continuous.isClosedMap.isQuotientMap a.continuous vW
 have wN:Function.FactorsThrough (p.comp H) a:=by
  rintro⟨t,w⟩ ⟨u,v⟩ he
  have ht:t=u:=congrArg Prod.fst he
  subst u
  exact vf t w v (congrArg Prod.snd he)
 let K:=qa.lift (p.comp H) wN
 have hk:∀t w,K (t,p w)=p (H (t,w)):=
  fun t w=>DFunLike.congr_fun (qa.lift_comp (p.comp H) wN) (t,w)
 have lh:(ContinuousMap.id W).Homotopic (g.comp p):=by
  rw[hg]
  exact⟨⟨H,zero,fun _=>rfl⟩⟩
 have rh:(ContinuousMap.id Z).Homotopic (p.comp g):=by
  refine⟨⟨K,?_,?_⟩⟩
  ·intro z
   obtain⟨w,rfl⟩:=dL z
   exact(hk 0 w).trans (congrArg p (zero w))
  ·intro z
   obtain⟨w,rfl⟩:=dL z
   exact(hk 1 w).trans (congrArg p (DFunLike.congr_fun hg w).symm)
 exact⟨⟨p,g,lh.symm,rh.symm⟩,rfl⟩
end tQ
end ab.p4
end
section
open Set Topology Metric
open scoped unitInterval
namespace ab.cY
variable{X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
lemma rX{n:ℕ}(f:C(aE n,Y))(h:C(bo n,C(I,Y)))
  (zero:∀b,h b 0=f (cR.av n b)):
  ∃k:C(aE n,C(I,Y)),(∀v,k v 0=f v)∧
   (∀b,k (cR.av n b)=h b):=by
 let eu:=h.uncurry.comp ContinuousMap.prodSwap
 let K:=cR.b9 f eu zero
 refine⟨(K.comp ContinuousMap.prodSwap).curry,cR.mE f eu zero,?_⟩
 intro b
 apply ContinuousMap.ext
 intro t
 exact cR.je f eu zero t b
variable[T2Space X][CompactSpace X]
lemma kA(C:Set X){D:Set X}
  [RelCWComplex C D][RelCWComplex.FiniteType C](f:C(X,Y))
  (h:C(I×D,Y))(zero:∀d,h (0,d)=f d.val)(n:ℕ):
  ∃g:C(e6 C n,C(I,Y)),(∀x,g x 0=f x.val)∧
   ∀(x:e6 C n) (hx:x.val∈D) (t:I),g x t=h (t,⟨x.val,hx⟩):=by
 induction n with
 | zero=>
  have sN:e6 C 0⊆D:=by
   unfold e6
   rw[Nat.cast_zero,RelCWComplex.skeletonLT_zero_eq_base]
  let r:C(e6 C 0,D):=⟨fun x=>⟨x.val,sN x.property⟩,
   continuous_subtype_val.subtype_mk _⟩
  exact⟨(h.comp ContinuousMap.prodSwap).curry.comp r,
   fun x=>zero (r x),fun _ _ _=>rfl⟩
 | succ n ih=>
  obtain⟨g,g0,gb⟩:=ih
  let dw (i:RelCWComplex.cell C n):C(aE n,Y):=
   ⟨fun v=>f (cH n i v).val,
     f.continuous.comp (continuous_subtype_val.comp (cH n i).continuous)⟩
  let l4 (i:RelCWComplex.cell C n):=g.comp (bZ n i)
  have ct (i:RelCWComplex.cell C n) (b:bo n):
    l4 i b 0=dw i (cR.av n b):=g0 (bZ n i b)
  choose k k0 kb using fun i=>rX (dw i) (l4 i) (ct i)
  have fu (i:RelCWComplex.cell C n) (b:bo n):
    k i ⟨b,sphere_subset_closedBall b.2⟩=g (bZ n i b):=kb i b
  refine⟨f8 n g k fu,?_,?_⟩
  ·intro x
   obtain⟨a,rfl⟩:=cZ n x
   rcases a with y|⟨i,v⟩
   ·exact(DFunLike.congr_fun (d0 n g k fu y) 0).trans (g0 y)
   ·exact(DFunLike.congr_fun (fO n g k fu i v) 0).trans (k0 i v)
  ·intro x hx t
   let y:e6 C n:=⟨x.val,(RelCWComplex.skeletonLT C n).base_subset hx⟩
   exact(DFunLike.congr_fun (d0 n g k fu y) t).trans (gb y hx t)
omit [CompactSpace X]in
lemma p5(C:Set X){D:Set X}[RelCWComplex C D]
  [sR:RelCWComplex.FiniteDimensional C]:∃n:ℕ,C⊆e6 C n:=by
 obtain⟨n,hn⟩:=Filter.eventually_atTop.mp
  sR.eventually_isEmpty_cell
 refine⟨n,?_⟩
 intro x hx
 have w2:D∪⋃m,⋃i:RelCWComplex.cell C m,RelCWComplex.closedCell m i=C:=
  RelCWComplex.union
 rw[←w2]at hx
 rcases hx with hx|hx
 ·exact(RelCWComplex.skeletonLT C n).base_subset hx
 obtain⟨m,hm⟩:=mem_iUnion.mp hx
 obtain⟨i,hi⟩:=mem_iUnion.mp hm
 have lt:m+1≤n:=by
  by_contra! h
  exact(hn m (by omega)).false i
 have le:(m:ℕ∞)+1≤n:=by exact_mod_cast lt
 exact RelCWComplex.skeletonLT_mono le (RelCWComplex.closedCell_subset_skeletonLT m i hi)
lemma kB{D:Set X}[RelCWComplex (univ:Set X) D]
  [RelCWComplex.Finite (univ:Set X)](f:C(X,Y))
  (h:C(I×D,Y))(zero:∀d,h (0,d)=f d.val):
  ∃H:C(I×X,Y),(∀x,H (0,x)=f x)∧∀t (d:D),H (t,d.val)=h (t,d):=by
 obtain⟨n,hn⟩:=p5 (univ:Set X)
 let r:C(X,e6 (univ:Set X) n):=
  ⟨fun x=>⟨x,hn (mem_univ x)⟩,continuous_id.subtype_mk _⟩
 obtain⟨g,g0,gb⟩:=kA univ f h zero n
 exact⟨(g.comp r).uncurry.comp ContinuousMap.prodSwap,fun x=>g0 (r x),
  fun t d=>gb (r d.val) d.property t⟩
end ab.cY
end
section
open scoped unitInterval Topology Topology.Homotopy
open Topology
namespace ab.Topology
variable{N X Y E:Type*}[TopologicalSpace X][TopologicalSpace Y][TopologicalSpace E]
private def ff(t y:I):I:=
 Set.projIcc 0 1 zero_le_one ((1+(t:ℝ))*(y:ℝ)-(t:ℝ)/2)
private lemma oA(y:I):ff 0 y=y:=by
 simp[ff]
private lemma pr(t:I):ff t 0=0:=by
 apply projIcc_eq_zero.mpr
 simp only[Set.Icc.coe_zero,mul_zero]
 linarith[t.2.1]
private lemma p6(t:I):ff t 1=1:=by
 apply projIcc_eq_one.mpr
 simp only[Set.Icc.coe_one,mul_one]
 linarith[t.2.1]
private def gN(t:I)(y:I^N):I^N:=fun i=>ff t (y i)
private lemma gA:Continuous (fun p:I×I^N=>gN p.1 p.2):=
 continuous_pi fun _=>continuous_projIcc.comp (by fun_prop)
private lemma iN(t:I){y:I^N}(hy:y∈Cube.boundary N):
  gN t y∈Cube.boundary N:=by
 obtain⟨i,hi | hi⟩:=hy
 ·exact⟨i,Or.inl (by rw[gN,hi,pr])⟩
 ·exact⟨i,Or.inr (by rw[gN,hi,p6])⟩
private def ia{x:X}(f:Ω^ N X x):Ω^ N X x:=
 ⟨⟨fun y => f (gN 1 y), (map_continuous f).comp
    (gA.comp (continuous_const.prodMk continuous_id))⟩,
   fun _ hy=>GenLoop.boundary f _ (iN _ hy)⟩
private lemma l5{x:X}(f:Ω^ N X x):GenLoop.Homotopic f (ia f):=by
 refine ⟨{ toFun := fun p => f (gN p.1 p.2)
           continuous_toFun:=(map_continuous f).comp gA
           map_zero_left:= ?_
           map_one_left:=fun _=>rfl
           prop':= ?_}⟩
 ·intro y
  exact congrArg f (funext fun i=>oA (y i))
 ·intro t y hy
  exact(GenLoop.boundary f _ (iN _ hy)).trans (GenLoop.boundary f y hy).symm
private def tS(y:I):I:=
 Set.projIcc 0 1 zero_le_one (min (4*(y:ℝ)) (4*(1-(y:ℝ))))
private lemma rY:tS 0=0:=by
 apply projIcc_eq_zero.mpr
 norm_num
private lemma sS:tS 1=0:=by
 apply projIcc_eq_zero.mpr
 norm_num
private lemma q1{y:I}(h:¬(ff 1 y=0∨ff 1 y=1)):
  tS y=1:=by
 simp only[ff,projIcc_eq_zero,projIcc_eq_one,Set.Icc.coe_one,not_or]at h
 apply projIcc_eq_one.mpr
 exact le_min (by linarith[h.1]) (by linarith[h.2])
section Finite
variable[Fintype N]
private def ny(y:I^N):ℝ:=∏i,(tS (y i):ℝ)
private lemma ld:Continuous (@ny N _):=by
 apply continuous_finsetProd
 intro i _
 exact continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))
private lemma m0{y:I^N}(hy:y∈Cube.boundary N):ny y=0:=by
 classical
 obtain⟨i,hi⟩:=hy
 unfold ny
 apply Finset.prod_eq_zero (Finset.mem_univ i)
 rcases hi with h | h<;>simp[h,rY,sS]
private lemma ps{y:I^N}(hy:gN 1 y∉Cube.boundary N):ny y=1:=by
 apply Finset.prod_eq_one
 intro i _
 have hi:¬(ff 1 (y i)=0∨ff 1 (y i)=1):=fun h=>hy ⟨i,h⟩
 rw[q1 hi,Set.Icc.coe_one]
private def iO(t:I)(y:I^N):I:=
 Set.projIcc 0 1 zero_le_one ((t:ℝ)*ny y)
private lemma q2(y:I^N):iO 0 y=0:=by simp[iO]
private lemma p7{y:I^N}(hy:gN 1 y∉Cube.boundary N):iO 1 y=1:=by
 simp[iO,ps hy]
private lemma nA(t:I){y:I^N}(hy:y∈Cube.boundary N):
  iO t y=0:=by simp[iO,m0 hy]
private lemma gY:Continuous (fun p:I×I^N=>iO p.1 p.2):=
 continuous_projIcc.comp ((continuous_subtype_val.comp continuous_fst).mul
  (ld.comp continuous_snd))
lemma kC{y:Y}(u v:Ω^ N Y y){F:C(Y,X)}(hF:F.Nullhomotopic):
  (F.comp u.1).HomotopicRel (F.comp v.1) (Cube.boundary N):=by
 obtain⟨x,⟨H⟩⟩:=hF
 let bW:C(I^N,X):=
  ⟨fun z=>H (iO 1 z,y),H.continuous.comp
    ((gY.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)⟩
 have vk (w:Ω^ N Y y):(F.comp w.1).HomotopicRel bW (Cube.boundary N):=by
  refine((show w.1.HomotopicRel (ia w).1 _ from l5 w).comp_continuousMap F).trans ?_
  refine ⟨{ toFun := fun p => H (iO p.1 p.2, ia w p.2)
            continuous_toFun:=H.continuous.comp
             (gY.prodMk ((map_continuous (ia w)).comp continuous_snd))
            map_zero_left:= ?_
            map_one_left:= ?_
            prop':= ?_}⟩
  ·intro z
   simp only[q2,H.apply_zero]
   rfl
  ·intro z
   change H (iO 1 z,w (gN 1 z))=H (iO 1 z,y)
   by_cases hz:gN 1 z∈Cube.boundary N
   ·rw[GenLoop.boundary w _ hz]
   ·rw[p7 hz,H.apply_one,H.apply_one]
    rfl
  ·intro t z hz
   change H (iO t z,ia w z)=F (ia w z)
   exact(congrArg (fun s=>H (s,ia w z)) (nA t hz)).trans (H.apply_zero _)
 exact(vk u).trans (vk v).symm
end Finite
section uM
variable{p:E→X}(hp:IsCoveringMap p)(S:Set X)
def c1(S:Set X):C(S,X):=⟨Subtype.val,continuous_subtype_val⟩
end uM
lemma fU {F : C(Y, X)} (hF : F.Nullhomotopic) (y : Y)
  (g:FundamentalGroup Y y):FundamentalGroup.map F y g=1:=by
 obtain⟨γ⟩:=g
 let u:=(genLoopEquivOfUnique (Fin 1) (x:=y)).symm γ
 obtain⟨H⟩:=kC u GenLoop.const hF
 have hh : (γ.map F.continuous).Homotopic (Path.refl (F y)) := by
  refine ⟨{ toFun := fun p => H (p.1, fun _ => p.2)
            continuous_toFun:=H.continuous.comp
                (continuous_fst.prodMk (continuous_pi fun _=>continuous_snd))
            map_zero_left:=fun t=>H.apply_zero (fun _=>t)
            map_one_left:=fun t=>H.apply_one (fun _=>t)
            prop':= ?_}⟩
  intro t z hz
  exact H.eq_fst t (show(fun _=>z)∈Cube.boundary (Fin 1)from⟨0,hz⟩)
 exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr hh)
section uN
def b7(C:Set X)[CWComplex C]:Prop:=
 ∀n:ℕ,2<n→IsEmpty (RelCWComplex.cell C n)
lemma b7.b0[T2Space X]{C:Set X}[CWComplex C](h:b7 C)
  (S:CWComplex.Subcomplex C):b7 (S:Set X):=by
 intro n hn
 exact⟨fun j=>(h n hn).false j.val⟩
structure aU where
 bT:Type u
 [q3:TopologicalSpace bT]
 [w3:T2Space bT]
 carrier:Set bT
 [cw:CWComplex carrier]
 la:b7 carrier
instance aU.iT (A:aU):TopologicalSpace A.bT:=A.q3
instance aU.iH(A:aU):T2Space A.bT:=A.w3
instance aU.iC (A:aU):CWComplex A.carrier:=A.cw
def aU.cell(B:aU){n:ℕ}(j:RelCWComplex.cell B.carrier n):Set B.carrier:=
 {x | x.val∈CWComplex.openCell (C:=B.carrier) n j}
def gB(p:C(E,X)):Prop:=
 IsCoveringMap p∧Function.Surjective p∧PathConnectedSpace E∧
 ∃D:ℤ→(E≃ₜ E),(∀a,D 0 a=a)∧
  (∀m n a,D (m+n) a=D m (D n a))∧(∀n a,p (D n a)=p a)∧
  ∀a b,p a=p b→∃! n,D n a=b
def d1(G:Type*)[Group G]:Prop:=
 ∃q:G→*Multiplicative ℤ,Function.Surjective q
lemma eZ{F:C(Y,X)}(hF:F.Nullhomotopic)
  {y:Y}{x:X}(he:F y=x)(g:FundamentalGroup Y y):
  FundamentalGroup.mapOfEq F he g=1:=by
 subst x
 obtain⟨γ⟩:=g
 change FundamentalGroup.mapOfEq F rfl (FundamentalGroup.fromPath (.mk γ))=1
 rw[FundamentalGroup.mapOfEq_apply]
 exact fU hF y (FundamentalGroup.fromPath (.mk γ))
end uN
section pv
def km{E:Type u}[TopologicalSpace E][T2Space E]
  [CWComplex (Set.univ:Set E)](vX:b7 (Set.univ:Set E))
  (T:CWComplex.Subcomplex (Set.univ:Set E)):aU.{u}:=
 {bT:=E,carrier:=(T:Set E),la:=vX.b0 T}
end pv
end ab.Topology
end
section
open Topology
namespace ab.Topology
variable{A B D:aU.{u}}{P:Type v}[TopologicalSpace P]
namespace aU
abbrev dv (A:aU):=Σ n,RelCWComplex.cell A.carrier n
def uO(A:aU)(j:A.dv):Set A.carrier:=A.cell j.2
lemma jf(x:A.carrier):∃j:A.dv,x∈A.uO j:=by
 have hx:x.val∈⋃n,⋃j,RelCWComplex.openCell (C:=A.carrier) n j:=by
  rw[CWComplex.iUnion_openCell_eq_complex]
  exact x.property
 obtain⟨n,hn⟩:=Set.mem_iUnion.mp hx
 obtain⟨j,hj⟩:=Set.mem_iUnion.mp hn
 exact⟨⟨n,j⟩,hj⟩
lemma p8{x:A.carrier}{j k:A.dv}(hj:x∈A.uO j)
  (hk:x∈A.uO k):j=k:=
 RelCWComplex.eq_of_not_disjoint_openCell (Set.not_disjoint_iff.mpr ⟨x.val,hj,hk⟩)
end aU
lemma gB.q4{X E:Type*}[TopologicalSpace X][TopologicalSpace E]
  {p:C(E,X)}(hp:gB p)(s:C(X,E))(hs:∀x,p (s x)=x):False:=by
 obtain⟨hc,-,hE,D,h0,-,hD,hu⟩:=hp
 let:PathConnectedSpace E:=hE
 let e:=Classical.arbitrary E
 have w4:(s∘p:E→E)=id:=by
  apply hc.eq_of_comp_eq (s.continuous.comp p.continuous) continuous_id _ (s (p e))
  ·exact congrArg s (hs _)
  ·exact funext fun a=>hs (p a)
 have he (a:E):s (p a)=a:=congr_fun w4 a
 have hz:D 1 e=e:=by
  calc D 1 e=s (p (D 1 e)):=(he _).symm
     _=s (p e):=congrArg s (hD 1 e)
     _=e:=he e
 exact one_ne_zero ((hu e e rfl).unique hz (h0 e))
lemma gC{G:Type*}[Group G](h:¬d1 G)
  (χ:G→*Multiplicative ℤ)(g:G):χ g=1:=by
 by_contra hg
 have:Nontrivial χ.range:=⟨χ.rangeRestrict g,1,
  fun he=>hg (congrArg (fun z:χ.range=>z.val) he)⟩
 obtain⟨e⟩:=LinearOrderedCommGroup.isCyclic_iff_nonempty_equiv_int.mp
  (inferInstance:IsCyclic χ.range)
 exact h ⟨e.toMulEquiv.toMonoidHom.comp χ.rangeRestrict,
  e.surjective.comp χ.rangeRestrict_surjective⟩
end ab.Topology
end
namespace dz
section
open Classical Set Metric Topology
namespace af.aK
abbrev aE (n:ℕ):=closedBall (0:Fin n→ℝ) 1
def ca(n:ℕ):aE n:=⟨0,by simp⟩
variable{X E:Type*}[TopologicalSpace X][TopologicalSpace E]
variable[CWComplex (univ:Set X)]{p:E→X}(cov:IsCoveringMap p)
abbrev Cell (n:ℕ):=Topology.RelCWComplex.cell (univ:Set X) n
def a6{n:ℕ}(i:Cell (X:=X) n):C(aE n,X):=
 ⟨fun z=>Topology.RelCWComplex.map n i z.val,
   continuousOn_iff_continuous_domRestrict.mp (Topology.RelCWComplex.continuousOn n i)⟩
end af.aK
namespace af.aK
open Classical
variable{X E:Type*}[TopologicalSpace X][TopologicalSpace E]
variable[CWComplex (univ:Set X)][T2Space X]
abbrev rZ (X:Type*) [TopologicalSpace X] [CWComplex (univ:Set X)]:=
 Σ c:(Σ n,RelCWComplex.cell (univ:Set X) n),aE c.1
def eH:rZ X→X:=fun c=>a6 c.1.2 c.2
omit [T2Space X]in
lemma fP:Continuous (eH (X:=X)):=
 continuous_sigma fun c=>(a6 (X:=X) c.2).continuous
omit [T2Space X]in
lemma dG:Function.Surjective (eH (X:=X)):=by
 intro x
 have hx:x∈⋃(n:ℕ) (i:RelCWComplex.cell (univ:Set X) n),
   RelCWComplex.closedCell n i:=by rw[CWComplex.union];trivial
 obtain⟨n,i,z,hz,rfl⟩:=by simpa only[Set.mem_iUnion,RelCWComplex.closedCell,Set.mem_image]using hx
 exact⟨⟨⟨n,i⟩,⟨z,hz⟩⟩,rfl⟩
lemma dR:IsQuotientMap (eH (X:=X)):=by
 apply isQuotientMap_iff_isClosed.mpr
 refine⟨dG,fun A=>⟨fun h=>h.preimage fP,?_⟩⟩
 intro hA
 apply(CWComplex.closed (univ:Set X) A (Set.subset_univ A)).mpr
 intro n i
 have hD:IsClosed ((a6 (X:=X) i) ⁻¹' A):=
  hA.preimage (continuous_sigmaMk (i:=(⟨n,i⟩:Σ n,RelCWComplex.cell (univ:Set X) n)))
 have sT:IsCompact ((a6 (X:=X) i) ⁻¹' A):=hD.isCompact
 have he:a6 i '' (a6 i ⁻¹' A)=A∩RelCWComplex.closedCell n i:=by
  ext x
  constructor
  ·rintro⟨z,hz,rfl⟩
   exact⟨hz,z.val,z.property,rfl⟩
  ·rintro⟨hx,z,hz,rfl⟩
   exact⟨⟨z,hz⟩,hx,rfl⟩
 rw[←he]
 exact(sT.image (a6 i).continuous).isClosed
end af.aK
end
end dz
section
open Set Metric Topology
namespace ab.Topology
namespace aU
variable{A:aU.{u}}{n:ℕ}
def ah(A:aU){n:ℕ}(i:RelCWComplex.cell A.carrier n)(z:Fin n→ℝ):
  A.carrier:=by
 classical
 exact if h:RelCWComplex.map n i z∈A.carrier then⟨_,h⟩
  else⟨_,RelCWComplex.openCell_subset_complex n i (RelCWComplex.map_zero_mem_openCell n i)⟩
lemma e7(i:RelCWComplex.cell A.carrier n){z:Fin n→ℝ}
  (hz:z∈closedBall 0 1):(A.ah i z).val=RelCWComplex.map n i z:=by
 have hh:=RelCWComplex.closedCell_subset_complex n i ⟨z,hz,rfl⟩
 simp[ah,hh]
def dS(A:aU){n:ℕ}(i:RelCWComplex.cell A.carrier n):
  PartialEquiv (Fin n→ℝ) A.carrier where
 toFun:=A.ah i
 invFun x:=(RelCWComplex.map n i).symm x.val
 source:=ball 0 1
 target:=A.cell i
 map_source':=by
  intro z hz
  exact⟨z,hz,(e7 i (ball_subset_closedBall hz)).symm⟩
 map_target':=by
  rintro x ⟨z,hz,he⟩
  rw[←he,(RelCWComplex.map n i).left_inv (by rwa[RelCWComplex.source_eq])]
  exact hz
 left_inv':=by
  intro z hz
  rw[e7 i (ball_subset_closedBall hz)]
  exact(RelCWComplex.map n i).left_inv (by rwa[RelCWComplex.source_eq])
 right_inv':=by
  rintro x ⟨z,hz,he⟩
  rw[←he,(RelCWComplex.map n i).left_inv (by rwa[RelCWComplex.source_eq])]
  exact Subtype.ext ((e7 i (ball_subset_closedBall hz)).trans he)
lemma f9(i:RelCWComplex.cell A.carrier n):
  A.dS i '' ball 0 1=A.cell i:=
 (A.dS i).image_source_eq_target
lemma er(i:RelCWComplex.cell A.carrier n)(x:A.carrier):
  x∈A.dS i '' closedBall 0 1↔x.val∈RelCWComplex.closedCell n i:=by
 constructor
 ·rintro⟨z,hz,rfl⟩
  exact⟨z,hz,(e7 i hz).symm⟩
 ·rintro⟨z,hz,he⟩
  exact⟨z,hz,Subtype.ext ((e7 i hz).trans he)⟩
namespace SI
scoped instance _root_.ab.Topology.aU.aF (A:aU):CWComplex (Set.univ:Set A.carrier) where
 cell:=RelCWComplex.cell A.carrier
 map:=fun _ i=>A.dS i
 source_eq:=fun _ _=>rfl
 continuousOn:=by
  intro n i
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply IsInducing.subtypeVal.continuous_iff.mpr
  have h:=(RelCWComplex.continuousOn n i).domRestrict
  convert! h using 1
  exact funext fun y=>e7 i y.property
 continuousOn_symm:=by
  intro n i
  apply(RelCWComplex.continuousOn_symm n i).comp continuous_subtype_val.continuousOn
  rintro x ⟨z,hz,he⟩
  rw[←he]
  exact(RelCWComplex.map n i).map_source (by rwa[RelCWComplex.source_eq])
 pairwiseDisjoint':=by
  intro i _ j _ vl
  change Disjoint (A.dS i.2 '' ball 0 1) (A.dS j.2 '' ball 0 1)
  rw[f9,f9]
  exact Set.disjoint_left.mpr fun x hi hj=>vl (aU.p8 (x:=x) (j:=i) (k:=j) hi hj)
 mapsTo':=by
  intro n i
  obtain⟨J,hJ⟩:=CWComplex.mapsTo' n i
  refine⟨J,fun z hz=> ?_⟩
  have hh:=hJ hz
  obtain⟨m,hm,j,hj,vY⟩:=by simpa only[Set.mem_iUnion]using hh
  refine Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr ⟨hm,Set.mem_iUnion.mpr
   ⟨j,Set.mem_iUnion.mpr ⟨hj,(er j _).mpr ?_⟩⟩⟩⟩
  change(A.ah i z).val∈RelCWComplex.closedCell (C:=A.carrier) m j
  rw[e7 i (sphere_subset_closedBall hz)]
  exact vY
 closed':=by
  intro K _ hK
  have hu:IsClosed (Subtype.val '' K:Set A.bT):=by
   apply(CWComplex.closed A.carrier _ (by rintro _ ⟨x,_,rfl⟩;exact x.property)).mpr
   intro n i
   have hh:=(RelCWComplex.isClosed (C:=A.carrier)).isClosedMap_subtype_val _ (hK n i)
   have he:Subtype.val '' (K∩A.dS i '' closedBall 0 1)=
     Subtype.val '' K∩RelCWComplex.closedCell n i:=by
    ext z
    constructor
    ·rintro⟨x,⟨hx,hy⟩,rfl⟩
     exact⟨⟨x,hx,rfl⟩,(er i _).mp hy⟩
    ·rintro⟨⟨x,hx,rfl⟩,hy⟩
     exact⟨x,⟨hx,(er i _).mpr hy⟩,rfl⟩
   rw[←he]
   exact hh
  simpa only[Set.preimage_image_eq _ Subtype.val_injective]using
   hu.preimage (continuous_subtype_val:Continuous (Subtype.val:A.carrier→A.bT))
 union':=by
  apply Set.eq_univ_of_forall
  intro x
  obtain⟨⟨n,i⟩,hi⟩:=jf x
  exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr
   ⟨i,(er i _).mpr (RelCWComplex.openCell_subset_closedCell _ _ hi)⟩⟩
end SI
@[simp] lemma gD (i : RelCWComplex.cell A.carrier n) :
  letI:=A.aF
  RelCWComplex.openCell (C:=(Set.univ:Set A.carrier)) n i=A.cell i:=
 f9 i
end aU
open dz.af.aK
def gE(A:aU.{u}):Prop:=
 ∀(x:A.carrier) (χ:FundamentalGroup A.carrier x→*Multiplicative ℤ),
  Function.Surjective χ→
  ∃ (E : Type u) (_ : TopologicalSpace E) (p : C(E,A.carrier)), gB p ∧
     ∃(e:E) (he:p e=x),χ.ker=(FundamentalGroup.mapOfEq p he).range
end ab.Topology
end
section
open Set Topology
open scoped unitInterval
namespace ab.Topology
def b1(X:Type*)[TopologicalSpace X]:Prop:=
 ∀x:X,∃U:Set X,IsOpen U∧x∈U∧IsPathConnected U∧
  ∀{y:X} (a b:Path x y),Set.range a⊆U→Set.range b⊆U→a.Homotopic b
namespace dm
structure dT (X:Type*)[TopologicalSpace X]where
 val:∀{a b:X},Path a b→ℤ
 zero:∀a,val (Path.refl a)=0
 add:∀{a b c} (p:Path a b) (q:Path b c),val (p.trans q)=val p+val q
 tI:∀{a b} {p q:Path a b},p.Homotopic q→val p=val q
variable{X:Type u}[TopologicalSpace X]{x:X}
section tT
open Path.Homotopic.Quotient
variable[PathConnectedSpace X](χ:FundamentalGroup X x→*Multiplicative ℤ)
def nB(x y:X):Path.Homotopic.Quotient x y:=by
 classical
 exact if h:x=y then h▸Path.Homotopic.Quotient.refl x
  else Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y)
private lemma p9(x:X):nB x x=Path.Homotopic.Quotient.refl x:=by
 simp[nB]
def b8{a b:X}(x:X)(p:Path a b):Path.Homotopic.Quotient x x:=
 ((nB x a).trans (.mk p)).trans (nB x b).symm
lemma sU{a b c:X}(x:X)(p:Path a b)(q:Path b c):
  b8 x (p.trans q)=(b8 x p).trans (b8 x q):=by
 simp only[b8,mk_trans,trans_assoc]
 rw[←trans_assoc (nB x b).symm,symm_trans,refl_trans]
def bx:dT X where
 val p:=(χ (FundamentalGroup.fromPath (b8 x p))).toAdd
 zero a:=by
  simp only[b8,mk_refl,trans_refl,trans_symm]
  change(χ 1).toAdd=0
  rw[map_one]
  rfl
 add p q:=by
  rw[sU]
  change(χ (FundamentalGroup.fromPath (b8 x q)*
   FundamentalGroup.fromPath (b8 x p))).toAdd=_
  rw[map_mul,mul_comm]
  rfl
 tI:=by
  intro a b p q h
  simp only[b8,Path.Homotopic.Quotient.eq.mpr h]
lemma jg(p:Path x x):
  (bx χ).val p=(χ (FundamentalGroup.fromPath (.mk p))).toAdd:=by
 have h:=trans_symm (Path.Homotopic.Quotient.refl x)
 rw[refl_trans]at h
 simp only[bx,b8,p9,refl_trans,h,trans_refl]
end tT
structure b2(w:dT X)where
 a7:X
 num:ℤ
lemma b2.ext{w:dT X}:∀{x y:b2 w},x.a7=y.a7→x.num=y.num→x=y
 | ⟨_,_⟩,⟨_,_⟩,rfl,rfl=>rfl
variable{w:dT X}
def qb(z:b2 w){y:X}(p:Path z.a7 y):b2 w:=⟨y,z.num+w.val p⟩
instance(w:dT X):TopologicalSpace (b2 w) where
 IsOpen S:=∀z∈S,∃U:Set X,IsOpen U∧z.a7∈U∧
  ∀{y:X} (p:Path z.a7 y),Set.range p⊆U→qb z p∈S
 isOpen_univ:=fun _ _=>⟨univ,isOpen_univ,trivial,fun _ _=>trivial⟩
 isOpen_inter:=by
  intro S T hs ht z hz
  obtain⟨U,hu,tU,ha⟩:=hs z hz.1
  obtain⟨V,hv,vg,hb⟩:=ht z hz.2
  exact⟨U∩V,hu.inter hv,⟨tU,vg⟩,fun p h=>
   ⟨ha p (h.trans inter_subset_left),hb p (h.trans inter_subset_right)⟩⟩
 isOpen_sUnion:=by
  intro S hs z hz
  obtain⟨U,hu,hz⟩:=Set.mem_sUnion.mp hz
  obtain⟨V,hv,vg,h⟩:=hs U hu z hz
  exact⟨V,hv,vg,fun p hp=>Set.mem_sUnion.mpr ⟨U,hu,h p hp⟩⟩
lemma dn{S:Set (b2 w)}:IsOpen S↔
  ∀z∈S,∃U:Set X,IsOpen U∧z.a7∈U∧
   ∀{y:X} (p:Path z.a7 y),Set.range p⊆U→qb z p∈S:=Iff.rfl
def bf(w:dT X):C(b2 w,X):=
 ⟨b2.a7,continuous_def.mpr fun U hU=>dn.mpr fun _ hz=>
   ⟨U,hU,hz,fun p h=>h p.target_mem_range⟩⟩
lemma r0[LocallyPathConnectedSpace X](w:dT X):IsOpenMap (bf w):=by
 intro S hs
 rw[isOpen_iff_mem_nhds]
 rintro _ ⟨z,hz,rfl⟩
 obtain⟨U,hu,tU,h⟩:=dn.mp hs z hz
 obtain⟨V,⟨hv,vg,uu⟩,vm⟩:=(isOpen_isPathConnected_basis z.a7).mem_iff.mp
  (hu.mem_nhds tU)
 refine Filter.mem_of_superset (hv.mem_nhds vg) ?_
 intro y hy
 let j:=uu.joinedIn z.a7 vg y hy
 exact⟨_,h j.somePath (by rintro _ ⟨t,rfl⟩;exact vm (j.somePath_mem t)),rfl⟩
def uv(w:dT X)(x:X)(U:Set X)(n:ℤ):Set (b2 w):=
 {z | ∃p:Path x z.a7,Set.range p⊆U∧z.num=n+w.val p}
lemma q5{U:Set X}(hU:IsOpen U)(x:X)(n:ℤ):IsOpen (uv w x U n):=by
 apply dn.mpr
 rintro z ⟨p,hp,hn⟩
 refine⟨U,hU,hp p.target_mem_range,?_⟩
 intro y q hq
 have h:Set.range (p.trans q)⊆U:=by
  rw[Path.trans_range]
  exact Set.union_subset hp hq
 refine⟨p.trans q,h,?_⟩
 change z.num+w.val q=n+w.val (p.trans q)
 rw[hn,w.add,add_assoc]
lemma qc [LocallyPathConnectedSpace X](lf:b1 X)(w:dT X):
  IsCoveringMap (bf w):=by
 intro x
 obtain⟨U,hu,hx,uu,uw⟩:=lf x
 let S:=uv w x U
 have ux (i:ℤ):(S i).SurjOn (bf w) U:=by
  intro y hy
  let j:=uu.joinedIn x hx y hy
  exact⟨⟨y,i+w.val j.somePath⟩,
   ⟨j.somePath,by rintro _ ⟨t,rfl⟩;exact j.somePath_mem t,rfl⟩,rfl⟩
 have inj (i:ℤ):(S i).InjOn (bf w):=by
  rintro⟨a,m⟩ ⟨p,hp,hm⟩ ⟨b,n⟩ ⟨q,hq,hn⟩ rI
  change a=b at rI
  subst b
  exact b2.ext rfl (hm.trans ((congrArg (i+·) (w.tI (uw p q hp hq))).trans hn.symm))
 have oB:Pairwise (Function.onFun Disjoint S):=by
  intro i j vl
  apply Set.disjoint_left.mpr
  rintro z ⟨p,hp,hi⟩ ⟨q,hq,hj⟩
  rw[w.tI (uw p q hp hq)]at hi
  exact vl (add_right_cancel (hi.symm.trans hj))
 have vZ:bf w ⁻¹' U⊆⋃i,S i:=by
  intro z hz
  let j:=uu.joinedIn x hx z.a7 hz
  exact Set.mem_iUnion.mpr ⟨z.num-w.val j.somePath,j.somePath,
   by rintro _ ⟨t,rfl⟩;exact j.somePath_mem t,(sub_add_cancel _ _).symm⟩
 have op (i:ℤ) {V:Set X} (hv:V⊆U):IsOpen V↔IsOpen (bf w ⁻¹' V∩S i):=by
  refine⟨fun h=>(h.preimage (bf w).continuous).inter (q5 hu x i),fun h=> ?_⟩
  have hh:=r0 w _ h
  rwa[Set.image_preimage_inter,Set.inter_eq_left.mpr (hv.trans (ux i))]at hh
 let:Nonempty (X→b2 w):=⟨fun y=>⟨y,0⟩⟩
 refine(IsEvenlyCovered.of_trivialization (t:=
  IsOpen.trivializationDiscrete S U hu op inj ux oB vZ) ?_).to_isEvenlyCovered_preimage
 rw[IsOpen.trivializationDiscrete_baseSet]
 exact hx
private lemma sV{a b a' b':X}(γ:Path a b)(ha:a'=a)(hb:b'=b):
  w.val (γ.cast ha hb)=w.val γ:=by subst a' b';rfl
section v3
local instance tJ:ContractibleSpace I:=
 (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,left_mem_Icc.mpr zero_le_one⟩
local instance v5:LocallyPathConnectedSpace I:=
 Convex.locallyPathConnectedSpace ℝ (convex_Icc (0:ℝ) 1)
def q6(γ:C(I,X))(t:I):Path (γ 0) (γ t):=
 (PathConnectedSpace.somePath 0 t).map γ.continuous
def gZ(w:dT X)(γ:C(I,X))(m:ℤ)(t:I):b2 w:=
 ⟨γ t,m+w.val (q6 γ t)⟩
lemma l6(w:dT X)(γ:C(I,X))(m:ℤ):
  Continuous (gZ w γ m):=by
 apply continuous_def.mpr
 intro S hs
 rw[isOpen_iff_mem_nhds]
 intro t ht
 obtain⟨U,hu,tU,h⟩:=dn.mp hs (gZ w γ m t) ht
 obtain⟨V,⟨hv,wO,uu⟩,vm⟩:=(isOpen_isPathConnected_basis t).mem_iff.mp
  ((hu.preimage γ.continuous).mem_nhds (show t∈γ ⁻¹' U from tU))
 refine Filter.mem_of_superset (hv.mem_nhds wO) ?_
 intro r hr
 let j:=uu.joinedIn t wO r hr
 let q:=j.somePath.map γ.continuous
 have hq:Set.range q⊆U:=by
  rintro _ ⟨s,rfl⟩
  exact vm (j.somePath_mem s)
 have he:w.val (q6 γ r)=w.val (q6 γ t)+w.val q:=by
  have hh:=w.tI ((SimplyConnectedSpace.paths_homotopic
   (PathConnectedSpace.somePath 0 r) ((PathConnectedSpace.somePath 0 t).trans j.somePath)).map γ)
  rw[Path.map_trans,w.add]at hh
  exact hh
 have hz:gZ w γ m r=qb (gZ w γ m t) q:=by
  refine b2.ext rfl ?_
  change m+w.val (q6 γ r)=m+w.val (q6 γ t)+w.val q
  rw[he,add_assoc]
 exact(show gZ w γ m r∈S from hz.symm▸h q hq)
lemma qd{a b:X}(w:dT X)(γ:Path a b)(m:ℤ):
  gZ w γ.toContinuousMap m 0=⟨a,m⟩:=by
 have hh:=w.tI ((SimplyConnectedSpace.paths_homotopic
  (PathConnectedSpace.somePath (0:I) 0) (Path.refl 0)).map γ.toContinuousMap)
 have he:w.val (q6 γ.toContinuousMap 0)=0:=hh.trans (w.zero (γ 0))
 exact b2.ext γ.source ((congrArg (m+·) he).trans (add_zero _))
lemma r2{a b:X}(w:dT X)(γ:Path a b)(m:ℤ):
  gZ w γ.toContinuousMap m 1=⟨b,m+w.val γ⟩:=by
 let uP:Path (0:I) 1:=⟨ContinuousMap.id _,rfl,rfl⟩
 have hh:=w.tI ((SimplyConnectedSpace.paths_homotopic
  (PathConnectedSpace.somePath (0:I) 1) uP).map γ.toContinuousMap)
 have he:w.val (q6 γ.toContinuousMap 1)=w.val γ:=
  hh.trans (sV γ γ.source γ.target)
 exact b2.ext γ.target (congrArg (m+·) he)
def lift(w:dT X){a b:X}(γ:Path a b)(m:ℤ):
  Path (⟨a,m⟩:b2 w) ⟨b,m+w.val γ⟩:=
 ⟨⟨gZ w γ.toContinuousMap m,l6 ..⟩,qd ..,r2 ..⟩
end v3
def e8(w:dT X)(k:ℤ)(z:b2 w):b2 w:=⟨z.a7,k+z.num⟩
lemma fv(w:dT X)(k:ℤ):Continuous (e8 w k):=by
 apply continuous_def.mpr
 intro S hs
 apply dn.mpr
 intro z hz
 obtain⟨U,hu,tU,h⟩:=dn.mp hs (e8 w k z) hz
 refine⟨U,hu,tU,?_⟩
 intro y p hp
 change e8 w k (qb z p)∈S
 have he:e8 w k (qb z p)=qb (e8 w k z) p:=
  b2.ext rfl (add_assoc _ _ _).symm
 rw[he]
 exact h p hp
def vn(w:dT X)(k:ℤ):b2 w≃ₜ b2 w where
 toFun:=e8 w k
 invFun:=e8 w (-k)
 left_inv z:=b2.ext rfl (neg_add_cancel_left k z.num)
 right_inv z:=b2.ext rfl (add_neg_cancel_left k z.num)
 continuous_toFun:=fv w k
 continuous_invFun:=fv w (-k)
lemma qe{z z':b2 w}(h:z.a7=z'.a7):∃! k:ℤ,vn w k z=z':=by
 refine⟨z'.num-z.num,b2.ext h (sub_add_cancel _ _),?_⟩
 intro k hk
 exact eq_sub_iff_add_eq.mpr (congrArg b2.num hk)
section r3
variable[PathConnectedSpace X](χ:FundamentalGroup X x→*Multiplicative ℤ)
lemma j0(tV:Function.Surjective χ):PathConnectedSpace (b2 (bx χ)):=by
 let w:=bx χ
 let vo:b2 w:=⟨x,0⟩
 have q7 (z:b2 w):Joined vo z:=by
  let p:Path x z.a7:=PathConnectedSpace.somePath _ _
  obtain⟨⟨γ⟩,v7⟩:=tV (Multiplicative.ofAdd (z.num-w.val p))
  have hg:w.val γ=z.num-w.val p:=(jg χ γ).trans
   (congrArg Multiplicative.toAdd v7)
  have he:(⟨z.a7,0+w.val (γ.trans p)⟩:b2 w)=z:=by
   refine b2.ext rfl ?_
   rw[w.add,hg,zero_add,sub_add_cancel]
  exact⟨(lift w (γ.trans p) 0).cast rfl he.symm⟩
 exact⟨⟨vo⟩,fun a b=>(q7 a).symm.trans (q7 b)⟩
lemma ib[LocallyPathConnectedSpace X](lf:b1 X)(tV:Function.Surjective χ):
  gB (bf (bx χ)):=
 ⟨qc lf _,fun y=>⟨⟨y,0⟩,rfl⟩,j0 χ tV,vn _,
   fun z=>b2.ext rfl (zero_add z.num),
   fun m n z=>b2.ext rfl (add_assoc m n z.num),
   fun _ _=>rfl,fun _ _=>qe⟩
lemma sW[LocallyPathConnectedSpace X](lf:b1 X):
  χ.ker=(FundamentalGroup.map (bf (bx χ)) ⟨x,0⟩).range:=by
 let w:=bx χ
 let o:b2 w:=⟨x,0⟩
 have hc:=qc lf w
 apply le_antisymm
 ·rintro⟨γ⟩ v7
  have hg:w.val γ=0:=(jg χ γ).trans
   (congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp v7))
  have he:o=⟨x,0+w.val γ⟩:=b2.ext rfl (by rw[hg,add_zero])
  exact⟨FundamentalGroup.fromPath (.mk ((lift w γ 0).cast rfl he)),rfl⟩
 ·rintro _ ⟨⟨δ⟩,rfl⟩
  let γ:Path x x:=δ.map (bf w).continuous
  let L:=lift w γ 0
  have he:(L:I→b2 w)=δ:=
   hc.eq_of_comp_eq L.continuous δ.continuous rfl 0 (L.source.trans δ.source.symm)
  have ht:(⟨x,0+w.val γ⟩:b2 w)=o:=
   L.target.symm.trans ((congr_fun he 1).trans δ.target)
  have hz:w.val γ=0:=(zero_add _).symm.trans (congrArg b2.num ht)
  apply MonoidHom.mem_ker.mpr
  exact congrArg Multiplicative.ofAdd ((jg χ γ).symm.trans hz)
lemma r4[LocallyPathConnectedSpace X](lf:b1 X):
  χ.ker=(FundamentalGroup.mapOfEq (bf (bx χ)) (x:=⟨x,0⟩) (y:=x) rfl).range:=by
 have he:FundamentalGroup.mapOfEq (bf (bx χ)) (x:=⟨x,0⟩) (y:=x) rfl=
   FundamentalGroup.map (bf (bx χ)) ⟨x,0⟩:=by
  apply MonoidHom.ext
  rintro⟨γ⟩
  exact FundamentalGroup.mapOfEq_apply (bf (bx χ)) (x:=⟨x,0⟩) rfl
   (FundamentalGroup.fromPath (.mk γ))
 rw[he]
 exact sW χ lf
end r3
end dm
lemma gw(A:aU)[ConnectedSpace A.carrier]
  [LocallyPathConnectedSpace A.carrier](lf:b1 A.carrier):
  gE A:=by
 let:PathConnectedSpace A.carrier:= .of_locallyPathConnectedSpace
 intro x χ tV
 exact⟨dm.b2 (dm.bx χ),inferInstance,
  dm.bf _,dm.ib χ lf tV,⟨x,0⟩,rfl,
  dm.r4 χ lf⟩
end ab.Topology
end
namespace dz
section
open Classical Set Metric Topology
namespace af.aQ
open Classical Set Metric Topology
open aK
variable{X:Type u}[TopologicalSpace X]{J:Type v}{n:ℕ}
structure ar(X:Type u)[TopologicalSpace X](J:Type v)(n:ℕ)where
 aL:Set X
 c2:IsClosed aL
 ah:J→C(aE n,X)
 boundary:∀j (z:aE n), ‖z.val‖ =1→ah j z∈aL
 bJ:∀j (z:aE n), ‖z.val‖ <1→ah j z∉aL
 bG:∀j k (z w:aE n), ‖z.val‖ <1→ ‖w.val‖ <1→
  ah j z=ah k w→j=k∧z=w
 aG:IsQuotientMap (Sum.elim (Subtype.val:aL→X)
  (fun p:Σ _:J,aE n=>ah p.1 p.2))
namespace ar
variable(a:ar X J n)
abbrev kn:=a.aL⊕(Σ _:J,aE n)
def q:a.kn→X:=Sum.elim Subtype.val (fun p=>a.ah p.1 p.2)
def cI:a.kn→ℝ:=Sum.elim (fun _=>1) (fun p=> ‖p.2.val‖)
@[simp] lemma bz(z:aE n): ‖z.val‖ ≤1:=by
 simpa only[mem_closedBall,dist_zero_right]using z.property
lemma e3 (p r : a.kn) (h : a.q p = a.q r) :
  a.cI p=a.cI r:=by
 cases p with
 | inl x=>
  cases r with
  | inl y=>rfl
  | inr p=>
   change x.val=a.ah p.1 p.2 at h
   change(1:ℝ)= ‖p.2.val‖
   apply le_antisymm _ (bz p.2)
   by_contra hn
   exact a.bJ p.1 p.2 (lt_of_not_ge hn) (h▸x.property)
 | inr p=>
  cases r with
  | inl x=>
   change a.ah p.1 p.2=x.val at h
   change ‖p.2.val‖ =1
   apply le_antisymm (bz p.2)
   by_contra hn
   exact a.bJ p.1 p.2 (lt_of_not_ge hn) (h.symm▸x.property)
  | inr r=>
   change a.ah p.1 p.2=a.ah r.1 r.2 at h
   change ‖p.2.val‖ = ‖r.2.val‖
   by_cases hp: ‖p.2.val‖ <1
   ·have hr: ‖r.2.val‖ <1:=by
          by_contra hr
          have w5: ‖r.2.val‖ =1:=le_antisymm (bz r.2) (le_of_not_gt hr)
          exact a.bJ p.1 p.2 hp (h.symm▸a.boundary r.1 r.2 w5)
    exact congrArg (fun z:aE n=> ‖z.val‖) (a.bG p.1 r.1 p.2 r.2 hp hr h).2
   ·have wP: ‖p.2.val‖ =1:=le_antisymm (bz p.2) (le_of_not_gt hp)
    have hr:¬ ‖r.2.val‖ <1:=fun hr=>
          a.bJ r.1 r.2 hr (h▸a.boundary p.1 p.2 wP)
    exact wP.trans (le_antisymm (bz r.2) (le_of_not_gt hr)).symm
def jh(x:X):a.kn:=(a.aG.surjective x).choose
@[simp] lemma l7(x:X):a.q (a.jh x)=x:=
 (a.aG.surjective x).choose_spec
def d7(x:X):ℝ:=a.cI (a.jh x)
@[simp] lemma fw(p:a.kn):a.d7 (a.q p)=a.cI p:=
 a.e3 _ _ (a.l7 _)
lemma i1:Continuous a.cI:=by
 apply Continuous.sumElim continuous_const
 exact continuous_sigma (fun _=>continuous_norm.comp continuous_subtype_val)
lemma gF:Continuous a.d7:=by
 apply a.aG.continuous_iff.mpr
 change Continuous (a.d7∘a.q)
 simpa only[Function.comp_def,a.fw]using a.i1
@[simp] lemma ic(x:a.aL):a.d7 x.val=1:=a.fw (.inl x)
@[simp] lemma c3(j:J)(z:aE n):a.d7 (a.ah j z)= ‖z.val‖ :=
 a.fw (.inr ⟨j,z⟩)
lemma gG(x:X):a.d7 x=1↔x∈a.aL:=by
 constructor
 ·intro h
  obtain⟨p,rfl⟩:=a.aG.surjective x
  change a.d7 (a.q p)=1 at h
  rw[a.fw]at h
  cases p with
  | inl y=>exact y.property
  | inr p=>exact a.boundary p.1 p.2 h
 ·intro h
  exact a.ic ⟨x,h⟩
def eb:Set X:={x | 0<a.d7 x}
def oS:Set X:={x | a.d7 x<1}
lemma q8:IsOpen a.eb:=isOpen_lt continuous_const a.gF
lemma q9:IsOpen a.oS:=isOpen_lt a.gF continuous_const
lemma lg:a.eb∪a.oS=univ:=by
 ext x
 simp only[mem_union,mem_univ,iff_true]
 change 0<a.d7 x∨a.d7 x<1
 by_cases h:0<a.d7 x
 ·exact Or.inl h
 ·exact Or.inr (by linarith)
lemma kD:a.aL⊆a.eb:=by
 intro x hx
 change 0<a.d7 x
 rw[(a.gG x).mpr hx]
 norm_num
end ar
end af.aQ
namespace af.aQ
open Classical Set Metric Topology aK
variable{X:Type*}[TopologicalSpace X][T2Space X][CWComplex (univ:Set X)]
def fh(m:ℕ):Set X:=CWComplex.skeletonLT (univ:Set X) m
lemma dd{k m:ℕ}(hk:k< m)(i:Cell (X:=X) k)(z:aE k):
  a6 i z∈fh (X:=X) m:=by
 apply RelCWComplex.skeletonLT_mono (show(k:ℕ∞)+1≤(m:ℕ∞) by exact_mod_cast Nat.succ_le_of_lt hk)
  (RelCWComplex.closedCell_subset_skeletonLT k i (show a6 i z∈RelCWComplex.closedCell k i from ?_))
 exact⟨z.val,z.property,rfl⟩
def dM(m:ℕ):
  fh (X:=X) m⊕(Σ _:Cell (X:=X) m,aE m)→X:=
 Sum.elim Subtype.val (fun c=>a6 c.1 c.2)
lemma eI(m:ℕ):
  Continuous (dM (X:=X) m):=
 continuous_subtype_val.sumElim (continuous_sigma (fun i=>(a6 i).continuous))
lemma eJ(m:ℕ)
  (hd:∀k,m<k→IsEmpty (Cell (X:=X) k)):
  Function.Surjective (dM (X:=X) m):=by
 intro x
 obtain⟨⟨⟨k,i⟩,z⟩,rfl⟩:=dG (X:=X) x
 by_cases hk:k< m
 ·exact⟨.inl ⟨a6 i z,dd hk i z⟩,rfl⟩
 ·have w6:k=m:=by
   by_contra h
   have:=hd k (by omega)
   exact isEmptyElim i
  subst k
  exact⟨.inr ⟨i,z⟩,rfl⟩
lemma e9(m:ℕ)
  (hd:∀k,m<k→IsEmpty (Cell (X:=X) k)):
  IsQuotientMap (dM (X:=X) m):=by
 apply isQuotientMap_iff_isClosed.mpr
 refine⟨eJ m hd,fun A=>
  ⟨fun h=>h.preimage (eI m),?_⟩⟩
 intro hA
 apply dR.isClosed_preimage.mp
 rw[isClosed_sigma_iff]
 rintro⟨k,i⟩
 by_cases hk:k< m
 ·let f:aE k→fh (X:=X) m⊕(Σ _:Cell (X:=X) m,aE m):=
   fun z=> .inl ⟨a6 i z,dd hk i z⟩
  have hf:Continuous f:=continuous_inl.comp ((a6 i).continuous.subtype_mk (dd hk i))
  exact hA.preimage hf
 ·have w6:k=m:=by
   by_contra h
   have:=hd k (by omega)
   exact isEmptyElim i
  subst k
  exact hA.preimage (continuous_inr.comp (continuous_sigmaMk (i:=i)))
def a4(m:ℕ)(hd:∀k,m<k→IsEmpty (Cell (X:=X) k)):
  ar X (Cell (X:=X) m) m where
 aL:=fh m
 c2:=(CWComplex.skeletonLT (univ:Set X) m).closed'
 ah:=a6
 boundary:=by
  intro i z hz
  exact RelCWComplex.cellFrontier_subset_skeletonLT m i
   ⟨z.val,by simpa only[mem_sphere,dist_zero_right]using hz,rfl⟩
 bJ:=by
  intro i z hz hl
  exact Set.disjoint_left.mp (RelCWComplex.disjoint_skeletonLT_openCell le_rfl) hl
   ⟨z.val,by simpa only[mem_ball,dist_zero_right]using hz,rfl⟩
 bG := by
  intro i j z w hz hw he
  have v8:z.val∈ball (0:Fin m→ℝ) 1:=by simpa only[mem_ball,dist_zero_right]using hz
  have vh:w.val∈ball (0:Fin m→ℝ) 1:=by simpa only[mem_ball,dist_zero_right]using hw
  by_cases vl:i=j
  ·subst j
   refine⟨rfl,Subtype.ext ((RelCWComplex.map m i).injOn ?_ ?_ he)⟩
   ·simpa only[RelCWComplex.source_eq]using v8
   ·simpa only[RelCWComplex.source_eq]using vh
  ·exfalso
   exact Set.disjoint_left.mp (RelCWComplex.disjoint_openCell_of_ne
       (show(⟨m,i⟩:Σ k,Cell (X:=X) k)≠⟨m,j⟩ by simpa using vl))
       ⟨z.val,v8,rfl⟩ ⟨w.val,vh,he.symm⟩
 aG:=e9 m hd
end af.aQ
namespace af.aQ
open Classical Set Metric Topology aK
open scoped unitInterval
variable{n:ℕ}
abbrev aZ (n:ℕ):={z:aE n//0< ‖z.val‖}
def gH(t:I)(z:aZ n):ℝ:=(1-t.val)+t.val/ ‖z.val.val‖
lemma kE(t:I)(z:aZ n):0≤gH t z:=
 add_nonneg (sub_nonneg.mpr t.property.2) (div_nonneg t.property.1 (norm_nonneg _))
def dA(t:I)(z:aZ n):Fin n→ℝ:=gH t z•z.val.val
lemma eK(t:I)(z:aZ n):
  ‖dA t z‖ =(1-t.val)*‖z.val.val‖ +t.val:=by
 rw[dA,norm_smul,Real.norm_eq_abs,abs_of_nonneg (kE t z)]
 dsimp[gH]
 rw[add_mul,div_mul_cancel₀ _ (ne_of_gt z.property)]
lemma l8(t:I)(z:aZ n):0< ‖dA t z‖ :=by
 rw[eK]
 have hz:=z.property
 have hb:=ar.bz z.val
 have ht:=mul_nonneg t.property.1 (sub_nonneg.mpr hb)
 nlinarith
lemma m1(t:I)(z:aZ n): ‖dA t z‖ ≤1:=by
 rw[eK]
 have h:=mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr (ar.bz z.val))
 nlinarith
def cJ(t:I)(z:aZ n):aZ n:=
 ⟨⟨dA t z,by simpa only [mem_closedBall,dist_zero_right] using m1 t z⟩,
   l8 t z⟩
@[simp] lemma sO(z:aZ n):cJ 0 z=z:=by
 apply Subtype.ext
 apply Subtype.ext
 simp[cJ,dA,gH]
@[simp] lemma j1(z:aZ n): ‖(cJ 1 z).val.val‖ =1:=by
 change ‖dA 1 z‖ =1
 rw[eK]
 norm_num
lemma dh(t:I)(z:aZ n)(hz: ‖z.val.val‖ =1):
  cJ t z=z:=by
 apply Subtype.ext
 apply Subtype.ext
 change((1-t.val)+t.val/ ‖z.val.val‖)•z.val.val=z.val.val
 rw[hz,div_one,sub_add_cancel,one_smul]
lemma i2:Continuous (fun p:I×aZ n=>cJ p.1 p.2):=by
 apply Continuous.subtype_mk
 apply Continuous.subtype_mk
 change Continuous (fun p:I×aZ n=>
  ((1-p.1.val)+p.1.val/ ‖p.2.val.val‖)•p.2.val.val)
 have hz:Continuous (fun p:I×aZ n=>p.2.val.val):=by fun_prop
 exact((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
  ((continuous_subtype_val.comp continuous_fst).div (continuous_norm.comp hz)
    (fun p=>ne_of_gt p.2.property))).smul hz
end af.aQ
namespace af.aQ
open Classical Set Metric Topology aK
open scoped unitInterval
variable{X J:Type*}[TopologicalSpace X]{n:ℕ}
namespace ar
variable(a:ar X J n)
abbrev eL:=a.aL⊕(Σ _:J,aZ n)
def gI:a.eL→a.kn:=Sum.map id (Sigma.map id (fun _ z=>z.val))
def dN:a.eL→a.eb:=fun p=>⟨a.q (a.gI p),by
 change 0<a.d7 (a.q (a.gI p))
 rw[a.fw]
 cases p with
 | inl x=>exact(zero_lt_one:(0:ℝ)<1)
 | inr p=>exact p.2.property⟩
lemma kF:Continuous a.gI:=
 continuous_id.sumMap (continuous_sigma fun _=>continuous_sigmaMk.comp continuous_subtype_val)
lemma m2:IsOpenMap a.gI:=by
 have ho:IsOpen {z:aE n | 0< ‖z.val‖}:=
  isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)
 have hv:IsOpenMap (fun z:aZ n=>z.val):=ho.isOpenMap_subtype_val
 exact IsOpenMap.id.sumMap (isOpenMap_sigma.mpr fun _=>isOpenMap_sigmaMk.comp hv)
lemma gJ:Continuous a.dN:=
 (a.aG.continuous.comp a.kF).subtype_mk _
lemma ko:Set.range a.gI={p | 0<a.cI p}:=by
 ext p
 constructor
 ·rintro⟨p,rfl⟩
  cases p with
  | inl x=>exact(zero_lt_one:(0:ℝ)<1)
  | inr p=>exact p.2.property
 ·intro hp
  cases p with
  | inl x=>exact⟨.inl x,rfl⟩
  | inr p=>exact⟨.inr ⟨p.1,⟨p.2,hp⟩⟩,rfl⟩
lemma eM:Function.Surjective a.dN:=by
 intro x
 obtain⟨p,hp⟩:=a.aG.surjective x.val
 change a.q p=x.val at hp
 have hr:0<a.cI p:=by
  rw[←a.fw]
  rw[hp]
  exact x.property
 obtain⟨r,rfl⟩:=(show p∈Set.range a.gI from by rw[a.ko];exact hr)
 exact⟨r,Subtype.ext hp⟩
lemma m3:IsQuotientMap a.dN:=by
 refine⟨IsCoinducing.of_isOpen_preimage_iff_isOpen (fun A=> ?_),a.eM⟩
 constructor
 ·intro hA
  have he:a.gI '' (a.dN ⁻¹' A)=a.q ⁻¹' ((Subtype.val:a.eb→X)'' A):=by
   ext p
   constructor
   ·rintro⟨r,hr,rfl⟩
    exact⟨a.dN r,hr,rfl⟩
   ·rintro⟨x,hx,hp⟩
    have hr:0<a.cI p:=by
     rw[←a.fw,←hp]
     exact x.property
    obtain⟨r,rfl⟩:=(show p∈Set.range a.gI from by rw[a.ko];exact hr)
    refine⟨r,?_,rfl⟩
    have hh:a.dN r=x:=Subtype.ext hp.symm
    change a.dN r∈A
    rw[hh]
    exact hx
  have ho:IsOpen ((Subtype.val:a.eb→X)'' A):=
   a.aG.isOpen_preimage.mp (he▸a.m2 _ hA)
  have:=ho.preimage (continuous_subtype_val (p:=fun x=>x∈a.eb))
  simpa only[Set.preimage_image_eq _ Subtype.val_injective]using this
 ·intro hA
  exact hA.preimage a.gJ
end ar
private lemma j2{A B C T:Type*}[TopologicalSpace A][TopologicalSpace B]
  [TopologicalSpace C][TopologicalSpace T]{f:(A⊕B)×T→C}
  (hA:Continuous (fun p:A×T=>f (.inl p.1,p.2)))
  (hB:Continuous (fun p:B×T=>f (.inr p.1,p.2))):Continuous f:=by
 have h:Continuous (f∘(Homeomorph.sumProdDistrib:(A⊕B)×T≃ₜ (A×T)⊕(B×T)).symm):=
  continuous_sum_dom.mpr ⟨hA,hB⟩
 simpa only[Function.comp_def,Homeomorph.symm_apply_apply]using h.comp (Homeomorph.sumProdDistrib).continuous
private lemma i3{A:Type*}{B:A→Type*}{C T:Type*}
  [∀a,TopologicalSpace (B a)][TopologicalSpace C][TopologicalSpace T]
  {f:(Sigma B)×T→C}
  (h:∀a,Continuous (fun p:B a×T=>f (⟨a,p.1⟩,p.2))):Continuous f:=by
 have hh:Continuous (f∘(Homeomorph.sigmaProdDistrib:(Sigma B)×T≃ₜ Σ a,B a×T).symm):=
  continuous_sigma h
 simpa only[Function.comp_def,Homeomorph.symm_apply_apply]using hh.comp (Homeomorph.sigmaProdDistrib).continuous
namespace ar
variable(a:ar X J n)
def fW:a.eL×I→a.eL:=fun p=>
 match p.1 with
 | .inl x=> .inl x
 | .inr c=> .inr ⟨c.1,cJ p.2 c.2⟩
lemma kG:Continuous a.fW:=by
 apply j2
 ·exact continuous_inl.comp continuous_fst
 ·apply i3
  intro j
  have hs:Continuous (Prod.swap:aZ n×I→I×aZ n):=
   continuous_swap
  have hi:Continuous (Sigma.mk (β:=fun _:J=>aZ n) j):=
   continuous_sigmaMk
  have hr:=(i2 (n:=n)).comp hs
  exact continuous_inr.comp (hi.comp hr)
@[simp] lemma pw(p:a.eL):a.fW (p,0)=p:=by
 cases p with
 | inl x=>rfl
 | inr c=>simp[fW]
lemma kH(p:a.eL):(a.dN (a.fW (p,1))).val∈a.aL:=by
 cases p with
 | inl x=>exact x.property
 | inr c=>exact a.boundary c.1 (cJ 1 c.2).val (j1 c.2)
lemma l9 (t : I) {p r : a.eL} (h : a.dN p = a.dN r) :
  a.dN (a.fW (p,t))=a.dN (a.fW (r,t)):=by
 apply Subtype.ext
 have h':=congrArg Subtype.val h
 cases p with
 | inl x=>
  cases r with
  | inl y=>exact h'
  | inr c=>
   change x.val=a.ah c.1 c.2.val at h'
   have hc: ‖c.2.val.val‖ =1:=by
    rw[←a.c3,←h',a.ic]
   change x.val=a.ah c.1 (cJ t c.2).val
   rw[dh t c.2 hc]
   exact h'
 | inr c=>
  cases r with
  | inl x=>
   change a.ah c.1 c.2.val=x.val at h'
   have hc: ‖c.2.val.val‖ =1:=by
    rw[←a.c3,h',a.ic]
   change a.ah c.1 (cJ t c.2).val=x.val
   rw[dh t c.2 hc]
   exact h'
  | inr d=>
   change a.ah c.1 c.2.val=a.ah d.1 d.2.val at h'
   by_cases hc: ‖c.2.val.val‖ <1
   ·have hd: ‖d.2.val.val‖ <1:=by
          rw[←a.c3,←h',a.c3]
          exact hc
    obtain⟨hj,hz⟩:=a.bG c.1 d.1 c.2.val d.2.val hc hd h'
    have he:c=d:=by
          cases c with
          | mk j z=>
           cases d with
           | mk k w=>
            dsimp at hj hz
            subst k
            have hw:z=w:=Subtype.ext hz
            subst w
            rfl
    subst d
    rfl
   ·have tW: ‖c.2.val.val‖ =1:=le_antisymm (bz c.2.val) (le_of_not_gt hc)
    have hd: ‖d.2.val.val‖ =1:=by rw[←a.c3,←h',a.c3,tW]
    change a.ah c.1 (cJ t c.2).val=a.ah d.1 (cJ t d.2).val
    rw[dh t c.2 tW,dh t d.2 hd]
    exact h'
end ar
end af.aQ
namespace af.aQ.ar
open Classical Set Metric Topology
open scoped unitInterval
variable{X J:Type*}[TopologicalSpace X]{n:ℕ}(a:ar X J n)
def di(x:a.eb):a.eL:=(a.eM x).choose
@[simp] lemma e4(x:a.eb):a.dN (a.di x)=x:=
 (a.eM x).choose_spec
def r5(p:a.eb×I):a.eb:=a.dN (a.fW (a.di p.1,p.2))
@[simp] lemma uQ(p:a.eL)(t:I):a.r5 (a.dN p,t)=a.dN (a.fW (p,t)):=
 a.l9 t (a.e4 (a.dN p))
lemma iP:Continuous a.r5:=by
 apply a.m3.continuous_lift_prod_left
 have h:=a.gJ.comp a.kG
 simpa only[Function.comp_def,a.uQ]using h
@[simp] lemma r6(x:a.eb):a.r5 (x,0)=x:=by
 change a.dN (a.fW (a.di x,0))=x
 rw[a.pw,a.e4]
lemma nC (x:a.eb):(a.r5 (x,1)).val∈a.aL:=
 a.kH (a.di x)
def ie:C(a.aL,a.eb):=
 ⟨fun x=>⟨x.val,a.kD x.property⟩,continuous_subtype_val.subtype_mk _⟩
def ey:C(a.eb,a.aL):=
 ⟨fun x=>⟨(a.r5 (x,1)).val,a.nC x⟩,
   (continuous_subtype_val.comp (a.iP.comp (continuous_id.prodMk continuous_const))).subtype_mk _⟩
def nD:(ContinuousMap.id a.eb).Homotopy (a.ie.comp a.ey) where
 toFun p:=a.r5 (p.2,p.1)
 continuous_toFun:=a.iP.comp continuous_swap
 map_zero_left:=a.r6
 map_one_left _:=rfl
end af.aQ.ar
namespace af.aQ
open Classical Set Metric Topology aK
variable{X J:Type*}[TopologicalSpace X]{n:ℕ}
abbrev fx (n:ℕ):={z:aE n// ‖z.val‖ <1}
namespace ar
variable(a:ar X J n)
lemma fy{p r:a.kn}(hp:a.cI p<1)(h:a.q p=a.q r):p=r:=by
 have hr:a.cI r<1:=(a.e3 p r h)▸hp
 cases p with
 | inl x=>exact(lt_irrefl (1:ℝ) hp).elim
 | inr p=>
  cases r with
  | inl x=>exact(lt_irrefl (1:ℝ) hr).elim
  | inr r=>
   obtain⟨hj,hz⟩:=a.bG p.1 r.1 p.2 r.2 hp hr h
   congr 1
   exact Sigma.ext hj (heq_of_eq hz)
def fi:(Σ _:J,fx n)→a.kn:=fun p=> .inr ⟨p.1,p.2.val⟩
def nE:(Σ _:J,fx n)→a.oS:=fun p=>⟨a.q (a.fi p),by
 change a.d7 (a.ah p.1 p.2.val)<1
 rw[a.c3]
 exact p.2.property⟩
lemma kI:Continuous a.fi:=
 continuous_inr.comp (continuous_sigma fun _=>continuous_sigmaMk.comp continuous_subtype_val)
lemma m4:IsOpenMap a.fi:=
 isOpenMap_inr.comp (isOpenMap_sigma.mpr (fun _=>isOpenMap_sigmaMk.comp
  ((isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const).isOpenMap_subtype_val)))
lemma lj:Continuous a.nE:=
 (a.aG.continuous.comp a.kI).subtype_mk _
lemma ma:Function.Injective a.nE:=by
 intro p r h
 have he:=a.fy (p:=a.fi p) (r:=a.fi r) p.2.property (congrArg Subtype.val h)
 have hh:(⟨p.1,p.2.val⟩:Σ _:J,aE n)=⟨r.1,r.2.val⟩:=Sum.inr_injective he
 cases p with
 | mk j z=>
  cases r with
  | mk k w=>
   have hj:j=k:=congrArg Sigma.fst hh
   subst k
   have hz:z.val=w.val:=by simpa only[Sigma.mk.inj_iff,heq_eq_eq,true_and]using hh
   have v8:z=w:=Subtype.ext hz
   subst w
   rfl
lemma lk:Function.Surjective a.nE:=by
 intro x
 obtain⟨p,hp⟩:=a.aG.surjective x.val
 change a.q p=x.val at hp
 have hr:a.cI p<1:=by rw[←a.fw,hp];exact x.property
 cases p with
 | inl y=>exact(lt_irrefl (1:ℝ) hr).elim
 | inr p=>exact⟨⟨p.1,⟨p.2,hr⟩⟩,Subtype.ext hp⟩
lemma nF:IsOpenMap a.nE:=by
 have h:IsOpenMap (a.q∘a.fi):=by
  intro W hW
  apply a.aG.isOpen_preimage.mp
  have he:a.q ⁻¹' ((a.q∘a.fi)'' W)=a.fi '' W:=by
   ext p
   constructor
   ·rintro⟨r,hr,he⟩
    exact⟨r,hr,a.fy (p:=a.fi r) r.2.property he⟩
   ·rintro⟨r,hr,rfl⟩
    exact⟨r,hr,rfl⟩
  change IsOpen (a.q ⁻¹' ((a.q∘a.fi)'' W))
  rw[he]
  exact a.m4 W hW
 exact h.subtype_mk _
def fQ:(Σ _:J,fx n)≃ₜ a.oS:=
 (Equiv.ofBijective a.nE ⟨a.ma,a.lk⟩).toHomeomorphOfContinuousOpen
   a.lj a.nF
end ar
end af.aQ
namespace af.aQ
open Set Metric Topology aK
def ig(n:ℕ):fx n≃ₜ ball (0:Fin n→ℝ) 1 where
 toFun z:=⟨z.val.val,by simpa only[mem_ball,dist_zero_right]using z.property⟩
 invFun z:=⟨⟨z.val,ball_subset_closedBall z.property⟩,by simpa only[mem_ball,dist_zero_right]using z.property⟩
 left_inv _:=rfl
 right_inv _:=rfl
 continuous_toFun:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
 continuous_invFun:=(continuous_subtype_val.subtype_mk _).subtype_mk _
end af.aQ
end
end dz
section
open Set Metric Topology dz.af.aK dz.af.aQ
namespace ab.Topology
variable{X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
def bA(X:Type*)[TopologicalSpace X]:Prop:=
 ∀x:X,∃U:Set X,IsOpen U∧x∈U∧(c1 U).Nullhomotopic
lemma bA.lf[LocallyPathConnectedSpace X](h:bA X):
  b1 X:=by
 intro x
 obtain⟨U,hu,hx,hn⟩:=h x
 obtain⟨V,⟨hv,w7,uu⟩,vm⟩:=(isOpen_isPathConnected_basis x).mem_iff.mp (hu.mem_nhds hx)
 refine⟨V,hv,w7,uu,?_⟩
 intro y p q hp hq
 let γ:=p.trans q.symm
 have hr:range γ⊆U:=by
  change range (p.trans q.symm)⊆U
  rw[Path.trans_range,Path.symm_range]
  exact(union_subset hp hq).trans vm
 let r:Path (⟨x,hx⟩:U) ⟨x,hx⟩:=
  ⟨⟨fun t => ⟨γ t, hr (mem_range_self t)⟩, γ.continuous.subtype_mk _⟩,
    Subtype.ext γ.source,Subtype.ext γ.target⟩
 have he:=eZ hn rfl
  (FundamentalGroup.fromPath (.mk r))
 rw[FundamentalGroup.mapOfEq_apply]at he
 open Path.Homotopic.Quotient in
  have hh:(mk p).trans (mk q).symm=Path.Homotopic.Quotient.refl x:=
   congrArg FundamentalGroup.toPath he
  apply Path.Homotopic.Quotient.exact
  have v9:=congrArg (fun z=>z.trans (mk q)) hh
  simpa only[trans_assoc,symm_trans,trans_refl,refl_trans]using v9
private lemma qf{f:C(Y,X)}(hf:IsOpenEmbedding f)(hn:f.Nullhomotopic):
  IsOpen (range f)∧(c1 (range f)).Nullhomotopic:=by
 let e:=hf.toIsEmbedding.toHomeomorph
 have h:f.comp (⟨e.symm,e.symm.continuous⟩:C(range f,Y))=c1 (range f):=by
  ext z
  exact congrArg Subtype.val (e.apply_symm_apply z)
 exact⟨hf.isOpen_range,h▸hn.comp_left (⟨e.symm,e.symm.continuous⟩:C(range f,Y))⟩
lemma bA.nG{J:Type*}{n:ℕ}(a:ar X J n)
  (h:bA a.aL):bA X:=by
 intro x
 have hx:x∈a.eb∪a.oS:=by rw[a.lg];trivial
 rcases hx with hx | hx
 ·let z:a.eb:=⟨x,hx⟩
  obtain⟨U,hu,tU,hn⟩:=h (a.ey z)
  let V:=a.ey ⁻¹' U
  have hv:IsOpen V:=hu.preimage a.ey.continuous
  let r:C(V,U):=
   ⟨fun v=>⟨a.ey v.val,v.property⟩,
     (a.ey.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hh:(c1 V).Homotopic (a.ie.comp ((c1 U).comp r)):=
   (show(ContinuousMap.id a.eb).Homotopic (a.ie.comp a.ey)
     from⟨a.nD⟩).comp (.refl (c1 V))
  obtain⟨b,hb⟩:=(hn.comp_left r).comp_right a.ie
  have wa:(c1 V).Nullhomotopic:=⟨b,hh.trans hb⟩
  let f:=(c1 a.eb).comp (c1 V)
  have hf:IsOpenEmbedding f:=
   a.q8.isOpenEmbedding_subtypeVal.comp hv.isOpenEmbedding_subtypeVal
  obtain⟨ho,v9⟩:=qf hf (wa.comp_right (c1 a.eb))
  exact⟨range f,ho,⟨⟨z,tU⟩,rfl⟩,v9⟩
 ·obtain⟨⟨j,w⟩,hw⟩:=a.fQ.surjective (⟨x,hx⟩:a.oS)
  let g:fx n→X:=Subtype.val∘a.fQ∘@Sigma.mk J (fun _=>fx n) j
  have hg:IsOpenEmbedding g:=
   a.q9.isOpenEmbedding_subtypeVal.comp
    (a.fQ.isOpenEmbedding.comp IsOpenEmbedding.sigmaMk)
  let f:C(fx n,X):=⟨g,hg.continuous⟩
  have hf:IsOpenEmbedding f:=hg
  let:ContractibleSpace (ball (0:Fin n→ℝ) 1):=contractibleSpace_ball (by norm_num)
  let:=(ig n).contractibleSpace
  obtain⟨ho,hh⟩:=qf hf ((id_nullhomotopic (fx n)).comp_right f)
  exact⟨range f,ho,⟨w,congrArg Subtype.val hw⟩,hh⟩
lemma aU.cb(A:aU):LocallyPathConnectedSpace A.carrier:=by
 let:=A.aF
 let(n:ℕ):LocallyPathConnectedSpace (aE n):=
  (convex_closedBall (0:Fin n→ℝ) 1).locallyPathConnectedSpace _
 exact(dR (X:=A.carrier)).locallyPathConnectedSpace
lemma aU.i4(m:ℕ)(A:aU)
  (hd:∀k:ℕ,m<k→IsEmpty (RelCWComplex.cell A.carrier k)):
  bA A.carrier:=by
 induction m generalizing A with
 | zero=>
  let:=A.aF
  apply bA.nG (a4 0 hd)
  intro x
  have he:x.val∈(CWComplex.skeletonLT (univ:Set A.carrier) 0:Set A.carrier):=x.property
  rw[CWComplex.skeletonLT_zero_eq_empty]at he
  exact False.elim he
 | succ m ih=>
  let:=A.aF
  apply bA.nG (a4 (m+1) hd)
  let S:=CWComplex.skeletonLT (univ:Set A.carrier) (↑(m+1:ℕ))
  let B:=km (E:=A.carrier) A.la S
  apply ih B
  intro k hk
  constructor
  intro i
  have hi:i.val∈(CWComplex.skeletonLT (univ:Set A.carrier) (↑(m+1:ℕ))).I k:=i.property
  have vT:=(Set.ext_iff.mp (RelCWComplex.skeletonLT_I (univ:Set A.carrier) (↑(m+1:ℕ)) k) i.val).mp hi
  have wQ:(k:ℕ∞)<↑(m+1:ℕ):=vT
  exact(not_lt.mpr (show(↑(m+1:ℕ):ℕ∞)≤k by exact_mod_cast Nat.succ_le_of_lt hk)) wQ
lemma aU.ll(A:aU):bA A.carrier:=
 aU.i4 2 A A.la
lemma aU.ln(A:aU):b1 A.carrier:=by
 let:=A.cb
 exact A.ll.lf
lemma lq(A:aU)[ConnectedSpace A.carrier]:gE A:=by
 let:=A.cb
 exact gw A A.ln
end ab.Topology
end
section
open Set Topology Metric
open scoped unitInterval
namespace ab.cY
variable{W:Type*}[TopologicalSpace W]
lemma bH(C:Set W)[CWComplex C][CWComplex.Finite C]:IsCompact C:=by
 let:Finite (Σ n,RelCWComplex.cell C n):=CWComplex.finite_cells_of_finite
 have he:(⋃n,⋃i:RelCWComplex.cell C n,RelCWComplex.closedCell n i)=C:=
  CWComplex.union
 have hc:=isCompact_iUnion (f:=fun z:Σ n,RelCWComplex.cell C n=>
   RelCWComplex.closedCell z.1 z.2) (fun _=>RelCWComplex.isCompact_closedCell)
 rw[iUnion_sigma]at hc
 exact he▸hc
variable[T2Space W]
lemma oC (C:Set W)[CWComplex C][sR:CWComplex.Finite C]
  (D:CWComplex.Subcomplex C):
  ∃h:RelCWComplex C (D:Set W),@RelCWComplex.Finite W _ C _ h:=by
 let gK (n:ℕ):={i:RelCWComplex.cell C n//i∉D.I n}
 let ga (n:ℕ) (i:gK n):=RelCWComplex.map n i.val
 have la:∀ᶠ n in Filter.atTop,IsEmpty (gK n):=by
  filter_upwards [sR.eventually_isEmpty_cell]with n hn
  exact⟨fun i=>hn.false i.val⟩
 have num:∀n,Finite (gK n):=by
  intro n
  let:=sR.finite_cell n
  exact Finite.of_injective (fun i:gK n=>i.val) Subtype.val_injective
 have aN:∀n i,(ga n i).source=ball 0 1:=
  fun n i=>RelCWComplex.source_eq n i.val
 have px:∀n i,ContinuousOn (ga n i) (closedBall 0 1):=
  fun n i=>RelCWComplex.continuousOn n i.val
 have wR:∀n i,ContinuousOn (ga n i).symm (ga n i).target:=
  fun n i=>RelCWComplex.continuousOn_symm n i.val
 have vU:(univ:Set (Σ n,gK n)).PairwiseDisjoint
   (fun z=>ga z.1 z.2 '' ball 0 1):=by
  rintro⟨n,i⟩ _ ⟨m,j⟩ _ rJ
  apply RelCWComplex.disjoint_openCell_of_ne (i:=i.val) (j:=j.val)
  intro he
  cases i with
  | mk x hx=>
   cases j with
   | mk y hy=>
    cases he
    exact rJ rfl
 have db:∀n i,Disjoint (ga n i '' ball 0 1) (D:Set W):=
  fun _ i=>D.disjoint_openCell_subcomplex_of_not_mem i.property
 have qg:∀n i,MapsTo (ga n i) (sphere 0 1)
   ((D:Set W)∪⋃m,⋃(_:m<n),⋃j,ga m j '' closedBall 0 1):=by
  intro n i v hv
  obtain⟨_,hs⟩:=CWComplex.cellFrontier_subset_finite_closedCell n i.val
  have hh:=hs (show ga n i v∈RelCWComplex.cellFrontier n i.val from⟨v,hv,rfl⟩)
  simp only[mem_iUnion]at hh
  obtain⟨m,hm,j,_,hj⟩:=hh
  by_cases h:j∈D.I m
  ·exact .inl (D.closedCell_subset_of_mem h hj)
  ·exact .inr (mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨hm,mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩⟩⟩)
 have ji:(D:Set W)∪⋃n,⋃i,ga n i '' closedBall 0 1=C:=by
  apply Subset.antisymm
  ·apply union_subset D.subset_complex
   exact iUnion_subset fun n=>iUnion_subset fun i=>
    RelCWComplex.closedCell_subset_complex n i.val
  ·intro w hw
   have he:(⋃n,⋃i:RelCWComplex.cell C n,RelCWComplex.closedCell n i)=C:=
    CWComplex.union
   have vh:=he.symm▸hw
   obtain⟨n,hn⟩:=mem_iUnion.mp vh
   obtain⟨i,hi⟩:=mem_iUnion.mp hn
   by_cases h:i∈D.I n
   ·exact .inl (D.closedCell_subset_of_mem h hi)
   ·exact .inr (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩⟩)
 exact⟨RelCWComplex.mkFinite C _ gK ga la num aN px wR vU db qg D.closed ji,
  RelCWComplex.finite_mkFinite C _ gK ga la num aN px wR vU db qg D.closed ji⟩
lemma fA[CWComplex (univ:Set W)][CWComplex.Finite (univ:Set W)]
  (D:CWComplex.Subcomplex (univ:Set W)){Y:Type*}[TopologicalSpace Y]
  (f:C(W,Y))(h:C(I×D,Y))(zero:∀d,h (0,d)=f d.val):
  ∃H:C(I×W,Y),(∀w,H (0,w)=f w)∧∀t (d:D),H (t,d.val)=h (t,d):=by
 obtain⟨tK,sR⟩:=oC univ D
 let:CompactSpace W:=⟨bH univ⟩
 exact@kB W Y _ _ _ _ (D:Set W) tK sR f h zero
end ab.cY
end
namespace ab.bK
open Finset
variable{D A V E J P:Type*}
lemma oT (b c:Bool):b=c∨(!b)=c:=by
 cases b<;>cases c<;>decide
structure bt(D A V E J P:Type*)where
 aP:D≃A×Bool
 aH:E×Bool→V
 aI:E×Bool→D
 k:J→ℕ
 tL:A→Finset P
 ax:P→J
 qh:D→P→D
 oU:D→P→Finset (E×Bool)
namespace bt
variable(X:bt D A V E J P)
def ai(i:D):A:=(X.aP i).1
def oV(i:D):D:=X.aP.symm (X.ai i, !(X.aP i).2)
def ag(a:A)(d:ℕ):Finset P:=
 (X.tL a).filter fun p=>d≤X.k (X.ax p)
def oD(e:E):Prop:=
 ∃i,∃p∈X.tL (X.ai i),∃b,(e,b)∈X.oU i p
open scoped Classical in
noncomputable def d2[Fintype E]:Finset E:=
 univ.filter X.oD
@[simp] lemma ec [Fintype E]{e:E}:e∈X.d2↔X.oD e:=by
 classical
 exact mem_filter.trans (and_iff_right (mem_univ _))
noncomputable def dB[Fintype E][DecidableEq V]:Finset V:=
 (X.d2×ˢ (univ:Finset Bool)).image X.aH
section ra
structure eC where
 aD:P→D
 next:P→P
 eN:∀a p,p∈X.tL a↔X.ai (aD p)=a
 cu:∀j,∃p,X.ax p=j
 gO:∀p,X.ax (next p)=X.ax p
 ib:∀p q,X.ax p=X.ax q→∃n:ℕ,next^[n] p=q
 wb:∀p,X.qh (X.oV (aD p)) p=aD (next p)
@[simp] lemma kJ(i:D):X.ai (X.oV i)=X.ai i:=by
 simp[ai,oV]
end ra
section r7
def tX[Fintype A](d:ℕ):ℕ:=∑a,(X.ag a d).card
end r7
end bt
end ab.bK
namespace ab.bK.bt
open Finset
variable{D A V E J P:Type*}(X:bt D A V E J P)
lemma mb{i j:D}(he:X.ai i=X.ai j):
  i=j∨i=X.oV j:=by
 rcases oT (X.aP j).2 (X.aP i).2 with h|h
 ·exact .inl (X.aP.injective (Prod.ext he h.symm))
 ·right
  apply X.aP.injective
  rw[oV,Equiv.apply_symm_apply]
  exact Prod.ext he h.symm
end ab.bK.bt
namespace ab.bB
open Multiplicative
section
variable{X I O A G H:Type*}[Group G][Group H]
lemma i5(w:I→H){x:H}
  (h:x∈Subgroup.normalClosure (Set.range w)):
  ∃s:Finset I,x∈Subgroup.normalClosure (w '' (s:Set I)):=by
 classical
 unfold Subgroup.normalClosure at h
 induction h using Subgroup.closure_induction with
 | mem y hy=>
  obtain⟨_,⟨i,rfl⟩,hc⟩:=Group.mem_conjugatesOfSet_iff.mp hy
  refine⟨{i},Subgroup.conjugatesOfSet_subset_normalClosure ?_⟩
  exact Group.mem_conjugatesOfSet_iff.mpr ⟨w i,⟨i,by simp,rfl⟩,hc⟩
 | one=>exact⟨∅,Subgroup.one_mem _⟩
 | mul x y _ _ hx hy=>
  obtain⟨s,hs⟩:=hx
  obtain⟨t,ht⟩:=hy
  refine⟨s∪t,Subgroup.mul_mem _ ?_ ?_⟩
  ·exact Subgroup.normalClosure_mono (Set.image_mono (by intro i hi;simp[hi])) hs
  ·exact Subgroup.normalClosure_mono (Set.image_mono (by intro i hi;simp[hi])) ht
 | inv y _ hy=>
  obtain⟨s,hs⟩:=hy
  exact⟨s,Subgroup.inv_mem _ hs⟩
lemma g3(w:I→H){x:H}
  (h:x∈Subgroup.normalClosure (Set.range w)):
  ∃n:ℕ,∃e:Fin n↪I,x∈Subgroup.normalClosure (Set.range (w∘e)):=by
 obtain⟨s,hs⟩:=i5 w h
 let e:Fin s.card↪I:=
  ⟨fun i=>(s.equivFin.symm i).val,Subtype.val_injective.comp s.equivFin.symm.injective⟩
 refine⟨s.card,e,Subgroup.normalClosure_mono ?_ hs⟩
 rintro _ ⟨i,hi,rfl⟩
 exact⟨s.equivFin ⟨i,hi⟩,by simp[e]⟩
def bx(c:X→ℤ):FreeGroup X→*Multiplicative ℤ:=
 FreeGroup.lift fun x=>ofAdd (c x)
@[simp] lemma fa (c : X → ℤ) (x : X) :
  bx c (FreeGroup.of x)=ofAdd (c x):=FreeGroup.lift_apply_of
def bb(R:Type*)[Ring R]:FreeGroup X→*Multiplicative (X→₀ R):=
 FreeGroup.lift fun x=>ofAdd (Finsupp.single x 1)
@[simp] lemma ed (R : Type*) [Ring R] (x : X) :
  bb R (FreeGroup.of x)=ofAdd (Finsupp.single x 1):=FreeGroup.lift_apply_of
lemma g4(r:A→FreeGroup O)
  (kp:Submodule.span ℚ (Set.range fun a=>(bb ℚ (r a)).toAdd)=⊤)
  (c:O→ℤ)(hc:∀a,bx c (r a)=1)(o:O):c o=0:=by
 let f:=Finsupp.linearCombination ℚ (fun x=>(c x:ℚ))
 have vq:(AddMonoidHom.toMultiplicative f.toAddMonoidHom).comp (bb ℚ)=
   (AddMonoidHom.toMultiplicative (Int.castAddHom ℚ)).comp (bx c):=by
  refine FreeGroup.ext_hom _ _ fun x=> ?_
  rw[MonoidHom.comp_apply,MonoidHom.comp_apply,ed,fa]
  change ofAdd (f (Finsupp.single x 1))=ofAdd (c x:ℚ)
  simp[f]
 have hf:f=0:=by
  apply LinearMap.ext_on kp
  rintro _ ⟨a,rfl⟩
  have hh:=DFunLike.congr_fun vq (r a)
  rw[MonoidHom.comp_apply,MonoidHom.comp_apply,hc,map_one]at hh
  exact congrArg Multiplicative.toAdd hh
 have hz:=DFunLike.congr_fun hf (Finsupp.single o 1)
 simpa[f]using hz
variable{n:ℕ}
def mc(v:Fin n→ℤ):FreeGroup (Fin n):=
 ((Finset.univ:Finset (Fin n)).toList.map (fun j=>FreeGroup.of j^v j)).prod
lemma md(v:Fin n→ℤ)(j:Fin n):
  bx (fun i=>if i=j then 1 else 0) (mc v)=ofAdd (v j):=by
 rw[mc,map_list_prod,List.map_map,
  ←List.prod_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
 rw[Finset.prod_eq_single j]
 ·simp only[Function.comp_apply,map_zpow,fa,ite_true]
  apply Multiplicative.toAdd.injective
  simp
 ·intro i _ hi
  simp[hi]
 ·simp
def aM(r:A→FreeGroup O)(w:I→FreeGroup (O⊕X)):
  A⊕I→FreeGroup (O⊕X):=
 Sum.elim (fun a=>FreeGroup.map Sum.inl (r a)) w
def fj(r:A→FreeGroup O)(w:I→FreeGroup (O⊕X)):Prop:=
 ∃B:Module.Basis (A⊕I) ℤ ((O⊕X)→₀ ℤ),
  ∀t,(bb ℤ (aM r w t)).toAdd=B t
open scoped Classical in
lemma me (r : A → FreeGroup O) (w : I → FreeGroup (O ⊕ X))
  (kp:Submodule.span ℚ (Set.range fun a=>(bb ℚ (r a)).toAdd)=⊤)
  (hb:fj r w):
  ∃c:I→X→ℤ,∀i j,
   bx (Sum.elim (fun _=>0) (c j)) (w i)=ofAdd (if i=j then 1 else 0):=by
 obtain⟨B,hB⟩:=hb
 let d (j:I) (x:O⊕X):ℤ:=B.coord (.inr j) (Finsupp.single x 1)
 have uy (j : I) (t : A ⊕ I) :
   bx (d j) (aM r w t)=ofAdd (if t= .inr j then 1 else 0):=by
  have hc:bx (d j)=
    (AddMonoidHom.toMultiplicative (B.coord (.inr j)).toAddMonoidHom).comp
          (bb ℤ):=by
   refine FreeGroup.ext_hom _ _ fun x=> ?_
   rw[fa,MonoidHom.comp_apply,ed]
   rfl
  rw[hc,MonoidHom.comp_apply]
  change ofAdd (B.coord (.inr j) (bb ℤ (aM r w t)).toAdd)=_
  rw[hB,Module.Basis.coord_apply,Module.Basis.repr_self_apply]
 have vr (j:I) (o:O):d j (.inl o)=0:=by
  apply g4 r kp (fun x=>d j (.inl x)) _ o
  intro a
  have hw:bx (fun x:O=>d j (.inl x))=
    (bx (d j)).comp (FreeGroup.map Sum.inl):=by
   refine FreeGroup.ext_hom _ _ fun x=> ?_
   rw[fa,MonoidHom.comp_apply,FreeGroup.map.of,fa]
  rw[hw,MonoidHom.comp_apply]
  simpa[aM]using uy j (.inl a)
 refine⟨fun j x=>d j (.inr x),fun i j=> ?_⟩
 have hh:Sum.elim (fun _:O=>(0:ℤ)) (fun x:X=>d j (.inr x))=d j:=by
  funext x
  cases x with
  | inl o=>exact(vr j o).symm
  | inr x=>rfl
 rw[hh]
 simpa[aM]using uy j (.inr i)
abbrev dq (G X:Type*) [Group G]:=Monoid.Coprod G (FreeGroup X)
def fB(w:I→dq G X):
  G→*dq G X⧸Subgroup.normalClosure (Set.range w):=
 (QuotientGroup.mk' _).comp Monoid.Coprod.inl
lemma dC (w:I→dq G X)(g:G):
  fB w g=1↔
   Monoid.Coprod.inl g∈Subgroup.normalClosure (Set.range w):=
 QuotientGroup.eq_one_iff _
def g5(j:Fin n):dq G (Fin n)→*Multiplicative ℤ:=
 (bx fun i=>if i=j then 1 else 0).comp Monoid.Coprod.snd
def b6(G:Type*)[Group G]:Prop:=
 ∀(m:ℕ),0< m→∀w:Fin m→dq G (Fin m),
  (∀i j,g5 j (w i)=ofAdd (if i=j then 1 else 0))→
  Function.Injective (fB w)
def fb(c:Fin n→X→ℤ):dq G X→*dq G (Fin n):=
 Monoid.Coprod.map (MonoidHom.id G) (FreeGroup.lift fun x=>mc fun j=>c j x)
@[simp] lemma nH (c : Fin n → X → ℤ) (g : G) :
  fb c (Monoid.Coprod.inl g)=Monoid.Coprod.inl g:=rfl
lemma j3(c:Fin n→X→ℤ)(j:Fin n)(w:dq G X):
  g5 j (fb c w)=bx (c j) (Monoid.Coprod.snd w):=by
 have he:(g5 j).comp (fb c:dq G X→*_)=
   (bx (c j)).comp Monoid.Coprod.snd:=by
  apply Monoid.Coprod.hom_ext
  ·apply MonoidHom.ext
   intro g
   simp only[MonoidHom.comp_apply,nH,g5,
    Monoid.Coprod.snd_apply_inl,map_one]
  ·refine FreeGroup.ext_hom _ _ fun x=> ?_
   simp only[MonoidHom.comp_apply,g5,fb,Monoid.Coprod.map_apply_inr,
    Monoid.Coprod.snd_apply_inr,FreeGroup.lift_apply_of,fa]
   exact md (fun i=>c i x) j
 exact DFunLike.congr_fun he w
lemma lr(f:H→*G)(w:I→H){x:H}
  (h:x∈Subgroup.normalClosure (Set.range w)):
  f x∈Subgroup.normalClosure (Set.range (f∘w)):=by
 have uR:Subgroup.normalClosure (Set.range w)≤
   (Subgroup.normalClosure (Set.range (f∘w))).comap f:=by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨i,rfl⟩
  exact Subgroup.subset_normalClosure ⟨i,rfl⟩
 exact uR h
open scoped Classical in
lemma kK(ha:b6 G)(w:I→dq G X)
  (c:I→X→ℤ)(hc:∀i j,bx (c j) (Monoid.Coprod.snd (w i))=
    ofAdd (if i=j then 1 else 0)):
  Function.Injective (fB w):=by
 apply(MonoidHom.ker_eq_bot_iff _).mp
 apply le_bot_iff.mp
 intro g hg
 rw[Subgroup.mem_bot]
 obtain⟨k,e,hk⟩:=g3 w
  ((dC w g).mp (MonoidHom.mem_ker.mp hg))
 by_cases w8:k=0
 ·subst k
  have hz:Set.range (w∘e)=∅:=by ext;simp
  rw[hz,Subgroup.normalClosure_empty,Subgroup.mem_bot]at hk
  exact Monoid.Coprod.inl_injective (hk.trans (map_one _).symm)
 let f:dq G X→*dq G (Fin k):=fb (c∘e)
 have he:∀i j,g5 j ((f∘(w∘e)) i)=
   ofAdd (if i=j then 1 else 0):=by
  intro i j
  rw[Function.comp_apply,Function.comp_apply,show f=fb (c∘e)from rfl,
   j3]
  change bx (c (e j)) (Monoid.Coprod.snd (w (e i)))=_
  rw[hc]
  simp only[e.injective.eq_iff]
 apply ha k (Nat.pos_of_ne_zero w8) _ he
 rw[map_one,dC]
 exact lr f (w∘e) hk
abbrev gx (r:A→FreeGroup O):=PresentedGroup (Set.range r)
def dj(r:A→FreeGroup O):FreeGroup (O⊕X)→*dq (gx r) X:=
 FreeGroup.lift (Sum.elim (fun o=>Monoid.Coprod.inl (PresentedGroup.of o))
  (fun x=>Monoid.Coprod.inr (FreeGroup.of x)))
lemma mF(r:A→FreeGroup O)(u:FreeGroup O):
  dj (X:=X) r (FreeGroup.map Sum.inl u)=
   Monoid.Coprod.inl (PresentedGroup.mk (Set.range r) u):=by
 have hh:(dj (X:=X) r).comp (FreeGroup.map Sum.inl)=
   Monoid.Coprod.inl.comp (PresentedGroup.mk (Set.range r)):=by
  refine FreeGroup.ext_hom _ _ fun o=> ?_
  rw[MonoidHom.comp_apply,FreeGroup.map.of,dj,FreeGroup.lift_apply_of]
  rfl
 exact DFunLike.congr_fun hh u
lemma nI(r:A→FreeGroup O)(c:X→ℤ)
  (u:FreeGroup (O⊕X)):
  bx c (Monoid.Coprod.snd (dj r u))=
   bx (Sum.elim (fun _=>0) c) u:=by
 have hh:((bx c).comp Monoid.Coprod.snd).comp (dj r)=
   bx (Sum.elim (fun _=>0) c):=by
  refine FreeGroup.ext_hom _ _ fun x=> ?_
  cases x<;>simp[dj]
 exact DFunLike.congr_fun hh u
def mf(r:A→FreeGroup O)(w:I→FreeGroup (O⊕X)):
  gx r→*PresentedGroup (Set.range (aM r w)):=
 PresentedGroup.map (FreeGroup.map Sum.inl) (by
  rintro _ ⟨a,rfl⟩
  exact⟨.inl a,rfl⟩)
lemma kL(r:A→FreeGroup O)(w:I→FreeGroup (O⊕X))
  (g:gx r)(hg:mf r w g=1):
  fB (dj r∘w) g=1:=by
 obtain⟨u,rfl⟩:=PresentedGroup.mk_surjective _ g
 change PresentedGroup.mk (Set.range (aM r w)) (FreeGroup.map Sum.inl u)=1 at hg
 have uR:Subgroup.normalClosure (Set.range (aM r w))≤
   (Subgroup.normalClosure (Set.range (dj r∘w))).comap (dj r):=by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨a | i,rfl⟩
  ·change dj r (FreeGroup.map Sum.inl (r a))∈
    Subgroup.normalClosure (Set.range (dj r∘w))
   rw[mF,PresentedGroup.one_of_mem (Set.mem_range_self a),map_one]
   exact Subgroup.one_mem _
  ·exact Subgroup.subset_normalClosure ⟨i,rfl⟩
 rw[dC,←mF]
 exact uR (PresentedGroup.mk_eq_one_iff.mp hg)
lemma j4(r:A→FreeGroup O)(w:I→FreeGroup (O⊕X))
  (ha:b6 (gx r))
  (kp:Submodule.span ℚ (Set.range fun a=>(bb ℚ (r a)).toAdd)=⊤)
  (hb:fj r w):
  Function.Injective (mf r w):=by
 obtain⟨c,hc⟩:=me r w kp hb
 have wc:Function.Injective (fB (dj r∘w)):=by
  refine kK ha _ c fun i j=> ?_
  rw[Function.comp_apply,nI]
  exact hc i j
 apply(MonoidHom.ker_eq_bot_iff _).mp
 apply le_bot_iff.mp
 intro g hg
 rw[Subgroup.mem_bot]
 apply wc
 rw[map_one]
 exact kL r w g (MonoidHom.mem_ker.mp hg)
lemma qi(r:A→FreeGroup O)(w:I→FreeGroup (O⊕X))
  (ha:b6 (gx r))
  (kp:Submodule.span ℚ (Set.range fun a=>(bb ℚ (r a)).toAdd)=⊤)
  (hb:fj r w)
  (lu:Subsingleton (PresentedGroup (Set.range (aM r w)))):
  Subsingleton (gx r):=by
 exact⟨fun _ _=>j4 r w ha kp hb (lu.elim _ _)⟩
def boundary(R:Type*)[CommRing R](r:A→FreeGroup O):
  (A→₀ R)→ₗ[R] (O→₀ R):=
 Finsupp.linearCombination R fun a=>(bb R (r a)).toAdd
lemma cK(r:A→FreeGroup O)
  (w:I→FreeGroup (O⊕X))
  (h:Function.Bijective (boundary ℤ (aM r w))):
  fj r w:=by
 refine⟨Module.Basis.ofRepr (LinearEquiv.ofBijective _ h).symm,fun t=> ?_⟩
 simp only[Module.Basis.coe_ofRepr,LinearEquiv.symm_symm,LinearEquiv.ofBijective_apply,
  boundary,Finsupp.linearCombination_single,one_smul]
lemma oW(R:Type*)[CommRing R](f:O→X)(u:FreeGroup O):
  (bb R (FreeGroup.map f u)).toAdd=
    Finsupp.lmapDomain R R f (bb R u).toAdd:=by
 have hc:(bb R).comp (FreeGroup.map f)=
   (AddMonoidHom.toMultiplicative (Finsupp.lmapDomain R R f).toAddMonoidHom).comp
     (bb R):=by
  refine FreeGroup.ext_hom _ _ fun o=> ?_
  rw[MonoidHom.comp_apply,MonoidHom.comp_apply,FreeGroup.map.of,ed,ed]
  change ofAdd _=ofAdd (Finsupp.lmapDomain R R f (Finsupp.single o 1))
  rw[Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
 exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hc u)
lemma eO(R:Type*)[CommRing R](r:A→FreeGroup O)
  (w:I→FreeGroup (O⊕X))
  (h:Function.Injective (boundary R (aM r w))):
  Function.Injective (boundary R r):=by
 change LinearIndependent R (fun t=>(bb R (aM r w t)).toAdd)at h
 change LinearIndependent R (fun a=>(bb R (r a)).toAdd)
 apply LinearIndependent.of_comp (Finsupp.lmapDomain R R (Sum.inl:O→O⊕X))
 have hs:=h.comp (Sum.inl:A→A⊕I) Sum.inl_injective
 simpa only[Function.comp_def,aM,Sum.elim_inl,oW]using hs
lemma a5(R:Type*)[CommRing R](r:A→FreeGroup O)
  (h:Subsingleton (gx r)):Function.Surjective (boundary R r):=by
 let S:=(boundary R r).range
 let T:=AddSubgroup.toSubgroup S.toAddSubgroup
 have uR:Subgroup.normalClosure (Set.range r)≤T.comap (bb R):=by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨a,rfl⟩
  change(bb R (r a)).toAdd∈(boundary R r).range
  exact⟨Finsupp.single a 1,by simp[boundary]⟩
 have hs (o:O):Finsupp.single o 1∈S:=by
  have hu:FreeGroup.of o∈Subgroup.normalClosure (Set.range r):=
   PresentedGroup.mk_eq_one_iff.mp (h.elim _ _)
  have hv:=uR hu
  change(bb R (FreeGroup.of o)).toAdd∈S at hv
  simpa using hv
 intro x
 change x∈S
 induction x using Finsupp.induction_linear with
 | zero=>exact S.zero_mem
 | add y z hy hz=>exact S.add_mem hy hz
 | single o c=>simpa[Finsupp.smul_single]using S.smul_mem c (hs o)
lemma m5(r:A→FreeGroup O)(w:I→FreeGroup (O⊕X))
  (ha:b6 (gx r))
  (hD:Function.Surjective (boundary ℚ r))
  (hL:Function.Injective (boundary ℤ (aM r w)))
  (lu:Subsingleton (PresentedGroup (Set.range (aM r w)))):
  Subsingleton (gx r)∧Function.Bijective (boundary ℤ r):=by
 have vs:Function.Bijective (boundary ℤ (aM r w)):=
  ⟨hL,a5 ℤ _ lu⟩
 have kp:=LinearMap.range_eq_top.mpr hD
 rw[boundary,Finsupp.range_linearCombination]at kp
 have vt:=qi r w ha kp (cK r w vs) lu
 exact⟨vt,eO ℤ r w hL,a5 ℤ r vt⟩
end
end ab.bB
namespace aa
open ab.bK ab.bB
section
def cz:Prop:=
 ∀(F L:Type) [Fintype F] [Fintype L] (r:F→FreeGroup L),
  Fintype.card F=Fintype.card L→Function.Bijective (boundary ℚ r)→
  b6 (gx r)
lemma j5
  (h:∀(G:Type) [Group G],b6 G):cz:=
 fun _ _ _ _ _ _ _=>h _
def a1{F L:Type}(r:F→FreeGroup L):Prop:=
 ∃(I U:Type u) (w:I→FreeGroup (L⊕U)),
  Function.Injective (boundary ℤ (aM r w))∧Subsingleton (gx (aM r w))
section tY
variable{T B F L:Type*}
lemma kM(r:T→FreeGroup B)
  (h:Function.Bijective (boundary ℤ r)):
  Function.Injective (boundary ℚ r):=by
 let e:=LinearEquiv.ofBijective (boundary ℤ r) h
 let c:(T→₀ ℤ)→+(T→₀ ℚ):=Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)
 let g:(B→₀ ℤ)→+(T→₀ ℚ):=c.comp e.symm.toLinearMap.toAddMonoidHom
 let f:=Finsupp.linearCombination ℚ (fun b=>g (Finsupp.single b 1))
 have hg:(AddMonoidHom.toMultiplicative f.toAddMonoidHom).comp (bb ℚ)=
   (AddMonoidHom.toMultiplicative g).comp (bb ℤ):=by
  refine FreeGroup.ext_hom _ _ fun b=> ?_
  rw[MonoidHom.comp_apply,MonoidHom.comp_apply,ed,ed]
  change Multiplicative.ofAdd (f (Finsupp.single b 1))=Multiplicative.ofAdd _
  simp[f]
 have left:f.comp (boundary ℚ r)=LinearMap.id:=by
  apply Finsupp.lhom_ext
  intro t x
  have ht:f (bb ℚ (r t)).toAdd=g (bb ℤ (r t)).toAdd:=
   congrArg Multiplicative.toAdd (DFunLike.congr_fun hg (r t))
  have wd:(bb ℤ (r t)).toAdd=e (Finsupp.single t 1):=by
   simp[e,boundary]
  rw[LinearMap.comp_apply,boundary,Finsupp.linearCombination_single,map_smul,
   ht,wd,LinearMap.id_apply]
  change x•c (e.symm (e (Finsupp.single t 1)))=_
  rw[e.symm_apply_apply]
  simp[c,Finsupp.smul_single]
 exact Function.LeftInverse.injective
  (show Function.LeftInverse f (boundary ℚ r)from fun v=>DFunLike.congr_fun left v)
lemma jj(R:Type*)[CommRing R](r:T→FreeGroup B)
  (oX:F→FreeGroup L)(e:F→T)(a:L→B)(he:Function.Injective e)
  (ct:∀i,FreeGroup.map a (oX i)=r (e i))
  (inj:Function.Injective (boundary R r)):
  Function.Injective (boundary R oX):=by
 change LinearIndependent R (fun j=>(bb R (r j)).toAdd)at inj
 change LinearIndependent R (fun i=>(bb R (oX i)).toAdd)
 apply LinearIndependent.of_comp (Finsupp.lmapDomain R R a)
 have hc:(Finsupp.lmapDomain R R a)∘(fun i=>(bb R (oX i)).toAdd)=
   (fun j=>(bb R (r j)).toAdd)∘e:=by
  funext i
  rw[Function.comp_apply,Function.comp_apply,←oW,ct]
 rw[hc]
 exact inj.comp e he
private lemma gd(a:L≃B)(u:FreeGroup L):
  FreeGroup.map a.symm (FreeGroup.map a u)=u:=by
 have h:(FreeGroup.map a.symm).comp (FreeGroup.map a)=MonoidHom.id _:=by
  refine FreeGroup.ext_hom _ _ fun l=> ?_
  simp
 exact DFunLike.congr_fun h u
private lemma nJ(r:T→FreeGroup B)(s:F→FreeGroup L)
  (e:F≃T)(a:L≃B)
  (ct:∀i,FreeGroup.map a (s i)=r (e i))
  (h:Subsingleton (gx r)):Subsingleton (gx s):=by
 apply subsingleton_of_forall_eq (1:gx s)
 intro y
 obtain⟨v,rfl⟩:=PresentedGroup.mk_surjective _ y
 have hv:FreeGroup.map a v∈Subgroup.normalClosure (Set.range r):=
  PresentedGroup.mk_eq_one_iff.mp (h.elim _ _)
 have ht:=lr (FreeGroup.map a.symm) r hv
 rw[gd]at ht
 apply PresentedGroup.mk_eq_one_iff.mpr
 refine Subgroup.normalClosure_mono ?_ ht
 rintro _ ⟨t,rfl⟩
 obtain⟨i,rfl⟩:=e.surjective t
 exact⟨i,by rw[Function.comp_apply,←ct,gd]⟩
end tY
namespace a1
variable{J A:Type}{r:J→FreeGroup A}
lemma inj(h:a1.{u} r):Function.Injective (boundary ℚ r):=by
 obtain⟨I,U,w,hi,hs⟩:=h
 exact eO ℚ r w
  (kM _ ⟨hi,a5 ℤ _ hs⟩)
def ij(F:Finset J)(I:Type u):
  F⊕({j:J//j∉F}⊕I)≃J⊕I:=by
 classical
 exact(Equiv.sumAssoc _ _ _).symm.trans
  (Equiv.sumCongr (Equiv.sumCompl (fun j=>j∈F)) (Equiv.refl I))
def oE{I U:Type u}(r:J→FreeGroup A)(w:I→FreeGroup (A⊕U))
  (F:Finset J)(L:Finset A):
  ({j:J//j∉F}⊕I)→FreeGroup (L⊕({a:A//a∉L}⊕U)):=
 fun i=>FreeGroup.map (ij L U).symm (aM r w (ij F I (.inr i)))
lemma gP (h : a1.{u} r) (F : Finset J) (L : Finset A)
  (s:F→FreeGroup L)
  (ct:∀j,FreeGroup.map (Subtype.val:L→A) (s j)=r j.val):
  ∃(I U:Type u) (w:I→FreeGroup (A⊕U)),
   Function.Injective (boundary ℤ (aM s (oE r w F L)))∧
   Subsingleton (gx (aM s (oE r w F L))):=by
 obtain⟨I,U,w,hi,hs⟩:=h
 let e:=ij F I
 let a:=ij L U
 let w':=oE r w F L
 have hc:∀t,FreeGroup.map a (aM s w' t)=aM r w (e t):=by
  rintro(j | i)
  ·have we:(FreeGroup.map a).comp (FreeGroup.map Sum.inl)=
          (FreeGroup.map (Sum.inl:A→A⊕U)).comp
            (FreeGroup.map (Subtype.val:L→A)):=by
    refine FreeGroup.ext_hom _ _ fun l=> ?_
    rw[MonoidHom.comp_apply,MonoidHom.comp_apply,FreeGroup.map.of,
          FreeGroup.map.of,FreeGroup.map.of,FreeGroup.map.of]
    rfl
   change((FreeGroup.map a).comp (FreeGroup.map Sum.inl)) (s j)=
    FreeGroup.map (Sum.inl:A→A⊕U) (r j.val)
   rw[we,MonoidHom.comp_apply,ct]
  ·exact gd a.symm _
 exact⟨_,_,w,jj ℤ _ _ _ _ e.injective hc hi,
  nJ _ _ e a hc hs⟩
lemma gf(h:a1.{u} r)(F:Finset J)(L:Finset A)
  (s:F→FreeGroup L)
  (ct:∀j,FreeGroup.map (Subtype.val:L→A) (s j)=r j.val):
  a1.{u} s:=by
 obtain⟨I,U,w,hi,hs⟩:=h.gP F L s ct
 exact⟨_,_,oE r w F L,hi,hs⟩
lemma trivial[Fintype J][Fintype A](h:a1.{u} r)
  (ha:cz)(nK:Function.Surjective (boundary ℚ r)):
  Subsingleton (gx r)∧Function.Bijective (boundary ℤ r):=by
 have hi:=h.inj
 have r8:=LinearMap.finrank_le_finrank_of_injective hi
 have tZ:=LinearMap.finrank_le_finrank_of_surjective nK
 have eq:=le_antisymm r8 tZ
 rw[Module.finrank_finsupp_self,Module.finrank_finsupp_self]at eq
 obtain⟨I,U,w,hb,hg⟩:=h
 exact m5 r w (ha J A r eq ⟨hi,nK⟩) nK hb hg
end a1
section vu
variable{D A V E J P:Type}(X:bt D A V E J P)
def cL(i:D):FreeGroup A:=
 if(X.aP i).2 then FreeGroup.of (X.ai i)else(FreeGroup.of (X.ai i))⁻¹
def aY(w:List D):FreeGroup A:=
 (w.map (cL X)).prod
def sX(bs:J→List D):Prop:=
 ∀j,∀i∈bs j,∃p∈X.tL (X.ai i),X.ax p=j
def aR(F:Finset J)(L:Finset A):Prop:=
 ∀j∈F,∀a,∀p∈X.tL a,X.ax p=j→a∈L
def nL(bs:J→List D)(F:Finset J)(L:Finset A)
  (r:F→FreeGroup L):Prop:=
 ∀j,FreeGroup.map (Subtype.val:L→A) (r j)=aY X (bs j.val)
structure d3 where
 bs:J→List D
 qj:sX X bs
 bT:a1.{u} (aY X∘bs)
lemma oF(L:Finset A)(w:List D)
  (dD:∀i∈w,X.ai i∈L):
  ∃r:FreeGroup L,FreeGroup.map (Subtype.val:L→A) r=aY X w:=by
 induction w with
 | nil=>exact⟨1,by simp[aY]⟩
 | cons i w ih=>
  obtain⟨r,hr⟩:=ih (fun j hj=>dD j (List.mem_cons_of_mem _ hj))
  let l:L:=⟨X.ai i,dD _ (List.mem_cons_self ..)⟩
  let x:=FreeGroup.of l
  refine⟨(if(X.aP i).2 then x else x⁻¹)*r,?_⟩
  rw[map_mul,hr]
  change _*aY X w=cL X i*aY X w
  cases h:(X.aP i).2<;>simp[cL,x,l,h]
namespace d3
variable{X}(Y:d3.{u} X)
lemma gf(F:Finset J)(L:Finset A)(hs:aR X F L):
  ∃r:F→FreeGroup L,nL X Y.bs F L r∧a1.{u} r:=by
 have wg:∀j:F,∀i∈Y.bs j.val,X.ai i∈L:=by
  intro j i hi
  obtain⟨p,hp,hj⟩:=Y.qj _ _ hi
  exact hs j.val j.property _ p hp hj
 choose r hr using fun j:F=>oF X L (Y.bs j.val) (wg j)
 exact⟨r,hr,Y.bT.gf F L r hr⟩
lemma lv(ha:cz)(F:Finset J)(L:Finset A)
  (_ne:F.Nonempty)(hs:aR X F L)(eq:F.card=L.card):
  ∃r:F→FreeGroup L,nL X Y.bs F L r∧
   Subsingleton (gx r)∧Function.Bijective (boundary ℤ r):=by
 obtain⟨r,hr,h⟩:=Y.gf F L hs
 have uS:Module.finrank ℚ (F→₀ ℚ)=Module.finrank ℚ (L→₀ ℚ):=by
  simpa only[Module.finrank_finsupp_self,Fintype.card_coe]using eq
 have nK:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank uS).mp h.inj
 exact⟨r,hr,h.trivial ha nK⟩
end d3
end vu
end
end aa
namespace aa
open ab.bK ab.bB
section
namespace bc
section sY
variable{F L I U:Type*}
def cm:FreeGroup (L⊕U)→*FreeGroup U:=
 FreeGroup.lift (Sum.elim (fun _=>1) FreeGroup.of)
lemma rb(x:FreeGroup L):
  cm (FreeGroup.map (Sum.inl:L→L⊕U) x)=1:=by
 have h:cm.comp (FreeGroup.map (Sum.inl:L→L⊕U))=1:=by
  refine FreeGroup.ext_hom _ _ fun l=> ?_
  simp[cm]
 exact DFunLike.congr_fun h x
lemma mG(x:FreeGroup U):
  cm (FreeGroup.map (Sum.inr:U→L⊕U) x)=x:=by
 have h:cm.comp (FreeGroup.map (Sum.inr:U→L⊕U))=MonoidHom.id _:=by
  refine FreeGroup.ext_hom _ _ fun l=> ?_
  simp[cm]
 exact DFunLike.congr_fun h x
variable(r:F→FreeGroup L)(w:I→FreeGroup (L⊕U))
def np:gx (aM r w)→*gx (cm∘w):=
 QuotientGroup.lift _ ((PresentedGroup.mk _).comp cm) (by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨j | i,rfl⟩
  ·change PresentedGroup.mk (Set.range (cm∘w))
    (cm (FreeGroup.map (Sum.inl:L→L⊕U) (r j)))=1
   rw[rb,map_one]
  ·exact PresentedGroup.one_of_mem (Set.mem_range_self i))
lemma gL(h:Subsingleton (gx r))(x:FreeGroup (L⊕U)):
  PresentedGroup.mk (Set.range (aM r w)) (FreeGroup.map Sum.inr (cm x))=
   PresentedGroup.mk (Set.range (aM r w)) x:=by
 let q:=PresentedGroup.mk (Set.range (aM r w))
 have hh:(q.comp (FreeGroup.map Sum.inr)).comp cm=q:=by
  refine FreeGroup.ext_hom _ _ fun y=> ?_
  cases y with
  | inl l=>
   simp only[MonoidHom.comp_apply,cm,FreeGroup.lift_apply_of,Sum.elim_inl,map_one]
   have he:=congrArg (mf r w)
    (h.elim (PresentedGroup.mk _ (FreeGroup.of l)) 1)
   rw[map_one]at he
   change q (FreeGroup.map Sum.inl (FreeGroup.of l))=1 at he
   rw[FreeGroup.map.of]at he
   exact he.symm
  | inr u=>simp[cm]
 exact DFunLike.congr_fun hh x
def sZ(h:Subsingleton (gx r)):gx (cm∘w)→*gx (aM r w):=
 QuotientGroup.lift _ ((PresentedGroup.mk _).comp (FreeGroup.map Sum.inr)) (by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨i,rfl⟩
  change PresentedGroup.mk (Set.range (aM r w))
   (FreeGroup.map Sum.inr (cm (w i)))=1
  rw[gL r w h]
  exact PresentedGroup.one_of_mem (Set.mem_range_self (f:=aM r w) (Sum.inr i)))
def kq(h:Subsingleton (gx r)):
  gx (aM r w)≃*gx (cm∘w):=by
 refine MonoidHom.toMulEquiv (np r w) (sZ r w h) ?_ ?_
 ·apply MonoidHom.ext
  intro y
  obtain⟨x,rfl⟩:=PresentedGroup.mk_surjective _ y
  exact gL r w h x
 ·apply MonoidHom.ext
  intro y
  obtain⟨x,rfl⟩:=PresentedGroup.mk_surjective _ y
  exact congrArg (PresentedGroup.mk _) (mG (L:=L) x)
lemma kr(c:U→ℤ)(x:FreeGroup (L⊕U)):
  bx c (cm x)=bx (Sum.elim (fun _=>0) c) x:=by
 have hh:(bx c).comp cm=bx (Sum.elim (fun _:L=>0) c):=by
  refine FreeGroup.ext_hom _ _ fun y=> ?_
  cases y<;>simp[cm]
 exact DFunLike.congr_fun hh x
open scoped Classical in
lemma ee(s:I→FreeGroup U)
  (c:I→U→ℤ)
  (hc:∀i j,bx (c j) (s i)=Multiplicative.ofAdd (if i=j then 1 else 0)):
  Function.Injective (boundary ℤ s):=by
 intro v v' hv
 ext j
 let f:=Finsupp.linearCombination ℤ (c j)
 have hf:(AddMonoidHom.toMultiplicative f.toAddMonoidHom).comp (bb ℤ)=
   bx (c j):=by
  refine FreeGroup.ext_hom _ _ fun x=> ?_
  rw[MonoidHom.comp_apply,ed,fa]
  change Multiplicative.ofAdd (f (Finsupp.single x 1))=_
  simp[f]
 have he:f.comp (boundary ℤ s)=Finsupp.lapply j:=by
  apply Finsupp.lhom_ext
  intro i x
  have hi:f (bb ℤ (s i)).toAdd=if i=j then 1 else 0:=
   congrArg Multiplicative.toAdd ((DFunLike.congr_fun hf (s i)).trans (hc i j))
  rw[LinearMap.comp_apply,boundary,Finsupp.linearCombination_single,map_smul,hi]
  change x•_=(Finsupp.single i x) j
  by_cases h:i=j<;>simp[h]
 have hh:(f.comp (boundary ℤ s)) v=(f.comp (boundary ℤ s)) v':=congrArg f hv
 rw[he]at hh
 exact hh
lemma jk(h:Subsingleton (gx r))
  (inj:Function.Injective (boundary ℤ (aM r w)))
  (hg:Subsingleton (gx (aM r w))):
  Function.Injective (boundary ℤ (cm∘w)):=by
 have span:=LinearMap.range_eq_top.mpr (a5 ℚ r h)
 rw[boundary,Finsupp.range_linearCombination]at span
 obtain⟨c,hc⟩:=me r w span (cK r w
  ⟨inj,a5 ℤ _ hg⟩)
 apply ee _ c
 intro i j
 rw[Function.comp_apply,kr]
 exact hc i j
end sY
section r9
variable{J A:Type}(q:J→FreeGroup A)(F:Finset J)(L:Finset A)
def ck(L:Finset A):L⊕{a:A//a∉L}≃A:=by
 classical
 exact Equiv.sumCompl (fun a=>a∈L)
def bE:{j:J//j∉F}→FreeGroup (L⊕{a:A//a∉L}):=
 fun j=>FreeGroup.map (ck L).symm (q j.val)
def fk:{j:J//j∉F}→FreeGroup {a:A//a∉L}:=
 cm∘bE q F L
def rename{B:Type}(a:B≃A):FreeGroup B≃*FreeGroup A:=
 MonoidHom.toMulEquiv (FreeGroup.map a) (FreeGroup.map a.symm)
  (by refine FreeGroup.ext_hom _ _ fun b=> ?_;simp)
  (by refine FreeGroup.ext_hom _ _ fun b=> ?_;simp)
def rd(s:F→FreeGroup L)
  (ct:∀j,FreeGroup.map (Subtype.val:L→A) (s j)=q j.val):
  gx (aM s (bE q F L))≃*gx q:=by
 let e:=ck F
 let a:=ck L
 let g:=rename a
 have hr:(⇑g.toMonoidHom)∘aM s (bE q F L)=q∘e:=by
  funext j
  cases j with
  | inl t=>
   change FreeGroup.map a (FreeGroup.map Sum.inl (s t))=q t.val
   rw[FreeGroup.map.comp]
   exact ct t
  | inr i=>
   change FreeGroup.map a (FreeGroup.map a.symm (q i.val))=q i.val
   rw[FreeGroup.map.comp,Equiv.self_comp_symm,FreeGroup.map.id]
 refine QuotientGroup.congr (Subgroup.normalClosure (Set.range (aM s (bE q F L))))
  (Subgroup.normalClosure (Set.range q)) g ?_
 change Subgroup.map g.toMonoidHom _=_
 rw[Subgroup.map_normalClosure _ g.toMonoidHom g.surjective,←Set.range_comp,hr,
  e.surjective.range_comp]
def kN(s:F→FreeGroup L)
  (ct:∀j,FreeGroup.map (Subtype.val:L→A) (s j)=q j.val)
  (h:Subsingleton (gx s)):gx q≃*gx (fk q F L):=
 (rd q F L s ct).symm.trans (kq s (bE q F L) h)
lemma nM{I U:Type u}(w:I→FreeGroup (A⊕U)):
  cm∘a1.oE q w F L=
   aM (fk q F L) (fun i=>cm (a1.oE q w F L (.inr i))):=by
 funext t
 cases t with
 | inr i=>rfl
 | inl j=>
  let a:=ck L
  let b:=a1.ij L U
  let d:=Sum.map (id:L→L)
   (Sum.inl:{x:A//x∉L}→{x:A//x∉L}⊕U)
  have hd:b.symm∘(Sum.inl:A→A⊕U)=d∘a.symm:=by
   funext x
   obtain⟨y,rfl⟩:=a.surjective x
   rw[Function.comp_apply,Function.comp_apply,a.symm_apply_apply]
   apply b.symm_apply_eq.mpr
   cases y<;>rfl
  have he:cm.comp (FreeGroup.map d)=
    (FreeGroup.map Sum.inl).comp (cm (L:=L)):=by
   refine FreeGroup.ext_hom _ _ fun x=> ?_
   cases x<;>simp[d,cm]
  change cm (FreeGroup.map b.symm (FreeGroup.map Sum.inl (q j.val)))=
   FreeGroup.map Sum.inl (cm (FreeGroup.map a.symm (q j.val)))
  rw[FreeGroup.map.comp,hd,←FreeGroup.map.comp]
  exact DFunLike.congr_fun he _
lemma bT (s:F→FreeGroup L)
  (ct:∀j,FreeGroup.map (Subtype.val:L→A) (s j)=q j.val)
  (h:Subsingleton (gx s))(H:a1.{u} q):
  a1.{u} (fk q F L):=by
 obtain⟨I,U,w,hi,hg⟩:=H.gP F L s ct
 have hm:=jk s _ h hi hg
 have hs:Subsingleton (gx (cm∘a1.oE q w F L)):=by
  let e:=kq s (a1.oE q w F L) h
  exact⟨fun x y=>e.symm.injective (hg.elim _ _)⟩
 rw[nM]at hm hs
 exact⟨I,U,_,hm,hs⟩
end r9
section vv
variable{D A V E J P:Type}
def a9(L:Finset A):FreeGroup A→*FreeGroup {a:A//a∉L}:=
 cm.comp (FreeGroup.map (ck L).symm)
lemma qk(L:Finset A)(a:A)(ha:a∈L):
  a9 L (FreeGroup.of a)=1:=by
 have h:(ck L).symm a=Sum.inl ⟨a,ha⟩:=
  (ck L).symm_apply_eq.mpr rfl
 simp[a9,h,cm]
lemma jl(L:Finset A)(a:A)(ha:a∉L):
  a9 L (FreeGroup.of a)=FreeGroup.of ⟨a,ha⟩:=by
 have h:(ck L).symm a=Sum.inr ⟨a,ha⟩:=
  (ck L).symm_apply_eq.mpr rfl
 simp[a9,h,cm]
lemma jm(L:Finset A)(x:FreeGroup {a:A//a∉L}):
  a9 L (FreeGroup.map Subtype.val x)=x:=by
 have h:(a9 L).comp (FreeGroup.map (Subtype.val:{a:A//a∉L}→A))=
   MonoidHom.id _:=by
  refine FreeGroup.ext_hom _ _ fun a=> ?_
  rw[MonoidHom.comp_apply,FreeGroup.map.of,jl _ _ a.property]
  rfl
 exact DFunLike.congr_fun h x
variable[DecidableEq A](X:bt D A V E J P)(L:Finset A)
def bX(w:List D):List D:=
 w.filter (fun i=>X.ai i∉L)
lemma sa(w:List D):
  FreeGroup.map Subtype.val (a9 L (aY X w))=aY X (bX X L w):=by
 induction w with
 | nil=>simp[bX,aY]
 | cons i w ih=>
  rw[show aY X (i::w)=cL X i*aY X w from rfl,
    map_mul,map_mul,ih]
  by_cases h:X.ai i∈L
  ·have vw:bX X L (i::w)=bX X L w:=by simp[bX,h]
   rw[vw]
   cases b:(X.aP i).2<;>simp[cL,b,qk L _ h]
  ·have vx:bX X L (i::w)=i::bX X L w:=by simp[bX,h]
   rw[vx,show aY X (i::bX X L w)=
    cL X i*aY X (bX X L w)from rfl]
   cases b:(X.aP i).2<;>simp[cL,b,jl L _ h]
lemma lx(bs:J→List D)(F:Finset J)(j:{j:J//j∉F}):
  FreeGroup.map Subtype.val (fk (aY X∘bs) F L j)=
   aY X (bX X L (bs j.val)):=
 sa X L _
end vv
end bc
namespace d3
variable{D A V E J P:Type}{X:bt D A V E J P}(Y:d3.{u} X)
lemma s3(ha:cz)(F:Finset J)(L:Finset A)
  (ne:F.Nonempty)(hs:aR X F L)(eq:F.card=L.card):
  let q:=aY X∘Y.bs
  Nonempty (gx q≃*gx (bc.fk q F L))∧
   a1.{u} (bc.fk q F L):=by
 obtain⟨r,hr,hg,_⟩:=Y.lv ha F L ne hs eq
 exact⟨⟨bc.kN _ F L r hr hg⟩,bc.bT _ F L r hr hg Y.bT⟩
lemma jn[DecidableEq A](ha:cz)
  (F:Finset J)(L:Finset A)(ne:F.Nonempty)(hs:aR X F L)
  (eq:F.card=L.card)(j:J)(hj:j∉F):
  aY X (bc.bX X L (Y.bs j))≠1:=by
 let q:=bc.fk (aY X∘Y.bs) F L
 let t:{j:J//j∉F}:=⟨j,hj⟩
 have inj:Function.Injective (boundary ℚ q):=(Y.s3 ha F L ne hs eq).2.inj
 intro h
 have hq:FreeGroup.map Subtype.val (q t)=1:=
  (bc.lx X L Y.bs F t).trans h
 have ht:q t=1:=by
  rw[←bc.jm L (q t),hq,map_one]
 have hz:(Finsupp.single t (1:ℚ))=0:=by
  apply inj
  simp[boundary,ht]
 have:=DFunLike.congr_fun hz t
 simp at this
lemma kO[DecidableEq A](ha:cz)
  (F:Finset J)(L:Finset A)(ne:F.Nonempty)(hs:aR X F L)
  (eq:F.card=L.card)(j:J)(hj:j∉F):
  bc.bX X L (Y.bs j)≠[]:=by
 intro h
 exact Y.jn ha F L ne hs eq j hj (by simp[h,aY])
end d3
end
end aa
namespace aa
open ab.bB
section
namespace oY
section sb
variable{A B J:Type*}{r:J→FreeGroup A}{s:J→FreeGroup B}
lemma oZ{G:Type*}[Group G]{v w:J→G}
  (hc:∀j,IsConj (v j) (w j)):
  Subgroup.normalClosure (Set.range w)≤Subgroup.normalClosure (Set.range v):=by
 apply Subgroup.normalClosure_le_normal
 rintro _ ⟨j,rfl⟩
 exact Subgroup.conjugatesOfSet_subset_normalClosure
  (Group.mem_conjugatesOfSet_iff.mpr ⟨v j,Set.mem_range_self j,hc j⟩)
def kN(e:FreeGroup A≃*FreeGroup B)
  (hc:∀j,IsConj (e (r j)) (s j)):gx r≃*gx s:=by
 refine QuotientGroup.congr (Subgroup.normalClosure (Set.range r))
  (Subgroup.normalClosure (Set.range s)) e ?_
 change Subgroup.map e.toMonoidHom _=_
 rw[Subgroup.map_normalClosure _ e.toMonoidHom e.surjective,←Set.range_comp]
 exact le_antisymm (oZ (fun j=>(hc j).symm)) (oZ hc)
lemma jk(R:Type*)[CommRing R](e:FreeGroup A≃*FreeGroup B)
  (hc:∀j,IsConj (e (r j)) (s j))(hi:Function.Injective (boundary R r)):
  Function.Injective (boundary R s):=by
 let f:=Finsupp.linearCombination R
  (fun b=>(bb R (e.symm (FreeGroup.of b))).toAdd)
 have hf:(AddMonoidHom.toMultiplicative f.toAddMonoidHom).comp (bb R)=
   (bb R).comp e.symm.toMonoidHom:=by
  refine FreeGroup.ext_hom _ _ fun b=> ?_
  rw[MonoidHom.comp_apply,ed]
  change Multiplicative.ofAdd (f (Finsupp.single b 1))=bb R (e.symm (FreeGroup.of b))
  simp[f]
 have hd:f.comp (boundary R s)=boundary R r:=by
  apply Finsupp.lhom_ext
  intro j x
  have hj:f (bb R (s j)).toAdd=(bb R (r j)).toAdd:=by
   have h:f (bb R (s j)).toAdd=(bb R (e.symm (s j))).toAdd:=
    congrArg Multiplicative.toAdd (DFunLike.congr_fun hf (s j))
   obtain⟨c,tW⟩:=isConj_iff.mp (hc j)
   rw[h,←tW,map_mul e.symm,map_mul e.symm,map_inv e.symm,e.symm_apply_apply,
    map_mul (bb R),map_mul (bb R),map_inv (bb R),
    mul_comm _ (bb R (r j)),mul_inv_cancel_right]
  rw[LinearMap.comp_apply,boundary,boundary,Finsupp.linearCombination_single,
   Finsupp.linearCombination_single,map_smul,hj]
 intro v v' hv
 apply hi
 rw[←hd]
 exact congrArg f hv
end sb
section se
variable{A B U:Type*}
def b9(U:Type*)(e:FreeGroup A≃*FreeGroup B):
  FreeGroup (A⊕U)→*FreeGroup (B⊕U):=
 FreeGroup.lift (Sum.elim (fun a=>FreeGroup.map Sum.inl (e (FreeGroup.of a)))
  (fun u=>FreeGroup.of (Sum.inr u)))
@[simp] lemma jo (e : FreeGroup A ≃* FreeGroup B) (x : FreeGroup A) :
  b9 U e (FreeGroup.map Sum.inl x)=FreeGroup.map Sum.inl (e x):=by
 have h:(b9 U e).comp (FreeGroup.map Sum.inl)=
   (FreeGroup.map Sum.inl).comp e.toMonoidHom:=by
  refine FreeGroup.ext_hom _ _ fun a=> ?_
  simp[b9]
 exact DFunLike.congr_fun h x
@[simp] lemma t3 (e : FreeGroup A ≃* FreeGroup B) (u : U) :
  b9 U e (FreeGroup.of (Sum.inr u))=FreeGroup.of (Sum.inr u):=by
 simp[b9]
lemma jq(U:Type*)(e:FreeGroup A≃*FreeGroup B):
  (b9 U e.symm).comp (b9 U e)=MonoidHom.id _:=by
 refine FreeGroup.ext_hom _ _ fun x=> ?_
 cases x with
 | inl a=>
  change b9 U e.symm (b9 U e (FreeGroup.of (Sum.inl a)))=_
  rw[←FreeGroup.map.of,jo,jo,e.symm_apply_apply,FreeGroup.map.of]
  rfl
 | inr u=>simp
def ql(U:Type*)(e:FreeGroup A≃*FreeGroup B):
  FreeGroup (A⊕U)≃*FreeGroup (B⊕U):=
 MonoidHom.toMulEquiv (b9 U e) (b9 U e.symm)
  (jq U e) (jq U e.symm)
end se
end oY
namespace a1
variable{A B J:Type}{r:J→FreeGroup A}{s:J→FreeGroup B}
lemma ly(h:a1.{u} r)(e:FreeGroup A≃*FreeGroup B)
  (hc:∀j,IsConj (e (r j)) (s j)):a1.{u} s:=by
 obtain⟨I,U,w,hi,hg⟩:=h
 let E:=oY.ql U e
 have tW:∀t,IsConj (E (aM r w t)) (aM s (E∘w) t):=by
  rintro(j | i)
  ·obtain⟨c,tW⟩:=isConj_iff.mp (hc j)
   change IsConj (oY.b9 U e (FreeGroup.map Sum.inl (r j)))
    (FreeGroup.map Sum.inl (s j))
   rw[oY.jo,←tW,map_mul,map_mul,map_inv]
   exact isConj_iff.mpr ⟨_,rfl⟩
  ·exact IsConj.refl _
 let f:=oY.kN E tW
 exact⟨I,U,E∘w,oY.jk ℤ E tW hi,
  ⟨fun x y=>f.symm.injective (hg.elim _ _)⟩⟩
end a1
end
end aa
namespace aa
open Topology ab.Topology
open scoped Topology.Homotopy
lemma iQ{X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
  (e:ContinuousMap.HomotopyEquiv X Y)(x:X)
  (hx:¬d1 (FundamentalGroup X x)):
  ¬d1 (FundamentalGroup Y (e x)):=by
 let E:=FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
 let φ:FundamentalGroup X x≃*FundamentalGroup Y (e x):=
  E.fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk x)
 rintro⟨χ,tV⟩
 exact hx ⟨χ.comp φ.toMonoidHom,tV.comp φ.surjective⟩
end aa
namespace aa.an
open Set Metric Topology ab.Topology
open dz.af.aK
open scoped unitInterval Topology.Homotopy
abbrev V:=Fin 2→ℝ
abbrev s4:=sphere (0:V) 1
def cn:C(s4,aE 2):=
 ⟨fun x=>⟨x.val,sphere_subset_closedBall x.property⟩,
   continuous_subtype_val.subtype_mk _⟩
end aa.an
namespace aa
open Set Metric Topology ab.Topology
open dz.af.aK
open scoped unitInterval Topology.Homotopy
namespace an
section qm
abbrev mg (n:ℕ):=I^(Fin n)
variable{n:ℕ}
def cT:C(mg n,aE n) where
 toFun x:=⟨fun i=>2*(x i:ℝ)-1,by
  rw[mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw[Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith[(x i).2.1],by linarith[(x i).2.2]⟩⟩
 continuous_toFun:=by fun_prop
lemma g6(x:aE n)(i:Fin n):-1≤x.val i∧x.val i≤1:=by
 have hx:=x.property
 rw[mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]at hx
 simpa only[Real.norm_eq_abs,abs_le]using hx i
def cU:C(aE n,mg n) where
 toFun x i:=⟨(x.val i+1)/2,by
  obtain⟨r8,tZ⟩:=g6 x i
  exact⟨by linarith,by linarith⟩⟩
 continuous_toFun:=by
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  have hv:Continuous (fun x:aE n=>x.val i):=
   (continuous_apply i).comp continuous_subtype_val
  exact(hv.add (continuous_const (y:=(1:ℝ)))).div_const (2:ℝ)
lemma dU(x:aE n):cT (cU x)=x:=by
 apply Subtype.ext
 funext i
 change 2*((x.val i+1)/2)-1=x.val i
 ring
lemma bP(x:mg n):cU (cT x)=x:=by
 funext i
 apply Subtype.ext
 change(2*(x i:ℝ)-1+1)/2=(x i:ℝ)
 ring
lemma dV{x:mg n}(hx:x∈Cube.boundary (Fin n)):(cT x).val∈sphere 0 1:=by
 have h:=(cT x).property
 rw[mem_closedBall,dist_zero_right]at h
 rw[mem_sphere,dist_zero_right]
 apply h.eq_of_not_lt
 intro hl
 obtain⟨i,hi⟩:=hx
 have vT:=(pi_norm_lt_iff zero_lt_one).mp hl i
 change ‖2*(x i:ℝ)-1‖ <1 at vT
 rcases hi with hi | hi<;>norm_num[hi]at vT
lemma ik{x:aE n}(hx:x.val∈sphere 0 1):cU x∈Cube.boundary (Fin n):=by
 rw[mem_sphere,dist_zero_right]at hx
 by_contra hn
 have h: ‖x.val‖ <1:=by
  apply(pi_norm_lt_iff zero_lt_one).mpr
  intro i
  obtain⟨r8,tZ⟩:=g6 x i
  rw[Real.norm_eq_abs,abs_lt]
  constructor
  ·apply lt_of_le_of_ne r8
   intro hi
   apply hn
   refine⟨i,Or.inl (Subtype.ext ?_)⟩
   change(x.val i+1)/2=(0:ℝ)
   linarith
  ·apply lt_of_le_of_ne tZ
   intro hi
   apply hn
   refine⟨i,Or.inr (Subtype.ext ?_)⟩
   change(x.val i+1)/2=(1:ℝ)
   linarith
 exact h.ne hx
end qm
end an
end aa
namespace aa.dv
open Set Metric Topology ab.Topology
open dz.af.aK dz.af.aQ
open scoped unitInterval Topology.Homotopy
variable{X Y J:Type*}[TopologicalSpace X][TopologicalSpace Y]{n:ℕ}
open an in
lemma tM(y:Y)(hp:Subsingleton (π_ n Y y))
  (f:C(aE n,Y))(hb:∀z:aE n, ‖z.val‖ =1→f z=y):
  f.HomotopicRel (ContinuousMap.const _ y) {z | ‖z.val‖ =1}:=by
 let g:Ω^ (Fin n) Y y:=⟨f.comp cT,fun z hz=>hb (cT z)
  (by simpa only[mem_sphere,dist_zero_right]using dV hz)⟩
 have hh:GenLoop.Homotopic g GenLoop.const:=
  Quotient.exact (hp.elim (⟦g⟧:π_ n Y y) ⟦GenLoop.const⟧)
 obtain⟨H⟩:=hh
 refine ⟨{ toFun := fun p => H (p.1, cU p.2)
           continuous_toFun:=H.continuous.comp
            (continuous_fst.prodMk (cU.continuous.comp continuous_snd))
           map_zero_left:= ?_
           map_one_left:=fun z=>H.apply_one (cU z)
           prop':= ?_}⟩
 ·intro z
  exact(H.apply_zero (cU z)).trans (congrArg f (dU z))
 ·intro t z hz
  have hr:z.val∈sphere 0 1:=by rw[mem_sphere,dist_zero_right];exact hz
  exact(H.eq_fst t (ik hr)).trans (congrArg f (dU z))
open ab.cR in
def attach(a:ar X J n)(j:J):C(bo n,a.aL):=
 ⟨fun b=>⟨a.ah j (av n b),a.boundary _ _ (by
   change ‖b.val‖ =1
   simpa only[mem_sphere,dist_zero_right]using b.property)⟩,
   ((a.ah j).continuous.comp (av n).continuous).subtype_mk _⟩
lemma fu(a:ar X J n)(l:C(a.aL,Y))(d:J→C(aE n,Y))
  (h:∀j (z:aE n) (hz: ‖z.val‖ =1),
    d j z=l ⟨a.ah j z,a.boundary j z hz⟩):
  ∃g:C(X,Y),(∀x:a.aL,g x.val=l x)∧∀j z,g (a.ah j z)=d j z:=by
 let u:C(a.kn,Y):=
  ⟨Sum.elim l (fun p=>d p.1 p.2),
    continuous_sum_dom.mpr ⟨l.continuous,continuous_sigma fun j=>(d j).continuous⟩⟩
 let q:C(a.kn,X):=⟨a.q,a.aG.continuous⟩
 have hq:IsQuotientMap q:=a.aG
 have ks (p:a.kn) (hp:a.q p∈a.aL):u p=l ⟨a.q p,hp⟩:=by
  rcases p with x | ⟨j,z⟩
  ·rfl
  ·have he:=(a.gG _).mpr hp
   change a.d7 (a.ah j z)=1 at he
   rw[a.c3]at he
   exact h j z he
 have hf:Function.FactorsThrough u q:=by
  intro p r he
  change a.q p=a.q r at he
  by_cases hp:a.q p∈a.aL
  ·have hr:a.q r∈a.aL:=he▸hp
   exact(ks p hp).trans ((congrArg l (Subtype.ext he)).trans (ks r hr).symm)
  have hr:a.q r∉a.aL:=he▸hp
  rcases p with x | ⟨j,z⟩
  ·exact(hp x.property).elim
  rcases r with x | ⟨k,w⟩
  ·exact(hr x.property).elim
  have hz:=lt_of_le_of_ne (ar.bz z) (fun h=>hp (a.boundary j z h))
  have hw:=lt_of_le_of_ne (ar.bz w) (fun h=>hr (a.boundary k w h))
  obtain⟨rfl,rfl⟩:=a.bG j k z w hz hw he
  rfl
 exact⟨hq.lift u hf,
  fun x=>DFunLike.congr_fun (hq.lift_comp u hf) (.inl x),
  fun j z=>DFunLike.congr_fun (hq.lift_comp u hf) (.inr ⟨j,z⟩)⟩
end aa.dv
namespace aa
open ab.bK ab.bB
namespace bc
variable{F L I U:Type*}
lemma py(s:F→FreeGroup L)(w:I→FreeGroup (L⊕U)):
  Function.Surjective (np s w):=by
 intro y
 obtain⟨x,rfl⟩:=PresentedGroup.mk_surjective _ y
 refine⟨PresentedGroup.mk _ (FreeGroup.map Sum.inr x),?_⟩
 exact congrArg (PresentedGroup.mk _) (mG (L:=L) x)
lemma kP(s:F→FreeGroup L)(w:I→FreeGroup (L⊕U))
  (nK:Function.Surjective (boundary ℚ s))
  (inj:Function.Injective (boundary ℤ (aM s w)))
  (hg:Subsingleton (gx (aM s w))):
  Function.Injective (boundary ℤ (cm∘w)):=by
 have span:=LinearMap.range_eq_top.mpr nK
 rw[boundary,Finsupp.range_linearCombination]at span
 obtain⟨c,hc⟩:=me s w span (cK s w
  ⟨inj,a5 ℤ _ hg⟩)
 apply ee _ c
 intro i j
 rw[Function.comp_apply,kr]
 exact hc i j
lemma m6{J A:Type}(q:J→FreeGroup A)(F:Finset J)(L:Finset A)
  (s:F→FreeGroup L)
  (ct:∀j,FreeGroup.map (Subtype.val:L→A) (s j)=q j.val)
  (nK:Function.Surjective (boundary ℚ s))(H:a1.{u} q):
  a1.{u} (fk q F L):=by
 obtain⟨I,U,w,hi,hg⟩:=H.gP F L s ct
 have hm:=kP s _ nK hi hg
 have hs:Subsingleton (gx (cm∘a1.oE q w F L)):=by
  let:=hg
  exact(py s (a1.oE q w F L)).subsingleton
 rw[nM]at hm hs
 exact⟨I,U,_,hm,hs⟩
end bc
lemma d3.m7{D A V E J P:Type}{X:bt D A V E J P}
  (Y:d3.{u} X)(F:Finset J)(L:Finset A)(hs:aR X F L)
  (eq:F.card=L.card):
  a1.{u} (bc.fk (aY X∘Y.bs) F L):=by
 obtain⟨r,hr,h⟩:=Y.gf F L hs
 have uS:Module.finrank ℚ (F→₀ ℚ)=Module.finrank ℚ (L→₀ ℚ):=by
  simpa only[Module.finrank_finsupp_self,Fintype.card_coe]using eq
 have nK:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank uS).mp h.inj
 exact bc.m6 _ _ _ r hr nK Y.bT
end aa
namespace aa
open Set Metric Topology ab.Topology ab.bB
open dz.af.aK dz.af.aQ
open scoped unitInterval Topology.Homotopy
namespace au
variable{X Y J L:Type*}[TopologicalSpace X][TopologicalSpace Y]
lemma vy{G:Type*}[CommGroup G]{r:J→FreeGroup L}
  (s5:Function.Bijective (boundary ℤ r))(v:J→G):
  ∃φ:FreeGroup L→*G,∀j,φ (r j)=v j:=by
 let e:=LinearEquiv.ofBijective (boundary ℤ r) s5
 let d:=Finsupp.linearCombination ℤ (fun j=>Additive.ofMul (v j))
 let p:=d.comp e.symm.toLinearMap
 let φ:FreeGroup L→*G:=
  { toFun := fun w => (p (bb ℤ w).toAdd).toMul
    map_one':=by simp
    map_mul':=by intro a b;simp}
 refine⟨φ,fun j=> ?_⟩
 have he:(bb ℤ (r j)).toAdd=e (Finsupp.single j 1):=by
  simp[e,boundary]
 change(d (e.symm (bb ℤ (r j)).toAdd)).toMul=_
 rw[he,e.symm_apply_apply]
 simp[d]
abbrev s6:={j:Fin 2//j≠0}
def mh:s6:=⟨1,by decide⟩
abbrev lz (x:X):=Ω^ s6 X x
abbrev gg (x:X):lz x:=GenLoop.const
lemma qn(j:s6):j=mh:=by
 apply Subtype.ext
 change j.val=1
 have h:=j.property
 omega
lemma rf(x:X)(p q:FundamentalGroup (lz x) (gg x)):
  p*q=q*p:=by
 let e:=homotopyGroupEquivFundamentalGroup (x:=x) (0:Fin 2)
 have ex (p q:π_ 2 X x):e (p*q)=e p*e q:=by
  obtain⟨p⟩:=p
  obtain⟨q⟩:=q
  refine(congrArg e (HomotopyGroup.mul_spec (i:=(0:Fin 2)) (p:=p) (q:=q))).trans ?_
  rw[←GenLoop.fromLoop_trans_toLoop]
  let t:=(GenLoop.toLoop (0:Fin 2) q).trans (GenLoop.toLoop 0 p)
  exact congrArg (fun w=>FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk w))
   (GenLoop.to_from 0 t)
 obtain⟨p,rfl⟩:=e.surjective p
 obtain⟨q,rfl⟩:=e.surjective q
 exact(ex p q).symm.trans ((congrArg e (mul_comm p q)).trans (ex q p))
structure b3(L:Type*)(x:X)where
 edge:L→Path x x
 aG:IsQuotientMap (Sum.elim (fun _:Unit=>x)
  (fun p:Σ _:L,I=>edge p.1 p.2))
 fC:∀l t,edge l t=x→t=0∨t=1
 bG:∀l k s t,edge l s≠x→edge l s=edge k t→l=k∧s=t
lemma b3.fu{x:X}(b:b3 L x)(y:Y)(p:L→Path y y):
  ∃f:C(X,Y),f x=y∧∀l t,f (b.edge l t)=p l t:=by
 let u:C(Unit⊕(Σ _:L,I),Y):=
  ⟨Sum.elim (fun _=>y) (fun z=>p z.1 z.2),
    continuous_sum_dom.mpr ⟨continuous_const,continuous_sigma fun l=>(p l).continuous⟩⟩
 let q:C(Unit⊕(Σ _:L,I),X):=
  ⟨Sum.elim (fun _=>x) (fun z=>b.edge z.1 z.2),b.aG.continuous⟩
 have hq:IsQuotientMap q:=b.aG
 have a7 (z) (hz:q z=x):u z=y:=by
  rcases z with _ | ⟨l,t⟩
  ·rfl
  rcases b.fC l t hz with rfl | rfl
  ·exact(p l).source
  ·exact(p l).target
 have hf:Function.FactorsThrough u q:=by
  intro z w he
  by_cases hz:q z=x
  ·exact(a7 z hz).trans (a7 w (he.symm.trans hz)).symm
  rcases z with _ | ⟨l,s⟩
  ·exact(hz rfl).elim
  rcases w with _ | ⟨k,t⟩
  ·exact(hz he).elim
  obtain⟨rfl,rfl⟩:=b.bG l k s t hz he
  rfl
 exact⟨hq.lift u hf,DFunLike.congr_fun (hq.lift_comp u hf) (.inl ()),
  fun l t=>DFunLike.congr_fun (hq.lift_comp u hf) (.inr ⟨l,t⟩)⟩
abbrev l2 {x:X} (p:Path x x):FundamentalGroup X x:=
 FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)
lemma b3.es{x:X}(b:b3 L x)(y:Y)(φ:FreeGroup L→*FundamentalGroup Y y):
  ∃(f:C(X,Y)) (h:f x=y),(FundamentalGroup.mapOfEq f h).comp
   (FreeGroup.lift fun l=>l2 (b.edge l))=φ:=by
 have wh (l:L):∃p:Path y y,l2 p=φ (FreeGroup.of l):=by
  obtain⟨p⟩:=φ (FreeGroup.of l)
  exact⟨p,rfl⟩
 choose p hp using wh
 obtain⟨f,h,hf⟩:=b.fu y p
 refine⟨f,h,FreeGroup.ext_hom _ _ fun l=> ?_⟩
 rw[MonoidHom.comp_apply,FreeGroup.lift_apply_of,←hp,l2,FundamentalGroup.mapOfEq_apply]
 exact congrArg l2 (Path.ext (funext (hf l)))
lemma b3.nN{x:X}(b:b3 L x)(f:C(X,Y))
  (h:∀l,l2 ((b.edge l).map f.continuous)=1):
  f.Homotopic (ContinuousMap.const _ (f x)):=by
 have edge (l:L):((b.edge l).map f.continuous).Homotopic (Path.refl (f x)):=
  Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath (h l))
 let K (l:L):=(edge l).some
 let y:=ContinuousMap.const I (f x)
 let p (l:L):Path y y:=
  ⟨((K l).toHomotopy.toContinuousMap.comp ContinuousMap.prodSwap).curry,
    ContinuousMap.ext fun t=>((K l).eq_fst t (show(0:I)∈({0,1}:Set I) by simp)).trans
      (congrArg f (b.edge l).source),
    ContinuousMap.ext fun t=>((K l).eq_fst t (show(1:I)∈({0,1}:Set I) by simp)).trans
      (congrArg f (b.edge l).target)⟩
 obtain⟨g,hg,he⟩:=b.fu y p
 let A:=g.uncurry.comp ContinuousMap.prodSwap
 refine ⟨{ toFun := A
           continuous_toFun:=A.continuous
           map_zero_left:= ?_
           map_one_left:= ?_}⟩
 ·intro z
  obtain⟨z,rfl⟩:=b.aG.surjective z
  rcases z with _ | ⟨l,t⟩
  ·exact DFunLike.congr_fun hg 0
  ·exact(DFunLike.congr_fun (he l t) 0).trans ((K l).apply_zero t)
 ·intro z
  obtain⟨z,rfl⟩:=b.aG.surjective z
  rcases z with _ | ⟨l,t⟩
  ·exact DFunLike.congr_fun hg 1
  ·exact(DFunLike.congr_fun (he l t) 1).trans ((K l).apply_one t)
end au
end aa
namespace aa.au
open Set Metric Topology ab.Topology ab.bB
open dz.af.aK dz.af.aQ
open scoped unitInterval Topology.Homotopy
open an
variable{X J L:Type*}[TopologicalSpace X]
def aC (u v:I):aE 2:=cT (fun i=>if i=0 then u else v)
def U(z:aE 2):=cU z 0
def Vt(z:aE 2):=cU z 1
lemma dE:Continuous U:=(continuous_apply _).comp cU.continuous
lemma cC:Continuous Vt:=(continuous_apply _).comp cU.continuous
lemma bl(z:aE 2):aC (U z) (Vt z)=z:=by
 refine(congrArg cT ?_).trans (dU z)
 funext i
 rcases (show i=0∨i=1 by omega)with rfl | rfl<;>rfl
lemma bk(z:aE 2)(hz: ‖z.val‖ =1):
  Vt z=0∨U z=0∨U z=1∨Vt z=1:=by
 have h:z.val∈sphere 0 1:=by rw[mem_sphere,dist_zero_right];exact hz
 obtain⟨i,hi⟩:=ik h
 rcases (show i=0∨i=1 by omega)with rfl | rfl
 ·exact hi.elim (fun a=> .inr (.inl a)) (fun a=> .inr (.inr (.inl a)))
 ·exact hi.elim Or.inl (fun a=> .inr (.inr (.inr a)))
structure bm(a:ar X J 2)(r:J→FreeGroup L)where
 pt:a.aL
 b:b3 L pt
 b8:J→Path pt pt
 df:∀j,FreeGroup.lift (fun l=>l2 (b.edge l)) (r j)=l2 (b8 j)
 a8:∀j u,a.ah j (aC u 0)=(b8 j u).val
 bF:∀j u v,u=0∨u=1∨v=1→a.ah j (aC u v)=pt.val
variable{a:ar X J 2}{r:J→FreeGroup L}
def uz{Z:Type*}[TopologicalSpace Z]{f g:C(Z,X)}
  (H:f.Homotopy g):C(Z,C(I,X)):=(H.toContinuousMap.comp ContinuousMap.prodSwap).curry
def jr(g:C(X,C(I,X)))(t:I):C(X,X):=
 ⟨fun z=>g z t,g.continuous.eval continuous_const⟩
lemma kQ(g:C(X,C(I,X))):(jr g 0).Homotopic (jr g 1):=
 ⟨{ toFun := g.uncurry.comp ContinuousMap.prodSwap
    continuous_toFun:=(g.uncurry.comp ContinuousMap.prodSwap).continuous
    map_zero_left:=fun _=>rfl
    map_one_left:=fun _=>rfl}⟩
lemma jO(a:ar X J 2){f g:C(X,X)}(hl:∀w:a.aL,f w=g w)
  (hd:∀j z,f (a.ah j z)=g (a.ah j z)):f=g:=by
 apply ContinuousMap.ext
 intro z
 obtain⟨p,rfl⟩:=a.aG.surjective z
 rcases p with w | ⟨j,z⟩
 ·exact hl w
 ·exact hd j z
lemma bm.oG(m:bm a r)
  (h1:∀l,l2 ((m.b.edge l).map (c1 a.aL).continuous)=1):
  ∃g:C(X,X),(ContinuousMap.id X).Homotopic g∧∀z:a.aL,g z.val=m.pt.val:=by
 obtain⟨H⟩:=m.b.nN (c1 a.aL) h1
 let l4 (j:J):C(I×ab.cR.bo 2,X):=
  ⟨fun p=>H (p.1,dv.attach a j p.2),H.continuous.comp
    (continuous_fst.prodMk ((dv.attach a j).continuous.comp continuous_snd))⟩
 have hz (j:J):∀b,l4 j (0,b)=a.ah j (ab.cR.av 2 b):=
  fun b=>H.apply_zero (dv.attach a j b)
 let ext (j:J):=ab.cR.b9 (a.ah j) (l4 j) (hz j)
 let d (j:J):=((ext j).comp ContinuousMap.prodSwap).curry
 have eu (j:J) (z:aE 2) (h: ‖z.val‖ =1):
   d j z=uz H ⟨a.ah j z,a.boundary j z h⟩:=
  ContinuousMap.ext fun t=>ab.cR.je (a.ah j) (l4 j) (hz j) t
   ⟨z.val,by rw[mem_sphere,dist_zero_right];exact h⟩
 obtain⟨K,hl,hd⟩:=dv.fu a (uz H) d eu
 have aD:jr K 0=ContinuousMap.id X:=by
  apply jO a
  ·exact fun z=>(DFunLike.congr_fun (hl z) 0).trans (H.apply_zero z)
  ·exact fun j z=>(DFunLike.congr_fun (hd j z) 0).trans
    (ab.cR.mE (a.ah j) (l4 j) (hz j) z)
 exact⟨jr K 1,aD▸kQ K,
  fun z=>(DFunLike.congr_fun (hl z) 1).trans (H.apply_one z)⟩
lemma js (m:bm a r){g:C(X,X)}(hg:∀z:a.aL,g z.val=m.pt.val)
  (j:J)(u v:I)(h:v=0∨u=0∨u=1∨v=1):
  g (a.ah j (aC u v))=m.pt.val:=by
 rcases h with rfl | h
 ·rw[m.a8]
  exact hg _
 ·rw[m.bF j u v h]
  exact hg _
def qo(m:bm a r){g:C(X,X)}(hg:∀z:a.aL,g z.val=m.pt.val)
  (j:J):Path (gg m.pt.val) (gg m.pt.val):=by
 let c:C(I×(s6→I),X):=
  ⟨fun p=>g (a.ah j (aC p.1 (p.2 mh))),by
    refine g.continuous.comp ((a.ah j).continuous.comp (cT.continuous.comp ?_))
    apply continuous_pi
    intro i
    by_cases hi:i=0
    ·simp only[hi,ite_true];exact continuous_fst
    ·simp only[hi,ite_false];exact(continuous_apply mh).comp continuous_snd⟩
 have mem (u:I):c.curry u∈GenLoop s6 X m.pt.val:=by
  rintro z ⟨i,hi⟩
  rw[qn i]at hi
  apply js m hg j u (z mh)
  exact hi.elim Or.inl (fun h=> .inr (.inr (.inr h)))
 refine⟨⟨fun u=>⟨c.curry u,mem u⟩,c.curry.continuous.subtype_mk _⟩, ?_, ?_⟩
 ·exact GenLoop.ext _ _ fun z=>js m hg j 0 (z mh) (.inr (.inl rfl))
 ·exact GenLoop.ext _ _ fun z=>js m hg j 1 (z mh) (.inr (.inr (.inl rfl)))
lemma rg(m:bm a r)(s5:Function.Bijective (boundary ℤ r))
  {g:C(X,X)}(hg:∀z:a.aL,g z.val=m.pt.val):
  ∃(s:C(a.aL,lz m.pt.val)) (hs:s m.pt=gg m.pt.val),∀j,
   (qo m hg j).Homotopic (((m.b8 j).map s.continuous).cast hs.symm hs.symm):=by
 let x:=m.pt.val
 let:CommGroup (FundamentalGroup (lz x) (gg x)):=
  { (inferInstance : Group (FundamentalGroup (lz x) (gg x))) with
    mul_comm:=rf x}
 obtain⟨φ,w9⟩:=vy s5 (fun j=>l2 (qo m hg j))
 obtain⟨s,hs,hh⟩:=m.b.es (gg x) φ
 refine⟨s,hs,fun j=>Path.Homotopic.Quotient.eq.mp ?_⟩
 have he:=DFunLike.congr_fun hh (r j)
 rw[MonoidHom.comp_apply,m.df,l2,FundamentalGroup.mapOfEq_apply,w9]at he
 exact congrArg FundamentalGroup.toPath he.symm
def dr{x:X}(p:lz x)(t:I):=p (fun _=>t)
lemma o0{x:X}(p:lz x):dr p 0=x:=
 GenLoop.boundary p _ ⟨mh,.inl rfl⟩
lemma lA{x:X}(p:lz x):dr p 1=x:=
 GenLoop.boundary p _ ⟨mh,.inr rfl⟩
lemma fR{Z:Type*}[TopologicalSpace Z]{x:X}
  {f:Z→lz x}{g:Z→I}(hf:Continuous f)(hg:Continuous g):
  Continuous (fun z=>dr (f z) (g z)):=
 hf.eval (continuous_pi fun _=>hg)
lemma bm.i6(m:bm a r)
  (h1:∀l,l2 ((m.b.edge l).map (c1 a.aL).continuous)=1)
  (s5:Function.Bijective (boundary ℤ r)):ContractibleSpace X:=by
 obtain⟨g,hg,rK⟩:=m.oG h1
 obtain⟨s,hs,h⟩:=rg m s5 rK
 let x:=m.pt.val
 let H (j:J):=(h j).some
 let d (j:J):C(aE 2,C(I,X)):=
  (⟨fun p : aE 2 × I => dr (H j (p.2,U p.1)) (Vt p.1),
    fR ((H j).continuous.comp
     (continuous_snd.prodMk (dE.comp continuous_fst)))
     (cC.comp continuous_fst)⟩:C(aE 2×I,X)).curry
 let l:=ContinuousMap.const a.aL (ContinuousMap.const I x)
 have eu (j:J) (z:aE 2) (hz: ‖z.val‖ =1):
   d j z=l ⟨a.ah j z,a.boundary j z hz⟩:=by
  apply ContinuousMap.ext
  intro t
  change dr (H j (t,U z)) (Vt z)=x
  rcases bk z hz with h0 | h0 | h1 | h1
  ·rw[h0,o0]
  ·rw[h0,(H j).eq_fst t (show(0:I)∈({0,1}:Set I) by simp)]
   exact js m rK j 0 (Vt z) (.inr (.inl rfl))
  ·rw[h1,(H j).eq_fst t (show(1:I)∈({0,1}:Set I) by simp)]
   exact js m rK j 1 (Vt z) (.inr (.inr (.inl rfl)))
  ·rw[h1,lA]
 obtain⟨K,kl,kd⟩:=dv.fu a l d eu
 have aD:jr K 0=g:=by
  apply jO a
  ·exact fun z=>(DFunLike.congr_fun (kl z) 0).trans (rK z).symm
  intro j z
  refine(DFunLike.congr_fun (kd j z) 0).trans ?_
  change dr (H j (0,U z)) (Vt z)=_
  rw[(H j).apply_zero]
  exact congrArg (fun w=>g (a.ah j w)) (bl z)
 let l':C(a.aL,C(I,X)):=
  (⟨fun p : a.aL × I => dr (s p.1) p.2,
    fR (s.continuous.comp continuous_fst) continuous_snd⟩:
    C(a.aL×I,X)).curry
 let d' (j:J):C(aE 2,C(I,X)):=
  (⟨fun p : aE 2 × I => dr (s (m.b8 j (U p.1))) (max p.2 (Vt p.1)),
    fR (s.continuous.comp ((m.b8 j).continuous.comp
     (dE.comp continuous_fst))) (continuous_snd.max
     (cC.comp continuous_fst))⟩:C(aE 2×I,X)).curry
 have vz (j:J) (z:aE 2) (hz: ‖z.val‖ =1):
   d' j z=l' ⟨a.ah j z,a.boundary j z hz⟩:=by
  apply ContinuousMap.ext
  intro t
  change dr (s (m.b8 j (U z))) (max t (Vt z))=
   dr (s ⟨a.ah j z,a.boundary j z hz⟩) t
  rcases bk z hz with h0 | h0
  ·have eq:(⟨a.ah j z,a.boundary j z hz⟩:a.aL)=m.b8 j (U z):=by
    apply Subtype.ext
    exact(congrArg (a.ah j) (bl z).symm).trans
     (by rw[h0,m.a8])
   rw[eq,h0,max_eq_left (show(0:I)≤t from bot_le)]
  ·have eq:(⟨a.ah j z,a.boundary j z hz⟩:a.aL)=m.pt:=
    Subtype.ext ((congrArg (a.ah j) (bl z).symm).trans
     (m.bF j (U z) (Vt z) h0))
   rw[eq,hs]
   rcases h0 with h0 | h0 | h0
   ·rw[h0,(m.b8 j).source,hs];rfl
   ·rw[h0,(m.b8 j).target,hs];rfl
   ·rw[h0,max_eq_right (show t≤(1:I)from le_top),lA];rfl
 obtain⟨T,tl,td⟩:=dv.fu a l' d' vz
 have uT:jr K 1=jr T 0:=by
  apply jO a
  ·intro z
   exact(DFunLike.congr_fun (kl z) 1).trans
    ((DFunLike.congr_fun (tl z) 0).trans (o0 (s z))).symm
  intro j z
  refine(DFunLike.congr_fun (kd j z) 1).trans
   (Eq.trans ?_ (DFunLike.congr_fun (td j z) 0).symm)
  change dr (H j (1,U z)) (Vt z)=
   dr (s (m.b8 j (U z))) (max 0 (Vt z))
  rw[(H j).apply_one,max_eq_right (show(0:I)≤Vt z from bot_le)]
  rfl
 have uU:jr T 1=ContinuousMap.const _ x:=by
  apply jO a
  ·exact fun z=>(DFunLike.congr_fun (tl z) 1).trans (lA (s z))
  intro j z
  refine(DFunLike.congr_fun (td j z) 1).trans ?_
  change dr (s (m.b8 j (U z))) (max 1 (Vt z))=x
  rw[max_eq_left (show Vt z≤(1:I)from le_top),lA]
 have hk:=kQ K
 have ht:=kQ T
 rw[aD,uT]at hk
 rw[uU]at ht
 exact(contractible_iff_id_nullhomotopic X).mpr ⟨x,hg.trans (hk.trans ht)⟩
end aa.au
namespace aa.dg
open Set Metric Topology dz.af.aK
open scoped unitInterval
open au
variable(g:C(I,I))
def qr (s t : I) : I :=
 ⟨(1 - (t : ℝ)) * (g s : ℝ) + (t : ℝ) * (s : ℝ),by
   constructor
   ·exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (g s).property.1)
        (mul_nonneg t.property.1 s.property.1)
   ·calc
        _≤(1-(t:ℝ))*1+(t:ℝ)*1:=add_le_add
         (mul_le_mul_of_nonneg_left (g s).property.2 (sub_nonneg.mpr t.property.2))
         (mul_le_mul_of_nonneg_left s.property.2 t.property.1)
        _=1:=by rw[mul_one,mul_one,sub_add_cancel]⟩
lemma jt{Y:Type*}[TopologicalSpace Y]{s t:Y→I}
  (hs:Continuous s)(ht:Continuous t):Continuous (fun x=>qr g (s x) (t x)):=by
 have uA:=continuous_subtype_val.comp ht
 exact(((continuous_const.sub uA).mul (continuous_subtype_val.comp (g.continuous.comp hs))).add
  (uA.mul (continuous_subtype_val.comp hs))).subtype_mk _
lemma qs (h0:g 0=0)(t:I):qr g 0 t=0:=by
 apply Subtype.ext
 simp[qr,h0]
lemma rL(h1:g 1=1)(t:I):qr g 1 t=1:=by
 apply Subtype.ext
 simp[qr,h1]
lemma gh(s:I):qr g s 0=g s:=by
 apply Subtype.ext
 simp[qr]
lemma t4(s:I):qr g s 1=s:=by
 apply Subtype.ext
 simp[qr]
lemma nO(h0:g 0=0)(h1:g 1=1)(t:I):
  Function.Surjective (fun s=>qr g s t):=by
 intro u
 have hc:Continuous (fun s=>qr g s t):=jt g continuous_id continuous_const
 apply intermediate_value_univ 0 1 hc
 change u∈Icc (qr g 0 t) (qr g 1 t)
 rw[qs g h0,rL g h1]
 exact⟨u.property.1,u.property.2⟩
lemma ri(hm:Monotone g){t:I}(ht:t≠0):
  StrictMono (fun s=>qr g s t):=by
 intro a b rI
 have cy:0<(t:ℝ):=unitInterval.pos_iff_ne_zero.mpr ht
 exact add_lt_add_of_le_of_lt
  (mul_le_mul_of_nonneg_left (show(g a:ℝ)≤g b from hm rI.le)
    (sub_nonneg.mpr t.property.2))
  (mul_lt_mul_of_pos_left (show(a:ℝ)<b from rI) cy)
def ga:C(aE 2,aE 2):=
 an.cT.comp ⟨fun z i=>if i=0 then qr g (U z) (Vt z)else Vt z,by
  apply continuous_pi
  intro i
  by_cases h:i=0
  ·simp only[h,ite_true]
   exact jt g dE cC
  ·simp only[h,ite_false]
   exact cC⟩
lemma kR(z:aE 2):ga g z=aC (qr g (U z) (Vt z)) (Vt z):=rfl
lemma dF(s t:I):U (aC s t)=s:=by
 rw[U,aC,an.bP]
 rfl
lemma g7(s t:I):Vt (aC s t)=t:=by
 rw[Vt,aC,an.bP]
 rfl
lemma il(s t:I):ga g (aC s t)=aC (qr g s t) t:=by
 rw[kR,dF,g7]
lemma a8(s:I):ga g (aC s 0)=aC (g s) 0:=by
 rw[il,gh]
lemma bF(h0:g 0=0)(h1:g 1=1)(s t:I)
  (h:s=0∨s=1∨t=1):ga g (aC s t)=aC s t:=by
 rw[il]
 rcases h with rfl|rfl|rfl
 ·rw[qs g h0]
 ·rw[rL g h1]
 ·rw[t4]
lemma surjective(h0:g 0=0)(h1:g 1=1):Function.Surjective (ga g):=by
 intro z
 obtain⟨s,hs⟩:=nO g h0 h1 (Vt z) (U z)
 exact⟨aC s (Vt z),(il g _ _).trans
  ((congrArg (fun u=>aC u (Vt z)) hs).trans (bl z))⟩
lemma eD(z:aE 2):Vt (ga g z)=Vt z:=g7 _ _
lemma ju(hm:Monotone g){z w:aE 2}(hz:Vt z≠0)
  (he:ga g z=ga g w):z=w:=by
 have ht:Vt z=Vt w:=(eD g z).symm.trans
  ((congrArg Vt he).trans (eD g w))
 have hs:=congrArg U he
 rw[kR,kR,dF,dF,←ht]at hs
 have wj:U z=U w:=(ri g hm hz).injective hs
 exact(bl z).symm.trans ((congrArg₂ aC wj ht).trans (bl w))
lemma sg(hm:Monotone g)(z w:aE 2):
  ga g z=ga g w↔z=w∨Vt z=0∧Vt w=0∧g (U z)=g (U w):=by
 constructor
 ·intro he
  by_cases hz:Vt z=0
  ·have hw:Vt w=0:=by rw[←eD g w,←he,eD,hz]
   refine .inr ⟨hz,hw,?_⟩
   have hh:=congrArg U he
   rwa[kR,kR,dF,dF,hz,hw,gh,gh]at hh
  ·exact .inl (ju g hm hz he)
 ·rintro(rfl|⟨hz,hw,he⟩)
  ·rfl
  ·rw[kR,kR,hz,hw,gh,gh,he]
private lemma mH{z:aE 2}(hz:Vt z=0): ‖z.val‖ =1:=by
 have h:(aC (U z) (Vt z)).val∈sphere 0 1:=
  an.dV ⟨1,.inl hz⟩
 rwa[bl,mem_sphere,dist_zero_right]at h
private lemma g8(h0:g 0=0)(h1:g 1=1)
  {z:aE 2}(hz: ‖z.val‖ =1)(ht:Vt z≠0):ga g z=z:=by
 have h:=bF g h0 h1 (U z) (Vt z) ((bk z hz).resolve_left ht)
 rwa[bl]at h
lemma lB(hm:Monotone g)(h0:g 0=0)(h1:g 1=1)(z:aE 2):
  ‖(ga g z).val‖ =1↔ ‖z.val‖ =1:=by
 by_cases ht:Vt z=0
 ·exact iff_of_true (mH ((eD g z).trans ht)) (mH ht)
 constructor
 ·intro he
  have vA:=g8 g h0 h1 he ((eD g z).trans_ne ht)
  have h:=ju g hm ht vA.symm
  rwa[←h]at he
 ·intro he
  rwa[g8 g h0 h1 he ht]
lemma lC (hm:Monotone g)(h0:g 0=0)(h1:g 1=1)(z:aE 2):
  ‖(ga g z).val‖ <1↔ ‖z.val‖ <1:=by
 have bound (w:aE 2): ‖w.val‖ ≤1:=by
  simpa only[mem_closedBall,dist_zero_right]using w.property
 rw[lt_iff_le_and_ne,lt_iff_le_and_ne,ne_eq,ne_eq,lB g hm h0 h1]
 exact and_congr_left_iff.mpr fun _=>iff_of_true (bound _) (bound _)
lemma aG(h0:g 0=0)(h1:g 1=1):IsQuotientMap (ga g):=
 IsQuotientMap.of_surjective_continuous (surjective g h0 h1) (ga g).continuous
lemma nq(hm:Monotone g)(h0:g 0=0)(h1:g 1=1)
  {Y:Type*}[TopologicalSpace Y](f:C(aE 2,Y))
  (hf:∀s t:I,g s=g t→f (aC s 0)=f (aC t 0)):
  ∃! k:C(aE 2,Y),k.comp (ga g)=f:=by
 have ip:Function.FactorsThrough f (ga g):=by
  intro z w he
  rcases (sg g hm z w).mp he with rfl|⟨hz,hw,eq⟩
  ·rfl
  ·have h:=hf (U z) (U w) eq
   have z0:aC (U z) 0=z:=by rw[←hz,bl]
   have w0:aC (U w) 0=w:=by rw[←hw,bl]
   rwa[z0,w0]at h
 have q:=aG g h0 h1
 refine⟨q.lift f ip,q.lift_comp f ip,?_⟩
 intro k hk
 apply ContinuousMap.ext
 intro z
 obtain⟨w,rfl⟩:=q.surjective z
 exact DFunLike.congr_fun (hk.trans (q.lift_comp f ip).symm) w
end aa.dg
namespace aa.aT
open Set Metric Topology
open dz.af.aK
open scoped unitInterval
open an
abbrev S:=Metric.sphere (0:Fin 2→ℝ) 1
def iq(t:I):I:=
 ⟨min 1 (2*(t:ℝ)),le_min zero_le_one (by linarith[t.2.1]),min_le_left _ _⟩
def ks (t:I):I:=
 ⟨max 0 (2*(t:ℝ)-1),le_max_left _ _,max_le zero_le_one (by linarith[t.2.2])⟩
lemma iR:Continuous iq:=
 (continuous_const.min (continuous_const.mul continuous_subtype_val)).subtype_mk _
lemma jv:Continuous ks:=
 (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub
   continuous_const)).subtype_mk _
lemma pz(t:I):iq t=1∨ks t=0:=by
 rcases le_total 1 (2*(t:ℝ))with h | h
 ·exact Or.inl (Subtype.ext (min_eq_left h))
 ·exact Or.inr (Subtype.ext (max_eq_left (sub_nonpos.mpr h)))
lemma kS(t:I):(iq t:ℝ)+(ks t:ℝ)=2*t:=by
 change min 1 (2*(t:ℝ))+max 0 (2*(t:ℝ)-1)=_
 rcases le_total 1 (2*(t:ℝ))with h | h
 ·rw[min_eq_left h,max_eq_right (sub_nonneg.mpr h)]
  ring
 ·rw[min_eq_right h,max_eq_left (sub_nonpos.mpr h)]
  ring
lemma c4(u v:I)(h:u=1∨v=0):∃t:I,iq t=u∧ks t=v:=by
 let t:I:=⟨((u:ℝ)+v)/2,by
  exact⟨by linarith[u.2.1,v.2.1],by linarith[u.2.2,v.2.2]⟩⟩
 have he:2*(t:ℝ)=(u:ℝ)+v:=by dsimp[t];ring
 refine⟨t,Subtype.ext ?_,Subtype.ext ?_⟩
 ·change min 1 (2*(t:ℝ))=_
  rw[he]
  rcases h with rfl | rfl
  ·exact min_eq_left (by simp[v.2.1])
  ·simpa only[Set.Icc.coe_zero,add_zero]using min_eq_right u.2.2
 ·change max 0 (2*(t:ℝ)-1)=_
  rw[he]
  rcases h with rfl | rfl
  ·rw[Set.Icc.coe_one,add_sub_cancel_left,max_eq_right v.2.1]
  ·rw[Set.Icc.coe_zero,add_zero,max_eq_left (sub_nonpos.mpr u.2.2)]
def i7(u v:I):mg 2:=fun i=>if i=0 then u else v
lemma sh(z:mg 2):i7 (z 0) (z 1)=z:=by
 funext i
 rcases (show i=0∨i=1 by omega)with rfl | rfl<;>rfl
lemma iS{Z:Type*}[TopologicalSpace Z]{f g:Z→I}
  (hf:Continuous f)(hg:Continuous g):Continuous (fun z=>i7 (f z) (g z)):=by
 apply continuous_pi
 intro i
 by_cases h:i=0
 ·simpa only[i7,h,ite_true]using hf
 ·simpa only[i7,h,ite_false]using hg
def first:C(I,S) where
 toFun t:=⟨(cT (i7 (iq t) (ks t))).val,by
  apply dV
  rcases pz t with h|h
  ·exact⟨0,Or.inr h⟩
  ·exact⟨1,Or.inl h⟩⟩
 continuous_toFun:=by
  apply continuous_induced_rng.mpr
  have h:=continuous_subtype_val.comp
   (cT.continuous.comp (iS iR jv))
  exact h
def d8:C(I,S) where
 toFun t:=⟨(cT (i7 (ks t) (iq t))).val,by
  apply dV
  rcases pz t with h|h
  ·exact⟨1,Or.inr h⟩
  ·exact⟨0,Or.inl h⟩⟩
 continuous_toFun:=by
  apply continuous_induced_rng.mpr
  have h:=continuous_subtype_val.comp
   (cT.continuous.comp (iS jv iR))
  exact h
lemma nP:first 0=d8 0:=by
 have he:iq 0=ks 0:=Subtype.ext (by norm_num[iq,ks])
 apply Subtype.ext
 change(cT (i7 (iq 0) (ks 0))).val=(cT (i7 (ks 0) (iq 0))).val
 rw[he]
lemma si:first 1=d8 1:=by
 have he:iq 1=ks 1:=Subtype.ext (by norm_num[iq,ks])
 apply Subtype.ext
 change(cT (i7 (iq 1) (ks 1))).val=(cT (i7 (ks 1) (iq 1))).val
 rw[he]
def time (z:S):ℝ:=
 (cU (cn z) 0:ℝ)+(cU (cn z) 1:ℝ)
lemma nQ(t:I):cU (cn (first t))=i7 (iq t) (ks t):=
 bP _
lemma mI(t:I):cU (cn (d8 t))=i7 (ks t) (iq t):=
 bP _
lemma kT (t:I):time (first t)=2*t:=by
 rw[time,nQ]
 exact kS t
lemma jw(t:I):time (d8 t)=2*t:=by
 rw[time,mI,add_comm]
 exact kS t
lemma t5(t:I)(he:first t=d8 t):t=0∨t=1:=by
 have h:iq t=ks t:=
  congrFun ((nQ t).symm.trans ((congrArg (fun z=>cU (cn z)) he).trans
   (mI t))) 0
 have ht:=kS t
 rcases pz t with he | he
 ·right
  rw[←h,he,Set.Icc.coe_one]at ht
  apply Subtype.ext
  rw[Set.Icc.coe_one]
  linarith
 ·left
  rw[h,he,Set.Icc.coe_zero]at ht
  apply Subtype.ext
  rw[Set.Icc.coe_zero]
  linarith
def uV:C(I⊕I,S):=
 ⟨Sum.elim first d8,continuous_sum_dom.mpr ⟨first.continuous,d8.continuous⟩⟩
lemma eg:IsQuotientMap uV:=by
 apply IsQuotientMap.of_surjective_continuous _ uV.continuous
 intro z
 let q:=cU (cn z)
 have he:cT (i7 (q 0) (q 1))=cn z:=by
  rw[sh]
  exact dU _
 have hx:(q 0=1∨q 1=0)∨(q 1=1∨q 0=0):=by
  obtain⟨i,hi⟩:=ik (x:=cn z) z.property
  rcases (show i=0∨i=1 by omega)with rfl|rfl
  ·exact hi.elim (fun h=> .inr (.inr h)) (fun h=> .inl (.inl h))
  ·exact hi.elim (fun h=> .inl (.inr h)) (fun h=> .inr (.inl h))
 rcases hx with h|h
 ·obtain⟨t,hu,hv⟩:=c4 _ _ h
  refine⟨Sum.inl t,Subtype.ext ?_⟩
  change(cT (i7 (iq t) (ks t))).val=_
  rw[hu,hv,he]
  rfl
 ·obtain⟨t,hu,hv⟩:=c4 _ _ h
  refine⟨Sum.inr t,Subtype.ext ?_⟩
  change(cT (i7 (ks t) (iq t))).val=_
  rw[hu,hv,he]
  rfl
lemma fu{Y:Type*}[TopologicalSpace Y](u v:C(I,Y))
  (h0:u 0=v 0)(h1:u 1=v 1):
  ∃g:C(S,Y),(∀t,g (first t)=u t)∧(∀t,g (d8 t)=v t):=by
 let i8:C(I⊕I,Y):=
  ⟨Sum.elim u v,continuous_sum_dom.mpr ⟨u.continuous,v.continuous⟩⟩
 have uB (s t:I) (h:first s=d8 t):u s=v t:=by
  have hh:=congrArg time h
  rw[kT,jw]at hh
  have he:s=t:=Subtype.ext (by linarith)
  subst t
  rcases t5 s h with rfl|rfl
  ·exact h0
  ·exact h1
 have pA:Function.FactorsThrough i8 uV:=by
  rintro(s | s) (t | t) h
  ·have hh:=congrArg time (show first s=first t from h)
   rw[kT,kT]at hh
   exact congrArg u (Subtype.ext (by linarith))
  ·exact uB s t h
  ·exact(uB t s h.symm).symm
  ·have hh:=congrArg time (show d8 s=d8 t from h)
   rw[jw,jw]at hh
   exact congrArg v (Subtype.ext (by linarith))
 exact⟨eg.lift i8 pA,
  fun t=>DFunLike.congr_fun (eg.lift_comp i8 pA) (.inl t),
  fun t=>DFunLike.congr_fun (eg.lift_comp i8 pA) (.inr t)⟩
end aa.aT
namespace aa
open Set Metric Topology
open scoped unitInterval
open au an
private lemma nR(z:aT.S): ‖(cn z).val‖ =1:=by
 change ‖z.val‖ =1
 simpa only[mem_sphere,dist_zero_right]using z.property
lemma m8(z:aT.S):
  ∃s r:I,z.val=(aC s r).val∧(s=0∨s=1∨r=1∨r=0):=by
 refine⟨U (cn z),Vt (cn z),congrArg Subtype.val (bl (cn z)).symm,?_⟩
 rcases bk (cn z) (nR z)with h|h|h|h
 ·exact .inr (.inr (.inr h))
 ·exact .inl h
 ·exact .inr (.inl h)
 ·exact .inr (.inr (.inl h))
lemma fX(s r:I)(h:s=0∨s=1∨r=1∨r=0):
  (aC s r).val∈sphere 0 1:=by
 apply dV
 rcases h with h|h|h|h
 ·exact⟨0,Or.inl h⟩
 ·exact⟨0,Or.inr h⟩
 ·exact⟨1,Or.inr h⟩
 ·exact⟨1,Or.inl h⟩
variable{X:Type*}[TopologicalSpace X](H:C(I×I,X))(closed:∀t:I,H (t,1)=H (t,0))
def nS:C(I×aT.S,X) where
 toFun p:=if(Vt (cn p.2)).val≤(1:ℝ)/2 then H (p.1,U (cn p.2))else H (p.1,0)
 continuous_toFun:=by
  refine Continuous.if_le
   (H.continuous.comp (continuous_fst.prodMk (dE.comp
     (cn.continuous.comp continuous_snd))))
   (H.continuous.comp (continuous_fst.prodMk continuous_const))
   (continuous_subtype_val.comp (cC.comp (cn.continuous.comp continuous_snd)))
   continuous_const ?_
  rintro⟨t,z⟩ he
  change(Vt (cn z)).val=(1:ℝ)/2 at he
  change H (t,U (cn z))=H (t,0)
  rcases bk (cn z) (nR z)with h|h|h|h
  ·norm_num[h]at he
  ·rw[h]
  ·rw[h,closed]
  ·norm_num[h]at he
lemma mJ(t s r:I)(z:aT.S)(eq:z.val=(aC s r).val):
  nS H closed (t,z)=if r=0 then H (t,s)else H (t,0):=by
 have he:cn z=aC s r:=Subtype.ext eq
 have hh:=bk (cn z) (nR z)
 change(if(Vt (cn z)).val≤(1:ℝ)/2 then H (t,U (cn z))else H (t,0))=_
 rw[he,dg.dF,dg.g7]at hh⊢
 rcases hh with h|h|h|h
 ·norm_num[h]
 ·simp[h]
 ·simp[h,closed]
 ·norm_num[h]
section uW
variable{J:Type*}(H:J→C(I×I,X))(closed:∀j t,H j (t,1)=H j (t,0))
def nT (j:J):C(aT.S,X):=
 ⟨fun z=>nS (H j) (closed j) (1,z),
   (nS (H j) (closed j)).continuous.comp (continuous_const.prodMk continuous_id)⟩
lemma gQ(j:J)(s:I)(z:aT.S)(eq:z.val=(aC s 0).val):
  nT H closed j z=H j (1,s):=by
 exact(mJ (H j) (closed j) 1 s 0 z eq).trans (if_pos rfl)
lemma ir(j:J)(s r:I)(z:aT.S)(eq:z.val=(aC s r).val)
  (eu:s=0∨s=1∨r=1):nT H closed j z=H j (1,0):=by
 refine(mJ (H j) (closed j) 1 s r z eq).trans ?_
 rcases eu with h|h|h
 ·simp[h]
 ·simp[h,closed]
 ·simp[h]
end uW
end aa
namespace aa.cG
open Set Metric Topology
open dz.af.aK (aE ca)
variable{X:Type*}[TopologicalSpace X]{n:ℕ}
lemma nr[T2Space X](p:PartialEquiv (Fin n→ℝ) X)
  (source:p.source=ball 0 1)(px:ContinuousOn p (closedBall 0 1))
  (inj:∀{x y},x∈ball 0 1→y∈closedBall 0 1→p x=p y→x=y):
  ContinuousOn p.symm p.target:=by
 have iu {x} (hx:x∈p.target):p.symm x∈ball 0 1:=by
  rw[←source]
  exact p.map_target hx
 apply _root_.continuousOn_iff.mpr
 intro x hx t ht xb
 let B:Set (Fin n→ℝ):=closedBall 0 1\t
 have hc:IsCompact B:=(isCompact_closedBall _ _).diff ht
 have xc:=hc.image_of_continuousOn (px.mono sdiff_subset)
 refine⟨(p '' B)ᶜ,xc.isClosed.isOpen_compl,?_,?_⟩
 ·rintro⟨z,hz,he⟩
  have eq:=inj (iu hx) hz.1 ((p.right_inv hx).trans he.symm)
  exact hz.2 (eq▸xb)
 ·rintro y ⟨hy,wS⟩
  by_contra hn
  exact hy ⟨p.symm y,⟨ball_subset_closedBall (iu wS),hn⟩,p.right_inv wS⟩
variable(f:C(aE n,X))
open scoped Classical in
def eE(z:Fin n→ℝ):X:=
 if h:z∈closedBall 0 1 then f ⟨z,h⟩else f (ca n)
lemma a2(z:Fin n→ℝ)(hz:z∈closedBall 0 1):
  eE f z=f ⟨z,hz⟩:=by simp[eE,hz]
lemma continuous:ContinuousOn (eE f) (closedBall 0 1):=by
 apply continuousOn_iff_continuous_domRestrict.mpr
 have eq:(closedBall 0 1).domRestrict (eE f)=(f:aE n→X):=
  funext fun z=>a2 f _ z.property
 rw[eq]
 exact f.continuous
variable(inj:∀z w:aE n, ‖z.val‖ <1→f z=f w→z=w)
include inj in
lemma unique{x y:Fin n→ℝ}(hx:x∈ball 0 1)(hy:y∈closedBall 0 1)
  (eq:eE f x=eE f y):x=y:=by
 rw[a2 f _ (ball_subset_closedBall hx),a2 f _ hy]at eq
 have lt: ‖x‖ <1:=by simpa only[mem_ball,dist_zero_right]using hx
 exact congrArg Subtype.val (inj ⟨x,ball_subset_closedBall hx⟩ ⟨y,hy⟩ lt eq)
def nU:PartialEquiv (Fin n→ℝ) X:=
 Set.InjOn.toPartialEquiv (eE f) (ball 0 1)
  (fun _ hx _ hy he=>unique f inj hx (ball_subset_closedBall hy) he)
lemma jx[T2Space X]:
  ContinuousOn (nU f inj).symm (nU f inj).target:=
 nr (nU f inj) rfl (continuous f) (unique f inj)
end aa.cG
namespace aa
open Set Topology
open scoped unitInterval
structure ay(V E:Type)(v:E×Bool→V)where
 bn:Type u
 [q3:TopologicalSpace bn]
 [g9:T2Space bn]
 [lD:CompactSpace bn]
 point:V→bn
 ba:E→C(I,bn)
 zero:∀e,ba e 0=point (v (e,true))
 one:∀e,ba e 1=point (v (e,false))
 mi:Function.Injective point
 fC:∀e t i,ba e t=point i→t=0∨t=1
 oB:∀e f s t,s≠0→s≠1→ba e s=ba f t→e=f∧s=t
 a0:∀x,(∃i,point i=x)∨∃e t,ba e t=x
instance ay.iT{V E:Type}{v:E×Bool→V}(A:ay V E v):TopologicalSpace A.bn:=A.q3
instance ay.iH{V E:Type}{v:E×Bool→V}(A:ay V E v):T2Space A.bn:=A.g9
instance ay.iC{V E:Type}{v:E×Bool→V}(A:ay V E v):CompactSpace A.bn:=A.lD
lemma nV{V E:Type}[Finite V][Finite E](v:E×Bool→V):
  Nonempty (ay.{u} V E v):=by
 classical
 let X:=(V→ℝ)×(E→ℝ×ℝ)
 let a (i:V):V→ℝ:=Pi.single i 1
 let p (i:V):X:=(a i,0)
 let u (t:I):=(t:ℝ)*(1-(t:ℝ))
 let q (e:E) (t:I):X:=
  ((1 - (t : ℝ)) • a (v (e,true)) + (t : ℝ) • a (v (e,false)),
    Pi.single e (u t,u t*(t:ℝ)))
 have mh (e:E) (t:I):(q e t).2 e=(u t,u t*(t:ℝ)):=
  by simp[q]
 have wT {e f:E} (rJ:e≠f) (t:I):(q f t).2 e=0:=
  Pi.single_eq_of_ne rJ _
 have px (e:E):Continuous (q e):=by
  refine Continuous.prodMk ?_ (continuous_pi fun f=> ?_)
  ·fun_prop
  ·change Continuous (fun t=>(q e t).2 f)
   by_cases hf:f=e
   ·subst f
    simp only[mh]
    unfold u
    fun_prop
   ·simp only[wT hf]
    exact continuous_const
 have zero (e:E):q e 0=p (v (e,true)):=by
  simp[q,u,p,show((0,0):ℝ×ℝ)=0 from rfl]
 have one (e:E):q e 1=p (v (e,false)):=by
  simp[q,u,p,show((0,0):ℝ×ℝ)=0 from rfl]
 have bY (s:I) (hs:u s=0):s=0∨s=1:=by
  rcases mul_eq_zero.mp hs with h|h
  ·exact .inl (Subtype.ext h)
  ·exact .inr (Subtype.ext (sub_eq_zero.mp h).symm)
 let S:Set X:=range p∪⋃e,range (q e)
 have hc:IsCompact S:=(finite_range p).isCompact.union
  (isCompact_iUnion fun e=>isCompact_range (px e))
 let:CompactSpace S:=isCompact_iff_compactSpace.mp hc
 let h:S≃ₜ ULift.{u} S:=Homeomorph.ulift.symm
 let point (i:V):=h ⟨p i,.inl (mem_range_self i)⟩
 let ba (e:E):C(I,ULift.{u} S):=
  ⟨fun t=>h ⟨q e t,.inr (mem_iUnion.mpr ⟨e,mem_range_self t⟩)⟩,
    h.continuous.comp ((px e).subtype_mk _)⟩
 refine⟨{
  bn:=ULift.{u} S
  point:=point
  ba:=ba
  zero:=fun e=>congrArg h (Subtype.ext (zero e))
  one:=fun e=>congrArg h (Subtype.ext (one e))
  mi:= ?_
  fC:= ?_
  oB:= ?_
  a0:= ?_}⟩
 ·intro i j he
  have eq:a i i=a j i:=congrArg (fun z:S=>z.val.1 i) (h.injective he)
  by_contra hn
  simp[a,hn]at eq
 ·intro e t i he
  have eq:(q e t).2 e=0:=congrArg (fun z:S=>z.val.2 e) (h.injective he)
  rw[mh]at eq
  exact bY t (congrArg Prod.fst eq)
 ·intro e f s t uX uY he
  have eq:(q e s).2 e=(q f t).2 e:=congrArg (fun z:S=>z.val.2 e) (h.injective he)
  have nz:u s≠0:=fun h=>(bY s h).elim uX uY
  rw[mh]at eq
  have ef:e=f:=by
   by_contra hn
   rw[wT hn]at eq
   exact nz (congrArg Prod.fst eq)
  subst f
  rw[mh]at eq
  obtain⟨hu,ht⟩:=Prod.mk.inj eq
  rw[←hu]at ht
  exact⟨rfl,Subtype.ext (mul_left_cancel₀ nz ht)⟩
 ·intro x
  obtain⟨⟨y,hy⟩,rfl⟩:=h.surjective x
  rcases hy with⟨i,rfl⟩|hy
  ·exact .inl ⟨i,rfl⟩
  ·obtain⟨e,t,rfl⟩:=mem_iUnion.mp hy
   exact .inr ⟨e,t,rfl⟩
end aa
section
open Set Metric Topology ab.Topology
open dz.af.aK (aE ca)
open dz.af.aQ
open scoped unitInterval
namespace aa.au.ao
def time:C(aE 1,I):=
 ⟨fun z=>an.cU z 0,(continuous_apply _).comp an.cU.continuous⟩
lemma dW:Function.Injective time:=by
 intro z w h
 have he:an.cU z=an.cU w:=by
  funext i
  rw[Fin.eq_zero i]
  exact h
 exact(an.dU z).symm.trans
  ((congrArg an.cT he).trans (an.dU w))
lemma jP(s:I):∃z,time z=s:=by
 refine⟨an.cT (fun _:Fin 1=>s),?_⟩
 exact congrFun (an.bP (fun _:Fin 1=>s)) 0
lemma cD(z:aE 1)(hz:z.val∈sphere 0 1):
  time z=0∨time z=1:=by
 obtain⟨i,hi⟩:=an.ik hz
 rw[Fin.eq_zero i]at hi
 exact hi
end aa.au.ao
namespace aa.ay.ao
open au.ao (time jP cD dW)
inductive Cell (V E J:Type):ℕ→Type u where
 | point (i:V):Cell V E J 0
 | edge (e:E):Cell V E J 1
 | face (j:J):Cell V E J 2
variable{V E J:Type}{v:E×Bool→V}{n:ℕ}
def bg:V≃Cell.{u} V E J 0:=
 Equiv.ofBijective Cell.point
  ⟨fun _ _ h=>Cell.point.inj h,by intro i;cases i;exact⟨_,rfl⟩⟩
def bd:E≃Cell.{u} V E J 1:=
 Equiv.ofBijective Cell.edge
  ⟨fun _ _ h=>Cell.edge.inj h,by intro i;cases i;exact⟨_,rfl⟩⟩
def aA:J≃Cell.{u} V E J 2:=
 Equiv.ofBijective Cell.face
  ⟨fun _ _ h=>Cell.face.inj h,by intro i;cases i;exact⟨_,rfl⟩⟩
lemma hH(n:ℕ)(hn:2<n):IsEmpty (Cell.{u} V E J n):=by
 constructor
 intro i
 cases i<;>omega
lemma ds:∀ᶠ n in Filter.atTop,IsEmpty (Cell.{u} V E J n):=
 Filter.eventually_atTop.mpr ⟨3,fun n hn=>hH n hn⟩
lemma lE[Finite V][Finite E][Finite J](n:ℕ):Finite (Cell.{u} V E J n):=by
 match n with
 | 0=>exact Finite.of_surjective bg bg.surjective
 | 1=>exact Finite.of_surjective bd bd.surjective
 | 2=>exact Finite.of_surjective aA aA.surjective
 | k+3=>
  let:IsEmpty (Cell.{u} V E J (k+3)):=hH _ (by omega)
  infer_instance
variable{X:Type u}[TopologicalSpace X]
structure rM(G:ay.{u} V E v)(a:ar X J 2)where
 a7:G.bn≃ₜ a.aL
variable{G:ay.{u} V E v}{a:ar X J 2}(m:rM G a)
def cS:(n:ℕ)→Cell.{u} V E J n→C(aE n,X)
 | _, .point i=>ContinuousMap.const _ (m.a7 (G.point i)).val
 | _, .edge e=>⟨fun z=>(m.a7 (G.ba e (time z))).val,
   continuous_subtype_val.comp (m.a7.continuous.comp
    ((G.ba e).continuous.comp time.continuous))⟩
 | _, .face j=>a.ah j
private lemma o1(z:aE 1)(hz: ‖z.val‖ <1):
  ¬(time z=0∨time z=1):=by
 intro h
 have hh:=an.dV (x:=an.cU z) ⟨0,h⟩
 rw[an.dU,mem_sphere,dist_zero_right]at hh
 exact hz.ne hh
lemma gO(c d:Cell.{u} V E J n)(x y:aE n)(hx: ‖x.val‖ <1)
  (he:cS m n c x=cS m n d y):c=d∧x=y:=by
 cases c with
 | point i=>
  cases d with
  | point k=>
   have h:G.point i=G.point k:=m.a7.injective (Subtype.ext he)
   exact⟨congrArg Cell.point (G.mi h),Subsingleton.elim _ _⟩
 | edge e=>
  cases d with
  | edge f=>
   have h:G.ba e (time x)=G.ba f (time y):=m.a7.injective (Subtype.ext he)
   have fC:=o1 x hx
   obtain⟨rfl,ht⟩:=G.oB e f _ _ (fun h=>fC (.inl h)) (fun h=>fC (.inr h)) h
   exact⟨rfl,dW ht⟩
 | face j=>
  cases d with
  | face k=>
   change a.ah j x=a.ah k y at he
   have hy: ‖y.val‖ <1:=by
    apply lt_of_le_of_ne (ar.bz _)
    intro eq
    exact a.bJ j x hx (he.symm▸a.boundary k y eq)
   obtain⟨rfl,h⟩:=a.bG j k x y hx hy he
   exact⟨rfl,h⟩
lemma s7{k:ℕ}(c:Cell.{u} V E J n)(d:Cell.{u} V E J k)
  (x:aE n)(y:aE k)(hx: ‖x.val‖ <1)(h:k<n):
  cS m n c x≠cS m k d y:=by
 cases c<;>cases d<;>try omega
 ·rename_i e i
  intro he
  exact o1 x hx (G.fC e (time x) i (m.a7.injective (Subtype.ext he)))
 ·rename_i j i
  intro he
  change a.ah j x=(m.a7 (G.point i)).val at he
  exact a.bJ j x hx (he.symm▸Subtype.property _)
 ·rename_i j e
  intro he
  change a.ah j x=(m.a7 (G.ba e (time y))).val at he
  exact a.bJ j x hx (he.symm▸Subtype.property _)
abbrev eE (c:Cell.{u} V E J n):=cG.eE (cS m n c)
lemma a2(c:Cell.{u} V E J n)(z:Fin n→ℝ)(hz:z∈closedBall 0 1):
  eE m c z=cS m n c ⟨z,hz⟩:=
 cG.a2 (cS m n c) z hz
lemma mK(c:Cell.{u} V E J n)(x y:aE n)(hx: ‖x.val‖ <1)
  (he:cS m n c x=cS m n c y):x=y:=
 (gO m c c x y hx he).2
def ah(n:ℕ)(c:Cell.{u} V E J n):PartialEquiv (Fin n→ℝ) X:=
 cG.nU (cS m n c) (mK m c)
lemma fD:
  (univ:Set (Σ n,Cell.{u} V E J n)).PairwiseDisjoint
    (fun z=>ah m z.1 z.2 '' ball 0 1):=by
 rintro⟨n,c⟩ _ ⟨k,d⟩ _ hn
 apply Set.disjoint_left.mpr
 rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
 change eE m d y=eE m c x at he
 let z:aE n:=⟨x,ball_subset_closedBall hx⟩
 let w:aE k:=⟨y,ball_subset_closedBall hy⟩
 rw[a2 m d _ w.property,a2 m c _ z.property]at he
 have hz: ‖z.val‖ <1:=by simpa only[mem_ball,dist_zero_right]using hx
 have hw: ‖w.val‖ <1:=by simpa only[mem_ball,dist_zero_right]using hy
 rcases lt_trichotomy n k with h|h|h
 ·exact s7 m d c w z hw h he
 ·subst k
  have eq:=(gO m d c w z hw he).1
  subst d
  exact hn rfl
 ·exact s7 m c d z w hz h he.symm
lemma kU(c:Cell.{u} V E J n)(z:aE n):
  cS m n c z∈ah m n c '' closedBall 0 1:=
 ⟨z.val,z.property,a2 m c z.val z.property⟩
lemma nW(i:V):
  (m.a7 (G.point i)).val∈ah m 0 (Cell.point i)'' closedBall 0 1:=
 kU m (Cell.point i) (ca 0)
lemma o2(y:a.aL):
  ∃(n:ℕ) (_:n<2) (c:Cell.{u} V E J n),y.val∈ah m n c '' closedBall 0 1:=by
 obtain⟨x,rfl⟩:=m.a7.surjective y
 rcases G.a0 x with⟨i,rfl⟩|⟨e,t,rfl⟩
 ·exact⟨0,by decide,Cell.point i,nW m i⟩
 ·obtain⟨z,rfl⟩:=jP t
  exact⟨1,by decide,Cell.edge e,kU m (.edge e) z⟩
lemma frontier(n:ℕ)(c:Cell.{u} V E J n):
  MapsTo (ah m n c) (sphere 0 1)
   (⋃k,⋃(_:k<n),⋃d,ah m k d '' closedBall 0 1):=by
 intro x hx
 let z:aE n:=⟨x,sphere_subset_closedBall hx⟩
 change eE m c x∈_
 rw[a2 m c _ z.property]
 cases c with
 | point i=>
  rw[Subsingleton.elim x 0,mem_sphere,dist_self]at hx
  exact(zero_ne_one hx).elim
 | edge e=>
  refine mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨by decide,mem_iUnion.mpr ?_⟩⟩
  change∃i,(m.a7 (G.ba e (time z))).val∈ah m 0 i '' closedBall 0 1
  rcases cD z hx with h|h
  ·rw[h,G.zero]
   exact⟨_,nW m _⟩
  ·rw[h,G.one]
   exact⟨_,nW m _⟩
 | face j=>
  have hz: ‖z.val‖ =1:=by simpa only[mem_sphere,dist_zero_right]using hx
  obtain⟨k,hk,d,hd⟩:=o2 m ⟨a.ah j z,a.boundary j z hz⟩
  exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hk,mem_iUnion.mpr ⟨d,hd⟩⟩⟩
lemma a0:(⋃n,⋃c,ah m n c '' closedBall 0 1)=univ:=by
 apply eq_univ_of_forall
 intro x
 obtain⟨p,rfl⟩:=a.aG.surjective x
 rcases p with y|⟨j,z⟩
 ·obtain⟨k,_,d,hd⟩:=o2 m y
  exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨d,hd⟩⟩
 ·exact mem_iUnion.mpr ⟨2,mem_iUnion.mpr ⟨Cell.face j,kU m (.face j) z⟩⟩
variable[Finite J][Finite E][Finite V][T2Space X]
abbrev cw:CWComplex (univ:Set X):=
 CWComplex.mkFinite _ (Cell.{u} V E J) (ah m) ds lE
  (fun _ _=>rfl) (fun n c=>cG.continuous (cS m n c))
  (fun n c=>cG.jx (cS m n c) (mK m c))
  (fD m) (frontier m) (a0 m)
def bI:aU.{u} where
 bT:=X
 carrier:=univ
 cw:=cw m
 la:=hH (V:=V) (E:=E) (J:=J)
lemma mL:CWComplex.Finite (bI m).carrier:=
 { eventually_isEmpty_cell := ds (V := V) (E := E) (J := J)
   finite_cell:=lE (V:=V) (E:=E) (J:=J)}
def eP:X≃ₜ (bI m).carrier:=(Homeomorph.Set.univ X).symm
end aa.ay.ao
end
namespace aa.au.b3
open Topology
open scoped unitInterval
variable{X:Type u}[TopologicalSpace X]{L:Type}{x:X}
def c4(s:Bool):C(I,I):=
 if s then ContinuousMap.id I else⟨unitInterval.symm,unitInterval.continuous_symm⟩
private lemma gM(s:Bool)(t:I):
  c4 s t=if s then t else σ t:=by cases s<;>rfl
private lemma jQ(s:Bool)(t:I):c4 s (c4 s t)=t:=by
 cases s<;>simp[gM]
lemma o3(s:Bool)(t:I)(h:c4 s t=0∨c4 s t=1):
  t=0∨t=1:=by
 rw[←jQ s t]
 cases s<;>rcases h with h | h<;>simp[h,gM]
variable(b:b3 L x)(j6:L→Bool)[CompactSpace X][T2Space X]
def rN:ay.{u} Unit L (fun _=>()) where
 bn:=X
 point _:=x
 ba l:=(b.edge l).toContinuousMap.comp (c4 (j6 l))
 zero l:=by
  change b.edge l (c4 (j6 l) 0)=x
  cases j6 l<;>simp[gM]
 one l:=by
  change b.edge l (c4 (j6 l) 1)=x
  cases j6 l<;>simp[gM]
 mi:=fun _ _ _=>Subsingleton.elim _ _
 fC l t _ h:=o3 (j6 l) t (b.fC l _ h)
 oB:=by
  intro l k s t uX uY he
  have fC:b.edge l (c4 (j6 l) s)≠x:=
   fun h=>(o3 (j6 l) s (b.fC l _ h)).elim uX uY
  obtain⟨rfl,ht⟩:=b.bG l k (c4 (j6 l) s) (c4 (j6 k) t) fC he
  exact⟨rfl,(jQ (j6 l) s).symm.trans
   ((congrArg (c4 (j6 l)) ht).trans (jQ (j6 l) t))⟩
 a0:=by
  intro y
  obtain⟨_|⟨l,t⟩,rfl⟩:=b.aG.surjective y
  ·exact .inl ⟨(),rfl⟩
  ·exact .inr ⟨l,c4 (j6 l) t,congrArg (b.edge l) (jQ (j6 l) t)⟩
@[simp] lemma tN(i:Unit):(b.rN j6).point i=x:=rfl
end aa.au.b3
namespace aa.au
open Set Metric Topology ab.Topology
open dz.af.aK dz.af.aQ
open scoped unitInterval
namespace ao
abbrev Cell (J L:Type):=ay.ao.Cell.{u} Unit L J
variable{X:Type u}[TopologicalSpace X]{J L:Type}{n:ℕ}{a:ar X J 2}{r:J→FreeGroup L}(m:bm a r)
lemma hH(n:ℕ)(hn:2<n):IsEmpty (Cell.{u} J L n):=
 ay.ao.hH n hn
variable[Finite L][T2Space X]
abbrev aV:ay.{u} Unit L (fun _=>()):=by
 letI:CompactSpace a.aL:=m.b.aG.surjective.compactSpace m.b.aG.continuous
 exact m.b.rN (fun _=>true)
def o4:ay.ao.rM (aV m) a:=⟨Homeomorph.refl _⟩
abbrev cS:=ay.ao.cS (o4 m)
abbrev ah:=ay.ao.ah (o4 m)
abbrev eE (c:Cell.{u} J L n):=ay.ao.eE (o4 m) c
lemma a2(c:Cell.{u} J L n)(z:Fin n→ℝ)(hz:z∈closedBall 0 1):
  eE m c z=cS m n c ⟨z,hz⟩:=
 ay.ao.a2 (o4 m) c z hz
abbrev cw [Finite J]:CWComplex (univ:Set X):=
 ay.ao.cw (o4 m)
end ao
variable{X:Type u}[TopologicalSpace X]{J L:Type}{a:ar X J 2}{r:J→FreeGroup L}
lemma bm.hM[T2Space X][Finite J][Finite L](m:bm a r):
  letI:=ao.cw m;CWComplex.Finite (univ:Set X):=
 ay.ao.mL (ao.o4 m)
end aa.au
namespace aa.au.bm
open Set Metric Topology ab.Topology
open dz.af.aK dz.af.aQ
open scoped unitInterval
variable{X:Type u}[TopologicalSpace X]{J L:Type}{a:ar X J 2}{r:J→FreeGroup L}(m:bm a r)
def dH(B:Finset L):Set X:=
 {x | x=m.pt.val∨∃l:B,∃t:I,(m.b.edge l.val t).val=x}
def bR(F:Finset J)(B:Finset L):Set X:=
 {x | x∈m.dH B∨∃j:F,∃z,a.ah j.val z=x}
def aR(F:Finset J)(B:Finset L):Prop:=
 ∀j:F,∀t,(m.b8 j.val t).val∈m.dH B
end aa.au.bm
namespace aa
open Set Metric Topology ab.Topology ab.bB
open dz.af.aK dz.af.aQ
open scoped unitInterval Topology.Homotopy
namespace au
variable{X Y J L:Type*}[TopologicalSpace X][TopologicalSpace Y]{a:ar X J 2}{r:J→FreeGroup L}
def bm.kV(m:bm a r):FreeGroup L→*FundamentalGroup X m.pt.val:=
 (FundamentalGroup.map (c1 a.aL) m.pt).comp
   (FreeGroup.lift fun l=>l2 (m.b.edge l))
lemma bm.d4(m:bm a r)(j:J):m.kV (r j)=1:=by
 change FundamentalGroup.map (c1 a.aL) m.pt
  (FreeGroup.lift (fun l=>l2 (m.b.edge l)) (r j))=1
 rw[m.df]
 let p:=(m.b8 j).map (c1 a.aL).continuous
 have hh:p.Homotopic (Path.refl m.pt.val):=by
  refine ⟨{ toFun := fun z => a.ah j (aC z.2 z.1)
            continuous_toFun:= ?_
            map_zero_left:=m.a8 j
            map_one_left:=fun u=>m.bF j u 1 (.inr (.inr rfl))
            prop':= ?_}⟩
  ·refine(a.ah j).continuous.comp (an.cT.continuous.comp ?_)
   apply continuous_pi
   intro i
   by_cases hi:i=0
   ·simp only[hi,ite_true];exact continuous_snd
   ·simp only[hi,ite_false];exact continuous_fst
  ·intro t u hu
   change a.ah j (aC u t)=(m.b8 j u).val
   rcases hu with h | h
   ·rw[show u=0 from h,(m.b8 j).source]
    exact m.bF j 0 t (.inl rfl)
   ·rw[show u=1 from h,(m.b8 j).target]
    exact m.bF j 1 t (.inr (.inl rfl))
 exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr hh)
lemma bm.kernel(m:bm a r):
  (PresentedGroup.mk (Set.range r)).ker≤ m.kV.ker:=by
 intro w hw
 have hu:w∈Subgroup.normalClosure (Set.range r):=
  PresentedGroup.mk_eq_one_iff.mp (MonoidHom.mem_ker.mp hw)
 exact(Subgroup.normalClosure_le_normal (N:=m.kV.ker)
  (by rintro _ ⟨j,rfl⟩;exact MonoidHom.mem_ker.mpr (m.d4 j))) hu
lemma bm.hN(m:bm a r)
  (triv:Subsingleton (gx r))(s5:Function.Bijective (boundary ℤ r)):
  ContractibleSpace X:=by
 apply m.i6 _ s5
 intro l
 have hw:FreeGroup.of l∈(PresentedGroup.mk (Set.range r)).ker:=
  MonoidHom.mem_ker.mpr (triv.elim _ _)
 have he:=MonoidHom.mem_ker.mp (m.kernel hw)
 change FundamentalGroup.map (c1 a.aL) m.pt
  (FreeGroup.lift (fun l=>l2 (m.b.edge l)) (FreeGroup.of l))=1 at he
 rw[FreeGroup.lift_apply_of]at he
 exact he
end au
end aa
namespace aa.au.bm
open Set Metric Topology ab.Topology
open dz.af.aK dz.af.aQ
open scoped unitInterval
variable{X:Type u}[TopologicalSpace X]{J L:Type}{a:ar X J 2}{r:J→FreeGroup L}(m:bm a r)
variable(F:Finset J)(B:Finset L)
def jR:Set (m.bR F B):={y | y.val∈m.dH B}
def fE:m.jR F B:=⟨⟨m.pt.val,.inl (.inl rfl)⟩,.inl rfl⟩
def hO(l:B):Path (m.fE F B) (m.fE F B) where
 toFun t:=⟨⟨(m.b.edge l.val t).val,.inl (.inr ⟨l,t,rfl⟩)⟩,.inr ⟨l,t,rfl⟩⟩
 continuous_toFun:=((continuous_subtype_val.comp (m.b.edge l.val).continuous).subtype_mk
  _).subtype_mk _
 source':=Subtype.ext (Subtype.ext (congrArg (fun x:a.aL=>x.val) (m.b.edge l.val).source))
 target':=Subtype.ext (Subtype.ext (congrArg (fun x:a.aL=>x.val) (m.b.edge l.val).target))
variable[T2Space X]
def mM:b3 B (m.fE F B) where
 edge:=m.hO F B
 aG := by
  apply IsQuotientMap.of_surjective_continuous
  ·intro x
   rcases x.property with h|⟨l,t,h⟩
   ·exact⟨.inl (),Subtype.ext (Subtype.ext h.symm)⟩
   ·exact⟨.inr ⟨l,t⟩,Subtype.ext (Subtype.ext h)⟩
  ·exact continuous_sum_dom.mpr
       ⟨continuous_const,continuous_sigma fun l=>(m.hO F B l).continuous⟩
 fC:=by
  intro l t h
  exact m.b.fC l.val t (Subtype.ext (congrArg (fun y=>y.val.val) h))
 bG:=by
  intro l k s t ne h
  have ne':m.b.edge l.val s≠m.pt:=
   fun he=>ne (Subtype.ext (Subtype.ext (congrArg (fun x:a.aL=>x.val) he)))
  obtain⟨hl,ht⟩:=m.b.bG l.val k.val s t ne'
   (Subtype.ext (congrArg (fun y=>y.val.val) h))
  exact⟨Subtype.ext hl,ht⟩
def qt(j:F):C(aE 2,m.bR F B):=
 ⟨fun z=>⟨a.ah j.val z,.inr ⟨j,z,rfl⟩⟩,(a.ah j.val).continuous.subtype_mk _⟩
def nX(h:m.aR F B):ar (m.bR F B) F 2:=
 let b:=m.mM F B
 letI:CompactSpace (m.jR F B):=
  b.aG.surjective.compactSpace b.aG.continuous
 { aL := m.jR F B
   c2:=isCompact_iff_compactSpace.mpr inferInstance |>.isClosed
   ah:=m.qt F B
   boundary:=by
    intro j z hz
    change a.ah j.val z∈m.dH B
    rw[←bl z]
    rcases bk z hz with he|he
    ·rw[he,m.a8]
     exact h j _
    ·rw[m.bF _ _ _ he]
     exact .inl rfl
   bJ:=by
    intro j z hz he
    apply a.bJ j.val z hz
    change a.ah j.val z∈m.dH B at he
    rcases he with eq|⟨l,t,eq⟩
    ·rw[eq];exact m.pt.property
    ·rw[←eq];exact(m.b.edge l.val t).property
   bG:=by
    intro j k z w hz hw eq
    obtain⟨hj,he⟩:=a.bG j.val k.val z w hz hw (congrArg Subtype.val eq)
    exact⟨Subtype.ext hj,he⟩
   aG := by
    apply IsQuotientMap.of_surjective_continuous
    ·intro x
     rcases x.property with hx|⟨j,z,eq⟩
     ·exact⟨.inl ⟨x,hx⟩,rfl⟩
     ·exact⟨.inr ⟨j,z⟩,Subtype.ext eq⟩
    ·exact continuous_sum_dom.mpr
         ⟨continuous_subtype_val,continuous_sigma fun j=>(m.qt F B j).continuous⟩}
omit [T2Space X]in
lemma qu(h:m.aR F B):
  ∃(g:C(a.aL,m.jR F B)),g m.pt=m.fE F B∧
   (∀l:B,∀t,g (m.b.edge l.val t)=m.hO F B l t)∧
   ∀j:F,∀t,(g (m.b8 j.val t)).val.val=(m.b8 j.val t).val:=by
 classical
 let y:=m.fE F B
 let p:L→Path y y:=
  fun l=>if hl:l∈B then m.hO F B ⟨l,hl⟩else Path.refl y
 obtain⟨g,hg,hp⟩:=m.b.fu y p
 have he (l:B) (t:I):g (m.b.edge l.val t)=m.hO F B l t:=by
  rw[hp]
  simp only[p,dif_pos l.property]
 refine⟨g,hg,he,?_⟩
 intro j t
 rcases h j t with hz|⟨l,u,hu⟩
 ·rw[show m.b8 j.val t=m.pt from Subtype.ext hz,hg]
  rfl
 ·rw[show m.b8 j.val t=m.b.edge l.val u from Subtype.ext hu.symm,he]
  rfl
lemma pB(h:m.aR F B)(s:F→FreeGroup B)
  (ct:∀j,FreeGroup.map (Subtype.val:B→L) (s j)=r j.val):
  Nonempty (bm (m.nX F B h) s):=by
 obtain⟨g,hg,he,hl⟩:=m.qu F B h
 let p (j:F):Path (m.fE F B) (m.fE F B):=
  ((m.b8 j.val).map g.continuous).cast hg.symm hg.symm
 have hs:(FundamentalGroup.mapOfEq g hg).comp
   ((FreeGroup.lift fun l => l2 (m.b.edge l)).comp
     (FreeGroup.map (Subtype.val:B→L)))=
   FreeGroup.lift (fun l=>l2 (m.hO F B l)):=by
  refine FreeGroup.ext_hom _ _ fun l=> ?_
  rw[MonoidHom.comp_apply,MonoidHom.comp_apply,FreeGroup.map.of,
   FreeGroup.lift_apply_of,FreeGroup.lift_apply_of,l2,FundamentalGroup.mapOfEq_apply]
  exact congrArg l2 (Path.ext (funext (he l)))
 refine⟨⟨m.fE F B,m.mM F B,p,?_,?_,?_⟩⟩
 ·intro j
  have eq:=DFunLike.congr_fun hs (s j)
  rw[MonoidHom.comp_apply,MonoidHom.comp_apply,ct,m.df,l2,FundamentalGroup.mapOfEq_apply]at eq
  exact eq.symm
 ·intro j t
  exact Subtype.ext ((m.a8 j.val t).trans (hl j t).symm)
 ·intro j t u w
  exact Subtype.ext (m.bF j.val t u w)
open ab.bB in
lemma i9(h:m.aR F B)(s:F→FreeGroup B)
  (ct:∀j,FreeGroup.map (Subtype.val:B→L) (s j)=r j.val)
  (triv:Subsingleton (gx s))(s5:Function.Bijective (boundary ℤ s)):
  ContractibleSpace (m.bR F B):=by
 obtain⟨n⟩:=m.pB F B h s ct
 exact n.hN triv s5
end aa.au.bm
namespace aa.au.bm
open Set Metric Topology
open dz.af.aK dz.af.aQ
open scoped unitInterval
open ao
variable{X:Type u}[TopologicalSpace X]{J L:Type}{a:ar X J 2}{r:J→FreeGroup L}(m:bm a r)(F:Finset J)(B:Finset L)
def dX(n:ℕ):Set (Cell.{u} J L n):=
 {c | match c with
 | .point _=>True
 | .edge l=>l∈B
 | .face j=>j∈F}
variable[T2Space X][Finite L]
lemma iU(n:ℕ)(c:dX.{u} F B n):
  ah m n c.val '' closedBall 0 1⊆m.bR F B:=by
 rcases c with⟨c,hc⟩
 rintro _ ⟨x,hx,rfl⟩
 change eE m c x∈_
 rw[a2 m c _ hx]
 cases c with
 | point _=>exact .inl (.inl rfl)
 | edge l=>exact .inl (.inr ⟨⟨l,hc⟩,time ⟨x,hx⟩,rfl⟩)
 | face j=>exact .inr ⟨⟨j,hc⟩,⟨x,hx⟩,rfl⟩
lemma nY(h:m.aR F B):
  (⋃n,⋃c:dX.{u} F B n,ah m n c.val '' ball 0 1)=m.bR F B:=by
 let A:=⋃n,⋃c:dX.{u} F B n,ah m n c.val '' ball 0 1
 have iu {n:ℕ} (c:Cell.{u} J L n) (hc:c∈dX F B n) (z:aE n)
   (hz: ‖z.val‖ <1):cS m n c z∈A:=by
  refine mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨⟨c,hc⟩,z.val,?_,a2 m c _ z.property⟩⟩
  rwa[mem_ball,dist_zero_right]
 have a7:m.pt.val∈A:=iu (.point ()) trivial (ca 0) (by
  change ‖(0:Fin 0→ℝ)‖ <1
  rw[norm_zero]
  exact zero_lt_one)
 have aV:m.dH B⊆A:=by
  rintro x (rfl | ⟨l,t,rfl⟩)
  ·exact a7
  obtain⟨z,rfl⟩:=jP t
  rcases (ar.bz z).lt_or_eq with hz|hz
  ·exact iu (.edge l.val) l.property z hz
  ·rcases cD z (by rwa[mem_sphere,dist_zero_right])with ht|ht
   ·rw[ht,(m.b.edge l.val).source]
    exact a7
   ·rw[ht,(m.b.edge l.val).target]
    exact a7
 apply Subset.antisymm
 ·exact iUnion_subset fun n=>iUnion_subset fun c=>
   (image_mono ball_subset_closedBall).trans (m.iU F B n c)
 ·rintro x (hx | ⟨j,z,rfl⟩)
  ·exact aV hx
  rcases (ar.bz z).lt_or_eq with hz|hz
  ·exact iu (.face j.val) j.property z hz
  ·change a.ah j.val z∈A
   rw[←bl z]
   rcases bk z hz with hv|hs
   ·rw[hv,m.a8]
    exact aV (h j _)
   ·rw[m.bF _ _ _ hs]
    exact a7
variable[Finite J]
def b0(h:m.aR F B):
  letI:=ao.cw m;CWComplex.Subcomplex (Set.univ:Set X):=by
 letI:=ao.cw m
 exact CWComplex.Subcomplex.mk' univ (m.bR F B) (dX.{u} F B)
  (m.iU F B) (m.nY F B h)
@[simp] lemma rj (h : m.aR F B) :
  letI:=ao.cw m;(m.b0 F B h).carrier=m.bR F B:=rfl
end aa.au.bm
namespace aa.aB
open Set Metric Topology ab.Topology ab.cY
open dz.af.aQ aa.au
open scoped unitInterval
variable{X:Type u}[TopologicalSpace X][T2Space X][CWComplex (univ:Set X)]
abbrev aH (X:Type u) [TopologicalSpace X] [CWComplex (univ:Set X)]:=
 RelCWComplex.cell (univ:Set X) 0
abbrev edge (X:Type u) [TopologicalSpace X] [CWComplex (univ:Set X)]:=
 RelCWComplex.cell (univ:Set X) 1
abbrev aV (X:Type u) [TopologicalSpace X] [T2Space X] [CWComplex (univ:Set X)]:=
 e6 (univ:Set X) 2
abbrev kW:=AddCircle (1:ℝ)
def point(v:aH X):aV X:=
 f7 1 (cH 0 v (dz.af.aK.ca 0))
def ba(e:edge X):C(I,aV X):=
 (cH 1 e).comp ⟨fun t=>an.cT (fun _:Fin 1=>t),
   an.cT.continuous.comp (continuous_pi fun _=>continuous_id)⟩
lemma cM(x:e6 (univ:Set X) 1):
  ∃v:aH X,f7 1 x=point v:=by
 obtain⟨p,hp⟩:=cZ (C:=(univ:Set X)) 0 x
 rcases p with y|⟨v,z⟩
 ·have hy:y.val∈(CWComplex.skeletonLT (univ:Set X) 0:Set X):=y.property
  rw[CWComplex.skeletonLT_zero_eq_empty]at hy
  exact hy.elim
 ·change cH 0 v z=x at hp
  rw[←hp,Subsingleton.elim z (dz.af.aK.ca 0)]
  exact⟨v,rfl⟩
lemma bW(e:edge X)(t:I)(h:t=0∨t=1):
  ∃v:aH X,ba e t=point v:=by
 let z:=an.cT (fun _:Fin 1=>t)
 have hz:z.val∈sphere 0 1:=an.dV ⟨0,h⟩
 obtain⟨v,hv⟩:=cM (bZ 1 e ⟨z.val,hz⟩)
 exact⟨v,hv⟩
def left(e:edge X):aH X:=(bW e 0 (.inl rfl)).choose
def right(e:edge X):aH X:=(bW e 1 (.inr rfl)).choose
lemma hQ(e:edge X):ba e 0=point (left e):=
 (bW e 0 (.inl rfl)).choose_spec
lemma lF(e:edge X):ba e 1=point (right e):=
 (bW e 1 (.inr rfl)).choose_spec
lemma a0(x:aV X):(∃v:aH X,x=point v)∨
  ∃(e:edge X) (t:I),x=ba e t:=by
 obtain⟨p,hp⟩:=cZ (C:=(univ:Set X)) 1 x
 rcases p with y|⟨e,z⟩
 ·rw[←hp]
  exact .inl (cM y)
 ·refine .inr ⟨e,ao.time z,?_⟩
  have hz:an.cT (fun _:Fin 1=>ao.time z)=z:=by
   apply ao.dW
   exact congrFun (an.bP (fun _:Fin 1=>ao.time z)) 0
  change cH 1 e z=x at hp
  exact hp.symm.trans (congrArg (cH 1 e) hz.symm)
lemma m9(hd:b7 (univ:Set X))(x:X):
  Nonempty (aH X):=by
 let a:=a4 2 hd
 have aL:Nonempty (aV X):=by
  obtain⟨p,_⟩:=a.aG.surjective x
  rcases p with y|⟨j,_⟩
  ·exact⟨y⟩
  ·let z:=an.cT (fun _:Fin 2=>(0:I))
   have hz:z.val∈sphere 0 1:=an.dV ⟨0,.inl rfl⟩
   rw[mem_sphere,dist_zero_right]at hz
   exact⟨⟨a.ah j z,a.boundary j z hz⟩⟩
 obtain⟨y⟩:=aL
 rcases a0 y with⟨v,_⟩|⟨e,_⟩
 ·exact⟨v⟩
 ·exact⟨left e⟩
def rk(n:ℤ):C(aE 1,kW):=
 ⟨fun z=>(((ao.time z:ℝ)*(n:ℝ):ℝ):kW),
   QuotientAddGroup.continuous_mk.comp
    ((continuous_subtype_val.comp ao.time.continuous).mul continuous_const)⟩
lemma gR(n:ℤ)(z:bo 1):
  rk n ⟨z.val,sphere_subset_closedBall z.property⟩=0:=by
 let x:aE 1:=⟨z.val,sphere_subset_closedBall z.property⟩
 change(((ao.time x:ℝ)*(n:ℝ):ℝ):AddCircle (1:ℝ))=0
 apply(AddCircle.coe_eq_zero_iff 1).mpr
 rcases ao.cD x z.property with h|h
 ·exact⟨0,by simp[h]⟩
 ·exact⟨n,by simp[h]⟩
variable[CWComplex.Finite (univ:Set X)]
def es (w:edge X→ℤ):C(aV X,kW):=by
 letI:CompactSpace X:=isCompact_univ_iff.mp (bH univ)
 exact f8 (C:=(univ:Set X)) 1 (ContinuousMap.const _ 0)
  (fun e=>rk (w e)) (fun e z=>gR (w e) z)
private lemma eh(w:edge X→ℤ)(v:aH X):
  es w (point v)=0:=by
 let:CompactSpace X:=isCompact_univ_iff.mp (bH univ)
 exact d0 (C:=(univ:Set X)) 1 (ContinuousMap.const _ 0)
  (fun e=>rk (w e)) (fun e z=>gR (w e) z)
  (cH 0 v (dz.af.aK.ca 0))
private lemma eQ(w:edge X→ℤ)(e:edge X)(t:I):
  es w (ba e t)=(((t:ℝ)*(w e:ℝ):ℝ):AddCircle (1:ℝ)):=by
 let:CompactSpace X:=isCompact_univ_iff.mp (bH univ)
 let z:=an.cT (fun _:Fin 1=>t)
 have he:es w (ba e t)=rk (w e) z:=
  fO (C:=(univ:Set X)) 1 (ContinuousMap.const _ 0)
   (fun i=>rk (w i)) (fun i y=>gR (w i) y) e z
 have ht:ao.time z=t:=congrFun (an.bP (fun _:Fin 1=>t)) 0
 rw[he]
 change(((ao.time z:ℝ)*(w e:ℝ):ℝ):AddCircle (1:ℝ))=_
 rw[ht]
def ga:(edge X→ℤ)→+C(aV X,AddCircle (1:ℝ)) where
 toFun:=es
 map_zero':=by
  apply ContinuousMap.ext
  intro x
  change es (0:edge X→ℤ) x=0
  rcases a0 x with⟨v,rfl⟩|⟨e,t,rfl⟩
  ·exact eh _ _
  ·rw[eQ]
   simp
 map_add' w u:=by
  apply ContinuousMap.ext
  intro x
  change es (w+u) x=es w x+es u x
  rcases a0 x with⟨v,rfl⟩|⟨e,t,rfl⟩
  ·rw[eh,eh,eh,add_zero]
  ·rw[eQ,eQ,eQ,Pi.add_apply,Int.cast_add,mul_add,
    AddCircle.coe_add]
lemma rl(w:edge X→ℤ)(v:aH X):ga w (point v)=0:=
 eh w v
lemma sj(w:edge X→ℤ)(e:edge X)(t:I):
  ga w (ba e t)=(((t:ℝ)*(w e:ℝ):ℝ):AddCircle (1:ℝ)):=
 eQ w e t
lemma sm(w:edge X→ℤ)(g:C(aV X,ℝ))
  (hg:∀x,(↑(g x):AddCircle (1:ℝ))=ga w x)(e:edge X):
  g (point (right e))-g (point (left e))=(w e:ℝ):=by
 let d:I→ℝ:=fun t=>g (ba e t)-(t:ℝ)*(w e:ℝ)
 have hc:Continuous d:=(g.continuous.comp (ba e).continuous).sub
  (continuous_subtype_val.mul continuous_const)
 have hz (t:I):(↑(d t):AddCircle (1:ℝ))=0:=by
  unfold d
  rw[AddCircle.coe_sub,hg,sj,sub_self]
 have he:=(AddCircle.isCoveringMap_coe (1:ℝ)).const_of_comp hc
  (fun s t=>(hz s).trans (hz t).symm) 1 0
 simp only[d,lF,hQ,Set.Icc.coe_one,Set.Icc.coe_zero,one_mul,zero_mul,sub_zero]at he
 exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp he).trans (add_comm _ _))
lemma sn(w:edge X→ℤ)(g:C(aV X,ℝ))
  (hg:∀x,(↑(g x):AddCircle (1:ℝ))=ga w x):
  ∃f:aH X→ℤ,∀e,w e=f (right e)-f (left e):=by
 have hs (v:aH X):∃n:ℤ,(n:ℝ)=g (point v):=by
  obtain⟨n,hn⟩:=(AddCircle.coe_eq_zero_iff 1).mp
   ((hg (point v)).trans (rl w v))
  exact⟨n,by simpa only[zsmul_eq_mul,mul_one]using hn⟩
 choose f hf using hs
 refine⟨f,fun e=> ?_⟩
 apply Int.cast_injective (α:=ℝ)
 rw[Int.cast_sub,hf,hf,sm w g hg e]
end aa.aB
namespace aa
open Topology ab.Topology
open scoped unitInterval
section Continuous
variable{X Y X' Y':Type*}[TopologicalSpace X][TopologicalSpace X'][TopologicalSpace Y][TopologicalSpace Y']
lemma j7{f:C(X,Y)}{g:C(X',Y')}
  (p:C(X,X'))(r:C(Y',Y))(nZ:f.Homotopic (r.comp (g.comp p)))
  (hR:¬f.Nullhomotopic):¬g.Nullhomotopic:=by
 intro trivial
 obtain⟨y,h⟩:=(trivial.comp_left p).comp_right r
 exact hR ⟨y,nZ.trans h⟩
lemma j8{f:C(X,Y)}{g:C(X',Y')}
  (p:C(X,X'))(e:ContinuousMap.HomotopyEquiv Y Y')
  (nZ:(e.toFun.comp f).Homotopic (g.comp p))
  (hR:¬f.Nullhomotopic):¬g.Nullhomotopic:=by
 apply j7 p e.invFun _ hR
 exact(e.left_inv.symm.comp (ContinuousMap.Homotopic.refl f)).trans
  ((ContinuousMap.Homotopic.refl e.invFun).comp nZ)
def jS(q:C(Y,Y'))(D:Set Y):Prop:=
 Function.Surjective q∧∀x y,q x=q y↔x=y∨x∈D∧y∈D
lemma n0[T2Space Y][T2Space Y']
  [CWComplex (Set.univ:Set Y)][CWComplex.Finite (Set.univ:Set Y)]
  (D:CWComplex.Subcomplex (Set.univ:Set Y))(q:C(Y,Y'))
  (sq:jS q D)(s8:ContractibleSpace (D:Set Y)):
  ∃e:ContinuousMap.HomotopyEquiv Y Y',e.toFun=q:=by
 let:CompactSpace Y:=⟨ab.cY.bH Set.univ⟩
 obtain⟨a,⟨K⟩⟩:=(contractible_iff_id_nullhomotopic _).mp s8
 let k:C(I×D,Y):=⟨fun z=>(K z).val,continuous_subtype_val.comp K.continuous⟩
 obtain⟨H,z,gf⟩:=ab.cY.fA D
  (ContinuousMap.id Y) k (fun x=>congrArg Subtype.val (K.apply_zero x))
 have uC (y:Y) (hy:y∈(D:Set Y)):H (1,y)=a.val:=
  (gf 1 ⟨y,hy⟩).trans (congrArg Subtype.val (K.apply_one ⟨y,hy⟩))
 have iu (t:I) (y:Y) (hy:y∈(D:Set Y)):H (t,y)∈(D:Set Y):=by
  rw[gf t ⟨y,hy⟩]
  exact(K (t,⟨y,hy⟩)).property
 apply ab.p4.tR q sq.1 H z
 ·intro x y he
  rcases (sq.2 _ _).mp he with rfl | ⟨hx,hy⟩
  ·rfl
  ·exact(uC _ hx).trans (uC _ hy).symm
 ·intro t x y he
  rcases (sq.2 _ _).mp he with rfl | ⟨hx,hy⟩
  ·rfl
  ·exact(sq.2 _ _).mpr (.inr ⟨iu t _ hx,iu t _ hy⟩)
lemma ja[T2Space Y][T2Space Y']
  [CWComplex (Set.univ:Set Y)][CWComplex.Finite (Set.univ:Set Y)]
  {f:C(X,Y)}{g:C(X',Y')}(D:CWComplex.Subcomplex (Set.univ:Set Y))
  (p:C(X,X'))(q:C(Y,Y'))(sq:jS q D)
  (nZ:q.comp f=g.comp p)(s8:ContractibleSpace (D:Set Y))
  (hR:¬f.Nullhomotopic):¬g.Nullhomotopic:=by
 obtain⟨e,rfl⟩:=n0 D q sq s8
 exact j8 p e (nZ▸ContinuousMap.Homotopic.refl _) hR
def bw(q:C(X,Y)):Prop:=
 ∀x y,q x=q y→JoinedIn {z | q z=q x} x y
lemma bw.nn{q:C(X,Y)}(h:bw q)
  {p:C(X',Y)}(hp:IsCoveringMap p)(g:C(X,X'))(hg:p∘g=q):
  Function.FactorsThrough g q:=by
 intro x y eq
 obtain⟨a,ha⟩:=h x y eq
 have he:(g∘a:I→X')=fun _=>g x:=by
  apply hp.eq_of_comp_eq (g.continuous.comp a.continuous) continuous_const _ 0
  ·simp
  ·exact funext fun t=>(congrFun hg (a t)).trans (Eq.trans (ha t) (congrFun hg x).symm)
 simpa using(congrFun he 1).symm
end Continuous
lemma kX{A B:aU.{u}}(q:C(A.carrier,B.carrier))
  (hf:CWComplex.Finite A.carrier)(hc:ConnectedSpace A.carrier)
  (dL:Function.Surjective q)(n1:bw q)(x:A.carrier)
  (wk:¬d1 (FundamentalGroup A.carrier x)):
  ¬d1 (FundamentalGroup B.carrier (q x)):=by
 let:CompactSpace A.carrier:=isCompact_iff_compactSpace.mp
  (ab.cY.bH A.carrier)
 let:LocallyPathConnectedSpace A.carrier:=A.cb
 let:PathConnectedSpace A.carrier:= .of_locallyPathConnectedSpace
 let:ConnectedSpace B.carrier:=dL.connectedSpace q.continuous
 rintro⟨χ,tV⟩
 obtain⟨E,t,p,hp,e,he,wm⟩:=lq B (q x) χ tV
 have hr:(FundamentalGroup.map q x).range≤(FundamentalGroup.mapOfEq p he).range:=by
  rw[←wm]
  rintro _ ⟨w,rfl⟩
  exact gC wk (χ.comp (FundamentalGroup.map q x)) w
 obtain⟨g,⟨-,hg⟩,-⟩:=hp.1.existsUnique_continuousMap_lifts_of_range_le (f:=q) he hr
 have hq:=q.continuous.isClosedMap.isQuotientMap q.continuous dL
 have pA:=n1.nn (p:=p) hp.1 g hg
 apply hp.q4 (hq.lift g pA)
 intro y
 obtain⟨w,rfl⟩:=dL y
 exact(congrArg p (DFunLike.congr_fun (hq.lift_comp g pA) w)).trans (congrFun hg w)
end aa
namespace aa
open Finset ab.bK
variable{D A V E J P:Type*}
def cN(e:E×Bool):E×Bool:=(e.1,!e.2)
structure o5(X:bt D A V E J P)(W:X.eC)where
 cq:P→ℕ→E×Bool
 b4:∀(e:E) (b:Bool),X.aI (e, !b)=X.oV (X.aI (e,b))
 de:∀p t,t<X.k (X.ax p)→X.aI (cq p t)=W.aD p
 qv:∀p t,t<X.k (X.ax p)→
  X.aH (cN (cq p t))=X.aH (cq (W.next p) t)
 jy:∀p e,e∈X.oU (W.aD p) p↔
  ∃t,t<X.k (X.ax p)∧cq p t=e
 mj:∀p e,e∈X.oU (X.oV (W.aD p)) p↔
  ∃t,t<X.k (X.ax p)∧cN (cq p t)=e
namespace o5
variable{X:bt D A V E J P}{W:X.eC}(U:o5 X W)
def oD(e:E):Prop:=∃p t,t<X.k (X.ax p)∧(U.cq p t).1=e
lemma ss (e:E×Bool)(uZ:U.oD e.1):
  ∃i,∃p∈X.tL (X.ai i),e∈X.oU i p:=by
 obtain⟨p,t,ht,h⟩:=uZ
 rcases oT (U.cq p t).2 e.2 with b|b
 ·exact⟨W.aD p,p,(W.eN _ _).mpr rfl,(U.jy p e).mpr
   ⟨t,ht,Prod.ext h b⟩⟩
 ·exact⟨X.oV (W.aD p),p,(W.eN _ _).mpr (X.kJ _).symm,
   (U.mj p e).mpr ⟨t,ht,Prod.ext h b⟩⟩
private lemma rm{i:D}{p:P}{e:E×Bool}
  (hp:p∈X.tL (X.ai i))(he:e∈X.oU i p):
  (i=W.aD p∧∃t,t<X.k (X.ax p)∧U.cq p t=e)∨
  (i=X.oV (W.aD p)∧∃t,t<X.k (X.ax p)∧cN (U.cq p t)=e):=by
 rcases X.mb ((W.eN _ _).mp hp).symm with rfl|rfl
 ·exact .inl ⟨rfl,(U.jy _ _).mp he⟩
 ·exact .inr ⟨rfl,(U.mj _ _).mp he⟩
lemma n2(e:E):U.oD e↔X.oD e:=by
 constructor
 ·intro h
  obtain⟨i,p,hp,he⟩:=U.ss (e,true) h
  exact⟨i,p,hp,true,he⟩
 ·rintro⟨i,p,hp,b,h⟩
  rcases U.rm hp h with⟨_,t,ht,he⟩|⟨_,t,ht,he⟩<;>
   exact⟨p,t,ht,congrArg Prod.fst he⟩
end o5
end aa
namespace aa
open Finset ab.bK
abbrev lG:=ℕ→ℕ×ℕ
def fF(a b:ℕ×ℕ):Prop:=
 a.1<b.1∨(a.1=b.1∧b.2<a.2)
def rn(M:ℕ)(p q:lG):Prop:=
 ∃d∈Icc 1 M,(∀t∈Icc 1 M,d<t→p t=q t)∧fF (p d) (q d)
lemma n3{M d:ℕ}{p q:lG}(hd:d∈Icc 1 M)
  (su:∀t,d≤t→p t=q t∨fF (p t) (q t))
  (s9:fF (p d) (q d)):rn M p q:=by
 let T:=(Icc 1 M).filter fun t=>p t≠q t
 have wU:d∈T:=by
  refine mem_filter.mpr ⟨hd,?_⟩
  intro he
  rw[he]at s9
  simp[fF]at s9
 let u:=T.max' ⟨d,wU⟩
 have hu:u∈T:=T.max'_mem _
 obtain⟨xd,ne⟩:=mem_filter.mp hu
 refine⟨u,xd,?_,(su u (T.le_max' d wU)).resolve_left ne⟩
 intro t ht xe
 by_contra hn
 exact xe.not_ge (T.le_max' _ (mem_filter.mpr ⟨ht,hn⟩))
variable{D A V E J P:Type*}(X:bt D A V E J P)
variable[Fintype A]
def iv(n:ℕ):ℕ:=if 0<n then 1 else 0
def iw(d:ℕ):ℕ×ℕ:=
 (X.tX d,∑a,iv (X.ag a d).card)
lemma ml(d:ℕ):
  (iw X d).2=(univ.filter fun a=>0<(X.ag a d).card).card:=by
 rw[card_filter]
 rfl
variable{M:ℕ}{S:Set lG}
def fY(C:A→ℕ→ℕ)(d:ℕ):ℕ×ℕ:=
 (∑a,C a d,∑a,iv (C a d))
lemma qw(C:A→ℕ→ℕ)(d:ℕ)
  (le:∀a,C a d≤(X.ag a d).card):
  fY C d=iw X d∨fF (fY C d) (iw X d):=by
 have h (a:A) (_:a∈(univ:Finset A)):=le a
 rcases (sum_le_sum h).eq_or_lt with he|hl
 ·left
  apply Prod.ext he
  apply sum_congr rfl
  intro a ha
  exact congrArg iv ((sum_eq_sum_iff_of_le h).mp he a ha)
 ·exact .inr (.inl hl)
lemma n4(C:A→ℕ→ℕ){d:ℕ}(hd:d∈Icc 1 M)
  (le:∀t,d≤t→∀a,C a t≤(X.ag a t).card)
  (wq:∃a,C a d<(X.ag a d).card):
  rn M (fY C) (iw X):=by
 apply n3 hd (fun t ht=>qw X C t (le t ht))
 obtain⟨a,ha⟩:=wq
 exact .inl (sum_lt_sum (fun b _=>le d le_rfl b) ⟨a,mem_univ _,ha⟩)
variable[DecidableEq A]
section bc
variable[DecidableEq J]
def bE(F:Finset J)(L:Finset A)(a:A)(d:ℕ):=
 ((X.ag a d).filter fun p=>X.ax p∉F∧a∉L).card
def dI(F:Finset J)(L:Finset A):lG:=
 fY (bE X F L)
lemma na(W:X.eC)(cy:∀j,0<X.k j)
  (bound:∀j,X.k j≤M)(F:Finset J)(L:Finset A)(ne:F.Nonempty):
  rn M (dI X F L) (iw X):=by
 obtain⟨j,hj⟩:=ne
 obtain⟨p,hp⟩:=W.cu j
 apply n4 X (bE X F L) (d:=1)
  (mem_Icc.mpr ⟨le_rfl,(cy j).trans_le (bound j)⟩)
 ·exact fun _ _ _=>card_le_card (filter_subset _ _)
 ·refine⟨X.ai (W.aD p),?_⟩
  apply card_lt_card
  apply filter_ssubset.mpr
  refine⟨p,mem_filter.mpr ⟨(W.eN _ _).mpr rfl,?_⟩,?_⟩
  ·rw[hp]
   exact cy j
  ·exact fun h=>h.1 (hp.symm▸hj)
end bc
end aa
namespace aa
open Topology ab.Topology ab.bK ab.bB
open Finset
structure ak where
 aN:aU.{u}
 aS:aU.{u}
 sf:CWComplex.Finite aN.carrier
 sc:ConnectedSpace aN.carrier
 tf:CWComplex.Finite aS.carrier
 f:C(aN.carrier,aS.carrier)
 dL:Function.Surjective f
 n5:ℕ
 aq:ℕ
 bg:ℕ
 bd:ℕ
 aA:ℕ
 ag:ℕ
 X:bt (Fin n5) (Fin aq) (Fin bg) (Fin bd) (Fin aA) (Fin ag)
 W:X.eC
 qx:∀p,X.qh (W.aD (W.next p)) (W.next p)=X.oV (W.aD p)
 aw:o5 X W
 cy:∀j,0<X.k j
 eR:¬f.Nullhomotopic→Function.Surjective X.aH
 dO:Fin bg≃RelCWComplex.cell aN.carrier 0
namespace ak
def dY(m:ak):lG:=iw m.X
def ro(m:ak):ℕ:=univ.sup m.X.k
lemma bound(m:ak)(j:Fin m.aA):m.X.k j≤ m.ro:=
 le_sup (f:=m.X.k) (mem_univ j)
def t6(m:ak):Prop:=
 ∃x:m.aN.carrier,¬d1 (FundamentalGroup m.aN.carrier x)
def dJ(m:ak):Prop:=¬m.f.Nullhomotopic
noncomputable def c5(m:ak)(i:Fin m.bg):m.aN.carrier:=
 letI:=m.aN.aF
 (aB.point (X:=m.aN.carrier) (m.dO i)).val
lemma rp(m:ak):Nonempty (Fin m.bg):=by
 obtain⟨x⟩:=m.sc.toNonempty
 let:=m.aN.aF
 obtain⟨v⟩:=aB.m9 (X:=m.aN.carrier) m.aN.la x
 exact⟨m.dO.symm v⟩
lemma pC{m n:ak.{u}}(p:C(m.aN.carrier,n.aN.carrier))
  (hs:Function.Surjective p)(n1:bw p)(h:m.t6):n.t6:=by
 obtain⟨x,hx⟩:=h
 exact⟨p x,kX (A:=m.aN) (B:=n.aN) p m.sf m.sc hs n1 x hx⟩
lemma bU(A:aU)(h:CWComplex.Finite A.carrier):
  letI:=A.aF
  CWComplex.Finite (Set.univ:Set A.carrier):=by
 let:=A.aF
 apply CWComplex.finite_of_finite_cells
 exact CWComplex.finite_cells_of_finite (C:=A.carrier) (finite:=h)
end ak
end aa
namespace aa
open Set Topology ab.Topology
open scoped unitInterval
section
namespace bu
structure bV(X:Type u)[TopologicalSpace X](R:X→X→Prop)where
 bn:Type u
 [q3:TopologicalSpace bn]
 [lD:CompactSpace bn]
 [g9:T2Space bn]
 bf:C(X,bn)
 aG:IsQuotientMap bf
 d9:∀x y,bf x=bf y↔R x y
instance bV.iT{X:Type u}[TopologicalSpace X]{R:X→X→Prop}(A:bV X R):TopologicalSpace A.bn:=A.q3
instance bV.iC{X:Type u}[TopologicalSpace X]{R:X→X→Prop}(A:bV X R):CompactSpace A.bn:=A.lD
instance bV.iH{X:Type u}[TopologicalSpace X]{R:X→X→Prop}(A:bV X R):T2Space A.bn:=A.g9
variable{X:Type u}{Y:Type v}[TopologicalSpace X][TopologicalSpace Y]
lemma qy[CompactSpace X][T2Space X]{q:C(X,Y)}
  (hq:IsQuotientMap q)(tK:IsClosed {z:X×X | q z.1=q z.2}):
  T2Space Y:=by
 have closed:IsClosedMap q:=by
  intro S hS
  apply((isQuotientMap_iff_isClosed.mp hq).2 _).mpr
  have eq:q ⁻¹' (q '' S)=Prod.snd '' ({z:X×X | q z.1=q z.2}∩Prod.fst ⁻¹' S):=by
   ext y
   constructor
   ·rintro⟨x,hx,he⟩
    exact⟨(x,y),⟨he,hx⟩,rfl⟩
   ·rintro⟨⟨x,y⟩,⟨he,hx⟩,rfl⟩
    exact⟨x,hx,he⟩
  rw[eq]
  exact((tK.inter (hS.preimage continuous_fst)).isCompact.image continuous_snd).isClosed
 have d9 (y:Y):IsClosed {x | q x=y}:=by
  obtain⟨x,rfl⟩:=hq.surjective y
  exact tK.preimage (continuous_id.prodMk (continuous_const (y:=x)))
 apply(t2Space_iff Y).mpr
 intro y z ne
 have vU:Disjoint {x | q x=y} {x | q x=z}:=
  Set.disjoint_left.mpr fun _ hy hz=>ne (Eq.trans (Eq.symm hy) hz)
 obtain⟨U,V,hu,hv,sy,sz,d⟩:=normal_separation (d9 y) (d9 z) vU
 refine⟨(q '' Uᶜ)ᶜ,(q '' Vᶜ)ᶜ,(closed _ hu.isClosed_compl).isOpen_compl,
  (closed _ hv.isClosed_compl).isOpen_compl,?_,?_,Set.disjoint_left.mpr ?_⟩
 ·rintro⟨x,hx,he⟩
  exact hx (sy he)
 ·rintro⟨x,hx,he⟩
  exact hx (sz he)
 ·intro w hw vh
  obtain⟨x,rfl⟩:=hq.surjective w
  exact Set.disjoint_left.mp d
   (show x∈U from Classical.byContradiction fun hn=>hw ⟨x,hn,rfl⟩)
   (show x∈V from Classical.byContradiction fun hn=>vh ⟨x,hn,rfl⟩)
def ez[CompactSpace X][T2Space X](R:X→X→Prop)
  (ta:Equivalence R)(closed:IsClosed {z:X×X | R z.1 z.2}):
  bV X R:=by
 let s:Setoid X:=⟨R,ta⟩
 let q:C(X,Quotient s):=⟨Quotient.mk s,continuous_quotient_mk'⟩
 have hq:IsQuotientMap q:=isQuotientMap_quotient_mk'
 have eq (x y:X):q x=q y↔R x y:=Quotient.eq
 letI:CompactSpace (Quotient s):=hq.surjective.compactSpace q.continuous
 letI:T2Space (Quotient s):=qy hq (by simpa only[eq]using closed)
 exact{bn:=Quotient s,bf:=q,aG:=hq,d9:=eq}
namespace bV
variable{R:X→X→Prop}(p:bV X R)
def nq(f:C(X,Y))(h:∀x y,R x y→f x=f y):C(p.bn,Y):=
 p.aG.lift f fun x y he=>h x y ((p.d9 x y).mp he)
lemma pD(f:C(X,Y))(h:∀x y,R x y→f x=f y):
  (p.nq f h).comp p.bf=f:=
 p.aG.lift_comp f _
end bV
section tb
private def t7(a:C(I,X))(s:I):Path (a 0) (a s):=
 ⟨⟨fun t => a (min t s),a.continuous.comp (continuous_id.min continuous_const)⟩,
   congrArg a (min_eq_left s.property.1),congrArg a (min_eq_right s.property.2)⟩
def jz(D:Set Y)(x y:Y):Prop:=
 x=y∨x∈D∧y∈D
def c6(S:Set X)(x y:X):Prop:=
 x=y∨JoinedIn S x y
omit [TopologicalSpace Y]in
lemma pE(D:Set Y):Equivalence (jz D):=by
 refine⟨fun _=> .inl rfl,?_,?_⟩
 ·rintro x y (rfl|⟨hx,hy⟩)
  ·exact .inl rfl
  ·exact .inr ⟨hy,hx⟩
 ·rintro x y z (rfl|⟨hx,hy⟩) h
  ·exact h
  rcases h with rfl|⟨_,hz⟩
  ·exact .inr ⟨hx,hy⟩
  ·exact .inr ⟨hx,hz⟩
lemma nb(S:Set X):Equivalence (c6 S):=by
 refine⟨fun _=> .inl rfl,?_,?_⟩
 ·rintro x y (rfl|h)
  ·exact .inl rfl
  ·exact .inr h.symm
 ·rintro x y z (rfl|h) h'
  ·exact h'
  rcases h' with rfl|h'
  ·exact .inr h
  ·exact .inr (h.trans h')
private lemma oH[LocallyPathConnectedSpace X]:
  IsClosed {z:X×X | Joined z.1 z.2}:=by
 apply isOpen_compl_iff.mp
 apply isOpen_iff_mem_nhds.mpr
 rintro⟨x,y⟩ wt
 apply Filter.mem_of_superset
  (prod_mem_nhds ((IsOpen.pathComponent x).mem_nhds (Joined.refl x))
    ((IsOpen.pathComponent y).mem_nhds (Joined.refl y)))
 rintro⟨a,b⟩ ⟨ha,hb⟩ rI
 exact wt ((show Joined x a from ha).trans
  ((show Joined a b from rI).trans (show Joined y b from hb).symm))
lemma mm[CompactSpace X][T2Space X]
  {S:Set X}[LocallyPathConnectedSpace S](hs:IsClosed S):
  IsClosed {z:X×X | c6 S z.1 z.2}:=by
 let:CompactSpace S:=isCompact_iff_compactSpace.mp hs.isCompact
 let i:S×S→X×X:=fun z=>(z.1.val,z.2.val)
 have px:Continuous i:=
  (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
 have eq:{z:X×X | c6 S z.1 z.2}=
   diagonal X∪i '' {z:S×S | Joined z.1 z.2}:=by
  ext ⟨x,y⟩
  constructor
  ·rintro(he|h)
   ·exact .inl he
   ·exact .inr ⟨(⟨x,h.source_mem⟩,⟨y,h.target_mem⟩),h.joined_subtype,rfl⟩
  ·rintro(he|⟨⟨a,b⟩,h,he⟩)
   ·exact .inl he
   ·obtain⟨rfl,rfl⟩:=Prod.mk.inj he
    exact .inr ((joinedIn_iff_joined a.property b.property).mpr h)
 rw[eq]
 exact isClosed_diagonal.union (oH.isCompact.image px).isClosed
variable{D:Set Y}(f:C(X,Y))(hd:IsClosed D)
def target[CompactSpace Y][T2Space Y]:bV Y (jz D):=
 ez _ (pE D) (isClosed_diagonal.union (hd.prod hd))
variable[CompactSpace X][T2Space X][LocallyPathConnectedSpace (f ⁻¹' D:Set X)]
def source:bV X (c6 (f ⁻¹' D)):=
 ez _ (nb _) (mm (hd.preimage f.continuous))
lemma pF:bw (source f hd).bf:=by
 intro x y he
 rcases ((source f hd).d9 x y).mp he with rfl|h
 ·exact⟨Path.refl x,fun _=>rfl⟩
 refine⟨h.somePath,fun t=>Eq.symm (((source f hd).d9 _ _).mpr (.inr ?_))⟩
 let p:=t7 h.somePath.toContinuousMap t
 exact⟨p.cast h.somePath.source.symm rfl,fun s=>h.somePath_mem (min s t)⟩
variable[CompactSpace Y][T2Space Y]
omit [CompactSpace X] [T2Space X] [LocallyPathConnectedSpace (f ⁻¹' D:Set X)]in
lemma hT:∀x y,c6 (f ⁻¹' D) x y→
  ((target hd).bf.comp f) x=((target hd).bf.comp f) y:=by
 rintro x y (rfl|h)
 ·rfl
 ·exact((target hd).d9 _ _).mpr (.inr ⟨h.source_mem,h.target_mem⟩)
def mn:C((source f hd).bn,(target hd).bn):=
 (source f hd).nq ((target hd).bf.comp f) (hT f hd)
lemma iV:
  (target hd).bf.comp f=(mn f hd).comp (source f hd).bf:=
 ((source f hd).pD _ (hT f hd)).symm
end tb
end bu
namespace bu.bV
variable{X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]{R:X→X→Prop}(P:bV X R)(e:P.bn≃ₜ Y)
def f2:C(X,Y):=⟨e∘P.bf,e.continuous.comp P.bf.continuous⟩
lemma jA:Function.Surjective (P.f2 e):=
 e.surjective.comp P.aG.surjective
lemma mo(x y:X):P.f2 e x=P.f2 e y↔R x y:=
 e.injective.eq_iff.trans (P.d9 x y)
lemma nc(h:bw P.bf):bw (P.f2 e):=by
 intro x y he
 obtain⟨a,gO⟩:=h x y (e.injective he)
 exact⟨a,fun t=>congrArg e (gO t)⟩
end bu.bV
namespace ak
open bu
lemma et(A:aU.{u})(hf:CWComplex.Finite A.carrier):
  CompactSpace A.carrier:=
 isCompact_iff_compactSpace.mp (ab.cY.bH A.carrier)
lemma n6(m:ak.{u})(D:Set m.aS.carrier)
  (sub:letI:=m.aN.aF
           ∃T:CWComplex.Subcomplex (Set.univ:Set m.aN.carrier),
            (T:Set m.aN.carrier)=m.f ⁻¹' D):
  LocallyPathConnectedSpace (m.f ⁻¹' D:Set m.aN.carrier):=by
 let:=m.aN.aF
 obtain⟨T,eq⟩:=sub
 rw[←eq]
 exact(km (E:=m.aN.carrier) m.aN.la T).cb
def eS(m n:ak.{u}){D:Set m.aS.carrier}(hd:IsClosed D):Prop:=
 letI:CompactSpace m.aN.carrier:=et _ m.sf
 letI:CompactSpace m.aS.carrier:=et _ m.tf
 ∃pc:LocallyPathConnectedSpace (m.f ⁻¹' D:Set m.aN.carrier),
  letI:=pc
  ∃(e:(source m.f hd).bn≃ₜ n.aN.carrier)
   (r:(bu.target hd).bn≃ₜ n.aS.carrier),
   ∀x,r (mn m.f hd x)=n.f (e x)
lemma eS.aC{m n:ak.{u}}{D:Set m.aS.carrier}
  {hd:IsClosed D}(w:eS m n hd):
  ∃(p:C(m.aN.carrier,n.aN.carrier)) (q:C(m.aS.carrier,n.aS.carrier)),
   Function.Surjective p∧bw p∧jS q D∧q.comp m.f=n.f.comp p:=by
 let:CompactSpace m.aN.carrier:=et _ m.sf
 let:CompactSpace m.aS.carrier:=et _ m.tf
 obtain⟨pc,e,r,nZ⟩:=w
 let:LocallyPathConnectedSpace (m.f ⁻¹' D:Set m.aN.carrier):=pc
 refine⟨(source m.f hd).f2 e,(bu.target hd).f2 r,
  (source m.f hd).jA e,(source m.f hd).nc e (pF m.f hd),
  ⟨(bu.target hd).jA r,(bu.target hd).mo r⟩,?_⟩
 apply ContinuousMap.ext
 intro x
 exact(congrArg r (DFunLike.congr_fun (iV m.f hd) x)).trans
  (nZ ((source m.f hd).bf x))
end ak
end
end aa
namespace aa.ak
open Topology ab.Topology ab.bK
open dz.af.aQ
open scoped unitInterval
variable{m:ak.{u}}
structure cO(m:ak.{u})where
 ag:Fin m.aA→List (Fin m.ag)
 ax:∀j p,p∈ag j↔m.X.ax p=j
 unique:∀j,(ag j).Nodup
 aw:ar m.aS.carrier (Fin m.aA) 2
 aj:au.bm aw
  (fun j=>aY m.X ((ag j).map m.W.aD))
 trace:∀j t,aj.b8 j t=aj.pt∨
  ∃p∈ag j,∃s:I,aj.b.edge (m.X.ai (m.W.aD p)) s=aj.b8 j t
 bT:a1.{u} (fun j=>aY m.X ((ag j).map m.W.aD))
namespace cO
variable(T:cO m)
def cW:d3.{u} m.X where
 bs j:=(T.ag j).map m.W.aD
 qj:=by
  intro j i hi
  obtain⟨p,hp,rfl⟩:=List.mem_map.mp hi
  exact⟨p,(m.W.eN _ _).mpr rfl,(T.ax j p).mp hp⟩
 bT:=T.bT
lemma dD(F:Finset (Fin m.aA))(L:Finset (Fin m.aq))
  (h:aR m.X F L):T.aj.aR F L:=by
 intro j t
 rcases T.trace j.val t with he|⟨p,hp,s,hs⟩
 ·exact .inl (congrArg Subtype.val he)
 ·have hl:=h j.val j.property (m.X.ai (m.W.aD p)) p
   ((m.W.eN _ _).mpr rfl) ((T.ax j.val p).mp hp)
  exact .inr ⟨⟨_,hl⟩,s,congrArg Subtype.val hs⟩
lemma closed(F:Finset (Fin m.aA))(L:Finset (Fin m.aq))
  (h:aR m.X F L):IsClosed (T.aj.bR F L):=
 letI:=au.ao.cw T.aj
 (T.aj.b0 F L (T.dD F L h)).closed
end cO
end aa.ak
namespace aa
open Set Topology ab.Topology
open scoped unitInterval
variable{Y Z:Type*}[TopologicalSpace Y][TopologicalSpace Z][CWComplex (univ:Set Y)]
structure f3(C:CWComplex.Subcomplex (univ:Set Y))(e:C(I,Y))(q:C(Y,I)):Prop where
 a0:∀y,y∈(C:Set Y)∨∃t,e t=y
 ba:∀t,q (e t)=t
 bY:∀y∈(C:Set Y),q y=0∨q y=1
 attach:∀t,e t∈(C:Set Y)↔t=0∨t=1
variable[T2Space Y]{C:CWComplex.Subcomplex (univ:Set Y)}{e:C(I,Y)}{q:C(Y,I)}
private lemma f3.vi(h:f3 C e q)(f:C(Y,Z))(a b:I)(ne:a≠b)
  (bY:∀y∈(C:Set Y),q y=a∨q y=b):
  Continuous (fun y=>if q y=a then f y else f (e a)):=by
 refine Continuous.if ?_ f.continuous continuous_const
 intro y hy
 have eq:q y=a:=by
  have cl:IsClosed {z | q z=a}:=isClosed_eq q.continuous continuous_const
  exact(closure_minimal (Subset.refl _) cl) hy.1
 have sub:{z | q z=a}ᶜ⊆{z | q z=b}∪range e:=by
  intro z hz
  rcases h.a0 z with hc|ht
  ·exact .inl ((bY z hc).resolve_left hz)
  ·exact .inr ht
 have cl:IsClosed ({z | q z=b}∪range e):=
  (isClosed_eq q.continuous continuous_const).union (isCompact_range e.continuous).isClosed
 have mem:y∈frontier ({z | q z=a}ᶜ):=by rwa[frontier_compl]
 rcases closure_minimal sub cl mem.1 with hb|⟨t,rfl⟩
 ·exact(ne (eq.symm.trans hb)).elim
 ·rw[h.ba]at eq
  rw[eq]
private def rr(q:C(Y,I))(a:I)(f:C(Y,Z)):Prop:=
 ∃z,∃H:C(I×Y,Z),(∀y,q y=a→H (0,y)=f y)∧∀y,H (1,y)=z
variable[CWComplex.Finite (univ:Set Y)]
private lemma f3.oI(h:f3 C e q){f:C(Y,Z)}
  (l:rr q 0 f)(r:rr q 1 f):f.Nullhomotopic:=by
 obtain⟨z,L,wu,wv⟩:=l
 obtain⟨w,R,wx,wy⟩:=r
 let k:C(I×C,Z):=⟨fun p=>if(q p.2.val:ℝ)≤1/2 then L (p.1,p.2.val)
  else R (p.1,p.2.val),by
   refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const ?_
   intro p hp
   rcases h.bY _ p.2.property with he|he<;>norm_num[he]at hp⟩
 have left (t:I) (y:C) (hy:q y.val=0):k (t,y)=L (t,y.val):=by
  norm_num[k,hy]
 have right (t:I) (y:C) (hy:q y.val=1):k (t,y)=R (t,y.val):=by
  norm_num[k,hy]
 have aD (y:C):k (0,y)=f y.val:=by
  rcases h.bY _ y.property with hy|hy
  ·exact(left _ _ hy).trans (wu _ hy)
  ·exact(right _ _ hy).trans (wx _ hy)
 obtain⟨H,u0,xf⟩:=ab.cY.fA C f k aD
 let m:=H.comp ((ContinuousMap.const I (1:I)).prodMk e)
 have rW (y:C):H (1,y.val)=if q y.val=0 then z else w:=by
  rw[xf]
  rcases h.bY _ y.property with hy|hy
  ·rw[left _ _ hy,wv,if_pos hy]
  ·rw[right _ _ hy,wy,if_neg (by rw[hy];exact one_ne_zero)]
 have tI:f.Homotopic (m.comp q):=by
  refine⟨⟨H,u0,?_⟩⟩
  intro y
  change H (1,y)=H (1,e (q y))
  rcases h.a0 y with hy|⟨t,rfl⟩
  ·have ha:=(h.attach _).mpr (h.bY _ hy)
   exact(rW ⟨y,hy⟩).trans (by simpa only[h.ba]using(rW ⟨_,ha⟩).symm)
  ·rw[h.ba]
 have s8:ContractibleSpace I:=
  (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,left_mem_Icc.mpr zero_le_one⟩
 obtain⟨p,hp⟩:=(((contractible_iff_id_nullhomotopic _).mp s8).comp_left q).comp_right m
 exact⟨p,tI.trans hp⟩
lemma mq{κ:Type*}(U:κ→Set Y)(s:Finset κ)
  {D:Set Z}(s8:ContractibleSpace D)(f:C(Y,Z))
  (rO:∀y,f y∉D→∃i∈s,y∈U i)
  (vB:∀i∈s,∃(C:CWComplex.Subcomplex (univ:Set Y)) (e:C(I,Y)) (q:C(Y,I)),
    f3 C e q∧f (e 0)∈D∧f (e 1)∈D∧∀y∈U i,y∉(C:Set Y)):
  f.Nullhomotopic:=by
 classical
 induction s using Finset.induction_on generalizing f with
 | empty=>
  have vC (y:Y):f y∈D:=by
   by_contra hn
   simpa using rO y hn
  let g:C(Y,D):=⟨fun y=>⟨f y,vC y⟩,f.continuous.subtype_mk vC⟩
  exact(((contractible_iff_id_nullhomotopic _).mp s8).comp_left g).comp_right (c1 D)
 | @insert i s _ ih=>
  obtain⟨C,e,q,h,u0,r8,xg⟩:=vB i (Finset.mem_insert_self _ _)
  have eu (a b:I) (ne:a≠b) (ha:f (e a)∈D)
    (bY:∀y∈(C:Set Y),q y=a∨q y=b):rr q a f:=by
   let g:C(Y,Z):=⟨_,h.vi f a b ne bY⟩
   have a9 (y:Y) (hy:f y∈D):g y∈D:=by
    change(if q y=a then f y else f (e a))∈D
    split<;>assumption
   have oX:g.Nullhomotopic:=by
    apply ih g
    ·intro y hy
     obtain⟨j,hj,mem⟩:=rO y (mt (a9 y) hy)
     rcases Finset.mem_insert.mp hj with rfl|hs
     ·obtain⟨t,rfl⟩:=(h.a0 y).resolve_left (xg y mem)
      exfalso
      apply hy
      change(if q (e t)=a then f (e t)else f (e a))∈D
      rw[h.ba]
      split
      ·rename_i ht
       exact ht.symm▸ha
      ·exact ha
     ·exact⟨j,hs,mem⟩
    ·intro j hj
     obtain⟨B,d,p,hd,hl,hr,ho⟩:=vB j (Finset.mem_insert_of_mem hj)
     exact⟨B,d,p,hd,a9 _ hl,a9 _ hr,ho⟩
   obtain⟨z,⟨H⟩⟩:=oX
   exact⟨z,H.toContinuousMap,fun y hy=>(H.apply_zero y).trans (if_pos hy),H.apply_one⟩
  exact h.oI (eu 0 1 zero_ne_one u0 h.bY)
   (eu 1 0 one_ne_zero r8 (fun y hy=>(h.bY y hy).symm))
end aa
namespace aa.aT
open Set Topology ab.Topology
open scoped unitInterval
abbrev cV:=AddCircle (1:ℝ)
abbrev bf (x:ℝ):cV:=x
abbrev mN (x:cV):=bf ⁻¹' ({x}:Set cV)
lemma a0:IsCoveringMap bf:=AddCircle.isCoveringMap_coe (1:ℝ)
lemma dL:Function.Surjective bf:=QuotientAddGroup.mk_surjective
lemma lH{x y:ℝ}(h:bf x=bf y):∃n:ℤ,(n:ℝ)=x-y:=by
 have hh:bf (x-y)=0:=(AddCircle.coe_sub 1 x y).trans (sub_eq_zero.mpr h)
 obtain⟨n,hn⟩:=(AddCircle.coe_eq_zero_iff 1).mp hh
 exact⟨n,by simpa only[zsmul_eq_mul,mul_one]using hn⟩
lemma ix{u v:C(I,ℝ)}(h:∀t,bf (u t)=bf (v t)):
  u 1-u 0=v 1-v 0:=by
 have hv (t:I):bf (u t-v t)=0:=
  (AddCircle.coe_sub 1 _ _).trans (sub_eq_zero.mpr (h t))
 have he:=a0.const_of_comp (u.continuous.sub v.continuous)
  (fun s t=>(hv s).trans (hv t).symm) 1 0
 change u 1-v 1=u 0-v 0 at he
 linarith
variable{x:cV}
def n7(e:mN x)(g:FundamentalGroup cV x):ℤ:=
 (lH (show bf (a0.monodromy g.toPath e).val=bf e.val from
   (show bf (a0.monodromy g.toPath e).val=x from(a0.monodromy g.toPath e).property).trans
     (show bf e.val=x from e.property).symm)).choose
lemma gj(e:mN x)(g:FundamentalGroup cV x):
  (n7 e g:ℝ)=(a0.monodromy g.toPath e).val-e.val:=
 (lH (show bf (a0.monodromy g.toPath e).val=bf e.val from
   (show bf (a0.monodromy g.toPath e).val=x from(a0.monodromy g.toPath e).property).trans
     (show bf e.val=x from e.property).symm)).choose_spec
lemma tc(e e':mN x)(g:FundamentalGroup cV x):
  (a0.monodromy g.toPath e).val-e.val=(a0.monodromy g.toPath e').val-e'.val:=by
 obtain⟨γ⟩:=g
 have h (z:mN x):γ 0=bf z.val:=
  γ.source.trans (show bf z.val=x from z.property).symm
 let L (z:mN x):=a0.liftPath γ z.val (h z)
 have he (z:mN x) (t:I):bf (L z t)=γ t:=
  congrFun (a0.liftPath_lifts γ z.val (h z)) t
 have hd:L e 1-L e 0=L e' 1-L e' 0:=
  ix (fun t=>(he e t).trans (he e' t).symm)
 unfold L at hd
 rw[a0.liftPath_zero,a0.liftPath_zero]at hd
 exact hd
def t8(e:mN x):FundamentalGroup cV x→*Multiplicative ℤ where
 toFun g:=Multiplicative.ofAdd (n7 e g)
 map_one':=by
  apply Multiplicative.toAdd.injective
  change n7 e 1=0
  apply Int.cast_injective (α:=ℝ)
  rw[gj,Int.cast_zero]
  change(a0.monodromy (Path.Homotopic.Quotient.refl x) e).val-e.val=0
  rw[a0.monodromy_refl]
  exact sub_self _
 map_mul':=by
  intro g h
  apply Multiplicative.toAdd.injective
  change n7 e (g*h)=n7 e g+n7 e h
  apply Int.cast_injective (α:=ℝ)
  rw[Int.cast_add,gj,gj,gj]
  change(a0.monodromy (Path.Homotopic.Quotient.trans h.toPath g.toPath) e).val-_=_
  rw[a0.monodromy_trans_apply,tc e (a0.monodromy h.toPath e) g]
  ring
lemma lift{X:Type*}[TopologicalSpace X][ConnectedSpace X][LocallyPathConnectedSpace X]
  (x:X)(hn:¬d1 (FundamentalGroup X x))(f:C(X,cV)):
  ∃g:C(X,ℝ),∀z,(g z:cV)=f z:=by
 let:PathConnectedSpace X:= .of_locallyPathConnectedSpace
 obtain⟨t,ht⟩:=dL (f x)
 let e:mN (f x):=⟨t,ht⟩
 let p:C(ℝ,cV):=⟨bf,a0.continuous⟩
 have hr:(FundamentalGroup.map f x).range≤
   (FundamentalGroup.mapOfEq p (x:=t) (y:=f x) ht).range:=by
  rintro g ⟨w,hw⟩
  have hz:n7 e g=0:=by
   rw[←hw]
   exact congrArg Multiplicative.toAdd
    (gC hn ((t8 e).comp (FundamentalGroup.map f x)) w)
  have vD:(a0.monodromy g.toPath e).val=t:=by
   have hh:=gj e g
   rw[hz,Int.cast_zero]at hh
   exact sub_eq_zero.mp hh.symm
  obtain⟨γ⟩:=g
  have h0:=γ.source.trans ht.symm
  let L:Path t t:=
   ⟨a0.liftPath γ t h0,a0.liftPath_zero γ t h0,vD⟩
  refine⟨FundamentalGroup.fromPath (.mk L),?_⟩
  rw[FundamentalGroup.mapOfEq_apply]
  have he:(L.map p.continuous).cast ht.symm ht.symm=γ:=
   Path.ext (a0.liftPath_lifts γ t h0)
  exact congrArg (fun q:Path (f x) (f x)=>FundamentalGroup.fromPath (.mk q)) he
 obtain⟨g,⟨_,hg⟩,_⟩:=a0.existsUnique_continuousMap_lifts_of_range_le (f:=f) ht hr
 exact⟨g,fun z=>congrFun hg z⟩
end aa.aT
namespace aa
open Set Metric Topology ab.Topology
open dz.af.aK
open scoped unitInterval
variable{X:Type*}[TopologicalSpace X][CWComplex (Set.univ:Set X)]
structure lI(C:CWComplex.Subcomplex (Set.univ:Set X))(e:C(I,X)):Prop where
 attach:∀t,e t∈(C:Set X)↔t=0∨t=1
 a0:∀y,y∈(C:Set X)∨∃t,e t=y
 inj:∀s t,e s=e t→s=t∨(s=0∨s=1)∧(t=0∨t=1)
namespace lI
variable[T2Space X]{C:CWComplex.Subcomplex (Set.univ:Set X)}{e:C(I,X)}
variable[CWComplex.Finite (Set.univ:Set X)]
lemma rk(h:lI C e):
  ∃f:C(X,aT.cV),(∀x∈(C:Set X),f x=0)∧
   ∀t,f (e t)=aT.bf t.val:=by
 let:CompactSpace X:=isCompact_univ_iff.mp (ab.cY.bH univ)
 let:CompactSpace C:=isCompact_iff_compactSpace.mp C.closed.isCompact
 let q:C(C⊕I,X):=⟨Sum.elim Subtype.val e,
  continuous_sum_dom.mpr ⟨continuous_subtype_val,e.continuous⟩⟩
 let m:C(C⊕I,aT.cV):=⟨Sum.elim (fun _=>0) (fun t=>aT.bf t.val),
  continuous_sum_dom.mpr ⟨continuous_const,aT.a0.continuous.comp continuous_subtype_val⟩⟩
 have dL:Function.Surjective q:=by
  intro x
  rcases h.a0 x with hx|⟨t,rfl⟩
  ·exact⟨.inl ⟨x,hx⟩,rfl⟩
  ·exact⟨.inr t,rfl⟩
 have aG:IsQuotientMap q:=IsQuotientMap.of_surjective_continuous dL q.continuous
 have bW (t:I) (ht:t=0∨t=1):m (.inr t)=0:=by
  rcases ht with rfl|rfl
  ·exact AddCircle.coe_zero _
  ·exact AddCircle.coe_period _
 have uD (x:C) (t:I) (he:x.val=e t):m (.inl x)=m (.inr t):=
  (bW t ((h.attach t).mp (he▸x.property))).symm
 have pA:Function.FactorsThrough m q:=by
  rintro(x|s) (y|t) he
  ·rfl
  ·exact uD x t he
  ·exact(uD y s he.symm).symm
  ·rcases h.inj s t he with rfl|⟨hs,ht⟩
   ·rfl
   ·exact(bW s hs).trans (bW t ht).symm
 have te:=DFunLike.congr_fun (aG.lift_comp m pA)
 exact⟨aG.lift m pA,fun x hx=>te (.inl ⟨x,hx⟩),fun t=>te (.inr t)⟩
lemma u1(h:lI C e)
  (vE:∀f:C(X,AddCircle (1:ℝ)),∃g:C(X,ℝ),∀z,
    (g z:AddCircle (1:ℝ))=f z):
  ∃q,f3 C e q:=by
 obtain⟨f,hC,he⟩:=h.rk
 obtain⟨g,hg⟩:=vE f
 let c:=g (e 0)
 have zero (x:X) (hx:x∈(C:Set X)):aT.bf (g x)=0:=
  (hg x).trans (hC x hx)
 have hc:aT.bf c=0:=zero _ ((h.attach 0).mpr (.inl rfl))
 have vF (t:I):g (e t)=(t:ℝ)+c:=by
  have gO:aT.bf∘(g∘e)=aT.bf∘(fun u:I=>(u:ℝ)+c):=by
   funext u
   change(↑(g (e u)):AddCircle (1:ℝ))=↑((u:ℝ)+c)
   rw[hg,he,AddCircle.coe_add]
   change aT.bf u.val=aT.bf u.val+aT.bf c
   rw[hc,add_zero]
  have vG:(g∘e) 0=(0:I).val+c:=by simp[c]
  exact congrFun (aT.a0.eq_of_comp_eq (g.continuous.comp e.continuous)
   (continuous_subtype_val.add continuous_const) gO 0 vG) t
 let q:C(X,I):=⟨fun x=>⟨min 1 |g x-c|,le_min zero_le_one (abs_nonneg _),min_le_left _ _⟩,
  (continuous_const.min (g.continuous.sub continuous_const).abs).subtype_mk _⟩
 refine⟨q,h.a0,?_,?_,h.attach⟩
 ·intro t
  apply Subtype.ext
  change min 1 |g (e t)-c| =(t:ℝ)
  rw[vF,add_sub_cancel_right,abs_of_nonneg t.2.1,min_eq_right t.2.2]
 ·intro x hx
  by_cases eq:g x=c
  ·exact .inl (Subtype.ext (by simp[q,eq]))
  obtain⟨n,hn⟩:=aT.lH ((zero _ hx).trans hc.symm)
  have xh:n≠0:=by
   intro hz
   rw[hz,Int.cast_zero]at hn
   exact eq (sub_eq_zero.mp hn.symm)
  have le:1≤ |g x-c| :=by
   rw[←hn,←Int.cast_abs]
   exact_mod_cast Int.one_le_abs xh
  exact .inr (Subtype.ext (min_eq_left le))
end lI
end aa
namespace aa.aB
open Set Metric Topology ab.Topology ab.cY
open scoped unitInterval
open RelCWComplex au
variable{X:Type*}[TopologicalSpace X][T2Space X][CWComplex (univ:Set X)]
def bE(e:edge X)(n:ℕ):Set (cell (univ:Set X) n):=
 {i | (⟨n,i⟩:Σ n,cell (univ:Set X) n)≠⟨1,e⟩}
variable(hd:b7 (univ:Set X))(e:edge X)(h:∀j:cell (univ:Set X) 2,Disjoint (cellFrontier 2 j) (openCell 1 e))
include hd h in
lemma mr(n:ℕ)(i:bE e n):
  closedCell n i.val⊆(openCell 1 e)ᶜ:=by
 rintro _ ⟨z,hz,rfl⟩
 rcases (mem_closedBall.mp hz).lt_or_eq with hi|hb
 ·exact(disjoint_openCell_of_ne i.property).notMem_of_mem_left ⟨z,hi,rfl⟩
 have hf:RelCWComplex.map n i.val z∈cellFrontier n i.val:=⟨z,hb,rfl⟩
 by_cases hn:n≤1
 ·exact(disjoint_skeletonLT_openCell (j:=e) (by exact_mod_cast hn:
   (n:ℕ∞)≤↑(1:ℕ))).notMem_of_mem_left (cellFrontier_subset_skeletonLT n i.val hf)
 by_cases wa:2<n
 ·exact(hd n wa).elim i.val
 have eq:n=2:=by omega
 subst n
 exact(h i.val).notMem_of_mem_left hf
omit [T2Space X]in
lemma nf:
  (⋃n,⋃i:bE e n,openCell n i.val)=(openCell 1 e)ᶜ:=by
 apply Subset.antisymm
 ·exact iUnion_subset fun _=>iUnion_subset fun i=>fun _ hx=>
   (disjoint_openCell_of_ne i.property).notMem_of_mem_left hx
 ·intro x hx
  have hu:x∈⋃n,⋃i:cell (univ:Set X) n,openCell n i:=by
   rw[CWComplex.iUnion_openCell_eq_complex]
   exact mem_univ _
  obtain⟨n,wz⟩:=mem_iUnion.mp hu
  obtain⟨i,hi⟩:=mem_iUnion.mp wz
  have a9:i∈bE e n:=by
   intro eq
   cases eq
   exact hx hi
  exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨⟨i,a9⟩,hi⟩⟩
def kY:CWComplex.Subcomplex (univ:Set X):=
 CWComplex.Subcomplex.mk' univ (openCell 1 e)ᶜ (bE e)
  (mr hd e h) (nf e)
@[simp] lemma kZ :
  (kY hd e h:Set X)=(openCell 1 e)ᶜ:=rfl
private def c4(t:I):aE 1:=an.cT (fun _:Fin 1=>t)
private lemma iy(t:I):ao.time (c4 t)=t:=
 congrFun (an.bP (fun _:Fin 1=>t)) 0
private lemma gk{t:I}(ht:¬(t=0∨t=1)):
  (c4 t).val∈ball 0 1:=by
 rw[mem_ball]
 apply lt_of_le_of_ne (mem_closedBall.mp (c4 t).property)
 intro eq
 have he:=ao.cD (c4 t) eq
 rw[iy]at he
 exact ht he
lemma aJ(t:I):
  (ba e t).val∉openCell 1 e↔t=0∨t=1:=by
 constructor
 ·intro hn
  by_contra ht
  exact hn ⟨(c4 t).val,gk ht,rfl⟩
 ·intro ht
  have hb:(c4 t).val∈sphere 0 1:=an.dV ⟨0,ht⟩
  exact(disjoint_skeletonLT_openCell (j:=e) le_rfl).notMem_of_mem_left
   (cellFrontier_subset_skeletonLT 1 e ⟨(c4 t).val,hb,rfl⟩)
lemma iz:Set.range ((c1 (aV X)).comp (ba e))=closedCell 1 e:=by
 apply Subset.antisymm
 ·rintro _ ⟨t,rfl⟩
  exact⟨(c4 t).val,(c4 t).property,rfl⟩
 ·rintro _ ⟨v,hv,rfl⟩
  let z:aE 1:=⟨v,hv⟩
  refine⟨ao.time z,?_⟩
  have he:c4 (ao.time z)=z:=ao.dW (iy _)
  exact congrArg (fun u:aE 1=>RelCWComplex.map 1 e u.val) he
lemma dP(s t:I)(he:(ba e s).val=(ba e t).val):
  s=t∨(s=0∨s=1)∧(t=0∨t=1):=by
 by_cases hs:s=0∨s=1
 ·refine .inr ⟨hs,(aJ e t).mp ?_⟩
  rw[←he]
  exact(aJ e s).mpr hs
 have ht:¬(t=0∨t=1):=by
  rw[←aJ e t,←he,aJ e s]
  exact hs
 have eq:c4 s=c4 t:=by
  refine Subtype.ext ((RelCWComplex.map 1 e).injOn ?_ ?_ he)
  ·rw[source_eq]
   exact gk hs
  ·rw[source_eq]
   exact gk ht
 exact .inl ((iy s).symm.trans ((congrArg ao.time eq).trans (iy t)))
lemma k1:
  lI (kY hd e h) ((c1 (aV X)).comp (ba e)) where
 attach:=aJ e
 a0 x:=by
  rw[kZ]
  by_cases hx:x∈openCell 1 e
  ·right
   change x∈Set.range ((c1 (aV X)).comp (ba e))
   rw[iz]
   exact openCell_subset_closedCell 1 e hx
  ·exact .inl hx
 inj:=dP e
end aa.aB
namespace aa.aB
open Set Metric Topology ab.Topology ab.cY aa.au
open scoped unitInterval
variable{X:Type*}[TopologicalSpace X][T2Space X][CWComplex (univ:Set X)]
def o6(b:Bool):I≃ₜ I:=
 if b then Homeomorph.refl I else unitInterval.symmHomeomorph
def bC (e:edge X)(b:Bool):C(I,X):=
 ((c1 (aV X)).comp (ba e)).comp ⟨o6 b,(o6 b).continuous⟩
@[simp] lemma tO (e : edge X) (t : I) :
  bC e true t=(ba e t).val:=rfl
@[simp] lemma n8 (e : edge X) (t : I) :
  bC e false t=(ba e (unitInterval.symm t)).val:=rfl
open RelCWComplex
lemma gS(e:edge X)(b:Bool)(t:I):
  bC e (!b) t=bC e b (unitInterval.symm t):=by
 cases b<;>simp
lemma hV(e:edge X)(b:Bool):
  bC e (!b) 0=bC e b 1:=by
 rw[gS,unitInterval.symm_zero]
lemma gl(e:edge X)(b:Bool):
  Set.range (bC e b)=closedCell 1 e:=by
 have hr:Set.range (bC e true)=closedCell 1 e:=iz e
 cases b with
 | true=>exact hr
 | false=>
  rw[←hr]
  ext x
  constructor
  ·rintro⟨t,rfl⟩
   exact⟨unitInterval.symm t,(gS e true t).symm⟩
  ·rintro⟨t,rfl⟩
   exact⟨unitInterval.symm t,(gS e false t).symm⟩
lemma fS(e:edge X)(b:Bool)(t:I):
  bC e b t∉openCell 1 e↔t=0∨t=1:=by
 cases b with
 | true=>exact aJ e t
 | false=>
  rw[n8,aJ]
  constructor
  ·rintro(h|h)
   ·exact .inr (unitInterval.symmHomeomorph.injective (h.trans unitInterval.symm_one.symm))
   ·exact .inl (unitInterval.symmHomeomorph.injective (h.trans unitInterval.symm_zero.symm))
  ·rintro(rfl|rfl)<;>simp
end aa.aB
namespace aa.ak
open Topology ab.Topology
open scoped unitInterval
abbrev lJ (m:ak):=Fin m.bd×Bool
def bD(m:ak)(edge:Fin m.bd≃RelCWComplex.cell m.aN.carrier 1)
  (a:m.lJ):C(I,m.aN.carrier):=
 letI:=m.aN.aF
 aB.bC (X:=m.aN.carrier) (edge a.1) a.2
structure k2(m:ak.{u})where
 edge:Fin m.bd≃RelCWComplex.cell m.aN.carrier 1
 aI:Fin m.n5→C(I,m.aS.carrier)
 cA:∀a,m.bD edge a 0=m.c5 (m.X.aH a)
 df:∀a t,m.f (m.bD edge a t)=aI (m.X.aI a) t
 mv:letI:=m.aN.aF
  ∀(j:RelCWComplex.cell (Set.univ:Set m.aN.carrier) 2) (e:Fin m.bd),
  ¬Disjoint (RelCWComplex.cellFrontier 2 j) (RelCWComplex.openCell (C:=(Set.univ:Set m.aN.carrier)) 1 (edge e))→
   m.aw.oD e
end aa.ak
namespace aa
structure dt{J R:Type*}(w:J→List R)(ax:R→J)where
 next:R→R
 mem:∀j p,p∈w j↔ax p=j
 cu:∀j,∃p,ax p=j
 gO:∀p,ax (next p)=ax p
 ib:∀p q,ax p=ax q→∃n:ℕ,next^[n] p=q
 order:∀j p (u v:List R),w j=u++p::v→next p=(v++u).getLast?.getD p
namespace dt
variable{J R:Type*}{w:J→List R}{ax:R→J}(C:dt w ax)
lemma sv:Function.Bijective C.next:=by
 constructor
 ·intro p q eq
  obtain⟨i,hi⟩:=C.ib (C.next p) p (C.gO p)
  obtain⟨k,hk⟩:=C.ib (C.next q) q (C.gO q)
  rw[eq]at hi
  have iA:C.next^[i+1] (C.next q)=C.next q:=by
   rw[Nat.add_comm,Function.iterate_add_apply,hi]
   exact eq
  calc
   p=C.next^[i+1] q:=by rw[Function.iterate_add_apply,Function.iterate_one,hi]
   _=C.next^[i+1] (C.next^[k] (C.next q)):=by rw[hk]
   _=q:=by rw[←Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,iA,hk]
 ·intro p
  obtain⟨i,hi⟩:=C.ib (C.next p) p (C.gO p)
  exact⟨C.next^[i] p,(Function.iterate_succ_apply' C.next i p).symm.trans hi⟩
lemma eT{p q:R}{u v:List R}
  (h:q=(v++u).getLast?.getD p):
  (∃x,u=x++[q])∨(u=[]∧∃x,p::v=x++[q]):=by
 by_cases hu:u=[]
 ·subst u
  refine .inr ⟨rfl,?_⟩
  by_cases hv:v=[]
  ·subst v
   exact⟨[],congrArg (fun t=>[t]) h.symm⟩
  obtain⟨x,a,rfl⟩:=(show∃x a,v=x++[a]from
   ⟨_,_,(List.dropLast_append_getLast hv).symm⟩)
  rw[List.append_nil,List.getLast?_concat]at h
  exact⟨p::x,by rw[h];rfl⟩
 ·obtain⟨x,a,rfl⟩:=(show∃x a,u=x++[a]from
   ⟨_,_,(List.dropLast_append_getLast hu).symm⟩)
  rw[←List.append_assoc,List.getLast?_concat]at h
  exact .inl ⟨x,by rw[h];rfl⟩
lemma lK(j:J)(p:R)(u v:List R)(aO:w j=u++p::v):
  (∃x,u=x++[C.next p])∨(u=[]∧∃x,p::v=x++[C.next p]):=
 eT (C.order j p u v aO)
lemma qb(j:J)(p:R)(mw:ax p=j):
  (∃x y,w j=x++C.next p::p::y)∨(∃x,w j=p::x++[C.next p])∨
  (w j=[p]∧C.next p=p):=by
 obtain⟨u,v,aO⟩:=List.append_of_mem ((C.mem j p).mpr mw)
 rcases C.lK j p u v aO with⟨x,hx⟩|⟨rfl,x,hx⟩
 ·exact .inl ⟨x,v,by rw[aO,hx,List.append_assoc];rfl⟩
 ·cases x with
  | nil=>
   obtain⟨hp,rfl⟩:=List.cons.inj hx
   exact .inr (.inr ⟨aO,hp.symm⟩)
  | cons a t=>
   obtain⟨rfl,_⟩:=List.cons.inj hx
   exact .inr (.inl ⟨t,aO.trans hx⟩)
lemma pG(p:R)(u v x y:List R)(hd:(u++p::v).Nodup)
  (he:u++p::v=x++p::y):u=x∧v=y:=by
 classical
 have cy (s t:List R) (h:(s++p::t).Nodup):
   (s++p::t).idxOf p=s.length:=by
  have u2:p∉s:=fun hp=>
   (List.nodup_append.mp h).2.2 p hp p List.mem_cons_self rfl
  simp[List.idxOf_append_of_notMem u2]
 have wV:=cy u v hd
 rw[he,cy x y (he▸hd)]at wV
 obtain⟨eq,h⟩:=List.append_inj he wV.symm
 exact⟨eq,(List.cons.inj h).2⟩
private lemma bb(l:List R)(f:R→R)
  (order:∀p u v,l=u++p::v→f p=(v++u).getLast?.getD p)
  (p q:R)(u b v:List R)(aO:l=u++p::b++q::v):
  f^[b.length+1] q=p:=by
 have i7 (x y:R) (s t:List R) (h:l=s++x::y::t):f y=x:=by
  have he:=order y (s++[x]) t (by rw[List.append_assoc];exact h)
  rwa[←List.append_assoc,List.getLast?_concat]at he
 induction b generalizing p u with
 | nil=>exact i7 p q u v (by simpa using aO)
 | cons a b ih=>
  have sub:l=(u++[p])++a::b++q::v:=by
   simpa only[List.append_assoc,List.cons_append,List.nil_append]using aO
  rw[List.length_cons,Function.iterate_succ_apply',ih a (u++[p]) sub]
  exact i7 p a u (b++q::v) (by simpa only[List.append_assoc,List.cons_append]using aO)
lemma vH(l:List R)(f:R→R)
  (order:∀p u v,l=u++p::v→f p=(v++u).getLast?.getD p)
  (p q:R)(hp:p∈l)(hq:q∈l):∃n:ℕ,f^[n] p=q:=by
 cases l with
 | nil=>simp at hp
 | cons a l=>
  obtain⟨i,hi⟩:∃i:ℕ,f^[i] p=a:=by
   rcases List.mem_cons.mp hp with he|ht
   ·exact⟨0,he⟩
   obtain⟨u,v,hu⟩:=List.append_of_mem ht
   exact⟨_,bb _ f order a p [] u v (by rw[hu];rfl)⟩
  obtain⟨x,hx⟩:∃x,a::l=x++[f a]:=by
   rcases eT (order a [] l rfl)with⟨x,h⟩|⟨_,x,h⟩
   ·simp at h
   ·exact⟨x,h⟩
  obtain⟨k,hk⟩:∃k:ℕ,f^[k] (f a)=q:=by
   rw[hx]at hq
   rcases List.mem_append.mp hq with hq|he
   ·obtain⟨u,v,hu⟩:=List.append_of_mem hq
    exact⟨_,bb _ f order q (f a) u v [] (by rw[hx,hu])⟩
   ·exact⟨0,(List.mem_singleton.mp he).symm⟩
  exact⟨k+(i+1),by rw[Function.iterate_add_apply,Function.iterate_succ_apply',hi,hk]⟩
noncomputable def uE(w:J→List R)(ax:R→J)
  (hw:∀j p,p∈w j↔ax p=j)(hn:∀j,(w j).Nodup)
  (rJ:∀j,w j≠[]):dt w ax:=by
 have split (p:R):∃t:List R×List R,w (ax p)=t.1++p::t.2:=by
  obtain⟨u,v,h⟩:=List.append_of_mem ((hw (ax p) p).mpr rfl)
  exact⟨(u,v),h⟩
 let vi (p:R):=Classical.choose (split p)
 have hc (p:R):w (ax p)=(vi p).1++p::(vi p).2:=
  Classical.choose_spec (split p)
 let f (p:R):=((vi p).2++(vi p).1).getLast?.getD p
 have order (j:J) (p:R) (u v:List R) (h:w j=u++p::v):
   f p=(v++u).getLast?.getD p:=by
  have ho:=(hw j p).mp (by simp[h])
  subst j
  obtain⟨wA,wB⟩:=pG p _ _ u v ((hc p)▸hn (ax p)) ((hc p).symm.trans h)
  unfold f
  rw[wA,wB]
 refine⟨f,hw,?_,?_,?_,order⟩
 ·intro j
  obtain⟨p,hp⟩:=List.exists_mem_of_ne_nil _ (rJ j)
  exact⟨p,(hw j p).mp hp⟩
 ·intro p
  apply(hw (ax p) (f p)).mp
  obtain⟨u,v,h⟩:=List.append_of_mem ((hw (ax p) p).mpr rfl)
  rcases eT (order _ p u v h)with⟨x,hx⟩|⟨rfl,x,hx⟩
  ·rw[h,hx]
   exact List.mem_append.mpr (.inl (by simp))
  ·rw[h,List.nil_append,hx]
   simp
 ·intro p q eq
  exact vH _ f (order (ax p)) p q ((hw _ _).mpr rfl) ((hw _ _).mpr eq.symm)
end dt
end aa
namespace aa.ak
open Topology ab.Topology dz.af.aK
open scoped unitInterval
def cd(m:ak.{u})(j:RelCWComplex.cell m.aN.carrier 2)(z:aE 2):
  m.aN.carrier:=
 letI:=m.aN.aF
 RelCWComplex.map (C:=(Set.univ:Set m.aN.carrier)) 2 j z.val
structure al(m:ak.{u})where
 aN:k2 m
 aS:cO m
 face:(Σ j:Fin m.aA,Fin (m.X.k j))≃RelCWComplex.cell m.aN.carrier 2
 cL:∀i t,aN.aI i t=(aS.aj.b.edge (m.X.ai i)
  (if(m.X.aP i).2 then t else unitInterval.symm t)).val
 j9:∀j z,m.f (m.cd (face j) z)=aS.aw.ah j.1 z
 order:∀(j:Fin m.aA) (p:Fin m.ag) (u v:List (Fin m.ag)),
  aS.ag j=u++p::v→m.W.next p=(v++u).getLast?.getD p
 a8:∀(j:Fin m.aA) (k:Fin (m.X.k j)) (p:Fin m.ag)
  (u v:List (Fin m.ag)),aS.ag j=u++p::v→∀t s:I,
  (s:ℝ)*((aS.ag j).length:ℝ)=(v.length:ℝ)+(t:ℝ)→
  m.cd (face ⟨j,k⟩) (au.aC s 0)=m.bD aN.edge (m.aw.cq p k.val) t
 bF:∀j u v,u=0∨u=1∨v=1→
  m.cd (face j) (au.aC u v)=m.cd (face j) (au.aC 0 0)
def tg(m:ak.{u}):Prop:=Nonempty (al m)
namespace al
open ab.Topology.aU.SI
variable{m:ak.{u}}(P:al m)
def bS:dt P.aS.ag m.X.ax:=
 ⟨m.W.next,P.aS.ax,m.W.cu,m.W.gO,m.W.ib,P.order⟩
lemma oJ(j:Fin m.aA):P.aS.ag j≠[]:=by
 obtain⟨a,h⟩:=m.W.cu j
 exact List.ne_nil_of_mem ((P.aS.ax j a).mpr h)
lemma lL(k3:m.dJ)(v:Fin m.bg):m.f (m.c5 v)=P.aS.aj.pt.val:=by
 obtain⟨a,rfl⟩:=m.eR k3 v
 rw[←P.aN.cA,P.aN.df,P.cL]
 cases (m.X.aP (m.X.aI a)).2<;>simp
def hX(P:al m)(a:m.lJ)(t:I):aB.aV m.aN.carrier:=
 aB.ba (X:=m.aN.carrier) (P.aN.edge a.1) (if a.2 then t else unitInterval.symm t)
lemma jB(P:al m)(a:m.lJ)(t:I):
  (hX P a t).val=m.bD P.aN.edge a t:=by
 rcases a with⟨i,_|_⟩<;>rfl
lemma jC{α:Type*}(l:List α)(hl:l≠[])(x:ℝ)(hx:0≤x)
  (lM:x≤l.length):
  ∃(p:α) (u v:List α) (t:I),l=u++p::v∧x=(v.length:ℝ)+t:=by
 induction l with
 | nil=>exact(hl rfl).elim
 | cons p v ih=>
  by_cases h:(v.length:ℝ)≤x
  ·have h':x≤(v.length:ℝ)+1:=by
    simpa only[List.length_cons,Nat.cast_add,Nat.cast_one]using lM
   refine⟨p,[],v,⟨x-v.length,sub_nonneg.mpr h,?_⟩,rfl,?_⟩
   ·exact sub_le_iff_le_add'.mpr h'
   ·exact(add_sub_cancel _ _).symm
  ·have hv:v≠[]:=by
    rintro rfl
    exact h (by simpa using hx)
   obtain⟨q,u,w,t,he,ht⟩:=ih hv (le_of_not_ge h)
   exact⟨q,p::u,w,t,congrArg (List.cons p) he,ht⟩
end al
end aa.ak
namespace aa.ak
open Set Metric Topology ab.Topology dz.af.aK
open scoped unitInterval
open ab.Topology.aU.SI
variable{m:ak.{u}}
private lemma lN{X:Type*}[TopologicalSpace X][T2Space X]
  [CWComplex (univ:Set X)]{a b:aB.edge X}{x:X}
  (hc:x∈RelCWComplex.closedCell 1 a)(ho:x∈RelCWComplex.openCell 1 b):
  a=b:=by
 obtain⟨z,hz,rfl⟩:=hc
 rcases (mem_closedBall.mp hz).lt_or_eq with hi|hb
 ·by_contra hn
  exact(RelCWComplex.disjoint_openCell_of_ne (C:=(univ:Set X)) (by simp[hn]:
   (⟨1,a⟩:Σ n,RelCWComplex.cell (univ:Set X) n)≠⟨1,b⟩)).notMem_of_mem_left
   ⟨z,hi,rfl⟩ ho
 ·have ks:=RelCWComplex.cellFrontier_subset_skeletonLT 1 a ⟨z,hb,rfl⟩
  exact((RelCWComplex.disjoint_skeletonLT_openCell (j:=b) le_rfl).notMem_of_mem_left
   ks ho).elim
lemma ka(edge:Fin m.bd≃RelCWComplex.cell m.aN.carrier 1)
  (a:m.lJ)(t:I):
  m.bD edge a t∈RelCWComplex.closedCell (C:=(univ:Set m.aN.carrier)) 1 (edge a.1):=by
 rw[←aB.iz (X:=m.aN.carrier)]
 rcases a with⟨i,_|_⟩
 ·exact⟨unitInterval.symm t,rfl⟩
 ·exact⟨t,rfl⟩
lemma gm(T:cO m)
  (edge:Fin m.bd≃RelCWComplex.cell m.aN.carrier 1)
  (face:(Σ j:Fin m.aA,Fin (m.X.k j))≃RelCWComplex.cell m.aN.carrier 2)
  (a8:∀(j:Fin m.aA) (k:Fin (m.X.k j)) (p:Fin m.ag)
    (u v:List (Fin m.ag)),T.ag j=u++p::v→∀t s:I,
    (s:ℝ)*((T.ag j).length:ℝ)=(v.length:ℝ)+(t:ℝ)→
    m.cd (face ⟨j,k⟩) (au.aC s 0)=m.bD edge (m.aw.cq p k.val) t)
  (bF:∀j u v,u=0∨u=1∨v=1→
    m.cd (face j) (au.aC u v)=m.cd (face j) (au.aC 0 0)):
  letI:=m.aN.aF
  ∀(j:RelCWComplex.cell (univ:Set m.aN.carrier) 2) (e:Fin m.bd),
   ¬Disjoint (RelCWComplex.cellFrontier 2 j)
      (RelCWComplex.openCell (C:=(univ:Set m.aN.carrier)) 1 (edge e))→
   m.aw.oD e:=by
 intro j e h
 obtain⟨⟨i,k⟩,rfl⟩:=face.surjective j
 obtain⟨x,⟨w,hw,rfl⟩,ho⟩:=Set.not_disjoint_iff.mp h
 let z:aE 2:=⟨w,sphere_subset_closedBall hw⟩
 have hz: ‖z.val‖ =1:=by rwa[mem_sphere,dist_zero_right]at hw
 have u3:∃s:I,m.cd (face ⟨i,k⟩) z=m.cd (face ⟨i,k⟩) (au.aC s 0):=by
  rcases au.bk z hz with h0|hs
  ·exact⟨au.U z,by rw[←h0,au.bl]⟩
  ·exact⟨0,by rw[←au.bl z];exact bF _ _ _ hs⟩
 obtain⟨s,hs⟩:=u3
 have ne:T.ag i≠[]:=by
  obtain⟨p,hp⟩:=m.W.cu i
  exact List.ne_nil_of_mem ((T.ax i p).mpr hp)
 have hn:0≤((T.ag i).length:ℝ):=Nat.cast_nonneg _
 obtain⟨p,u,v,t,aO,time⟩:=al.jC _ ne _ (mul_nonneg s.property.1 hn)
  (mul_le_of_le_one_left hn s.property.2)
 have mw:=(T.ax i p).mp (by simp[aO])
 refine⟨p,k.val,by rw[mw];exact k.isLt,edge.injective ?_⟩
 change m.cd (face ⟨i,k⟩) z∈RelCWComplex.openCell
  (C:=(univ:Set m.aN.carrier)) 1 (edge e)at ho
 rw[hs,a8 i k p u v aO t s time]at ho
 exact lN (X:=m.aN.carrier)
  (m.ka edge (m.aw.cq p k.val) t) ho
end aa.ak
namespace aa.aT
open Set Metric Topology
open dz.af.aK
open scoped unitInterval
lemma jT (f:C(S,cV)):
  ∃u v:C(I,ℝ),(∀t,bf (u t)=f (first t))∧
   (∀t,bf (v t)=f (d8 t))∧u 0=v 0:=by
 obtain⟨x,hx⟩:=dL (f (first 0))
 have h:(f.comp first) 0=bf x:=hx.symm
 have k:(f.comp d8) 0=bf x:=(congrArg f nP.symm).trans hx.symm
 exact⟨a0.liftPath (f.comp first) x h,a0.liftPath (f.comp d8) x k,
  fun t=>congrFun (a0.liftPath_lifts _ x h) t,
  fun t=>congrFun (a0.liftPath_lifts _ x k) t,
  (a0.liftPath_zero _ x h).trans (a0.liftPath_zero _ x k).symm⟩
lemma ei(f:C(S,cV)):∃n:ℤ,∀u v:C(I,ℝ),
  (∀t,bf (u t)=f (first t))→(∀t,bf (v t)=f (d8 t))→
  u 0=v 0→(n:ℝ)=u 1-v 1:=by
 obtain⟨a,b,ha,hb,h0⟩:=jT f
 obtain⟨n,hn⟩:=lH ((ha 1).trans ((congrArg f si).trans (hb 1).symm))
 refine⟨n,fun u v hu hv hz=> ?_⟩
 have h1:=ix (u:=a) (v:=u) fun t=>(ha t).trans (hu t).symm
 have h2:=ix (u:=b) (v:=v) fun t=>(hb t).trans (hv t).symm
 linarith
def iB(f:C(S,cV)):ℤ:=(ei f).choose
lemma rt(f g:C(S,cV)):iB (f+g)=iB f+iB g:=by
 obtain⟨u,v,hu,hv,h0⟩:=jT f
 obtain⟨r,s,hr,hs,h1⟩:=jT g
 apply Int.cast_injective (α:=ℝ)
 rw[Int.cast_add]
 have h:(iB (f+g):ℝ)=(u+r) 1-(v+s) 1:=
  (ei (f+g)).choose_spec (u+r) (v+s)
    (fun t=>(AddCircle.coe_add 1 (u t) (r t)).trans (congrArg₂ (·+·) (hu t) (hr t)))
    (fun t=>(AddCircle.coe_add 1 (v t) (s t)).trans (congrArg₂ (·+·) (hv t) (hs t)))
    (congrArg₂ (·+·) h0 h1)
 have a:(iB f:ℝ)=u 1-v 1:=(ei f).choose_spec u v hu hv h0
 have b:(iB g:ℝ)=r 1-s 1:=(ei g).choose_spec r s hr hs h1
 rw[h,a,b,ContinuousMap.add_apply,ContinuousMap.add_apply]
 ring
def iA:C(S,cV)→+ℤ:=AddMonoidHom.mk' iB rt
lemma oK(f:C(S,cV))(hf:iA f=0):
  ∃g:C(S,ℝ),∀z,bf (g z)=f z:=by
 obtain⟨u,v,hu,hv,h0⟩:=jT f
 have h:(iA f:ℝ)=u 1-v 1:=(ei f).choose_spec u v hu hv h0
 rw[hf,Int.cast_zero]at h
 obtain⟨g,hg,xi⟩:=fu u v h0 (sub_eq_zero.mp h.symm)
 refine⟨g,fun z=> ?_⟩
 obtain⟨w,rfl⟩:=eg.surjective z
 rcases w with t | t
 ·exact(congrArg bf (hg t)).trans (hu t)
 ·exact(congrArg bf (xi t)).trans (hv t)
lemma b9(f:C(S,cV))(hf:iA f=0):
  ∃g:C(aE 2,cV),∀z:S,g (an.cn z)=f z:=by
 obtain⟨k,hk⟩:=oK f hf
 let l4:C(I×S,ℝ):=⟨fun z=>(z.1:ℝ)*k z.2,
  (continuous_subtype_val.comp continuous_fst).mul (k.continuous.comp continuous_snd)⟩
 let b:=ContinuousMap.const (aE 2) (0:ℝ)
 have hz:∀z,l4 (0,z)=b (ab.cR.av 2 z):=
  fun z=>by simp[l4,b]
 let e:=ab.cR.b9 b l4 hz
 let g:C(aE 2,cV):=⟨fun z=>bf (e (1,z)),
  a0.continuous.comp (e.continuous.comp (continuous_const.prodMk continuous_id))⟩
 refine⟨g,fun z=> ?_⟩
 have he:e (1,an.cn z)=k z:=
  (ab.cR.je b l4 hz 1 z).trans (by simp[l4])
 exact(congrArg bf he).trans (hk z)
end aa.aT
namespace aa.aB
open Set Metric Topology ab.Topology ab.cY
open dz.af.aQ
open scoped unitInterval
private lemma eU{X Y:Type*}[TopologicalSpace X][PreconnectedSpace X]
  [TopologicalSpace Y][DiscreteTopology Y](f:C(X,Y))(x y:X):f x=f y:=
 isPreconnected_univ.constant f.continuous.continuousOn (mem_univ x) (mem_univ y)
private lemma pH{Y:Type*}[TopologicalSpace Y][DiscreteTopology Y]
  (f:C(aT.S,Y))(z:aT.S):f (aT.first 0)=f z:=by
 obtain⟨w,rfl⟩:=aT.eg.surjective z
 rcases w with t|t
 ·exact eU (f.comp aT.first) 0 t
 ·rw[aT.nP]
  exact eU (f.comp aT.d8) 0 t
variable{X:Type*}[TopologicalSpace X][T2Space X][CWComplex (univ:Set X)][CWComplex.Finite (univ:Set X)][ConnectedSpace X]
omit [CWComplex.Finite (univ:Set X)]in
lemma n9(hd:b7 (univ:Set X)){Y:Type*}
  [TopologicalSpace Y][DiscreteTopology Y](l:C(aV X,Y))(x y:aV X):
  l x=l y:=by
 let a:=a4 2 hd
 let d:=fun j=>ContinuousMap.const (aE 2) (l (dv.attach a j (aT.first 0)))
 obtain⟨g,hl,_⟩:=dv.fu a l d (fun j z hz=>
  pH (l.comp (dv.attach a j)) ⟨z.val,by rw[mem_sphere,dist_zero_right];exact hz⟩)
 exact(hl x).symm.trans ((eU g x.val y.val).trans (hl y))
lemma fT (hd : b7 (univ : Set X)) (e : edge X) (v : aH X) :
  ∃f:edge X,∃b:Bool,bC f b 0=(point v).val:=by
 classical
 by_contra hn
 let:CompactSpace X:=isCompact_univ_iff.mp (bH univ)
 let:Finite (aH X):=RelCWComplex.FiniteType.finite_cell 0
 let V:=e6 (univ:Set X) 1
 let:Finite V:=Finite.of_injective (fun x:V=>(cM x).choose) (by
  intro x y he
  have wt:=(cM x).choose_spec.trans
   ((congrArg point he).trans (cM y).choose_spec.symm)
  exact Subtype.ext (congrArg (fun z:aV X=>z.val) wt))
 let p:V:=cH 0 v (dz.af.aK.ca 0)
 let l:C(V,ℕ):=⟨fun x=>if x=p then 1 else 0,continuous_of_discreteTopology⟩
 let d:=fun _:edge X=>ContinuousMap.const (aE 1) (0:ℕ)
 have eu (f : edge X) (y : bo 1) :
   d f ⟨y.val,sphere_subset_closedBall y.property⟩=l (bZ 1 f y):=by
  have ne:bZ 1 f y≠p:=by
   intro he
   let z:aE 1:=⟨y.val,sphere_subset_closedBall y.property⟩
   have hz:an.cT (fun _:Fin 1=>au.ao.time z)=z:=by
    apply au.ao.dW
    exact congrFun (an.bP (fun _:Fin 1=>au.ao.time z)) 0
   have ht:(ba f (au.ao.time z)).val=(point v).val:=
    (congrArg (fun w:aE 1=>(cH 1 f w).val) hz).trans
          (congrArg (fun w:V=>w.val) he)
   rcases au.ao.cD z y.property with h|h
   ·rw[h]at ht
    exact hn ⟨f,true,ht⟩
   ·rw[h]at ht
    exact hn ⟨f,false,(hV f true).trans ht⟩
  change 0=if bZ 1 f y=p then 1 else 0
  rw[if_neg ne]
 let z:=dz.af.aK.ca 1
 have hh:=n9 hd (f8 1 l d eu) (f7 1 p) (cH 1 e z)
 rw[d0,fO]at hh
 simp[l,d]at hh
end aa.aB
namespace aa.ak.al
open Set Metric Topology ab.Topology
open dz.af.aK
open scoped unitInterval
variable{m:ak.{u}}(P:al m)
private lemma oL(t:I)(ht:¬(t=0∨t=1))(b:Bool):
  ¬ ((if b then t else unitInterval.symm t) = 0 ∨
     (if b then t else unitInterval.symm t)=1):=by
 cases b with
 | true=>exact ht
 | false=>
  rintro(h|h)
  ·exact ht (.inr (unitInterval.symmHomeomorph.injective (h.trans unitInterval.symm_one.symm)))
  ·exact ht (.inl (unitInterval.symmHomeomorph.injective (h.trans unitInterval.symm_zero.symm)))
lemma sw(a:m.lJ):
  letI:=m.aN.aF
  letI:=au.ao.cw P.aS.aj
  MapsTo m.f (RelCWComplex.openCell (C:=(univ:Set m.aN.carrier)) 1 (P.aN.edge a.1))
   (RelCWComplex.openCell (C:=(univ:Set m.aS.carrier)) 1
     (ay.ao.Cell.edge (m.X.ai (m.X.aI a)))):=by
 let:=m.aN.aF
 let:=au.ao.cw P.aS.aj
 intro x hx
 have hr:=RelCWComplex.openCell_subset_closedCell (C:=(univ:Set m.aN.carrier))
  1 (P.aN.edge a.1) hx
 rw[←aB.gl (X:=m.aN.carrier) _ a.2]at hr
 obtain⟨t,rfl⟩:=hr
 have ht:¬(t=0∨t=1):=fun he=>
  (aB.fS (X:=m.aN.carrier) _ _ _).mpr he hx
 change m.f (m.bD P.aN.edge a t)∈_
 rw[P.aN.df,P.cL]
 let b:=(m.X.aP (m.X.aI a)).2
 obtain⟨z,hz⟩:=au.ao.jP (if b then t else unitInterval.symm t)
 have ho:z.val∈ball 0 1:=by
  rw[mem_ball]
  apply lt_of_le_of_ne (mem_closedBall.mp z.property)
  intro hs
  have uA:=au.ao.cD z (mem_sphere.mpr hs)
  rw[hz]at uA
  exact oL t ht b uA
 refine⟨z.val,ho,?_⟩
 let l:=m.X.ai (m.X.aI a)
 change au.ao.eE P.aS.aj (.edge l) z.val=_
 rw[au.ao.a2 _ _ _ z.property]
 exact congrArg (fun s=>(P.aS.aj.b.edge l s).val) hz
lemma sx(j:Σ j:Fin m.aA,Fin (m.X.k j)):
  letI:=m.aN.aF
  letI:=au.ao.cw P.aS.aj
  MapsTo m.f (RelCWComplex.openCell (C:=(univ:Set m.aN.carrier)) 2 (P.face j))
   (RelCWComplex.openCell (C:=(univ:Set m.aS.carrier)) 2
     (ay.ao.Cell.face j.1)):=by
 let:=m.aN.aF
 let:=au.ao.cw P.aS.aj
 rintro _ ⟨z,hz,rfl⟩
 refine⟨z,hz,?_⟩
 exact(au.ao.a2 P.aS.aj (.face j.1) z
  (ball_subset_closedBall hz)).trans (P.j9 j ⟨z,ball_subset_closedBall hz⟩).symm
variable(F:Finset (Fin m.aA))(L:Finset (Fin m.aq))(h:aR m.X F L)
include h in
private lemma lO{n:ℕ}(i:au.ao.Cell.{u} (Fin m.aA) (Fin m.aq) n)
  {x:m.aS.carrier}(hx:letI:=au.ao.cw P.aS.aj
   x∈RelCWComplex.openCell (C:=(univ:Set m.aS.carrier)) n i):
  x∈P.aS.aj.bR F L↔i∈au.bm.dX F L n:=by
 let:=au.ao.cw P.aS.aj
 let D:=P.aS.aj.b0 F L (P.aS.dD F L h)
 change x∈(D:Set m.aS.carrier)↔i∈D.I n
 constructor
 ·intro hm
  by_contra hn
  exact(D.disjoint_openCell_subcomplex_of_not_mem hn).notMem_of_mem_left hx hm
 ·intro hi
  exact D.openCell_subset_of_mem hi hx
include h in
lemma c7(a:m.lJ){x:m.aN.carrier}
  (hx:letI:=m.aN.aF
    x∈RelCWComplex.openCell (C:=(univ:Set m.aN.carrier)) 1 (P.aN.edge a.1)):
  m.f x∈P.aS.aj.bR F L↔m.X.ai (m.X.aI a)∈L:=by
 let:=m.aN.aF
 let:=au.ao.cw P.aS.aj
 exact P.lO F L h (.edge _) (P.sw a hx)
include h in
lemma c8(j:Σ j:Fin m.aA,Fin (m.X.k j)){x:m.aN.carrier}
  (hx:letI:=m.aN.aF
    x∈RelCWComplex.openCell (C:=(univ:Set m.aN.carrier)) 2 (P.face j)):
  m.f x∈P.aS.aj.bR F L↔j.1∈F:=by
 let:=m.aN.aF
 let:=au.ao.cw P.aS.aj
 exact P.lO F L h (.face _) (P.sx j hx)
include h in
lemma oa:
  letI:=m.aN.aF
  ∀n (i:RelCWComplex.cell (univ:Set m.aN.carrier) n) (x y:m.aN.carrier),
   x∈RelCWComplex.openCell n i→y∈RelCWComplex.openCell n i→
   m.f x∈P.aS.aj.bR F L→m.f y∈P.aS.aj.bR F L:=by
 let:=m.aN.aF
 intro n i x y hx hy he
 match n with
 | 0=>
  obtain⟨z,_,rfl⟩:=hx
  obtain⟨w,_,rfl⟩:=hy
  rwa[Subsingleton.elim w z]
 | 1=>
  obtain⟨e,rfl⟩:=P.aN.edge.surjective i
  exact(P.c7 F L h (e,true) hy).mpr
   ((P.c7 F L h (e,true) hx).mp he)
 | 2=>
  obtain⟨j,rfl⟩:=P.face.surjective i
  exact(P.c8 F L h j hy).mpr ((P.c8 F L h j hx).mp he)
 | k+3=>exact((m.aN.la (k+3) (by omega)).false i).elim
def preimage:letI:=m.aN.aF
  CWComplex.Subcomplex (Set.univ:Set m.aN.carrier):=by
 letI:=m.aN.aF
 let D:=m.f ⁻¹' P.aS.aj.bR F L
 let gK (n:ℕ):={i:RelCWComplex.cell (univ:Set m.aN.carrier) n |
  RelCWComplex.openCell n i⊆D}
 refine RelCWComplex.Subcomplex.mk D gK ((P.aS.closed F L h).preimage m.f.continuous) ?_
 rw[empty_union]
 apply Subset.antisymm
 ·exact iUnion_subset fun _=>iUnion_subset fun i=>i.property
 ·intro x hx
  obtain⟨⟨n,i⟩,hi⟩:=aU.jf x
  have ho:x∈RelCWComplex.openCell (C:=(univ:Set m.aN.carrier)) n i:=by
   rw[aU.gD]
   exact hi
  have ht:i∈gK n:=fun y hy=>P.oa F L h n i x y ho hy hx
  exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨⟨i,ht⟩,ho⟩⟩
include h in
lemma fl:
  LocallyPathConnectedSpace (m.f ⁻¹' P.aS.aj.bR F L:Set m.aN.carrier):=by
 let:=m.aN.aF
 exact m.n6 _ ⟨P.preimage F L h,rfl⟩
end aa.ak.al
namespace aa
open Set Metric Topology
abbrev br (X:Type u) [TopologicalSpace X] [CWComplex (univ:Set X)] (n:ℕ):=
 RelCWComplex.cell (univ:Set X) n
variable{X Y:Type u}[TopologicalSpace X][CWComplex (univ:Set X)][TopologicalSpace Y]
structure bL(q:C(X,Y))(K:ℕ→Type u)(a9:∀n,K n→br X n):Prop where
 finite:∀n,Finite (K n)
 la:∀n,2<n→IsEmpty (K n)
 a0:∀x:X,∃n,∃i:K n,∃y∈RelCWComplex.openCell n (a9 n i),q y=q x
 aL:∀n (i:K n) (x:X),x∈RelCWComplex.cellFrontier n (a9 n i)→
  ∃k,k<n∧∃j:K k,∃y∈RelCWComplex.openCell k (a9 k j),q y=q x
 inj:∀n (i:K n) k (j:K k) (x y:X),
  x∈RelCWComplex.openCell n (a9 n i)→y∈RelCWComplex.openCell k (a9 k j)→
  q x=q y→x=y
 wW:∀n,Function.Injective (a9 n)
 dL:Function.Surjective q
namespace bL
variable{q:C(X,Y)}{K:ℕ→Type u}{a9:∀n,K n→br X n}(h:bL q K a9)
include h in
lemma gO{n k:ℕ}(i:K n)(j:K k){x y:X}
  (hx:x∈RelCWComplex.openCell n (a9 n i))
  (hy:y∈RelCWComplex.openCell k (a9 k j))(he:q x=q y):
  (⟨n,i⟩:Σ n,K n)=⟨k,j⟩:=by
 have eq:=h.inj n i k j x y hx hy he
 have hh:(⟨n,a9 n i⟩:Σ t,br X t)=⟨k,a9 k j⟩:=by
  by_contra hn
  exact disjoint_left.mp (RelCWComplex.disjoint_openCell_of_ne hn) hx (eq.symm▸hy)
 obtain⟨rfl,hi⟩:=Sigma.mk.inj hh
 rw[h.wW n (eq_of_heq hi)]
include h in
lemma unique(n:ℕ)(i:K n){x y:Fin n→ℝ}
  (hx:x∈ball 0 1)(hy:y∈closedBall 0 1)
  (he:q (RelCWComplex.map n (a9 n i) x)=q (RelCWComplex.map n (a9 n i) y)):
  x=y:=by
 have ho:y∈ball 0 1:=by
  rw[mem_ball]
  apply lt_of_le_of_ne (mem_closedBall.mp hy)
  intro hb
  obtain⟨k,hk,j,z,hz,xj⟩:=h.aL n i _ ⟨y,hb,rfl⟩
  have hh:=h.gO i j ⟨x,hx,rfl⟩ hz (he.trans xj.symm)
  exact hk.ne (Sigma.mk.inj hh).1.symm
 exact(RelCWComplex.map n (a9 n i)).injOn (by rwa[RelCWComplex.source_eq])
  (by rwa[RelCWComplex.source_eq]) (h.inj n i n i _ _ ⟨x,hx,rfl⟩ ⟨y,ho,rfl⟩ he)
def ah(n:ℕ)(i:K n):PartialEquiv (Fin n→ℝ) Y:=
 Set.InjOn.toPartialEquiv (q∘RelCWComplex.map n (a9 n i)) (ball 0 1)
  (fun _ hx _ hy he=>h.unique n i hx (ball_subset_closedBall hy) he)
lemma hY(n:ℕ)(i:K n):
  ContinuousOn (h.ah n i) (closedBall 0 1):=
 q.continuous.comp_continuousOn (RelCWComplex.continuousOn n (a9 n i))
lemma eA[T2Space Y](n:ℕ)(i:K n):
  ContinuousOn (h.ah n i).symm (h.ah n i).target:=
 cG.nr (h.ah n i) rfl (h.hY n i) (h.unique n i)
lemma fD:
  (univ:Set (Σ n,K n)).PairwiseDisjoint (fun z=>h.ah z.1 z.2 '' ball 0 1):=by
 rintro⟨n,i⟩ _ ⟨k,j⟩ _ hn
 apply disjoint_left.mpr
 rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
 exact hn (h.gO i j ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ he.symm)
lemma frontier(n:ℕ)(i:K n):
  MapsTo (h.ah n i) (sphere 0 1)
   (⋃k,⋃(_:k<n),⋃j,h.ah k j '' closedBall 0 1):=by
 intro z hz
 obtain⟨k,hk,j,_,⟨w,hw,rfl⟩,he⟩:=h.aL n i _ ⟨z,hz,rfl⟩
 exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hk,mem_iUnion.mpr
  ⟨j,w,ball_subset_closedBall hw,he⟩⟩⟩
lemma ji:(⋃n,⋃i,h.ah n i '' closedBall 0 1)=univ:=by
 apply eq_univ_of_forall
 intro y
 obtain⟨x,rfl⟩:=h.dL y
 obtain⟨n,i,_,⟨w,hw,rfl⟩,he⟩:=h.a0 x
 exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨i,w,ball_subset_closedBall hw,he⟩⟩
include h in
lemma ds:∀ᶠ n in Filter.atTop,IsEmpty (K n):=
 Filter.eventually_atTop.mpr ⟨3,fun n hn=>h.la n hn⟩
variable[T2Space Y]
abbrev cw:CWComplex (univ:Set Y):=
 CWComplex.mkFinite _ K h.ah h.ds h.finite
  (fun _ _=>rfl) h.hY h.eA h.fD h.frontier h.ji
lemma hM:letI:=h.cw;CWComplex.Finite (univ:Set Y):=by
 let:=h.cw
 exact{eventually_isEmpty_cell:=h.ds,finite_cell:=h.finite}
lemma th:letI:=h.cw;ab.Topology.b7 (univ:Set Y):=
 h.la
end bL
end aa
namespace aa.bq
open Set Metric Topology ab.Topology
open scoped unitInterval
open aB RelCWComplex
variable{X Y:Type u}[TopologicalSpace X][T2Space X][CWComplex (univ:Set X)][TopologicalSpace Y]
def fG(q:C(X,Y)):Set Y:=Set.range fun v:aH X=>q (point v).val
def K(D:CWComplex.Subcomplex (univ:Set X))(q:C(X,Y)):ℕ→Type u
 | 0=>fG q
 | n+1=>{i:br X (n+1)//i∉D.I (n+1)}
variable(D:CWComplex.Subcomplex (univ:Set X))(q:C(X,Y))
def a9:∀n,K D q n→br X n
 | 0,v=>(show∃i:aH X,q (point i).val=(v:fG q).val from
   (v:fG q).property).choose
 | n+1,i=>(i:{j:br X (n+1)//j∉D.I (n+1)}).val
lemma lP(v:fG q):q (point (a9 D q 0 v)).val=v.val:=
 v.property.choose_spec
lemma qA(n:ℕ):Function.Injective (a9 D q n):=by
 match n with
 | 0=>
  intro i j h
  apply Subtype.ext
  exact(lP D q i).symm.trans
   ((congrArg (fun v=>q (point v).val) h).trans (lP D q j))
 | _+1=>exact fun _ _ he=>Subtype.ext he
private lemma jU{x:X}{v:aH X}(hx:x∈openCell 0 v):
  x=(point v).val:=by
 obtain⟨z,_,rfl⟩:=hx
 rw[Subsingleton.elim z 0]
 rfl
omit [T2Space X]in
private lemma o7{n:ℕ}{i:br X n}{x:X}(hx:x∈cellFrontier n i):
  ∃k<n,∃j:br X k,x∈openCell k j:=by
 obtain⟨_,hh⟩:=CWComplex.cellFrontier_subset_finite_openCell n i
 obtain⟨k,hk⟩:=mem_iUnion.mp (hh hx)
 obtain⟨lt,hk⟩:=mem_iUnion.mp hk
 obtain⟨j,hj⟩:=mem_iUnion.mp hk
 exact⟨k,lt,j,(mem_iUnion.mp hj).choose_spec⟩
omit [T2Space X]in
private lemma ob(x:X):∃n,∃i:br X n,x∈openCell n i:=by
 have hx:x∈⋃n,⋃i:br X n,openCell n i:=by
  rw[CWComplex.iUnion_openCell_eq_complex]
  exact mem_univ _
 simpa only[mem_iUnion]using hx
private lemma pI{n:ℕ}{i:br X n}{x:X}
  (hx:x∈openCell n i)(hd:x∈D):
  ∃v:aH X,JoinedIn (D:Set X) (point v).val x:=by
 induction n using Nat.strong_induction_on generalizing x with
 | h n ih=>
  cases n with
  | zero=>
   rw[jU hx]at hd⊢
   exact⟨i,JoinedIn.refl hd⟩
  | succ n=>
   have hi:i∈D.I (n+1):=by
    by_contra hn
    exact disjoint_left.mp (D.disjoint_openCell_subcomplex_of_not_mem hn) hx hd
   let z:=an.cT (fun _:Fin (n+1)=>(0:I))
   let y:=RelCWComplex.map (n+1) i z.val
   have hf:y∈cellFrontier (n+1) i:=
    ⟨z.val,an.dV ⟨0,.inl rfl⟩,rfl⟩
   have hy:=cellFrontier_subset_closedCell _ _ hf
   obtain⟨k,hk,j,hj⟩:=o7 hf
   obtain⟨v,hv⟩:=ih k hk hj (D.closedCell_subset_of_mem hi hy)
   have pc:IsPathConnected (closedCell (n+1) i):=
    (isPathConnected_closedBall zero_le_one).image' (RelCWComplex.continuousOn _ _)
   exact⟨v,hv.trans ((pc.joinedIn y hy x (openCell_subset_closedCell _ _ hx)).mono
    (D.closedCell_subset_of_mem hi))⟩
lemma kc{x:X}(hd:x∈D):
  ∃v:aH X,JoinedIn (D:Set X) (point v).val x:=by
 obtain⟨n,i,hi⟩:=ob x
 exact pI D hi hd
private lemma lQ
  (gZ:∀x y,JoinedIn (D:Set X) x y→q x=q y)
  {n:ℕ}{i:br X n}{x:X}(hx:x∈openCell n i):
  ∃k≤n,∃j:K D q k,∃y∈openCell k (a9 D q k j),q y=q x:=by
 have wX (v:aH X) (hv:q (point v).val=q x):
   ∃k≤n,∃j:K D q k,∃y∈openCell k (a9 D q k j),q y=q x:=by
  let j:fG q:=⟨_,Set.mem_range_self v⟩
  exact⟨0,Nat.zero_le n,j,_,map_zero_mem_openCell 0 _,(lP D q j).trans hv⟩
 by_cases hd:x∈D
 ·obtain⟨v,hv⟩:=kc D hd
  exact wX v (gZ _ _ hv)
 cases n with
 | zero=>exact wX i (congrArg q (jU hx).symm)
 | succ n=>
  have hi:i∉D.I (n+1):=
   fun h=>hd (D.closedCell_subset_of_mem h (openCell_subset_closedCell _ _ hx))
  exact⟨n+1,le_rfl,(⟨i,hi⟩:{j:br X (n+1)//j∉D.I (n+1)}),x,hx,rfl⟩
private lemma kt{n:ℕ}{i:K D q n}{x:X}
  (hx:x∈openCell n (a9 D q n i))(hd:x∈D):n=0:=by
 cases n with
 | zero=>rfl
 | succ n=>
  have hi:a9 D q (n+1) i∉D.I (n+1):=
   (i:{j:br X (n+1)//j∉D.I (n+1)}).property
  exact(disjoint_left.mp (D.disjoint_openCell_subcomplex_of_not_mem hi) hx hd).elim
variable[CWComplex.Finite (univ:Set X)]
lemma dX(hd:b7 (univ:Set X))
  (D:CWComplex.Subcomplex (univ:Set X))(q:C(X,Y))
  (ux:Function.Surjective q)(vV:∀x y,q x=q y→x=y∨x∈D∧y∈D)
  (gZ:∀x y,JoinedIn (D:Set X) x y→q x=q y):
  bL q (K D q) (a9 D q) where
 finite n:=by
  let:_root_.Finite (br X n):=FiniteType.finite_cell n
  exact _root_.Finite.of_injective _ (qA D q n)
 la n hn:=⟨fun i=>(hd n hn).false (a9 D q n i)⟩
 a0 x:=by
  obtain⟨n,i,hx⟩:=ob x
  obtain⟨k,_,hr⟩:=lQ D q gZ hx
  exact⟨k,hr⟩
 aL n i x hx:=by
  obtain⟨k,hk,j,hj⟩:=o7 hx
  obtain⟨l,hl,hr⟩:=lQ D q gZ hj
  exact⟨l,lt_of_le_of_lt hl hk,hr⟩
 inj n i k j x y hx hy he:=by
  rcases vV x y he with eq|⟨dx,dy⟩
  ·exact eq
  have hn:=kt D q hx dx
  have hk:=kt D q hy dy
  subst n k
  have hu:=jU hx
  have hv:=jU hy
  erw[hu,hv,lP,lP]at he
  obtain rfl:i=j:=Subtype.ext he
  exact hu.trans hv.symm
 wW:=qA D q
 dL:=ux
lemma ke(hd:b7 (univ:Set X))
  (D:CWComplex.Subcomplex (univ:Set X))(q:C(X,Y))
  (ux:Function.Surjective q)
  (vV:∀x y,q x=q y↔x=y∨JoinedIn (D:Set X) x y):
  bL q (K D q) (a9 D q):=
 dX hd D q ux
  (fun x y h=>((vV x y).mp h).imp_right fun p=>⟨p.source_mem,p.target_mem⟩)
  (fun x y p=>(vV x y).mpr (.inr p))
lemma ng(hd:b7 (univ:Set X))
  (D:CWComplex.Subcomplex (univ:Set X))(q:C(X,Y))(h:jS q D):
  bL q (K D q) (a9 D q):=
 dX hd D q h.1 (fun x y=>(h.2 x y).mp)
  (fun x y p=>(h.2 x y).mpr (.inr ⟨p.source_mem,p.target_mem⟩))
end aa.bq
namespace aa.bL
open Set Metric Topology ab.Topology
open scoped unitInterval
variable{X Y:Type u}[TopologicalSpace X][CWComplex (univ:Set X)][TopologicalSpace Y][T2Space Y]{q:C(X,Y)}{K:ℕ→Type u}{a9:∀n,K n→br X n}(h:bL q K a9)
def bI:aU.{u} where
 bT:=Y
 carrier:=univ
 cw:=h.cw
 la:=h.th
lemma mO:CWComplex.Finite h.bI.carrier:=h.hM
def eP:Y≃ₜ h.bI.carrier:=(Homeomorph.Set.univ Y).symm
def dj:C(X,h.bI.carrier):=
 ⟨h.eP∘q,h.eP.continuous.comp q.continuous⟩
lemma mP:Function.Surjective h.dj:=
 h.eP.surjective.comp h.dL
lemma du(A:aU.{u})(n:ℕ)(i:RelCWComplex.cell A.carrier n)
  (z:Fin n→ℝ)(hz:RelCWComplex.map n i z∈A.carrier):
  letI:=A.aF
  (RelCWComplex.map (C:=(univ:Set A.carrier)) n i z).val=RelCWComplex.map n i z:=by
 classical
 let:=A.aF
 change(if hv:RelCWComplex.map n i z∈A.carrier then
   (⟨RelCWComplex.map n i z,hv⟩:A.carrier)
  else⟨_,RelCWComplex.openCell_subset_complex n i (RelCWComplex.map_zero_mem_openCell n i)⟩).val
   =RelCWComplex.map n i z
 rw[dif_pos hz]
lemma d5(n:ℕ)(i:K n)(z:Fin n→ℝ):
  letI:=h.bI.aF
  RelCWComplex.map (C:=(univ:Set h.bI.carrier)) n i z=
   h.eP (q (RelCWComplex.map n (a9 n i) z)):=by
 let:=h.bI.aF
 apply Subtype.ext
 exact du h.bI n i z (mem_univ _)
lemma bC[T2Space X](i:K 1)(b:Bool)(t:I):
  letI:=h.bI.aF
  aB.bC (X:=h.bI.carrier) i b t=
   h.eP (q (aB.bC (a9 1 i) b t)):=by
 let:=h.bI.aF
 cases b with
 | false=>exact h.d5 1 i (an.cT (fun _:Fin 1=>unitInterval.symm t)).val
 | true=>exact h.d5 1 i (an.cT (fun _:Fin 1=>t)).val
end aa.bL
namespace aa.ak.al
open Set Topology ab.Topology
variable{m:ak.{u}}(P:al m)(F:Finset (Fin m.aA))(L:Finset (Fin m.aq))(h:aR m.X F L)
lemma d6(A:aU)(hf:CWComplex.Finite A.carrier):
  CompactSpace A.carrier:=
 isCompact_iff_compactSpace.mp (ab.cY.bH A.carrier)
def ej:=
 letI:=d6 m.aN m.sf
 letI:=P.fl F L h
 bu.source m.f (P.aS.closed F L h)
def dK:=
 letI:=d6 m.aS m.tf
 bu.target (P.aS.closed F L h)
lemma cv:
  letI:=m.aN.aF
  let D:=P.preimage F L h
  let p:=(P.ej F L h).bf
  bL p (bq.K D p) (bq.a9 D p):=by
 let:=m.aN.aF
 let:CWComplex.Finite (univ:Set m.aN.carrier):=bU _ m.sf
 let p:=P.ej F L h
 exact bq.ke (X:=m.aN.carrier) m.aN.la (P.preimage F L h) p.bf
  p.aG.surjective p.d9
lemma cx:
  letI:=au.ao.cw P.aS.aj
  let D:=P.aS.aj.b0 F L (P.aS.dD F L h)
  let q:=(P.dK F L h).bf
  bL q (bq.K D q) (bq.a9 D q):=by
 let:=au.ao.cw P.aS.aj
 let:CWComplex.Finite (univ:Set m.aS.carrier):=P.aS.aj.hM
 let q:=P.dK F L h
 exact bq.ng (X:=m.aS.carrier) (au.ao.hH (J:=Fin m.aA) (L:=Fin m.aq))
  (P.aS.aj.b0 F L (P.aS.dD F L h)) q.bf
  ⟨q.aG.surjective,q.d9⟩
def a3:aU.{u}:=
 letI:=m.aN.aF
 (P.cv F L h).bI
def bQ:aU.{u}:=
 letI:=au.ao.cw P.aS.aj
 (P.cx F L h).bI
def ch:C(m.aN.carrier,(P.a3 F L h).carrier):=
 letI:=m.aN.aF
 (P.cv F L h).dj
def bO:C(m.aS.carrier,(P.bQ F L h).carrier):=
 letI:=au.ao.cw P.aS.aj
 (P.cx F L h).dj
def cE:C((P.a3 F L h).carrier,(P.bQ F L h).carrier):=
 letI:=m.aN.aF
 letI:=au.ao.cw P.aS.aj
 letI:=d6 m.aN m.sf
 letI:=d6 m.aS m.tf
 letI:=P.fl F L h
 let e:=(P.cv F L h).eP
 let r:=(P.cx F L h).eP
 let g:=bu.mn m.f (P.aS.closed F L h)
 ⟨r∘g∘e.symm,r.continuous.comp (g.continuous.comp e.symm.continuous)⟩
lemma dQ:
  (P.bO F L h).comp m.f=
    (P.cE F L h).comp (P.ch F L h):=by
 let:=m.aN.aF
 let:=au.ao.cw P.aS.aj
 let:=d6 m.aN m.sf
 let:=d6 m.aS m.tf
 let:=P.fl F L h
 exact ContinuousMap.ext fun x=>congrArg (P.cx F L h).eP
  (DFunLike.congr_fun (bu.iV m.f (P.aS.closed F L h)) x)
lemma kg:Function.Surjective (P.cE F L h):=by
 let:=m.aN.aF
 let:=au.ao.cw P.aS.aj
 intro y
 obtain⟨x,rfl⟩:=((P.cx F L h).mP.comp m.dL) y
 exact⟨_,(DFunLike.congr_fun (P.dQ F L h) x).symm⟩
lemma k4:ConnectedSpace (P.a3 F L h).carrier:=by
 let:=m.aN.aF
 let:=au.ao.cw P.aS.aj
 let:=m.sc
 exact(P.cv F L h).mP.connectedSpace (P.ch F L h).continuous
def rP(n:ak.{u}):Prop:=
 ∃(e:(P.a3 F L h).carrier≃ₜ n.aN.carrier)
  (r:(P.bQ F L h).carrier≃ₜ n.aS.carrier),
     ∀x,r (P.cE F L h x)=n.f (e x)
lemma mx{n:ak.{u}}(w:P.rP F L h n):
  eS m n (P.aS.closed F L h):=by
 let:=m.aN.aF
 let:=au.ao.cw P.aS.aj
 obtain⟨e,r,nZ⟩:=w
 exact⟨P.fl F L h,(P.cv F L h).eP.trans e,
  (P.cx F L h).eP.trans r,fun x=>nZ ((P.cv F L h).eP x)⟩
end aa.ak.al
namespace aa.ak.al
open Set Topology ab.Topology
def jV{A B:Type*}(e:A≃B){p:A→Prop}{s:B→Prop}
  (h:∀a,s (e a)↔p a):{b:B//¬s b}≃{a:A//¬p a} where
 toFun b:=⟨e.symm b.val,fun hp=>b.property (by
  rw[←e.apply_symm_apply b.val]
  exact(h _).mpr hp)⟩
 invFun a:=⟨e a.val,fun hs=>a.property ((h _).mp hs)⟩
 left_inv b:=Subtype.ext (e.apply_symm_apply b.val)
 right_inv a:=Subtype.ext (e.symm_apply_apply a.val)
variable{m:ak.{u}}(P:al m)(F:Finset (Fin m.aA))(L:Finset (Fin m.aq))(h:aR m.X F L)
lemma oM(j:Σ j:Fin m.aA,Fin (m.X.k j)):
  letI:=m.aN.aF
  P.face j∈(P.preimage F L h).I 2↔j.1∈F:=by
 let:=m.aN.aF
 change RelCWComplex.openCell (C:=(univ:Set m.aN.carrier)) 2 (P.face j)⊆
  m.f ⁻¹' P.aS.aj.bR F L↔_
 have ho:=RelCWComplex.map_zero_mem_openCell (C:=(univ:Set m.aN.carrier)) 2 (P.face j)
 exact⟨fun hs=>(P.c8 F L h j ho).mp (hs ho),
  fun hj _ hx=>(P.c8 F L h j hx).mpr hj⟩
lemma ku(e:Fin m.bd):
  letI:=m.aN.aF
  P.aN.edge e∈(P.preimage F L h).I 1↔m.X.ai (m.X.aI (e,true))∈L:=by
 let:=m.aN.aF
 change RelCWComplex.openCell (C:=(univ:Set m.aN.carrier)) 1 (P.aN.edge e)⊆
  m.f ⁻¹' P.aS.aj.bR F L↔_
 have ho:=RelCWComplex.map_zero_mem_openCell (C:=(univ:Set m.aN.carrier)) 1 (P.aN.edge e)
 exact⟨fun hs=>(P.c7 F L h (e,true) ho).mp (hs ho),
  fun he _ hx=>(P.c7 F L h (e,true) hx).mpr he⟩
section u4
variable{Y:Type u}[TopologicalSpace Y](q:C(m.aN.carrier,Y))
def fH:
  letI:=m.aN.aF
  bq.K (P.preimage F L h) q 2≃
   {j:(Σ j:Fin m.aA,Fin (m.X.k j))//j.1∉F}:=by
 letI:=m.aN.aF
 exact jV P.face (s:=fun i=>i∈(P.preimage F L h).I 2)
  (p:=fun j=>j.1∈F) (P.oM F L h)
def fI:
  letI:=m.aN.aF
  bq.K (P.preimage F L h) q 1≃
   {e:Fin m.bd//m.X.ai (m.X.aI (e,true))∉L}:=by
 letI:=m.aN.aF
 exact jV P.aN.edge (s:=fun i=>i∈(P.preimage F L h).I 1)
  (p:=fun e=>m.X.ai (m.X.aI (e,true))∈L) (P.ku F L h)
@[simp] lemma sA (j : {j : (Σ j : Fin m.aA, Fin (m.X.k j)) // j.1 ∉ F}) :
  letI:=m.aN.aF
  bq.a9 (P.preimage F L h) q 2 ((P.fH F L h q).symm j)=
   P.face j.val:=rfl
@[simp] lemma sB
  (e:{e:Fin m.bd//m.X.ai (m.X.aI (e,true))∉L}):
  letI:=m.aN.aF
  bq.a9 (P.preimage F L h) q 1 ((P.fI F L h q).symm e)=
   P.aN.edge e.val:=rfl
end u4
section u5
open au.ao
variable{Z:Type u}[TopologicalSpace Z](r:C(m.aS.carrier,Z))
def fJ:
  letI:=au.ao.cw P.aS.aj
  bq.K (P.aS.aj.b0 F L (P.aS.dD F L h)) r 2≃
   {j:Fin m.aA//j∉F}:=
 jV (ay.ao.aA.{u} (V:=Unit) (E:=Fin m.aq) (J:=Fin m.aA))
  (s:=fun i=>i∈au.bm.dX F L 2)
  (p:=fun j=>j∈F) (fun _=>Iff.rfl)
def fK:
  letI:=au.ao.cw P.aS.aj
  bq.K (P.aS.aj.b0 F L (P.aS.dD F L h)) r 1≃
   {l:Fin m.aq//l∉L}:=
 jV (ay.ao.bd.{u} (V:=Unit) (E:=Fin m.aq) (J:=Fin m.aA))
  (s:=fun i=>i∈au.bm.dX F L 1)
  (p:=fun l=>l∈L) (fun _=>Iff.rfl)
@[simp] lemma sC (j : {j : Fin m.aA // j ∉ F}) :
  letI:=au.ao.cw P.aS.aj
  bq.a9 (P.aS.aj.b0 F L (P.aS.dD F L h)) r 2
   ((P.fJ F L h r).symm j)=ay.ao.Cell.face j.val:=rfl
@[simp] lemma sD (l : {l : Fin m.aq // l ∉ L}) :
  letI:=au.ao.cw P.aS.aj
  bq.a9 (P.aS.aj.b0 F L (P.aS.dD F L h)) r 1
   ((P.fK F L h r).symm l)=ay.ao.Cell.edge l.val:=rfl
abbrev jb:
  letI:=au.ao.cw P.aS.aj
  Unique (bq.K (P.aS.aj.b0 F L (P.aS.dD F L h)) r 0):=by
 letI:=au.ao.cw P.aS.aj
 change Unique (Set.range fun v:Cell.{u} (Fin m.aA) (Fin m.aq) 0=>
  r (aB.point (X:=m.aS.carrier) v).val)
 refine⟨⟨⟨_,Set.mem_range_self (ay.ao.Cell.point ())⟩⟩,?_⟩
 rintro⟨_,v,rfl⟩
 cases v
 rfl
end u5
end aa.ak.al
namespace aa.ak.al
open Set Metric Topology ab.Topology dz.af.aK
open scoped unitInterval
variable{m:ak.{u}}(P:al m)(F:Finset (Fin m.aA))(L:Finset (Fin m.aq))(h:aR m.X F L)
lemma ek:CWComplex.Finite (P.a3 F L h).carrier:=
 letI:=m.aN.aF
 (P.cv F L h).mO
lemma el:CWComplex.Finite (P.bQ F L h).carrier:=
 letI:=au.ao.cw P.aS.aj
 (P.cx F L h).mO
def c9:
  {j:(Σ j:Fin m.aA,Fin (m.X.k j))//j.1∉F}≃
   RelCWComplex.cell (P.a3 F L h).carrier 2:=
 (P.fH F L h (P.ej F L h).bf).symm
def gn:
  {e:Fin m.bd//m.X.ai (m.X.aI (e,true))∉L}≃
   RelCWComplex.cell (P.a3 F L h).carrier 1:=
 (P.fI F L h (P.ej F L h).bf).symm
def cP:
  {j:Fin m.aA//j∉F}≃RelCWComplex.cell (P.bQ F L h).carrier 2:=
 (P.fJ F L h (P.dK F L h).bf).symm
def gp:
  {l:Fin m.aq//l∉L}≃RelCWComplex.cell (P.bQ F L h).carrier 1:=
 (P.fK F L h (P.dK F L h).bf).symm
def ah(A:aU.{u})(j:RelCWComplex.cell A.carrier 2)(z:aE 2):A.carrier:=
 letI:=A.aF
 RelCWComplex.map (C:=(univ:Set A.carrier)) 2 j z.val
lemma fZ(j:Σ j:Fin m.aA,Fin (m.X.k j))(hj:j.1∉F)(z:aE 2):
  ah (P.a3 F L h) (P.c9 F L h ⟨j,hj⟩) z=
   P.ch F L h (m.cd (P.face j) z):=by
 let:=m.aN.aF
 exact(P.cv F L h).d5 2 (P.c9 F L h ⟨j,hj⟩) z.val
lemma lR(j:Fin m.aA)(hj:j∉F)(z:aE 2):
  ah (P.bQ F L h) (P.cP F L h ⟨j,hj⟩) z=
   P.bO F L h (P.aS.aw.ah j z):=by
 let:=au.ao.cw P.aS.aj
 refine((P.cx F L h).d5 2 (P.cP F L h ⟨j,hj⟩) z.val).trans ?_
 exact congrArg (P.bO F L h)
  (au.ao.a2 P.aS.aj (.face j) z.val z.property)
lemma oc(j:Σ j:Fin m.aA,Fin (m.X.k j))(hj:j.1∉F)(z:aE 2):
  P.cE F L h (ah (P.a3 F L h) (P.c9 F L h ⟨j,hj⟩) z)=
   ah (P.bQ F L h) (P.cP F L h ⟨j.1,hj⟩) z:=by
 rw[P.fZ,P.lR,←P.j9 j z]
 exact(DFunLike.congr_fun (P.dQ F L h) _).symm
lemma oN(a:m.lJ)(ha:m.X.ai (m.X.aI (a.1,true))∉L)(t:I):
  letI:=(P.a3 F L h).aF
  aB.bC (X:=(P.a3 F L h).carrier) (P.gn F L h ⟨a.1,ha⟩) a.2 t=
   P.ch F L h (m.bD P.aN.edge a t):=by
 let:=m.aN.aF
 exact(P.cv F L h).bC (P.gn F L h ⟨a.1,ha⟩) a.2 t
lemma qB(a:m.lJ)(ha:m.X.ai (m.X.aI a)∈L)(s t:I):
  P.ch F L h (m.bD P.aN.edge a s)=
   P.ch F L h (m.bD P.aN.edge a t):=by
 let:=m.aN.aF
 have he:m.X.ai (m.X.aI (a.1,true))∈L:=by
  rcases a with⟨e,b⟩
  cases b
  ·change m.X.ai (m.X.aI (e,!false))∈L
   rwa[m.aw.b4,m.X.kJ]
  ·exact ha
 have hc:=(P.preimage F L h).closedCell_subset_of_mem ((P.ku F L h a.1).mpr he)
 rw[←aB.gl (X:=m.aN.carrier) _ a.2]at hc
 have pc:IsPathConnected (RelCWComplex.closedCell
   (C:=(univ:Set m.aN.carrier)) 1 (P.aN.edge a.1)):=
  (isPathConnected_closedBall zero_le_one).image' (RelCWComplex.continuousOn _ _)
 rw[←aB.gl (X:=m.aN.carrier) _ a.2]at pc
 have ht:=pc.joinedIn
  _ (Set.mem_range_self s) _ (Set.mem_range_self t)
 exact congrArg (P.cv F L h).eP
  (((P.ej F L h).d9 _ _).mpr (.inr (ht.mono hc)))
lemma od(j:Σ j:Fin m.aA,Fin (m.X.k j))(hj:j.1∉F)
  (u v:I)(eu:u=0∨u=1∨v=1):
  ah (P.a3 F L h) (P.c9 F L h ⟨j,hj⟩) (au.aC u v)=
  ah (P.a3 F L h) (P.c9 F L h ⟨j,hj⟩) (au.aC 0 0):=by
 rw[P.fZ,P.fZ,P.bF j u v eu]
lemma iW(j:Fin m.aA)(hj:j∉F)(k:Fin (m.X.k j))
  (p:Fin m.ag)(u v:List (Fin m.ag))
  (aO:P.aS.ag j=u++p::v)(t s:I)
  (time:(s:ℝ)*((P.aS.ag j).length:ℝ)=(v.length:ℝ)+(t:ℝ)):
  ah (P.a3 F L h) (P.c9 F L h ⟨⟨j,k⟩,hj⟩) (au.aC s 0) =
   P.ch F L h (m.bD P.aN.edge (m.aw.cq p k.val)
      (if m.X.ai (m.W.aD p)∈L then 0 else t)):=by
 rw[P.fZ,P.a8 j k p u v aO t s time]
 split
 ·rename_i mem
  apply P.qB F L h
  have mw:=(P.aS.ax j p).mp (by simp[aO])
  rwa[m.aw.de p k.val (by rw[mw];exact k.isLt)]
 ·rfl
end aa.ak.al
namespace aa.ak.al
open Set Metric Topology ab.Topology dz.af.aK
open scoped unitInterval
variable{m:ak.{u}}(P:al m)(F:Finset (Fin m.aA))(L:Finset (Fin m.aq))(h:aR m.X F L)
def b5(m:ak)(L:Finset (Fin m.aq))(p:Fin m.ag):Bool:=
 decide (m.X.ai (m.W.aD p)∉L)
lemma qC (j:Fin m.aA):
  bc.bX m.X L (P.aS.cW.bs j)=
   ((P.aS.ag j).filter (b5 m L)).map m.W.aD:=by
 change bc.bX m.X L ((P.aS.ag j).map m.W.aD)=_
 rw[bc.bX,List.filter_map]
 rfl
lemma mQ(j:Fin m.aA)
  (cF:bc.bX m.X L (P.aS.cW.bs j)≠[]):
  (P.aS.ag j).filter (b5 m L)≠[]:=by
 intro eq
 apply cF
 rw[P.qC,eq,List.map_nil]
lemma fc(A:aU.{u})(j:RelCWComplex.cell A.carrier 2):
  Continuous (ah A j):=by
 let:=A.aF
 exact continuousOn_iff_continuous_domRestrict.mp
  (RelCWComplex.continuousOn (C:=(univ:Set A.carrier)) 2 j)
def iD(j:Fin m.aA)(hj:j∉F)(k:Fin (m.X.k j)):
  C(aE 2,(P.a3 F L h).carrier):=
 ⟨_,fc (P.a3 F L h) (P.c9 F L h ⟨⟨j,k⟩,hj⟩)⟩
lemma nh(j:Fin m.aA)(hj:j∉F)(k:Fin (m.X.k j))
  (p:Fin m.ag)(u v:List (Fin m.ag))
  (aO:P.aS.ag j=u++p::v)(wC:b5 m L p=false)
  (s t:I)(s0:(v.length:ℝ)≤(s:ℝ)*(P.aS.ag j).length)
  (s1:(s:ℝ)*(P.aS.ag j).length≤(v.length:ℝ)+1)
  (t0:(v.length:ℝ)≤(t:ℝ)*(P.aS.ag j).length)
  (t1:(t:ℝ)*(P.aS.ag j).length≤(v.length:ℝ)+1):
  P.iD F L h j hj k (au.aC s 0)=P.iD F L h j hj k (au.aC t 0):=by
 have ti (x:I) (x0:(v.length:ℝ)≤(x:ℝ)*(P.aS.ag j).length)
   (x1:(x:ℝ)*(P.aS.ag j).length≤(v.length:ℝ)+1):
   P.iD F L h j hj k (au.aC x 0)=
    P.ch F L h (m.bD P.aN.edge (m.aw.cq p k.val) 0):=by
  let a:I:=⟨(x:ℝ)*(P.aS.ag j).length-v.length,
   sub_nonneg.mpr x0,sub_le_iff_le_add'.mpr x1⟩
  have mem:m.X.ai (m.W.aD p)∈L:=by simpa[b5]using wC
  have eq:=P.iW F L h j hj k p u v aO a x (add_sub_cancel _ _).symm
  rw[if_pos mem]at eq
  exact eq
 exact(ti s s0 s1).trans (ti t t0 t1).symm
lemma mR{α:Type*}(l u:List α)(p:α)(v:List α)(aO:l=u++p::v)
  (t:I):∃s:I,(s:ℝ)*(l.length:ℝ)=(v.length:ℝ)+(t:ℝ):=by
 have le:v.length+1≤l.length:=by simp[aO]
 have lt:0<(l.length:ℝ):=by exact_mod_cast(show 0<l.length by omega)
 have bound:(v.length:ℝ)+1≤(l.length:ℝ):=by exact_mod_cast le
 exact⟨⟨(v.length+(t:ℝ))/l.length,div_nonneg (add_nonneg (Nat.cast_nonneg _)
  t.property.1) lt.le,(div_le_one lt).mpr ((add_le_add_right t.property.2 _).trans bound)⟩,
  div_mul_cancel₀ _ lt.ne'⟩
end aa.ak.al
namespace aa
open Set Topology ab.Topology
open scoped unitInterval
open ab.Topology.aU.SI
structure cQ(A:aU.{u})(V E:Type)where
 dO:V≃RelCWComplex.cell A.carrier 0
 edge:E≃RelCWComplex.cell A.carrier 1
namespace cQ
variable{A:aU.{u}}{V E:Type}(G:cQ A V E)
def point(v:V):A.carrier:=(aB.point (X:=A.carrier) (G.dO v)).val
def bD(a:E×Bool):C(I,A.carrier):=
 aB.bC (X:=A.carrier) (G.edge a.1) a.2
def aH(a:E×Bool):V:=
 G.dO.symm (if a.2 then aB.left (X:=A.carrier) (G.edge a.1)
  else aB.right (X:=A.carrier) (G.edge a.1))
lemma cA(a:E×Bool):G.bD a 0=G.point (G.aH a):=by
 rcases a with⟨e,b⟩
 unfold bD point aH
 rw[G.dO.apply_symm_apply]
 cases b<;>simp
 ·exact aB.lF (X:=A.carrier) (G.edge e)
 ·exact aB.hQ (X:=A.carrier) (G.edge e)
lemma bY(a:E×Bool):G.bD a 1=G.point (G.aH (cN a)):=
 (aB.hV (X:=A.carrier) (G.edge a.1) a.2).symm.trans (G.cA (cN a))
lemma cX:Function.Injective G.point:=by
 intro v w he
 apply G.dO.injective
 have mem (i:V):G.point i∈RelCWComplex.openCell (C:=(univ:Set A.carrier)) 0 (G.dO i):=
  RelCWComplex.map_zero_mem_openCell (C:=(univ:Set A.carrier)) 0 (G.dO i)
 have eq:=RelCWComplex.eq_of_not_disjoint_openCell
  (C:=(univ:Set A.carrier)) (Set.not_disjoint_iff.mpr
    ⟨G.point v,mem v,Set.mem_of_eq_of_mem he (mem w)⟩)
 exact eq_of_heq (Sigma.mk.inj eq).2
lemma dL(hf:CWComplex.Finite A.carrier)(hc:ConnectedSpace A.carrier)(e:E):
  Function.Surjective G.aH:=by
 let:CWComplex.Finite (univ:Set A.carrier):=ak.bU A hf
 intro v
 obtain⟨i,b,he⟩:=aB.fT (X:=A.carrier) A.la (G.edge e) (G.dO v)
 obtain⟨a,rfl⟩:=G.edge.surjective i
 exact⟨(a,b),G.cX ((G.cA (a,b)).symm.trans he)⟩
end cQ
end aa
namespace aa
open Topology ab.Topology ab.bK
open scoped unitInterval
structure lS(A:aU.{u})(V E D B J R:Type)where
 aV:cQ A V E
 jd:D≃B×Bool
 aI:E×Bool→D
 aD:R→D
 ax:R→J
 k:J→ℕ
 bY:R→ℕ→E×Bool
 aO:J→List R
 bS:dt aO ax
 b4:∀e b,aI (e,!b)=jd.symm ((jd (aI (e,b))).1,!(jd (aI (e,b))).2)
 df:∀p t,t<k (ax p)→aI (bY p t)=aD p
 ba:∀j,Fin (k j)→I→A.carrier
 closed:∀j i,ba j i 1=ba j i 0
 fm:∀j (i:Fin (k j)) p u v,aO j=u++p::v→∀t s:I,
  (s:ℝ)*((aO j).length:ℝ)=(v.length:ℝ)+(t:ℝ)→
  ba j i s=aV.bD (bY p i.val) t
namespace lS
variable{A:aU.{u}}{V E D B J R:Type}(M:lS A V E D B J R)
lemma u6(p:R)(n:ℕ)(hn:n<M.k (M.ax p)):
  M.aV.aH (cN (M.bY p n))=
   M.aV.aH (M.bY (M.bS.next p) n):=by
 let j:=M.ax p
 let i:Fin (M.k j):=⟨n,hn⟩
 apply M.aV.cX
 rw[←M.aV.bY,←M.aV.cA]
 have tj (u v:List R) (left:M.aO j=p::u)
   (right:M.aO j=v++[M.bS.next p]):
   M.aV.bD (M.bY p n) 1=M.aV.bD (M.bY (M.bS.next p) n) 0:=
  (M.fm j i p [] u left 1 1 (by simp[left])).symm.trans
    ((M.closed j i).trans (M.fm j i _ v [] right 0 0 (by simp)))
 rcases M.bS.qb j p rfl with⟨x,y,w⟩|⟨x,w⟩|⟨w,eq⟩
 ·have eq:M.aO j=(x++[M.bS.next p])++p::y:=by
   rw[w,List.append_assoc];rfl
  obtain⟨s,hs⟩:=ak.al.mR _ _ _ _ eq 1
  have wj:(s:ℝ)*((M.aO j).length:ℝ)=((p::y).length:ℝ)+((0:I):ℝ):=by
   simpa using hs
  exact(M.fm j i p _ _ eq 1 s hs).symm.trans (M.fm j i _ x (p::y) w 0 s wj)
 ·exact tj (x++[M.bS.next p]) (p::x) w w
 ·exact tj [] [] w (by rw[w,eq];rfl)
def oV(d:D):D:=M.jd.symm ((M.jd d).1,!(M.jd d).2)
lemma diff(d:D):M.oV d≠d:=by
 intro he
 have eq:=congrArg (fun x=>(M.jd x).2) he
 simp[oV]at eq
def oe:Equiv.Perm R:=Equiv.ofBijective _ M.bS.sv
open scoped Classical in
def eV[Fintype R]:bt D B V E J R where
 aP:=M.jd
 aH:=M.aV.aH
 aI:=M.aI
 k:=M.k
 tL b:=Finset.univ.filter fun p=>(M.jd (M.aD p)).1=b
 ax:=M.ax
 qh d p:=if d=M.aD p then M.oV (M.aD (M.oe.symm p))
  else M.aD (M.bS.next p)
 oU d p:=(Finset.range (M.k (M.ax p))).image fun t=>
  if d=M.aD p then M.bY p t else cN (M.bY p t)
variable[Fintype R]
def bs:M.eV.eC where
 aD:=M.aD
 next:=M.bS.next
 eN a p:=by
  classical
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
 cu:=M.bS.cu
 gO:=M.bS.gO
 ib:=M.bS.ib
 wb p:=by
  classical
  change(if M.oV (M.aD p)=M.aD p then _ else _)=_
  rw[if_neg (M.diff _)]
lemma qx(p:R):M.eV.qh (M.bs.aD (M.bs.next p)) (M.bs.next p)=
  M.eV.oV (M.bs.aD p):=by
 classical
 have he:M.oe.symm (M.bS.next p)=p:=M.oe.symm_apply_apply p
 simp only[eV,bs,ite_true,he]
 rfl
def aw:o5 M.eV M.bs where
 cq:=M.bY
 b4:=M.b4
 de:=M.df
 qv:=M.u6
 jy p e:=by
  classical
  simp only[eV,bs,ite_true,Finset.mem_image,Finset.mem_range]
 mj p e:=by
  classical
  have ne:M.jd.symm ((M.jd (M.aD p)).1,!(M.jd (M.aD p)).2)≠M.aD p:=M.diff _
  simp only[eV,bs,bt.oV,bt.ai,if_neg ne,Finset.mem_image,Finset.mem_range]
end lS
end aa
namespace aa
section
structure cp{J R P:Type}(cy:R→P)(mw:R→J)(kh:J→List P)where
 aO:J→List R
 map:∀j,(aO j).map cy=kh j
 iX:∀j,(aO j).Nodup
 bS:dt aO mw
namespace cp
variable{J R P:Type}(cy:R→P)(mw:R→J)(kh:J→List P)
lemma mS(inj:Function.Injective cy)
  (mem:∀j p,p∈kh j↔∃r,cy r=p∧mw r=j)
  (nd:∀j,(kh j).Nodup)(ne:∀j,kh j≠[]):
  Nonempty (cp cy mw kh):=by
 have xk (j:J) (p:{p//p∈kh j}):∃r,cy r=p.val∧mw r=j:=
  (mem _ _).mp p.property
 choose vI wD using xk
 let w (j:J):=(kh j).attach.map (vI j)
 have eq (j:J):(w j).map cy=kh j:=by
  unfold w
  rw[List.map_map,show cy∘vI j=Subtype.val from funext fun p=>(wD j p).1]
  simp
 have hw (j:J) (p:R):p∈w j↔mw p=j:=by
  have ih:cy p∈kh j↔p∈w j:=by
   conv=>lhs;rw[←eq j]
   exact List.mem_map_of_injective inj
  rw[←ih,mem]
  exact⟨fun⟨r,hr,hj⟩=>inj hr▸hj,fun hj=>⟨p,rfl,hj⟩⟩
 have iX (j:J):(w j).Nodup:=
  List.Nodup.of_map cy ((eq j).symm▸nd j)
 have cu (j:J):w j≠[]:=by
  intro he
  exact ne j ((eq j).symm.trans (by rw[he];rfl))
 exact⟨⟨w,eq,iX,dt.uE w mw hw iX cu⟩⟩
end cp
structure h3{D B D' B':Type}(d:D≃B×Bool)(d':D'≃B'×Bool)
  (fL:B'→B)where
 inj:Function.Injective fL
namespace h3
variable{D B D' B':Type}{d:D≃B×Bool}{d':D'≃B'×Bool}{fL:B'→B}(a:h3 d d' fL)
def og(_:h3 d d' fL)(i:D'):D:=
 d.symm (fL (d' i).1,(d' i).2)
lemma injective:Function.Injective a.og:=by
 intro i j he
 have eq:=d.symm.injective he
 exact d'.injective (Prod.ext (a.inj (congrArg Prod.fst eq)) (Prod.mk.inj eq).2)
lemma dL(i:D)(mem:∃b,fL b=(d i).1):∃j,a.og j=i:=by
 obtain⟨b,hb⟩:=mem
 exact⟨d'.symm (b,(d i).2),by simp[og,hb]⟩
lemma nr(i:D'):
  a.og (d'.symm ((d' i).1,!(d' i).2))=
   d.symm ((d (a.og i)).1,!(d (a.og i)).2):=by
 simp[og]
end h3
end
end aa
namespace aa.ak
open Topology ab.Topology ab.bK
open scoped unitInterval
structure lT (m:ak.{u})(A:aU.{u})(V E D B J R:Type)where
 aV:cQ A V E
 jd:D≃B×Bool
 ai:B→Fin m.aq
 edge:E→Fin m.bd
 aW:R→Fin m.ag
 ax:R→J
 k:J→ℕ
 cy:∀j,0<k j
 my:∀j,Fin (k j)→ℕ
 kh:J→List (Fin m.ag)
 da:cp aW ax kh
 inj:Function.Injective ai
 u3:∀a:E×Bool,∃b,ai b=m.X.ai (m.X.aI (edge a.1,a.2))
 bound:∀p (t:Fin (k (ax p))),my (ax p) t< m.X.k (m.X.ax (aW p))
 lift:∀p (t:Fin (k (ax p))),∃e,
  edge e=(m.aw.cq (aW p) (my (ax p) t)).1
 ba:∀j,Fin (k j)→I→A.carrier
 closed:∀j i,ba j i 1=ba j i 0
 fm:∀j (i:Fin (k j)) p u v,kh j=u++p::v→∀t s:I,
  (s:ℝ)*((kh j).length:ℝ)=(v.length:ℝ)+(t:ℝ)→
  ∀a:E×Bool,(edge a.1,a.2)=m.aw.cq p (my j i)→
  ba j i s=aV.bD a t
namespace lT
variable{m:ak.{u}}{A:aU.{u}}{V E D B J R:Type}(T:lT m A V E D B J R)
lemma fM:h3 m.X.aP T.jd T.ai:=⟨T.inj⟩
def eB(a:E×Bool):m.lJ:=(T.edge a.1,a.2)
def aI(a:E×Bool):D:=(T.fM.dL (m.X.aI (T.eB a)) (T.u3 a)).choose
lemma de(a:E×Bool):m.X.aI (T.eB a)=T.fM.og (T.aI a):=
 (T.fM.dL (m.X.aI (T.eB a)) (T.u3 a)).choose_spec.symm
def u7(p:R)(t:Fin (T.k (T.ax p))):E×Bool:=
 ((T.lift p t).choose,(m.aw.cq (T.aW p) (T.my (T.ax p) t)).2)
def bY(p:R)(t:ℕ):E×Bool:=
 T.u7 p (if ht:t<T.k (T.ax p)then⟨t,ht⟩else⟨0,T.cy _⟩)
lemma iE(p:R)(t:ℕ)(ht:t<T.k (T.ax p)):
  T.eB (T.bY p t)=m.aw.cq (T.aW p) (T.my (T.ax p) ⟨t,ht⟩):=by
 unfold bY
 rw[dif_pos ht]
 exact Prod.ext (T.lift p ⟨t,ht⟩).choose_spec rfl
lemma sE(p:R)(j:J)(i:Fin (T.k j))(mw:T.ax p=j):
  T.eB (T.bY p i.val)=m.aw.cq (T.aW p) (T.my j i):=by
 subst j
 exact T.iE p i.val i.isLt
def aD(p:R):D:=T.aI (T.bY p 0)
lemma tk(p:R)(t:ℕ)(ht:t<T.k (T.ax p)):
  T.fM.og (T.aI (T.bY p t))=m.W.aD (T.aW p):=by
 rw[←T.de,T.iE p t ht,m.aw.de _ _ (T.bound p ⟨t,ht⟩)]
lemma cA(p:R):T.fM.og (T.aD p)=m.W.aD (T.aW p):=
 T.tk p 0 (T.cy _)
lemma aq(p:R):T.ai (T.jd (T.aD p)).1=
  m.X.ai (m.W.aD (T.aW p)):=by
 rw[←T.cA]
 simp only[h3.og,bt.ai,Equiv.apply_symm_apply]
def i8:lS A V E D B J R where
 aV:=T.aV
 jd:=T.jd
 aI:=T.aI
 ax:=T.ax
 k:=T.k
 aD:=T.aD
 bY:=T.bY
 aO:=T.da.aO
 bS:=T.da.bS
 b4 e b:=by
  apply T.fM.injective
  rw[T.fM.nr,←T.de,←T.de]
  exact m.aw.b4 _ _
 df p t ht:=T.fM.injective ((T.tk p t ht).trans (T.cA p).symm)
 ba:=T.ba
 closed:=T.closed
 fm j i p u v w t s time:=by
  have kh:T.kh j=u.map T.aW++T.aW p::v.map T.aW:=by
   rw[←T.da.map,w,List.map_append,List.map_cons]
  have mw:=(T.da.bS.mem j p).mp (by simp[w])
  refine T.fm j i _ _ _ kh t s ?_ _ (T.sE p j i mw)
  rw[←T.da.map,List.length_map,List.length_map]
  exact time
end lT
end aa.ak
namespace aa.ak.al
open Set Metric Topology ab.Topology dz.af.aK
open scoped unitInterval
open ab.Topology.aU.SI
variable(A:aU.{u})(j:RelCWComplex.cell A.carrier 2)(d:C(aE 2,A.carrier))(g:C(I,I))(hm:Monotone g)(h0:g 0=0)(h1:g 1=1)(ki:∀z,d (dg.ga g z)=ah A j z)
private lemma pJ{z w:aE 2}(hz: ‖z.val‖ <1)
  (he:ah A j z=ah A j w):z=w:=by
 have zo:z.val∈ball 0 1:=by rwa[mem_ball,dist_zero_right]
 have wo:w.val∈ball 0 1:=by
  rw[mem_ball]
  apply lt_of_le_of_ne (mem_closedBall.mp w.property)
  intro hb
  have ks:=RelCWComplex.cellFrontier_subset_skeletonLT
   (C:=(univ:Set A.carrier)) 2 j ⟨w.val,hb,rfl⟩
  exact(RelCWComplex.disjoint_skeletonLT_openCell (C:=(univ:Set A.carrier))
   (j:=j) le_rfl).notMem_of_mem_left ks ⟨z.val,zo,he⟩
 apply Subtype.ext
 exact(RelCWComplex.map (C:=(univ:Set A.carrier)) 2 j).injOn
  (by rwa[RelCWComplex.source_eq]) (by rwa[RelCWComplex.source_eq]) he
include h0 h1 ki in
private lemma mT (S:Set (aE 2))
  (qD:∀z,dg.ga g z∈S↔z∈S):
  d '' S=ah A j '' S:=by
 apply Subset.antisymm
 ·rintro _ ⟨w,hw,rfl⟩
  obtain⟨z,rfl⟩:=dg.surjective g h0 h1 w
  exact⟨z,(qD z).mp hw,(ki z).symm⟩
 ·rintro _ ⟨z,hz,rfl⟩
  exact⟨_,(qD z).mpr hz,ki z⟩
include hm h0 h1 ki
lemma mz:
  d '' {z:aE 2 | ‖z.val‖ <1}=ah A j '' {z:aE 2 | ‖z.val‖ <1}:=
 mT A j d g h0 h1 ki _ (dg.lC g hm h0 h1)
lemma jD:
  d '' {z:aE 2 | ‖z.val‖ =1}=ah A j '' {z:aE 2 | ‖z.val‖ =1}:=
 mT A j d g h0 h1 ki _ (dg.lB g hm h0 h1)
lemma ru:
  d '' {z:aE 2 | ‖z.val‖ <1}=
   RelCWComplex.openCell (C:=(univ:Set A.carrier)) 2 j:=by
 rw[mz A j d g hm h0 h1 ki]
 apply Subset.antisymm
 ·rintro _ ⟨z,hz,rfl⟩
  exact⟨z.val,by rw[mem_ball,dist_zero_right];exact hz,rfl⟩
 ·rintro _ ⟨z,hz,rfl⟩
  exact⟨⟨z,ball_subset_closedBall hz⟩,by rwa[mem_ball,dist_zero_right]at hz,rfl⟩
lemma oh:
  d '' {z:aE 2 | ‖z.val‖ =1}=
   RelCWComplex.cellFrontier (C:=(univ:Set A.carrier)) 2 j:=by
 rw[jD A j d g hm h0 h1 ki]
 apply Subset.antisymm
 ·rintro _ ⟨z,hz,rfl⟩
  exact⟨z.val,by rw[mem_sphere,dist_zero_right];exact hz,rfl⟩
 ·rintro _ ⟨z,hz,rfl⟩
  exact⟨⟨z,sphere_subset_closedBall hz⟩,by rwa[mem_sphere,dist_zero_right]at hz,rfl⟩
lemma pK{z w:aE 2}(hz: ‖z.val‖ <1)(he:d z=d w):z=w:=by
 obtain⟨s,rfl⟩:=dg.surjective g h0 h1 z
 obtain⟨t,rfl⟩:=dg.surjective g h0 h1 w
 rw[ki,ki]at he
 exact congrArg (dg.ga g) (pJ A j ((dg.lC g hm h0 h1 s).mp hz) he)
end aa.ak.al
namespace aa
open scoped unitInterval
variable{α:Type*}
namespace o8
variable(a9:α→Bool)
private def cB:List α→ℝ→ℝ
 | [],_=>0
 | p::v,x=>cB v x+
   if a9 p then max 0 (min 1 (x-(v.length:ℝ)))else 0
private lemma k5(l:List α):Continuous (cB a9 l):=by
 induction l with
 | nil=>exact continuous_const
 | cons p v ih=>
  change Continuous (fun x=>cB a9 (p::v) x)
  simp only[cB]
  cases h:a9 p
  ·simpa only[Bool.false_eq_true,ite_false,add_zero]using ih
  ·simp only[ite_true]
   exact ih.add (continuous_const.max (continuous_const.min
    (continuous_id.sub continuous_const)))
private lemma mA(l:List α):Monotone (cB a9 l):=by
 induction l with
 | nil=>exact monotone_const
 | cons p v ih=>
  intro x y h
  rw[cB,cB]
  apply add_le_add (ih h)
  split
  ·exact max_le_max le_rfl (min_le_min le_rfl (sub_le_sub h le_rfl))
  ·exact le_rfl
private lemma iD(p:α)(v:List α){x:ℝ}(hx:x≤v.length):
  cB a9 (p::v) x=cB a9 v x:=by
 have h:min 1 (x-(v.length:ℝ))≤0:=(min_le_right _ _).trans (sub_nonpos.mpr hx)
 simp[cB,max_eq_left h]
private lemma zero(l:List α):cB a9 l 0=0:=by
 induction l with
 | nil=>rfl
 | cons p v ih=>exact(iD a9 p v (Nat.cast_nonneg _)).trans ih
private lemma t9(l:List α)(x:ℝ)(hx:(l.length:ℝ)≤x):
  cB a9 l x=((l.filter a9).length:ℝ):=by
 induction l with
 | nil=>simp[cB]
 | cons p v ih=>
  rw[List.length_cons,Nat.cast_add,Nat.cast_one]at hx
  have hv:(v.length:ℝ)≤x:=(le_add_of_nonneg_right zero_le_one).trans hx
  have hs:1≤x-(v.length:ℝ):=le_sub_iff_add_le'.mpr hx
  rw[cB,ih hv,min_eq_left hs,max_eq_right zero_le_one]
  cases h:a9 p<;>simp[h]
private lemma qE(u:List α)(p:α)(v:List α)(t:I):
  cB a9 (u++p::v) ((v.length:ℝ)+t)=
   ((v.filter a9).length:ℝ)+(if a9 p then(t:ℝ)else 0):=by
 induction u with
 | nil=>
  rw[List.nil_append,cB,t9 a9 v _ (le_add_of_nonneg_right t.property.1),
   add_sub_cancel_left,min_eq_right t.property.2,max_eq_right t.property.1]
 | cons a u ih=>
  have hu:(v.length:ℝ)+(t:ℝ)≤((u++p::v).length:ℝ):=by
   rw[List.length_append,List.length_cons,Nat.cast_add,Nat.cast_add,Nat.cast_one]
   exact(add_le_add_right t.property.2 _).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  rw[List.cons_append,iD a9 a _ hu,ih]
end o8
open o8 in
lemma sF (l : List α) (a9 : α → Bool) (rJ : l.filter a9 ≠ []) :
  ∃ g : C(I,I), Monotone g ∧ g 0 = 0 ∧ g 1 = 1 ∧
   ∀(u:List α) (p:α) (v:List α),l=u++p::v→∀s t:I,
    (s:ℝ)*(l.length:ℝ)=(v.length:ℝ)+(t:ℝ)→
    (g s:ℝ)*((l.filter a9).length:ℝ)=
          ((v.filter a9).length:ℝ)+(if a9 p then(t:ℝ)else 0):=by
 let a:=(l.length:ℝ)
 let b:=((l.filter a9).length:ℝ)
 have ha:0≤a:=Nat.cast_nonneg _
 have hb:0<b:=Nat.cast_pos.mpr (List.length_pos_iff.mpr rJ)
 let f (s:I):ℝ:=cB a9 l ((s:ℝ)*a)/b
 have hc:Continuous f:=((k5 a9 l).comp
  (continuous_subtype_val.mul continuous_const)).div_const b
 have hm:Monotone f:=fun _ _ h=>div_le_div_of_nonneg_right
  (mA a9 l (mul_le_mul_of_nonneg_right h ha)) hb.le
 have h0:f 0=0:=by simp[f,zero]
 have h1:f 1=1:=by
  change(cB a9 l ((1:I)*a)/b)=1
  rw[Set.Icc.coe_one,one_mul,t9 a9 l a le_rfl]
  exact div_self hb.ne'
 have hr (s:I):f s∈Set.Icc (0:ℝ) 1:=
  ⟨h0.symm.trans_le (hm (show(0:I)≤ s from s.property.1)),
   (hm (show s≤(1:I)from s.property.2)).trans_eq h1⟩
 let g:C(I,I):=⟨fun s=>⟨f s,hr s⟩,hc.subtype_mk hr⟩
 refine⟨g,fun _ _ h=>hm h,Subtype.ext h0,Subtype.ext h1,?_⟩
 intro u p v he s t hs
 change cB a9 l ((s:ℝ)*(l.length:ℝ))/b*b=_
 rw[div_mul_cancel₀ _ hb.ne',hs,he]
 exact qE a9 u p v t
end aa
namespace aa
open Set Topology
open scoped unitInterval
private lemma gT{X Y ι:Type*}[TopologicalSpace X][Finite ι]
  (A:Set X)(jW:IsPreconnected A)(B:ι→Set X)
  (closed:∀i,IsClosed (B i))(ji:∀x∈A,∃i,x∈B i)
  (f:X→Y)(vJ:∀i,∀x∈A,x∈B i→∀y∈A,y∈B i→f x=f y)
  (s:X)(hs:s∈A)(t:X)(ht:t∈A):f s=f t:=by
 classical
 let oi (P:Y→Prop):=⋃i,⋃(_:∃x∈A,x∈B i∧P (f x)),B i
 have hc (P:Y→Prop):IsClosed (oi P):=
  isClosed_iUnion_of_finite fun i=>isClosed_iUnion_of_finite fun _=>closed i
 have hm (P:Y→Prop) (x:X) (hx:x∈A):x∈oi P↔P (f x):=by
  simp only[oi,mem_iUnion]
  constructor
  ·rintro⟨i,⟨y,hy,xl,hp⟩,xm⟩
   exact vJ i y hy xl x hx xm▸hp
  ·intro hp
   obtain⟨i,hi⟩:=ji x hx
   exact⟨i,⟨x,hx,hi,hp⟩,hi⟩
 by_contra ne
 let P:=fun y=>f s=y
 let Q:=fun y=>f s≠y
 have hu:A⊆oi P∪oi Q:=by
  intro x hx
  exact(em (f s=f x)).imp (hm P x hx).mpr (hm Q x hx).mpr
 obtain⟨z,hz,hp,hq⟩:=isPreconnected_closed_iff.mp jW _ _ (hc P) (hc Q) hu
  ⟨s,hs,(hm P s hs).mpr rfl⟩ ⟨t,ht,(hm Q t ht).mpr ne⟩
 exact(hm Q z hz).mp hq ((hm P z hz).mp hp)
private lemma rv(n:ℕ)(hn:0<n)(x:ℝ)(hx:0≤x)(hu:x≤n):
  ∃d:Fin n,x∈Icc (d.val:ℝ) (d.val+1:ℝ):=by
 induction n with
 | zero=>omega
 | succ n ih=>
  rcases le_total (n:ℝ) x with h|h
  ·exact⟨⟨n,Nat.lt_succ_self n⟩,h,by simpa only[Nat.cast_succ]using hu⟩
  by_cases h0:n=0
  ·subst n
   exact⟨⟨0,by decide⟩,by simpa using hx,by simpa using hu⟩
  obtain⟨d,hd⟩:=ih (Nat.pos_of_ne_zero h0) h
  exact⟨d.castSucc,hd⟩
private lemma gU{α:Type*}(l:List α)(d:Fin l.length):
  ∃(p:α) (u v:List α),l=u++p::v∧v.length=d.val:=by
 let j:=l.length-(d.val+1)
 have hj:j<l.length:=by dsimp[j];omega
 refine⟨l[j],l.take j,l.drop (j+1),?_,?_⟩
 ·rw[←List.drop_eq_getElem_cons hj,List.take_append_drop]
 ·rw[List.length_drop]
  dsimp[j]
  omega
lemma pL{α Y:Type*}(l:List α)(hl:l≠[])(a9:α→Bool)
  (g:C(I,I))(mono:Monotone g)
  (nt:∀(p:α) (u v:List α),l=u++p::v→∀t s:I,
    (s:ℝ)*(l.length:ℝ)=(v.length:ℝ)+(t:ℝ)→
    (g s:ℝ)*((l.filter a9).length:ℝ)=
      ((v.filter a9).length:ℝ)+(if a9 p then(t:ℝ)else 0))
  (f:I→Y)
  (u8:∀(p:α) (u v:List α),l=u++p::v→a9 p=false→∀s t:I,
    (v.length:ℝ)≤(s:ℝ)*l.length→(s:ℝ)*l.length≤(v.length:ℝ)+1→
    (v.length:ℝ)≤(t:ℝ)*l.length→(t:ℝ)*l.length≤(v.length:ℝ)+1→
    f s=f t)
  (s t:I)(gO:g s=g t):f s=f t:=by
 have hn:=List.length_pos_iff.mpr hl
 have hp:(0:ℝ)<l.length:=Nat.cast_pos.mpr hn
 let iF:=fun x:I=>(x:ℝ)*l.length
 let B:=fun d:Fin l.length=>iF ⁻¹' Icc (d.val:ℝ) (d.val+1:ℝ)
 have closed (d:Fin l.length):IsClosed (B d):=
  isClosed_Icc.preimage (continuous_subtype_val.mul continuous_const)
 have ji (x:I) (_:x∈uIcc s t):∃d,x∈B d:=
  rv _ hn (iF x) (mul_nonneg x.property.1 hp.le)
   (mul_le_of_le_one_left hp.le x.property.2)
 have ua (x:I) (hx:x∈uIcc s t):g x=g s:=by
  rcases mem_uIcc.mp hx with⟨a,b⟩|⟨a,b⟩
  ·exact le_antisymm ((mono b).trans_eq gO.symm) (mono a)
  ·exact le_antisymm (mono b) (gO.le.trans (mono a))
 refine gT _ isPreconnected_uIcc B closed ji f ?_
  s left_mem_uIcc t right_mem_uIcc
 intro d x hx vK y hy vL
 obtain⟨p,u,v,e,hv⟩:=gU l d
 change iF x∈Icc (d.val:ℝ) (d.val+1:ℝ)at vK
 change iF y∈Icc (d.val:ℝ) (d.val+1:ℝ)at vL
 rw[←hv]at vK vL
 cases hk:a9 p with
 | false=>exact u8 p u v e hk x y vK.1 vK.2 vL.1 vL.2
 | true=>
  have qF (z:I) (hz:z∈uIcc s t)
    (hb:iF z∈Icc (v.length:ℝ) (v.length+1:ℝ)):
    (g s:ℝ)*((l.filter a9).length:ℝ)=
      ((v.filter a9).length:ℝ)+(iF z-v.length):=by
   let r:I:=⟨iF z-v.length,sub_nonneg.mpr hb.1,sub_le_iff_le_add'.mpr hb.2⟩
   have hh:=nt p u v e r z (add_sub_cancel _ _).symm
   rw[ua z hz,if_pos hk]at hh
   exact hh
  have hh:=add_left_cancel ((qF x hx vK).symm.trans (qF y hy vL))
  have he:iF x=iF y:=sub_left_inj.mp hh
  exact congrArg f (Subtype.ext (mul_right_cancel₀ hp.ne' he))
end aa
namespace aa.ak.al
open Set Topology ab.Topology dz.af.aK
open scoped unitInterval
variable{m:ak.{u}}(P:al m)(F:Finset (Fin m.aA))(L:Finset (Fin m.aq))(h:aR m.X F L)(j:Fin m.aA)(hj:j∉F)
structure h4 where
 time:C(I,I)
 mono:Monotone time
 zero:time 0=0
 one:time 1=1
 lift:Fin (m.X.k j)→C(aE 2,(P.a3 F L h).carrier)
 a7:C(aE 2,(P.bQ F L h).carrier)
 qG:∀k z,lift k (dg.ga time z)=P.iD F L h j hj k z
 o7:∀z,a7 (dg.ga time z)=
  ah (P.bQ F L h) (P.cP F L h ⟨j,hj⟩) z
 qH:∀u p v,P.aS.ag j=u++p::v→∀s t:I,
  (s:ℝ)*((P.aS.ag j).length:ℝ)=(v.length:ℝ)+(t:ℝ)→
  (time s:ℝ)*(((P.aS.ag j).filter (b5 m L)).length:ℝ)=
    ((v.filter (b5 m L)).length:ℝ)+(if b5 m L p then(t:ℝ)else 0)
include hj in
lemma pM(cF:bc.bX m.X L (P.aS.cW.bs j)≠[]):
  Nonempty (P.h4 F L h j hj):=by
 have ne:=P.mQ L j cF
 have kh:P.aS.ag j≠[]:=fun eq=>ne (by rw[eq,List.filter_nil])
 obtain⟨g,hm,h0,h1,nt⟩:=sF _ _ ne
 have vf (k:Fin (m.X.k j)):
   ∃d:C(aE 2,(P.a3 F L h).carrier),
    d.comp (dg.ga g)=P.iD F L h j hj k:=by
  refine(dg.nq g hm h0 h1 _ ?_).exists
  exact pL _ kh (b5 m L) g hm
   (fun p u v aO t s=>nt u p v aO s t)
   (fun s=>P.iD F L h j hj k (au.aC s 0))
   (P.nh F L h j hj k)
 choose d hd using vf
 let u9:Fin (m.X.k j):=⟨0,m.cy j⟩
 refine⟨⟨g,hm,h0,h1,d,(P.cE F L h).comp (d u9),
  fun k z=>DFunLike.congr_fun (hd k) z,?_,nt⟩⟩
 intro z
 exact(congrArg (P.cE F L h) (DFunLike.congr_fun (hd u9) z)).trans
  (P.oc F L h ⟨j,u9⟩ hj z)
lemma pN{α:Type*}(f:α→Bool)(l:List α)(a:α)(u v:List α)
  (he:l.filter f=u++a::v):
  f a=true∧∃x y,l=x++a::y∧y.filter f=v:=by
 induction l generalizing u with
 | nil=>simp at he
 | cons b l ih=>
  cases h:f b with
  | false=>
   rw[List.filter_cons,h]at he
   obtain⟨ha,x,y,hx,hy⟩:=ih u he
   exact⟨ha,b::x,y,congrArg (List.cons b) hx,hy⟩
  | true=>
   rw[List.filter_cons,h]at he
   cases u with
   | nil=>
    obtain⟨rfl,rfl⟩:=List.cons.inj he
    exact⟨h,[],l,rfl,rfl⟩
   | cons c u=>
    obtain⟨ha,x,y,hx,hy⟩:=ih u (List.cons.inj he).2
    exact⟨ha,b::x,y,congrArg (List.cons b) hx,hy⟩
namespace h4
variable{P F L h j hj}(D:P.h4 F L h j hj)
lemma j9(k:Fin (m.X.k j))(z:aE 2):
  P.cE F L h (D.lift k z)=D.a7 z:=by
 obtain⟨w,rfl⟩:=dg.surjective D.time D.zero D.one z
 rw[D.qG,D.o7]
 exact P.oc F L h ⟨j,k⟩ hj w
lemma bF(k:Fin (m.X.k j))(s t:I)(hs:s=0∨s=1∨t=1):
  D.lift k (au.aC s t)=D.lift k (au.aC 0 0):=by
 rw[←dg.bF D.time D.zero D.one s t hs,
  ←dg.bF D.time D.zero D.one 0 0 (.inl rfl),D.qG,D.qG]
 exact P.od F L h ⟨j,k⟩ hj s t hs
lemma a8(k:Fin (m.X.k j))(p:Fin m.ag)(u v:List (Fin m.ag))
  (aO:(P.aS.ag j).filter (b5 m L)=u++p::v)(t s:I)
  (time:(s:ℝ)*(((P.aS.ag j).filter (b5 m L)).length:ℝ)=
    (v.length:ℝ)+(t:ℝ)):
  D.lift k (au.aC s 0)=
   P.ch F L h (m.bD P.aN.edge (m.aw.cq p k.val) t):=by
 obtain⟨hp,x,y,kh,su⟩:=pN _ _ _ _ _ aO
 obtain⟨r,hr⟩:=mR _ _ _ _ kh t
 have eq:=D.qH x p y kh r t hr
 rw[su,if_pos hp]at eq
 have cy:0<(((P.aS.ag j).filter (b5 m L)).length:ℝ):=by
  rw[aO]
  exact Nat.cast_pos.mpr (List.length_pos_iff.mpr (by simp))
 have hs:s=D.time r:=Subtype.ext (mul_right_cancel₀ cy.ne' (time.trans eq.symm))
 have mem:m.X.ai (m.W.aD p)∉L:=by simpa[b5]using hp
 rw[hs,←dg.a8,D.qG]
 have val:=P.iW F L h j hj k p x y kh t r hr
 rw[if_neg mem]at val
 exact val
lemma df(p:Fin m.ag)(u v:List (Fin m.ag))
  (aO:(P.aS.ag j).filter (b5 m L)=u++p::v)(t s:I)
  (time:(s:ℝ)*(((P.aS.ag j).filter (b5 m L)).length:ℝ)=
    (v.length:ℝ)+(t:ℝ)):
  D.a7 (au.aC s 0)=P.bO F L h (P.aN.aI (m.W.aD p) t):=by
 let k:Fin (m.X.k j):=⟨0,m.cy j⟩
 have hp:=List.mem_filter.mp (show p∈(P.aS.ag j).filter (b5 m L)
  from by simp[aO])
 have mw:=(P.aS.ax j p).mp hp.1
 rw[←D.j9 k,D.a8 k p u v aO t s time]
 refine(DFunLike.congr_fun (P.dQ F L h) _).symm.trans ?_
 apply congrArg (P.bO F L h)
 rw[P.aN.df,m.aw.de p k.val (by rw[mw];exact k.isLt)]
end h4
end aa.ak.al
namespace aa
open Set Metric Topology ab.Topology
open dz.af.aK
variable{X:Type*}[TopologicalSpace X][CWComplex (univ:Set X)]
structure eF(d:br X 2→C(aE 2,X)):Prop where
 inj:∀j (z w:aE 2), ‖z.val‖ <1→d j z=d j w→z=w
 bJ:∀j,d j '' {z:aE 2 | ‖z.val‖ <1}=RelCWComplex.openCell 2 j
 frontier:∀j,d j '' {z:aE 2 | ‖z.val‖ =1}=RelCWComplex.cellFrontier 2 j
namespace eF
variable{d:br X 2→C(aE 2,X)}(h:eF d)
def ah:∀n:ℕ,br X n→PartialEquiv (Fin n→ℝ) X
 | 0,i=>RelCWComplex.map 0 i
 | 1,i=>RelCWComplex.map 1 i
 | 2,i=>cG.nU (d i) (h.inj i)
 | n+3,i=>RelCWComplex.map (n+3) i
lemma fN(n:ℕ)(i:br X n)(hn:n≠2):
  h.ah n i=RelCWComplex.map n i:=by
 match n with
 | 0 | 1 | _+3=>rfl
 | 2=>exact(hn rfl).elim
lemma source(n:ℕ)(i:br X n):(h.ah n i).source=ball 0 1:=by
 by_cases hn:n=2
 ·subst n
  rfl
 ·rw[h.fN n i hn,RelCWComplex.source_eq]
lemma fc(n:ℕ)(i:br X n):
  ContinuousOn (h.ah n i) (closedBall 0 1):=by
 by_cases hn:n=2
 ·subst n
  exact cG.continuous (d i)
 ·rw[h.fN n i hn]
  exact RelCWComplex.continuousOn n i
lemma eA[T2Space X](n:ℕ)(i:br X n):
  ContinuousOn (h.ah n i).symm (h.ah n i).target:=by
 by_cases hn:n=2
 ·subst n
  exact cG.jx (d i) (h.inj i)
 ·rw[h.fN n i hn]
  exact RelCWComplex.continuousOn_symm n i
private lemma o9(i:br X 2){S:Set (Fin 2→ℝ)}
  (hs:S⊆closedBall 0 1):
  h.ah 2 i '' S=d i '' {z:aE 2 | z.val∈S}:=by
 apply Subset.antisymm
 ·rintro _ ⟨z,hz,rfl⟩
  exact⟨⟨z,hs hz⟩,hz,(cG.a2 (d i) z (hs hz)).symm⟩
 ·rintro _ ⟨z,hz,rfl⟩
  exact⟨z.val,hz,cG.a2 (d i) _ z.property⟩
lemma k6(n:ℕ)(i:br X n):
  h.ah n i '' ball 0 1=RelCWComplex.openCell n i:=by
 by_cases hn:n=2
 ·subst n
  rw[h.o9 i ball_subset_closedBall,←h.bJ i]
  simp only[mem_ball,dist_zero_right]
 ·rw[h.fN n i hn]
  rfl
lemma jE(n:ℕ)(i:br X n):
  h.ah n i '' sphere 0 1=RelCWComplex.cellFrontier n i:=by
 by_cases hn:n=2
 ·subst n
  rw[h.o9 i sphere_subset_closedBall,←h.frontier i]
  simp only[mem_sphere,dist_zero_right]
 ·rw[h.fN n i hn]
  rfl
lemma lU(n:ℕ)(i:br X n):
  h.ah n i '' closedBall 0 1=RelCWComplex.closedCell n i:=by
 have eq:closedBall (0:Fin n→ℝ) 1=sphere 0 1∪ball 0 1:=by
  ext z
  rw[mem_closedBall,mem_union,mem_sphere,mem_ball]
  exact le_iff_eq_or_lt
 rw[eq,image_union,h.jE,h.k6,
  RelCWComplex.cellFrontier_union_openCell_eq_closedCell]
lemma fD:(univ:Set (Σ n,br X n)).PairwiseDisjoint
  (fun z=>h.ah z.1 z.2 '' ball 0 1):=by
 rintro⟨n,i⟩ _ ⟨k,j⟩ _ hn
 change Disjoint (h.ah n i '' ball 0 1) (h.ah k j '' ball 0 1)
 rw[h.k6,h.k6]
 exact RelCWComplex.disjoint_openCell_of_ne hn
lemma aL(n:ℕ)(i:br X n):MapsTo (h.ah n i) (sphere 0 1)
  (⋃k,⋃(_:k<n),⋃j,h.ah k j '' closedBall 0 1):=by
 intro z hz
 have hf:h.ah n i z∈RelCWComplex.cellFrontier n i:=
  h.jE n i▸mem_image_of_mem _ hz
 obtain⟨_,hh⟩:=CWComplex.cellFrontier_subset_finite_closedCell n i
 obtain⟨k,hk⟩:=mem_iUnion.mp (hh hf)
 obtain⟨lt,hk⟩:=mem_iUnion.mp hk
 obtain⟨j,hj⟩:=mem_iUnion.mp hk
 exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨lt,mem_iUnion.mpr
  ⟨j,(h.lU k j).symm▸(mem_iUnion.mp hj).choose_spec⟩⟩⟩
lemma a0:(⋃n,⋃i,h.ah n i '' closedBall 0 1)=univ:=by
 simp only[h.lU]
 exact CWComplex.union
variable[T2Space X][sR:CWComplex.Finite (univ:Set X)]
abbrev cw:CWComplex (univ:Set X):=
 CWComplex.mkFinite _ (br X) h.ah sR.eventually_isEmpty_cell sR.finite_cell
  h.source h.fc h.eA h.fD h.aL h.a0
lemma hM:letI:=h.cw;CWComplex.Finite (univ:Set X):=by
 let:=h.cw
 exact{eventually_isEmpty_cell:=sR.eventually_isEmpty_cell,finite_cell:=sR.finite_cell}
lemma th(hd:b7 (univ:Set X)):
  letI:=h.cw
  b7 (univ:Set X):=hd
lemma ub(i:br X 2)(z:aE 2):
  letI:=h.cw
  @RelCWComplex.map X _ (univ:Set X) ∅ inferInstance 2 i z.val=d i z:=
 cG.a2 (d i) _ z.property
end eF
end aa
namespace aa.ak.al
open Set Topology ab.Topology dz.af.aK
open scoped unitInterval
open ab.Topology.aU.SI
section qI
variable(A:aU.{u})(d:RelCWComplex.cell A.carrier 2→C(aE 2,A.carrier))
lemma jF(tn:∀i,∃g:C(I,I),Monotone g∧g 0=0∧g 1=1∧
  ∀z,d i (dg.ga g z)=ah A i z):eF (X:=A.carrier) d where
 inj i z w hz he:=by
  obtain⟨g,hm,h0,h1,ki⟩:=tn i
  exact pK A i (d i) g hm h0 h1 ki hz he
 bJ i:=by
  obtain⟨g,hm,h0,h1,ki⟩:=tn i
  exact ru A i (d i) g hm h0 h1 ki
 frontier i:=by
  obtain⟨g,hm,h0,h1,ki⟩:=tn i
  exact oh A i (d i) g hm h0 h1 ki
variable(hf:CWComplex.Finite A.carrier)(hd:eF (X:=A.carrier) d)
def f0:aU.{u}:=
 letI:CWComplex.Finite (univ:Set A.carrier):=bU A hf
 { bT := A.carrier
   carrier:=univ
   cw:=hd.cw
   la:=hd.th A.la}
lemma jG:CWComplex.Finite (f0 A d hf hd).carrier:=
 letI:CWComplex.Finite (univ:Set A.carrier):=bU A hf
 hd.hM
def fo:A.carrier≃ₜ (f0 A d hf hd).carrier:=
 (Homeomorph.Set.univ A.carrier).symm
lemma kv(i:RelCWComplex.cell A.carrier 2)(z:aE 2):
  ah (f0 A d hf hd) i z=fo A d hf hd (d i z):=by
 let:CWComplex.Finite (univ:Set A.carrier):=bU A hf
 apply Subtype.ext
 exact(bL.du (f0 A d hf hd) 2 i z.val (mem_univ _)).trans
  (hd.ub i z)
end qI
variable{m:ak.{u}}(P:al m)(F:Finset (Fin m.aA))(L:Finset (Fin m.aq))(h:aR m.X F L)
structure aX where
 dw:∀j (hj:j∉F),P.h4 F L h j hj
lemma bX(cF:∀j,j∉F→bc.bX m.X L (P.aS.cW.bs j)≠[]):
  Nonempty (P.aX F L h):=
 ⟨⟨fun j hj=>Classical.choice (P.pM F L h j hj (cF j hj))⟩⟩
namespace aX
variable{P F L h}(S:P.aX F L h)
def lM(i:RelCWComplex.cell (P.a3 F L h).carrier 2):
  C(aE 2,(P.a3 F L h).carrier):=
 let j:=(P.c9 F L h).symm i
 (S.dw j.val.1 j.property).lift j.val.2
def aL(i:RelCWComplex.cell (P.bQ F L h).carrier 2):
  C(aE 2,(P.bQ F L h).carrier):=
 let j:=(P.cP F L h).symm i
 (S.dw j.val j.property).a7
lemma qJ(j:Σ j:Fin m.aA,Fin (m.X.k j))(hj:j.1∉F):
  S.lM (P.c9 F L h ⟨j,hj⟩)=(S.dw j.1 hj).lift j.2:=by
 exact congrArg (fun s:{j:(Σ j:Fin m.aA,Fin (m.X.k j))//j.1∉F}=>
  (S.dw s.val.1 s.property).lift s.val.2)
  ((P.c9 F L h).symm_apply_apply ⟨j,hj⟩)
lemma qK(j:Fin m.aA)(hj:j∉F):
  S.aL (P.cP F L h ⟨j,hj⟩)=(S.dw j hj).a7:=by
 exact congrArg (fun s:{j:Fin m.aA//j∉F}=>(S.dw s.val s.property).a7)
  ((P.cP F L h).symm_apply_apply ⟨j,hj⟩)
lemma cv:eF (X:=(P.a3 F L h).carrier) S.lM:=by
 apply jF
 intro i
 obtain⟨⟨j,hj⟩,rfl⟩:=(P.c9 F L h).surjective i
 let D:=S.dw j.1 hj
 rw[S.qJ]
 exact⟨D.time,D.mono,D.zero,D.one,D.qG j.2⟩
lemma cx:eF (X:=(P.bQ F L h).carrier) S.aL:=by
 apply jF
 intro i
 obtain⟨⟨j,hj⟩,rfl⟩:=(P.cP F L h).surjective i
 let D:=S.dw j hj
 rw[S.qK]
 exact⟨D.time,D.mono,D.zero,D.one,D.o7⟩
def aN:=f0 _ S.lM (P.ek F L h) S.cv
def aS:=f0 _ S.aL (P.el F L h) S.cx
def bh:=fo _ S.lM (P.ek F L h) S.cv
def bj:=fo _ S.aL (P.el F L h) S.cx
lemma sf:CWComplex.Finite S.aN.carrier:=
 jG _ S.lM (P.ek F L h) S.cv
lemma tf:CWComplex.Finite S.aS.carrier:=
 jG _ S.aL (P.el F L h) S.cx
def map:C(S.aN.carrier,S.aS.carrier):=
 ⟨S.bj∘P.cE F L h∘S.bh.symm,
   S.bj.continuous.comp ((P.cE F L h).continuous.comp
    S.bh.symm.continuous)⟩
lemma dL:Function.Surjective S.map:=
 S.bj.surjective.comp ((P.kg F L h).comp S.bh.symm.surjective)
lemma jW:ConnectedSpace S.aN.carrier:=
 letI:=P.k4 F L h
 S.bh.surjective.connectedSpace S.bh.continuous
lemma oj(x:(P.a3 F L h).carrier):
  S.map (S.bh x)=S.bj (P.cE F L h x):=rfl
lemma jX(j:Σ j:Fin m.aA,Fin (m.X.k j))(hj:j.1∉F)(z:aE 2):
  ah S.aN (P.c9 F L h ⟨j,hj⟩) z=S.bh ((S.dw j.1 hj).lift j.2 z):=by
 refine(kv _ S.lM (P.ek F L h) S.cv _ z).trans ?_
 rw[S.qJ]
 rfl
lemma mB(j:Fin m.aA)(hj:j∉F)(z:aE 2):
  ah S.aS (P.cP F L h ⟨j,hj⟩) z=S.bj ((S.dw j hj).a7 z):=by
 refine(kv _ S.aL (P.el F L h) S.cx _ z).trans ?_
 rw[S.qK]
 rfl
lemma j9(j:Σ j:Fin m.aA,Fin (m.X.k j))(hj:j.1∉F)(z:aE 2):
  S.map (ah S.aN (P.c9 F L h ⟨j,hj⟩) z)=
   ah S.aS (P.cP F L h ⟨j.1,hj⟩) z:=by
 rw[S.jX,S.mB,S.oj,(S.dw j.1 hj).j9]
end aX
end aa.ak.al
namespace aa.ak
open Finset ab.bK
structure fp(m n:ak.{u})(F:Finset (Fin m.aA))
  (L:Finset (Fin m.aq))where
 aq:Fin n.aq≃{a:Fin m.aq//a∉L}
 ag:Fin n.ag≃{p:Fin m.ag//
  m.X.ax p∉F∧m.X.ai (m.W.aD p)∉L}
 aI:∀p,(aq (n.X.ai (n.W.aD p))).val=
  m.X.ai (m.W.aD (ag p).val)
 lV:∀p,n.X.k (n.X.ax p)=m.X.k (m.X.ax (ag p).val)
namespace fp
variable{m n:ak.{u}}{F:Finset (Fin m.aA)}{L:Finset (Fin m.aq)}(h:fp m n F L)
include h
lemma lW(a:Fin n.aq)(d:ℕ)(p:Fin n.ag):
  p∈n.X.ag a d↔
   (h.ag p).val∈m.X.ag (h.aq a).val d:=by
 simp only[bt.ag,mem_filter,n.W.eN,m.W.eN,h.lV]
 refine and_congr_left (fun _=> ?_)
 rw[←h.aI]
 exact⟨fun he=>congrArg (fun b=>(h.aq b).val) he,
  fun he=>h.aq.injective (Subtype.ext he)⟩
lemma rQ(a:Fin n.aq)(d:ℕ):
  (n.X.ag a d).card=bE m.X F L (h.aq a).val d:=by
 unfold bE
 refine card_bij (fun p _=>(h.ag p).val) ?_ ?_ ?_
 ·intro p hp
  exact mem_filter.mpr ⟨(h.lW a d p).mp hp,
   (h.ag p).property.1,(h.aq a).property⟩
 ·intro p _ q _ he
  exact h.ag.injective (Subtype.ext he)
 ·intro p hp
  obtain⟨ho,hF,hL⟩:=mem_filter.mp hp
  have hl:=(m.W.eN _ p).mp (mem_filter.mp ho).1
  obtain⟨q,hq⟩:=h.ag.surjective ⟨p,hF,hl.symm▸hL⟩
  have he:(h.ag q).val=p:=congrArg Subtype.val hq
  exact⟨q,(h.lW a d q).mpr (he.symm▸ho),he⟩
lemma om(d:ℕ)(g:ℕ→ℕ)(zero:g 0=0):
  ∑a,g (n.X.ag a d).card=∑a,g (bE m.X F L a d):=by
 let S:=(univ:Finset (Fin m.aq)).filter (fun a=>a∉L)
 calc
  _=∑a∈S,g (bE m.X F L a d):=by
   refine sum_bij (fun a _=>(h.aq a).val) ?_ ?_ ?_ ?_
   ·exact fun a _=>mem_filter.mpr ⟨mem_univ _,(h.aq a).property⟩
   ·exact fun _ _ _ _ he=>h.aq.injective (Subtype.ext he)
   ·intro a ha
    obtain⟨b,hb⟩:=h.aq.surjective ⟨a,(mem_filter.mp ha).2⟩
    exact⟨b,mem_univ _,congrArg Subtype.val hb⟩
   ·exact fun a _=>congrArg g (h.rQ a d)
  _=_:=by
   apply sum_subset (subset_univ S)
   intro a _ ha
   have hl:a∈L:=by
    by_contra hn
    exact ha (mem_filter.mpr ⟨mem_univ _,hn⟩)
   simp[bE,hl,zero]
lemma dY:n.dY=dI m.X F L:=by
 funext d
 exact Prod.ext (h.om d id rfl) (h.om d iv (by simp[iv]))
end fp
end aa.ak
namespace aa.ak.al.aX
open Set Topology ab.Topology ab.bK
open dz.af.aK
variable{m:ak.{u}}{P:al m}{F:Finset (Fin m.aA)}{L:Finset (Fin m.aq)}{h:aR m.X F L}(S:P.aX F L h)
structure cr where
 n5:ℕ
 aq:ℕ
 bg:ℕ
 bd:ℕ
 aA:ℕ
 ag:ℕ
 X:bt (Fin n5) (Fin aq) (Fin bg) (Fin bd) (Fin aA) (Fin ag)
 W:X.eC
 qx:∀p,X.qh (W.aD (W.next p)) (W.next p)=X.oV (W.aD p)
 aw:o5 X W
 dO:Fin bg≃RelCWComplex.cell S.aN.carrier 0
 edge:Fin bd≃{e:Fin m.bd//m.X.ai (m.X.aI (e,true))∉L}
 face:Fin aA≃{j:Fin m.aA//j∉F}
 ai:Fin aq≃{a:Fin m.aq//a∉L}
 aW:Fin ag≃{p:Fin m.ag//
  m.X.ax p∉F∧m.X.ai (m.W.aD p)∉L}
 aI:∀p,(ai (X.ai (W.aD p))).val=
  m.X.ai (m.W.aD (aW p).val)
 ax:∀p,(face (X.ax p)).val=m.X.ax (aW p).val
 k7:∀j,X.k j=m.X.k (face j).val
 eR:¬S.map.Nullhomotopic→Function.Surjective X.aH
namespace cr
variable{S}(N:S.cr)
def sG(m:ak)(F:Finset (Fin m.aA)):
  (Σ j:{i:Fin m.aA//i∉F},Fin (m.X.k j.val))≃
    {j:(Σ j:Fin m.aA,Fin (m.X.k j))//j.1∉F} where
 toFun j:=⟨⟨j.1.val,j.2⟩,j.1.property⟩
 invFun j:=⟨⟨j.val.1,j.property⟩,j.val.2⟩
 left_inv _:=rfl
 right_inv _:=rfl
def f4:(Σ j:Fin N.aA,Fin (N.X.k j))≃RelCWComplex.cell S.aN.carrier 2:=
 (Equiv.sigmaCongr N.face (fun j=>finCongr (N.k7 j))).trans
   ((sG m F).trans (P.c9 F L h))
def cj:ak.{u} where
 aN:=S.aN
 aS:=S.aS
 sf:=S.sf
 tf:=S.tf
 sc:=S.jW
 f:=S.map
 dL:=S.dL
 n5:=N.n5
 aq:=N.aq
 bg:=N.bg
 bd:=N.bd
 aA:=N.aA
 ag:=N.ag
 X:=N.X
 W:=N.W
 qx:=N.qx
 aw:=N.aw
 cy j:=(m.cy _).trans_eq (N.k7 j).symm
 eR:=N.eR
 dO:=N.dO
def ij:fp m N.cj F L where
 aq:=N.ai
 ag:=N.aW
 aI:=N.aI
 lV p:=(N.k7 (N.X.ax p)).trans (congrArg m.X.k (N.ax p))
lemma j9(j:Σ j:Fin N.aA,Fin (N.X.k j))(z:aE 2):
  N.cj.f (N.cj.cd (N.f4 j) z)=
   ah S.aS (P.cP F L h (N.face j.1)) z:=
 S.j9 ⟨(N.face j.1).val,finCongr (N.k7 j.1) j.2⟩ (N.face j.1).property z
lemma uc:P.rP F L h N.cj:=
 ⟨S.bh,S.bj,fun x=>(S.oj x).symm⟩
lemma mx:eS m N.cj (P.aS.closed F L h):=
 P.mx F L h N.uc
end cr
end aa.ak.al.aX
namespace aa.ak.al
open Set Topology ab.Topology dz.af.aK
open scoped unitInterval
open ab.Topology.aU.SI
lemma h5(A:aU.{u})(d:RelCWComplex.cell A.carrier 2→C(aE 2,A.carrier))
  (hf:CWComplex.Finite A.carrier)(hd:eF (X:=A.carrier) d)
  (i:RelCWComplex.cell A.carrier 1)(b:Bool)(t:I):
  aB.bC (X:=(f0 A d hf hd).carrier) i b t=
   fo A d hf hd (aB.bC (X:=A.carrier) i b t):=by
 apply Subtype.ext
 cases b with
 | false=>
  exact bL.du (f0 A d hf hd) 1 i
   (an.cT (fun _:Fin 1=>unitInterval.symm t)).val (mem_univ _)
 | true=>
  exact bL.du (f0 A d hf hd) 1 i
   (an.cT (fun _:Fin 1=>t)).val (mem_univ _)
variable{m:ak.{u}}(P:al m)(F:Finset (Fin m.aA))(L:Finset (Fin m.aq))(h:aR m.X F L)
lemma jH(l:Fin m.aq)(hl:l∉L)(b:Bool)(t:I):
  aB.bC (X:=(P.bQ F L h).carrier) (P.gp F L h ⟨l,hl⟩) b t=
   P.bO F L h (P.aS.aj.b.edge l (if b then t else unitInterval.symm t)).val:=by
 let:=au.ao.cw P.aS.aj
 refine((P.cx F L h).bC (P.gp F L h ⟨l,hl⟩) b t).trans ?_
 apply congrArg (P.bO F L h)
 let s:=if b then t else unitInterval.symm t
 let z:=an.cT (fun _:Fin 1=>s)
 have ht:au.ao.time z=s:=congrFun (an.bP (fun _:Fin 1=>s)) 0
 have he:au.ao.eE P.aS.aj (.edge l) z.val=(P.aS.aj.b.edge l s).val:=
  (au.ao.a2 P.aS.aj (.edge l) z.val z.property).trans
    (congrArg (fun r=>(P.aS.aj.b.edge l r).val) ht)
 dsimp only[s,z]at he
 cases b<;>exact he
namespace aX
variable{P F L h}(S:P.aX F L h)
lemma bD(a:m.lJ)(ha:m.X.ai (m.X.aI (a.1,true))∉L)(t:I):
  aB.bC (X:=S.aN.carrier) (P.gn F L h ⟨a.1,ha⟩) a.2 t=
   S.bh (P.ch F L h (m.bD P.aN.edge a t)):=
 (h5 _ S.lM (P.ek F L h) S.cv
   (P.gn F L h ⟨a.1,ha⟩) a.2 t).trans
     (congrArg S.bh (P.oN F L h a ha t))
lemma qL(l:Fin m.aq)(hl:l∉L)(b:Bool)(t:I):
  aB.bC (X:=S.aS.carrier) (P.gp F L h ⟨l,hl⟩) b t=
   S.bj
    (P.bO F L h (P.aS.aj.b.edge l (if b then t else unitInterval.symm t)).val):=
 (h5 _ S.aL (P.el F L h) S.cx
   (P.gp F L h ⟨l,hl⟩) b t).trans
     (congrArg S.bj (P.jH F L h l hl b t))
lemma df(a:m.lJ)(ha:m.X.ai (m.X.aI (a.1,true))∉L)(t:I):
  S.map (aB.bC (X:=S.aN.carrier) (P.gn F L h ⟨a.1,ha⟩) a.2 t)=
   S.bj (P.bO F L h (P.aN.aI (m.X.aI a) t)):=by
 rw[S.bD,S.oj,←P.aN.df]
 exact congrArg S.bj (DFunLike.congr_fun (P.dQ F L h) _).symm
end aX
end aa.ak.al
namespace aa.ak.al.aX.cr
open Set Topology ab.Topology
open dz.af.aK
open scoped unitInterval
variable{m:ak.{u}}{P:al m}{F:Finset (Fin m.aA)}{L:Finset (Fin m.aq)}{h:aR m.X F L}{S:P.aX F L h}(N:S.cr)
def eB(a:N.cj.lJ):m.lJ:=((N.edge a.1).val,a.2)
def iG(i:Fin N.n5):Fin m.n5:=
 m.X.aP.symm ((N.ai (N.X.ai i)).val,(N.X.aP i).2)
def jY:Fin N.bd≃RelCWComplex.cell S.aN.carrier 1:=
 N.edge.trans (P.gn F L h)
lemma rR(a:N.cj.lJ)(t:I):
  N.cj.bD N.jY a t=
   S.bh (P.ch F L h (m.bD P.aN.edge (N.eB a) t)):=
 S.bD (N.eB a) (N.edge a.1).property t
def oo(i:Fin N.n5):C(I,S.aS.carrier):=
 ⟨S.bj∘P.bO F L h∘P.aN.aI (N.iG i),
   S.bj.continuous.comp ((P.bO F L h).continuous.comp
    (P.aN.aI (N.iG i)).continuous)⟩
structure f5 where
 aS:cO N.cj
 cA:∀a:N.cj.lJ,
  S.bh (P.ch F L h (m.c5 (m.X.aH (N.eB a))))=
   N.cj.c5 (N.X.aH a)
 de:∀a:N.cj.lJ,m.X.aI (N.eB a)=N.iG (N.X.aI a)
 iE:∀p t,t<N.X.k (N.X.ax p)→
  N.eB (N.aw.cq p t)=m.aw.cq (N.aW p).val t
 bs:∀j,(aS.ag j).map (fun p=>(N.aW p).val)=
  (P.aS.ag (N.face j).val).filter (b5 m L)
 order:∀j p (u v:List (Fin N.ag)),
  aS.ag j=u++p::v→N.W.next p=(v++u).getLast?.getD p
 aw:∀j z,aS.aw.ah j z=ah S.aS (P.cP F L h (N.face j)) z
 bd:∀a t,(aS.aj.b.edge a t).val=
  S.bj (P.bO F L h (P.aS.aj.b.edge (N.ai a).val t).val)
namespace f5
variable{N}(A:N.f5)
lemma a8(j:Fin N.aA)(k:Fin (N.X.k j))(p:Fin N.ag)
  (u v:List (Fin N.ag))(aO:A.aS.ag j=u++p::v)(t s:I)
  (time:(s:ℝ)*((A.aS.ag j).length:ℝ)=(v.length:ℝ)+(t:ℝ)):
  N.cj.cd (N.f4 ⟨j,k⟩) (au.aC s 0)=
   N.cj.bD N.jY (N.aw.cq p k.val) t:=by
 let f:=fun p=>(N.aW p).val
 have kh:(P.aS.ag (N.face j).val).filter (b5 m L)=
   u.map f++f p::v.map f:=by
  erw[←A.bs j,aO,List.map_append,List.map_cons]
 have qH:(s:ℝ)*
   (((P.aS.ag (N.face j).val).filter (b5 m L)).length:ℝ)=
   ((v.map f).length:ℝ)+(t:ℝ):=by
  erw[←A.bs j,List.length_map,List.length_map]
  exact time
 have mw:=(A.aS.ax j p).mp (by
  rw[aO]
  exact List.mem_append.mpr (.inr (List.mem_cons.mpr (.inl rfl))))
 have bound:k.val<N.X.k (N.X.ax p):=by
  change N.X.ax p=j at mw
  rw[mw]
  exact k.isLt
 erw[N.rR (N.aw.cq p k.val) t,A.iE p k.val bound]
 let r:=finCongr (N.k7 j) k
 exact(S.jX ⟨(N.face j).val,r⟩ (N.face j).property _).trans
  (congrArg S.bh ((S.dw _ (N.face j).property).a8 r (f p)
    (u.map f) (v.map f) kh t s qH))
lemma bF(j:Σ j:Fin N.aA,Fin (N.X.k j))(s t:I)(eu:s=0∨s=1∨t=1):
  N.cj.cd (N.f4 j) (au.aC s t)=
   N.cj.cd (N.f4 j) (au.aC 0 0):=by
 let k:=finCongr (N.k7 j.1) j.2
 let i:Σ j:Fin m.aA,Fin (m.X.k j):=⟨(N.face j.1).val,k⟩
 have hj:i.1∉F:=(N.face j.1).property
 exact(S.jX i hj _).trans ((congrArg S.bh
  ((S.dw _ hj).bF k s t eu)).trans (S.jX i hj _).symm)
def source:k2 N.cj where
 edge:=N.jY
 aI:=N.oo
 cA a:=by
  rw[N.rR,P.aN.cA]
  exact A.cA a
 df a t:=by
  have eq:=S.df (N.eB a) (N.edge a.1).property t
  rw[A.de]at eq
  exact eq
 mv:=gm A.aS N.jY N.f4 A.a8 (bF (N:=N))
def ud:al N.cj where
 aN:=A.source
 aS:=A.aS
 face:=N.f4
 j9 j z:=(N.j9 j z).trans (A.aw j.1 z).symm
 order:=A.order
 a8:=A.a8
 bF:=bF (N:=N)
 cL i t:=by
  change S.bj (P.bO F L h (P.aN.aI (N.iG i) t))=
   (A.aS.aj.b.edge (N.X.ai i) (if(N.X.aP i).2 then t else unitInterval.symm t)).val
  erw[A.bd (N.X.ai i),P.cL]
  simp only[iG,ab.bK.bt.ai,Equiv.apply_symm_apply]
end f5
end aa.ak.al.aX.cr
section
open ab.bB
namespace aa.a1
lemma qM{J A J' A':Type}{r:J→FreeGroup A}{s:J'→FreeGroup A'}
  (h:a1.{u} r)(e:J'≃J)(a:A'≃A)
  (ct:∀i,FreeGroup.map a (s i)=r (e i)):a1.{u} s:=by
 have he:a1.{u} (r∘e):=by
  obtain⟨I,U,w,hi,hg⟩:=h
  let E:=Equiv.sumCongr e (Equiv.refl I)
  have re:aM (r∘e) w=aM r w∘E:=by
   funext i
   cases i<;>rfl
  refine⟨I,U,w,?_,?_⟩
  ·rw[re]
   change LinearIndependent ℤ (fun i=>(bb ℤ (aM r w i)).toAdd)at hi
   exact hi.comp E E.injective
  ·unfold gx
   rw[re,E.surjective.range_comp]
   exact hg
 let g:FreeGroup A'≃*FreeGroup A:=
  MonoidHom.toMulEquiv (FreeGroup.map a) (FreeGroup.map a.symm)
   (by ext x;simp) (by ext x;simp)
 apply he.ly g.symm
 intro i
 have eq:g.symm ((r∘e) i)=s i:=g.symm_apply_eq.mpr (ct i).symm
 rw[eq]
end aa.a1
namespace aa.ak.al.aX.cr
variable{m:ak.{u}}{P:al m}{F:Finset (Fin m.aA)}{L:Finset (Fin m.aq)}{h:aR m.X F L}{S:P.aX F L h}(N:S.cr)
structure iI(w:Fin N.aA→List (Fin N.ag)):Prop where
 de:∀a:N.cj.lJ,m.X.aI (N.eB a)=N.iG (N.X.aI a)
 iE:∀p t,t<N.X.k (N.X.ax p)→
  N.eB (N.aw.cq p t)=m.aw.cq (N.aW p).val t
 bs:∀j,(w j).map (fun p=>(N.aW p).val)=
  (P.aS.ag (N.face j).val).filter (b5 m L)
namespace iI
variable{N}{w:Fin N.aA→List (Fin N.ag)}(R:N.iI w)
include R
lemma aP(p:Fin N.ag):
  N.iG (N.W.aD p)=m.W.aD (N.aW p).val:=by
 have hp:0<N.X.k (N.X.ax p):=N.cj.cy _
 have eq:=R.de (N.aw.cq p 0)
 rw[R.iE p 0 hp,N.aw.de p 0 hp,m.aw.de _ 0 (m.cy _)]at eq
 exact eq.symm
lemma sH(p:Fin N.ag):
  FreeGroup.map (Subtype.val:{a:Fin m.aq//a∉L}→Fin m.aq)
   (FreeGroup.map N.ai (aa.cL N.X (N.W.aD p)))=
     aa.cL m.X (m.W.aD (N.aW p).val):=by
 rw[←R.aP p]
 simp only[aa.cL,iG,ab.bK.bt.ai,Equiv.apply_symm_apply]
 split<;>simp
lemma qN(l:List (Fin N.ag)):
  FreeGroup.map (Subtype.val:{a:Fin m.aq//a∉L}→Fin m.aq)
   (FreeGroup.map N.ai (aY N.X (l.map N.W.aD)))=
   aY m.X ((l.map (fun p=>(N.aW p).val)).map m.W.aD):=by
 induction l with
 | nil=>simp[aY]
 | cons p l ih=>
  simp only[List.map_cons,aY,List.prod_cons,map_mul]at ih⊢
  rw[R.sH,ih]
lemma rx(j:Fin N.aA):
  FreeGroup.map N.ai (aY N.X ((w j).map N.W.aD))=
   bc.fk (aY m.X∘P.aS.cW.bs) F L (N.face j):=by
 have eq:=R.qN (w j)
 rw[R.bs,←P.qC L (N.face j).val,←bc.lx m.X L P.aS.cW.bs F (N.face j)]at eq
 exact Function.LeftInverse.injective (f:=FreeGroup.map Subtype.val)
  (g:=bc.a9 L) (bc.jm L) eq
end iI
end aa.ak.al.aX.cr
end
namespace aa.ak
open Set Topology ab.Topology
open scoped unitInterval
lemma jI(m:ak)(a:m.lJ):
  m.X.ai (m.X.aI (a.1,true))=m.X.ai (m.X.aI a):=by
 rcases a with⟨e,b⟩
 cases b
 ·exact(congrArg m.X.ai (m.aw.b4 e false)).trans (m.X.kJ _)
 ·rfl
namespace al.aX
variable{m:ak.{u}}{P:al m}{F:Finset (Fin m.aA)}{L:Finset (Fin m.aq)}{h:aR m.X F L}(S:P.aX F L h)
structure iJ where
 v:ℕ
 e:ℕ
 d:ℕ
 b:ℕ
 j:ℕ
 r:ℕ
 dO:Fin v≃RelCWComplex.cell S.aN.carrier 0
 edge:Fin e≃{i:Fin m.bd//m.X.ai (m.X.aI (i,true))∉L}
 jd:Fin d≃Fin b×Bool
 ai:Fin b≃{a:Fin m.aq//a∉L}
 face:Fin j≃{a:Fin m.aA//a∉F}
 aW:Fin r≃{p:Fin m.ag//
  m.X.ax p∉F∧m.X.ai (m.W.aD p)∉L}
lemma ue:Nonempty S.iJ:=by
 let:=S.sf
 let:Finite (RelCWComplex.cell S.aN.carrier 0):=
  RelCWComplex.FiniteType.finite_cell 0
 let B:={a:Fin m.aq//a∉L}
 let E:={i:Fin m.bd//m.X.ai (m.X.aI (i,true))∉L}
 let J:={a:Fin m.aA//a∉F}
 let R:={p:Fin m.ag//m.X.ax p∉F∧m.X.ai (m.W.aD p)∉L}
 exact⟨⟨_,_,_,_,_,_,(Finite.equivFin (RelCWComplex.cell S.aN.carrier 0)).symm,
  (Finite.equivFin E).symm,(Finite.equivFin (Fin (Nat.card B)×Bool)).symm,
  (Finite.equivFin B).symm,(Finite.equivFin J).symm,(Finite.equivFin R).symm⟩⟩
namespace iJ
variable{S}(C:S.iJ)
def aV:cQ S.aN (Fin C.v) (Fin C.e):=
 ⟨C.dO,C.edge.trans (P.gn F L h)⟩
def ax(p:Fin C.r):Fin C.j:=
 C.face.symm ⟨m.X.ax (C.aW p).val,(C.aW p).property.1⟩
lemma lX(p:Fin C.r):
  (C.face (C.ax p)).val=m.X.ax (C.aW p).val:=
 congrArg Subtype.val (C.face.apply_symm_apply _)
def kh(j:Fin C.j):=(P.aS.ag (C.face j).val).filter (b5 m L)
def cy(p:Fin C.r):=(C.aW p).val
lemma mem(j:Fin C.j)(p:Fin m.ag):
  p∈C.kh j↔∃q,C.cy q=p∧C.ax q=j:=by
 rw[kh,List.mem_filter,P.aS.ax,b5,decide_eq_true_eq]
 constructor
 ·rintro⟨ho,hl⟩
  obtain⟨q,eq⟩:=C.aW.surjective ⟨p,ho.symm▸(C.face j).property,hl⟩
  have e:(C.aW q).val=p:=congrArg Subtype.val eq
  exact⟨q,e,C.face.injective (Subtype.ext ((C.lX q).trans
   ((congrArg m.X.ax e).trans ho)))⟩
 ·rintro⟨q,rfl,rfl⟩
  exact⟨(C.lX q).symm,(C.aW q).property.2⟩
variable(cF:∀j,j∉F→bc.bX m.X L (P.aS.cW.bs j)≠[])
def da:cp C.cy C.ax C.kh:=
 Classical.choice (cp.mS _ _ _
  (fun _ _ he=>C.aW.injective (Subtype.ext he)) C.mem
  (fun j=>(P.aS.unique (C.face j).val).filter _) (fun j=>P.mQ L _ (cF _ (C.face j).property)))
def k(j:Fin C.j):=m.X.k (C.face j).val
lemma bound(p:Fin C.r)(t:Fin (C.k (C.ax p))):
  t.val< m.X.k (m.X.ax (C.cy p)):=by
 unfold cy
 rw[←C.lX]
 exact t.isLt
def en:lT m S.aN (Fin C.v) (Fin C.e) (Fin C.d) (Fin C.b) (Fin C.j) (Fin C.r) where
 aV:=C.aV
 jd:=C.jd
 ai a:=(C.ai a).val
 edge e:=(C.edge e).val
 aW:=C.cy
 ax:=C.ax
 k:=C.k
 cy _:=m.cy _
 my _ t:=t.val
 kh:=C.kh
 da:=C.da cF
 inj:=fun _ _ he=>C.ai.injective (Subtype.ext he)
 u3 a:=by
  let x:m.lJ:=((C.edge a.1).val,a.2)
  have hm:m.X.ai (m.X.aI x)∉L:=by
   rw[←m.jI x]
   exact(C.edge a.1).property
  obtain⟨i,hi⟩:=C.ai.surjective ⟨_,hm⟩
  exact⟨i,congrArg Subtype.val hi⟩
 bound:=C.bound
 lift p t:=by
  let x:=m.aw.cq (C.cy p) t.val
  have hm:m.X.ai (m.X.aI (x.1,true))∉L:=by
   rw[m.jI x,m.aw.de _ _ (C.bound p t)]
   exact(C.aW p).property.2
  obtain⟨e,he⟩:=C.edge.surjective ⟨x.1,hm⟩
  exact⟨e,congrArg Subtype.val he⟩
 ba j i s:=S.bh ((S.dw _ (C.face j).property).lift i (au.aC s 0))
 closed j i:=congrArg S.bh ((S.dw _ (C.face j).property).bF i 1 0 (.inr (.inl rfl)))
 fm j i p u v aO t s time a eq:=by
  have val:=(S.dw _ (C.face j).property).a8 i p u v aO t s time
  rw[←eq]at val
  exact(congrArg S.bh val).trans
   (S.bD ((C.edge a.1).val,a.2) (C.edge a.1).property t).symm
end iJ
end al.aX
end aa.ak
namespace aa.au
open Set Topology ab.bK
open scoped unitInterval
variable{Y R:Type*}[TopologicalSpace Y]{x:Y}
private lemma qO{k:I}(r:Path (0:I) k)(s:Path k (1:I))
  (q a b:Path x x)(left:∀t,q (r t)=a t)(right:∀t,q (s t)=b t):
  l2 b*l2 a=l2 q:=by
 let c:=r.trans s
 have eq:q.reparam c c.continuous c.source c.target=a.trans b:=by
  refine Path.ext (funext fun t=> ?_)
  change q ((r.trans s) t)=(a.trans b) t
  rw[Path.trans_apply,Path.trans_apply]
  split
  ·exact left _
  ·exact right _
 have tI:q.Homotopic (a.trans b):=by
  rw[←eq]
  exact⟨Path.Homotopy.reparam q c c.continuous c.source c.target⟩
 exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr tI).symm
private lemma qP(n:ℕ):
  ∃(k:I) (r:Path (0:I) k) (s:Path k (1:I)),
   (∀t,(r t:ℝ)*((n:ℝ)+1)=(t:ℝ)*n)∧
   (∀t,(s t:ℝ)*((n:ℝ)+1)=n+(t:ℝ)):=by
 have ha:0≤(n:ℝ):=Nat.cast_nonneg _
 have hb:0<(n:ℝ)+1:=by positivity
 let k:I:=⟨n/((n:ℝ)+1),div_nonneg ha hb.le,
  (div_le_one hb).mpr (le_add_of_nonneg_right zero_le_one)⟩
 let l (t:I):I:=⟨(t:ℝ)*n/((n:ℝ)+1),
  div_nonneg (mul_nonneg t.property.1 ha) hb.le,
  (div_le_one hb).mpr ((mul_le_of_le_one_left ha t.property.2).trans
    (le_add_of_nonneg_right zero_le_one))⟩
 let u (t:I):I:=⟨(n+(t:ℝ))/((n:ℝ)+1),
  div_nonneg (add_nonneg ha t.property.1) hb.le,
  (div_le_one hb).mpr (add_le_add_right t.property.2 _)⟩
 let r:Path (0:I) k:=⟨⟨l,by unfold l;fun_prop⟩,
  Subtype.ext (by simp[l]),Subtype.ext (by simp[l,k])⟩
 let s:Path k (1:I):=⟨⟨u,by unfold u;fun_prop⟩,
  Subtype.ext (by simp[u,k]),Subtype.ext (by simp[u,div_self hb.ne'])⟩
 exact⟨k,r,s,fun _=>div_mul_cancel₀ _ hb.ne',fun _=>div_mul_cancel₀ _ hb.ne'⟩
lemma oq(l:List R)(rJ:l≠[])(f:R→Path x x)(q:Path x x)
  (mU:∀p u v,l=u++p::v→∀t s:I,
    (s:ℝ)*(l.length:ℝ)=(v.length:ℝ)+(t:ℝ)→q s=f p t):
  (l.map (fun p=>l2 (f p))).prod=l2 q:=by
 induction l generalizing q with
 | nil=>exact(rJ rfl).elim
 | cons p l ih=>
  rw[List.map_cons,List.prod_cons]
  by_cases h:l=[]
  ·subst l
   have eq:q=f p:=Path.ext (funext fun t=>mU p [] [] rfl t t (by simp))
   simp[eq]
  obtain⟨k,r,s,hr,hs⟩:=qP l.length
  have right (t:I):q (s t)=f p t:=by
   exact mU p [] l rfl t (s t) (by
    rw[List.length_cons,Nat.cast_add,Nat.cast_one]
    exact hs t)
  have xo:q k=x:=by
   have h0:=right 0
   rwa[s.source,(f p).source]at h0
  let a:Path x x:=⟨⟨fun t=>q (r t),q.continuous.comp r.continuous⟩,
   (congrArg q r.source).trans q.source,(congrArg q r.target).trans xo⟩
  have xp (b:R) (u v:List R) (he:l=u++b::v) (t w:I)
    (ht:(w:ℝ)*(l.length:ℝ)=(v.length:ℝ)+(t:ℝ)):a w=f b t:=by
   apply mU b (p::u) v (congrArg (List.cons p) he) t (r w)
   rw[List.length_cons,Nat.cast_add,Nat.cast_one,hr,ht]
  rw[ih h a xp]
  exact qO r s q a (f p) (fun _=>rfl) right
variable{D A V E J P:Type}
private def eo(X:bt D A V E J P)(b:b3 A x)(i:D):Path x x:=
 if(X.aP i).2 then b.edge (X.ai i)else(b.edge (X.ai i)).symm
private lemma os (X:bt D A V E J P)(b:b3 A x)(i:D):
  FreeGroup.lift (fun a=>l2 (b.edge a)) (cL X i)=l2 (eo X b i):=by
 unfold cL eo
 split
 ·exact FreeGroup.lift_apply_of
 ·rw[map_inv,FreeGroup.lift_apply_of]
  rfl
lemma jc(X:bt D A V E J P)(l:List R)(rJ:l≠[])
  (aD:R→D)(b:b3 A x)(q:Path x x)
  (mU:∀p u v,l=u++p::v→∀t s:I,
    (s:ℝ)*(l.length:ℝ)=(v.length:ℝ)+(t:ℝ)→
    q s=b.edge (X.ai (aD p)) (if(X.aP (aD p)).2 then t else unitInterval.symm t)):
  FreeGroup.lift (fun a=>l2 (b.edge a)) (aY X (l.map aD))=l2 q:=by
 have hi (p:R) (u v:List R) (he:l=u++p::v) (t s:I)
   (ht:(s:ℝ)*(l.length:ℝ)=(v.length:ℝ)+(t:ℝ)):
   q s=eo X b (aD p) t:=by
  rw[mU p u v he t s ht,eo]
  split<;>rfl
 rw[←oq l rJ (fun p=>eo X b (aD p)) q hi]
 simp only[aY,map_list_prod,List.map_map,Function.comp_def,os]
end aa.au
namespace aa.ak
open Topology ab.Topology
open dz.af.aQ
open scoped unitInterval
def jJ (n : ak.{u}) (w : Fin n.aA → List (Fin n.ag))
  (iX:∀j,(w j).Nodup)(mem:∀j p,p∈w j↔n.X.ax p=j)
  (aw:ar n.aS.carrier (Fin n.aA) 2)
  (pt:aw.aL)(b:au.b3 (Fin n.aq) pt)
  (b8:Fin n.aA→Path pt pt)
  (a8:∀j t,aw.ah j (au.aC t 0)=(b8 j t).val)
  (bF:∀j s t,s=0∨s=1∨t=1→aw.ah j (au.aC s t)=pt.val)
  (mU:∀j p u v,w j=u++p::v→∀t s:I,
    (s:ℝ)*((w j).length:ℝ)=(v.length:ℝ)+(t:ℝ)→
    b8 j s=b.edge (n.X.ai (n.W.aD p))
        (if(n.X.aP (n.W.aD p)).2 then t else unitInterval.symm t))
  (bT:a1.{u} (fun j=>aY n.X ((w j).map n.W.aD))):
  cO n:=by
 have ne (j:Fin n.aA):w j≠[]:=by
  obtain⟨p,hp⟩:=n.W.cu j
  exact List.ne_nil_of_mem ((mem j p).mpr hp)
 refine⟨w,mem,iX,aw,⟨pt,b,b8,?_,a8,bF⟩,?_,bT⟩
 ·intro j
  exact au.jc n.X (w j) (ne j) n.W.aD b (b8 j) (mU j)
 ·intro j s
  have hn:0≤((w j).length:ℝ):=Nat.cast_nonneg _
  obtain⟨p,u,v,t,aO,time⟩:=al.jC _ (ne j) _ (mul_nonneg s.property.1 hn)
   (mul_le_of_le_one_left hn s.property.2)
  exact .inr ⟨p,by simp[aO],_,(mU j p u v aO t s time).symm⟩
end aa.ak
namespace aa.ak.al.aX
open Set Metric Topology ab.Topology
open dz.af.aK dz.af.aQ
open scoped unitInterval
variable{m:ak.{u}}{P:al m}{F:Finset (Fin m.aA)}{L:Finset (Fin m.aq)}{h:aR m.X F L}(S:P.aX F L h){J B:Type}(face:J≃{j:Fin m.aA//j∉F})(ai:B≃{a:Fin m.aq//a∉L})
structure qQ where
 aw:ar S.aS.carrier J 2
 pt:aw.aL
 b:au.b3 B pt
 b8:J→Path pt pt
 a8:∀j t,aw.ah j (au.aC t 0)=(b8 j t).val
 bF:∀j s t,s=0∨s=1∨t=1→aw.ah j (au.aC s t)=pt.val
 tp:∀j z,aw.ah j z=ah S.aS (P.cP F L h (face j)) z
 bd:∀a t,(b.edge a t).val=
  S.bj (P.bO F L h (P.aS.aj.b.edge (ai a).val t).val)
end aa.ak.al.aX
namespace aa
open Set Metric Topology ab.Topology
open dz.af.aK dz.af.aQ
open scoped unitInterval
variable{X:Type u}[TopologicalSpace X][T2Space X][CWComplex (univ:Set X)]{J B:Type}
namespace aB
variable[Unique (aH X)](e:B≃edge X)
def eW(a:B):Path (point (default:aH X)) (point default) where
 toFun:=ba (e a)
 continuous_toFun:=(ba (e a)).continuous
 source':=(hQ _).trans (congrArg point (Subsingleton.elim _ _))
 target':=(lF _).trans (congrArg point (Subsingleton.elim _ _))
lemma qR(a:B)(t:I)(h:eW e a t=point default):
  t=0∨t=1:=by
 apply(aJ (e a) t).mp
 change ba (e a) t=point default at h
 have he:ba (e a) t=ba (e a) 0:=
  h.trans (congrArg point (Subsingleton.elim default (left (e a))) |>.trans (hQ _).symm)
 rw[he]
 exact(aJ _ _).mpr (.inl rfl)
private lemma rS(a:B)(t:I)(ht:eW e a t≠point default):
  (eW e a t).val∈RelCWComplex.openCell 1 (e a):=by
 by_contra hn
 rcases (aJ (e a) t).mp hn with rfl|rfl
 ·exact ht (eW e a).source
 ·exact ht (eW e a).target
private lemma ry(a b:B)(s t:I)(hs:eW e a s≠point default)
  (he:eW e a s=eW e b t):a=b:=by
 have ht:=rS e b t (he▸hs)
 have ho:=rS e a s hs
 rw[he]at ho
 have hh:=RelCWComplex.eq_of_not_disjoint_openCell
  (Set.not_disjoint_iff.mpr ⟨_,ho,ht⟩)
 exact e.injective (eq_of_heq (Sigma.mk.inj hh).2)
private lemma jK(a:B)(s:I)(hs:eW e a s≠point default):
  (an.cT (fun _:Fin 1=>s)).val∈(RelCWComplex.map 1 (e a)).source:=by
 let z:=an.cT (fun _:Fin 1=>s)
 rw[RelCWComplex.source_eq,mem_ball]
 apply lt_of_le_of_ne (mem_closedBall.mp z.property)
 intro h
 have hb:=au.ao.cD z h
 have hz:au.ao.time z=s:=congrFun (an.bP (fun _:Fin 1=>s)) 0
 rw[hz]at hb
 rcases hb with rfl|rfl
 ·exact hs (eW e a).source
 ·exact hs (eW e a).target
def nv[Finite B]:au.b3 B (point (default:aH X)) where
 edge:=eW e
 fC:=qR e
 bG:=by
  intro a b s t hs he
  obtain rfl:=ry e a b s t hs he
  have ht:eW e a t≠point default:=he▸hs
  have eq:=(RelCWComplex.map 1 (e a)).injOn (jK e a s hs)
   (jK e a t ht) (congrArg Subtype.val he)
  have h:an.cT (fun _:Fin 1=>s)=an.cT (fun _:Fin 1=>t):=
   Subtype.ext eq
  exact⟨rfl,(congrFun (an.bP (fun _:Fin 1=>s)) 0).symm.trans
   ((congrArg au.ao.time h).trans (congrFun (an.bP (fun _:Fin 1=>t)) 0))⟩
 aG:=by
  refine IsQuotientMap.of_surjective_continuous ?_
   (continuous_sum_dom.mpr ⟨continuous_const,continuous_sigma fun a=>(eW e a).continuous⟩)
  intro x
  rcases a0 x with⟨v,rfl⟩|⟨f,t,rfl⟩
  ·exact⟨.inl (),congrArg point (Subsingleton.elim default v)⟩
  ·obtain⟨a,rfl⟩:=e.surjective f
   exact⟨.inr ⟨a,t⟩,rfl⟩
end aB
namespace au
def tq[CompactSpace X][Finite J](hd:b7 (univ:Set X))
  (e:J≃RelCWComplex.cell (univ:Set X) 2):ar X J 2:=
 let a:=a4 2 hd
 { aL := a.aL
   c2:=a.c2
   ah:=a.ah∘e
   boundary:=fun j=>a.boundary (e j)
   bJ:=fun j=>a.bJ (e j)
   bG:=fun j k z w hz hw h=>(a.bG (e j) (e k) z w hz hw h).imp_left fun he=>e.injective he
   aG := by
    let:CompactSpace a.aL:=isCompact_iff_compactSpace.mp a.c2.isCompact
    refine IsQuotientMap.of_surjective_continuous ?_
     (continuous_sum_dom.mpr ⟨continuous_subtype_val,
         continuous_sigma fun j=>(a.ah (e j)).continuous⟩)
    intro x
    obtain⟨r,rfl⟩:=a.aG.surjective x
    rcases r with y|⟨j,z⟩
    ·exact⟨.inl y,rfl⟩
    ·obtain⟨i,rfl⟩:=e.surjective j
     exact⟨.inr ⟨i,z⟩,rfl⟩}
def rz(a:ar X J 2)(p:a.aL)(j:J)
  (bF:∀s t,s=0∨s=1∨t=1→a.ah j (aC s t)=p.val):
  Path p p where
 toFun s:=⟨a.ah j (aC s 0),a.boundary j _ (by
  have hb:(aC s 0).val∈sphere 0 1:=an.dV ⟨1,.inl rfl⟩
  rwa[mem_sphere,dist_zero_right]at hb)⟩
 continuous_toFun:=by
  apply Continuous.subtype_mk
  refine(a.ah j).continuous.comp (an.cT.continuous.comp ?_)
  apply continuous_pi
  intro i
  by_cases hi:i=0
  ·simp only[hi,ite_true];exact continuous_id
  ·simp only[hi,ite_false];exact continuous_const
 source':=Subtype.ext (bF _ _ (.inl rfl))
 target':=Subtype.ext (bF _ _ (.inr (.inl rfl)))
end au
end aa
namespace aa.ak.al.aX
open Set Metric Topology ab.Topology
open dz.af.aK dz.af.aQ
open scoped unitInterval
variable{m:ak.{u}}{P:al m}{F:Finset (Fin m.aA)}{L:Finset (Fin m.aq)}{h:aR m.X F L}(S:P.aX F L h){J B:Type}(face:J≃{j:Fin m.aA//j∉F})(ai:B≃{a:Fin m.aq//a∉L})
open ab.Topology.aU.SI
lemma ts (v:aB.aH S.aS.carrier):
  (aB.point v).val=S.bj (P.bO F L h P.aS.aj.pt.val):=by
 let:=au.ao.cw P.aS.aj
 let z:=ca 0
 let i:=bq.a9 (P.aS.aj.b0 F L (P.aS.dD F L h))
  (P.dK F L h).bf 0 v
 have eq:RelCWComplex.map (C:=(univ:Set m.aS.carrier)) 0 i z.val=
   P.aS.aj.pt.val:=by
  change au.ao.eE P.aS.aj i z.val=_
  rw[au.ao.a2 _ _ _ z.property]
  change au.ao.Cell.{u} (Fin m.aA) (Fin m.aq) 0 at i
  cases i
  rfl
 apply Subtype.ext
 exact(bL.du S.aS 0 v z.val (mem_univ _)).trans
  (((P.cx F L h).d5 0 v z.val).trans (congrArg (P.bO F L h) eq))
lemma pO(v:aB.aH S.aS.carrier)(j:Fin m.aA)(hj:j∉F)
  (s t:I)(hs:s=0∨s=1∨t=1):
  ah S.aS (P.cP F L h ⟨j,hj⟩) (au.aC s t)=(aB.point v).val:=by
 let D:=S.dw j hj
 rw[S.mB,S.ts]
 apply congrArg S.bj
 have eq:=D.o7 (au.aC s t)
 rw[dg.bF D.time D.zero D.one s t hs,P.lR,
   P.aS.aj.bF j s t hs]at eq
 exact eq
lemma wE:Nonempty (S.qQ face ai):=by
 let:Unique (aB.aH S.aS.carrier):=
  P.jb F L h (P.dK F L h).bf
 let:CompactSpace S.aS.carrier:=
  letI:=S.tf
  isCompact_iff_compactSpace.mp (ab.cY.bH _)
 let:Finite J:=Finite.of_injective _ face.injective
 let:Finite B:=Finite.of_injective _ ai.injective
 let d:=au.tq (X:=S.aS.carrier) S.aS.la
  (face.trans (P.cP F L h))
 let p:d.aL:=aB.point (default:aB.aH S.aS.carrier)
 let b:au.b3 B p:=aB.nv (X:=S.aS.carrier)
  (ai.trans (P.gp F L h))
 have hs (j:J) (s t:I) (eu:s=0∨s=1∨t=1):
   d.ah j (au.aC s t)=p.val:=
  S.pO default (face j).val (face j).property s t eu
 refine⟨⟨d,p,b,fun j=>au.rz d p j (hs j),fun _ _=>rfl,hs,
  fun _ _=>rfl,?_⟩⟩
 intro a t
 exact S.qL (ai a).val (ai a).property true t
end aa.ak.al.aX
namespace aa.ak.al.aX.cr.iI
open Topology ab.Topology
open scoped unitInterval
variable{m:ak.{u}}{P:al m}{F:Finset (Fin m.aA)}{L:Finset (Fin m.aq)}{h:aR m.X F L}{S:P.aX F L h}{N:S.cr}{w:Fin N.aA→List (Fin N.ag)}(R:N.iI w)
include R
lemma gq(T:S.qQ N.face N.ai)
  (j:Fin N.aA)(p:Fin N.ag)(u v:List (Fin N.ag))
  (aO:w j=u++p::v)(t s:I)
  (time:(s:ℝ)*((w j).length:ℝ)=(v.length:ℝ)+(t:ℝ)):
  T.b8 j s=T.b.edge (N.X.ai (N.W.aD p))
   (if(N.X.aP (N.W.aD p)).2 then t else unitInterval.symm t):=by
 let f:=fun i=>(N.aW i).val
 have kh:(P.aS.ag (N.face j).val).filter (b5 m L)=
   u.map f++f p::v.map f:=by
  rw[←R.bs,aO,List.map_append,List.map_cons]
 have qH:(s:ℝ)*
   (((P.aS.ag (N.face j).val).filter (b5 m L)).length:ℝ)=
   ((v.map f).length:ℝ)+(t:ℝ):=by
  rw[←R.bs,List.length_map,List.length_map]
  exact time
 apply Subtype.ext
 rw[←T.a8,T.tp,T.bd]
 have he:=(S.dw (N.face j).val (N.face j).property).df (f p)
  (u.map f) (v.map f) kh t s qH
 dsimp only[f]at he
 rw[←R.aP,P.cL]at he
 refine(S.mB (N.face j).val (N.face j).property _).trans (congrArg S.bj ?_)
 simpa only[iG,ab.bK.bt.ai,Equiv.apply_symm_apply]using he
lemma mC (eq:F.card=L.card)
  (iX:∀j,(w j).Nodup)(mem:∀j p,p∈w j↔N.X.ax p=j)
  (order:∀j p (u v:List (Fin N.ag)),
    w j=u++p::v→N.W.next p=(v++u).getLast?.getD p)
  (cA:∀a:N.cj.lJ,
    S.bh (P.ch F L h (m.c5 (m.X.aH (N.eB a))))=
     N.cj.c5 (N.X.aH a)):
  Nonempty N.f5:=by
 obtain⟨T⟩:=S.wE N.face N.ai
 let t:=jJ N.cj w iX mem T.aw T.pt T.b T.b8 T.a8 T.bF
  (R.gq T) ((P.aS.cW.m7 F L h eq).qM
    N.face N.ai R.rx)
 exact⟨⟨t,cA,R.de,R.iE,R.bs,order,T.tp,T.bd⟩⟩
end aa.ak.al.aX.cr.iI
namespace aa.ak.al.aX
open Set Topology ab.Topology
variable{m:ak.{u}}{P:al m}{F:Finset (Fin m.aA)}{L:Finset (Fin m.aq)}{h:aR m.X F L}{S:P.aX F L h}
namespace iJ
variable(C:S.iJ)(cF:∀j,j∉F→bc.bX m.X L (P.aS.cW.bs j)≠[])(gr:∃j,j∉F)
include gr cF in
lemma eR:Function.Surjective C.aV.aH:=by
 obtain⟨j,hj⟩:=gr
 obtain⟨p,_⟩:=(C.da cF).bS.cu (C.face.symm ⟨j,hj⟩)
 exact C.aV.dL S.sf S.jW ((C.en cF).bY p 0).1
def mD:S.cr where
 dO:=C.dO
 n5:=C.d
 aq:=C.b
 bg:=C.v
 bd:=C.e
 aA:=C.j
 ag:=C.r
 X:=(C.en cF).i8.eV
 W:=(C.en cF).i8.bs
 qx:=(C.en cF).i8.qx
 aw:=(C.en cF).i8.aw
 edge:=C.edge
 face:=C.face
 ai:=C.ai
 aW:=C.aW
 aI:=(C.en cF).aq
 ax:=C.lX
 k7 _:=rfl
 eR _:=C.eR cF gr
lemma uf:(C.mD cF gr).iI (C.da cF).aO where
 de:=(C.en cF).de
 iE:=(C.en cF).iE
 bs:=(C.da cF).map
lemma mC (eq:F.card=L.card):
  Nonempty (C.mD cF gr).f5:=by
 let T:=C.da cF
 refine(C.uf cF gr).mC eq T.iX T.bS.mem T.bS.order ?_
 intro a
 let x:m.lJ:=((C.edge a.1).val,a.2)
 have st:=S.bD x (C.edge a.1).property 0
 rw[P.aN.cA]at st
 exact st.symm.trans (C.aV.cA a)
end iJ
lemma iB(S:P.aX F L h)
  (eq:F.card=L.card)
  (cF:∀j,j∉F→bc.bX m.X L (P.aS.cW.bs j)≠[])
  (gr:∃j,j∉F):∃N:S.cr,Nonempty N.f5:=by
 obtain⟨C⟩:=S.ue
 exact⟨C.mD cF gr,C.mC cF gr eq⟩
end aa.ak.al.aX
namespace aa.ak.al
open Set Topology ab.Topology
open scoped unitInterval
open ab.Topology.aU.SI
variable{m:ak.{u}}(P:al m)
private lemma iY(k3:m.dJ)(v:aB.aH m.aN.carrier):
  m.f (aB.point (X:=m.aN.carrier) v).val=P.aS.aj.pt.val:=by
 obtain⟨w,rfl⟩:=m.dO.surjective v
 exact P.lL k3 w
include P in
lemma kx(F:Finset (Fin m.aA))(L:Finset (Fin m.aq))
  (h:aR m.X F L)(k3:m.dJ)(z:m.t6)
  (s8:ContractibleSpace (P.aS.aj.bR F L)):∃j,j∉F:=by
 classical
 by_contra hn
 have vf:∀j,j∈F:=fun j=>Classical.byContradiction fun hj=>hn ⟨j,hj⟩
 let:CWComplex.Finite (univ:Set m.aN.carrier):=bU _ m.sf
 let:=m.sc
 let:=m.aN.cb
 let U (e:Fin m.bd):=RelCWComplex.openCell (C:=(univ:Set m.aN.carrier))
  1 (P.aN.edge e)
 let s:=Finset.univ.filter (fun e=>¬m.aw.oD e)
 apply k3
 apply mq U s s8 m.f
 ·intro x hx
  obtain⟨⟨n,i⟩,hi⟩:=aU.jf x
  have ho:x∈RelCWComplex.openCell (C:=(univ:Set m.aN.carrier)) n i:=by
   rw[aU.gD]
   exact hi
  match n with
  | 0=>
   obtain⟨w,_,rfl⟩:=ho
   rw[Subsingleton.elim w 0]at hx
   exact(hx (Or.inl (Or.inl (P.iY k3 i)))).elim
  | 1=>
   obtain⟨e,rfl⟩:=P.aN.edge.surjective i
   refine⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,ho⟩
   rintro⟨p,t,ht,rfl⟩
   apply hx
   apply(P.c7 F L h (m.aw.cq p t) ho).mpr
   rw[m.aw.de p t ht]
   exact h (m.X.ax p) (vf _) _ p ((m.W.eN _ p).mpr rfl) rfl
  | 2=>
   obtain⟨j,rfl⟩:=P.face.surjective i
   exact(hx ((P.c8 F L h j ho).mpr (vf _))).elim
  | k+3=>exact((m.aN.la (k+3) (by omega)).false i).elim
 ·intro e he
  have va:=(Finset.mem_filter.mp he).2
  have uF (j:RelCWComplex.cell (univ:Set m.aN.carrier) 2):
    Disjoint (RelCWComplex.cellFrontier 2 j) (U e):=
   Classical.byContradiction fun u3=>va (P.aN.mv j e u3)
  let p:=(c1 (aB.aV m.aN.carrier)).comp (aB.ba (X:=m.aN.carrier) (P.aN.edge e))
  obtain⟨x,hx⟩:=z
  have wF:=aB.k1 (X:=m.aN.carrier) m.aN.la (P.aN.edge e) uF
  obtain⟨q,b⟩:=wF.u1 (aT.lift x hx)
  have bW (t:I) (ht:t=0∨t=1):
    m.f (p t)∈P.aS.aj.bR F L:=by
   obtain⟨v,hv⟩:=aB.bW (X:=m.aN.carrier) (P.aN.edge e) t ht
   exact Or.inl (Or.inl ((congrArg (fun a:aB.aV m.aN.carrier=>m.f a.val) hv).trans
    (P.iY k3 v)))
  exact⟨aB.kY (X:=m.aN.carrier) m.aN.la (P.aN.edge e) uF,p,q,b,
   bW 0 (.inl rfl),bW 1 (.inr rfl),fun _ hy vM=>vM hy⟩
include P in
lemma qS(k3:m.dJ)(z:m.t6):Nonempty (Fin m.aA):=by
 let S:=P.aS.aj.bR ∅ ∅
 let x:S:=⟨_,Or.inl (Or.inl rfl)⟩
 have eq:ContinuousMap.id S=ContinuousMap.const _ x:=by
  apply ContinuousMap.ext
  rintro⟨y,hy⟩
  apply Subtype.ext
  rcases hy with(rfl|⟨l,_⟩)|⟨j,_⟩
  ·rfl
  ·exact(Finset.notMem_empty _ l.property).elim
  ·exact(Finset.notMem_empty _ j.property).elim
 have s8:ContractibleSpace S:=
  (contractible_iff_id_nullhomotopic _).mpr ⟨x,by rw[eq]⟩
 obtain⟨j,_⟩:=P.kx ∅ ∅ (by intro j hj;simp at hj) k3 z s8
 exact⟨j⟩
end aa.ak.al
namespace aa
open Topology ab.Topology
open dz.af.aQ
open scoped unitInterval
namespace ay
open ab.Topology.aU.SI
variable{V E:Type}{v:E×Bool→V}
structure qT (G:ay.{u} V E v){J:Type}(r:J→C(aT.S,G.bn))where
 bI:aU.{u}
 finite:CWComplex.Finite bI.carrier
 aw:ar bI.carrier J 2
 a7:G.bn≃ₜ aw.aL
 bg:V≃RelCWComplex.cell bI.carrier 0
 bd:E≃RelCWComplex.cell bI.carrier 1
 aA:J≃RelCWComplex.cell bI.carrier 2
 attach:∀j z,dv.attach aw j z=a7 (r j z)
 point:∀i,(aB.point (bg i)).val=(a7 (G.point i)).val
 ba:∀e t,(aB.ba (bd e) t).val=(a7 (G.ba e t)).val
 ah:∀j z,ak.al.ah bI (aA j) z=aw.ah j z
end ay
end aa
namespace aa.ay
open Set Topology
open scoped unitInterval
variable{V E:Type}{v:E×Bool→V}(G:ay.{u} V E v)[Finite V][Finite E]{Y:Type*}[TopologicalSpace Y]
lemma fu(p:V→Y)(q:E→C(I,Y))
  (zero:∀e,q e 0=p (v (e,true)))(one:∀e,q e 1=p (v (e,false))):
  ∃f:C(G.bn,Y),(∀i,f (G.point i)=p i)∧∀e t,f (G.ba e t)=q e t:=by
 let:TopologicalSpace V:=⊥
 let:DiscreteTopology V:=⟨rfl⟩
 let d:C(V⊕(Σ _:E,I),G.bn):=
  ⟨Sum.elim G.point (fun z=>G.ba z.1 z.2),
    continuous_sum_dom.mpr ⟨continuous_of_discreteTopology,
     continuous_sigma fun e=>(G.ba e).continuous⟩⟩
 let u:C(V⊕(Σ _:E,I),Y):=
  ⟨Sum.elim p (fun z=>q z.1 z.2),
    continuous_sum_dom.mpr ⟨continuous_of_discreteTopology,
     continuous_sigma fun e=>(q e).continuous⟩⟩
 have hd:IsQuotientMap d:=by
  refine IsQuotientMap.of_surjective_continuous ?_ d.continuous
  intro x
  rcases G.a0 x with⟨i,rfl⟩|⟨e,t,rfl⟩
  ·exact⟨.inl i,rfl⟩
  ·exact⟨.inr ⟨e,t⟩,rfl⟩
 have a7 (z i) (hz:d z=G.point i):u z=p i:=by
  rcases z with j|⟨e,t⟩
  ·exact congrArg p (G.mi hz)
  rcases G.fC e t i hz with rfl|rfl
  ·exact(zero e).trans (congrArg p (G.mi ((G.zero e).symm.trans hz)))
  ·exact(one e).trans (congrArg p (G.mi ((G.one e).symm.trans hz)))
 have ip:Function.FactorsThrough u d:=by
  intro z w he
  by_cases h:∃i,d z=G.point i
  ·obtain⟨i,hi⟩:=h
   exact(a7 z i hi).trans (a7 w i (he.symm.trans hi)).symm
  rcases z with i|⟨e,s⟩
  ·exact(h ⟨i,rfl⟩).elim
  rcases w with j|⟨f,t⟩
  ·exact(h ⟨j,he⟩).elim
  have uX:s≠0:=by rintro rfl;exact h ⟨_,G.zero e⟩
  have uY:s≠1:=by rintro rfl;exact h ⟨_,G.one e⟩
  obtain⟨rfl,rfl⟩:=G.oB e f s t uX uY he
  rfl
 exact⟨hd.lift u ip,fun i=>DFunLike.congr_fun (hd.lift_comp u ip) (.inl i),
  fun e t=>DFunLike.congr_fun (hd.lift_comp u ip) (.inr ⟨e,t⟩)⟩
end aa.ay
namespace aa
open Topology ab.Topology
open dz.af.aQ
open scoped unitInterval
def ea.ai{L:Type}(a:L×Bool):FreeGroup L:=
 if a.2 then FreeGroup.of a.1 else(FreeGroup.of a.1)⁻¹
structure ep(J L:Type)(w:J→List (L×Bool))where
 bI:aU.{u}
 finite:CWComplex.Finite bI.carrier
 aw:ar bI.carrier J 2
 pt:aw.aL
 b:au.b3 L pt
 b8:J→Path pt pt
 a8:∀j s,aw.ah j (au.aC s 0)=(b8 j s).val
 bF:∀j s r,s=0∨s=1∨r=1→aw.ah j (au.aC s r)=pt.val
 gq:∀j a u v,w j=u++a::v→∀t s:I,
  (s:ℝ)*((w j).length:ℝ)=(v.length:ℝ)+(t:ℝ)→
  b8 j s=b.edge a.1 (if a.2 then t else unitInterval.symm t)
end aa
namespace aa
open Set Topology ab.Topology
open dz.af.aK dz.af.aQ
open scoped unitInterval
open ab.Topology.aU.SI
variable{V E L J R K:Type}
structure ea(V E L J R K:Type)where
 aH:E×Bool→V
 aI:E×Bool→L×Bool
 aD:R→L×Bool
 bY:R→ℕ→E×Bool
 ax:R→J
 k:J→ℕ
 face:(Σ j,Fin (k j))≃K
 w:J→List R
 bS:dt w ax
 iX:∀j,(w j).Nodup
 cy:∀j,0<k j
 b4:∀e b,aI (e,!b)=((aI (e,b)).1,!(aI (e,b)).2)
 df:∀p t,t<k (ax p)→aI (bY p t)=aD p
 qv:∀p t,t<k (ax p)→
  aH (cN (bY p t))=aH (bY (bS.next p) t)
 dL:Function.Surjective (fun e=>(aI (e,true)).1)
namespace ea
variable(W:ea V E L J R K)
def aO(j:J):=(W.w j).map W.aD
def bD(G:ay.{u} V E W.aH)(a:E×Bool)(t:I):=
 G.ba a.1 (if a.2 then t else unitInterval.symm t)
structure rT where
 G:ay.{u} V E W.aH
 r:K→C(aT.S,G.bn)
 A:G.qT r
 B:ep.{u} J L W.aO
 f:C(A.bI.carrier,B.bI.carrier)
 dL:Function.Surjective f
 edge:∀a t,f (A.a7 (W.bD G a t)).val=
  (B.b.edge (W.aI a).1 (if(W.aI a).2 then t else unitInterval.symm t)).val
 dw:∀j z,f (A.aw.ah (W.face j) z)=B.aw.ah j.1 z
 a8:∀j (k:Fin (W.k j)) p u v,W.w j=u++p::v→∀t s:I,
  (s:ℝ)*((W.w j).length:ℝ)=(v.length:ℝ)+(t:ℝ)→
  A.aw.ah (W.face ⟨j,k⟩) (au.aC s 0)=(A.a7 (W.bD G (W.bY p k.val) t)).val
 bF:∀i s t,s=0∨s=1∨t=1→
  A.aw.ah i (au.aC s t)=A.aw.ah i (au.aC 0 0)
end ea
end aa
namespace aa.ak.al
open Set Topology ab.Topology
open dz.af.aQ
open scoped unitInterval
open ab.Topology.aU.SI
variable{m:ak.{u}}(P:al m)
lemma mV(x:aB.aV m.aN.carrier):m.f x.val∈P.aS.aw.aL:=by
 have tu (a:m.lJ) (t:I):m.f (m.bD P.aN.edge a t)∈P.aS.aw.aL:=by
  rw[P.aN.df,P.cL]
  exact Subtype.property _
 rcases aB.a0 x with⟨v,rfl⟩|⟨e,t,rfl⟩
 ·by_cases he:Nonempty (Fin m.bd)
  ·let:CWComplex.Finite (univ:Set m.aN.carrier):=bU _ m.sf
   let:=m.sc
   obtain⟨g,b,hg⟩:=aB.fT (X:=m.aN.carrier)
    m.aN.la (P.aN.edge he.some) v
   obtain⟨i,rfl⟩:=P.aN.edge.surjective g
   rw[←hg]
   exact tu (i,b) 0
  ·obtain⟨y|⟨j,z⟩,hy⟩:=P.aS.aw.aG.surjective (m.f (aB.point v).val)
   ·rw[←hy]
    exact y.property
   ·obtain⟨p,_⟩:=m.W.cu j
    exact(he ⟨(m.aw.cq p 0).1⟩).elim
 ·obtain⟨i,rfl⟩:=P.aN.edge.surjective e
  exact tu (i,true) t
lemma oO(x:m.aN.carrier):
  x∈aB.aV m.aN.carrier↔m.f x∈P.aS.aw.aL:=by
 refine⟨fun hx=>P.mV ⟨x,hx⟩,?_⟩
 let a:=a4 (X:=m.aN.carrier) 2 m.aN.la
 obtain⟨y|⟨i,z⟩,rfl⟩:=a.aG.surjective x
 ·exact fun _=>y.property
 obtain⟨j,rfl⟩:=P.face.surjective i
 change m.f (m.cd (P.face j) z)∈P.aS.aw.aL→_
 rw[P.j9]
 intro hx
 rcases (ar.bz z).lt_or_eq with hi|hb
 ·exact(P.aS.aw.bJ _ _ hi hx).elim
 ·exact a.boundary _ _ hb
def qU:C(aB.aV m.aN.carrier,P.aS.aw.aL):=
 ⟨fun x=>⟨m.f x.val,P.mV x⟩,
   (m.f.continuous.comp continuous_subtype_val).subtype_mk _⟩
lemma pP(x:aB.aV m.aN.carrier):
  (P.qU x).val=m.f x.val:=rfl
lemma oP:Function.Surjective P.qU:=by
 intro y
 obtain⟨x,hx⟩:=m.dL y.val
 exact⟨⟨x,(P.oO x).mpr (hx.symm▸y.property)⟩,Subtype.ext hx⟩
end aa.ak.al
namespace aa.ak
open Finset Topology ab.Topology
open scoped unitInterval
open ab.Topology.aU.SI
lemma al.pQ{m:ak.{u}}(P:al m)(e:Fin m.bd):
  Function.Surjective (fun a=>m.X.ai (m.X.aI (a,true))):=by
 intro l
 let b:=P.aS.aj.b
 let r:I:=⟨1/2,by constructor<;>norm_num⟩
 have fC:b.edge l r≠P.aS.aj.pt:=by
  intro he
  rcases b.fC l r he with h|h<;>
   have hh:=congrArg Subtype.val h<;>norm_num[r]at hh
 obtain⟨x,hx⟩:=P.oP (b.edge l r)
 have wG:∃(a:m.lJ) (t:I),x.val=m.bD P.aN.edge a t:=by
  rcases aB.a0 x with⟨v,hv⟩|⟨g,t,hg⟩
  ·let:CWComplex.Finite (Set.univ:Set m.aN.carrier):=bU _ m.sf
   let:=m.sc
   obtain⟨g,d,hd⟩:=aB.fT (X:=m.aN.carrier)
    m.aN.la (P.aN.edge e) v
   obtain⟨a,rfl⟩:=P.aN.edge.surjective g
   exact⟨(a,d),0,(congrArg Subtype.val hv).trans hd.symm⟩
  ·obtain⟨a,rfl⟩:=P.aN.edge.surjective g
   exact⟨(a,true),t,congrArg Subtype.val hg⟩
 obtain⟨a,t,ht⟩:=wG
 have he:=congrArg Subtype.val hx
 rw[P.pP,ht,P.aN.df,P.cL]at he
 exact⟨a.1,(m.jI a).trans
  (b.bG l _ r _ fC (Subtype.ext he.symm)).1.symm⟩
end aa.ak
namespace aa
open Set Topology
open scoped unitInterval
variable{α X:Type*}[TopologicalSpace X]
private def rA(n:ℕ)(f:C(I×I,X)):C(I×ℝ,X):=
 f.comp ⟨fun z=>(z.1,projIcc 0 1 zero_le_one (z.2-n)),
  continuous_fst.prodMk (continuous_projIcc.comp (continuous_snd.sub continuous_const))⟩
private lemma jL(n:ℕ)(f:C(I×I,X))(t r:I):
  rA n f (t,(n:ℝ)+(r:ℝ))=f (t,r):=by
 change f (t,projIcc 0 1 zero_le_one ((n:ℝ)+(r:ℝ)-n))=_
 rw[add_sub_cancel_left,projIcc_of_mem _ r.property]
private lemma rB(l:List α)(ne:l≠[])(f:α→C(I×I,X))
  (oI:∀(u:List α) (p q:α) (v:List α),l=u++q::p::v→
    ∀t:I,f p (t,1)=f q (t,0)):
  ∃h:C(I×ℝ,X),∀(u:List α) (p:α) (v:List α),l=u++p::v→
   ∀t r:I,h (t,(v.length:ℝ)+(r:ℝ))=f p (t,r):=by
 induction l with
 | nil=>exact(ne rfl).elim
 | cons a l ih=>
  cases l with
  | nil=>
   refine⟨rA 0 (f a),?_⟩
   intro u p v aO t r
   cases u with
   | nil=>
    obtain⟨rfl,rfl⟩:=List.cons.inj aO
    exact jL _ _ _ _
   | cons x u=>simp at aO
  | cons b l=>
   obtain⟨h,hh⟩:=ih (by simp) (fun u p q v aO=>
    oI (a::u) p q v (congrArg (List.cons a) aO))
   let n:=(b::l).length
   let g:=rA n (f a)
   have vN (z:I×ℝ) (hz:z.2=n):h z=g z:=by
    rcases z with⟨t,s⟩
    change s=n at hz
    subst s
    have left:h (t,(n:ℝ))=f b (t,1):=by
     simpa only[n,List.length_cons,Nat.cast_succ,Set.Icc.coe_one]using
      hh [] b l rfl t 1
    have right:g (t,(n:ℝ))=f a (t,0):=by
     simpa only[Set.Icc.coe_zero,add_zero]using jL n (f a) t 0
    exact left.trans ((oI [] b a l rfl t).trans right.symm)
   let k:C(I×ℝ,X):=⟨fun z=>if z.2≤(n:ℝ)then h z else g z,
    h.continuous.if_le g.continuous continuous_snd continuous_const vN⟩
   refine⟨k,?_⟩
   intro u p v aO t r
   cases u with
   | nil=>
    obtain⟨rfl,rfl⟩:=List.cons.inj aO
    let z:=(t,(n:ℝ)+(r:ℝ))
    have bound:(n:ℝ)≤z.2:=le_add_of_nonneg_right r.property.1
    change(if z.2≤(n:ℝ)then h z else g z)=_
    rw[←jL n (f a) t r]
    split
    ·rename_i uR
     exact vN z (le_antisymm uR bound)
    ·rfl
   | cons x u=>
    have su:b::l=u++p::v:=(List.cons.inj aO).2
    have hn:v.length+1≤n:=by
     change v.length+1≤(b::l).length
     rw[su,List.length_append,List.length_cons]
     omega
    have bound:(v.length:ℝ)+(r:ℝ)≤n:=
     (add_le_add_right r.property.2 _).trans (by exact_mod_cast hn)
    change(if(v.length:ℝ)+(r:ℝ)≤n then h _ else g _)=_
    rw[if_pos bound]
    exact hh u p v su t r
lemma ky(l:List α)(ne:l≠[])(f:α→C(I×I,X))
  (oI:∀(u:List α) (p q:α) (v:List α),l=u++q::p::v→
    ∀t:I,f p (t,1)=f q (t,0)):
  ∃h:C(I×I,X),∀(u:List α) (p:α) (v:List α),l=u++p::v→
   ∀t s r:I,(s:ℝ)*(l.length:ℝ)=(v.length:ℝ)+(r:ℝ)→
    h (t,s)=f p (t,r):=by
 obtain⟨h,hh⟩:=rB l ne f oI
 refine⟨h.comp ⟨fun z=>(z.1,(z.2:ℝ)*(l.length:ℝ)),
  continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).mul continuous_const)⟩,?_⟩
 intro u p v aO t s r time
 change h (t,(s:ℝ)*(l.length:ℝ))=_
 rw[time]
 exact hh u p v aO t r
end aa
namespace aa
open Set Topology
open scoped unitInterval
namespace ep
open au
variable{J L:Type}{G:Type*}[TopologicalSpace G]{x:G}(b:b3 L x)(w:J→List (L×Bool))
def eX(a:L×Bool):Path x x:=
 if a.2 then b.edge a.1 else(b.edge a.1).symm
lemma gs (a:L×Bool)(t:I):
  eX b a t=b.edge a.1 (if a.2 then t else unitInterval.symm t):=by
 unfold eX
 split<;>rfl
def vb(p:J→Path x x):Prop:=
 ∀j a u v,w j=u++a::v→∀t s:I,
  (s:ℝ)*((w j).length:ℝ)=(v.length:ℝ)+(t:ℝ)→
  p j s=b.edge a.1 (if a.2 then t else unitInterval.symm t)
lemma n1(ne:∀j,w j≠[]):∃p,vb b w p:=by
 let f (a:L×Bool):C(I×I,G):=
  ⟨fun z=>eX b a z.2,(eX b a).continuous.comp continuous_snd⟩
 have oI (j:J) (u:List (L×Bool)) (a c:L×Bool) (v:List (L×Bool))
   (_:w j=u++c::a::v) (t:I):f a (t,1)=f c (t,0):=
  (eX b a).target.trans (eX b c).source.symm
 choose h val using fun j=>ky (w j) (ne j) f (oI j)
 have first (j:J):h j (0,0)=x:=by
  let a:=(w j).getLast (ne j)
  have hw:w j=(w j).dropLast++a::[]:=
   (List.dropLast_append_getLast (ne j)).symm
  rw[val j _ _ _ hw 0 0 0 (by simp)]
  exact(eX b a).source
 have rW (j:J):h j (0,1)=x:=by
  obtain⟨a,v,hw⟩:=List.exists_cons_of_ne_nil (ne j)
  rw[val j [] a v hw 0 1 1 (by simp[hw])]
  exact(eX b a).target
 let p (j:J):Path x x:=⟨⟨fun s=>h j (0,s),(h j).continuous.comp
  (continuous_const.prodMk continuous_id)⟩,first j,rW j⟩
 exact⟨p,fun j a u v hw t s ht=>(val j u a v hw 0 s t ht).trans (gs b a t)⟩
variable(p:J→Path x x)
def qV(j:J):C(I×I,G):=
 ⟨fun z=>p j z.2,(p j).continuous.comp continuous_snd⟩
lemma closed(j:J)(t:I):qV p j (t,1)=qV p j (t,0):=
 (p j).target.trans (p j).source.symm
def vj(j:J):C(aT.S,G):=nT (qV p) (closed p) j
end ep
end aa
namespace aa.lY
open Set Metric Topology ab.cR
variable{G J:Type u}[TopologicalSpace G]
structure dZ(r:J→C(aT.S,G))where
 bn:Type u
 [q3:TopologicalSpace bn]
 [lD:CompactSpace bn]
 [g9:T2Space bn]
 c1:C(G,bn)
 injective:Function.Injective c1
 dw:J→C(aE 2,bn)
 boundary:∀j s,dw j (av 2 s)=c1 (r j s)
 fD:∀j (z:aE 2), ‖z.val‖ <1→∀g,dw j z≠c1 g
 unique:∀j (z:aE 2), ‖z.val‖ <1→∀k w,dw j z=dw k w→j=k∧z=w
 a0:∀x,(∃g,c1 g=x)∨∃j z,dw j z=x
instance dZ.iT{r:J→C(aT.S,G)}(A:dZ r):TopologicalSpace A.bn:=A.q3
instance dZ.iC{r:J→C(aT.S,G)}(A:dZ r):CompactSpace A.bn:=A.lD
instance dZ.iH{r:J→C(aT.S,G)}(A:dZ r):T2Space A.bn:=A.g9
namespace tv
abbrev kn (G J:Type u):=G⊕Σ _:J,aE 2
abbrev s4 (G J:Type u):=G⊕Σ _:J,aT.S
def sN:C(s4 G J,kn G J):=
 ⟨Sum.elim Sum.inl (fun p=> .inr ⟨p.1,av 2 p.2⟩),
  continuous_sum_dom.mpr ⟨continuous_inl,continuous_sigma fun _=>
   continuous_inr.comp (continuous_sigmaMk.comp (av 2).continuous)⟩⟩
lemma kz:Function.Injective (sN (G:=G) (J:=J)):=by
 rintro(g|⟨j,s⟩) (h|⟨k,t⟩) he
 ·exact congrArg Sum.inl (Sum.inl.inj he)
 ·cases he
 ·cases he
 ·obtain⟨rfl,xq⟩:=Sigma.mk.inj (Sum.inr.inj he)
  have wH:av 2 s=av 2 t:=eq_of_heq xq
  have hs:s=t:=Subtype.ext (congrArg (fun z:aE 2=>z.val) wH)
  rw[hs]
variable(r:J→C(aT.S,G))
def mW:C(s4 G J,G):=
 ⟨Sum.elim id (fun p=>r p.1 p.2),
   continuous_sum_dom.mpr ⟨continuous_id,continuous_sigma fun j=>(r j).continuous⟩⟩
def tK(x y:kn G J):Prop:=
 x=y∨∃a b:s4 G J,sN a=x∧sN b=y∧mW r a=mW r b
lemma ta:Equivalence (tK r) where
 refl _:= .inl rfl
 symm:=by
  rintro x y (rfl|⟨a,b,rfl,rfl,he⟩)
  ·exact .inl rfl
  ·exact .inr ⟨b,a,rfl,rfl,he.symm⟩
 trans:=by
  rintro x y z (rfl|⟨a,b,rfl,rfl,he⟩) hc
  ·exact hc
  rcases hc with rfl|⟨c,d,hc,rfl,hd⟩
  ·exact .inr ⟨a,b,rfl,rfl,he⟩
  obtain rfl:=kz hc
  exact .inr ⟨a,d,rfl,rfl,he.trans hd⟩
variable[CompactSpace G][T2Space G][Finite J]
lemma closed:IsClosed {z:kn G J×kn G J | tK r z.1 z.2}:=by
 let f:s4 G J×s4 G J→kn G J×kn G J:=fun v=>(sN v.1,sN v.2)
 have hf:Continuous f:=(sN.continuous.comp continuous_fst).prodMk
  (sN.continuous.comp continuous_snd)
 let K:={v:s4 G J×s4 G J | mW r v.1=mW r v.2}
 have hk:IsClosed K:=isClosed_eq ((mW r).continuous.comp continuous_fst)
  ((mW r).continuous.comp continuous_snd)
 have he:{z:kn G J×kn G J | tK r z.1 z.2}=
   {z | z.1=z.2}∪f '' K:=by
  ext ⟨x,y⟩
  constructor
  ·rintro(h|⟨a,b,rfl,rfl,h⟩)
   ·exact .inl h
   ·exact .inr ⟨(a,b),h,rfl⟩
  ·rintro(h|⟨⟨a,b⟩,rI,wY⟩)
   ·exact .inl h
   ·exact .inr ⟨a,b,congrArg Prod.fst wY,congrArg Prod.snd wY,rI⟩
 rw[he]
 exact(isClosed_eq continuous_fst continuous_snd).union (hk.isCompact.image hf).isClosed
omit [CompactSpace G] [T2Space G] [Finite J]in
lemma bJ{j:J}{z:aE 2}(hz: ‖z.val‖ <1){y:kn G J}
  (h:tK r (.inr ⟨j,z⟩) y):(.inr ⟨j,z⟩:kn G J)=y:=by
 rcases h with he|⟨a,b,he,_⟩
 ·exact he
 rcases a with g|⟨k,s⟩
 ·cases he
 obtain⟨rfl,hs⟩:=Sigma.mk.inj (Sum.inr.inj he)
 have eq:av 2 s=z:=eq_of_heq hs
 rw[←eq]at hz
 have vO: ‖s.val‖ =1:=by simpa only[mem_sphere,dist_zero_right]using s.property
 exact False.elim (hz.ne vO)
omit [CompactSpace G] [T2Space G] [Finite J]in
lemma qW{a:s4 G J}{g:G}(h:sN a= .inl g):mW r a=g:=
 congrArg (mW r) (kz (show sN a=sN (.inl g:s4 G J)from h))
def es:dZ r:=by
 let p:=bu.ez (tK r) (ta r) (closed r)
 refine
  { bn := p.bn
    c1:=⟨fun g=>p.bf (.inl g),p.bf.continuous.comp continuous_inl⟩
    injective:= ?_
    dw:=fun j=>⟨fun z=>p.bf (.inr ⟨j,z⟩),
     p.bf.continuous.comp (continuous_inr.comp continuous_sigmaMk)⟩
    boundary:= ?_
    fD:= ?_
    unique:= ?_
    a0:= ?_}
 ·intro g h he
  rcases (p.d9 _ _).mp he with he|⟨a,b,ha,hb,rI⟩
  ·exact Sum.inl.inj he
  ·exact(qW r ha).symm.trans (rI.trans (qW r hb))
 ·intro j s
  exact(p.d9 _ _).mpr (.inr ⟨.inr ⟨j,s⟩,.inl (r j s),rfl,rfl,rfl⟩)
 ·intro j z hz g he
  cases bJ r hz ((p.d9 _ _).mp he)
 ·intro j z hz k w he
  obtain⟨rfl,hw⟩:=Sigma.mk.inj (Sum.inr.inj (bJ r hz ((p.d9 _ _).mp he)))
  exact⟨rfl,eq_of_heq hw⟩
 ·intro x
  obtain⟨g|⟨j,z⟩,rfl⟩:=p.aG.surjective x
  ·exact .inl ⟨g,rfl⟩
  ·exact .inr ⟨j,z,rfl⟩
end tv
end aa.lY
namespace aa.ay
open Set Metric Topology
open dz.af.aK dz.af.aQ
open ab.cR (av)
open lY
variable{V E J:Type}{v:E×Bool→V}(G:ay.{u} V E v)(r:J→C(aT.S,G.bn))
abbrev gu [Finite J]:=
 tv.es (fun j:ULift.{u} J=>r j.down)
namespace k8
variable[Finite J]{X:Type u}[TopologicalSpace X][T2Space X](e:(G.gu r).bn≃ₜ X)
def c1:C(G.bn,X):=
 ⟨fun x=>e ((G.gu r).c1 x),e.continuous.comp (G.gu r).c1.continuous⟩
def dw(j:J):C(aE 2,X):=
 ⟨fun z=>e ((G.gu r).dw ⟨j⟩ z),e.continuous.comp ((G.gu r).dw ⟨j⟩).continuous⟩
omit [T2Space X]in
lemma vj(j:J)(z:aT.S):
  dw G r e j (av 2 z)=c1 G r e (r j z):=
 congrArg e ((G.gu r).boundary ⟨j⟩ z)
def aw:ar X J 2 where
 aL:=range (c1 G r e)
 c2:=(isCompact_range (c1 G r e).continuous).isClosed
 ah:=dw G r e
 boundary:=by
  intro j z hz
  let s:aT.S:=⟨z.val,by rwa[mem_sphere,dist_zero_right]⟩
  exact⟨r j s,(vj G r e j s).symm⟩
 bJ:=by
  rintro j z hz ⟨y,hy⟩
  exact(G.gu r).fD ⟨j⟩ z hz y (e.injective hy.symm)
 bG:=by
  intro j k z w hz _ he
  obtain⟨h,h'⟩:=(G.gu r).unique ⟨j⟩ z hz ⟨k⟩ w (e.injective he)
  exact⟨congrArg ULift.down h,h'⟩
 aG := by
  let:CompactSpace (range (c1 G r e)):=
   isCompact_iff_compactSpace.mp (isCompact_range (c1 G r e).continuous)
  refine IsQuotientMap.of_surjective_continuous ?_
   (continuous_sum_dom.mpr ⟨continuous_subtype_val,
       continuous_sigma fun j=>(dw G r e j).continuous⟩)
  intro y
  obtain⟨w,rfl⟩:=e.surjective y
  rcases (G.gu r).a0 w with⟨x,rfl⟩|⟨⟨j⟩,z,rfl⟩
  ·exact⟨.inl ⟨c1 G r e x,mem_range_self x⟩,rfl⟩
  ·exact⟨.inr ⟨j,z⟩,rfl⟩
def a7:G.bn≃ₜ (aw G r e).aL:=
 Continuous.homeoOfEquivCompactToT2
  (f:=Equiv.ofInjective (c1 G r e) (e.injective.comp (G.gu r).injective))
  ((c1 G r e).continuous.subtype_mk _)
lemma attach(j:J)(s:aT.S):
  dv.attach (aw G r e) j s=a7 G r e (r j s):=
 Subtype.ext (vj G r e j s)
end k8
end aa.ay
namespace aa.ay
open Set Topology ab.Topology
open dz.af.aK (aE ca)
open dz.af.aQ
open scoped unitInterval
open ab.Topology.aU.SI
variable{V E J:Type}{v:E×Bool→V}[Finite V][Finite E][Finite J]
namespace ao
variable{X:Type u}[TopologicalSpace X][T2Space X]{G:ay.{u} V E v}{a:ar X J 2}(m:rM G a)
lemma d5(n:ℕ)(i:Cell.{u} V E J n)(z:aE n):
  RelCWComplex.map (C:=(univ:Set (bI m).carrier)) n i z.val=
   eP m (cS m n i z):=by
 apply Subtype.ext
 exact(bL.du (bI m) n i z.val (mem_univ _)).trans
  (a2 m i z.val z.property)
end ao
lemma mX(G:ay.{u} V E v)(r:J→C(aT.S,G.bn)):Nonempty (G.qT r):=by
 let e:=Homeomorph.refl (G.gu r).bn
 let m:ao.rM G (k8.aw G r e):=⟨k8.a7 G r e⟩
 let h:=ao.eP m
 refine⟨{
  bI:=ao.bI m
  finite:=ao.mL m
  aw:=k8.aw G r h
  a7:=k8.a7 G r h
  bg:=ao.bg
  bd:=ao.bd
  aA:=ao.aA
  attach:=k8.attach G r h
  point:=fun i=>ao.d5 m 0 (.point i) (ca 0)
  ba:= ?_
  ah:=fun j z=>ao.d5 m 2 (.face j) z}⟩
 intro i t
 let z:=an.cT (fun _:Fin 1=>t)
 have ht:au.ao.time z=t:=congrFun
  (an.bP (fun _:Fin 1=>t)) 0
 refine(ao.d5 m 1 (.edge i) z).trans ?_
 exact congrArg (fun s=>(k8.a7 G r h (G.ba i s)).val) ht
end aa.ay
namespace aa
open Set Topology ab.Topology
open scoped unitInterval
private def ay.nv{L:Type}[Finite L]
  (G:ay.{u} Unit L (fun _=>()))
  {X:Type u}[TopologicalSpace X][T2Space X](h:G.bn≃ₜ X):
  au.b3 L (h (G.point ())) where
 edge l:=⟨⟨h∘G.ba l,h.continuous.comp (G.ba l).continuous⟩,
  congrArg h (G.zero l),congrArg h (G.one l)⟩
 aG := by
  refine IsQuotientMap.of_surjective_continuous ?_
   (continuous_sum_dom.mpr ⟨continuous_const,continuous_sigma fun l=>
       h.continuous.comp (G.ba l).continuous⟩)
  intro x
  obtain⟨y,rfl⟩:=h.surjective x
  rcases G.a0 y with⟨⟨⟩,rfl⟩|⟨l,t,rfl⟩
  ·exact⟨.inl (),rfl⟩
  ·exact⟨.inr ⟨l,t⟩,rfl⟩
 fC l t e:=G.fC l t () (h.injective e)
 bG l k s t ne e:=G.oB l k s t
  (by rintro rfl;exact ne (congrArg h (G.zero l)))
  (by rintro rfl;exact ne (congrArg h (G.one l))) (h.injective e)
open ep in
lemma tw{J L:Type}[Finite J][Finite L](w:J→List (L×Bool))
  (ne:∀j,w j≠[]):Nonempty (ep.{u} J L w):=by
 obtain⟨G⟩:=nV.{u} (fun _:L×Bool=>())
 obtain⟨p,hp⟩:=n1 (G.nv (Homeomorph.refl _)) w ne
 obtain⟨A⟩:=G.mX (vj p)
 let q (j:J):=(p j).map A.a7.continuous
 refine⟨⟨A.bI,A.finite,A.aw,_,G.nv A.a7,q,?_,?_,?_⟩⟩
 ·intro j s
  let z:aT.S:=⟨_,fX s 0 (.inr (.inr (.inr rfl)))⟩
  exact congrArg Subtype.val ((A.attach j z).trans
   (congrArg A.a7 (gQ (qV p) (closed p) j s z rfl)))
 ·intro j s r eu
  let z:aT.S:=⟨_,fX s r (eu.imp_right fun h=>h.imp_right Or.inl)⟩
  exact congrArg Subtype.val ((A.attach j z).trans (congrArg A.a7
   ((ir (qV p) (closed p) j s r z rfl eu).trans (p j).source)))
 ·exact fun j l u v hw t s ht=>congrArg A.a7 (hp j l u v hw t s ht)
end aa
namespace aa.ea
open Set Topology
open scoped unitInterval
variable{V E L J R K:Type}(W:ea V E L J R K)
lemma oQ(j:J):W.aO j≠[]:=by
 obtain⟨p,hp⟩:=W.bS.cu j
 exact List.ne_nil_of_mem (List.mem_map.mpr ⟨p,(W.bS.mem j p).mpr hp,rfl⟩)
lemma gU(B:ep.{u} J L W.aO)(j:J)(p:R)
  (u v:List R)(hw:W.w j=u++p::v)(t s:I)
  (ht:(s:ℝ)*((W.w j).length:ℝ)=(v.length:ℝ)+(t:ℝ)):
  B.b8 j s=B.b.edge (W.aD p).1
   (if(W.aD p).2 then t else unitInterval.symm t):=by
 refine B.gq j (W.aD p) (u.map W.aD) (v.map W.aD) ?_ t s ?_
 ·rw[aO,hw,List.map_append,List.map_cons]
 ·rwa[aO,List.length_map,List.length_map]
lemma pR[Finite V][Finite E][Nonempty V]
  (G:ay.{u} V E W.aH)(B:ep.{u} J L W.aO):
  ∃f:C(G.bn,B.aw.aL),Function.Surjective f∧(∀i,f (G.point i)=B.pt)∧
   ∀a t,f (W.bD G a t)=
    B.b.edge (W.aI a).1 (if(W.aI a).2 then t else unitInterval.symm t):=by
 let p (e:E):=ep.eX B.b (W.aI (e,true))
 obtain⟨f,pt,edge⟩:=G.fu (fun _=>B.pt) (fun e=>(p e).toContinuousMap)
  (fun e=>(p e).source) (fun e=>(p e).target)
 have qF (a:E×Bool) (t:I):f (W.bD G a t)=
   B.b.edge (W.aI a).1 (if(W.aI a).2 then t else unitInterval.symm t):=by
  rcases a with⟨e,_|_⟩
  ·change f (G.ba e (unitInterval.symm t))=
    B.b.edge (W.aI (e,false)).1
     (if(W.aI (e,false)).2 then t else unitInterval.symm t)
   have inv:W.aI (e,false)=((W.aI (e,true)).1,!(W.aI (e,true)).2):=
    W.b4 e true
   refine(edge e _).trans ((ep.gs B.b _ _).trans ?_)
   rw[inv]
   cases (W.aI (e,true)).2<;>simp
  ·exact(edge e t).trans (ep.gs B.b _ t)
 refine⟨f,?_,pt,qF⟩
 intro y
 obtain⟨_|⟨l,t⟩,rfl⟩:=B.b.aG.surjective y
 ·exact⟨_,pt (Classical.arbitrary V)⟩
 ·obtain⟨e,rfl⟩:=W.dL l
  let a:E×Bool:=(e,true)
  change∃x,f x=B.b.edge (W.aI a).1 t
  by_cases h:(W.aI a).2=true
  ·exact⟨W.bD G a t,by rw[qF,if_pos h]⟩
  ·exact⟨W.bD G a (unitInterval.symm t),by rw[qF,if_neg h,unitInterval.symm_symm]⟩
end aa.ea
namespace aa.ea
open scoped unitInterval
variable{V E L J R K:Type}(W:ea V E L J R K)(G:ay.{u} V E W.aH)
lemma pa(a:E×Bool):W.bD G a 0=G.point (W.aH a):=by
 rcases a with⟨e,_|_⟩<;>simp[bD,G.zero,G.one]
lemma tx(a:E×Bool):W.bD G a 1=G.point (W.aH (cN a)):=by
 rcases a with⟨e,_|_⟩<;>simp[bD,cN,G.zero,G.one]
lemma pb(p:R)(n:ℕ)(hn:n<W.k (W.ax p)):
  W.bD G (W.bY p n) 1=W.bD G (W.bY (W.bS.next p) n) 0:=by
 rw[W.tx,W.pa,W.qv p n hn]
lemma iK(j:J):W.w j≠[]:=by
 obtain⟨p,hp⟩:=W.bS.cu j
 exact List.ne_nil_of_mem ((W.bS.mem j p).mpr hp)
private lemma tz(j:J)(k:Fin (W.k j)):
  ∃h:C(I×I,G.bn),(∀t,h (t,1)=h (t,0))∧
   ∀p u v,W.w j=u++p::v→∀t s:I,
    (s:ℝ)*((W.w j).length:ℝ)=(v.length:ℝ)+(t:ℝ)→
    h (1,s)=W.bD G (W.bY p k.val) t:=by
 let d (a:E×Bool):C(I×I,G.bn):=
  ⟨fun z=>W.bD G a z.2,by
    rcases a with⟨e,_|_⟩
    ·exact(G.ba e).continuous.comp (unitInterval.continuous_symm.comp continuous_snd)
    ·exact(G.ba e).continuous.comp continuous_snd⟩
 let f (p:R):=d (W.bY p k.val)
 have oI (u:List R) (p q:R) (v:List R) (aO:W.w j=u++q::p::v) (t:I):
   f p (t,1)=f q (t,0):=by
  have eq:=W.bS.order j p (u++[q]) v (by rw[aO,List.append_assoc];rfl)
  rw[←List.append_assoc,List.getLast?_concat]at eq
  have mw:=(W.bS.mem j p).mp (by simp[aO])
  rw[←show W.bS.next p=q from eq]
  exact W.pb G p k.val (by rw[mw];exact k.isLt)
 obtain⟨h,val⟩:=ky (W.w j) (W.iK j) f oI
 refine⟨h,?_,fun p u v w t s=>val u p v w 1 s t⟩
 intro t
 obtain⟨a,v,w⟩:=List.exists_cons_of_ne_nil (W.iK j)
 obtain⟨x,hx⟩:=((W.bS.lK j a [] v w).resolve_left (by simp)).2
 have mw:=(W.bS.mem j a).mp (by simp[w])
 rw[val [] a v w t 1 1 (by simp[w]),val x _ [] (w.trans hx) t 0 0 (by simp)]
 exact W.pb G a k.val (by rw[mw];exact k.isLt)
lemma rU:
  ∃f:K→C(I×I,G.bn),(∀i t,f i (t,1)=f i (t,0))∧
   ∀j (k:Fin (W.k j)) p u v,W.w j=u++p::v→∀t s:I,
    (s:ℝ)*((W.w j).length:ℝ)=(v.length:ℝ)+(t:ℝ)→
    f (W.face ⟨j,k⟩) (1,s)=W.bD G (W.bY p k.val) t:=by
 choose h closed val using fun q:Σ j,Fin (W.k j)=>W.tz G q.1 q.2
 refine⟨fun i=>h (W.face.symm i),fun i=>closed _,?_⟩
 intro j k p u v aO t s time
 change h (W.face.symm (W.face ⟨j,k⟩)) (1,s)=_
 rw[W.face.symm_apply_apply]
 exact val ⟨j,k⟩ p u v aO t s time
end aa.ea
namespace aa.ea
open Set Topology ab.Topology
open dz.af.aK
open scoped unitInterval
variable{V E L J R K:Type}(W:ea V E L J R K)
private lemma ug(j:J)(s:I):
  ∃p u v,∃t:I,W.w j=u++p::v∧
   (s:ℝ)*((W.w j).length:ℝ)=(v.length:ℝ)+(t:ℝ):=
 ak.al.jC _ (W.iK j) _ (mul_nonneg s.2.1 (Nat.cast_nonneg _))
  (mul_le_of_le_one_left (Nat.cast_nonneg _) s.2.2)
lemma qX[Finite V][Finite E][Finite J][Finite R][Finite K][Finite L]
  [Nonempty V]:∃S:rT.{u} W,∀i,S.f (S.A.a7 (S.G.point i)).val=S.B.pt.val:=by
 obtain⟨G⟩:=nV.{u} W.aH
 obtain⟨H,closed,bD⟩:=W.rU G
 let r:=nT H closed
 obtain⟨A⟩:=G.mX r
 obtain⟨B⟩:=tw.{u} W.aO W.oQ
 obtain⟨f,dL,pt,edge⟩:=W.pR G B
 have rU (j:Σ j,Fin (W.k j)) (s:I):
   f (H (W.face j) (1,s))=B.b8 j.1 s:=by
  obtain⟨p,u,v,t,aO,time⟩:=W.ug j.1 s
  have mw:=(W.bS.mem j.1 p).mp (by simp[aO])
  have hk:j.2.val<W.k (W.ax p):=by rw[mw];exact j.2.isLt
  rw[bD j.1 j.2 p u v aO t s time,edge,W.df p j.2.val hk,
   W.gU B j.1 p u v aO t s time]
 let l:C(A.aw.aL,B.bI.carrier):=
  ⟨fun x=>(f (A.a7.symm x)).val,
    continuous_subtype_val.comp (f.continuous.comp A.a7.symm.continuous)⟩
 let d (i:K):=B.aw.ah (W.face.symm i).1
 have vj (i:K) (z:aE 2) (hz: ‖z.val‖ =1):
   d i z=l ⟨A.aw.ah i z,A.aw.boundary i z hz⟩:=by
  obtain⟨j,rfl⟩:=W.face.surjective i
  let y:aT.S:=⟨z.val,by rwa[Metric.mem_sphere,dist_zero_right]⟩
  obtain⟨s,t,eq,eu⟩:=m8 y
  have he:z=au.aC s t:=Subtype.ext eq
  change B.aw.ah (W.face.symm (W.face j)).1 z=
   (f (A.a7.symm (dv.attach A.aw (W.face j) y))).val
  rw[A.attach,A.a7.symm_apply_apply,W.face.symm_apply_apply,he]
  change _=(f (nT H closed (W.face j) y)).val
  by_cases ht:t=0
  ·subst t
   rw[gQ H closed _ s y eq,rU,B.a8]
  ·have h:s=0∨s=1∨t=1:=
    eu.imp_right fun h=>h.imp_right fun h=>h.resolve_right ht
   rw[ir H closed _ s t y eq h,rU,(B.b8 j.1).source,B.bF _ _ _ h]
 obtain⟨g,ks,dw⟩:=dv.fu A.aw l d vj
 have j9 (j:Σ j,Fin (W.k j)) (z:aE 2):
   g (A.aw.ah (W.face j) z)=B.aw.ah j.1 z:=by
  refine(dw (W.face j) z).trans ?_
  simp only[d,W.face.symm_apply_apply]
 have aV (x:G.bn):g (A.a7 x).val=(f x).val:=by
  refine(ks (A.a7 x)).trans ?_
  change(f (A.a7.symm (A.a7 x))).val=_
  rw[A.a7.symm_apply_apply]
 have a8 (i:K) (s:I):A.aw.ah i (au.aC s 0)=(A.a7 (H i (1,s))).val:=by
  let y:aT.S:=⟨_,fX s 0 (.inr (.inr (.inr rfl)))⟩
  exact congrArg Subtype.val ((A.attach i y).trans
   (congrArg A.a7 (gQ H closed i s y rfl)))
 refine⟨⟨G,r,A,B,g,?_,?_,j9,?_,?_⟩,?_⟩
 ·intro y
  obtain⟨x|⟨j,z⟩,rfl⟩:=B.aw.aG.surjective y
  ·obtain⟨a,rfl⟩:=dL x
   exact⟨_,aV a⟩
  ·exact⟨_,j9 ⟨j,⟨0,W.cy j⟩⟩ z⟩
 ·intro a t
  rw[aV,edge]
 ·intro j k p u v aO t s time
  rw[a8,bD j k p u v aO t s time]
 ·intro i s t eu
  let y:aT.S:=⟨_,fX s t
   (eu.imp_right fun h=>h.imp_right Or.inl)⟩
  rw[a8]
  exact congrArg Subtype.val ((A.attach i y).trans
   (congrArg A.a7 (ir H closed i s t y rfl eu)))
 ·intro i
  exact(aV _).trans (congrArg Subtype.val (pt i))
end aa.ea
namespace aa
open Set Topology ab.Topology
open dz.af.aK dz.af.aQ
open scoped unitInterval
open ab.Topology.aU.SI
variable{V E L J R K:Type}
namespace ea
variable{W:ea V E L J R K}
structure lZ(W:ea V E L J R K)where
 v:ℕ
 e:ℕ
 l:ℕ
 d:ℕ
 j:ℕ
 r:ℕ
 dO:Fin v≃V
 edge:Fin e≃E
 ai:Fin l≃L
 jd:Fin d≃Fin l×Bool
 face:Fin j≃J
 cy:Fin r≃R
 da:cp cy (fun p=>face.symm (W.ax (cy p))) (fun a=>W.w (face a))
lemma qY(W:ea V E L J R K)[Finite V][Finite E][Finite L][Finite J][Finite R]:
  Nonempty W.lZ:=by
 let f:=(Finite.equivFin J).symm
 let p:=(Finite.equivFin R).symm
 have mem (j:Fin (Nat.card J)) (a:R):
   a∈W.w (f j)↔∃q,p q=a∧f.symm (W.ax (p q))=j:=by
  rw[W.bS.mem]
  constructor
  ·intro h
   exact⟨p.symm a,p.apply_symm_apply _,by rw[p.apply_symm_apply,h,f.symm_apply_apply]⟩
  ·rintro⟨q,rfl,h⟩
   exact f.symm_apply_eq.mp h
 have ne (j:J):W.w j≠[]:=by
  obtain⟨x,hx⟩:=W.bS.cu j
  exact List.ne_nil_of_mem ((W.bS.mem _ _).mpr hx)
 obtain⟨C⟩:=cp.mS p _ _ p.injective mem (fun j=>W.iX _) (fun j=>ne _)
 exact⟨⟨_,_,_,_,_,_,(Finite.equivFin V).symm,(Finite.equivFin E).symm,
  (Finite.equivFin L).symm,(Finite.equivFin (Fin (Nat.card L)×Bool)).symm,f,p,C⟩⟩
namespace lZ
variable(C:W.lZ)(S:W.rT.{u})
def aV:cQ S.A.bI (Fin C.v) (Fin C.e):=
 ⟨C.dO.trans S.A.bg,C.edge.trans S.A.bd⟩
def k(j:Fin C.j):=W.k (C.face j)
def gK:(Σ j:Fin C.j,Fin (C.k j))≃K:=
 (Equiv.sigmaCongr C.face (fun _=>Equiv.refl _)).trans W.face
def aA:=C.gK.trans S.A.aA
def iL(a:E×Bool):Fin C.e×Bool:=(C.edge.symm a.1,a.2)
def fL(a:L×Bool):Fin C.d:=C.jd.symm (C.ai.symm a.1,a.2)
lemma bD(a:E×Bool)(t:I):
  (C.aV S).bD (C.iL a) t=(S.A.a7 (W.bD S.G a t)).val:=by
 rcases a with⟨e,_|_⟩<;>
  simp only[cQ.bD,aV,iL,Equiv.trans_apply,C.edge.apply_symm_apply]
 ·exact S.A.ba e (unitInterval.symm t)
 ·exact S.A.ba e t
def en:lS S.A.bI (Fin C.v) (Fin C.e) (Fin C.d) (Fin C.l)
  (Fin C.j) (Fin C.r) where
 aV:=C.aV S
 jd:=C.jd
 aI a:=C.fL (W.aI (C.edge a.1,a.2))
 aD p:=C.fL (W.aD (C.cy p))
 ax p:=C.face.symm (W.ax (C.cy p))
 k:=C.k
 bY p t:=C.iL (W.bY (C.cy p) t)
 aO:=C.da.aO
 bS:=C.da.bS
 b4 e b:=by simp only[fL,W.b4,Equiv.apply_symm_apply]
 df p t h:=by
  change t<W.k (C.face (C.face.symm _))at h
  rw[C.face.apply_symm_apply]at h
  simp only[iL,Equiv.apply_symm_apply,Prod.mk.eta,W.df _ _ h]
 ba j k s:=S.A.aw.ah (C.gK ⟨j,k⟩) (au.aC s 0)
 closed j k:=S.bF _ 1 0 (.inr (.inl rfl))
 fm j k p u v aO t s time:=by
  rw[C.bD]
  apply S.a8 (C.face j) k (C.cy p) (u.map C.cy) (v.map C.cy) _ t s
  ·simpa only[←C.da.map j,List.length_map]using time
  ·rw[←C.da.map j,aO,List.map_append,List.map_cons]
variable(sc:ConnectedSpace S.A.bI.carrier)(e:E)
def cj:ak.{u} where
 aN:=S.A.bI
 aS:=S.B.bI
 sf:=S.A.finite
 sc:=sc
 tf:=S.B.finite
 f:=S.f
 dL:=S.dL
 n5:=C.d
 aq:=C.l
 bg:=C.v
 bd:=C.e
 aA:=C.j
 ag:=C.r
 X:=(C.en S).eV
 W:=(C.en S).bs
 qx:=(C.en S).qx
 aw:=(C.en S).aw
 cy j:=W.cy (C.face j)
 eR _:=(C.aV S).dL S.A.finite sc (C.edge.symm e)
 dO:=(C.aV S).dO
end lZ
end ea
end aa
namespace aa
open Set Topology ab.Topology
open dz.af.aK dz.af.aQ
open scoped unitInterval
open ab.Topology.aU.SI
namespace ak.cO
section iM
variable{X:Type*}[TopologicalSpace X][T2Space X]{D E:Type*}[Finite D]
def oR(a:ar X E 2)[CompactSpace a.aL](e:D≃E):
  ar X D 2 where
 aL:=a.aL
 c2:=a.c2
 ah i:=a.ah (e i)
 boundary i:=a.boundary (e i)
 bJ i:=a.bJ (e i)
 bG i j z w hz hw h:=
  (a.bG (e i) (e j) z w hz hw h).imp_left fun he=>e.injective he
 aG := by
  refine IsQuotientMap.of_surjective_continuous ?_
   (continuous_sum_dom.mpr ⟨continuous_subtype_val,
       continuous_sigma fun j=>(a.ah (e j)).continuous⟩)
  intro x
  obtain⟨r,rfl⟩:=a.aG.surjective x
  rcases r with y|⟨j,z⟩
  ·exact⟨.inl y,rfl⟩
  ·obtain⟨i,rfl⟩:=e.surjective j
   exact⟨.inr ⟨i,z⟩,rfl⟩
def ni{x:X}(b:au.b3 E x)(e:D≃E):
  au.b3 D x where
 edge a:=b.edge (e a)
 fC a:=b.fC (e a)
 bG a c s t ne h:=
  (b.bG (e a) (e c) s t ne h).imp_left fun he=>e.injective he
 aG:=by
  refine IsQuotientMap.of_surjective_continuous ?_
   (continuous_sum_dom.mpr ⟨continuous_const,continuous_sigma fun a=>(b.edge (e a)).continuous⟩)
  intro y
  obtain⟨r,rfl⟩:=b.aG.surjective y
  rcases r with u|⟨k,t⟩
  ·exact⟨.inl u,rfl⟩
  ·obtain⟨a,rfl⟩:=e.surjective k
   exact⟨.inr ⟨a,t⟩,rfl⟩
end iM
end ak.cO
variable{V E L J R K:Type}
namespace ea
variable{W:ea V E L J R K}
def d4(W:ea V E L J R K)(j:J):FreeGroup L:=
 ((W.aO j).map ea.ai).prod
namespace lZ
variable(C:W.lZ)(S:W.rT.{u})(sc:ConnectedSpace S.A.bI.carrier)(e:E)
lemma qF(w:List (Fin C.r)):
  FreeGroup.map C.ai (aY (C.en S).eV (w.map (C.en S).bs.aD))=
   (((w.map C.cy).map W.aD).map ea.ai).prod:=by
 induction w with
 | nil=>simp[aY]
 | cons p w ih=>
  simp only[List.map_cons,aY,List.prod_cons,map_mul]at ih⊢
  rw[ih]
  congr 1
  change FreeGroup.map C.ai
   (if(C.jd (C.fL (W.aD (C.cy p)))).2 then
     FreeGroup.of (C.jd (C.fL (W.aD (C.cy p)))).1 else
     (FreeGroup.of (C.jd (C.fL (W.aD (C.cy p)))).1)⁻¹)=_
  simp only[fL,Equiv.apply_symm_apply,ea.ai]
  split<;>simp
lemma bT (tP:a1.{u} W.d4):
  a1.{u} (fun j=>aY (C.en S).eV
   ((C.da.aO j).map (C.en S).bs.aD)):=by
 apply tP.qM C.face C.ai
 intro j
 rw[C.qF,C.da.map]
 rfl
lemma gq(j:Fin C.j)(p:Fin C.r)(u v:List (Fin C.r))
  (w:C.da.aO j=u++p::v)(t s:I)
  (time:(s:ℝ)*((C.da.aO j).length:ℝ)=(v.length:ℝ)+(t:ℝ)):
  S.B.b8 (C.face j) s=S.B.b.edge (C.ai (C.jd (C.fL (W.aD (C.cy p)))).1)
   (if(C.jd (C.fL (W.aD (C.cy p)))).2 then t else unitInterval.symm t):=by
 simp only[fL,Equiv.apply_symm_apply]
 apply S.B.gq (C.face j) (W.aD (C.cy p))
  ((u.map C.cy).map W.aD) ((v.map C.cy).map W.aD) _ t s
 ·simpa only[aO,←C.da.map j,List.length_map]using time
 ·rw[aO,←C.da.map j,w,List.map_append,List.map_cons,List.map_append,List.map_cons]
open ak.cO in
def target(tP:a1.{u} W.d4):ak.cO (C.cj S sc e):=by
 letI:Finite L:=Finite.of_surjective _ C.ai.surjective
 letI:CompactSpace S.B.aw.aL:=S.B.b.aG.surjective.compactSpace
  S.B.b.aG.continuous
 let a:=oR S.B.aw C.face
 let b:=ni S.B.b C.ai
 exact ak.jJ (C.cj S sc e) C.da.aO C.da.iX C.da.bS.mem
  a S.B.pt b
  (fun j=>S.B.b8 (C.face j)) (fun j=>S.B.a8 _) (fun j=>S.B.bF _)
  (C.gq S) (C.bT S tP)
def aI(i:Fin C.d):C(I,S.B.bI.carrier):=
 if(C.jd i).2 then(c1 S.B.aw.aL).comp (S.B.b.edge (C.ai (C.jd i).1)).toContinuousMap
 else(c1 S.B.aw.aL).comp (S.B.b.edge (C.ai (C.jd i).1)).symm.toContinuousMap
lemma uG(i:Fin C.d)(t:I):
  C.aI S i t=(S.B.b.edge (C.ai (C.jd i).1)
   (if(C.jd i).2 then t else unitInterval.symm t)).val:=by
 unfold aI
 split<;>rfl
lemma df(a:Fin C.e×Bool)(t:I):
  S.f ((C.aV S).bD a t)=C.aI S ((C.en S).aI a) t:=by
 have eq:C.iL (C.edge a.1,a.2)=a:=by simp[iL]
 have h:=C.bD S (C.edge a.1,a.2) t
 rw[eq]at h
 rw[h,S.edge,C.uG]
 simp only[en,fL,Equiv.apply_symm_apply]
lemma ah(i:Σ j:Fin C.j,Fin (C.k j))(z:aE 2):
  (C.cj S sc e).cd (C.aA S i) z=S.A.aw.ah (C.gK i) z:=
 S.A.ah _ _
lemma a8(j:Fin C.j)(k:Fin (C.k j))(p:Fin C.r)(u v:List (Fin C.r))
  (w:C.da.aO j=u++p::v)(t s:I)
  (time:(s:ℝ)*((C.da.aO j).length:ℝ)=(v.length:ℝ)+(t:ℝ)):
  (C.cj S sc e).cd (C.aA S ⟨j,k⟩) (au.aC s 0)=
    (C.aV S).bD ((C.en S).bY p k.val) t:=by
 rw[C.ah]
 exact(C.en S).fm j k p u v w t s time
lemma bF(i:Σ j:Fin C.j,Fin (C.k j))(s t:I)(h:s=0∨s=1∨t=1):
  (C.cj S sc e).cd (C.aA S i) (au.aC s t)=
    (C.cj S sc e).cd (C.aA S i) (au.aC 0 0):=by
 rw[C.ah,C.ah,S.bF _ _ _ h]
lemma vc(tP:a1.{u} W.d4):(C.cj S sc e).tg:=by
 let t:=C.target S sc e tP
 let a:ak.k2 (C.cj S sc e):={
  edge:=(C.aV S).edge
  aI:=C.aI S
  cA:=(C.aV S).cA
  df:=C.df S
  mv:=ak.gm t (C.aV S).edge (C.aA S)
   (C.a8 S sc e) (C.bF S sc e)}
 refine⟨⟨a,t,C.aA S,C.uG S,?_,C.da.bS.order,C.a8 S sc e,C.bF S sc e⟩⟩
 intro i z
 erw[C.ah S sc e i z]
 exact S.dw ⟨C.face i.1,i.2⟩ z
end lZ
end ea
end aa
namespace aa.ak.al
open Set Topology ab.Topology
open dz.af.aK dz.af.aQ
open scoped unitInterval
open ab.Topology.aU.SI
variable{m:ak.{u}}{P:al m}
namespace iM
variable(P:al m)
def aV(P:al m):cQ m.aN (Fin m.bg) (Fin m.bd):=
 ⟨m.dO,P.aN.edge⟩
end iM
end aa.ak.al
namespace aa
open Set Topology ab.Topology
open dz.af.aQ
open scoped unitInterval
namespace aB
variable{X:Type u}[TopologicalSpace X][T2Space X][CWComplex (univ:Set X)]
lemma h6(e:edge X)(t:I)(i:aH X)(he:ba e t=point i):
  t=0∨t=1:=by
 apply(aJ e t).mp
 rw[he]
 intro hx
 have hp:(point i).val∈RelCWComplex.openCell 0 i:=
  RelCWComplex.map_zero_mem_openCell 0 i
 have wH:=RelCWComplex.eq_of_not_disjoint_openCell
  (Set.not_disjoint_iff.mpr ⟨_,hx,hp⟩)
 exact Nat.one_ne_zero (Sigma.mk.inj wH).1
lemma nj(e f:edge X)(s t:I)(hs:¬(s=0∨s=1))
  (he:ba e s=ba f t):e=f∧s=t:=by
 have ht:¬(t=0∨t=1):=by
  intro ht
  obtain⟨v,hv⟩:=bW f t ht
  exact hs (h6 e s v (he.trans hv))
 have hx:(ba e s).val∈RelCWComplex.openCell 1 e:=
  Classical.byContradiction fun h=>hs ((aJ e s).mp h)
 have hy:(ba f t).val∈RelCWComplex.openCell 1 f:=
  Classical.byContradiction fun h=>ht ((aJ f t).mp h)
 rw[he]at hx
 have eq:=RelCWComplex.eq_of_not_disjoint_openCell
  (Set.not_disjoint_iff.mpr ⟨_,hx,hy⟩)
 obtain rfl:e=f:=eq_of_heq (Sigma.mk.inj eq).2
 exact⟨rfl,(dP e s t (congrArg Subtype.val he)).resolve_right
  (fun h=>hs h.1)⟩
end aB
end aa
namespace aa.ak.al
open Topology ab.Topology
variable{m:ak.{u}}(P:al m)
lemma pS(a:m.lJ):(iM.aV P).aH a=m.X.aH a:=by
 apply(iM.aV P).cX
 exact((iM.aV P).cA a).symm.trans (P.aN.cA a)
end aa.ak.al
namespace aa.ak
open Finset Topology ab.Topology ab.bK
def iZ:Set ak.{u}:=
 {m | m.tg∧m.t6∧m.dJ}
end aa.ak
namespace aa.mY
open Topology unitInterval
open ab.bB
lemma aq{L:Type}(w:List (L×Bool)):(w.map ea.ai).prod=FreeGroup.mk w:=by
 induction w with
 | nil=>rfl
 | cons a w ih=>
  rw[List.map_cons,List.prod_cons,ih]
  obtain⟨a,_|_⟩:=a<;>rfl
lemma l0{B:Type}(u:FreeGroup B):
  FreeAbelianGroup.toFinsupp (Additive.ofMul (Abelianization.of u):FreeAbelianGroup B)=
   (bb ℤ u).toAdd:=by
 let f:FreeGroup B→*Multiplicative (B→₀ ℤ):=
  (AddMonoidHom.toMultiplicative (FreeAbelianGroup.toFinsupp (X:=B))).comp Abelianization.of
 have h:f=bb ℤ:=by
  refine FreeGroup.ext_hom _ _ fun b=> ?_
  rw[ed]
  exact congrArg Multiplicative.ofAdd (FreeAbelianGroup.toFinsupp_of b)
 exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h u)
lemma rC{l m:ℕ}(r:Fin m→FreeGroup (Fin l))(U T:Type)
  (q:T→FreeGroup (Fin l⊕U))
  (vP:Subgroup.normalClosure (Set.range
    (Sum.elim (fun j=>FreeGroup.map Sum.inl (r j)) q))=⊤)
  (sP:LinearIndependent ℤ fun x=>Additive.ofMul (Abelianization.of
    (Sum.elim (fun j=>FreeGroup.map Sum.inl (r j)) q x))):
  a1.{0} (fun j=>(r j)⁻¹):=by
 have uh:aM (fun j=>(r j)⁻¹) (fun t=>(q t)⁻¹)=
   fun x=>(Sum.elim (fun j=>FreeGroup.map Sum.inl (r j)) q x)⁻¹:=by
  funext x
  rcases x with x|x
  ·exact map_inv _ _
  ·rfl
 refine⟨T,U,fun t=>(q t)⁻¹,?_,?_⟩
 ·rw [uh]
  change LinearIndependent ℤ (fun j=>(bb ℤ
   ((Sum.elim (fun j=>FreeGroup.map Sum.inl (r j)) q j)⁻¹)).toAdd)
  let e:FreeAbelianGroup (Fin l⊕U)≃+((Fin l⊕U)→₀ ℤ):=FreeAbelianGroup.equivFinsupp _
  have h:=sP.map' e.toAddMonoidHom.toIntLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  have hu:=h.units_smul (fun _:Fin m⊕T=>(-1:ℤˣ))
  have eq:(fun j=>(bb ℤ
    ((Sum.elim (fun j=>FreeGroup.map Sum.inl (r j)) q j)⁻¹)).toAdd)=
    (fun _:Fin m⊕T=>(-1:ℤˣ))•(e.toAddMonoidHom.toIntLinearMap∘fun x=>
      Additive.ofMul (Abelianization.of
       (Sum.elim (fun j=>FreeGroup.map Sum.inl (r j)) q x))):=by
   funext x
   rw[map_inv,toAdd_inv,←l0]
   rw[Pi.smul_apply',Units.neg_smul,one_smul]
   rfl
  rw[eq]
  exact hu
 ·rw [uh]
  apply subsingleton_of_forall_eq (1:gx _)
  intro y
  obtain⟨u,rfl⟩:=PresentedGroup.mk_surjective _ y
  apply PresentedGroup.mk_eq_one_iff.mpr
  have h:(⊤:Subgroup (FreeGroup (Fin l⊕U)))≤_:=vP▸
   Subgroup.normalClosure_le_normal (N:=Subgroup.normalClosure (Set.range fun x=>
    (Sum.elim (fun j=>FreeGroup.map Sum.inl (r j)) q x)⁻¹)) (by
      rintro _ ⟨x,rfl⟩
      exact inv_inv (Sum.elim (fun j=>FreeGroup.map Sum.inl (r j)) q x)▸
       inv_mem (Subgroup.subset_normalClosure ⟨x,rfl⟩))
  exact h (Subgroup.mem_top u)
section wI
variable{m:ℕ}(n:Fin m→ℕ)
def pY(j:Fin m):List (Σ j,Fin (n j)):=
 ((List.finRange (n j)).map fun i=>(⟨j,i⟩:Σ j,Fin (n j))).reverse
lemma gv(j:Fin m):(pY n j).length=n j:=by simp[pY]
lemma nw(j:Fin m)(p:Σ j,Fin (n j)):p∈pY n j↔p.1=j:=by
 constructor
 ·intro h
  simp only[pY,List.mem_reverse,List.mem_map]at h
  obtain⟨i,_,rfl⟩:=h
  rfl
 ·rintro rfl
  simp only[pY,List.mem_reverse,List.mem_map]
  exact⟨p.2,List.mem_finRange _,rfl⟩
lemma pd(j:Fin m):(pY n j).Nodup:=by
 refine List.nodup_reverse.mpr ((List.nodup_finRange _).map ?_)
 intro a b h
 exact eq_of_heq (Sigma.mk.inj h).2
lemma h7{j:Fin m}{i:Fin (n j)}{u v:List (Σ j,Fin (n j))}
  (h:pY n j=u++⟨j,i⟩::v):v.length=i:=by
 have hl:u.length+(v.length+1)=n j:=by
  rw[←gv n j,h];simp
 have hr:(pY n j).reverse=v.reverse++⟨j,i⟩::u.reverse:=by simp[h]
 have hg:(pY n j).reverse[v.length]? =some ⟨j,i⟩:=by
  rw[hr,List.getElem?_append_right (by simp)]
  simp
 rw[pY,List.reverse_reverse,List.getElem?_map]at hg
 obtain⟨a,ha,he⟩:=Option.map_eq_some_iff.mp hg
 obtain⟨wQ,ha⟩:=List.getElem?_eq_some_iff.mp ha
 have:=eq_of_heq (Sigma.mk.inj he).2
 subst this
 rw[←ha]
 simp
lemma pT{k:ℕ}(i:Fin k):
  (finRotate k i).val=if i.val+1=k then 0 else i.val+1:=by
 cases k with
 | zero=>exact i.elim0
 | succ k=>
  rw[finRotate_apply,Fin.val_add_one]
  simp[Fin.ext_iff]
lemma tA(W:dt (pY n) Sigma.fst)(j:Fin m)(i:Fin (n j)):
  W.next ⟨j,i⟩=⟨j,finRotate _ i⟩:=by
 obtain⟨u,v,h⟩:=List.append_of_mem ((nw n j ⟨j,i⟩).mpr rfl)
 have hs:=W.gO ⟨j,i⟩
 have ha:=W.lK j ⟨j,i⟩ u v h
 generalize W.next ⟨j,i⟩=q at hs ha
 obtain⟨j',a⟩:=q
 change j'=j at hs
 subst hs
 have hi:=h7 n h
 have hl:u.length+(v.length+1)=n j':=by
  rw[←gv n j',h];simp
 congr 1
 apply Fin.ext
 rw[pT]
 rcases ha with⟨x,hx⟩|⟨hu,x,hx⟩
 ·have hv:=h7 n (h.trans (by rw[hx,List.append_assoc];rfl):
   pY n j'=x++⟨j',a⟩::⟨j',i⟩::v)
  have hx:=congrArg List.length hx
  simp only[List.length_cons,List.length_append,List.length_nil]at hv hx
  rw[if_neg (by omega)]
  omega
 ·subst hu
  have hv:=h7 n (h.trans hx:pY n j'=x++⟨j',a⟩::[])
  simp only[List.length_nil]at hv hl
  rw[if_pos (by omega)]
  exact hv.symm
lemma jC{k:ℕ}(hk:k≠0)(t:I):
  ∃(i:Fin k) (r:I),(t*k:ℝ)=i+r:=by
 obtain⟨p,u,v,r,h,e⟩:=ak.al.jC (List.finRange k)
  (by simpa[List.finRange_eq_nil_iff]using hk) (t*k:ℝ)
  (mul_nonneg t.2.1 (Nat.cast_nonneg _))
  (by rw[List.length_finRange];exact mul_le_of_le_one_left (Nat.cast_nonneg _) t.2.2)
 have hl:=congrArg List.length h
 simp only[List.length_finRange,List.length_append,List.length_cons]at hl
 exact⟨⟨v.length,by omega⟩,r,e⟩
end wI
abbrev kn (v e d:ℕ):=Fin v⊕Fin e×I⊕Fin d×I×I
abbrev ui (v e d:ℕ) (s:Fin e×Bool→Fin v) (n:Fin d→ℕ)
  (b:∀k,Fin (n k)→Fin e×Bool) (x y:kn v e d):Prop:=
 (∃a t,x= .inr (.inl (a,bif t then 1 else 0))∧y= .inl (s (a,t)))∨
 ∃k t u,x= .inr (.inr (k,t,u))∧
  ((t=0∨t=1∨u=1)∧y= .inr (.inr (k,0,0))∨
  u=0∧∃(i:Fin (n k)) (r:I),(t*n k:ℝ)=i+r∧
   y= .inr (.inl ((b k i).1,bif (b k i).2 then r else σ r)))
abbrev Q (v e d:ℕ) (s:Fin e×Bool→Fin v) (n:Fin d→ℕ)
  (b:∀k,Fin (n k)→Fin e×Bool):=Quot (ui v e d s n b)
structure kj where
 v:ℕ
 e:ℕ
 d:ℕ
 l:ℕ
 m:ℕ
 s:Fin e×Bool→Fin v
 p:Fin e→Fin l
 c:Fin d→Fin m
 n:Fin m→ℕ
 w:∀j,Fin (n j)→Fin l×Bool
 b:∀k,Fin (n (c k))→Fin e×Bool
 hp:p.Surjective
 hc:c.Surjective
 hw:∀k i,w (c k) i=(p (b k i).1,(b k i).2)
 hs:∀k i,s (b k i)=s ((b k (finRotate _ i)).1, !(b k (finRotate _ i)).2)
 hn:∀j,n j≠0
namespace kj
variable(D:kj)
abbrev pe:=Q D.v D.e D.d D.s (D.n∘D.c) D.b
abbrev uH:=Q 1 D.l D.m 0 D.n D.w
def k(j:Fin D.m):ℕ:=Fintype.card {x//D.c x=j}
def my(j:Fin D.m):Fin (D.k j)≃{x//D.c x=j}:=(Fintype.equivFin _).symm
def face:(Σ j,Fin (D.k j))≃Fin D.d:=
 (Equiv.sigmaCongrRight D.my).trans (Equiv.sigmaFiberEquiv D.c)
lemma ot(x:Σ j,Fin (D.k j)):D.c (D.face x)=x.1:=(D.my x.1 x.2).2
lemma qZ(j:Fin D.m):0<D.k j:=by
 obtain⟨x,hx⟩:=D.hc j
 exact Fintype.card_pos_iff.mpr ⟨⟨x,hx⟩⟩
def sI(j:Fin D.m)(x:{x//D.c x=j})(i:Fin (D.n j)):Fin D.e×Bool:=
 D.b x.1 (Fin.cast (congrArg D.n x.2.symm) i)
def bY(q:Σ j,Fin (D.n j))(t:ℕ):Fin D.e×Bool:=
 D.sI q.1 (D.my q.1 ⟨t% D.k q.1,Nat.mod_lt _ (D.qZ _)⟩) q.2
lemma rD(j:Fin D.m)(x:{x//D.c x=j})(i:Fin (D.n j)):
  D.w j i=(D.p (D.sI j x i).1,(D.sI j x i).2):=by
 obtain⟨x,rfl⟩:=x
 exact D.hw x i
lemma sJ(j:Fin D.m)(x:{x//D.c x=j})(i:Fin (D.n j)):
  D.s (D.sI j x i)=
   D.s ((D.sI j x (finRotate _ i)).1,!(D.sI j x (finRotate _ i)).2):=by
 obtain⟨x,rfl⟩:=x
 exact D.hs x i
lemma pg(x:Σ j,Fin (D.k j))(i:Fin (D.n (D.c (D.face x)))):
  D.bY ⟨x.1,Fin.cast (congrArg D.n (D.ot x)) i⟩ x.2.val=D.b (D.face x) i:=by
 have h:(⟨x.2.val% D.k x.1,Nat.mod_lt _ (D.qZ _)⟩:Fin (D.k x.1))=x.2:=
  Fin.ext (Nat.mod_eq_of_lt x.2.2)
 unfold bY
 dsimp only
 rw[h]
 rfl
def h8:ea (Fin D.v) (Fin D.e) (Fin D.l) (Fin D.m) (Σ j,Fin (D.n j)) (Fin D.d) where
 aH a:=D.s (a.1,!a.2)
 aI a:=(D.p a.1,!a.2)
 aD q:=((D.w q.1 q.2).1,!(D.w q.1 q.2).2)
 bY:=D.bY
 ax:=Sigma.fst
 k:=D.k
 face:=D.face
 w:=pY D.n
 bS:=dt.uE _ _ (nw D.n) (pd D.n) (fun j h=>D.hn j (by
  rw[←gv D.n j,h];rfl))
 iX:=pd D.n
 cy:=D.qZ
 b4 _ _:=rfl
 df q t _:=by
  unfold bY
  rw[D.rD q.1 (D.my q.1 ⟨t% D.k q.1,Nat.mod_lt _ (D.qZ _)⟩) q.2]
 qv q t _:=by
  obtain⟨j,i⟩:=q
  rw[tA]
  refine Eq.trans ?_ (D.sJ j (D.my j ⟨t% D.k j,Nat.mod_lt _ (D.qZ _)⟩) i)
  unfold cN bY
  simp only[Bool.not_not,Prod.mk.eta]
 dL:=D.hp
lemma d4(j:Fin D.m):D.h8.d4 j=(FreeGroup.mk (List.ofFn (D.w j)))⁻¹:=by
 unfold ea.d4
 rw[aq,FreeGroup.inv_mk]
 congr 1
 simp only[ea.aO,h8,pY,FreeGroup.invRev,List.ofFn_eq_map,List.map_reverse,List.map_map]
 rfl
variable(S:D.h8.rT)
def up:kn D.v D.e D.d→S.A.bI.carrier
 | .inl i=>(S.A.a7 (S.G.point i)).val
 | .inr (.inl (a,t))=>(S.A.a7 (S.G.ba a t)).val
 | .inr (.inr (k,t,u))=>S.A.aw.ah k (au.aC t u)
lemma eY:Continuous fun z:I×I=>au.aC z.1 z.2:=by
 refine an.cT.continuous.comp (continuous_pi fun i=> ?_)
 by_cases h:i=0
 ·simpa only[h,if_true]using continuous_fst
 ·simpa only[h,if_false]using continuous_snd
lemma gV:Continuous (D.up S):=by
 refine continuous_sum_dom.mpr ⟨continuous_of_discreteTopology,continuous_sum_dom.mpr ⟨?_,?_⟩⟩
 ·exact continuous_prod_of_discrete_left.mpr fun a=>
   continuous_subtype_val.comp (S.A.a7.continuous.comp (S.G.ba a).continuous)
 ·exact continuous_prod_of_discrete_left.mpr fun a=>
   (S.A.aw.ah a).continuous.comp eY
lemma a8(k:Fin D.d)(i:Fin (D.n (D.c k)))(r t:I)
  (h:(t*D.n (D.c k):ℝ)=i+r):
  S.A.aw.ah k (au.aC t 0)=(S.A.a7 (D.h8.bD S.G (D.b k i) r)).val:=by
 obtain⟨x,rfl⟩:=D.face.surjective k
 obtain⟨u,v,aO⟩:=List.append_of_mem ((nw D.n x.1
  ⟨x.1,Fin.cast (congrArg D.n (D.ot x)) i⟩).mpr rfl)
 have hv:=h7 D.n aO
 have e:=S.a8 x.1 x.2 _ u v aO r t (by
  change(t:ℝ)*((pY D.n x.1).length:ℝ)=_
  rw[hv,gv]
  exact(congrArg (fun j=>(t:ℝ)*(D.n j:ℝ)) (D.ot x).symm).trans h)
 refine e.trans ?_
 change(S.A.a7 (D.h8.bD S.G (D.bY _ x.2.val) r)).val=_
 rw[D.pg]
lemma rE(x y:kn D.v D.e D.d)(h:ui D.v D.e D.d D.s (D.n∘D.c) D.b x y):
  D.up S x=D.up S y:=by
 rcases h with⟨a,_|_,rfl,rfl⟩|⟨k,t,u,rfl,⟨h,rfl⟩|⟨rfl,i,r,h,rfl⟩⟩
 ·exact congrArg (fun z=>(S.A.a7 z).val) (S.G.zero a)
 ·exact congrArg (fun z=>(S.A.a7 z).val) (S.G.one a)
 ·exact S.bF k t u h
 ·refine(D.a8 S k i r t h).trans ?_
  unfold ea.bD up
  cases (D.b k i).2<;>rfl
lemma down:∃g:C(S.A.bI.carrier,D.pe),∀x,g (D.up S x)=Quot.mk _ x:=by
 have hq:Continuous (Quot.mk (ui D.v D.e D.d D.s (D.n∘D.c) D.b)):=continuous_quot_mk
 obtain⟨g0,h0,hp⟩:=S.G.fu (Y:=D.pe) (fun i=>Quot.mk _ (.inl i))
  (fun a=>⟨fun t=>Quot.mk _ (.inr (.inl (a,t))),hq.comp (by fun_prop)⟩)
  (fun a=>Quot.sound (.inl ⟨a,false,rfl,rfl⟩))
  (fun a=>Quot.sound (.inl ⟨a,true,rfl,rfl⟩))
 let l:C(S.A.aw.aL,D.pe):=g0.comp ⟨S.A.a7.symm,S.A.a7.symm.continuous⟩
 have hl (y):l (S.A.a7 y)=g0 y:=congrArg g0 (S.A.a7.symm_apply_apply y)
 have uI (k:Fin D.d) (t:I) (y:S.A.aw.aL)
   (hy:y.val=S.A.aw.ah k (au.aC t 0)):
   Quot.mk _ (.inr (.inr (k,t,0)))=l y:=by
  obtain⟨i,r,h⟩:=jC (D.hn (D.c k)) t
  rw[show y=S.A.a7 (D.h8.bD S.G (D.b k i) r)from
   Subtype.ext (hy.trans (D.a8 S k i r t h)),hl]
  refine(Quot.sound (.inr ⟨k,t,0,rfl,.inr ⟨rfl,i,r,h,rfl⟩⟩)).trans (Eq.trans ?_ (hp _ _).symm)
  change(Quot.mk _ (.inr (.inl ((D.b k i).1,bif (D.b k i).2 then r else σ r))):D.pe)=
   Quot.mk _ (.inr (.inl ((D.b k i).1,if(D.b k i).2 then r else σ r)))
  cases (D.b k i).2<;>rfl
 obtain⟨g,h1,h2⟩:=dv.fu S.A.aw l
  (fun k=>⟨fun z=>Quot.mk _ (.inr (.inr (k,au.U z,au.Vt z))),
    hq.comp (continuous_inr.comp (continuous_inr.comp (continuous_const.prodMk
     (au.dE.prodMk au.cC))))⟩) (by
  intro k z hz
  rcases au.bk z hz with h|h
  ·change(Quot.mk _ (.inr (.inr (k,au.U z,au.Vt z))):D.pe)=_
   rw[h]
   exact uI k _ _ (congrArg (S.A.aw.ah k) (by rw[←h,au.bl]))
  ·refine(Quot.sound (.inr ⟨k,_,_,rfl,.inl ⟨h,rfl⟩⟩)).trans (uI k 0 _ ?_)
   change S.A.aw.ah k z=_
   rw[←S.bF k _ _ h,au.bl])
 refine⟨g,?_⟩
 rintro(i|⟨a,t⟩|⟨k,t,u⟩)
 ·exact(h1 _).trans ((hl _).trans (h0 i))
 ·exact(h1 _).trans ((hl _).trans (hp a t))
 ·refine(h2 _ _).trans ?_
  change(Quot.mk _ (.inr (.inr (k,au.U (au.aC t u),au.Vt (au.aC t u)))):D.pe)=_
  rw[dg.dF,dg.g7]
lemma fq:Function.Surjective (D.up S):=by
 intro x
 obtain⟨y|⟨k,z⟩,rfl⟩:=S.A.aw.aG.surjective x
 ·obtain⟨y,rfl⟩:=S.A.a7.surjective y
  rcases S.G.a0 y with⟨i,rfl⟩|⟨a,t,rfl⟩
  ·exact⟨.inl i,rfl⟩
  ·exact⟨.inr (.inl (a,t)),rfl⟩
 ·refine⟨.inr (.inr (k,au.U z,au.Vt z)),?_⟩
  change S.A.aw.ah k (au.aC (au.U z) (au.Vt z))=_
  rw[au.bl]
  rfl
lemma eP:∃h:D.pe≃ₜ S.A.bI.carrier,∀x,h (Quot.mk _ x)=D.up S x:=by
 obtain⟨g,hg⟩:=D.down S
 let a:D.pe→S.A.bI.carrier:=Quot.lift (D.up S) (D.rE S)
 have ha:Continuous a:=continuous_quot_lift _ (D.gV S)
 refine⟨⟨⟨a,g,?_,?_⟩,ha,g.continuous⟩,fun _=>rfl⟩
 ·rintro⟨x⟩
  exact hg x
 ·intro y
  obtain⟨x,rfl⟩:=D.fq S y
  exact congrArg a (hg x)
lemma b8(j:Fin D.m)(i:Fin (D.n j))(r t:I)(h:(t*D.n j:ℝ)=i+r):
  S.B.b8 j t=S.B.b.edge (D.w j i).1 (if(D.w j i).2 then σ r else r):=by
 obtain⟨u,v,aO⟩:=List.append_of_mem ((nw D.n j ⟨j,i⟩).mpr rfl)
 have hv:=h7 D.n aO
 refine(S.B.gq j (D.h8.aD ⟨j,i⟩) (u.map D.h8.aD) (v.map D.h8.aD) ?_ r t ?_).trans ?_
 ·change(pY D.n j).map D.h8.aD=_
  rw[aO,List.map_append,List.map_cons]
 ·change(t:ℝ)*(((pY D.n j).map D.h8.aD).length:ℝ)=_
  rw[List.length_map,List.length_map,hv,gv]
  exact h
 ·change S.B.b.edge (D.w j i).1 (if(!(D.w j i).2)then r else σ r)=_
  cases (D.w j i).2<;>rfl
lemma target:∃g:C(S.B.bI.carrier,D.uH),
  g S.B.pt.val=Quot.mk _ (.inl 0)∧
  (∀a t,g (S.B.b.edge a t).val=Quot.mk _ (.inr (.inl (a,σ t))))∧
  ∀j t u,g (S.B.aw.ah j (au.aC t u))=Quot.mk _ (.inr (.inr (j,t,u))):=by
 have hq:Continuous (Quot.mk (ui 1 D.l D.m 0 D.n D.w)):=continuous_quot_mk
 obtain⟨l,h0,hp⟩:=S.B.b.fu (Quot.mk (ui 1 D.l D.m 0 D.n D.w) (.inl 0)) (fun a=>
  { toFun := fun t => Quot.mk _ (.inr (.inl (a,σ t)))
    continuous_toFun:=hq.comp (by fun_prop)
    source':=by
     rw[unitInterval.symm_zero]
     exact Quot.sound (.inl ⟨a,true,rfl,rfl⟩)
    target':=by
     rw[unitInterval.symm_one]
     exact Quot.sound (.inl ⟨a,false,rfl,rfl⟩)})
 have uI (j:Fin D.m) (t:I) (y:S.B.aw.aL) (hy:y=S.B.b8 j t):
   Quot.mk _ (.inr (.inr (j,t,0)))=l y:=by
  obtain⟨i,r,h⟩:=jC (D.hn j) t
  rw[hy,D.b8 S j i r t h]
  refine(Quot.sound (.inr ⟨j,t,0,rfl,.inr ⟨rfl,i,r,h,rfl⟩⟩)).trans (Eq.trans ?_ (hp _ _).symm)
  change(Quot.mk _ (.inr (.inl ((D.w j i).1,bif (D.w j i).2 then r else σ r))):D.uH)=
   Quot.mk _ (.inr (.inl ((D.w j i).1,σ (if(D.w j i).2 then σ r else r))))
  cases (D.w j i).2
  ·rfl
  ·simp only[if_true,cond_true,unitInterval.symm_symm]
 obtain⟨g,h1,h2⟩:=dv.fu S.B.aw l
  (fun k=>⟨fun z=>Quot.mk _ (.inr (.inr (k,au.U z,au.Vt z))),
    hq.comp (continuous_inr.comp (continuous_inr.comp (continuous_const.prodMk
     (au.dE.prodMk au.cC))))⟩) (by
  intro j z hz
  rcases au.bk z hz with h|h
  ·change(Quot.mk _ (.inr (.inr (j,au.U z,au.Vt z))):D.uH)=_
   rw[h]
   refine uI j _ _ (Subtype.ext (Eq.trans ?_ (S.B.a8 j (au.U z))))
   exact congrArg (S.B.aw.ah j) (by rw[←h,au.bl])
  ·refine(Quot.sound (.inr ⟨j,_,_,rfl,.inl ⟨h,rfl⟩⟩)).trans (uI j 0 _ (Subtype.ext ?_))
   change S.B.aw.ah j z=_
   rw[(S.B.b8 j).source,←S.B.bF j _ _ h,au.bl])
 refine⟨g,(h1 _).trans h0,fun a t=>(h1 _).trans (hp a t),fun j t u=>(h2 _ _).trans ?_⟩
 change(Quot.mk _ (.inr (.inr (j,au.U (au.aC t u),au.Vt (au.aC t u)))):D.uH)=_
 rw[dg.dF,dg.g7]
structure rF(D:kj):Prop where
 tP:a1.{0} (fun j=>(FreeGroup.mk (List.ofFn (D.w j)))⁻¹)
 q7:ConnectedSpace D.pe
 wZ:∃x,¬ab.Topology.d1 (FundamentalGroup D.pe x)
 k3:∃f:C(D.pe,D.uH),¬f.Nullhomotopic∧
  ∀x,f (.mk _ x)= .mk _ (x.map 0 (.map (.map D.p id) (.map D.c id)))
def ou(t:ℕ):Set (Σ j,Fin (D.n j)):={x | t≤Nat.card {k//D.c k=x.1}}
def Z(t:ℕ):ℕ×ℕ:=
 ((D.ou t).ncard,((fun x=>(D.w x.1 x.2).1)'' D.ou t).ncard)
def uj:Prop:=
 {x | ∃k i,D.s (D.b k i)=x}.ncard+D.d≤{x | ∃k i,(D.b k i).1=x}.ncard
def ov:Prop:=∃(F:Finset (Fin D.m)) (L:Finset (Fin D.l)),
 F.Nonempty∧F.card=L.card∧∀j∈F,∀i,(D.w j i).1∈L
structure ph(m:ak.{0})where
 edge:Fin D.e≃Fin m.bd
 dO:Fin D.v≃Fin m.bg
 ai:Fin D.l≃Fin m.aq
 face:Fin D.m≃Fin m.aA
 cy:(Σ j,Fin (D.n j))≃Fin m.ag
 k:∀j,m.X.k (face j)=Nat.card {x//D.c x=j}
 ax:∀q,m.X.ax (cy q)=face q.1
 fL:∀q,m.X.ai (m.W.aD (cy q))=ai (D.w q.1 q.2).1
 sK:∀a,m.X.oD (edge a)↔∃k i,(D.b k i).1=a
 tB:Fin D.e→Bool
 aH:∀a β,m.X.aH (edge a,β)=dO (D.s (a,xor β (tB a)))
namespace ph
variable{D}{m:ak.{0}}(M:D.ph m)
open Finset
include M
lemma ft(a:Fin D.l)(t:ℕ)(q:Σ j,Fin (D.n j)):
  M.cy q∈m.X.ag (M.ai a) t↔q∈D.ou t∧(D.w q.1 q.2).1=a:=by
 unfold ab.bK.bt.ag ou
 rw[mem_filter,m.W.eN,M.fL,M.ax,M.k,M.ai.apply_eq_iff_eq]
 exact and_comm
lemma vQ:D.Z=m.dY:=by
 classical
 funext t
 apply Prod.ext
 ·change(D.ou t).ncard=∑a,(m.X.ag a t).card
  rw[←M.ai.sum_comp,Set.ncard_eq_toFinset_card (D.ou t) (Set.toFinite _),
   card_eq_sum_card_fiberwise (f:=fun q=>(D.w q.1 q.2).1) (t:=univ)
    (fun _ _=>mem_univ _)]
  refine sum_congr rfl fun a _=>card_bij (fun q _=>M.cy q) ?_ ?_ ?_
  ·intro q hq
   rw[mem_filter,Set.Finite.mem_toFinset]at hq
   exact(M.ft a t q).mpr hq
  ·exact fun _ _ _ _ h=>M.cy.injective h
  ·intro q hq
   obtain⟨q,rfl⟩:=M.cy.surjective q
   exact⟨q,by rw[mem_filter,Set.Finite.mem_toFinset];exact(M.ft a t q).mp hq,rfl⟩
 ·change((fun x=>(D.w x.1 x.2).1)'' D.ou t).ncard=(iw m.X t).2
  rw[ml,Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  refine card_bij (fun a _=>M.ai a) ?_ ?_ ?_
  ·intro a ha
   obtain⟨q,hq,rfl⟩:=(Set.Finite.mem_toFinset _).mp ha
   exact mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨M.cy q,(M.ft _ t q).mpr ⟨hq,rfl⟩⟩⟩
  ·exact fun _ _ _ _ h=>M.ai.injective h
  ·intro a ha
   obtain⟨a,rfl⟩:=M.ai.surjective a
   obtain⟨q,hq⟩:=card_pos.mp (mem_filter.mp ha).2
   obtain⟨q,rfl⟩:=M.cy.surjective q
   obtain⟨hr,rfl⟩:=(M.ft a t q).mp hq
   exact⟨_,(Set.Finite.mem_toFinset _).mpr ⟨q,hr,rfl⟩,rfl⟩
lemma bd:{x | ∃k i,(D.b k i).1=x}.ncard=m.X.d2.card:=by
 rw[Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
 refine card_bij (fun a _=>M.edge a) ?_ ?_ ?_
 ·intro a ha
  have ha:∃k i,(D.b k i).1=a:=by simpa using ha
  exact m.X.ec.mpr ((M.sK a).mpr ha)
 ·exact fun _ _ _ _ h=>M.edge.injective h
 ·intro a ha
  obtain⟨a,rfl⟩:=M.edge.surjective a
  exact⟨a,(Set.Finite.mem_toFinset _).mpr ((M.sK a).mp (m.X.ec.mp ha)),rfl⟩
lemma bg:{x | ∃k i,D.s (D.b k i)=x}.ncard=m.X.dB.card:=by
 rw[Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
 refine card_bij (fun a _=>M.dO a) ?_ ?_ ?_
 ·intro a ha
  obtain⟨k,i,rfl⟩:=(Set.Finite.mem_toFinset _).mp ha
  refine mem_image.mpr ⟨(M.edge (D.b k i).1,xor (D.b k i).2 (M.tB (D.b k i).1)),?_,?_⟩
  ·exact mem_product.mpr ⟨m.X.ec.mpr ((M.sK _).mpr ⟨k,i,rfl⟩),mem_univ _⟩
  ·rw[M.aH,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
 ·exact fun _ _ _ _ h=>M.dO.injective h
 ·intro x hx
  obtain⟨⟨a,β⟩,ha,rfl⟩:=mem_image.mp hx
  obtain⟨a,rfl⟩:=M.edge.surjective a
  obtain⟨k,i,rfl⟩:=(M.sK a).mp (m.X.ec.mp (mem_product.mp ha).1)
  refine⟨_,(Set.Finite.mem_toFinset _).mpr ?_,(M.aH _ β).symm⟩
  by_cases h:xor β (M.tB (D.b k i).1)=(D.b k i).2
  ·exact⟨k,i,by rw[h]⟩
  ·obtain⟨i,rfl⟩:=(finRotate _).surjective i
   refine⟨k,i,(D.hs k i).trans ?_⟩
   rw[Bool.eq_not_of_ne h]
lemma aA:∑j,m.X.k j=D.d:=by
 classical
 rw[←M.face.sum_comp]
 simp_rw[M.k,Nat.card_eq_fintype_card]
 rw[←Fintype.card_sigma,Fintype.card_congr (Equiv.sigmaFiberEquiv D.c),Fintype.card_fin]
lemma t9:D.uj↔¬m.X.d2.card< m.X.dB.card+∑j,m.X.k j:=by
 unfold uj
 rw[M.bd,M.bg,M.aA,not_lt]
lemma lv:D.ov↔∃(F:Finset (Fin m.aA)) (L:Finset (Fin m.aq)),
  F.Nonempty∧(∀j∈F,∀a,∀p∈m.X.tL a,m.X.ax p=j→a∈L)∧F.card=L.card:=by
 constructor
 ·rintro⟨F,L,ne,eq,h⟩
  refine⟨F.map M.face.toEmbedding,L.map M.ai.toEmbedding,ne.map,?_,by simpa using eq⟩
  rintro j hj a p hp rfl
  obtain⟨q,rfl⟩:=M.cy.surjective p
  rw[m.W.eN,M.fL]at hp
  rw[M.ax]at hj
  subst hp
  exact mem_map_of_mem _ (h _ ((mem_map' M.face.toEmbedding).mp hj) _)
 ·rintro⟨F,L,ne,h,eq⟩
  refine⟨F.map M.face.symm.toEmbedding,L.map M.ai.symm.toEmbedding,ne.map,
   by simpa using eq,?_⟩
  intro j hj i
  obtain⟨j',xr,rfl⟩:=mem_map.mp hj
  refine mem_map.mpr ⟨M.ai (D.w _ i).1,h j' xr _ (M.cy ⟨_,i⟩) ?_ ?_,
   M.ai.symm_apply_apply _⟩
  ·exact(m.W.eN _ _).mpr (M.fL _)
  ·exact(M.ax _).trans (M.face.apply_symm_apply _)
end ph
lemma rF.np{D:kj}(g:D.rF):
  ∃m∈ak.iZ.{0},Nonempty (D.ph m):=by
 have:=g.q7
 have hv:Nonempty (Fin D.v):=by
  obtain⟨⟨i|⟨a,_⟩|⟨k,_⟩⟩⟩:=(inferInstance:Nonempty D.pe)
  ·exact⟨i⟩
  ·exact⟨D.s (a,true)⟩
  ·exact⟨D.s (D.b k ⟨0,Nat.pos_of_ne_zero (D.hn _)⟩)⟩
 obtain⟨S,pt⟩:=D.h8.qX.{0}
 obtain⟨h,hh⟩:=D.eP S
 obtain⟨g',g0,g1,g2⟩:=D.target S
 obtain⟨f,ne,hf⟩:=g.k3
 have hc:ConnectedSpace S.A.bI.carrier:=h.surjective.connectedSpace h.continuous
 have vd:f=g'.comp (S.f.comp ⟨h,h.continuous⟩):=by
  ext ⟨x⟩
  rw[hf]
  change _=g' (S.f (h (Quot.mk _ x)))
  rw[hh]
  rcases x with i|⟨a,t⟩|⟨k,t,u⟩
  ·exact((congrArg g' (pt i)).trans g0).symm
  ·refine((congrArg g' (S.edge (a,true) t)).trans ((g1 _ _).trans ?_)).symm
   change(Quot.mk _ (.inr (.inl (D.p a,σ (σ t)))):D.uH)=_
   rw[unitInterval.symm_symm]
   rfl
  ·obtain⟨x,rfl⟩:=D.face.surjective k
   refine((congrArg g' (S.dw x (au.aC t u))).trans ((g2 _ _ _).trans ?_)).symm
   rw[←D.ot x]
   rfl
 have k3:¬S.f.Nullhomotopic:=fun hn=>ne (vd▸(hn.comp_left _).comp_right _)
 have hE:Nonempty (Fin D.e):=by
  by_contra he
  rw[not_nonempty_iff]at he
  have hd:IsEmpty (Fin D.d):=⟨fun k=>he.false
   (D.b k ⟨0,Nat.pos_of_ne_zero (D.hn _)⟩).1⟩
  refine k3 ⟨S.B.pt.val,?_⟩
  rw[show S.f=ContinuousMap.const _ S.B.pt.val from ContinuousMap.ext fun x=> ?_]
  obtain⟨i|⟨a,_⟩|⟨k,_⟩,rfl⟩:=D.fq S x
  ·exact pt i
  ·exact he.elim a
  ·exact hd.elim k
 obtain⟨e⟩:=hE
 obtain⟨C⟩:=D.h8.qY
 have tP:a1.{0} D.h8.d4:=by
  rw[show D.h8.d4=_ from funext D.d4]
  exact g.tP
 have aD:∀a,(C.aV S).aH (C.iL a)=C.dO.symm (D.h8.aH a):=by
  intro a
  apply(C.aV S).cX
  rw[←(C.aV S).cA,C.bD,ea.pa]
  refine(S.A.point (D.h8.aH a)).symm.trans ?_
  unfold cQ.point ea.lZ.aV
  rw[Equiv.trans_apply,C.dO.apply_symm_apply]
 refine⟨C.cj S hc e,⟨C.vc S hc e tP,?_,k3⟩,⟨?_⟩⟩
 ·obtain⟨x,hx⟩:=g.wZ
  exact⟨h x,iQ h.toHomotopyEquiv x hx⟩
 exact{
  edge:=C.edge.symm
  dO:=C.dO.symm
  ai:=C.ai.symm
  face:=C.face.symm
  cy:=C.cy.symm
  k j:=by
   change D.k (C.face (C.face.symm j))=_
   rw[C.face.apply_symm_apply,Nat.card_eq_fintype_card]
   rfl
  ax q:=by
   change C.face.symm (D.h8.ax (C.cy (C.cy.symm q)))=_
   rw[C.cy.apply_symm_apply]
   rfl
  fL q:=by
   change(C.jd (C.fL (D.h8.aD (C.cy (C.cy.symm q))))).1=_
   rw[C.cy.apply_symm_apply]
   unfold ea.lZ.fL
   rw[C.jd.apply_symm_apply]
   rfl
  sK a:=by
   refine((C.cj S hc e).aw.n2 _).symm.trans ?_
   constructor
   ·rintro⟨q,t,ht,he⟩
    change(C.iL (D.bY (C.cy q) t)).1=_ at he
    exact⟨_,_,C.edge.symm.injective he⟩
   ·rintro⟨k,i,rfl⟩
    obtain⟨x,rfl⟩:=D.face.surjective k
    let q:Σ j,Fin (D.n j):=⟨x.1,Fin.cast (congrArg D.n (D.ot x)) i⟩
    refine⟨C.cy.symm q,x.2.val,?_,?_⟩
    ·change x.2.val<D.k (C.face (C.face.symm (D.h8.ax (C.cy (C.cy.symm q)))))
     rw[C.face.apply_symm_apply,C.cy.apply_symm_apply]
     exact x.2.2
    ·change(C.iL (D.bY (C.cy (C.cy.symm q)) _)).1=_
     rw[C.cy.apply_symm_apply,D.pg]
     rfl
  tB _:=true
  aH a β:=by
   refine(aD (a,β)).trans ?_
   rw[Bool.xor_true]
   rfl}
end kj
end aa.mY
namespace aa.mY
open Topology unitInterval ab.Topology
open ab.bB
def vR(B:Prop)(z:ℕ→ℕ×ℕ):Prop:=∃(v e d l m:ℕ) (s:Fin e×Bool→Fin v)
 (p:Fin e→Fin l) (c:Fin d→Fin m) (n:Fin m→ℕ) (w:∀j,Fin (n j)→Fin l×Bool)
 (b:∀k,Fin (n (c k))→Fin e×Bool) (U T:Type) (q:T→FreeGroup (Fin l⊕U)),
 let g:=Sum.elim (fun j=> .map .inl (.mk (.ofFn (w j)))) q
 let X:=Q v e d s (n∘c) b
 p.Surjective∧c.Surjective∧(∀k i,w (c k) i=(p (b k i).1,(b k i).2)∧
  s (b k i)=s ((b k (finRotate _ i)).1, !(b k (finRotate _ i)).2))∧
 Subgroup.normalClosure (Set.range g)=⊤∧
 LinearIndependent ℤ (fun x=>Additive.ofMul (Abelianization.of (g x)))∧
 ConnectedSpace X∧(∃x,∀h:FundamentalGroup X x→*Multiplicative ℤ,¬(⇑h).Surjective)∧
 (∃f:C(X,Q 1 l m 0 n w),¬f.Nullhomotopic∧
   ∀x,f (.mk _ x)= .mk _ (x.map 0 (.map (.map p id) (.map c id))))∧
 (∀t,let S:={x:Σ j,Fin (n j) | t≤Nat.card {k//c k=x.1}}
   z t=(S.ncard,((fun x=>(w x.1 x.2).1)'' S).ncard))∧
 (B→{x | ∃k i,s (b k i)=x}.ncard+d≤{x | ∃k i,(b k i).1=x}.ncard∨
   ∃(F:Finset (Fin m)) (L:Finset (Fin l)),F.Nonempty∧F.card=L.card∧
   ∀j∈F,∀i,(w j i).1∈L)
lemma uk{l m:ℕ}{n:Fin m→ℕ}{w:∀j,Fin (n j)→Fin l×Bool}{U T:Type}
  {q:T→FreeGroup (Fin l⊕U)}
  (sP:LinearIndependent ℤ fun x=>Additive.ofMul (Abelianization.of
    (Sum.elim (fun j=>FreeGroup.map Sum.inl (.mk (.ofFn (w j)))) q x)))(j):n j≠0:=by
 intro h
 refine sP.ne_zero (.inl j) ?_
 have hw:List.ofFn (w j)=[]:=List.eq_nil_of_length_eq_zero (by simp[h])
 simp only[Sum.elim_inl]
 rw[hw]
 rfl
lemma rG{l m:ℕ}(r:Fin m→FreeGroup (Fin l))(h:a1.{0} (fun j=>(r j)⁻¹)):
  ∃(U T:Type) (q:T→FreeGroup (Fin l⊕U)),
   Subgroup.normalClosure (Set.range
      (Sum.elim (fun j=>FreeGroup.map Sum.inl (r j)) q))=⊤∧
   LinearIndependent ℤ fun x=>Additive.ofMul (Abelianization.of
      (Sum.elim (fun j=>FreeGroup.map Sum.inl (r j)) q x)):=by
 obtain⟨T,U,q,sP,triv⟩:=h
 let g:=Sum.elim (fun j=>FreeGroup.map Sum.inl (r j)) (fun t=>(q t)⁻¹)
 have uh:aM (fun j=>(r j)⁻¹) q=fun x=>(g x)⁻¹:=by
  funext x
  rcases x with x|x
  ·exact map_inv _ _
  ·exact(inv_inv _).symm
 rw[uh]at sP triv
 refine⟨U,T,fun t=>(q t)⁻¹,?_,?_⟩
 ·change Subgroup.normalClosure (Set.range g)=⊤
  refine top_unique ((?_:⊤≤Subgroup.normalClosure (Set.range fun x=>(g x)⁻¹)).trans
   (Subgroup.normalClosure_le_normal ?_))
  ·intro u _
   exact PresentedGroup.mk_eq_one_iff.mp (triv.elim _ _)
  ·rintro _ ⟨x,rfl⟩
   exact inv_mem (Subgroup.subset_normalClosure ⟨x,rfl⟩)
 ·change LinearIndependent ℤ fun x=>Additive.ofMul (Abelianization.of (g x))
  change LinearIndependent ℤ (fun j=>(bb ℤ (g j)⁻¹).toAdd)at sP
  let e:FreeAbelianGroup (Fin l⊕U)≃+((Fin l⊕U)→₀ ℤ):=FreeAbelianGroup.equivFinsupp _
  have hu:=sP.units_smul (fun _:Fin m⊕T=>(-1:ℤˣ))
  have eq:(fun _:Fin m⊕T=>(-1:ℤˣ))•(fun j=>(bb ℤ (g j)⁻¹).toAdd)=
    (e.toAddMonoidHom.toIntLinearMap∘fun x=>Additive.ofMul (Abelianization.of (g x))):=by
   funext x
   rw[Pi.smul_apply',map_inv,toAdd_inv,←l0,Units.neg_smul,one_smul,neg_neg]
   rfl
  rw[eq]at hu
  exact hu.of_comp
lemma pj(B:Prop)(z:ℕ→ℕ×ℕ):
  vR B z↔∃D:kj,D.rF∧D.Z=z∧(B→D.uj∨D.ov):=by
 constructor
 ·rintro⟨v,e,d,l,m,s,p,c,n,w,b,U,T,q,hp,hc,hw,vP,sP,q7,hz,k3,hZ,hB⟩
  let D:kj:=⟨v,e,d,l,m,s,p,c,n,w,b,hp,hc,fun k i=>(hw k i).1,fun k i=>(hw k i).2,
   uk sP⟩
  refine⟨D,⟨rC _ U T q vP sP,q7,?_,k3⟩,funext fun t=>(hZ t).symm,hB⟩
  obtain⟨x,hx⟩:=hz
  exact⟨x,fun⟨h,hh⟩=>hx h hh⟩
 ·rintro⟨D,g,rfl,hB⟩
  obtain⟨U,T,q,vP,sP⟩:=rG _ g.tP
  obtain⟨x,hx⟩:=g.wZ
  exact⟨D.v,D.e,D.d,D.l,D.m,D.s,D.p,D.c,D.n,D.w,D.b,U,T,q,D.hp,D.hc,
   fun k i=>⟨D.hw k i,D.hs k i⟩,vP,sP,g.q7,⟨x,fun h hh=>hx ⟨h,hh⟩⟩,g.k3,
   fun _=>rfl,hB⟩
end aa.mY
namespace aa
open Set Topology
open scoped unitInterval
variable{V E X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
structure jZ(a b:E→V)(X:Type*)[TopologicalSpace X]where
 pt:V→X
 tC:E→C(I,X)
 zero:∀e,tC e 0=pt (a e)
 one:∀e,tC e 1=pt (b e)
 mi:Function.Injective pt
 fC:∀e t i,tC e t=pt i→t=0∨t=1
 oB:∀e f s t,s≠0→s≠1→tC e s=tC f t→e=f∧s=t
 a0:∀x,(∃i,x=pt i)∨∃e t,x=tC e t
 closed:∀A:Set X,(∀e,IsClosed (tC e ⁻¹' A))→IsClosed A
namespace jZ
variable{a b:E→V}(G:jZ a b X)
lemma fu(p:V→Y)(q:E→C(I,Y))
  (zero:∀e,q e 0=p (a e))(one:∀e,q e 1=p (b e)):
  ∃f:C(X,Y),(∀i,f (G.pt i)=p i)∧∀e t,f (G.tC e t)=q e t:=by
 let d:V⊕E×I→X:=Sum.elim G.pt fun z=>G.tC z.1 z.2
 let u:V⊕E×I→Y:=Sum.elim p fun z=>q z.1 z.2
 have hd:Function.Surjective d:=by
  intro x
  rcases G.a0 x with⟨i,rfl⟩|⟨e,t,rfl⟩
  ·exact⟨.inl i,rfl⟩
  ·exact⟨.inr ⟨e,t⟩,rfl⟩
 have a7 (z i) (hz:d z=G.pt i):u z=p i:=by
  rcases z with j|⟨e,t⟩
  ·exact congrArg p (G.mi hz)
  rcases G.fC e t i hz with rfl|rfl
  ·exact(zero e).trans (congrArg p (G.mi ((G.zero e).symm.trans hz)))
  ·exact(one e).trans (congrArg p (G.mi ((G.one e).symm.trans hz)))
 have ip:Function.FactorsThrough u d:=by
  intro z w he
  by_cases h:∃i,d z=G.pt i
  ·obtain⟨i,hi⟩:=h
   exact(a7 z i hi).trans (a7 w i (he.symm.trans hi)).symm
  rcases z with i|⟨e,s⟩
  ·exact(h ⟨i,rfl⟩).elim
  rcases w with j|⟨f,t⟩
  ·exact(h ⟨j,he⟩).elim
  have uX:s≠0:=by rintro rfl;exact h ⟨_,G.zero e⟩
  have uY:s≠1:=by rintro rfl;exact h ⟨_,G.one e⟩
  obtain⟨rfl,rfl⟩:=G.oB e f s t uX uY he
  rfl
 choose r hr using hd
 let f:=u∘r
 have val (z):f (d z)=u z:=ip (hr _)
 have hc:Continuous f:=by
  refine continuous_iff_isClosed.mpr fun S hs=>G.closed _ fun e=> ?_
  have he:G.tC e ⁻¹' (f ⁻¹' S)=q e ⁻¹' S:=by
   ext t
   change f (d (.inr (e,t)))∈S↔u (.inr (e,t))∈S
   rw[val]
  rw[he]
  exact hs.preimage (q e).continuous
 exact⟨⟨f,hc⟩,fun i=>val (.inl i),fun e t=>val (.inr (e,t))⟩
end jZ
end aa
namespace aa.aB
open Set Topology
open scoped unitInterval
variable{X:Type u}[TopologicalSpace X][T2Space X][CWComplex (univ:Set X)]
lemma pU (A : Set (aV X)) (h : ∀ e, IsClosed (ba e ⁻¹' A)) : IsClosed A := by
 let B:Set X:=Subtype.val '' A
 have hc:IsClosed B:=by
  refine CWComplex.isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell (subset_univ B) ?_
  intro n hn e
  by_cases h1:n=1
  ·subst n
   right
   rw[←iz,←image_preimage_eq_inter_range]
   have eq:((ab.Topology.c1 (aV X)).comp (ba e)) ⁻¹' B=ba e ⁻¹' A:=by
    ext t
    change(ba e t).val∈B↔ba e t∈A
    exact⟨fun⟨y,hy,he⟩=>Set.mem_of_eq_of_mem (show ba e t=y from(Subtype.ext he).symm) hy,
          fun ht=>⟨_,ht,rfl⟩⟩
   rw[eq]
   exact((h e).isCompact.image (ContinuousMap.continuous _)).isClosed
  ·left
   have ht:(2:ℕ∞)≤n:=by exact_mod_cast(show 2≤n by omega)
   exact Disjoint.mono_left (image_subset_iff.mpr fun y _=>y.property)
    (RelCWComplex.disjoint_skeletonLT_openCell (j:=e) ht)
 simpa only[B,preimage_image_eq _ Subtype.val_injective]using hc.preimage
  (continuous_subtype_val (p:=fun x=>x∈aV X))
lemma cX:Function.Injective (point (X:=X)):=by
 intro v w he
 have mem (i:aH X):(point i).val∈RelCWComplex.openCell (C:=(univ:Set X)) 0 i:=
  RelCWComplex.map_zero_mem_openCell (C:=(univ:Set X)) 0 i
 have eq:=RelCWComplex.eq_of_not_disjoint_openCell
  (C:=(univ:Set X)) (Set.not_disjoint_iff.mpr
    ⟨(point v).val,mem v,Set.mem_of_eq_of_mem (congrArg Subtype.val he) (mem w)⟩)
 exact eq_of_heq (Sigma.mk.inj eq).2
def sL(X:Type u)[TopologicalSpace X][T2Space X][CWComplex (univ:Set X)]:
  jZ (left (X:=X)) (right (X:=X)) (aV X) where
 pt:=point
 tC:=ba
 zero:=hQ
 one:=lF
 mi:=cX
 fC:=h6
 oB e f s t hs ht:=nj e f s t (not_or.mpr ⟨hs,ht⟩)
 a0:=a0
 closed:=pU
end aa.aB
namespace aa.mY
open Topology unitInterval ab.Topology ab.bK
open dz.af.aK dz.af.aQ
open ab.Topology.aU.SI
namespace kj
variable(D:kj)
lemma wJ:∃f:C(D.pe,D.uH),
  ∀x,f (.mk _ x)= .mk _ (x.map 0 (.map (.map D.p id) (.map D.c id))):=by
 let g:kn D.v D.e D.d→kn 1 D.l D.m:=fun x=>x.map 0 (.map (.map D.p id) (.map D.c id))
 have hg:Continuous g:=continuous_of_discreteTopology.sumMap
  ((continuous_of_discreteTopology.prodMap continuous_id).sumMap
    (continuous_of_discreteTopology.prodMap continuous_id))
 refine⟨⟨Quot.lift (fun x=>Quot.mk _ (g x)) ?_,
  continuous_quot_lift _ (continuous_quot_mk.comp hg)⟩,fun _=>rfl⟩
 rintro x y (⟨a,t,rfl,rfl⟩|⟨k,t,u,rfl,⟨h,rfl⟩|⟨rfl,i,r,h,rfl⟩⟩)
 ·exact Quot.sound (.inl ⟨D.p a,t,rfl,rfl⟩)
 ·exact Quot.sound (.inr ⟨D.c k,t,u,rfl,.inl ⟨h,rfl⟩⟩)
 ·refine Quot.sound (.inr ⟨D.c k,t,0,rfl,.inr ⟨rfl,i,r,h,?_⟩⟩)
  rw[D.hw k i]
  rfl
end kj
namespace pV
variable{m:ak.{0}}(P:m.al)
def o(m:ak.{0})(a:Fin m.bd):Bool:= !(m.X.aP (m.X.aI (a,true))).2
lemma ow(a:Fin m.bd)(β:Bool):
  m.X.ai (m.X.aI (a,β))=m.X.ai (m.X.aI (a,true)):=by
 cases β
 ·rw[show m.X.aI (a,false)=_ from m.aw.b4 a true]
  unfold bt.oV bt.ai
  rw[m.X.aP.apply_symm_apply]
 ·rfl
lemma rV(a:Fin m.bd)(β:Bool):
  (!(m.X.aP (m.X.aI (a,β))).2)=(β==o m a):=by
 unfold o
 cases β
 ·rw[show m.X.aI (a,false)=_ from m.aw.b4 a true]
  unfold bt.oV
  rw[m.X.aP.apply_symm_apply]
  cases (m.X.aP (m.X.aI (a,true))).2<;>rfl
 ·cases (m.X.aP (m.X.aI (a,true))).2<;>rfl
def aO(j:Fin m.aA):List (Fin m.ag):=(P.aS.ag j).reverse
def pk(j:Fin m.aA)(i:Fin (aO P j).length):Fin m.ag:=(aO P j)[i]
lemma split(j:Fin m.aA)(i:Fin (aO P j).length):
  ∃u v,P.aS.ag j=u++pk P j i::v∧v.length=i:=by
 refine⟨((aO P j).drop (i+1)).reverse,((aO P j).take i).reverse,?_,?_⟩
 ·have h:aO P j=(aO P j).take i++pk P j i::(aO P j).drop (i+1):=by
   unfold pk
   rw[Fin.getElem_fin,List.getElem_cons_drop,List.take_append_drop]
  have h':=congrArg List.reverse h
  unfold aO at h'⊢
  rw[List.reverse_reverse]at h'
  simpa using h'
 ·rw[List.length_reverse,List.length_take]
  exact min_eq_left i.2.le
lemma h9(j:Fin m.aA)(i):m.X.ax (pk P j i)=j:=by
 obtain⟨u,v,h,_⟩:=split P j i
 exact(P.aS.ax j _).mp (by simp[h])
lemma qY(j:Fin m.aA)(p:Fin m.ag)(u v)
  (h:P.aS.ag j=u++p::v)(i:Fin (aO P j).length)(hi:v.length=i):
  pk P j i=p:=by
 have hw:aO P j=v.reverse++p::u.reverse:=by unfold aO;rw[h];simp
 unfold pk
 apply Option.some.inj
 refine(List.getElem?_eq_getElem i.2).symm.trans ((congrArg (·[(i:ℕ)]?) hw).trans ?_)
 rw[List.getElem?_append_right (by simp[hi])]
 simp[hi]
lemma um(j:Fin m.aA)(i:Fin (aO P j).length):
  m.W.next (pk P j i)=pk P j (finRotate _ i):=by
 obtain⟨u,v,h,hv⟩:=split P j i
 have hl:u.length+(v.length+1)=(aO P j).length:=by
  unfold aO;rw[h];simp;omega
 refine Eq.symm ?_
 rcases P.bS.lK j _ u v h with⟨x,hx⟩|⟨hu,x,hx⟩
 ·have wz:=congrArg List.length hx
  simp only[List.length_append,List.length_cons,List.length_nil]at wz
  refine qY P j _ x (pk P j i::v) (h.trans (by rw[hx,List.append_assoc];rfl)) _ ?_
  rw[pT,if_neg (by omega),List.length_cons,hv]
 ·subst hu
  refine qY P j _ x [] (h.trans hx) _ ?_
  rw[pT,if_pos (by simp only[List.length_nil]at hl;omega)]
  rfl
def cy:(Σ j,Fin (aO P j).length)≃Fin m.ag:=
 Equiv.ofBijective (fun q=>pk P q.1 q.2) (by
  constructor
  ·rintro⟨j,i⟩ ⟨j',i'⟩ h
   change pk P j i=pk P j' i' at h
   obtain rfl:j=j':=by rw[←h9 P j i,h,h9]
   have hn:(aO P j).Nodup:=List.nodup_reverse.mpr (P.aS.unique j)
   exact congrArg (Sigma.mk j) (Fin.ext ((hn.getElem_inj_iff).mp h))
  ·intro p
   obtain⟨u,v,h⟩:=List.append_of_mem ((P.aS.ax _ p).mpr rfl)
   have hl:v.length<(aO P (m.X.ax p)).length:=by
    unfold aO;rw[h];simp
   exact⟨⟨_,⟨v.length,hl⟩⟩,qY P _ p u v h _ rfl⟩)
def cell(m:ak.{0}):(Σ j,Fin (m.X.k j))≃Fin (∑j,m.X.k j):=finSigmaFinEquiv
def lift(k:Fin (∑j,m.X.k j))(i:Fin (aO P ((cell m).symm k).1).length):m.lJ:=
 m.aw.cq (pk P _ i) ((cell m).symm k).2
lemma pW(k:Fin (∑j,m.X.k j))(i:Fin (aO P ((cell m).symm k).1).length):
  (((cell m).symm k).2:ℕ)< m.X.k (m.X.ax (pk P _ i)):=by
 rw[h9]
 exact((cell m).symm k).2.2
def aN(m:ak.{0})(a:Fin m.bd×Bool):Fin m.bg:=
 m.X.aH (a.1,xor a.2 (o m a.1))
def q3(j:Fin m.aA)(i:Fin (aO P j).length):Fin m.aq×Bool:=
 (m.X.ai (m.W.aD (pk P j i)),!(m.X.aP (m.W.aD (pk P j i))).2)
def ks (k:Fin (∑j,m.X.k j))(i:Fin (aO P ((cell m).symm k).1).length):
  Fin m.bd×Bool:=
 ((lift P k i).1,(lift P k i).2==o m (lift P k i).1)
def i8(P:m.al)(e:Fin m.bd):kj where
 v:=m.bg
 e:=m.bd
 d:=∑j,m.X.k j
 l:=m.aq
 m:=m.aA
 s:=aN m
 p a:=m.X.ai (m.X.aI (a,true))
 c k:=((cell m).symm k).1
 n j:=(aO P j).length
 w:=q3 P
 b:=ks P
 hp:=P.pQ e
 hc j:=⟨cell m ⟨j,⟨0,m.cy j⟩⟩,
  congrArg Sigma.fst ((cell m).symm_apply_apply (⟨j,⟨0,m.cy j⟩⟩:Σ j,Fin (m.X.k j)))⟩
 hw k i:=by
  have h:=m.aw.de _ _ (pW P k i)
  unfold q3
  rw[←h]
  exact Prod.ext (ow _ _) (rV _ _)
 hs k i:=by
  have h:=m.aw.qv _ _ (pW P k i)
  rw[um]at h
  have e1 (a:m.lJ):xor (a.2==o m a.1) (o m a.1)= !a.2:=by
   cases a.2<;>cases o m a.1<;>rfl
  have e2 (a:m.lJ):xor (!(a.2==o m a.1)) (o m a.1)=a.2:=by
   cases a.2<;>cases o m a.1<;>rfl
  unfold aN ks
  dsimp only
  rw[e1,e2]
  exact h
 hn j h:=P.oJ j (by
  unfold aO at h
  exact List.eq_nil_of_length_eq_zero ((List.length_reverse).symm.trans h))
variable(e:Fin m.bd)
def up:kn m.bg m.bd (∑j,m.X.k j)→m.aN.carrier
 | .inl i=>m.c5 i
 | .inr (.inl (a,t))=>m.bD P.aN.edge (a,o m a) t
 | .inr (.inr (k,t,u))=>m.cd (P.face ((cell m).symm k)) (au.aC t u)
lemma pl(a:Fin m.bd)(β:Bool)(t:I):
  m.bD P.aN.edge (a,!β) (σ t)=m.bD P.aN.edge (a,β) t:=by
 rw[←P.jB,←P.jB]
 unfold ak.al.hX
 cases β<;>simp
lemma pn(a:m.lJ)(r:I):
  m.bD P.aN.edge (a.1,o m a.1) (bif a.2==o m a.1 then r else σ r)=
   m.bD P.aN.edge a r:=by
 obtain⟨a,β⟩:=a
 by_cases h:β=o m a
 ·subst h
  simp
 ·rw[show o m a= !β by revert h;cases β<;>cases o m a<;>simp]
  have:(β== !β)=false:=by cases β<;>rfl
  simp only[this,cond_false]
  exact pl P a β r
lemma mZ(k:Fin (∑j,m.X.k j))(i:Fin (aO P ((cell m).symm k).1).length)(r t:I)
  (h:(t*(aO P ((cell m).symm k).1).length:ℝ)=i+r):
  m.cd (P.face ((cell m).symm k)) (au.aC t 0)=m.bD P.aN.edge (lift P k i) r:=by
 obtain⟨u,v,hw,hv⟩:=split P _ i
 refine P.a8 _ _ _ u v hw r t ?_
 rw[hv,←h]
 unfold aO
 rw[List.length_reverse]
lemma l1(j):Continuous (m.cd j):=
 ((a4 (X:=m.aN.carrier) 2 m.aN.la).ah j).continuous
lemma gV:Continuous (up P):=by
 refine continuous_sum_dom.mpr ⟨continuous_of_discreteTopology,continuous_sum_dom.mpr ⟨?_,?_⟩⟩
 ·exact continuous_prod_of_discrete_left.mpr fun a=>(m.bD P.aN.edge (a,o m a)).continuous
 ·exact continuous_prod_of_discrete_left.mpr fun a=>
   (l1 _).comp kj.eY
lemma rE(x y)(h:ui m.bg m.bd (∑j,m.X.k j) (aN m)
  (fun k=>(aO P ((cell m).symm k).1).length) (ks P) x y):up P x=up P y:=by
 rcases h with⟨a,_|_,rfl,rfl⟩|⟨k,t,u,rfl,⟨h,rfl⟩|⟨rfl,i,r,h,rfl⟩⟩
 ·refine(P.aN.cA (a,o m a)).trans ?_
  change _=m.c5 (m.X.aH (a,xor false (o m a)))
  rw[Bool.false_xor]
 ·change m.bD P.aN.edge (a,o m a) 1=m.c5 (m.X.aH (a,xor true (o m a)))
  rw[Bool.true_xor,←P.aN.cA,←pl P a (o m a) 1,unitInterval.symm_one]
 ·exact P.bF _ t u h
 ·exact(mZ P k i r t h).trans (pn P _ r).symm
lemma down:∃g:C(m.aN.carrier,(i8 P e).pe),∀x,g (up P x)=Quot.mk _ x:=by
 let D:=i8 P e
 have hq:Continuous (Quot.mk (ui D.v D.e D.d D.s (D.n∘D.c) D.b)):=continuous_quot_mk
 let G:=aB.sL m.aN.carrier
 have bY (a:Fin m.bd) (β:Bool):aB.ba (X:=m.aN.carrier) (P.aN.edge a)
   (if β then 0 else 1)=aB.point (X:=m.aN.carrier) (m.dO (m.X.aH (a,β))):=by
  apply Subtype.ext
  refine Eq.trans ?_ (P.aN.cA (a,β))
  rw[←P.jB]
  unfold ak.al.hX
  cases β<;>simp
 let q (a:Fin m.bd):C(I,D.pe):=
  ⟨fun t=>Quot.mk _ (.inr (.inl (a,bif o m a then t else σ t))),hq.comp (by
    cases o m a<;>simp only[cond_true,cond_false]<;>fun_prop)⟩
 have qz (a:Fin m.bd) (β:Bool):
   q a (if β then 0 else 1)=Quot.mk _ (.inl (m.X.aH (a,β))):=by
  refine(congrArg (Quot.mk _) ?_).trans
   ((Quot.sound (.inl ⟨a,xor β (o m a),rfl,rfl⟩)).trans (congrArg (Quot.mk _) ?_))
  ·change(Sum.inr (.inl (a,_)):kn D.v D.e D.d)=_
   cases β<;>cases o m a<;>simp
  ·change(Sum.inl (m.X.aH (a,xor (xor β (o m a)) (o m a))):kn D.v D.e D.d)=_
   rw[Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
 obtain⟨g0,h0,hp⟩:=G.fu (Y:=D.pe) (fun i=>Quot.mk _ (.inl (m.dO.symm i)))
  (fun a=>q (P.aN.edge.symm a))
  (fun a=>by
    obtain⟨a,rfl⟩:=P.aN.edge.surjective a
    have h:=(bY a true).symm.trans (G.zero (P.aN.edge a))
    rw[←G.mi h,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact qz a true)
  (fun a=>by
    obtain⟨a,rfl⟩:=P.aN.edge.surjective a
    have h:=(bY a false).symm.trans (G.one (P.aN.edge a))
    rw[←G.mi h,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact qz a false)
 have hw (a:m.lJ) (r:I):g0 (P.hX a r)=
   Quot.mk _ (.inr (.inl (a.1,bif a.2==o m a.1 then r else σ r))):=by
  refine(hp (P.aN.edge a.1) _).trans ?_
  rw[Equiv.symm_apply_apply]
  refine congrArg (fun z:I=>Quot.mk (ui D.v D.e D.d D.s (D.n∘D.c) D.b)
   (Sum.inr (Sum.inl (a.1,z)))) ?_
  cases a.2<;>cases o m a.1<;>simp
 let A:=a4 (X:=m.aN.carrier) 2 m.aN.la
 have uI (k:Fin D.d) (t:I) (y:aB.aV m.aN.carrier)
   (hy:y.val=m.cd (P.face ((cell m).symm k)) (au.aC t 0)):
   Quot.mk _ (.inr (.inr (k,t,0)))=g0 y:=by
  obtain⟨i,r,h⟩:=jC (D.hn (D.c k)) t
  rw[show y=P.hX (lift P k i) r from
   Subtype.ext (hy.trans ((mZ P k i r t h).trans (P.jB _ _).symm)),hw]
  exact Quot.sound (.inr ⟨k,t,0,rfl,.inr ⟨rfl,i,r,h,rfl⟩⟩)
 obtain⟨g,h1,h2⟩:=dv.fu A g0
  (fun k=>⟨fun z=>Quot.mk _ (.inr (.inr (cell m (P.face.symm k),au.U z,au.Vt z))),
    hq.comp (continuous_inr.comp (continuous_inr.comp (continuous_const.prodMk
     (au.dE.prodMk au.cC))))⟩) (by
  intro k z hz
  have hk:m.cd (P.face ((cell m).symm (cell m (P.face.symm k))))=m.cd k:=by
   rw[Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  rcases au.bk z hz with h|h
  ·change(Quot.mk _ (.inr (.inr (cell m (P.face.symm k),au.U z,au.Vt z))):D.pe)=_
   rw[h]
   refine uI _ _ _ ?_
   rw[hk,←h,au.bl]
   rfl
  ·refine(Quot.sound (.inr ⟨_,_,_,rfl,.inl ⟨h,rfl⟩⟩)).trans (uI _ 0 _ ?_)
   rw[←P.bF _ _ _ h,hk,au.bl]
   rfl)
 refine⟨g,?_⟩
 rintro(i|⟨a,t⟩|⟨k,t,u⟩)
 ·refine(h1 (aB.point (X:=m.aN.carrier) (m.dO i))).trans ((h0 _).trans ?_)
  rw[Equiv.symm_apply_apply]
  rfl
 ·change g (m.bD P.aN.edge (a,o m a) t)=_
  rw[←P.jB]
  refine(h1 _).trans ((hw _ _).trans ?_)
  rw[beq_self_eq_true]
  rfl
 ·refine(h2 _ _).trans ?_
  change(Quot.mk _ (.inr (.inr (cell m (P.face.symm (P.face ((cell m).symm k))),
   au.U (au.aC t u),au.Vt (au.aC t u)))):D.pe)=_
  rw[dg.dF,dg.g7,Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  rfl
lemma fq:Function.Surjective (up P):=by
 intro x
 obtain⟨y|⟨k,z⟩,rfl⟩:=
  (a4 (X:=m.aN.carrier) 2 m.aN.la).aG.surjective x
 ·rcases aB.a0 y with⟨i,rfl⟩|⟨a,t,rfl⟩
  ·obtain⟨i,rfl⟩:=m.dO.surjective i
   exact⟨.inl i,rfl⟩
  ·obtain⟨a,rfl⟩:=P.aN.edge.surjective a
   refine⟨.inr (.inl (a,bif true==o m a then t else σ t)),?_⟩
   exact pn P (a,true) t
 ·obtain⟨j,rfl⟩:=P.face.surjective k
  refine⟨.inr (.inr (cell m j,au.U z,au.Vt z)),?_⟩
  change m.cd (P.face ((cell m).symm (cell m j))) (au.aC (au.U z) (au.Vt z))=_
  rw[au.bl,Equiv.symm_apply_apply]
  rfl
lemma eP:∃h:(i8 P e).pe≃ₜ m.aN.carrier,∀x,h (Quot.mk _ x)=up P x:=by
 obtain⟨g,hg⟩:=down P e
 let a:(i8 P e).pe→m.aN.carrier:=Quot.lift (up P) (rE P)
 have ha:Continuous a:=continuous_quot_lift _ (gV P)
 refine⟨⟨⟨a,g,?_,?_⟩,ha,g.continuous⟩,fun _=>rfl⟩
 ·rintro⟨x⟩
  exact hg x
 ·intro y
  obtain⟨x,rfl⟩:=fq P y
  exact congrArg a (hg x)
def vS:kn 1 m.aq m.aA→m.aS.carrier
 | .inl _=>P.aS.aj.pt.val
 | .inr (.inl (a,t))=>(P.aS.aj.b.edge a (σ t)).val
 | .inr (.inr (j,t,u))=>P.aS.aw.ah j (au.aC t u)
lemma uo(x y)
  (h:ui 1 m.aq m.aA 0 (fun j=>(aO P j).length) (q3 P) x y):
  vS P x=vS P y:=by
 rcases h with⟨a,_|_,rfl,rfl⟩|⟨j,t,u,rfl,⟨h,rfl⟩|⟨rfl,i,r,h,rfl⟩⟩
 ·exact congrArg Subtype.val (by simp:P.aS.aj.b.edge a (σ 0)=_)
 ·exact congrArg Subtype.val (by simp:P.aS.aj.b.edge a (σ 1)=_)
 ·exact(P.aS.aj.bF j t u h).trans (P.aS.aj.bF j 0 0 (.inl rfl)).symm
 ·obtain⟨u,v,hw,hv⟩:=split P j i
  have h1:=P.a8 j ⟨0,m.cy j⟩ _ u v hw r t (by
   rw[hv]
   refine Eq.trans ?_ h
   exact congrArg (fun n:ℕ=>(t*n:ℝ)) (List.length_reverse (as:=P.aS.ag j)).symm)
  refine(P.j9 ⟨j,⟨0,m.cy j⟩⟩ _).symm.trans ((congrArg m.f h1).trans ?_)
  rw[P.aN.df,m.aw.de _ _ (by rw[h9];exact m.cy j),P.cL]
  refine congrArg (fun z=>(P.aS.aj.b.edge _ z).val) ?_
  change _=σ (bif !(m.X.aP (m.W.aD (pk P j i))).2 then r else σ r)
  cases (m.X.aP (m.W.aD (pk P j i))).2<;>simp
lemma target:∃g:C(Q 1 m.aq m.aA 0 (fun j=>(aO P j).length) (q3 P),
  m.aS.carrier),∀x,g (Quot.mk _ x)=vS P x:=by
 refine⟨⟨Quot.lift (vS P) (uo P),continuous_quot_lift _ ?_⟩,fun _=>rfl⟩
 refine continuous_sum_dom.mpr ⟨continuous_const,continuous_sum_dom.mpr ⟨?_,?_⟩⟩
 ·exact continuous_prod_of_discrete_left.mpr fun a:Fin m.aq=>
   continuous_subtype_val.comp ((P.aS.aj.b.edge a).continuous.comp continuous_symm)
 ·exact continuous_prod_of_discrete_left.mpr fun a:Fin m.aA=>
   (P.aS.aw.ah a).continuous.comp kj.eY
lemma d4(j:Fin m.aA):
  (FreeGroup.mk (List.ofFn (q3 P j)))⁻¹=
    aY m.X ((P.aS.ag j).map m.W.aD):=by
 have h:List.ofFn (q3 P j)=(aO P j).map
   fun p=>(m.X.ai (m.W.aD p),!(m.X.aP (m.W.aD p)).2):=by
  refine Eq.trans ?_ (congrArg _ (List.ofFn_getElem (xs:=aO P j)))
  rw[List.map_ofFn]
  rfl
 rw[h,FreeGroup.inv_mk]
 unfold aO aY FreeGroup.invRev
 rw[←List.map_reverse,←List.map_reverse,List.reverse_reverse,List.map_map,List.map_map]
 induction P.aS.ag j with
 | nil=>rfl
 | cons a l ih=>
  rw[List.map_cons,List.map_cons,List.prod_cons,←ih]
  unfold cL
  simp only[Function.comp_apply,Bool.not_not]
  change FreeGroup.mk ([_]++_)=_
  rw[←FreeGroup.mul_mk]
  congr 1
  cases (m.X.aP (m.W.aD a)).2<;>rfl
lemma lf (z : m.t6) (k3 : m.dJ) : (i8 P e).rF := by
 obtain⟨h,hh⟩:=eP P e
 obtain⟨g,hg⟩:∃g:C((i8 P e).uH,m.aS.carrier),∀x,g (Quot.mk _ x)=vS P x:=
  target P
 obtain⟨f,hf⟩:=(i8 P e).wJ
 have:=m.sc
 refine⟨?_,h.symm.surjective.connectedSpace h.symm.continuous,?_,f,fun hn=>k3 ?_,hf⟩
 ·have h:a1.{0} (fun j=>(FreeGroup.mk (List.ofFn (q3 P j)))⁻¹):=by
   rw[funext (d4 P)]
   exact P.aS.bT
  exact h
 ·obtain⟨x,hx⟩:=z
  exact⟨h.symm x,iQ h.symm.toHomotopyEquiv x hx⟩
 ·have vd:m.f=(g.comp f).comp ⟨h.symm,h.symm.continuous⟩:=by
   refine ContinuousMap.ext fun y=> ?_
   obtain⟨x,rfl⟩:=h.surjective y
   change _=g (f (h.symm (h x)))
   rw[h.symm_apply_apply]
   obtain⟨x⟩:=x
   rw[hh,hf,hg]
   rcases x with i|⟨a,t⟩|⟨k,t,u⟩
   ·exact P.lL k3 i
   ·refine (P.aN.df (a,o m a) t).trans ((P.cL _ _).trans ?_)
    have hd:=rV (m:=m) a (o m a)
    rw[beq_self_eq_true,Bool.not_eq_true']at hd
    have vd:∀(l:Fin m.aq) (β:Bool),l=m.X.ai (m.X.aI (a,true))→
           β=false→(P.aS.aj.b.edge l (if β then t else σ t)).val=
            (P.aS.aj.b.edge (m.X.ai (m.X.aI (a,true))) (σ t)).val:=by
          rintro _ _ rfl rfl
          rfl
    exact vd _ _ (ow a _) hd
   ·exact P.j9 _ _
  rw[vd]
  exact(hn.comp_right g).comp_left _
lemma tD:Nonempty ((i8 P e).ph m):=⟨{
 edge:= .refl _
 dO:= .refl _
 ai:= .refl _
 face:= .refl _
 cy:=cy P
 k j:=by
  refine Eq.trans ?_ (Nat.card_congr ((cell m).subtypeEquiv
   (p:=fun x:(Σ j,Fin (m.X.k j))=>x.1=j)
   (q:=fun k=>((cell m).symm k).1=j) fun x=>by rw[Equiv.symm_apply_apply]))
  rw[Nat.card_congr (Equiv.sigmaSubtype (β:=fun j=>Fin (m.X.k j)) j),Nat.card_fin]
  rfl
 ax q:=h9 P q.1 q.2
 fL _:=rfl
 sK a := by
  refine(m.aw.n2 _).symm.trans ⟨?_,?_⟩
  ·rintro⟨p,t,ht,he⟩
   obtain⟨⟨j,i⟩,rfl⟩:=(cy P).surjective p
   have uA:t< m.X.k j:=lt_of_lt_of_eq ht (congrArg m.X.k (h9 P j i))
   have vd:∀q:Σ j,Fin (m.X.k j),q=⟨j,⟨t,uA⟩⟩→∃i':Fin (aO P q.1).length,
         (m.aw.cq (pk P q.1 i') q.2).1=a:=by
    rintro _ rfl
    exact⟨i,he⟩
   exact⟨cell m ⟨j,⟨t,uA⟩⟩,vd _ (Equiv.symm_apply_apply _ _)⟩
  ·rintro⟨k,i,rfl⟩
   exact⟨pk P _ i,_,pW P k i,rfl⟩
 tB:=o m
 aH a β:=by
  change _=m.X.aH (a,xor (xor β (o m a)) (o m a))
  rw[Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  rfl}⟩
end pV
lemma uq{m:ak.{0}}(P:m.al)(z:m.t6)(k3:m.dJ):
  ∃D:kj,D.rF∧Nonempty (D.ph m):=by
 obtain⟨v⟩:=m.rp
 obtain⟨a,_⟩:=m.eR k3 v
 exact⟨_,pV.lf P a.1 z k3,pV.tD P a.1⟩
end aa.mY
namespace aa.ox
open Finset
lemma k9{E:Type*}[Fintype E](x:E→ℚ):
  ∃(d:ℚ) (w:E→ℤ),d≠0∧(fun e=>(w e:ℚ))=d•x:=by
 let D:=∏e,(x e).den
 have hD:D≠0:=prod_ne_zero_iff.mpr (fun e _=>(x e).den_ne_zero)
 have hd:∀e,(x e).den∣D:=fun e=>dvd_prod_of_mem _ (mem_univ e)
 choose k hk using hd
 refine⟨D,fun e=>(k e:ℤ)*(x e).num,Nat.cast_ne_zero.mpr hD, ?_⟩
 funext e
 rw[Pi.smul_apply,smul_eq_mul,hk e,Nat.cast_mul,mul_comm (↑(x e).den:ℚ),mul_assoc,
  Rat.den_mul_eq_num,Int.cast_mul,Int.cast_natCast]
variable{E V J:Type*}[Fintype E][Fintype V][Fintype J]
variable[DecidableEq E]
def b9(p:(E→ℤ)→+(J→ℤ)):(E→ℚ)→ₗ[ℚ] (J→ℚ) where
 toFun x j:=∑e,x e*(p (Pi.single e 1) j:ℚ)
 map_add' x y:=by funext j;simp[add_mul,sum_add_distrib]
 map_smul' c w:=by funext j;simp[mul_sum,mul_assoc]
omit [Fintype J]in
lemma nk(p:(E→ℤ)→+(J→ℤ))(w:E→ℤ)(j:J):
  b9 p (fun e=>(w e:ℚ)) j=(p w j:ℚ):=by
 have he:∑e,w e•(Pi.single e (1:ℤ):E→ℤ)=w:=by
  simp_rw[←Pi.single_smul,zsmul_eq_mul,mul_one]
  exact Finset.univ_sum_single w
 have hi:=congrArg (fun x=>p x j) he
 simp only[map_sum,map_zsmul,Finset.sum_apply,Pi.smul_apply]at hi
 simp only[zsmul_eq_mul]at hi
 rw[←hi]
 simp[b9]
def delta(l r:E→V):(V→ℚ)→ₗ[ℚ] (E→ℚ) where
 toFun x e:=x (r e)-x (l e)
 map_add' x y:=by funext e;simp only[Pi.add_apply];ring
 map_smul' c x:=by funext e;simp[mul_sub]
def f1(l r:E→V)(p:(E→ℤ)→+(J→ℤ)):Prop:=
 ∀w,p w=0→∃f:V→ℤ,∀e,w e=f (r e)-f (l e)
omit [Fintype J] [Fintype V]in
lemma ve{l r:E→V}{p:(E→ℤ)→+(J→ℤ)}(h:f1 l r p):
  (b9 p).ker≤(delta l r).range:=by
 intro x hx
 obtain⟨d,w,hd,hw⟩:=k9 x
 have hc:p w=0:=by
  funext j
  apply Int.cast_injective (α:=ℚ)
  rw[Pi.zero_apply,Int.cast_zero,←nk,hw,map_smul,LinearMap.mem_ker.mp hx,smul_zero]
  rfl
 obtain⟨f,hf⟩:=h w hc
 have he:delta l r (fun v=>(f v:ℚ))=d•x:=by
  rw[←hw]
  funext e
  rw[hf,Int.cast_sub]
  rfl
 exact⟨d⁻¹•(fun v=>(f v:ℚ)),by rw[map_smul,he,inv_smul_smul₀ hd]⟩
omit [DecidableEq E]in
lemma bound[Nonempty V]{l r:E→V}{p:(E→ℤ)→+(J→ℤ)}
  (h:f1 l r p):
  Nat.card E<Nat.card V+Nat.card J:=by
 classical
 obtain⟨v⟩:=‹Nonempty V›
 have ht:(delta l r).ker≠⊥:=by
  intro he
  have hc:(fun _:V=>(1:ℚ))∈(delta l r).ker:=by
   apply LinearMap.mem_ker.mpr
   funext e
   exact sub_self _
  rw[he,Submodule.mem_bot]at hc
  exact one_ne_zero (congrFun hc v)
 have hp:0<Module.finrank ℚ (delta l r).ker:=
  Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr ht)
 have hg:=(delta l r).finrank_range_add_finrank_ker
 have he:=(b9 p).finrank_range_add_finrank_ker
 have hi:=Submodule.finrank_mono (ve h)
 have hf:=(b9 p).range.finrank_le
 rw[Module.finrank_pi]at hg he hf
 simp only[Nat.card_eq_fintype_card]
 omega
omit [DecidableEq E]in
lemma tE{E' V':Type*}[Nonempty V]{l' r':E'→V'}
  {p:(E'→ℤ)→+(J→ℤ)}(h:f1 l' r' p)
  (e:E→E')(inj:Function.Injective e)(v:V→V')(l r:E→V)
  (hl:∀i,v (l i)=l' (e i))(hr:∀i,v (r i)=r' (e i)):
  Nat.card E<Nat.card V+Nat.card J:=by
 classical
 let g (w:E→ℤ) (j:E'):=if hj:∃i,e i=j then w hj.choose else 0
 let ext:(E→ℤ)→+(E'→ℤ):={
  toFun:=g
  map_zero':=by funext j;simp[g]
  map_add' x y:=by funext j;simp only[g,Pi.add_apply];split<;>simp}
 have he (w:E→ℤ) (i:E):ext w (e i)=w i:=by
  have mem:∃a,e a=e i:=⟨i,rfl⟩
  change(if hj:∃a,e a=e i then w hj.choose else 0)=w i
  rw[dif_pos mem,inj mem.choose_spec]
 apply bound (l:=l) (r:=r) (p:=p.comp ext)
 intro w hw
 obtain⟨f,hf⟩:=h (ext w) hw
 refine⟨fun i=>f (v i),fun i=> ?_⟩
 change w i=f (v (r i))-f (v (l i))
 rw[hr,hl,←hf,he]
end aa.ox
namespace aa
open Set Metric Topology ab.Topology
open dz.af.aK dz.af.aQ
namespace po
open aB
variable{X:Type*}[TopologicalSpace X][T2Space X][CWComplex (univ:Set X)][CWComplex.Finite (univ:Set X)]
def q0(hd:b7 (univ:Set X)):
  (edge X→ℤ)→+(RelCWComplex.cell (univ:Set X) 2→ℤ) where
 toFun w j:=aT.iA ((ga w).comp (dv.attach (a4 2 hd) j))
 map_zero':=by
  funext j
  rw[map_zero]
  exact map_zero aT.iA
 map_add' w v:=by
  funext j
  rw[map_add]
  exact map_add aT.iA ((ga w).comp (dv.attach (a4 2 hd) j))
   ((ga v).comp (dv.attach (a4 2 hd) j))
variable[ConnectedSpace X][LocallyPathConnectedSpace X]
lemma oy(hd:b7 (univ:Set X))(x:X)
  (hn:¬d1 (FundamentalGroup X x)):
  ox.f1 left right (q0 hd):=by
 intro w hw
 let a:=a4 2 hd
 have hp (j):aT.iA ((ga w).comp (dv.attach a j))=0:=congrFun hw j
 choose d h using fun j=>aT.b9 _ (hp j)
 obtain⟨f,hl,_⟩:=dv.fu a (ga w) d
  (fun j z hz=>h j ⟨z.val,by rw[mem_sphere,dist_zero_right];exact hz⟩)
 obtain⟨g,hg⟩:=aT.lift x hn f
 exact sn w (g.comp (c1 a.aL)) (fun y=>(hg y.val).trans (hl y))
end po
namespace ak.al
lemma oz{m:ak}(P:al m)(k3:m.dJ)(z:m.t6):
  m.X.d2.card< m.X.dB.card+∑j,m.X.k j:=by
 obtain⟨j⟩:=P.qS k3 z
 obtain⟨p,_⟩:=m.W.cu j
 have uZ:(m.aw.cq p 0).1∈m.X.d2:=
  m.X.ec.mpr ((m.aw.n2 _).mp ⟨p,0,m.cy _,rfl⟩)
 let bW (b:Bool) (e:↥m.X.d2):↥m.X.dB:=
  ⟨m.X.aH (e.val,b),Finset.mem_image.mpr
    ⟨(e.val,b),Finset.mem_product.mpr ⟨e.property,Finset.mem_univ _⟩,rfl⟩⟩
 let:Nonempty ↥m.X.dB:=⟨bW true ⟨_,uZ⟩⟩
 obtain⟨x,hx⟩:=z
 let:=m.aN.aF
 let:CWComplex.Finite (univ:Set m.aN.carrier):=ak.bU _ m.sf
 let:=m.sc
 let:=m.aN.cb
 let:Finite (RelCWComplex.cell (univ:Set m.aN.carrier) 2):=
  RelCWComplex.FiniteType.finite_cell 2
 let:Fintype (RelCWComplex.cell (univ:Set m.aN.carrier) 2):=Fintype.ofFinite _
 let G:=iM.aV P
 have he:Nat.card ↥m.X.d2<Nat.card ↥m.X.dB+
   Nat.card (RelCWComplex.cell m.aN.carrier 2):=by
  refine ox.tE (po.oy (X:=m.aN.carrier) m.aN.la x hx)
   (fun e:↥m.X.d2=>G.edge e.val) (fun _ _ h=>Subtype.ext (G.edge.injective h))
   (fun v:↥m.X.dB=>G.dO v.val) (bW true) (bW false) ?_ ?_
  all_goals
   intro e
   simp only[bW,←P.pS]
   simp[cQ.aH,G]
 rw[←Nat.card_congr P.face,Nat.card_sigma]at he
 simpa only[Nat.card_eq_fintype_card,Fintype.card_coe,Fintype.card_fin]using he
end ak.al
end aa
namespace aa.mY
open Finset Topology unitInterval ab.Topology ab.bK
open ab.bB
lemma rQ{B:Type}[DecidableEq B](u:FreeGroup B)(j:B):
  (bb ℤ u).toAdd j=
    (FreeGroup.lift (fun k=>Multiplicative.ofAdd (if k=j then(1:ℤ)else 0)) u).toAdd:=by
 have h:(AddMonoidHom.toMultiplicative (Finsupp.applyAddHom (M:=ℤ) j)).comp (bb ℤ)=
   FreeGroup.lift (fun k=>Multiplicative.ofAdd (if k=j then(1:ℤ)else 0)):=by
  refine FreeGroup.ext_hom _ _ fun b=> ?_
  rw[FreeGroup.lift_apply_of,MonoidHom.comp_apply,ed]
  exact congrArg Multiplicative.ofAdd (Finsupp.single_apply)
 exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h u)
lemma tF{B:Type}{u v:FreeGroup B}(h:(bb ℤ u).toAdd=(bb ℤ v).toAdd):
  Abelianization.of u=Abelianization.of v:=by
 rw[←l0,←l0]at h
 exact Additive.ofMul.injective ((FreeAbelianGroup.equivFinsupp B).injective h)
lemma ur(h:OMA.R_wp_whitehead_conjecture_R2.H1):cz:=by
 apply j5
 intro G _ m _ w hw
 rw[injective_iff_map_eq_one]
 intro g hg
 refine h G m w (fun i=> ?_) g ((dC w g).mp hg)
 refine tF (Finsupp.ext fun j=> ?_)
 rw[rQ]
 refine(congrArg Multiplicative.toAdd (hw i j)).trans ?_
 rw[rQ,FreeGroup.lift_apply_of]
lemma tG{m:ak.{0}}(P:m.al)(z:m.t6)(k3:m.dJ)
  (ur:cz)(F:Finset (Fin m.aA))(L:Finset (Fin m.aq))(ne:F.Nonempty)
  (hs:∀j∈F,∀a,∀p∈m.X.tL a,m.X.ax p=j→a∈L)(eq:F.card=L.card):
  ∃n∈ak.iZ.{0},n.dY=dI m.X F L:=by
 obtain⟨r,ct,triv,s5⟩:=P.aS.cW.lv ur F L ne hs eq
 have hc:=P.aS.aj.i9 F L (P.aS.dD F L hs) r ct triv s5
 have cF:=P.aS.cW.kO ur F L ne hs eq
 have gr:=P.kx F L hs k3 z hc
 obtain⟨S⟩:=P.bX F L hs cF
 obtain⟨N,⟨A⟩⟩:=S.iB eq cF gr
 obtain⟨p,q,ux,n1,sq,nZ⟩:=N.mx.aC
 let:=au.ao.cw P.aS.aj
 let:=P.aS.aj.hM
 let D:=P.aS.aj.b0 F L (P.aS.dD F L hs)
 have he:N.cj.dJ:=ja D p q sq nZ hc k3
 exact⟨N.cj,⟨⟨A.ud⟩,ak.pC p ux n1 z,he⟩,N.ij.dY⟩
lemma tH{n:ℕ}{C D:Fin n→ℕ}(h:∀a,C a=D a):
  ((∑a,C a,∑a,iv (C a)):ℕ×ℕ)=(∑a,D a,∑a,iv (D a)):=by
 rw[funext h]
lemma pX{m:ak.{0}}(F:Finset (Fin m.aA))(L:Finset (Fin m.aq))
  (ne:F.Nonempty):∃t,(∀r>t,dI m.X F L r=m.dY r)∧
    (dI m.X F L t).1<(m.dY t).1:=by
 have le (t:ℕ):∀a∈(univ:Finset (Fin m.aq)),
   bE m.X F L a t≤(m.X.ag a t).card:=
  fun a _=>card_le_card (filter_subset _ _)
 let S:=(Icc 1 m.ro).filter fun r=>dI m.X F L r≠m.dY r
 have hS:S.Nonempty:=by
  obtain⟨d,hd,_,h⟩:=na m.X m.W m.cy m.bound F L ne
  refine⟨d,mem_filter.mpr ⟨hd,fun e=> ?_⟩⟩
  rw[e]at h
  rcases h with h|⟨_,h⟩
  ·exact lt_irrefl _ h
  ·exact lt_irrefl _ h
 refine⟨S.max' hS,fun r hr=> ?_,?_⟩
 ·by_contra rJ
  by_cases hh:r≤ m.ro
  ·exact not_le_of_gt hr (S.le_max' r (mem_filter.mpr ⟨mem_Icc.mpr
    ⟨(Nat.zero_le _).trans_lt hr,hh⟩,rJ⟩))
  ·have hp (a:Fin m.aq):m.X.ag a r=∅:=
    filter_eq_empty_iff.mpr fun p _ h=>hh (h.trans (m.bound _))
   refine rJ (tH (D:=fun a=>(m.X.ag a r).card) fun a=> ?_)
   unfold bE
   rw[hp]
   rfl
 ·have ht:=(mem_filter.mp (S.max'_mem hS)).2
  rcases (sum_le_sum (le (S.max' hS))).eq_or_lt with he|hl
  ·exact(ht (tH (D:=fun a=>(m.X.ag a (S.max' hS)).card)
    fun a=>(sum_eq_sum_iff_of_le (le _)).mp he a (mem_univ a))).elim
  ·exact hl
lemma reduce(cf:cz){D:kj}(g:D.rF)(h:D.uj∨D.ov):
  ∃D':kj,D'.rF∧∃t,(∀r>t,D'.Z r=D.Z r)∧(D'.Z t).1<(D.Z t).1:=by
 obtain⟨m,⟨⟨P⟩,z,k3⟩,⟨M⟩⟩:=g.np
 rcases h with h|h
 ·exact absurd (P.oz k3 z) (M.t9.mp h)
 ·obtain⟨F,L,ne,hs,eq⟩:=M.lv.mp h
  obtain⟨n,⟨⟨P'⟩,z',wK⟩,hc⟩:=tG P z k3 cf F L ne hs eq
  obtain⟨D',g',⟨M'⟩⟩:=uq P' z' wK
  refine⟨D',g',?_⟩
  rw[M'.vQ,hc,M.vQ]
  exact pX F L ne
lemma sM:OMA.R_wp_whitehead_conjecture_R2.H2:=by
 intro h1 Q P z hz
 obtain⟨D,g,rfl,h⟩:=(pj True z).mp hz
 obtain⟨D',g',t,h1,h2⟩:=reduce (ur h1) g (h trivial)
 exact⟨D'.Z,t,(pj False _).mpr ⟨D',g',rfl,False.elim⟩,h1,h2⟩
end aa.mY
theorem OMA.solution:OMA.R_wp_whitehead_conjecture_R2.H2:=aa.mY.sM
