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
universe u v u'
namespace ab.nU
open Finset
variable{D:Type*}[DecidableEq D]
variable{G:D→D→Prop}{T S F P R:Finset D}
def cJ(G:D→D→Prop)(T:Finset D):Prop:=
 ∀A:Finset D,A⊆T→A.Nonempty→
  (∀x∈A,∀y∈T,G x y→y∈A)→T⊆A
def q9(G:D→D→Prop)(T F:Finset D):Prop:=
 ∃b,∀x∈F,∀y∈T,G x y→y∉F→y=b
lemma kM(symm:∀x y,G x y→G y x)
  (wY:¬cJ G T)(b:D):
  ∃W:Finset D,W⊆T∧W.Nonempty∧b∉W∧
   (∀x∈W,∀y∈T,G x y→y∈W):=by
 unfold cJ at wY
 push Not at wY
 obtain⟨A,hA,ne,closed,hn⟩:=wY
 by_cases hb:b∈A
 ·have hs:¬(∀i∈T,i∈A):=fun h=>hn (fun i hi=>h i hi)
  push Not at hs
  obtain⟨i,hi,zd⟩:=hs
  refine⟨T\A,sdiff_subset,⟨i,mem_sdiff.mpr ⟨hi,zd⟩⟩,
   fun h=>(mem_sdiff.mp h).2 hb, ?_⟩
  intro x hx y hy nV
  exact mem_sdiff.mpr ⟨hy,fun ze=>
   (mem_sdiff.mp hx).2 (closed _ ze _ (mem_sdiff.mp hx).1 (symm _ _ nV))⟩
 ·exact⟨A,hA,ne,hb,closed⟩
private lemma ra(symm:∀x y,G x y→G y x)
  (qj:cJ G T)(hS:S⊆T)(ne:S.Nonempty)(sN:q9 G T S):
  ∃F:Finset D,F⊆S∧F.Nonempty∧q9 G T F∧
   ∀v∈F,cJ G (T.erase v):=by
 classical
 let tQ:=S.powerset.filter fun A=>A.Nonempty∧q9 G T A
 have sm:S∈tQ:=mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl S),ne,sN⟩
 obtain⟨F,hf,hV⟩:=tQ.exists_min_image card ⟨_,sm⟩
 obtain⟨yd,zf,wJ⟩:=mem_filter.mp hf
 have fs:=mem_powerset.mp yd
 refine⟨F,fs,zf,wJ,?_⟩
 intro v hv
 obtain⟨b,hb⟩:=wJ
 by_contra wY
 obtain⟨W,hw,nw,bw,closed⟩:=kM symm wY b
 have ws:W⊆T:=fun i hi=>(mem_erase.mp (hw hi)).2
 have vw:v∉W:=fun h=>(mem_erase.mp (hw h)).1 rfl
 have vS:(W∩F).Nonempty:=by
  by_contra hn
  apply vw
  apply qj W ws nw _ (hS (fs hv))
  intro x hx y hy nV
  by_cases h:y=v
  ·subst y
   have xf:x∉F:=fun h=>hn ⟨x,mem_inter.mpr ⟨hx,h⟩⟩
   exact False.elim (bw ((hb v hv x (ws hx) (symm _ _ nV) xf)▸hx))
  ·exact closed x hx y (mem_erase.mpr ⟨h,hy⟩) nV
 have vT:q9 G T (W∩F):=by
  refine⟨v,?_⟩
  intro x hx y hy nV ym
  by_contra h
  obtain⟨xw,xf⟩:=mem_inter.mp hx
  have yw:=closed x xw y (mem_erase.mpr ⟨h,hy⟩) nV
  apply ym
  refine mem_inter.mpr ⟨yw,?_⟩
  by_contra yf
  exact bw ((hb x xf y hy nV yf)▸yw)
 have ss:W∩F⊆F:=inter_subset_right
 have le:=hV _ (mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans ss fs),vS,vT⟩)
 exact(not_lt_of_ge le) (card_lt_card ⟨ss,fun h=>vw (mem_inter.mp (h hv)).1⟩)
private lemma n2(yo:cJ G P)
  (zg:∀b,cJ G (P.erase b))
  (hF:F⊆P∩R)(ne:F.Nonempty)(sN:q9 G (P∩R) F)
  (nW:¬P⊆R):
  ∃x∈F,∃y∈P,y∉R∧G x y:=by
 obtain⟨b,hb⟩:=sN
 have fp:F⊆P:=fun i hi=>(mem_inter.mp (hF hi)).1
 have fr:F⊆R:=fun i hi=>(mem_inter.mp (hF hi)).2
 by_contra hn
 have exit:∀x∈F,∀y∈P,G x y→y∉F→y=b∧y∈R:=by
  intro x hx y hy nV ym
  have yr:y∈R:=by
   by_contra h
   exact hn ⟨x,hx,y,hy,h,nV⟩
  exact⟨hb x hx y (mem_inter.mpr ⟨hy,yr⟩) nV ym,yr⟩
 have vU:∃x∈F,∃y∈P,G x y∧y∉F:=by
  by_contra no
  apply nW
  apply Subset.trans _ fr
  apply yo F fp ne
  intro x hx y hy nV
  by_contra h
  exact no ⟨x,hx,y,hy,nV,h⟩
 obtain⟨x,hx,y,hy,e,ny⟩:=vU
 obtain⟨rfl,yr⟩:=exit x hx y hy e ny
 have ft:F⊆P.erase y:=fun i hi=>
  mem_erase.mpr ⟨fun h=>ny (h▸hi),fp hi⟩
 have cq:P.erase y⊆F:=by
  apply zg y F ft ne
  intro i hi j hj sH
  by_contra h
  exact(mem_erase.mp hj).1 (exit i hi j (mem_erase.mp hj).2 sH h).1
 apply nW
 intro i hi
 by_cases h:i=y
 ·exact h▸yr
 ·exact fr (cq (mem_erase.mpr ⟨h,hi⟩))
variable{M:ℕ}{cs:ℕ→Finset (Finset D)}{E:ℕ→D→D→Prop}
structure e4(M:ℕ)(cs:ℕ→Finset (Finset D))(E:ℕ→D→D→Prop):Prop where
 symm:∀d∈Icc 1 M,∀x y,E d x y→E d y x
 unique:∀d∈Icc 1 M,∀P∈cs d,∀Q∈cs d,∀x∈P,x∈Q→P=Q
 dK:∀d∈Icc 1 M,∀P∈cs d,cJ (E d) P
 rb:∀d∈Icc 1 M,∀P∈cs d,∀x,cJ (E d) (P.erase x)
 qk:∀d∈Icc 1 M,∀e∈Icc 1 M,d≤e→∀Q∈cs e,∃P∈cs d,Q⊆P
 mono:∀d∈Icc 1 M,∀e∈Icc 1 M,d≤e→∀x y,E e x y→E d x y
def hX(M:ℕ)(cs:ℕ→Finset (Finset D))(E:ℕ→D→D→Prop)
  (R:Finset D):Prop:=
 ∀d∈Icc 1 M,∀P∈cs d,cJ (E d) (P∩R)
def t8(G:D→D→Prop)(P R:Finset D)(v:D):Prop:=
 cJ G ((P∩R).erase v)∧(¬P⊆R→∃w∈P,w∉R∧G v w)
lemma e4.k7(H:e4 M cs E)
  {d e:ℕ}(hd:d∈Icc 1 M)(he:e∈Icc 1 M)(de:d≤e)
  {P Q:Finset D}(hp:P∈cs d)(hq:Q∈cs e){x:D}
  (xp:x∈P)(xq:x∈Q):Q⊆P:=by
 obtain⟨A,ha,s⟩:=H.qk d hd e he de Q hq
 exact H.unique d hd A ha P hp x (s xq) xp▸s
private lemma wK(H:e4 M cs E)
  {e:ℕ}(he:e∈Icc 1 M){Q:Finset D}(hq:Q∈cs e)
  (sub:Q⊆R)(v:D):t8 (E e) Q R v:=by
 refine⟨?_,fun no=>False.elim (no sub)⟩
 rw[inter_eq_left.mpr sub]
 exact H.rb e he Q hq v
lemma e4.uS(H:e4 M cs E)(sI:hX M cs E R)
  {d:ℕ}{P S:Finset D}(hd:d∈Icc 1 M)(hp:P∈cs d)(nW:¬P⊆R)
  (hs:S⊆P∩R)(ne:S.Nonempty)(sN:q9 (E d) (P∩R) S):
  ∃v∈S,∀e∈Icc 1 M,d≤e→∀Q∈cs e,v∈Q→t8 (E e) Q R v:=by
 classical
 obtain⟨F,fs,nf,tf,xA⟩:=ra (H.symm d hd) (sI d hd P hp) hs ne sN
 have fp:F⊆P∩R:=Subset.trans fs hs
 by_cases wL:∃Q∈cs (d+1),d+1≤M∧¬Q⊆R∧(F∩Q).Nonempty
 ·obtain⟨Q,hq,le,wM,w⟩:=wL
  have nd:d+1∈Icc 1 M:=mem_Icc.mpr ⟨by omega,le⟩
  obtain⟨x,hx⟩:=w
  have qp:=H.k7 hd nd (Nat.le_succ d) hp hq
   (mem_inter.mp (fp (mem_inter.mp hx).1)).1 (mem_inter.mp hx).2
  have sub:F∩Q⊆Q∩R:=by
   intro i hi
   exact mem_inter.mpr ⟨(mem_inter.mp hi).2,(mem_inter.mp (fp (mem_inter.mp hi).1)).2⟩
  have xB:q9 (E (d+1)) (Q∩R) (F∩Q):=by
   obtain⟨b,hb⟩:=tf
   refine⟨b,?_⟩
   intro i hi j hj sH jn
   obtain⟨jq,jr⟩:=mem_inter.mp hj
   exact hb i (mem_inter.mp hi).1 j (mem_inter.mpr ⟨qp jq,jr⟩)
    (H.mono d hd _ nd (Nat.le_succ d) i j sH) (fun h=>jn (mem_inter.mpr ⟨h,jq⟩))
  obtain⟨v,hv,xC⟩:=e4.uS H sI nd hq wM sub ⟨x,hx⟩ xB
  obtain⟨vf,vq⟩:=mem_inter.mp hv
  refine⟨v,fs vf, ?_⟩
  intro e he de U hu vu
  rcases de.eq_or_lt with rfl | lt
  ·have eq:=H.unique d hd U hu P hp v vu (mem_inter.mp (fp vf)).1
   subst U
   obtain⟨y,yq,yr,edge⟩:=(xC _ nd le_rfl Q hq vq).2 wM
   exact⟨xA v vf,fun _=>⟨y,qp yq,yr,H.mono d hd _ nd (Nat.le_succ d) _ _ edge⟩⟩
  ·exact xC e he lt U hu vu
 ·obtain⟨v,vf,y,yp,yr,edge⟩:=n2 (H.dK d hd P hp) (H.rb d hd P hp)
   fp nf tf nW
  refine⟨v,fs vf,?_⟩
  intro e he de U hu vu
  rcases de.eq_or_lt with rfl | lt
  ·have eq:=H.unique d hd U hu P hp v vu (mem_inter.mp (fp vf)).1
   subst U
   exact⟨xA v vf,fun _=>⟨y,yp,yr,edge⟩⟩
  ·have le:=(mem_Icc.mp he).2
   have nd:d+1∈Icc 1 M:=mem_Icc.mpr ⟨by omega,by omega⟩
   obtain⟨Q,hq,uq⟩:=H.qk _ nd e he lt U hu
   apply wK H he hu _ v
   by_contra un
   exact wL ⟨Q,hq,(mem_Icc.mp nd).2,fun qr=>un (Subset.trans uq qr),
    v,mem_inter.mpr ⟨vf,uq vu⟩⟩
termination_by M-d
decreasing_by omega
def sO(cs:ℕ→Finset (Finset D))(gN:Finset D→Option (D×D)):Prop:=
 ∀P∈cs 1,∀s t,gN P=some (s,t)→s∈P∧t∈P∧s≠t
variable{gN:Finset D→Option (D×D)}
def mD(gN:Finset D→Option (D×D))(P R:Finset D)(v:D):Prop:=
 ∀s t,gN P=some (s,t)→(P⊆R→v=s)∧(v=t→∀y∈P∩R,y=t)
private lemma sP(H:e4 M cs E)(sI:hX M cs E R)
  (mE:sO cs gN)(one:1∈Icc 1 M)(hp:P∈cs 1)
  {a:D}(ap:a∈P)(ar:a∈R):
  ∃v∈P∩R,mD gN P R v∧
   ∀e∈Icc 1 M,∀Q∈cs e,v∈Q→t8 (E e) Q R v:=by
 classical
 by_cases ql:P⊆R
 ·have t9:∃v∈P,mD gN P R v:=by
   cases h:gN P with
   | none=>exact⟨a,ap,by simp[mD,h]⟩
   | some st=>
    obtain⟨s,t⟩:=st
    obtain⟨sp,_,ne⟩:=mE P hp _ _ h
    exact⟨s,sp,by simp[mD,h,ne]⟩
  obtain⟨v,vp,bh⟩:=t9
  refine⟨v,mem_inter.mpr ⟨vp,ql vp⟩,bh,?_⟩
  intro e he Q hq vq
  exact wK H he hq (Subset.trans (H.k7 one he (mem_Icc.mp he).1 hp hq vp vq) ql) v
 ·let t:=((gN P).getD (a,a)).2
  let T:=P∩R
  have tn:T.Nonempty:=⟨a,mem_inter.mpr ⟨ap,ar⟩⟩
  have t9:∃S:Finset D,S⊆T∧S.Nonempty∧q9 (E 1) T S∧
    ∀v∈S,v=t→∀y∈T,y=t:=by
   by_cases m6:(T.erase t).Nonempty
   ·refine⟨T.erase t,erase_subset _ _,m6,⟨t,?_⟩,?_⟩
    ·intro x _ y hy _ ny
     by_contra yn
     exact ny (mem_erase.mpr ⟨yn,hy⟩)
    ·exact fun v hv h=>False.elim ((mem_erase.mp hv).1 h)
   ·exact⟨T,Subset.refl T,tn,⟨t,fun _ _ _ hy _ nh=>False.elim (nh hy)⟩,
     fun _ _ _ y hy=>by
      by_contra yn
      exact m6 ⟨y,mem_erase.mpr ⟨yn,hy⟩⟩⟩
  obtain⟨S,hs,ns,sN,uT⟩:=t9
  obtain⟨v,hv,iB⟩:=H.uS sI one hp ql hs ns sN
  refine⟨v,hs hv,?_,fun e he=>iB e he (mem_Icc.mp he).1⟩
  intro s u eq
  have tu:t=u:=by simp[t,eq]
  subst u
  exact⟨fun h=>False.elim (ql h),uT v hv⟩
private lemma sQ(H:e4 M cs E)(sI:hX M cs E R)
  (mE:sO cs gN)(nr:R.Nonempty):
  ∃v∈R,(∀P∈cs 1,1≤M→v∈P→mD gN P R v)∧
   ∀e∈Icc 1 M,∀Q∈cs e,v∈Q→t8 (E e) Q R v:=by
 obtain⟨a,ar⟩:=nr
 by_cases ys:∃P∈cs 1,1≤M∧a∈P
 ·obtain⟨P,hp,le,ap⟩:=ys
  have one:1∈Icc 1 M:=mem_Icc.mpr ⟨le_rfl,le⟩
  obtain⟨v,hv,bh,ok⟩:=sP H sI mE one hp ap ar
  refine⟨v,(mem_inter.mp hv).2,?_,ok⟩
  intro Q hq _ vq
  have eq:=H.unique 1 one Q hq P hp v vq (mem_inter.mp hv).1
  exact eq.symm▸bh
 ·refine⟨a,ar,fun P hp le ap=>False.elim (ys ⟨P,hp,le,ap⟩),?_⟩
  intro e he Q hq aq
  obtain⟨l,u⟩:=mem_Icc.mp he
  obtain⟨P,hp,sub⟩:=H.qk 1 (mem_Icc.mpr ⟨le_rfl,l.trans u⟩) e he l Q hq
  exact False.elim (ys ⟨P,hp,l.trans u,sub aq⟩)
private lemma rd(sI:hX M cs E R)(v:D)
  (ok:∀e∈Icc 1 M,∀Q∈cs e,v∈Q→t8 (E e) Q R v):
  hX M cs E (R.erase v):=by
 intro d hd P hp
 have eq:P∩R.erase v=(P∩R).erase v:=by ext;simp;tauto
 rw[eq]
 by_cases vp:v∈P
 ·exact(ok d hd P hp vp).1
 ·rw[erase_eq_of_notMem (by simp[vp])]
  exact sI d hd P hp
def jL(R:Finset D)(f:D→ℕ)(x y:D):Prop:=
 x∉R∨f x<f y
def n3(R:Finset D)(f:D→ℕ)(x y:D):Prop:=
 y∈R∧f x<f y
def lS(M:ℕ)(cs:ℕ→Finset (Finset D))(E:ℕ→D→D→Prop)
  (R:Finset D)(f:D→ℕ):Prop:=
 ∀d∈Icc 1 M,∀P∈cs d,∀x∈P,x∈R→
  ((∃y∈P,jL R f y x)→∃z∈P,E d x z∧jL R f z x)∧
  ((∃y∈P,n3 R f x y)→∃z∈P,E d x z∧n3 R f x z)
def lT (M:ℕ)(cs:ℕ→Finset (Finset D))(gN:Finset D→Option (D×D))
  (R:Finset D)(f:D→ℕ):Prop:=
 ∀P∈cs 1,1≤M→∀s t,gN P=some (s,t)→
  ∀x∈P∩R,(P⊆R→f s≤f x)∧(t∈R→f x≤f t)
private def cT (v:D)(f:D→ℕ)(x:D):=if x=v then 0 else f x+1
private lemma qm{v:D}(sI:hX M cs E R)
  (ok:∀e∈Icc 1 M,∀Q∈cs e,v∈Q→t8 (E e) Q R v)
  (vr:v∈R){f:D→ℕ}(h:lS M cs E (R.erase v) f):
  lS M cs E R (cT v f):=by
 intro d hd P hp x xp xr
 by_cases xv:x=v
 ·subst x
  constructor
  ·rintro⟨y,yp,eQ⟩
   have ny:y∉R:=by simpa[jL,cT]using eQ
   obtain⟨z,zp,zn,edge⟩:=(ok d hd P hp xp).2 (fun sub=>ny (sub yp))
   exact⟨z,zp,edge,Or.inl zn⟩
  ·rintro⟨y,yp,yr,mF⟩
   by_contra no
   have s:({v}:Finset D)⊆P∩R:=singleton_subset_iff.mpr (mem_inter.mpr ⟨xp,vr⟩)
   have yt:P∩R⊆({v}:Finset D):=by
    apply sI d hd P hp _ s (singleton_nonempty v)
    intro i hi z hz e
    have ii:=mem_singleton.mp hi
    subst i
    by_contra zh
    obtain⟨zp,zr⟩:=mem_inter.mp hz
    exact no ⟨z,zp,e,zr,by simp[cT,mem_singleton.not.mp zh]⟩
   have yv:=mem_singleton.mp (yt (mem_inter.mpr ⟨yp,yr⟩))
   simp[yv]at mF
 ·have zi:∀i,jL R (cT v f) i x↔jL (R.erase v) f i x:=by
   intro i
   by_cases iv:i=v
   ·simp[jL,cT,iv,xv]
   ·simp[jL,cT,iv,xv]
  have zj:∀i,n3 R (cT v f) x i↔n3 (R.erase v) f x i:=by
   intro i
   by_cases iv:i=v
   ·simp[n3,cT,iv,xv]
   ·simp[n3,cT,iv,xv]
  simp only[zi,zj]
  exact h d hd P hp x xp (mem_erase.mpr ⟨xv,xr⟩)
private lemma nC (mE:sO cs gN){v:D}
  (bh:∀P∈cs 1,1≤M→v∈P→mD gN P R v)
  {f:D→ℕ}(h:lT M cs gN (R.erase v) f):
  lT M cs gN R (cT v f):=by
 intro P hp le s t st x hx
 obtain⟨xp,xr⟩:=mem_inter.mp hx
 obtain⟨sp,tp,_⟩:=mE P hp _ _ st
 constructor
 ·intro pr
  by_cases vp:v∈P
  ·have eq:=(bh P hp le vp s t st).1 pr
   simp[cT,eq]
  ·have pe:P⊆R.erase v:=fun i hi=>
    mem_erase.mpr ⟨fun iv=>vp (iv▸hi),pr hi⟩
   have a:=(h P hp le _ _ st x (mem_inter.mpr ⟨xp,pe xp⟩)).1 pe
   simpa[cT,(mem_erase.mp (pe sp)).1,(mem_erase.mp (pe xp)).1]using a
 ·intro tr
  by_cases xv:x=v
  ·simp[cT,xv]
  by_cases tv:t=v
  ·subst v
   exact False.elim (xv ((bh P hp le tp s t st).2 rfl x hx))
  ·have a:=(h P hp le _ _ st x
    (mem_inter.mpr ⟨xp,mem_erase.mpr ⟨xv,xr⟩⟩)).2 (mem_erase.mpr ⟨tv,tr⟩)
   simpa[cT,xv,tv]using a
private lemma rf(H:e4 M cs E)(mE:sO cs gN)
  (R:Finset D)(sI:hX M cs E R):
  ∃f:D→ℕ,Set.InjOn f (↑R:Set D)∧lS M cs E R f∧lT M cs gN R f:=by
 by_cases ne:R.Nonempty
 ·obtain⟨v,hv,bh,iB⟩:=sQ H sI mE ne
  obtain⟨f,inj,hf,hr⟩:=rf H mE (R.erase v) (rd sI v iB)
  refine⟨cT v f,?_,qm sI iB hv hf,nC mE bh hr⟩
  intro x hx y hy eq
  by_cases xv:x=v
  ·by_cases yv:y=v
   ·exact xv.trans yv.symm
   ·simp[cT,xv,yv]at eq
  by_cases yv:y=v
  ·simp[cT,xv,yv]at eq
  exact inj (mem_erase.mpr ⟨xv,hx⟩) (mem_erase.mpr ⟨yv,hy⟩)
   (by simpa[cT,xv,yv]using eq)
 ·rw[not_nonempty_iff_eq_empty.mp ne]
  exact⟨fun _=>0,by simp,by simp[lS],by simp[lT]⟩
termination_by R.card
decreasing_by exact card_erase_lt_of_mem hv
lemma qn[Fintype D](H:e4 M cs E)(mE:sO cs gN):
  ∃f:D→ℕ,Function.Injective f∧
  (∀d∈Icc 1 M,∀C∈cs d,∀i∈C,
    ((∃j∈C,f j<f i)→∃j∈C,E d i j∧f j<f i)∧
    ((∃j∈C,f i<f j)→∃j∈C,E d i j∧f i<f j))∧
  (∀C∈cs 1,1≤M→∀s t,gN C=some (s,t)→
    ∀x∈C,f s≤f x∧f x≤f t):=by
 have sI:hX M cs E univ:=by
  intro d hd P hp
  simpa using H.dK d hd P hp
 obtain⟨f,inj,hf,hr⟩:=rf H mE univ sI
 refine⟨f,fun a b eq=>inj (mem_univ _) (mem_univ _) eq,?_,?_⟩
 ·intro d hd C hc i hi
  simpa[jL,n3]using hf d hd C hc i hi (mem_univ i)
 ·intro C hc le s t eq x hx
  simpa using hr C hc le s t eq x (by simpa using hx)
lemma qo[Fintype D](H:e4 M cs E):
  ∃f:D→ℕ,Function.Injective f∧
   ∀d∈Icc 1 M,∀C∈cs d,∀i∈C,
   ((∃j∈C,f j<f i)∧(∃k∈C,f i<f k))→
   ((∃j,E d i j∧f j<f i)∧(∃k,E d i k∧f i<f k)):=by
 have mE:sO cs (fun _=>none):=by simp[sO]
 obtain⟨f,inj,ok,_⟩:=qn H mE
 refine⟨f,inj,?_⟩
 intro d hd C hc i hi h
 obtain⟨j,_,hj⟩:=(ok d hd C hc i hi).1 h.1
 obtain⟨k,_,hk⟩:=(ok d hd C hc i hi).2 h.2
 exact⟨⟨j,hj⟩,⟨k,hk⟩⟩
end ab.nU
namespace ab
namespace e5
open Set Topology Metric
open scoped unitInterval
abbrev aO (n:ℕ):=closedBall (0:Fin n→ℝ) 1
abbrev bo (n:ℕ):=sphere (0:Fin n→ℝ) 1
abbrev mG (n:ℕ):={z:I×aO n//z.1=0∨ ‖z.2.1‖ =1}
def vK{n:ℕ}(z:I×aO n):ℝ:=max (2-(z.1:ℝ)) (2*‖z.2.1‖)
def hY{n:ℕ}(z:I×aO n):ℝ:=2/vK z
lemma tR{n:ℕ}(x:aO n): ‖x.1‖ ≤1:=by
 simpa only[mem_closedBall,dist_zero_right]using x.2
lemma nX{n:ℕ}(z:I×aO n):0<vK z:=
 lt_of_lt_of_le (by linarith[z.1.2.2]:0<2-(z.1:ℝ)) (le_max_left _ _)
lemma wZ{n:ℕ}(z:I×aO n):vK z≤2:=by
 apply max_le<;>linarith[z.1.2.1,tR z.2]
lemma km{n:ℕ}(z:I×aO n):0<hY z:=div_pos (by norm_num) (nX z)
lemma uU{n:ℕ}(z:I×aO n):1≤hY z:=
 (le_div_iff₀ (nX z)).mpr (by simpa using wZ z)
lemma fZ{n:ℕ}(z:I×aO n):hY z*vK z=2:=
 div_mul_cancel₀ _ (ne_of_gt (nX z))
lemma rg{n:ℕ}(z:I×aO n):
  2-hY z*(2-(z.1:ℝ))∈Icc (0:ℝ) 1:=by
 have w0:2-(z.1:ℝ)≤vK z:=le_max_left _ _
 have w1:=mul_le_mul_of_nonneg_left w0 (km z).le
 rw[fZ]at w1
 have ht:1≤2-(z.1:ℝ):=by linarith[z.1.2.2]
 constructor
 ·linarith
 ·nlinarith[uU z]
lemma ri{n:ℕ}(z:I×aO n): ‖hY z•z.2.1‖ ≤1:=by
 rw[norm_smul,Real.norm_of_nonneg (km z).le]
 have w0:2*‖z.2.1‖ ≤vK z:=le_max_right _ _
 have w1:=mul_le_mul_of_nonneg_left w0 (km z).le
 rw[fZ]at w1
 nlinarith
lemma rj{n:ℕ}(z:I×aO n):
  2-hY z*(2-(z.1:ℝ))=0∨ ‖hY z•z.2.1‖ =1:=by
 rcases le_total (2*‖z.2.1‖) (2-(z.1:ℝ))with h | h
 ·left
  have he:vK z=2-(z.1:ℝ):=max_eq_left h
  have hm:=fZ z
  rw[he]at hm
  linarith
 ·right
  have he:vK z=2*‖z.2.1‖ :=max_eq_right h
  have hm:=fZ z
  rw[he]at hm
  rw[norm_smul,Real.norm_of_nonneg (km z).le]
  nlinarith
lemma iD(n:ℕ):Continuous (hY (n:=n)):=by
 apply Continuous.div continuous_const
 ·exact(continuous_const.sub (continuous_subtype_val.comp continuous_fst)).max
   (continuous_const.mul (continuous_subtype_val.comp continuous_snd).norm)
 ·intro z
  exact ne_of_gt (nX z)
def iY(n:ℕ):C(I×aO n,mG n):=
 ⟨fun z=>⟨(⟨2-hY z*(2-(z.1:ℝ)),rg z⟩,
   ⟨hY z•z.2.1,by simpa only[mem_closedBall,dist_zero_right]using ri z⟩),
   (rj z).imp (fun h=>Subtype.ext h) id⟩,
   (((continuous_const.sub ((iD n).mul
     (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))).subtype_mk _).prodMk
   (((iD n).smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _)).subtype_mk _⟩
lemma lU{n:ℕ}(z:mG n):hY z.1=1:=by
 have hd:vK z.1=2:=by
  rcases z.2 with h | h
  ·change max (2-(z.1.1:ℝ)) (2* ‖z.1.2.1‖)=2
   rw[h]
   change max (2-(0:ℝ)) (2* ‖z.1.2.1‖)=2
   rw[sub_zero]
   exact max_eq_left (by linarith[tR z.1.2])
  ·simp only[vK,h,mul_one]
   exact max_eq_right (by linarith[z.1.1.2.1])
 simp[hY,hd]
@[simp] lemma n4 {n : ℕ} (z : mG n) : iY n z.1 = z := by
 apply Subtype.ext
 apply Prod.ext
 ·apply Subtype.ext
  change 2-hY z.1*(2-(z.1.1:ℝ))=_
  rw[lU]
  ring
 ·apply Subtype.ext
  change hY z.1•z.1.2.1=_
  rw[lU,one_smul]
def aG(n:ℕ):C(bo n,aO n):=
 ⟨fun x=>⟨x.1,sphere_subset_closedBall x.2⟩,continuous_subtype_val.subtype_mk _⟩
def a3(n:ℕ):C(aO n,mG n):=
 ⟨fun x=>⟨(0,x),Or.inl rfl⟩,(continuous_const.prodMk continuous_id).subtype_mk _⟩
def gn(n:ℕ):C(I×bo n,mG n):=
 ⟨fun z=>⟨(z.1,aG n z.2),Or.inr (by
   simpa only[mem_sphere,dist_zero_right,aG,ContinuousMap.coe_mk]using z.2.2)⟩,
   (continuous_fst.prodMk ((aG n).continuous.comp continuous_snd)).subtype_mk _⟩
def fJ(n:ℕ):C(aO n⊕(I×bo n),mG n):=
 ⟨Sum.elim (a3 n) (gn n),continuous_sum_dom.mpr ⟨(a3 n).continuous,(gn n).continuous⟩⟩
lemma jB(n:ℕ):Function.Surjective (fJ n):=by
 intro z
 rcases z.2 with h | h
 ·refine⟨Sum.inl z.1.2,Subtype.ext ?_⟩
  exact Prod.ext h.symm rfl
 ·let b:bo n:=⟨z.1.2.1,by simpa only[mem_sphere,dist_zero_right]using h⟩
  exact⟨Sum.inr (z.1.1,b),Subtype.ext (Prod.ext rfl (Subtype.ext rfl))⟩
lemma c7(n:ℕ):IsQuotientMap (fJ n):=
 IsQuotientMap.of_surjective_continuous (jB n) (fJ n).continuous
variable{Y:Type u}[TopologicalSpace Y]
def gO{n:ℕ}(f:C(aO n,Y))(h:C(I×bo n,Y)):
  C(aO n⊕(I×bo n),Y):=
 ⟨Sum.elim f h,continuous_sum_dom.mpr ⟨f.continuous,h.continuous⟩⟩
lemma eF{n:ℕ}(f:C(aO n,Y))(h:C(I×bo n,Y))
  (h0:∀b,h (0,b)=f (aG n b)):
  Function.FactorsThrough (gO f h) (fJ n):=by
 intro a b sJ
 have he:=congrArg Subtype.val sJ
 cases a with
 | inl a=>
  cases b with
  | inl b=>exact congrArg f (congrArg Prod.snd he)
  | inr b=>
   have ht:b.1=0:=(congrArg Prod.fst he).symm
   have hx:a=aG n b.2:=congrArg Prod.snd he
   change f a=h b
   rw[hx,←h0]
   exact congrArg h (Prod.ext ht.symm rfl)
 | inr a=>
  cases b with
  | inl b=>
   have ht:a.1=0:=congrArg Prod.fst he
   have hx:aG n a.2=b:=congrArg Prod.snd he
   change h a=f b
   rw[←hx,←h0]
   exact congrArg h (Prod.ext ht rfl)
  | inr b=>
   apply congrArg h
   refine Prod.ext (show a.1=b.1 from congrArg (fun z:I×aO n=>z.1) he) ?_
   apply Subtype.ext
   exact congrArg (fun z:I×aO n=>z.2.1) he
def dV{n:ℕ}(f:C(aO n,Y))(h:C(I×bo n,Y))
  (h0:∀b,h (0,b)=f (aG n b)):C(I×aO n,Y):=
 ((c7 n).lift (gO f h) (eF f h h0)).comp (iY n)
lemma kN{n:ℕ}(f:C(aO n,Y))(h:C(I×bo n,Y))
  (h0:∀b,h (0,b)=f (aG n b))
  (z:aO n⊕(I×bo n)):
  dV f h h0 (fJ n z).1=gO f h z:=by
 change(c7 n).lift (gO f h) (eF f h h0) (iY n (fJ n z).1)=_
 rw[n4]
 exact DFunLike.congr_fun ((c7 n).lift_comp (gO f h) (eF f h h0)) z
@[simp] lemma rk {n : ℕ} (f : C(aO n,Y)) (h : C(I × bo n,Y))
  (h0:∀b,h (0,b)=f (aG n b))(x:aO n):
  dV f h h0 (0,x)=f x:=
 kN f h h0 (Sum.inl x)
@[simp] lemma rl {n : ℕ} (f : C(aO n,Y)) (h : C(I × bo n,Y))
  (h0:∀b,h (0,b)=f (aG n b))(t:I)(b:bo n):
  dV f h h0 (t,aG n b)=h (t,b):=
 kN f h h0 (Sum.inr (t,b))
end e5
end ab
section
open Set Topology Metric
namespace ab.cX
section
variable{X Y:Type*}[TopologicalSpace X][T2Space X][TopologicalSpace Y]{C D:Set X}[RelCWComplex C D]
abbrev aO (n:ℕ):=closedBall (0:Fin n→ℝ) 1
abbrev bo (n:ℕ):=sphere (0:Fin n→ℝ) 1
abbrev fE (C:Set X) {D:Set X} [RelCWComplex C D] (n:ℕ):=
 (RelCWComplex.skeletonLT C (n:ℕ∞):Set X)
def gP(n:ℕ):C(fE C n,fE C (n+1)):=
 ⟨fun x=>⟨x,RelCWComplex.skeletonLT_mono (by exact_mod_cast Nat.le_succ n) x.2⟩,
   continuous_subtype_val.subtype_mk _⟩
def cL(n:ℕ)(i:RelCWComplex.cell C n):C(aO n,fE C (n+1)):=
 ⟨fun v=>⟨RelCWComplex.map n i v,
   RelCWComplex.closedCell_subset_skeletonLT n i ⟨v,v.2,rfl⟩⟩,
   (continuousOn_iff_continuous_domRestrict.mp (RelCWComplex.continuousOn n i)).subtype_mk _⟩
def b1(n:ℕ)(i:RelCWComplex.cell C n):C(bo n,fE C n):=
 ⟨fun v=>⟨RelCWComplex.map n i v,
   RelCWComplex.cellFrontier_subset_skeletonLT n i ⟨v,v.2,rfl⟩⟩,
   (continuousOn_iff_continuous_domRestrict.mp
     ((RelCWComplex.continuousOn n i).mono sphere_subset_closedBall)).subtype_mk _⟩
def iE(n:ℕ):C(fE C n⊕(Σ _i:RelCWComplex.cell C n,aO n),fE C (n+1)):=
 ⟨Sum.elim (gP n) (fun z=>cL n z.1 z.2),
   continuous_sum_dom.mpr ⟨(gP n).continuous,continuous_sigma (fun i=>(cL n i).continuous)⟩⟩
lemma cY(n:ℕ):Function.Surjective (iE (C:=C) n):=by
 intro x
 have hx:=x.2
 change(x:X)∈(RelCWComplex.skeletonLT C ((n:ℕ∞)+1):Set X)at hx
 rw[←RelCWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ]at hx
 rcases hx with hx | hx
 ·exact⟨Sum.inl ⟨x,hx⟩,rfl⟩
 ·rcases mem_iUnion.mp hx with⟨i,v,hv,zk⟩
  exact⟨Sum.inr ⟨i,⟨v,hv⟩⟩,Subtype.ext zk⟩
variable[CompactSpace X][RelCWComplex.FiniteType C]
lemma dk(n:ℕ):IsQuotientMap (iE (C:=C) n):=by
 let:CompactSpace (fE C n):=
  isCompact_iff_compactSpace.mp (RelCWComplex.skeletonLT C n).closed.isCompact
 let:Finite (RelCWComplex.cell C n):=RelCWComplex.FiniteType.finite_cell n
 exact IsQuotientMap.of_surjective_continuous (cY n) (iE n).continuous
omit [CompactSpace X] [RelCWComplex.FiniteType C]in theorem cZ (n:ℕ) (i:RelCWComplex.cell C n) (v:aO n)
  (hv:RelCWComplex.map n i v∈fE C n):(v:Fin n→ℝ)∈sphere 0 1:=by
 have hn:(v:Fin n→ℝ)∉ball 0 1:=by
  intro hb
  exact(RelCWComplex.disjoint_skeletonLT_openCell (C:=C) (j:=i) le_rfl).notMem_of_mem_left hv
   ⟨v,hb,rfl⟩
 rw[mem_sphere]
 exact le_antisymm v.2 (le_of_not_gt hn)
def kn(n:ℕ)(f:C(fE C n,Y))
  (g:∀_:RelCWComplex.cell C n,C(aO n,Y)):
  C(fE C n⊕(Σ _i:RelCWComplex.cell C n,aO n),Y):=
 ⟨Sum.elim f (fun z=>g z.1 z.2),continuous_sum_dom.mpr
   ⟨f.continuous,continuous_sigma (fun i=>(g i).continuous)⟩⟩
omit [CompactSpace X] [RelCWComplex.FiniteType C] in theorem e6 (n : ℕ) (f : C(fE C n,Y))
  (g:∀_:RelCWComplex.cell C n,C(aO n,Y))
  (hg:∀i (v:bo n),g i ⟨v,sphere_subset_closedBall v.2⟩=f (b1 n i v)):
  Function.FactorsThrough (kn n f g) (iE n):=by
 intro a b sJ
 have h3:=congrArg Subtype.val sJ
 simp only[iE,gP,cL,ContinuousMap.coe_mk]at h3
 cases a with
 | inl a=>
  cases b with
  | inl b=>exact congrArg f (Subtype.ext h3)
  | inr b=>
   change(a:X)=RelCWComplex.map n b.1 b.2 at h3
   have hv:(b.2:Fin n→ℝ)∈sphere 0 1:=
    cZ n b.1 b.2 (h3▸a.2)
   exact(congrArg f (Subtype.ext h3)).trans (hg b.1 ⟨b.2,hv⟩).symm
 | inr a=>
  cases b with
  | inl b=>
   change RelCWComplex.map n a.1 a.2=(b:X)at h3
   have hv:(a.2:Fin n→ℝ)∈sphere 0 1:=
    cZ n a.1 a.2 (h3.symm▸b.2)
   exact(hg a.1 ⟨a.2,hv⟩).trans (congrArg f (Subtype.ext h3))
  | inr b=>
   change RelCWComplex.map n a.1 a.2=RelCWComplex.map n b.1 b.2 at h3
   by_cases ha:(a.2:Fin n→ℝ)∈sphere 0 1
   ·have hb:(b.2:Fin n→ℝ)∈sphere 0 1:=
     cZ n b.1 b.2 (h3▸
      RelCWComplex.cellFrontier_subset_skeletonLT n a.1 ⟨a.2,ha,rfl⟩)
    exact(hg a.1 ⟨a.2,ha⟩).trans
     ((congrArg f (Subtype.ext h3)).trans (hg b.1 ⟨b.2,hb⟩).symm)
   ·have yZ:(a.2:Fin n→ℝ)∈ball 0 1:=lt_of_le_of_ne a.2.2 ha
    have hb:(b.2:Fin n→ℝ)∉sphere 0 1:=by
     intro hb
     exact ha (cZ n a.1 a.2 (h3.symm▸
      RelCWComplex.cellFrontier_subset_skeletonLT n b.1 ⟨b.2,hb,rfl⟩))
    have y0:(b.2:Fin n→ℝ)∈ball 0 1:=lt_of_le_of_ne b.2.2 hb
    have hi:a.1=b.1:=by
     by_contra hi
     exact(RelCWComplex.disjoint_openCell_of_ne (C:=C) (by simp[hi]:
      (⟨n,a.1⟩ : Σ n,RelCWComplex.cell C n) ≠ ⟨n,b.1⟩)).notMem_of_mem_left
        ⟨a.2,yZ,rfl⟩ ⟨b.2,y0,h3.symm⟩
    rcases a with⟨i,v⟩
    rcases b with⟨j,w⟩
    dsimp at hi
    subst j
    have he:v=w:=Subtype.ext ((RelCWComplex.map n i).injOn
     (by simpa[RelCWComplex.source_eq]using yZ)
     (by simpa[RelCWComplex.source_eq]using y0) h3)
    exact congrArg (g i) he
def gQ(n:ℕ)(f:C(fE C n,Y))
  (g:∀_:RelCWComplex.cell C n,C(aO n,Y))
  (hg:∀i (v:bo n),g i ⟨v,sphere_subset_closedBall v.2⟩=f (b1 n i v)):
  C(fE C (n+1),Y):=
 (dk n).lift (kn n f g) (e6 n f g hg)
@[simp] lemma eb (n : ℕ) (f : C(fE C n,Y))
  (g:∀_:RelCWComplex.cell C n,C(aO n,Y))
  (hg:∀i (v:bo n),g i ⟨v,sphere_subset_closedBall v.2⟩=f (b1 n i v))
  (x:fE C n):gQ n f g hg (gP n x)=f x:=
 DFunLike.congr_fun ((dk n).lift_comp (kn n f g) (e6 n f g hg)) (Sum.inl x)
@[simp] lemma gp (n : ℕ) (f : C(fE C n,Y))
  (g:∀_:RelCWComplex.cell C n,C(aO n,Y))
  (hg:∀i (v:bo n),g i ⟨v,sphere_subset_closedBall v.2⟩=f (b1 n i v))
  (i:RelCWComplex.cell C n)(v:aO n):gQ n f g hg (cL n i v)=g i v:=
 DFunLike.congr_fun ((dk n).lift_comp (kn n f g) (e6 n f g hg)) (Sum.inr (⟨i,v⟩:Σ _j:RelCWComplex.cell C n,aO n))
end
end ab.cX
end
section
open scoped unitInterval
open Topology
namespace ab.n5
variable{X Y Z B W:Type*}[TopologicalSpace X][TopologicalSpace Y][TopologicalSpace Z][TopologicalSpace B][TopologicalSpace W]
variable{q:C(Y,B)}{s:C(Z,B)}{b:B}{r:C(W,Y)}{p:C(W,Z)}
section vV
variable[CompactSpace W][T2Space Z]
lemma tS(p:C(W,Z))(b7:Function.Surjective p)
  (H:C(I×W,W))(zero:∀w,H (0,w)=w)
  (gR:∀w w',p w=p w'→H (1,w)=H (1,w'))
  (yt:∀t w w',p w=p w'→p (H (t,w))=p (H (t,w'))):
  ∃e:ContinuousMap.HomotopyEquiv W Z,e.toFun=p:=by
 have qp:=p.continuous.isClosedMap.isQuotientMap p.continuous b7
 let h:C(W,W):=⟨fun w=>H (1,w),H.continuous.comp
  (continuous_const.prodMk continuous_id)⟩
 have iZ:Function.FactorsThrough h p:=fun _ _ he=>gR _ _ he
 let g:=qp.lift h iZ
 have hg:g.comp p=h:=qp.lift_comp h iZ
 let a:=(ContinuousMap.id I).prodMap p
 have yu:Function.Surjective a:=by
  rintro⟨t,z⟩
  obtain⟨w,rfl⟩:=b7 z
  exact⟨(t,w),rfl⟩
 have qa:=a.continuous.isClosedMap.isQuotientMap a.continuous yu
 have y1:Function.FactorsThrough (p.comp H) a:=by
  rintro⟨t,w⟩ ⟨u,v⟩ he
  have ht:t=u:=congrArg Prod.fst he
  subst u
  exact yt t w v (congrArg Prod.snd he)
 let K:=qa.lift (p.comp H) y1
 have hk:∀t w,K (t,p w)=p (H (t,w)):=
  fun t w=>DFunLike.congr_fun (qa.lift_comp (p.comp H) y1) (t,w)
 have lh:(ContinuousMap.id W).Homotopic (g.comp p):=by
  rw[hg]
  exact⟨⟨H,zero,fun _=>rfl⟩⟩
 have rh:(ContinuousMap.id Z).Homotopic (p.comp g):=by
  refine⟨⟨K,?_,?_⟩⟩
  ·intro z
   obtain⟨w,rfl⟩:=b7 z
   exact(hk 0 w).trans (congrArg p (zero w))
  ·intro z
   obtain⟨w,rfl⟩:=b7 z
   exact(hk 1 w).trans (congrArg p (DFunLike.congr_fun hg w).symm)
 exact⟨⟨p,g,lh.symm,rh.symm⟩,rfl⟩
end vV
end ab.n5
end
section
open Set Topology Metric
open scoped unitInterval
namespace ab.cX
variable{X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
lemma pL{n:ℕ}(f:C(aO n,Y))(h:C(bo n,C(I,Y)))
  (zero:∀b,h b 0=f (e5.aG n b)):
  ∃k:C(aO n,C(I,Y)),(∀v,k v 0=f v)∧
   (∀b,k (e5.aG n b)=h b):=by
 let gn:=h.uncurry.comp ContinuousMap.prodSwap
 let K:=e5.dV f gn zero
 refine⟨(K.comp ContinuousMap.prodSwap).curry,e5.rk f gn zero,?_⟩
 intro b
 apply ContinuousMap.ext
 intro t
 exact e5.rl f gn zero t b
variable[T2Space X][CompactSpace X]
lemma k8(C:Set X){D:Set X}
  [RelCWComplex C D][RelCWComplex.FiniteType C](f:C(X,Y))
  (h:C(I×D,Y))(zero:∀d,h (0,d)=f d.val)(n:ℕ):
  ∃g:C(fE C n,C(I,Y)),(∀x,g x 0=f x.val)∧
   ∀(x:fE C n) (hx:x.val∈D) (t:I),g x t=h (t,⟨x.val,hx⟩):=by
 induction n with
 | zero=>
  have jM:fE C 0⊆D:=by
   unfold fE
   rw[Nat.cast_zero,RelCWComplex.skeletonLT_zero_eq_base]
  let r:C(fE C 0,D):=⟨fun x=>⟨x.val,jM x.property⟩,
   continuous_subtype_val.subtype_mk _⟩
  exact⟨(h.comp ContinuousMap.prodSwap).curry.comp r,
   fun x=>zero (r x),fun _ _ _=>rfl⟩
 | succ n ih=>
  obtain⟨g,g0,gb⟩:=ih
  let ck (i:RelCWComplex.cell C n):C(aO n,Y):=
   ⟨fun v=>f (cL n i v).val,
     f.continuous.comp (continuous_subtype_val.comp (cL n i).continuous)⟩
  let xD (i:RelCWComplex.cell C n):=g.comp (b1 n i)
  have eG (i:RelCWComplex.cell C n) (b:bo n):
    xD i b 0=ck i (e5.aG n b):=g0 (b1 n i b)
  choose k k0 kb using fun i=>pL (ck i) (xD i) (eG i)
  have dT (i:RelCWComplex.cell C n) (b:bo n):
    k i ⟨b,sphere_subset_closedBall b.2⟩=g (b1 n i b):=kb i b
  refine⟨gQ n g k dT,?_,?_⟩
  ·intro x
   obtain⟨a,rfl⟩:=cY n x
   rcases a with y|⟨i,v⟩
   ·exact(DFunLike.congr_fun (eb n g k dT y) 0).trans (g0 y)
   ·exact(DFunLike.congr_fun (gp n g k dT i v) 0).trans (k0 i v)
  ·intro x hx t
   let y:fE C n:=⟨x.val,(RelCWComplex.skeletonLT C n).base_subset hx⟩
   exact(DFunLike.congr_fun (eb n g k dT y) t).trans (gb y hx t)
omit [CompactSpace X]in
lemma rm(C:Set X){D:Set X}[RelCWComplex C D]
  [vW:RelCWComplex.FiniteDimensional C]:∃n:ℕ,C⊆fE C n:=by
 obtain⟨n,hn⟩:=Filter.eventually_atTop.mp
  vW.eventually_isEmpty_cell
 refine⟨n,?_⟩
 intro x hx
 have zl:D∪⋃m,⋃i:RelCWComplex.cell C m,RelCWComplex.closedCell m i=C:=
  RelCWComplex.union
 rw[←zl]at hx
 rcases hx with hx|hx
 ·exact(RelCWComplex.skeletonLT C n).base_subset hx
 obtain⟨m,hm⟩:=mem_iUnion.mp hx
 obtain⟨i,hi⟩:=mem_iUnion.mp hm
 have lt:m+1≤n:=by
  by_contra! h
  exact(hn m (by omega)).false i
 have le:(m:ℕ∞)+1≤n:=by exact_mod_cast lt
 exact RelCWComplex.skeletonLT_mono le (RelCWComplex.closedCell_subset_skeletonLT m i hi)
lemma k9{D:Set X}[RelCWComplex (univ:Set X) D]
  [RelCWComplex.Finite (univ:Set X)](f:C(X,Y))
  (h:C(I×D,Y))(zero:∀d,h (0,d)=f d.val):
  ∃H:C(I×X,Y),(∀x,H (0,x)=f x)∧∀t (d:D),H (t,d.val)=h (t,d):=by
 obtain⟨n,hn⟩:=rm (univ:Set X)
 let r:C(X,fE (univ:Set X) n):=
  ⟨fun x=>⟨x,hn (mem_univ x)⟩,continuous_id.subtype_mk _⟩
 obtain⟨g,g0,gb⟩:=k8 univ f h zero n
 exact⟨(g.comp r).uncurry.comp ContinuousMap.prodSwap,fun x=>g0 (r x),
  fun t d=>gb (r d.val) d.property t⟩
end ab.cX
end
section
open scoped unitInterval Topology Topology.Homotopy
open Topology
namespace ab.Topology
variable{N X Y E:Type*}[TopologicalSpace X][TopologicalSpace Y][TopologicalSpace E]
private def f0(t y:I):I:=
 Set.projIcc 0 1 zero_le_one ((1+(t:ℝ))*(y:ℝ)-(t:ℝ)/2)
private lemma pk(y:I):f0 0 y=y:=by
 simp[f0]
private lemma qt(t:I):f0 t 0=0:=by
 apply projIcc_eq_zero.mpr
 simp only[Set.Icc.coe_zero,mul_zero]
 linarith[t.2.1]
private lemma rn(t:I):f0 t 1=1:=by
 apply projIcc_eq_one.mpr
 simp only[Set.Icc.coe_one,mul_one]
 linarith[t.2.1]
private def il(t:I)(y:I^N):I^N:=fun i=>f0 t (y i)
private lemma h4:Continuous (fun p:I×I^N=>il p.1 p.2):=
 continuous_pi fun _=>continuous_projIcc.comp (by fun_prop)
private lemma jo(t:I){y:I^N}(hy:y∈Cube.boundary N):
  il t y∈Cube.boundary N:=by
 obtain⟨i,hi | hi⟩:=hy
 ·exact⟨i,Or.inl (by rw[il,hi,qt])⟩
 ·exact⟨i,Or.inr (by rw[il,hi,rn])⟩
private def i0{x:X}(f:Ω^ N X x):Ω^ N X x:=
 ⟨⟨fun y => f (il 1 y), (map_continuous f).comp
    (h4.comp (continuous_const.prodMk continuous_id))⟩,
   fun _ hy=>GenLoop.boundary f _ (jo _ hy)⟩
private lemma mH{x:X}(f:Ω^ N X x):GenLoop.Homotopic f (i0 f):=by
 refine ⟨{ toFun := fun p => f (il p.1 p.2)
           continuous_toFun:=(map_continuous f).comp h4
           map_zero_left:= ?_
           map_one_left:=fun _=>rfl
           prop':= ?_}⟩
 ·intro y
  exact congrArg f (funext fun i=>pk (y i))
 ·intro t y hy
  exact(GenLoop.boundary f _ (jo _ hy)).trans (GenLoop.boundary f y hy).symm
private def vX(y:I):I:=
 Set.projIcc 0 1 zero_le_one (min (4*(y:ℝ)) (4*(1-(y:ℝ))))
private lemma ub:vX 0=0:=by
 apply projIcc_eq_zero.mpr
 norm_num
private lemma uV:vX 1=0:=by
 apply projIcc_eq_zero.mpr
 norm_num
private lemma sR{y:I}(h:¬(f0 1 y=0∨f0 1 y=1)):
  vX y=1:=by
 simp only[f0,projIcc_eq_zero,projIcc_eq_one,Set.Icc.coe_one,not_or]at h
 apply projIcc_eq_one.mpr
 exact le_min (by linarith[h.1]) (by linarith[h.2])
section Finite
variable[Fintype N]
private def n6(y:I^N):ℝ:=∏i,(vX (y i):ℝ)
private lemma lV:Continuous (@n6 N _):=by
 apply continuous_finsetProd
 intro i _
 exact continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))
private lemma nD{y:I^N}(hy:y∈Cube.boundary N):n6 y=0:=by
 classical
 obtain⟨i,hi⟩:=hy
 unfold n6
 apply Finset.prod_eq_zero (Finset.mem_univ i)
 rcases hi with h | h<;>simp[h,ub,uV]
private lemma qu{y:I^N}(hy:il 1 y∉Cube.boundary N):n6 y=1:=by
 apply Finset.prod_eq_one
 intro i _
 have hi:¬(f0 1 (y i)=0∨f0 1 (y i)=1):=fun h=>hy ⟨i,h⟩
 rw[sR hi,Set.Icc.coe_one]
private def dH(t:I)(y:I^N):I:=
 Set.projIcc 0 1 zero_le_one ((t:ℝ)*n6 y)
private lemma sS(y:I^N):dH 0 y=0:=by simp[dH]
private lemma ro{y:I^N}(hy:il 1 y∉Cube.boundary N):dH 1 y=1:=by
 simp[dH,qu hy]
private lemma n7(t:I){y:I^N}(hy:y∈Cube.boundary N):
  dH t y=0:=by simp[dH,nD hy]
private lemma iF:Continuous (fun p:I×I^N=>dH p.1 p.2):=
 continuous_projIcc.comp ((continuous_subtype_val.comp continuous_fst).mul
  (lV.comp continuous_snd))
lemma la{y:Y}(u v:Ω^ N Y y){F:C(Y,X)}(hF:F.Nullhomotopic):
  (F.comp u.1).HomotopicRel (F.comp v.1) (Cube.boundary N):=by
 obtain⟨x,⟨H⟩⟩:=hF
 let f6:C(I^N,X):=
  ⟨fun z=>H (dH 1 z,y),H.continuous.comp
    ((iF.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)⟩
 have uW (w:Ω^ N Y y):(F.comp w.1).HomotopicRel f6 (Cube.boundary N):=by
  refine((show w.1.HomotopicRel (i0 w).1 _ from mH w).comp_continuousMap F).trans ?_
  refine ⟨{ toFun := fun p => H (dH p.1 p.2, i0 w p.2)
            continuous_toFun:=H.continuous.comp
             (iF.prodMk ((map_continuous (i0 w)).comp continuous_snd))
            map_zero_left:= ?_
            map_one_left:= ?_
            prop':= ?_}⟩
  ·intro z
   simp only[sS,H.apply_zero]
   rfl
  ·intro z
   change H (dH 1 z,w (il 1 z))=H (dH 1 z,y)
   by_cases hz:il 1 z∈Cube.boundary N
   ·rw[GenLoop.boundary w _ hz]
   ·rw[ro hz,H.apply_one,H.apply_one]
    rfl
  ·intro t z hz
   change H (dH t z,i0 w z)=F (i0 w z)
   exact(congrArg (fun s=>H (s,i0 w z)) (n7 t hz)).trans (H.apply_zero _)
 exact(uW u).trans (uW v).symm
end Finite
section w2
variable{p:E→X}(hp:IsCoveringMap p)(S:Set X)
def cq(S:Set X):C(S,X):=⟨Subtype.val,continuous_subtype_val⟩
end w2
lemma gC {F : C(Y, X)} (hF : F.Nullhomotopic) (y : Y)
  (g:FundamentalGroup Y y):FundamentalGroup.map F y g=1:=by
 obtain⟨γ⟩:=g
 let u:=(genLoopEquivOfUnique (Fin 1) (x:=y)).symm γ
 obtain⟨H⟩:=la u GenLoop.const hF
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
section w3
def e7(C:Set X)[CWComplex C]:Prop:=
 ∀n:ℕ,2<n→IsEmpty (RelCWComplex.cell C n)
lemma e7.sT[T2Space X]{C:Set X}[CWComplex C](h:e7 C)
  (S:CWComplex.Subcomplex C):e7 (S:Set X):=by
 intro n hn
 exact⟨fun j=>(h n hn).false j.val⟩
structure aY where
 cU:Type u
 [rp:TopologicalSpace cU]
 [zm:T2Space cU]
 ag:Set cU
 [cw:CWComplex ag]
 pj:e7 ag
instance aY.iT (A:aY):TopologicalSpace A.cU:=A.rp
instance aY.iH(A:aY):T2Space A.cU:=A.zm
instance aY.iC (A:aY):CWComplex A.ag:=A.cw
def aY.cell(B:aY){n:ℕ}(j:RelCWComplex.cell B.ag n):Set B.ag:=
 {x | x.val∈CWComplex.openCell (C:=B.ag) n j}
def h5(p:C(E,X)):Prop:=
 IsCoveringMap p∧Function.Surjective p∧PathConnectedSpace E∧
 ∃D:ℤ→(E≃ₜ E),(∀a,D 0 a=a)∧
  (∀m n a,D (m+n) a=D m (D n a))∧(∀n a,p (D n a)=p a)∧
  ∀a b,p a=p b→∃! n,D n a=b
def fK(G:Type*)[Group G]:Prop:=
 ∃q:G→*Multiplicative ℤ,Function.Surjective q
lemma fF{F:C(Y,X)}(hF:F.Nullhomotopic)
  {y:Y}{x:X}(he:F y=x)(g:FundamentalGroup Y y):
  FundamentalGroup.mapOfEq F he g=1:=by
 subst x
 obtain⟨γ⟩:=g
 change FundamentalGroup.mapOfEq F rfl (FundamentalGroup.fromPath (.mk γ))=1
 rw[FundamentalGroup.mapOfEq_apply]
 exact gC hF y (FundamentalGroup.fromPath (.mk γ))
end w3
section qv
def pl{E:Type u}[TopologicalSpace E][T2Space E]
  [CWComplex (Set.univ:Set E)](yx:e7 (Set.univ:Set E))
  (T:CWComplex.Subcomplex (Set.univ:Set E)):aY.{u}:=
 {cU:=E,ag:=(T:Set E),pj:=yx.sT T}
end qv
end ab.Topology
end
section
open Topology
namespace ab.Topology
variable{A B D:aY.{u}}{P:Type v}[TopologicalSpace P]
namespace aY
abbrev dB (A:aY):=Σ n,RelCWComplex.cell A.ag n
def w4(A:aY)(j:A.dB):Set A.ag:=A.cell j.2
lemma rr(x:A.ag):∃j:A.dB,x∈A.w4 j:=by
 have hx:x.val∈⋃n,⋃j,RelCWComplex.openCell (C:=A.ag) n j:=by
  rw[CWComplex.iUnion_openCell_eq_complex]
  exact x.property
 obtain⟨n,hn⟩:=Set.mem_iUnion.mp hx
 obtain⟨j,hj⟩:=Set.mem_iUnion.mp hn
 exact⟨⟨n,j⟩,hj⟩
lemma rt{x:A.ag}{j k:A.dB}(hj:x∈A.w4 j)
  (hk:x∈A.w4 k):j=k:=
 RelCWComplex.eq_of_not_disjoint_openCell (Set.not_disjoint_iff.mpr ⟨x.val,hj,hk⟩)
end aY
lemma h5.sU{X E:Type*}[TopologicalSpace X][TopologicalSpace E]
  {p:C(E,X)}(hp:h5 p)(s:C(X,E))(hs:∀x,p (s x)=x):False:=by
 obtain⟨hc,-,hE,D,h0,-,hD,hu⟩:=hp
 let:PathConnectedSpace E:=hE
 let e:=Classical.arbitrary E
 have ye:(s∘p:E→E)=id:=by
  apply hc.eq_of_comp_eq (s.continuous.comp p.continuous) continuous_id _ (s (p e))
  ·exact congrArg s (hs _)
  ·exact funext fun a=>hs (p a)
 have he (a:E):s (p a)=a:=congr_fun ye a
 have hz:D 1 e=e:=by
  calc D 1 e=s (p (D 1 e)):=(he _).symm
     _=s (p e):=congrArg s (hD 1 e)
     _=e:=he e
 exact one_ne_zero ((hu e e rfl).unique hz (h0 e))
lemma lW{G:Type*}[Group G](h:¬fK G)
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
namespace cC
section
open Classical Set Metric Topology
namespace ah.aN
abbrev aO (n:ℕ):=closedBall (0:Fin n→ℝ) 1
def cM(n:ℕ):aO n:=⟨0,by simp⟩
variable{X E:Type*}[TopologicalSpace X][TopologicalSpace E]
variable[CWComplex (univ:Set X)]{p:E→X}(yg:IsCoveringMap p)
abbrev Cell (n:ℕ):=Topology.RelCWComplex.cell (univ:Set X) n
def bf{n:ℕ}(i:Cell (X:=X) n):C(aO n,X):=
 ⟨fun z=>Topology.RelCWComplex.map n i z.val,
   continuousOn_iff_continuous_domRestrict.mp (Topology.RelCWComplex.continuousOn n i)⟩
end ah.aN
namespace ah.aN
open Classical
variable{X E:Type*}[TopologicalSpace X][TopologicalSpace E]
variable[CWComplex (univ:Set X)][T2Space X]
abbrev uc (X:Type*) [TopologicalSpace X] [CWComplex (univ:Set X)]:=
 Σ c:(Σ n,RelCWComplex.cell (univ:Set X) n),aO c.1
def e8:uc X→X:=fun c=>bf c.1.2 c.2
omit [T2Space X]in
lemma gq:Continuous (e8 (X:=X)):=
 continuous_sigma fun c=>(bf (X:=X) c.2).continuous
omit [T2Space X]in
lemma dI:Function.Surjective (e8 (X:=X)):=by
 intro x
 have hx:x∈⋃(n:ℕ) (i:RelCWComplex.cell (univ:Set X) n),
   RelCWComplex.closedCell n i:=by rw[CWComplex.union];trivial
 obtain⟨n,i,z,hz,rfl⟩:=by simpa only[Set.mem_iUnion,RelCWComplex.closedCell,Set.mem_image]using hx
 exact⟨⟨⟨n,i⟩,⟨z,hz⟩⟩,rfl⟩
lemma dW:IsQuotientMap (e8 (X:=X)):=by
 apply isQuotientMap_iff_isClosed.mpr
 refine⟨dI,fun A=>⟨fun h=>h.preimage gq,?_⟩⟩
 intro hA
 apply(CWComplex.closed (univ:Set X) A (Set.subset_univ A)).mpr
 intro n i
 have hD:IsClosed ((bf (X:=X) i) ⁻¹' A):=
  hA.preimage (continuous_sigmaMk (i:=(⟨n,i⟩:Σ n,RelCWComplex.cell (univ:Set X) n)))
 have uX:IsCompact ((bf (X:=X) i) ⁻¹' A):=hD.isCompact
 have he:bf i '' (bf i ⁻¹' A)=A∩RelCWComplex.closedCell n i:=by
  ext x
  constructor
  ·rintro⟨z,hz,rfl⟩
   exact⟨hz,z.val,z.property,rfl⟩
  ·rintro⟨hx,z,hz,rfl⟩
   exact⟨⟨z,hz⟩,hx,rfl⟩
 rw[←he]
 exact(uX.image (bf i).continuous).isClosed
end ah.aN
end
end cC
section
open Set Metric Topology
namespace ab.Topology
namespace aY
variable{A:aY.{u}}{n:ℕ}
def an(A:aY){n:ℕ}(i:RelCWComplex.cell A.ag n)(z:Fin n→ℝ):
  A.ag:=by
 classical
 exact if h:RelCWComplex.map n i z∈A.ag then⟨_,h⟩
  else⟨_,RelCWComplex.openCell_subset_complex n i (RelCWComplex.map_zero_mem_openCell n i)⟩
lemma fL(i:RelCWComplex.cell A.ag n){z:Fin n→ℝ}
  (hz:z∈closedBall 0 1):(A.an i z).val=RelCWComplex.map n i z:=by
 have hh:=RelCWComplex.closedCell_subset_complex n i ⟨z,hz,rfl⟩
 simp[an,hh]
def dX(A:aY){n:ℕ}(i:RelCWComplex.cell A.ag n):
  PartialEquiv (Fin n→ℝ) A.ag where
 toFun:=A.an i
 invFun x:=(RelCWComplex.map n i).symm x.val
 source:=ball 0 1
 target:=A.cell i
 map_source':=by
  intro z hz
  exact⟨z,hz,(fL i (ball_subset_closedBall hz)).symm⟩
 map_target':=by
  rintro x ⟨z,hz,he⟩
  rw[←he,(RelCWComplex.map n i).left_inv (by rwa[RelCWComplex.source_eq])]
  exact hz
 left_inv':=by
  intro z hz
  rw[fL i (ball_subset_closedBall hz)]
  exact(RelCWComplex.map n i).left_inv (by rwa[RelCWComplex.source_eq])
 right_inv':=by
  rintro x ⟨z,hz,he⟩
  rw[←he,(RelCWComplex.map n i).left_inv (by rwa[RelCWComplex.source_eq])]
  exact Subtype.ext ((fL i (ball_subset_closedBall hz)).trans he)
lemma jN(i:RelCWComplex.cell A.ag n):
  A.dX i '' ball 0 1=A.cell i:=
 (A.dX i).image_source_eq_target
lemma ez(i:RelCWComplex.cell A.ag n)(x:A.ag):
  x∈A.dX i '' closedBall 0 1↔x.val∈RelCWComplex.closedCell n i:=by
 constructor
 ·rintro⟨z,hz,rfl⟩
  exact⟨z,hz,(fL i hz).symm⟩
 ·rintro⟨z,hz,he⟩
  exact⟨z,hz,Subtype.ext ((fL i hz).trans he)⟩
namespace SI
scoped instance _root_.ab.Topology.aY.cN (A:aY):CWComplex (Set.univ:Set A.ag) where
 cell:=RelCWComplex.cell A.ag
 map:=fun _ i=>A.dX i
 source_eq:=fun _ _=>rfl
 continuousOn:=by
  intro n i
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply IsInducing.subtypeVal.continuous_iff.mpr
  have h:=(RelCWComplex.continuousOn n i).domRestrict
  convert! h using 1
  exact funext fun y=>fL i y.property
 continuousOn_symm:=by
  intro n i
  apply(RelCWComplex.continuousOn_symm n i).comp continuous_subtype_val.continuousOn
  rintro x ⟨z,hz,he⟩
  rw[←he]
  exact(RelCWComplex.map n i).map_source (by rwa[RelCWComplex.source_eq])
 pairwiseDisjoint':=by
  intro i _ j _ sH
  change Disjoint (A.dX i.2 '' ball 0 1) (A.dX j.2 '' ball 0 1)
  rw[jN,jN]
  exact Set.disjoint_left.mpr fun x hi hj=>sH (aY.rt (x:=x) (j:=i) (k:=j) hi hj)
 mapsTo':=by
  intro n i
  obtain⟨J,hJ⟩:=CWComplex.mapsTo' n i
  refine⟨J,fun z hz=> ?_⟩
  have hh:=hJ hz
  obtain⟨m,hm,j,hj,w5⟩:=by simpa only[Set.mem_iUnion]using hh
  refine Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr ⟨hm,Set.mem_iUnion.mpr
   ⟨j,Set.mem_iUnion.mpr ⟨hj,(ez j _).mpr ?_⟩⟩⟩⟩
  change(A.an i z).val∈RelCWComplex.closedCell (C:=A.ag) m j
  rw[fL i (sphere_subset_closedBall hz)]
  exact w5
 closed':=by
  intro K _ hK
  have hu:IsClosed (Subtype.val '' K:Set A.cU):=by
   apply(CWComplex.closed A.ag _ (by rintro _ ⟨x,_,rfl⟩;exact x.property)).mpr
   intro n i
   have hh:=(RelCWComplex.isClosed (C:=A.ag)).isClosedMap_subtype_val _ (hK n i)
   have he:Subtype.val '' (K∩A.dX i '' closedBall 0 1)=
     Subtype.val '' K∩RelCWComplex.closedCell n i:=by
    ext z
    constructor
    ·rintro⟨x,⟨hx,hy⟩,rfl⟩
     exact⟨⟨x,hx,rfl⟩,(ez i _).mp hy⟩
    ·rintro⟨⟨x,hx,rfl⟩,hy⟩
     exact⟨x,⟨hx,(ez i _).mpr hy⟩,rfl⟩
   rw[←he]
   exact hh
  simpa only[Set.preimage_image_eq _ Subtype.val_injective]using
   hu.preimage (continuous_subtype_val:Continuous (Subtype.val:A.ag→A.cU))
 union':=by
  apply Set.eq_univ_of_forall
  intro x
  obtain⟨⟨n,i⟩,hi⟩:=rr x
  exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr
   ⟨i,(ez i _).mpr (RelCWComplex.openCell_subset_closedCell _ _ hi)⟩⟩
end SI
end aY
open cC.ah.aN
def h6(A:aY.{u}):Prop:=
 ∀(x:A.ag) (χ:FundamentalGroup A.ag x→*Multiplicative ℤ),
  Function.Surjective χ→
  ∃ (E : Type u) (_ : TopologicalSpace E) (p : C(E,A.ag)), h5 p ∧
     ∃(e:E) (he:p e=x),χ.ker=(FundamentalGroup.mapOfEq p he).range
end ab.Topology
end
section
open Set Topology
open scoped unitInterval
namespace ab.Topology
def b8(X:Type*)[TopologicalSpace X]:Prop:=
 ∀x:X,∃U:Set X,IsOpen U∧x∈U∧IsPathConnected U∧
  ∀{y:X} (a b:Path x y),Set.range a⊆U→Set.range b⊆U→a.Homotopic b
namespace dm
structure dY(X:Type*)[TopologicalSpace X]where
 val:∀{a b:X},Path a b→ℤ
 zero:∀a,val (Path.refl a)=0
 add:∀{a b c} (p:Path a b) (q:Path b c),val (p.trans q)=val p+val q
 wN:∀{a b} {p q:Path a b},p.Homotopic q→val p=val q
variable{X:Type u}[TopologicalSpace X]{x:X}
section vY
open Path.Homotopic.Quotient
variable[PathConnectedSpace X](χ:FundamentalGroup X x→*Multiplicative ℤ)
def n8(x y:X):Path.Homotopic.Quotient x y:=by
 classical
 exact if h:x=y then h▸Path.Homotopic.Quotient.refl x
  else Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y)
private lemma ru(x:X):n8 x x=Path.Homotopic.Quotient.refl x:=by
 simp[n8]
def dU{a b:X}(x:X)(p:Path a b):Path.Homotopic.Quotient x x:=
 ((n8 x a).trans (.mk p)).trans (n8 x b).symm
lemma uY{a b c:X}(x:X)(p:Path a b)(q:Path b c):
  dU x (p.trans q)=(dU x p).trans (dU x q):=by
 simp only[dU,mk_trans,trans_assoc]
 rw[←trans_assoc (n8 x b).symm,symm_trans,refl_trans]
def e9:dY X where
 val p:=(χ (FundamentalGroup.fromPath (dU x p))).toAdd
 zero a:=by
  simp only[dU,mk_refl,trans_refl,trans_symm]
  change(χ 1).toAdd=0
  rw[map_one]
  rfl
 add p q:=by
  rw[uY]
  change(χ (FundamentalGroup.fromPath (dU x q)*
   FundamentalGroup.fromPath (dU x p))).toAdd=_
  rw[map_mul,mul_comm]
  rfl
 wN:=by
  intro a b p q h
  simp only[dU,Path.Homotopic.Quotient.eq.mpr h]
lemma jO(p:Path x x):
  (e9 χ).val p=(χ (FundamentalGroup.fromPath (.mk p))).toAdd:=by
 have h:=trans_symm (Path.Homotopic.Quotient.refl x)
 rw[refl_trans]at h
 simp only[e9,dU,ru,refl_trans,h,trans_refl]
end vY
structure b9(w:dY X)where
 ax:X
 pM:ℤ
lemma b9.ext{w:dY X}:∀{x y:b9 w},x.ax=y.ax→x.pM=y.pM→x=y
 | ⟨_,_⟩,⟨_,_⟩,rfl,rfl=>rfl
variable{w:dY X}
def iB(z:b9 w){y:X}(p:Path z.ax y):b9 w:=⟨y,z.pM+w.val p⟩
instance(w:dY X):TopologicalSpace (b9 w) where
 IsOpen S:=∀z∈S,∃U:Set X,IsOpen U∧z.ax∈U∧
  ∀{y:X} (p:Path z.ax y),Set.range p⊆U→iB z p∈S
 isOpen_univ:=fun _ _=>⟨univ,isOpen_univ,trivial,fun _ _=>trivial⟩
 isOpen_inter:=by
  intro S T hs ht z hz
  obtain⟨U,hu,vZ,ha⟩:=hs z hz.1
  obtain⟨V,hv,xy,hb⟩:=ht z hz.2
  exact⟨U∩V,hu.inter hv,⟨vZ,xy⟩,fun p h=>
   ⟨ha p (h.trans inter_subset_left),hb p (h.trans inter_subset_right)⟩⟩
 isOpen_sUnion:=by
  intro S hs z hz
  obtain⟨U,hu,hz⟩:=Set.mem_sUnion.mp hz
  obtain⟨V,hv,xy,h⟩:=hs U hu z hz
  exact⟨V,hv,xy,fun p hp=>Set.mem_sUnion.mpr ⟨U,hu,h p hp⟩⟩
lemma dn{S:Set (b9 w)}:IsOpen S↔
  ∀z∈S,∃U:Set X,IsOpen U∧z.ax∈U∧
   ∀{y:X} (p:Path z.ax y),Set.range p⊆U→iB z p∈S:=Iff.rfl
def dr(w:dY X):C(b9 w,X):=
 ⟨b9.ax,continuous_def.mpr fun U hU=>dn.mpr fun _ hz=>
   ⟨U,hU,hz,fun p h=>h p.target_mem_range⟩⟩
lemma ud[LocallyPathConnectedSpace X](w:dY X):IsOpenMap (dr w):=by
 intro S hs
 rw[isOpen_iff_mem_nhds]
 rintro _ ⟨z,hz,rfl⟩
 obtain⟨U,hu,vZ,h⟩:=dn.mp hs z hz
 obtain⟨V,⟨hv,xy,wO⟩,xE⟩:=(isOpen_isPathConnected_basis z.ax).mem_iff.mp
  (hu.mem_nhds vZ)
 refine Filter.mem_of_superset (hv.mem_nhds xy) ?_
 intro y hy
 let j:=wO.joinedIn z.ax xy y hy
 exact⟨_,h j.somePath (by rintro _ ⟨t,rfl⟩;exact xE (j.somePath_mem t)),rfl⟩
def wP(w:dY X)(x:X)(U:Set X)(n:ℤ):Set (b9 w):=
 {z | ∃p:Path x z.ax,Set.range p⊆U∧z.pM=n+w.val p}
lemma sV{U:Set X}(hU:IsOpen U)(x:X)(n:ℤ):IsOpen (wP w x U n):=by
 apply dn.mpr
 rintro z ⟨p,hp,hn⟩
 refine⟨U,hU,hp p.target_mem_range,?_⟩
 intro y q hq
 have h:Set.range (p.trans q)⊆U:=by
  rw[Path.trans_range]
  exact Set.union_subset hp hq
 refine⟨p.trans q,h,?_⟩
 change z.pM+w.val q=n+w.val (p.trans q)
 rw[hn,w.add,add_assoc]
lemma rv[LocallyPathConnectedSpace X](lX:b8 X)(w:dY X):
  IsCoveringMap (dr w):=by
 intro x
 obtain⟨U,hu,hx,wO,wQ⟩:=lX x
 let S:=wP w x U
 have uZ (i:ℤ):(S i).SurjOn (dr w) U:=by
  intro y hy
  let j:=wO.joinedIn x hx y hy
  exact⟨⟨y,i+w.val j.somePath⟩,
   ⟨j.somePath,by rintro _ ⟨t,rfl⟩;exact j.somePath_mem t,rfl⟩,rfl⟩
 have inj (i:ℤ):(S i).InjOn (dr w):=by
  rintro⟨a,m⟩ ⟨p,hp,hm⟩ ⟨b,n⟩ ⟨q,hq,hn⟩ sJ
  change a=b at sJ
  subst b
  exact b9.ext rfl (hm.trans ((congrArg (i+·) (w.wN (wQ p q hp hq))).trans hn.symm))
 have jP:Pairwise (Function.onFun Disjoint S):=by
  intro i j sH
  apply Set.disjoint_left.mpr
  rintro z ⟨p,hp,hi⟩ ⟨q,hq,hj⟩
  rw[w.wN (wQ p q hp hq)]at hi
  exact sH (add_right_cancel (hi.symm.trans hj))
 have yy:dr w ⁻¹' U⊆⋃i,S i:=by
  intro z hz
  let j:=wO.joinedIn x hx z.ax hz
  exact Set.mem_iUnion.mpr ⟨z.pM-w.val j.somePath,j.somePath,
   by rintro _ ⟨t,rfl⟩;exact j.somePath_mem t,(sub_add_cancel _ _).symm⟩
 have op (i:ℤ) {V:Set X} (hv:V⊆U):IsOpen V↔IsOpen (dr w ⁻¹' V∩S i):=by
  refine⟨fun h=>(h.preimage (dr w).continuous).inter (sV hu x i),fun h=> ?_⟩
  have hh:=ud w _ h
  rwa[Set.image_preimage_inter,Set.inter_eq_left.mpr (hv.trans (uZ i))]at hh
 let:Nonempty (X→b9 w):=⟨fun y=>⟨y,0⟩⟩
 refine(IsEvenlyCovered.of_trivialization (t:=
  IsOpen.trivializationDiscrete S U hu op inj uZ jP yy) ?_).to_isEvenlyCovered_preimage
 rw[IsOpen.trivializationDiscrete_baseSet]
 exact hx
private lemma u0{a b a' b':X}(γ:Path a b)(ha:a'=a)(hb:b'=b):
  w.val (γ.cast ha hb)=w.val γ:=by subst a' b';rfl
section yA
local instance vL:ContractibleSpace I:=
 (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,left_mem_Icc.mpr zero_le_one⟩
local instance yB:LocallyPathConnectedSpace I:=
 Convex.locallyPathConnectedSpace ℝ (convex_Icc (0:ℝ) 1)
def sW(γ:C(I,X))(t:I):Path (γ 0) (γ t):=
 (PathConnectedSpace.somePath 0 t).map γ.continuous
def m7(w:dY X)(γ:C(I,X))(m:ℤ)(t:I):b9 w:=
 ⟨γ t,m+w.val (sW γ t)⟩
lemma mI(w:dY X)(γ:C(I,X))(m:ℤ):
  Continuous (m7 w γ m):=by
 apply continuous_def.mpr
 intro S hs
 rw[isOpen_iff_mem_nhds]
 intro t ht
 obtain⟨U,hu,vZ,h⟩:=dn.mp hs (m7 w γ m t) ht
 obtain⟨V,⟨hv,y2,wO⟩,xE⟩:=(isOpen_isPathConnected_basis t).mem_iff.mp
  ((hu.preimage γ.continuous).mem_nhds (show t∈γ ⁻¹' U from vZ))
 refine Filter.mem_of_superset (hv.mem_nhds y2) ?_
 intro r hr
 let j:=wO.joinedIn t y2 r hr
 let q:=j.somePath.map γ.continuous
 have hq:Set.range q⊆U:=by
  rintro _ ⟨s,rfl⟩
  exact xE (j.somePath_mem s)
 have he:w.val (sW γ r)=w.val (sW γ t)+w.val q:=by
  have hh:=w.wN ((SimplyConnectedSpace.paths_homotopic
   (PathConnectedSpace.somePath 0 r) ((PathConnectedSpace.somePath 0 t).trans j.somePath)).map γ)
  rw[Path.map_trans,w.add]at hh
  exact hh
 have hz:m7 w γ m r=iB (m7 w γ m t) q:=by
  refine b9.ext rfl ?_
  change m+w.val (sW γ r)=m+w.val (sW γ t)+w.val q
  rw[he,add_assoc]
 exact(show m7 w γ m r∈S from hz.symm▸h q hq)
lemma rz{a b:X}(w:dY X)(γ:Path a b)(m:ℤ):
  m7 w γ.toContinuousMap m 0=⟨a,m⟩:=by
 have hh:=w.wN ((SimplyConnectedSpace.paths_homotopic
  (PathConnectedSpace.somePath (0:I) 0) (Path.refl 0)).map γ.toContinuousMap)
 have he:w.val (sW γ.toContinuousMap 0)=0:=hh.trans (w.zero (γ 0))
 exact b9.ext γ.source ((congrArg (m+·) he).trans (add_zero _))
lemma ue{a b:X}(w:dY X)(γ:Path a b)(m:ℤ):
  m7 w γ.toContinuousMap m 1=⟨b,m+w.val γ⟩:=by
 let w6:Path (0:I) 1:=⟨ContinuousMap.id _,rfl,rfl⟩
 have hh:=w.wN ((SimplyConnectedSpace.paths_homotopic
  (PathConnectedSpace.somePath (0:I) 1) w6).map γ.toContinuousMap)
 have he:w.val (sW γ.toContinuousMap 1)=w.val γ:=
  hh.trans (u0 γ γ.source γ.target)
 exact b9.ext γ.target (congrArg (m+·) he)
def lift(w:dY X){a b:X}(γ:Path a b)(m:ℤ):
  Path (⟨a,m⟩:b9 w) ⟨b,m+w.val γ⟩:=
 ⟨⟨m7 w γ.toContinuousMap m,mI ..⟩,rz ..,ue ..⟩
end yA
def fM(w:dY X)(k:ℤ)(z:b9 w):b9 w:=⟨z.ax,k+z.pM⟩
lemma f7(w:dY X)(k:ℤ):Continuous (fM w k):=by
 apply continuous_def.mpr
 intro S hs
 apply dn.mpr
 intro z hz
 obtain⟨U,hu,vZ,h⟩:=dn.mp hs (fM w k z) hz
 refine⟨U,hu,vZ,?_⟩
 intro y p hp
 change fM w k (iB z p)∈S
 have he:fM w k (iB z p)=iB (fM w k z) p:=
  b9.ext rfl (add_assoc _ _ _).symm
 rw[he]
 exact h p hp
def xF(w:dY X)(k:ℤ):b9 w≃ₜ b9 w where
 toFun:=fM w k
 invFun:=fM w (-k)
 left_inv z:=b9.ext rfl (neg_add_cancel_left k z.pM)
 right_inv z:=b9.ext rfl (add_neg_cancel_left k z.pM)
 continuous_toFun:=f7 w k
 continuous_invFun:=f7 w (-k)
lemma rA{z z':b9 w}(h:z.ax=z'.ax):∃! k:ℤ,xF w k z=z':=by
 refine⟨z'.pM-z.pM,b9.ext h (sub_add_cancel _ _),?_⟩
 intro k hk
 exact eq_sub_iff_add_eq.mpr (congrArg b9.pM hk)
section uf
variable[PathConnectedSpace X](χ:FundamentalGroup X x→*Multiplicative ℤ)
lemma kE(v3:Function.Surjective χ):PathConnectedSpace (b9 (e9 χ)):=by
 let w:=e9 χ
 let xG:b9 w:=⟨x,0⟩
 have qj (z:b9 w):Joined xG z:=by
  let p:Path x z.ax:=PathConnectedSpace.somePath _ _
  obtain⟨⟨γ⟩,yC⟩:=v3 (Multiplicative.ofAdd (z.pM-w.val p))
  have hg:w.val γ=z.pM-w.val p:=(jO χ γ).trans
   (congrArg Multiplicative.toAdd yC)
  have he:(⟨z.ax,0+w.val (γ.trans p)⟩:b9 w)=z:=by
   refine b9.ext rfl ?_
   rw[w.add,hg,zero_add,sub_add_cancel]
  exact⟨(lift w (γ.trans p) 0).cast rfl he.symm⟩
 exact⟨⟨xG⟩,fun a b=>(qj a).symm.trans (qj b)⟩
lemma gr[LocallyPathConnectedSpace X](lX:b8 X)(v3:Function.Surjective χ):
  h5 (dr (e9 χ)):=
 ⟨rv lX _,fun y=>⟨⟨y,0⟩,rfl⟩,kE χ v3,xF _,
   fun z=>b9.ext rfl (zero_add z.pM),
   fun m n z=>b9.ext rfl (add_assoc m n z.pM),
   fun _ _=>rfl,fun _ _=>rA⟩
lemma u1[LocallyPathConnectedSpace X](lX:b8 X):
  χ.ker=(FundamentalGroup.map (dr (e9 χ)) ⟨x,0⟩).range:=by
 let w:=e9 χ
 let o:b9 w:=⟨x,0⟩
 have hc:=rv lX w
 apply le_antisymm
 ·rintro⟨γ⟩ yC
  have hg:w.val γ=0:=(jO χ γ).trans
   (congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp yC))
  have he:o=⟨x,0+w.val γ⟩:=b9.ext rfl (by rw[hg,add_zero])
  exact⟨FundamentalGroup.fromPath (.mk ((lift w γ 0).cast rfl he)),rfl⟩
 ·rintro _ ⟨⟨δ⟩,rfl⟩
  let γ:Path x x:=δ.map (dr w).continuous
  let L:=lift w γ 0
  have he:(L:I→b9 w)=δ:=
   hc.eq_of_comp_eq L.continuous δ.continuous rfl 0 (L.source.trans δ.source.symm)
  have ht:(⟨x,0+w.val γ⟩:b9 w)=o:=
   L.target.symm.trans ((congr_fun he 1).trans δ.target)
  have hz:w.val γ=0:=(zero_add _).symm.trans (congrArg b9.pM ht)
  apply MonoidHom.mem_ker.mpr
  exact congrArg Multiplicative.ofAdd ((jO χ γ).symm.trans hz)
lemma ug[LocallyPathConnectedSpace X](lX:b8 X):
  χ.ker=(FundamentalGroup.mapOfEq (dr (e9 χ)) (x:=⟨x,0⟩) (y:=x) rfl).range:=by
 have he:FundamentalGroup.mapOfEq (dr (e9 χ)) (x:=⟨x,0⟩) (y:=x) rfl=
   FundamentalGroup.map (dr (e9 χ)) ⟨x,0⟩:=by
  apply MonoidHom.ext
  rintro⟨γ⟩
  exact FundamentalGroup.mapOfEq_apply (dr (e9 χ)) (x:=⟨x,0⟩) rfl
   (FundamentalGroup.fromPath (.mk γ))
 rw[he]
 exact u1 χ lX
end uf
end dm
lemma hT (A:aY)[ConnectedSpace A.ag]
  [LocallyPathConnectedSpace A.ag](lX:b8 A.ag):
  h6 A:=by
 let:PathConnectedSpace A.ag:= .of_locallyPathConnectedSpace
 intro x χ v3
 exact⟨dm.b9 (dm.e9 χ),inferInstance,
  dm.dr _,dm.gr χ lX v3,⟨x,0⟩,rfl,
  dm.ug χ lX⟩
end ab.Topology
end
namespace cC
section
open Classical Set Metric Topology
namespace ah.aL
open Classical Set Metric Topology
open aN
variable{X:Type u}[TopologicalSpace X]{J:Type v}{n:ℕ}
structure ay(X:Type u)[TopologicalSpace X](J:Type v)(n:ℕ)where
 aF:Set X
 c0:IsClosed aF
 an:J→C(aO n,X)
 boundary:∀j (z:aO n), ‖z.val‖ =1→an j z∈aF
 bK:∀j (z:aO n), ‖z.val‖ <1→an j z∉aF
 bx:∀j k (z w:aO n), ‖z.val‖ <1→ ‖w.val‖ <1→
  an j z=an k w→j=k∧z=w
 aQ:IsQuotientMap (Sum.elim (Subtype.val:aF→X)
  (fun p:Σ _:J,aO n=>an p.1 p.2))
namespace ay
variable(a:ay X J n)
abbrev kO:=a.aF⊕(Σ _:J,aO n)
def q:a.kO→X:=Sum.elim Subtype.val (fun p=>a.an p.1 p.2)
def cO:a.kO→ℝ:=Sum.elim (fun _=>1) (fun p=> ‖p.2.val‖)
@[simp] lemma bj(z:aO n): ‖z.val‖ ≤1:=by
 simpa only[mem_closedBall,dist_zero_right]using z.property
lemma fH (p r : a.kO) (h : a.q p = a.q r) :
  a.cO p=a.cO r:=by
 cases p with
 | inl x=>
  cases r with
  | inl y=>rfl
  | inr p=>
   change x.val=a.an p.1 p.2 at h
   change(1:ℝ)= ‖p.2.val‖
   apply le_antisymm _ (bj p.2)
   by_contra hn
   exact a.bK p.1 p.2 (lt_of_not_ge hn) (h▸x.property)
 | inr p=>
  cases r with
  | inl x=>
   change a.an p.1 p.2=x.val at h
   change ‖p.2.val‖ =1
   apply le_antisymm (bj p.2)
   by_contra hn
   exact a.bK p.1 p.2 (lt_of_not_ge hn) (h.symm▸x.property)
  | inr r=>
   change a.an p.1 p.2=a.an r.1 r.2 at h
   change ‖p.2.val‖ = ‖r.2.val‖
   by_cases hp: ‖p.2.val‖ <1
   ·have hr: ‖r.2.val‖ <1:=by
          by_contra hr
          have zo: ‖r.2.val‖ =1:=le_antisymm (bj r.2) (le_of_not_gt hr)
          exact a.bK p.1 p.2 hp (h.symm▸a.boundary r.1 r.2 zo)
    exact congrArg (fun z:aO n=> ‖z.val‖) (a.bx p.1 r.1 p.2 r.2 hp hr h).2
   ·have yh: ‖p.2.val‖ =1:=le_antisymm (bj p.2) (le_of_not_gt hp)
    have hr:¬ ‖r.2.val‖ <1:=fun hr=>
          a.bK r.1 r.2 hr (h▸a.boundary p.1 p.2 yh)
    exact yh.trans (le_antisymm (bj r.2) (le_of_not_gt hr)).symm
def jQ(x:X):a.kO:=(a.aQ.surjective x).choose
@[simp] lemma mJ(x:X):a.q (a.jQ x)=x:=
 (a.aQ.surjective x).choose_spec
def ej(x:X):ℝ:=a.cO (a.jQ x)
@[simp] lemma f8(p:a.kO):a.ej (a.q p)=a.cO p:=
 a.fH _ _ (a.mJ _)
lemma jC:Continuous a.cO:=by
 apply Continuous.sumElim continuous_const
 exact continuous_sigma (fun _=>continuous_norm.comp continuous_subtype_val)
lemma h7:Continuous a.ej:=by
 apply a.aQ.continuous_iff.mpr
 change Continuous (a.ej∘a.q)
 simpa only[Function.comp_def,a.f8]using a.jC
@[simp] lemma i1(x:a.aF):a.ej x.val=1:=a.f8 (.inl x)
@[simp] lemma c1(j:J)(z:aO n):a.ej (a.an j z)= ‖z.val‖ :=
 a.f8 (.inr ⟨j,z⟩)
lemma h8(x:X):a.ej x=1↔x∈a.aF:=by
 constructor
 ·intro h
  obtain⟨p,rfl⟩:=a.aQ.surjective x
  change a.ej (a.q p)=1 at h
  rw[a.f8]at h
  cases p with
  | inl y=>exact y.property
  | inr p=>exact a.boundary p.1 p.2 h
 ·intro h
  exact a.i1 ⟨x,h⟩
def ek:Set X:={x | 0<a.ej x}
def pN:Set X:={x | a.ej x<1}
lemma sX:IsOpen a.ek:=isOpen_lt continuous_const a.h7
lemma sY:IsOpen a.pN:=isOpen_lt a.h7 continuous_const
lemma lY:a.ek∪a.pN=univ:=by
 ext x
 simp only[mem_union,mem_univ,iff_true]
 change 0<a.ej x∨a.ej x<1
 by_cases h:0<a.ej x
 ·exact Or.inl h
 ·exact Or.inr (by linarith)
lemma lb:a.aF⊆a.ek:=by
 intro x hx
 change 0<a.ej x
 rw[(a.h8 x).mpr hx]
 norm_num
end ay
end ah.aL
namespace ah.aL
open Classical Set Metric Topology aN
variable{X:Type*}[TopologicalSpace X][T2Space X][CWComplex (univ:Set X)]
def f1(m:ℕ):Set X:=CWComplex.skeletonLT (univ:Set X) m
lemma c8{k m:ℕ}(hk:k< m)(i:Cell (X:=X) k)(z:aO k):
  bf i z∈f1 (X:=X) m:=by
 apply RelCWComplex.skeletonLT_mono (show(k:ℕ∞)+1≤(m:ℕ∞) by exact_mod_cast Nat.succ_le_of_lt hk)
  (RelCWComplex.closedCell_subset_skeletonLT k i (show bf i z∈RelCWComplex.closedCell k i from ?_))
 exact⟨z.val,z.property,rfl⟩
def dN(m:ℕ):
  f1 (X:=X) m⊕(Σ _:Cell (X:=X) m,aO m)→X:=
 Sum.elim Subtype.val (fun c=>bf c.1 c.2)
lemma fa(m:ℕ):
  Continuous (dN (X:=X) m):=
 continuous_subtype_val.sumElim (continuous_sigma (fun i=>(bf i).continuous))
lemma fb(m:ℕ)
  (hd:∀k,m<k→IsEmpty (Cell (X:=X) k)):
  Function.Surjective (dN (X:=X) m):=by
 intro x
 obtain⟨⟨⟨k,i⟩,z⟩,rfl⟩:=dI (X:=X) x
 by_cases hk:k< m
 ·exact⟨.inl ⟨bf i z,c8 hk i z⟩,rfl⟩
 ·have zq:k=m:=by
   by_contra h
   have:=hd k (by omega)
   exact isEmptyElim i
  subst k
  exact⟨.inr ⟨i,z⟩,rfl⟩
lemma fN(m:ℕ)
  (hd:∀k,m<k→IsEmpty (Cell (X:=X) k)):
  IsQuotientMap (dN (X:=X) m):=by
 apply isQuotientMap_iff_isClosed.mpr
 refine⟨fb m hd,fun A=>
  ⟨fun h=>h.preimage (fa m),?_⟩⟩
 intro hA
 apply dW.isClosed_preimage.mp
 rw[isClosed_sigma_iff]
 rintro⟨k,i⟩
 by_cases hk:k< m
 ·let f:aO k→f1 (X:=X) m⊕(Σ _:Cell (X:=X) m,aO m):=
   fun z=> .inl ⟨bf i z,c8 hk i z⟩
  have hf:Continuous f:=continuous_inl.comp ((bf i).continuous.subtype_mk (c8 hk i))
  exact hA.preimage hf
 ·have zq:k=m:=by
   by_contra h
   have:=hd k (by omega)
   exact isEmptyElim i
  subst k
  exact hA.preimage (continuous_inr.comp (continuous_sigmaMk (i:=i)))
def bc(m:ℕ)(hd:∀k,m<k→IsEmpty (Cell (X:=X) k)):
  ay X (Cell (X:=X) m) m where
 aF:=f1 m
 c0:=(CWComplex.skeletonLT (univ:Set X) m).closed'
 an:=bf
 boundary:=by
  intro i z hz
  exact RelCWComplex.cellFrontier_subset_skeletonLT m i
   ⟨z.val,by simpa only[mem_sphere,dist_zero_right]using hz,rfl⟩
 bK:=by
  intro i z hz hl
  exact Set.disjoint_left.mp (RelCWComplex.disjoint_skeletonLT_openCell le_rfl) hl
   ⟨z.val,by simpa only[mem_ball,dist_zero_right]using hz,rfl⟩
 bx := by
  intro i j z w hz hw he
  have xH:z.val∈ball (0:Fin m→ℝ) 1:=by simpa only[mem_ball,dist_zero_right]using hz
  have uh:w.val∈ball (0:Fin m→ℝ) 1:=by simpa only[mem_ball,dist_zero_right]using hw
  by_cases sH:i=j
  ·subst j
   refine⟨rfl,Subtype.ext ((RelCWComplex.map m i).injOn ?_ ?_ he)⟩
   ·simpa only[RelCWComplex.source_eq]using xH
   ·simpa only[RelCWComplex.source_eq]using uh
  ·exfalso
   exact Set.disjoint_left.mp (RelCWComplex.disjoint_openCell_of_ne
       (show(⟨m,i⟩:Σ k,Cell (X:=X) k)≠⟨m,j⟩ by simpa using sH))
       ⟨z.val,xH,rfl⟩ ⟨w.val,uh,he.symm⟩
 aQ:=fN m hd
end ah.aL
namespace ah.aL
open Classical Set Metric Topology aN
open scoped unitInterval
variable{n:ℕ}
abbrev a4 (n:ℕ):={z:aO n//0< ‖z.val‖}
def h9(t:I)(z:a4 n):ℝ:=(1-t.val)+t.val/ ‖z.val.val‖
lemma ld(t:I)(z:a4 n):0≤h9 t z:=
 add_nonneg (sub_nonneg.mpr t.property.2) (div_nonneg t.property.1 (norm_nonneg _))
def dE(t:I)(z:a4 n):Fin n→ℝ:=h9 t z•z.val.val
lemma fc(t:I)(z:a4 n):
  ‖dE t z‖ =(1-t.val)*‖z.val.val‖ +t.val:=by
 rw[dE,norm_smul,Real.norm_eq_abs,abs_of_nonneg (ld t z)]
 dsimp[h9]
 rw[add_mul,div_mul_cancel₀ _ (ne_of_gt z.property)]
lemma mK(t:I)(z:a4 n):0< ‖dE t z‖ :=by
 rw[fc]
 have hz:=z.property
 have hb:=ay.bj z.val
 have ht:=mul_nonneg t.property.1 (sub_nonneg.mpr hb)
 nlinarith
lemma nE(t:I)(z:a4 n): ‖dE t z‖ ≤1:=by
 rw[fc]
 have h:=mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr (ay.bj z.val))
 nlinarith
def cP(t:I)(z:a4 n):a4 n:=
 ⟨⟨dE t z,by simpa only [mem_closedBall,dist_zero_right] using nE t z⟩,
   mK t z⟩
@[simp] lemma uO(z:a4 n):cP 0 z=z:=by
 apply Subtype.ext
 apply Subtype.ext
 simp[cP,dE,h9]
@[simp] lemma kF(z:a4 n): ‖(cP 1 z).val.val‖ =1:=by
 change ‖dE 1 z‖ =1
 rw[fc]
 norm_num
lemma dg(t:I)(z:a4 n)(hz: ‖z.val.val‖ =1):
  cP t z=z:=by
 apply Subtype.ext
 apply Subtype.ext
 change((1-t.val)+t.val/ ‖z.val.val‖)•z.val.val=z.val.val
 rw[hz,div_one,sub_add_cancel,one_smul]
lemma jD:Continuous (fun p:I×a4 n=>cP p.1 p.2):=by
 apply Continuous.subtype_mk
 apply Continuous.subtype_mk
 change Continuous (fun p:I×a4 n=>
  ((1-p.1.val)+p.1.val/ ‖p.2.val.val‖)•p.2.val.val)
 have hz:Continuous (fun p:I×a4 n=>p.2.val.val):=by fun_prop
 exact((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
  ((continuous_subtype_val.comp continuous_fst).div (continuous_norm.comp hz)
    (fun p=>ne_of_gt p.2.property))).smul hz
end ah.aL
namespace ah.aL
open Classical Set Metric Topology aN
open scoped unitInterval
variable{X J:Type*}[TopologicalSpace X]{n:ℕ}
namespace ay
variable(a:ay X J n)
abbrev fe:=a.aF⊕(Σ _:J,a4 n)
def ia:a.fe→a.kO:=Sum.map id (Sigma.map id (fun _ z=>z.val))
def dO:a.fe→a.ek:=fun p=>⟨a.q (a.ia p),by
 change 0<a.ej (a.q (a.ia p))
 rw[a.f8]
 cases p with
 | inl x=>exact(zero_lt_one:(0:ℝ)<1)
 | inr p=>exact p.2.property⟩
lemma lj:Continuous a.ia:=
 continuous_id.sumMap (continuous_sigma fun _=>continuous_sigmaMk.comp continuous_subtype_val)
lemma nF:IsOpenMap a.ia:=by
 have ho:IsOpen {z:aO n | 0< ‖z.val‖}:=
  isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)
 have hv:IsOpenMap (fun z:a4 n=>z.val):=ho.isOpenMap_subtype_val
 exact IsOpenMap.id.sumMap (isOpenMap_sigma.mpr fun _=>isOpenMap_sigmaMk.comp hv)
lemma ib:Continuous a.dO:=
 (a.aQ.continuous.comp a.lj).subtype_mk _
lemma kP:Set.range a.ia={p | 0<a.cO p}:=by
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
lemma ff:Function.Surjective a.dO:=by
 intro x
 obtain⟨p,hp⟩:=a.aQ.surjective x.val
 change a.q p=x.val at hp
 have hr:0<a.cO p:=by
  rw[←a.f8]
  rw[hp]
  exact x.property
 obtain⟨r,rfl⟩:=(show p∈Set.range a.ia from by rw[a.kP];exact hr)
 exact⟨r,Subtype.ext hp⟩
lemma nG:IsQuotientMap a.dO:=by
 refine⟨IsCoinducing.of_isOpen_preimage_iff_isOpen (fun A=> ?_),a.ff⟩
 constructor
 ·intro hA
  have he:a.ia '' (a.dO ⁻¹' A)=a.q ⁻¹' ((Subtype.val:a.ek→X)'' A):=by
   ext p
   constructor
   ·rintro⟨r,hr,rfl⟩
    exact⟨a.dO r,hr,rfl⟩
   ·rintro⟨x,hx,hp⟩
    have hr:0<a.cO p:=by
     rw[←a.f8,←hp]
     exact x.property
    obtain⟨r,rfl⟩:=(show p∈Set.range a.ia from by rw[a.kP];exact hr)
    refine⟨r,?_,rfl⟩
    have hh:a.dO r=x:=Subtype.ext hp.symm
    change a.dO r∈A
    rw[hh]
    exact hx
  have ho:IsOpen ((Subtype.val:a.ek→X)'' A):=
   a.aQ.isOpen_preimage.mp (he▸a.nF _ hA)
  have:=ho.preimage (continuous_subtype_val (p:=fun x=>x∈a.ek))
  simpa only[Set.preimage_image_eq _ Subtype.val_injective]using this
 ·intro hA
  exact hA.preimage a.ib
end ay
private lemma kG{A B C T:Type*}[TopologicalSpace A][TopologicalSpace B]
  [TopologicalSpace C][TopologicalSpace T]{f:(A⊕B)×T→C}
  (hA:Continuous (fun p:A×T=>f (.inl p.1,p.2)))
  (hB:Continuous (fun p:B×T=>f (.inr p.1,p.2))):Continuous f:=by
 have h:Continuous (f∘(Homeomorph.sumProdDistrib:(A⊕B)×T≃ₜ (A×T)⊕(B×T)).symm):=
  continuous_sum_dom.mpr ⟨hA,hB⟩
 simpa only[Function.comp_def,Homeomorph.symm_apply_apply]using h.comp (Homeomorph.sumProdDistrib).continuous
private lemma jE{A:Type*}{B:A→Type*}{C T:Type*}
  [∀a,TopologicalSpace (B a)][TopologicalSpace C][TopologicalSpace T]
  {f:(Sigma B)×T→C}
  (h:∀a,Continuous (fun p:B a×T=>f (⟨a,p.1⟩,p.2))):Continuous f:=by
 have hh:Continuous (f∘(Homeomorph.sigmaProdDistrib:(Sigma B)×T≃ₜ Σ a,B a×T).symm):=
  continuous_sigma h
 simpa only[Function.comp_def,Homeomorph.symm_apply_apply]using hh.comp (Homeomorph.sigmaProdDistrib).continuous
namespace ay
variable(a:ay X J n)
def gD:a.fe×I→a.fe:=fun p=>
 match p.1 with
 | .inl x=> .inl x
 | .inr c=> .inr ⟨c.1,cP p.2 c.2⟩
lemma lk:Continuous a.gD:=by
 apply kG
 ·exact continuous_inl.comp continuous_fst
 ·apply jE
  intro j
  have hs:Continuous (Prod.swap:a4 n×I→I×a4 n):=
   continuous_swap
  have hi:Continuous (Sigma.mk (β:=fun _:J=>a4 n) j):=
   continuous_sigmaMk
  have hr:=(jD (n:=n)).comp hs
  exact continuous_inr.comp (hi.comp hr)
@[simp] lemma qw(p:a.fe):a.gD (p,0)=p:=by
 cases p with
 | inl x=>rfl
 | inr c=>simp[gD]
lemma ll(p:a.fe):(a.dO (a.gD (p,1))).val∈a.aF:=by
 cases p with
 | inl x=>exact x.property
 | inr c=>exact a.boundary c.1 (cP 1 c.2).val (kF c.2)
lemma mL (t : I) {p r : a.fe} (h : a.dO p = a.dO r) :
  a.dO (a.gD (p,t))=a.dO (a.gD (r,t)):=by
 apply Subtype.ext
 have h':=congrArg Subtype.val h
 cases p with
 | inl x=>
  cases r with
  | inl y=>exact h'
  | inr c=>
   change x.val=a.an c.1 c.2.val at h'
   have hc: ‖c.2.val.val‖ =1:=by
    rw[←a.c1,←h',a.i1]
   change x.val=a.an c.1 (cP t c.2).val
   rw[dg t c.2 hc]
   exact h'
 | inr c=>
  cases r with
  | inl x=>
   change a.an c.1 c.2.val=x.val at h'
   have hc: ‖c.2.val.val‖ =1:=by
    rw[←a.c1,h',a.i1]
   change a.an c.1 (cP t c.2).val=x.val
   rw[dg t c.2 hc]
   exact h'
  | inr d=>
   change a.an c.1 c.2.val=a.an d.1 d.2.val at h'
   by_cases hc: ‖c.2.val.val‖ <1
   ·have hd: ‖d.2.val.val‖ <1:=by
          rw[←a.c1,←h',a.c1]
          exact hc
    obtain⟨hj,hz⟩:=a.bx c.1 d.1 c.2.val d.2.val hc hd h'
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
   ·have v5: ‖c.2.val.val‖ =1:=le_antisymm (bj c.2.val) (le_of_not_gt hc)
    have hd: ‖d.2.val.val‖ =1:=by rw[←a.c1,←h',a.c1,v5]
    change a.an c.1 (cP t c.2).val=a.an d.1 (cP t d.2).val
    rw[dg t c.2 v5,dg t d.2 hd]
    exact h'
end ay
end ah.aL
namespace ah.aL.ay
open Classical Set Metric Topology
open scoped unitInterval
variable{X J:Type*}[TopologicalSpace X]{n:ℕ}(a:ay X J n)
def dh(x:a.ek):a.fe:=(a.ff x).choose
@[simp] lemma fI(x:a.ek):a.dO (a.dh x)=x:=
 (a.ff x).choose_spec
def ui(p:a.ek×I):a.ek:=a.dO (a.gD (a.dh p.1,p.2))
@[simp] lemma w7(p:a.fe)(t:I):a.ui (a.dO p,t)=a.dO (a.gD (p,t)):=
 a.mL t (a.fI (a.dO p))
lemma js:Continuous a.ui:=by
 apply a.nG.continuous_lift_prod_left
 have h:=a.ib.comp a.lk
 simpa only[Function.comp_def,a.w7]using h
@[simp] lemma uj(x:a.ek):a.ui (x,0)=x:=by
 change a.dO (a.gD (a.dh x,0))=x
 rw[a.qw,a.fI]
lemma n9(x:a.ek):(a.ui (x,1)).val∈a.aF:=
 a.ll (a.dh x)
def i2:C(a.aF,a.ek):=
 ⟨fun x=>⟨x.val,a.lb x.property⟩,continuous_subtype_val.subtype_mk _⟩
def eH:C(a.ek,a.aF):=
 ⟨fun x=>⟨(a.ui (x,1)).val,a.n9 x⟩,
   (continuous_subtype_val.comp (a.js.comp (continuous_id.prodMk continuous_const))).subtype_mk _⟩
def oa:(ContinuousMap.id a.ek).Homotopy (a.i2.comp a.eH) where
 toFun p:=a.ui (p.2,p.1)
 continuous_toFun:=a.js.comp continuous_swap
 map_zero_left:=a.uj
 map_one_left _:=rfl
end ah.aL.ay
namespace ah.aL
open Classical Set Metric Topology aN
variable{X J:Type*}[TopologicalSpace X]{n:ℕ}
abbrev f9 (n:ℕ):={z:aO n// ‖z.val‖ <1}
namespace ay
variable(a:ay X J n)
lemma ga{p r:a.kO}(hp:a.cO p<1)(h:a.q p=a.q r):p=r:=by
 have hr:a.cO r<1:=(a.fH p r h)▸hp
 cases p with
 | inl x=>exact(lt_irrefl (1:ℝ) hp).elim
 | inr p=>
  cases r with
  | inl x=>exact(lt_irrefl (1:ℝ) hr).elim
  | inr r=>
   obtain⟨hj,hz⟩:=a.bx p.1 r.1 p.2 r.2 hp hr h
   congr 1
   exact Sigma.ext hj (heq_of_eq hz)
def f2:(Σ _:J,f9 n)→a.kO:=fun p=> .inr ⟨p.1,p.2.val⟩
def ob:(Σ _:J,f9 n)→a.pN:=fun p=>⟨a.q (a.f2 p),by
 change a.ej (a.an p.1 p.2.val)<1
 rw[a.c1]
 exact p.2.property⟩
lemma ln:Continuous a.f2:=
 continuous_inr.comp (continuous_sigma fun _=>continuous_sigmaMk.comp continuous_subtype_val)
lemma nH:IsOpenMap a.f2:=
 isOpenMap_inr.comp (isOpenMap_sigma.mpr (fun _=>isOpenMap_sigmaMk.comp
  ((isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const).isOpenMap_subtype_val)))
lemma lZ:Continuous a.ob:=
 (a.aQ.continuous.comp a.ln).subtype_mk _
lemma mM:Function.Injective a.ob:=by
 intro p r h
 have he:=a.ga (p:=a.f2 p) (r:=a.f2 r) p.2.property (congrArg Subtype.val h)
 have hh:(⟨p.1,p.2.val⟩:Σ _:J,aO n)=⟨r.1,r.2.val⟩:=Sum.inr_injective he
 cases p with
 | mk j z=>
  cases r with
  | mk k w=>
   have hj:j=k:=congrArg Sigma.fst hh
   subst k
   have hz:z.val=w.val:=by simpa only[Sigma.mk.inj_iff,heq_eq_eq,true_and]using hh
   have xH:z=w:=Subtype.ext hz
   subst w
   rfl
lemma l0:Function.Surjective a.ob:=by
 intro x
 obtain⟨p,hp⟩:=a.aQ.surjective x.val
 change a.q p=x.val at hp
 have hr:a.cO p<1:=by rw[←a.f8,hp];exact x.property
 cases p with
 | inl y=>exact(lt_irrefl (1:ℝ) hr).elim
 | inr p=>exact⟨⟨p.1,⟨p.2,hr⟩⟩,Subtype.ext hp⟩
lemma oc:IsOpenMap a.ob:=by
 have h:IsOpenMap (a.q∘a.f2):=by
  intro W hW
  apply a.aQ.isOpen_preimage.mp
  have he:a.q ⁻¹' ((a.q∘a.f2)'' W)=a.f2 '' W:=by
   ext p
   constructor
   ·rintro⟨r,hr,he⟩
    exact⟨r,hr,a.ga (p:=a.f2 r) r.2.property he⟩
   ·rintro⟨r,hr,rfl⟩
    exact⟨r,hr,rfl⟩
  change IsOpen (a.q ⁻¹' ((a.q∘a.f2)'' W))
  rw[he]
  exact a.nH W hW
 exact h.subtype_mk _
def gs:(Σ _:J,f9 n)≃ₜ a.pN:=
 (Equiv.ofBijective a.ob ⟨a.mM,a.l0⟩).toHomeomorphOfContinuousOpen
   a.lZ a.oc
end ay
end ah.aL
namespace ah.aL
open Set Metric Topology aN
def i3(n:ℕ):f9 n≃ₜ ball (0:Fin n→ℝ) 1 where
 toFun z:=⟨z.val.val,by simpa only[mem_ball,dist_zero_right]using z.property⟩
 invFun z:=⟨⟨z.val,ball_subset_closedBall z.property⟩,by simpa only[mem_ball,dist_zero_right]using z.property⟩
 left_inv _:=rfl
 right_inv _:=rfl
 continuous_toFun:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
 continuous_invFun:=(continuous_subtype_val.subtype_mk _).subtype_mk _
end ah.aL
end
end cC
section
open Set Metric Topology cC.ah.aN cC.ah.aL
namespace ab.Topology
variable{X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
def bG(X:Type*)[TopologicalSpace X]:Prop:=
 ∀x:X,∃U:Set X,IsOpen U∧x∈U∧(cq U).Nullhomotopic
lemma bG.lX[LocallyPathConnectedSpace X](h:bG X):
  b8 X:=by
 intro x
 obtain⟨U,hu,hx,hn⟩:=h x
 obtain⟨V,⟨hv,zs,wO⟩,xE⟩:=(isOpen_isPathConnected_basis x).mem_iff.mp (hu.mem_nhds hx)
 refine⟨V,hv,zs,wO,?_⟩
 intro y p q hp hq
 let γ:=p.trans q.symm
 have hr:range γ⊆U:=by
  change range (p.trans q.symm)⊆U
  rw[Path.trans_range,Path.symm_range]
  exact(union_subset hp hq).trans xE
 let r:Path (⟨x,hx⟩:U) ⟨x,hx⟩:=
  ⟨⟨fun t => ⟨γ t, hr (mem_range_self t)⟩, γ.continuous.subtype_mk _⟩,
    Subtype.ext γ.source,Subtype.ext γ.target⟩
 have he:=fF hn rfl
  (FundamentalGroup.fromPath (.mk r))
 rw[FundamentalGroup.mapOfEq_apply]at he
 open Path.Homotopic.Quotient in
  have hh:(mk p).trans (mk q).symm=Path.Homotopic.Quotient.refl x:=
   congrArg FundamentalGroup.toPath he
  apply Path.Homotopic.Quotient.exact
  have yD:=congrArg (fun z=>z.trans (mk q)) hh
  simpa only[trans_assoc,symm_trans,trans_refl,refl_trans]using yD
private lemma rB{f:C(Y,X)}(hf:IsOpenEmbedding f)(hn:f.Nullhomotopic):
  IsOpen (range f)∧(cq (range f)).Nullhomotopic:=by
 let e:=hf.toIsEmbedding.toHomeomorph
 have h:f.comp (⟨e.symm,e.symm.continuous⟩:C(range f,Y))=cq (range f):=by
  ext z
  exact congrArg Subtype.val (e.apply_symm_apply z)
 exact⟨hf.isOpen_range,h▸hn.comp_left (⟨e.symm,e.symm.continuous⟩:C(range f,Y))⟩
lemma bG.od{J:Type*}{n:ℕ}(a:ay X J n)
  (h:bG a.aF):bG X:=by
 intro x
 have hx:x∈a.ek∪a.pN:=by rw[a.lY];trivial
 rcases hx with hx | hx
 ·let z:a.ek:=⟨x,hx⟩
  obtain⟨U,hu,vZ,hn⟩:=h (a.eH z)
  let V:=a.eH ⁻¹' U
  have hv:IsOpen V:=hu.preimage a.eH.continuous
  let r:C(V,U):=
   ⟨fun v=>⟨a.eH v.val,v.property⟩,
     (a.eH.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hh:(cq V).Homotopic (a.i2.comp ((cq U).comp r)):=
   (show(ContinuousMap.id a.ek).Homotopic (a.i2.comp a.eH)
     from⟨a.oa⟩).comp (.refl (cq V))
  obtain⟨b,hb⟩:=(hn.comp_left r).comp_right a.i2
  have zt:(cq V).Nullhomotopic:=⟨b,hh.trans hb⟩
  let f:=(cq a.ek).comp (cq V)
  have hf:IsOpenEmbedding f:=
   a.sX.isOpenEmbedding_subtypeVal.comp hv.isOpenEmbedding_subtypeVal
  obtain⟨ho,yD⟩:=rB hf (zt.comp_right (cq a.ek))
  exact⟨range f,ho,⟨⟨z,vZ⟩,rfl⟩,yD⟩
 ·obtain⟨⟨j,w⟩,hw⟩:=a.gs.surjective (⟨x,hx⟩:a.pN)
  let g:f9 n→X:=Subtype.val∘a.gs∘@Sigma.mk J (fun _=>f9 n) j
  have hg:IsOpenEmbedding g:=
   a.sY.isOpenEmbedding_subtypeVal.comp
    (a.gs.isOpenEmbedding.comp IsOpenEmbedding.sigmaMk)
  let f:C(f9 n,X):=⟨g,hg.continuous⟩
  have hf:IsOpenEmbedding f:=hg
  let:ContractibleSpace (ball (0:Fin n→ℝ) 1):=contractibleSpace_ball (by norm_num)
  let:=(i3 n).contractibleSpace
  obtain⟨ho,hh⟩:=rB hf ((id_nullhomotopic (f9 n)).comp_right f)
  exact⟨range f,ho,⟨w,congrArg Subtype.val hw⟩,hh⟩
lemma aY.eI(A:aY):LocallyPathConnectedSpace A.ag:=by
 let:=A.cN
 let(n:ℕ):LocallyPathConnectedSpace (aO n):=
  (convex_closedBall (0:Fin n→ℝ) 1).locallyPathConnectedSpace _
 exact(dW (X:=A.ag)).locallyPathConnectedSpace
lemma aY.jF(m:ℕ)(A:aY)
  (hd:∀k:ℕ,m<k→IsEmpty (RelCWComplex.cell A.ag k)):
  bG A.ag:=by
 induction m generalizing A with
 | zero=>
  let:=A.cN
  apply bG.od (bc 0 hd)
  intro x
  have he:x.val∈(CWComplex.skeletonLT (univ:Set A.ag) 0:Set A.ag):=x.property
  rw[CWComplex.skeletonLT_zero_eq_empty]at he
  exact False.elim he
 | succ m ih=>
  let:=A.cN
  apply bG.od (bc (m+1) hd)
  let S:=CWComplex.skeletonLT (univ:Set A.ag) (↑(m+1:ℕ))
  let B:=pl (E:=A.ag) A.pj S
  apply ih B
  intro k hk
  constructor
  intro i
  have hi:i.val∈(CWComplex.skeletonLT (univ:Set A.ag) (↑(m+1:ℕ))).I k:=i.property
  have yi:=(Set.ext_iff.mp (RelCWComplex.skeletonLT_I (univ:Set A.ag) (↑(m+1:ℕ)) k) i.val).mp hi
  have y3:(k:ℕ∞)<↑(m+1:ℕ):=yi
  exact(not_lt.mpr (show(↑(m+1:ℕ):ℕ∞)≤k by exact_mod_cast Nat.succ_le_of_lt hk)) y3
lemma aY.l1(A:aY):bG A.ag:=
 aY.jF 2 A A.pj
lemma aY.l2(A:aY):b8 A.ag:=by
 let:=A.eI
 exact A.l1.lX
lemma l3(A:aY)[ConnectedSpace A.ag]:h6 A:=by
 let:=A.eI
 exact hT A A.l2
end ab.Topology
end
section
open Set Topology Metric
open scoped unitInterval
namespace ab.cX
variable{W:Type*}[TopologicalSpace W]
lemma ct(C:Set W)[CWComplex C][CWComplex.Finite C]:IsCompact C:=by
 let:Finite (Σ n,RelCWComplex.cell C n):=CWComplex.finite_cells_of_finite
 have he:(⋃n,⋃i:RelCWComplex.cell C n,RelCWComplex.closedCell n i)=C:=
  CWComplex.union
 have hc:=isCompact_iUnion (f:=fun z:Σ n,RelCWComplex.cell C n=>
   RelCWComplex.closedCell z.1 z.2) (fun _=>RelCWComplex.isCompact_closedCell)
 rw[iUnion_sigma]at hc
 exact he▸hc
variable[T2Space W]
lemma pn(C:Set W)[CWComplex C][vW:CWComplex.Finite C]
  (D:CWComplex.Subcomplex C):
  ∃h:RelCWComplex C (D:Set W),@RelCWComplex.Finite W _ C _ h:=by
 let gS (n:ℕ):={i:RelCWComplex.cell C n//i∉D.I n}
 let jt (n:ℕ) (i:gS n):=RelCWComplex.map n i.val
 have pj:∀ᶠ n in Filter.atTop,IsEmpty (gS n):=by
  filter_upwards [vW.eventually_isEmpty_cell]with n hn
  exact⟨fun i=>hn.false i.val⟩
 have pM:∀n,Finite (gS n):=by
  intro n
  let:=vW.finite_cell n
  exact Finite.of_injective (fun i:gS n=>i.val) Subtype.val_injective
 have a2:∀n i,(jt n i).source=ball 0 1:=
  fun n i=>RelCWComplex.source_eq n i.val
 have sZ:∀n i,ContinuousOn (jt n i) (closedBall 0 1):=
  fun n i=>RelCWComplex.continuousOn n i.val
 have w8:∀n i,ContinuousOn (jt n i).symm (jt n i).target:=
  fun n i=>RelCWComplex.continuousOn_symm n i.val
 have yj:(univ:Set (Σ n,gS n)).PairwiseDisjoint
   (fun z=>jt z.1 z.2 '' ball 0 1):=by
  rintro⟨n,i⟩ _ ⟨m,j⟩ _ mN
  apply RelCWComplex.disjoint_openCell_of_ne (i:=i.val) (j:=j.val)
  intro he
  cases i with
  | mk x hx=>
   cases j with
   | mk y hy=>
    cases he
    exact mN rfl
 have db:∀n i,Disjoint (jt n i '' ball 0 1) (D:Set W):=
  fun _ i=>D.disjoint_openCell_subcomplex_of_not_mem i.property
 have rC:∀n i,MapsTo (jt n i) (sphere 0 1)
   ((D:Set W)∪⋃m,⋃(_:m<n),⋃j,jt m j '' closedBall 0 1):=by
  intro n i v hv
  obtain⟨_,hs⟩:=CWComplex.cellFrontier_subset_finite_closedCell n i.val
  have hh:=hs (show jt n i v∈RelCWComplex.cellFrontier n i.val from⟨v,hv,rfl⟩)
  simp only[mem_iUnion]at hh
  obtain⟨m,hm,j,_,hj⟩:=hh
  by_cases h:j∈D.I m
  ·exact .inl (D.closedCell_subset_of_mem h hj)
  ·exact .inr (mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨hm,mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩⟩⟩)
 have mO:(D:Set W)∪⋃n,⋃i,jt n i '' closedBall 0 1=C:=by
  apply Subset.antisymm
  ·apply union_subset D.subset_complex
   exact iUnion_subset fun n=>iUnion_subset fun i=>
    RelCWComplex.closedCell_subset_complex n i.val
  ·intro w hw
   have he:(⋃n,⋃i:RelCWComplex.cell C n,RelCWComplex.closedCell n i)=C:=
    CWComplex.union
   have uh:=he.symm▸hw
   obtain⟨n,hn⟩:=mem_iUnion.mp uh
   obtain⟨i,hi⟩:=mem_iUnion.mp hn
   by_cases h:i∈D.I n
   ·exact .inl (D.closedCell_subset_of_mem h hi)
   ·exact .inr (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩⟩)
 exact⟨RelCWComplex.mkFinite C _ gS jt pj pM a2 sZ w8 yj db rC D.closed mO,
  RelCWComplex.finite_mkFinite C _ gS jt pj pM a2 sZ w8 yj db rC D.closed mO⟩
lemma jR[CWComplex (univ:Set W)][CWComplex.Finite (univ:Set W)]
  (D:CWComplex.Subcomplex (univ:Set W)){Y:Type*}[TopologicalSpace Y]
  (f:C(W,Y))(h:C(I×D,Y))(zero:∀d,h (0,d)=f d.val):
  ∃H:C(I×W,Y),(∀w,H (0,w)=f w)∧∀t (d:D),H (t,d.val)=h (t,d):=by
 obtain⟨vM,vW⟩:=pn univ D
 let:CompactSpace W:=⟨ct univ⟩
 exact@k9 W Y _ _ _ _ (D:Set W) vM vW f h zero
end ab.cX
end
namespace ab.ba
open Finset
variable{D A V E J P:Type*}
lemma ko(b c:Bool):b=c∨(!b)=c:=by
 cases b<;>cases c<;>decide
def mP(M:ℕ)(a9:D→ℕ)(xI:ℕ→Finset (Finset D))
  (Adj:ℕ→D→D→Prop):Prop:=
 ∀d∈Icc 1 M,∀C∈xI d,∀i∈C,
  ((∃j∈C,a9 j<a9 i)∧(∃k∈C,a9 i<a9 k))→
  ((∃j,Adj d i j∧a9 j<a9 i)∧(∃k,Adj d i k∧a9 i<a9 k))
def eJ(a9:D→ℕ)(s:Finset D):Finset D:=
 s.filter fun i=>(∃j∈s,a9 j<a9 i)∧(∃k∈s,a9 i<a9 k)
@[simp] lemma fO {a9 : D → ℕ} {s : Finset D} {i : D} :
  i∈eJ a9 s↔i∈s∧(∃j∈s,a9 j<a9 i)∧(∃k∈s,a9 i<a9 k):=
 mem_filter
private lemma ju(a9:D→ℕ){s:Finset D}
  (s0:∃a∈s,∃b∈s,a9 a≠a9 b):
  (eJ a9 s).card+2≤ s.card∧
    (Function.Injective a9→(eJ a9 s).card+2=s.card):=by
 classical
 obtain⟨a,ha,b,hb,sJ⟩:=s0
 have hn:s.Nonempty:=⟨a,ha⟩
 obtain⟨x,hx,v7⟩:=s.exists_min_image a9 hn
 obtain⟨y,hy,v8⟩:=s.exists_max_image a9 hn
 have nV:y≠x:=by
  intro h
  subst y
  exact sJ (le_antisymm ((v8 _ ha).trans (v7 _ hb)) ((v8 _ hb).trans (v7 _ ha)))
 have rD:((s.erase x).erase y).card+2=s.card:=by
  have:=card_erase_add_one hx
  have:=card_erase_add_one (mem_erase.mpr ⟨nV,hy⟩)
  omega
 have sub:eJ a9 s⊆(s.erase x).erase y:=by
  intro i hi
  obtain⟨hi,⟨j,hj,hl⟩,⟨k,hk,hr⟩⟩:=fO.mp hi
  simp only[mem_erase]
  exact⟨fun h=>(h▸hr:a9 y<a9 k).not_ge (v8 _ hk),
   fun h=>(h▸hl:a9 j<a9 x).not_ge (v7 _ hj),hi⟩
 refine⟨(Nat.add_le_add_right (card_le_card sub) 2).trans_eq rD,fun inj=> ?_⟩
 have w8:(s.erase x).erase y⊆eJ a9 s:=by
  intro i hi
  simp only[mem_erase]at hi
  obtain⟨zu,zv,hi⟩:=hi
  exact fO.mpr ⟨hi,⟨x,hx,lt_of_le_of_ne (v7 i hi) (fun h=>zv (inj h.symm))⟩,
   ⟨y,hy,lt_of_le_of_ne (v8 i hi) (fun h=>zu (inj h))⟩⟩
 rwa[Subset.antisymm sub w8]
lemma rE(a9:D→ℕ)(inj:Function.Injective a9)
  (s:Finset D)(hs:2≤ s.card):(eJ a9 s).card+2=s.card:=by
 obtain⟨a,ha,b,hb,sJ⟩:=one_lt_card.mp hs
 exact(ju a9 ⟨a,ha,b,hb,fun h=>sJ (inj h)⟩).2 inj
lemma kQ{X Y:Type*}[Fintype Y][DecidableEq Y]
  (s:Finset X)(f:X→Finset Y):
  ∑x∈s,(f x).card=∑y:Y,(s.filter fun x=>y∈f x).card:=by
 simp_rw[card_filter]
 rw[sum_comm (s:=(univ:Finset Y))]
 simp[sum_ite_mem]
def lq[Fintype J](k:J→ℕ)(d:ℕ):Finset J:=
 univ.filter fun j=>d≤k j
lemma mQ[Fintype J](M:ℕ)(k:J→ℕ)(hM:∀j,k j≤M):
  ∑d∈Icc 1 M,(lq k d).card=∑j,k j:=by
 classical
 rw[kQ]
 apply sum_congr rfl
 intro j _
 have h:((Icc 1 M).filter fun d=>j∈lq k d)=Icc 1 (k j):=by
  ext d
  simp only[mem_filter,mem_Icc,lq,mem_univ,true_and]
  have:=hM j
  omega
 rw[h,Nat.card_Icc]
 omega
structure aT (D A V E J P:Type*)where
 ao:D≃A×Bool
 aI:E×Bool→V
 aD:E×Bool→D
 k:J→ℕ
 eR:A→Finset P
 aw:P→J
 dd:D→P→D
 jS:D→P→Finset (E×Bool)
namespace aT
variable(X:aT D A V E J P)
def ai(i:D):A:=(X.ao i).1
def dG(i:D):D:=X.ao.symm (X.ai i, !(X.ao i).2)
def af(a:A)(d:ℕ):Finset P:=
 (X.eR a).filter fun p=>d≤X.k (X.aw p)
def Adj(d:ℕ)(i j:D):Prop:=
 ∃p∈X.af (X.ai i) d,X.dd i p=j
lemma i4{d d':ℕ}(h:d'≤d){i j:D}(sH:X.Adj d i j):
  X.Adj d' i j:=by
 obtain⟨p,hp,he⟩:=sH
 obtain⟨ho,hk⟩:=mem_filter.mp hp
 exact⟨p,mem_filter.mpr ⟨ho,h.trans hk⟩,he⟩
def lr(e:E):Prop:=
 ∃i,∃p∈X.eR (X.ai i),∃b,(e,b)∈X.jS i p
open scoped Classical in
noncomputable def cV[Fintype E]:Finset E:=
 univ.filter X.lr
@[simp] lemma el[Fintype E]{e:E}:e∈X.cV↔X.lr e:=by
 classical
 exact mem_filter.trans (and_iff_right (mem_univ _))
noncomputable def cD[Fintype E][DecidableEq V]:Finset V:=
 (X.cV×ˢ (univ:Finset Bool)).image X.aI
structure l4:Prop where
 kp:∀i,∀p∈X.eR (X.ai i),X.dd i p≠i
 s3:∀e:E×Bool,X.lr e.1→∃i,∃p∈X.eR (X.ai i),e∈X.jS i p
 l5:∀i,∀p∈X.eR (X.ai i),∀e∈X.jS i p,
  X.aD e=i∧∃f:E×Bool,X.lr f.1∧X.aI f=X.aI e∧X.aD f=X.dd i p
section eK
def i5:Prop:=
 ∀(F:Finset J) (L:Finset A),F.Nonempty→
  (∀j∈F,∀a,∀p∈X.eR a,X.aw p=j→a∈L)→F.card≠L.card
structure bU where
 au:P→D
 next:P→P
 bS:∀a p,p∈X.eR a↔X.ai (au p)=a
 bq:∀j,∃p,X.aw p=j
 c9:∀p,X.aw (next p)=X.aw p
 gr:∀p q,X.aw p=X.aw q→∃n:ℕ,next^[n] p=q
 s4:∀p,X.dd (X.dG (au p)) p=au (next p)
structure eK(d:ℕ)(cs:Finset (Finset D)):Prop where
 bq:∀C∈cs,C.Nonempty
 en:(↑cs:Set (Finset D)).PairwiseDisjoint id
 bk:∀i j,X.Adj d i j→∃C∈cs,i∈C
 oe:∀C∈cs,∀i∈C,X.dG i∈C
 closed:∀C∈cs,∀i∈C,∀j,X.Adj d i j→j∈C
@[simp] lemma eL(i:D):X.ai (X.dG i)=X.ai i:=by
 simp[ai,dG]
variable[DecidableEq A]
lemma og{C:Finset D}(h:∀i∈C,X.dG i∈C):
  C.card=2*(C.image X.ai).card:=by
 have he:C.image X.ao=C.image X.ai×ˢ (univ:Finset Bool):=by
  ext z
  constructor
  ·intro hz
   obtain⟨i,hi,rfl⟩:=mem_image.mp hz
   exact mem_product.mpr ⟨mem_image.mpr ⟨i,hi,rfl⟩,mem_univ _⟩
  ·obtain⟨a,b⟩:=z
   intro hz
   obtain⟨i,hi,rfl⟩:=mem_image.mp (mem_product.mp hz).1
   rcases ko (X.ao i).2 b with hb|hb
   ·exact mem_image.mpr ⟨i,hi,Prod.ext rfl hb⟩
   ·refine mem_image.mpr ⟨X.dG i,h _ hi, ?_⟩
    rw[dG,Equiv.apply_symm_apply,hb]
 have:=congrArg Finset.card he
 rw[card_image_of_injective C X.ao.injective,card_product,card_univ,
  Fintype.card_bool,Nat.mul_comm]at this
 exact this
variable[Fintype J]
lemma oh (W : X.bU) {d : ℕ} {cs : Finset (Finset D)}
  (H:X.eK d cs)(j:J)(hj:j∈lq X.k d):
  ∃C∈cs,∀a,∀p∈X.eR a,X.aw p=j→a∈C.image X.ai:=by
 obtain⟨b,hb⟩:=W.bq j
 have hk:=(mem_filter.mp hj).2
 have zw:X.Adj d (W.au b) (X.dd (W.au b) b):=
  ⟨b,mem_filter.mpr ⟨(W.bS _ _).mpr rfl,hb.symm▸hk⟩,rfl⟩
 obtain⟨C,hC,zx⟩:=H.bk _ _ zw
 refine⟨C,hC,?_⟩
 intro a p hp zy
 obtain⟨n,hn⟩:=W.gr b p (hb.trans zy.symm)
 have hr:∀m:ℕ,X.aw (W.next^[m] b)=j∧W.au (W.next^[m] b)∈C:=by
  intro m
  induction m with
  | zero=>exact⟨hb,zx⟩
  | succ m ih=>
   rw[Function.iterate_succ_apply']
   refine⟨(W.c9 _).trans ih.1,H.closed _ hC _ (H.oe _ hC _ ih.2) _
    ⟨W.next^[m] b,mem_filter.mpr ⟨(W.bS _ _).mpr (X.eL _).symm,
          ih.1.symm▸hk⟩,W.s4 _⟩⟩
 exact mem_image.mpr ⟨W.au p,hn▸(hr n).2,(W.bS _ _).mp hp⟩
open scoped Classical in
noncomputable def kq(d:ℕ)(C:Finset D):Finset J:=
 (lq X.k d).filter fun j=>
   ∀a,∀p∈X.eR a,X.aw p=j→a∈C.image X.ai
lemma po(nb:X.i5)(d:ℕ){C:Finset D}(hn:C.Nonempty):
  (X.kq d C).card+1≤(C.image X.ai).card:=by
 classical
 by_contra! h
 obtain⟨F,hF,he⟩:=Finset.exists_subset_card_eq
  (show(C.image X.ai).card≤(X.kq d C).card by omega)
 have hf:F.Nonempty:=card_pos.mp (he.symm▸card_pos.mpr (hn.image X.ai))
 exact nb F (C.image X.ai) hf (fun j hj=>(mem_filter.mp (hF hj)).2) he
lemma rF(W:X.bU){d:ℕ}{cs:Finset (Finset D)}
  (H:X.eK d cs):
  (lq X.k d).card≤∑C∈cs,(X.kq d C).card:=by
 classical
 apply le_trans _ (card_biUnion_le (s:=cs) (t:=X.kq d))
 apply card_le_card
 intro j hj
 obtain⟨C,hC,h⟩:=X.oh W H j hj
 exact mem_biUnion.mpr ⟨C,hC,mem_filter.mpr ⟨hj,h⟩⟩
variable[DecidableEq D]
lemma oi(W:X.bU)(nb:X.i5)
  (a9:D→ℕ)(inj:Function.Injective a9)
  {d:ℕ}{cs:Finset (Finset D)}(H:X.eK d cs):
  2*(lq X.k d).card≤(cs.biUnion (eJ a9)).card:=by
 have gd:(↑cs:Set (Finset D)).PairwiseDisjoint (eJ a9):=by
  intro C hC B hB mN
  exact disjoint_left.mpr fun _ hi hj=>
   disjoint_left.mp (H.en hC hB mN) (fO.mp hi).1 (fO.mp hj).1
 rw[card_biUnion gd]
 refine le_trans (Nat.mul_le_mul_left 2 (X.rF W H)) ?_
 rw[mul_sum]
 apply sum_le_sum
 intro C hC
 have hc:=X.og (H.oe C hC)
 have gap:=X.po nb d (H.bq _ hC)
 have:=rE a9 inj C (by omega)
 omega
end eK
section uk
def l6[Fintype A](d:ℕ):ℕ:=∑a,(X.af a d).card
variable[DecidableEq P]
variable[Fintype E][DecidableEq D][DecidableEq E]
def jv(i:D)(S:Finset P):Finset (E×Bool):=
 univ.filter fun e=>X.aD e=i∧(∃p∈S,e∈X.jS i p)∧
  ∃p∈X.eR (X.ai i)\S,e∈X.jS i p
def ds (M:ℕ):Prop:=
 ∀i S,S⊆X.eR (X.ai i)→S.Nonempty→(X.eR (X.ai i)\S).Nonempty→
  (X.jv i S).card≤M→
  ∀d∈Icc 1 M,(X.jv i S).card<d→
   (X.af (X.ai i) d∩S).Nonempty→
   (X.af (X.ai i) d\S).Nonempty→False
def eQ(a9:D→ℕ)(i:D):Finset P:=
 (X.eR (X.ai i)).filter fun p=>a9 (X.dd i p)<a9 i
def fh(a9:D→ℕ):Finset (E×Bool):=
 univ.filter fun e=>e∈X.jv (X.aD e) (X.eQ a9 (X.aD e))
lemma l7(a9:D→ℕ)(i:D):
  (X.fh a9).filter (fun e=>X.aD e=i)=X.jv i (X.eQ a9 i):=by
 ext e
 rw[mem_filter,fh,mem_filter,and_iff_right (mem_univ _)]
 by_cases h:X.aD e=i
 ·rw[h,and_iff_left rfl]
 ·simp[jv,h]
lemma rG(T:X.l4)(a9:D→ℕ)(inj:Function.Injective a9)
  {e:E×Bool}(he:e∈X.fh a9):
  X.lr e.1∧
  (∃f:E×Bool,X.lr f.1∧X.aI f=X.aI e∧a9 (X.aD f)<a9 (X.aD e))∧
  (∃g:E×Bool,X.lr g.1∧X.aI g=X.aI e∧a9 (X.aD e)<a9 (X.aD g)):=by
 obtain⟨_,⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩:=(mem_filter.mp (mem_filter.mp he).2).2
 obtain⟨hp,lt⟩:=mem_filter.mp hp
 obtain⟨hq,mF⟩:=mem_sdiff.mp hq
 obtain⟨_,f,hf,vf,lf⟩:=T.l5 _ _ hp e ep
 obtain⟨_,g,hg,vg,lg⟩:=T.l5 _ _ hq e eq
 have le:a9 (X.aD e)≤a9 (X.dd (X.aD e) q):=
  le_of_not_gt fun h=>mF (mem_filter.mpr ⟨hq,h⟩)
 have gt:=lt_of_le_of_ne le (fun h=>T.kp _ _ hq (inj h.symm))
 exact⟨⟨_,p,hp,e.2,ep⟩,⟨f,hf,vf,by rwa[lf]⟩,⟨g,hg,vg,by rwa[lg]⟩⟩
variable[DecidableEq V]
private lemma qx(T:X.l4)(a9:D→ℕ)(inj:Function.Injective a9)
  (v:V)(hv:v∈X.cD):
  ((X.fh a9).filter fun e => X.aI e = v).card + 2 ≤
    ((X.cV×ˢ (univ:Finset Bool)).filter fun e=>X.aI e=v).card:=by
 let S:=(X.cV×ˢ (univ:Finset Bool)).filter fun e=>X.aI e=v
 have gL (e:E×Bool):e∈S↔X.lr e.1∧X.aI e=v:=by simp[S]
 obtain⟨e,he,hv⟩:=mem_image.mp hv
 let r (a:E×Bool):=a9 (X.aD a)
 have s0:∃a∈S,∃b∈S,r a≠r b:=by
  have y4:e∈S:=mem_filter.mpr ⟨he,hv⟩
  obtain⟨i,p,hp,zz⟩:=T.s3 e ((gL e).mp y4).1
  obtain⟨hi,f,hf,vf,lf⟩:=T.l5 i p hp e zz
  exact⟨f,(gL f).mpr ⟨hf,vf.trans hv⟩,e,y4,
   fun h=>T.kp _ _ hp (lf.symm.trans ((inj h).trans hi))⟩
 refine le_trans (Nat.add_le_add_right (card_le_card ?_) 2) (ju r s0).1
 intro a ha
 obtain⟨ha,va⟩:=mem_filter.mp ha
 obtain⟨ua,⟨f,hf,vf,lt⟩,⟨g,hg,vg,gt⟩⟩:=X.rG T a9 inj ha
 exact fO.mpr ⟨(gL a).mpr ⟨ua,va⟩,
  ⟨f,(gL f).mpr ⟨hf,vf.trans va⟩,lt⟩,⟨g,(gL g).mpr ⟨hg,vg.trans va⟩,gt⟩⟩
lemma qy(T:X.l4)(a9:D→ℕ)(inj:Function.Injective a9):
  (X.fh a9).card+2*X.cD.card≤2*X.cV.card:=by
 have h:=sum_le_sum (X.qx T a9 inj)
 have lu:(↑(X.fh a9):Set (E×Bool)).MapsTo X.aI X.cD:=by
  intro e he
  exact mem_image.mpr ⟨e,mem_product.mpr
   ⟨X.el.mpr (X.rG T a9 inj he).1,mem_univ _⟩,rfl⟩
 have gT:(X.cV×ˢ (univ:Finset Bool)).card=
   ∑v∈X.cD,((X.cV×ˢ (univ:Finset Bool)).filter
    fun e=>X.aI e=v).card:=
  card_eq_sum_card_image X.aI _
 rw[sum_add_distrib,←card_eq_sum_card_fiberwise lu,
  sum_const_nat (f:=fun _=>2) (m:=2) (fun _ _=>rfl),
  ←gT,
  card_product,card_univ,Fintype.card_bool]at h
 omega
omit [DecidableEq V]in
lemma lv{M:ℕ}(fi:X.ds M)
  (a9:D→ℕ)(i:D){d:ℕ}(hd:d∈Icc 1 M)
  (qA:∃j,X.Adj d i j∧a9 j<a9 i)
  (xJ:∃k,X.Adj d i k∧a9 i<a9 k):
  d≤(X.jv i (X.eQ a9 i)).card:=by
 by_contra! hq
 obtain⟨j,⟨p,hp,rfl⟩,hl⟩:=qA
 obtain⟨k,⟨r,hr,rfl⟩,ht⟩:=xJ
 have y5:p∈X.eQ a9 i:=mem_filter.mpr ⟨(mem_filter.mp hp).1,hl⟩
 have y6:r∉X.eQ a9 i:=fun h=>ht.not_ge (mem_filter.mp h).2.le
 exact fi i (X.eQ a9 i) (filter_subset _ _) ⟨p,y5⟩
  ⟨r,mem_sdiff.mpr ⟨(mem_filter.mp hr).1,y6⟩⟩ (hq.le.trans (mem_Icc.mp hd).2)
  d hd hq ⟨p,mem_inter.mpr ⟨hp,y5⟩⟩ ⟨r,mem_sdiff.mpr ⟨hr,y6⟩⟩
end uk
section xK
variable[DecidableEq D]
def l8(a9:D→ℕ)(cs:ℕ→Finset (Finset D))(d:ℕ):Finset D:=
 (cs d).biUnion (eJ a9)
variable[Fintype D][DecidableEq A][Fintype J][DecidableEq P][Fintype E][DecidableEq E]
structure gF(M:ℕ)(cs:ℕ→Finset (Finset D)):Prop where
 u2:X.l4
 v9:∀j,X.k j≤M
 s5:X.i5
 s6:∀d∈Icc 1 M,X.eK d (cs d)
 fi:X.ds M
variable{M:ℕ}{cs:ℕ→Finset (Finset D)}
omit [DecidableEq A] [Fintype J]in
lemma nI(H:X.gF M cs)
  (a9:D→ℕ)(xL:mP M a9 cs X.Adj):
  (∑d∈Icc 1 M,(l8 a9 cs d).card)≤(X.fh a9).card:=by
 rw[kQ,card_eq_sum_card_fiberwise (f:=X.aD) (t:=univ) (fun _ _=>mem_univ _)]
 apply sum_le_sum
 intro i _
 rw[X.l7]
 have sub:((Icc 1 M).filter fun d=>i∈l8 a9 cs d)⊆
   Icc 1 (X.jv i (X.eQ a9 i)).card:=by
  intro d hd
  obtain⟨yE,hi⟩:=mem_filter.mp hd
  obtain⟨C,hC,hm⟩:=mem_biUnion.mp hi
  obtain⟨zA,hb⟩:=fO.mp hm
  obtain⟨hl,hr⟩:=xL d yE C hC i zA hb
  exact mem_Icc.mpr ⟨(mem_Icc.mp yE).1,
   X.lv H.fi a9 i yE hl hr⟩
 have:=card_le_card sub
 rw[Nat.card_Icc]at this
 omega
variable[DecidableEq V]
lemma mR(W:X.bU)(H:X.gF M cs)
  (a9:D→ℕ)(inj:Function.Injective a9)(xL:mP M a9 cs X.Adj):
  2*(∑j,X.k j)+2*X.cD.card≤2*X.cV.card:=by
 have aF:2*(∑j,X.k j)≤(X.fh a9).card:=by
  rw[←mQ M X.k H.v9,mul_sum]
  apply le_trans _ (X.nI H a9 xL)
  exact sum_le_sum fun d hd=>
   X.oi W H.s5 a9 inj (H.s6 d hd)
 exact(Nat.add_le_add_right aF _).trans (X.qy H.u2 a9 inj)
lemma l9(W:X.bU)(H:X.gF M cs)
  (order:∃a9,Function.Injective a9∧mP M a9 cs X.Adj)
  (wR:X.cV.card<X.cD.card+(∑j,X.k j)):False:=by
 obtain⟨a9,inj,xL⟩:=order
 have:=X.mR W H a9 inj xL
 omega
end xK
end aT
end ab.ba
namespace ab.ba.aT
open Finset ab.nU
variable{D A V E J P:Type*}(X:aT D A V E J P)
variable[DecidableEq D]
structure dZ(d:ℕ)(cs:Finset (Finset D)):Prop where
 bq:∀C∈cs,C.Nonempty
 en:(↑cs:Set (Finset D)).PairwiseDisjoint id
 bk:∀i j,X.Adj d i j→∃C∈cs,i∈C
 s3:∀C∈cs,∀i∈C,∃j,X.Adj d i j
 closed:∀C∈cs,∀i∈C,∀j,X.Adj d i j→j∈C
 symm:∀i j,X.Adj d i j→X.Adj d j i
 dK:∀C∈cs,cJ (X.Adj d) C
def fP(S:Finset D)(d:ℕ):ℕ:=
 ∑i∈S,((X.af (X.ai i) d).filter fun p=>X.dd i p∉S).card
lemma gU{S:Finset D}{i:D}{d t:ℕ}
  (hi:i∈S)(ht:d≤t)
  (m8:∀x∈S,x≠i→∀y,X.Adj d x y→y∈S):
  X.fP S t=
  ((X.af (X.ai i) t).filter fun p=>X.dd i p∉S).card:=by
 apply sum_eq_single_of_mem i hi
 intro x hx xM
 apply card_eq_zero.mpr
 apply eq_empty_of_forall_notMem
 intro p hp
 obtain⟨yh,hn⟩:=mem_filter.mp hp
 exact hn (m8 _ hx xM _ (X.i4 ht ⟨p,yh,rfl⟩))
def bT (M:ℕ):Prop:=
 ∀(i:D) (S:Finset D),i∈S→X.dG i∉S→
  ∀d∈Icc 1 M,(∀x∈S,x≠i→∀y,X.Adj d x y→y∈S)→
     (∃j∈S,X.Adj d i j)→False
variable{M d:ℕ}{cs:ℕ→Finset (Finset D)}
lemma kH(fi:X.bT M)
  (hd:d∈Icc 1 M){jT:Finset (Finset D)}(H:X.dZ d jT):
  X.eK d jT where
 bq:=H.bq
 en:=H.en
 bk:=H.bk
 closed:=H.closed
 oe:=by
  intro C hC i hi
  by_contra hn
  obtain⟨j,hj⟩:=H.s3 C hC i hi
  exact fi i C hi hn d hd (fun x hx _=>H.closed C hC x hx)
   ⟨j,H.closed _ hC _ hi _ hj,hj⟩
lemma w9(fi:X.bT M)
  (hd:d∈Icc 1 M){jT:Finset (Finset D)}(H:X.dZ d jT)
  (C:Finset D)(hC:C∈jT)(i:D):
  cJ (X.Adj d) (C.erase i):=by
 by_cases hi:i∈C
 case neg=>rw[erase_eq_of_notMem hi];exact H.dK _ hC
 by_contra wY
 obtain⟨W,hw,ne,uT,closed⟩:=kM H.symm wY (X.dG i)
 have yF:i∉W:=fun uh=>(mem_erase.mp (hw uh)).1 rfl
 have xb:X.dG i∉insert i W:=by
  intro h
  rcases mem_insert.mp h with he|he
  ·have wS:=congrArg (fun x=>(X.ao x).2) he
   simp only[dG,Equiv.apply_symm_apply]at wS
   cases h:(X.ao i).2<;>simp[h]at wS
  ·exact uT he
 apply fi i (insert i W) (mem_insert_self _ _) xb d hd
 ·intro x hx xM y nV
  have y7:=(mem_insert.mp hx).resolve_left xM
  by_cases h:y=i
  ·exact mem_insert.mpr (.inl h)
  ·have hy:=H.closed C hC x (mem_erase.mp (hw y7)).2 y nV
   exact mem_insert.mpr (.inr (closed x y7 y (mem_erase.mpr ⟨h,hy⟩) nV))
 ·by_contra hn
  apply yF
  apply H.dK C hC W (fun x hx=>(mem_erase.mp (hw hx)).2) ne _ hi
  intro x hx y hy nV
  by_cases h:y=i
  ·subst y
   exact False.elim (hn ⟨x,mem_insert.mpr (.inr hx),H.symm _ _ nV⟩)
  ·exact closed x hx y (mem_erase.mpr ⟨h,hy⟩) nV
lemma s7(fi:X.bT M)
  (H:∀d∈Icc 1 M,X.dZ d (cs d)):
  ab.nU.e4 M cs X.Adj where
 symm:=fun d hd=>(H d hd).symm
 unique:=by
  intro d hd C hC B hB x hx xN
  by_contra mN
  exact disjoint_left.mp ((H d hd).en hC hB mN) hx xN
 dK:=fun d hd=>(H d hd).dK
 rb:=fun d hd=>X.w9 fi hd (H d hd)
 qk := by
  intro d hd e he yk C hC
  obtain⟨x,hx⟩:=(H e he).bq _ hC
  obtain⟨y,nV⟩:=(H e he).s3 C hC x hx
  obtain⟨B,hB,zB⟩:=(H d hd).bk _ _ (X.i4 yk nV)
  refine⟨B,hB,?_⟩
  have cq:C⊆C∩B:=by
   apply(H e he).dK C hC (C∩B) inter_subset_left
       ⟨x,mem_inter.mpr ⟨hx,zB⟩⟩
   intro i hi j hj sH
   exact mem_inter.mpr ⟨hj,(H d hd).closed _ hB _ (mem_inter.mp hi).2 _
       (X.i4 yk sH)⟩
  exact Subset.trans cq inter_subset_right
 mono:=fun _ _ _ _ yk _ _=>X.i4 yk
end ab.ba.aT
namespace ab.ba.aT
open Finset ab.nU
variable{D A V E J P:Type*}(X:aT D A V E J P)
lemma dt{i j:D}(he:X.ai i=X.ai j):
  i=j∨i=X.dG j:=by
 rcases ko (X.ao j).2 (X.ao i).2 with h|h
 ·exact .inl (X.ao.injective (Prod.ext he h.symm))
 ·right
  apply X.ao.injective
  rw[dG,Equiv.apply_symm_apply]
  exact Prod.ext he h.symm
lemma jU(W:X.bU)(p:P):∃q,W.next q=p:=by
 obtain⟨n,hn⟩:=W.gr (W.next p) p (W.c9 p)
 refine⟨W.next^[n] p, ?_⟩
 rw[←Function.iterate_succ_apply' W.next n p,Function.iterate_succ_apply,hn]
lemma kR(W:X.bU)
  (gG:∀p,X.dd (W.au (W.next p)) (W.next p)=X.dG (W.au p))
  (d:ℕ){i j:D}(h:X.Adj d i j):X.Adj d j i:=by
 obtain⟨p,hp,rfl⟩:=h
 obtain⟨ho,hk⟩:=mem_filter.mp hp
 rcases X.dt ((W.bS _ _).mp ho).symm with h|h
 ·subst i
  obtain⟨q,rfl⟩:=X.jU W p
  rw[gG q]
  rw[W.c9]at hk
  exact⟨q,mem_filter.mpr ⟨(W.bS _ _).mpr (X.eL _).symm,hk⟩,W.s4 _⟩
 ·subst i
  rw[W.s4]
  exact⟨W.next p,mem_filter.mpr ⟨(W.bS _ _).mpr rfl,by rw[W.c9];exact hk⟩,gG p⟩
def mS(W:X.bU)
  (gG:∀p,X.dd (W.au (W.next p)) (W.next p)=X.dG (W.au p))
  (T:X.l4)(d:ℕ):SimpleGraph D where
 Adj:=X.Adj d
 symm:=⟨fun _ _ h=>X.kR W gG d h⟩
 loopless:=by
  constructor
  intro i h
  obtain⟨p,hp,he⟩:=h
  exact T.kp _ _ (mem_filter.mp hp).1 he
variable[Fintype D]
section
open scoped Classical
def block(G:SimpleGraph D)(x:D):Finset D:=
 univ.filter fun y=>G.connectedComponentMk y=G.connectedComponentMk x
lemma dv{G:SimpleGraph D}{x y:D}:
  y∈block G x↔G.connectedComponentMk y=G.connectedComponentMk x:=by
 simp[block]
lemma mc{G:SimpleGraph D}{x i j:D}(hi:i∈block G x)(h:G.Adj i j):
  j∈block G x:=
 dv.mpr ((SimpleGraph.ConnectedComponent.eq.mpr h.reachable.symm).trans
  (dv.mp hi))
lemma s8{G:SimpleGraph D}{x i:D}(hx:∃y,G.Adj x y)
  (hi:i∈block G x):∃j,G.Adj i j:=by
 have hr:=SimpleGraph.ConnectedComponent.eq.mp (dv.mp hi).symm
 have hg:=(SimpleGraph.reachable_iff_reflTransGen _ _).mp hr
 clear hi hr
 induction hg with
 | refl=>exact hx
 | tail _ h _=>exact⟨_,h.symm⟩
lemma nJ(G:SimpleGraph D)(x:D):cJ G.Adj (block G x):=by
 intro S hs ne closed y hy
 obtain⟨i,hi⟩:=ne
 have hr:=SimpleGraph.ConnectedComponent.eq.mp
  ((dv.mp (hs hi)).trans (dv.mp hy).symm)
 have hg:=(SimpleGraph.reachable_iff_reflTransGen _ _).mp hr
 clear hy hr
 induction hg with
 | refl=>exact hi
 | tail _ h ih=>exact closed _ ih _ (mc (hs ih) h) h
variable[DecidableEq D]
def jT (G:SimpleGraph D):Finset (Finset D):=
 (univ.filter fun x=>∃y,G.Adj x y).image (block G)
lemma nK(W:X.bU)
  (gG:∀p,X.dd (W.au (W.next p)) (W.next p)=X.dG (W.au p))
  (T:X.l4)(d:ℕ):
  X.dZ d (jT (X.mS W gG T d)):=by
 let G:=X.mS W gG T d
 refine⟨?_,?_,?_,?_,?_,?_,?_⟩
 ·intro C hC
  obtain⟨x,_,rfl⟩:=mem_image.mp hC
  exact⟨x,dv.mpr rfl⟩
 ·intro C hC B hB mN
  obtain⟨x,_,rfl⟩:=mem_image.mp hC
  obtain⟨y,_,rfl⟩:=mem_image.mp hB
  apply disjoint_left.mpr
  intro i hi hj
  have he:=(dv.mp hi).symm.trans (dv.mp hj)
  apply mN
  ext z
  rw[dv,dv,he]
 ·intro i j h
  exact⟨block G i,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,⟨j,h⟩⟩,rfl⟩,
   dv.mpr rfl⟩
 ·intro C hC i hi
  obtain⟨x,hx,rfl⟩:=mem_image.mp hC
  exact s8 (mem_filter.mp hx).2 hi
 ·intro C hC i hi j sH
  obtain⟨x,_,rfl⟩:=mem_image.mp hC
  exact mc hi sH
 ·exact fun _ _ h=>X.kR W gG d h
 ·intro C hC
  obtain⟨x,_,rfl⟩:=mem_image.mp hC
  exact nJ G x
variable[DecidableEq A][Fintype J][DecidableEq P][Fintype E][DecidableEq E][DecidableEq V]
lemma i6(W:X.bU)
  (gG:∀p,X.dd (W.au (W.next p)) (W.next p)=X.dG (W.au p))
  (T:X.l4){M:ℕ}(bound:∀j,X.k j≤M)
  (nb:X.i5)(uW:X.bT M)(split:X.ds M)
  (wR:X.cV.card<X.cD.card+(∑j,X.k j)):False:=by
 let cs:=fun d=>jT (X.mS W gG T d)
 have H:∀d∈Icc 1 M,X.dZ d (cs d):=
  fun d _=>X.nK W gG T d
 have pq:X.gF M cs:=⟨T,bound,nb,
  fun d hd=>X.kH uW hd (H d hd),split⟩
 exact X.l9 W pq (qo (X.s7 uW H)) wR
end
end ab.ba.aT
namespace ab.cr
open Multiplicative
section
variable{X I O A G H:Type*}[Group G][Group H]
def b2(R:Type*)[Ring R]:FreeGroup X→*Multiplicative (X→₀ R):=
 FreeGroup.lift fun x=>ofAdd (Finsupp.single x 1)
@[simp] lemma gV (R : Type*) [Ring R] (x : X) :
  b2 R (FreeGroup.of x)=ofAdd (Finsupp.single x 1):=FreeGroup.lift_apply_of
variable{n:ℕ}
def cA(r:A→FreeGroup O)(w:I→FreeGroup (O⊕X)):
  A⊕I→FreeGroup (O⊕X):=
 Sum.elim (fun a=>FreeGroup.map Sum.inl (r a)) w
abbrev vN (r:A→FreeGroup O):=PresentedGroup (Set.range r)
def boundary(R:Type*)[CommRing R](r:A→FreeGroup O):
  (A→₀ R)→ₗ[R] (O→₀ R):=
 Finsupp.linearCombination R fun a=>(b2 R (r a)).toAdd
lemma kr(R:Type*)[CommRing R](f:O→X)(u:FreeGroup O):
  (b2 R (FreeGroup.map f u)).toAdd=
    Finsupp.lmapDomain R R f (b2 R u).toAdd:=by
 have hc:(b2 R).comp (FreeGroup.map f)=
   (AddMonoidHom.toMultiplicative (Finsupp.lmapDomain R R f).toAddMonoidHom).comp
     (b2 R):=by
  refine FreeGroup.ext_hom _ _ fun o=> ?_
  rw[MonoidHom.comp_apply,MonoidHom.comp_apply,FreeGroup.map.of,gV,gV]
  change ofAdd _=ofAdd (Finsupp.lmapDomain R R f (Finsupp.single o 1))
  rw[Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
 exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hc u)
lemma i7(R:Type*)[CommRing R](r:A→FreeGroup O)
  (w:I→FreeGroup (O⊕X))
  (h:Function.Injective (boundary R (cA r w))):
  Function.Injective (boundary R r):=by
 change LinearIndependent R (fun t=>(b2 R (cA r w t)).toAdd)at h
 change LinearIndependent R (fun a=>(b2 R (r a)).toAdd)
 apply LinearIndependent.of_comp (Finsupp.lmapDomain R R (Sum.inl:O→O⊕X))
 have hs:=h.comp (Sum.inl:A→A⊕I) Sum.inl_injective
 simpa only[Function.comp_def,cA,Sum.elim_inl,kr]using hs
lemma fQ(R:Type*)[CommRing R](r:A→FreeGroup O)
  (h:Subsingleton (vN r)):Function.Surjective (boundary R r):=by
 let S:=(boundary R r).range
 let T:=AddSubgroup.toSubgroup S.toAddSubgroup
 have yG:Subgroup.normalClosure (Set.range r)≤T.comap (b2 R):=by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨a,rfl⟩
  change(b2 R (r a)).toAdd∈(boundary R r).range
  exact⟨Finsupp.single a 1,by simp[boundary]⟩
 have hs (o:O):Finsupp.single o 1∈S:=by
  have hu:FreeGroup.of o∈Subgroup.normalClosure (Set.range r):=
   PresentedGroup.mk_eq_one_iff.mp (h.elim _ _)
  have hv:=yG hu
  change(b2 R (FreeGroup.of o)).toAdd∈S at hv
  simpa using hv
 intro x
 change x∈S
 induction x using Finsupp.induction_linear with
 | zero=>exact S.zero_mem
 | add y z hy hz=>exact S.add_mem hy hz
 | single o c=>simpa[Finsupp.smul_single]using S.smul_mem c (hs o)
end
end ab.cr
namespace aa
open ab.ba ab.cr
section
lemma gH{J B:Type}{r:J→FreeGroup B}
  (inj:Function.Injective (boundary ℚ r))(j:J):r j≠1:=by
 classical
 intro he
 have hz:(Finsupp.single j (1:ℚ))=0:=by
  apply inj
  simp[boundary,he]
 have:=DFunLike.congr_fun hz j
 simp at this
def bd{F L:Type}(r:F→FreeGroup L):Prop:=
 ∃(I U:Type u) (w:I→FreeGroup (L⊕U)),
  Function.Injective (boundary ℤ (cA r w))∧Subsingleton (vN (cA r w))
section wa
variable{T B F L:Type*}
lemma lx(r:T→FreeGroup B)
  (h:Function.Bijective (boundary ℤ r)):
  Function.Injective (boundary ℚ r):=by
 let e:=LinearEquiv.ofBijective (boundary ℤ r) h
 let c:(T→₀ ℤ)→+(T→₀ ℚ):=Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)
 let g:(B→₀ ℤ)→+(T→₀ ℚ):=c.comp e.symm.toLinearMap.toAddMonoidHom
 let f:=Finsupp.linearCombination ℚ (fun b=>g (Finsupp.single b 1))
 have hg:(AddMonoidHom.toMultiplicative f.toAddMonoidHom).comp (b2 ℚ)=
   (AddMonoidHom.toMultiplicative g).comp (b2 ℤ):=by
  refine FreeGroup.ext_hom _ _ fun b=> ?_
  rw[MonoidHom.comp_apply,MonoidHom.comp_apply,gV,gV]
  change Multiplicative.ofAdd (f (Finsupp.single b 1))=Multiplicative.ofAdd _
  simp[f]
 have left:f.comp (boundary ℚ r)=LinearMap.id:=by
  apply Finsupp.lhom_ext
  intro t x
  have ht:f (b2 ℚ (r t)).toAdd=g (b2 ℤ (r t)).toAdd:=
   congrArg Multiplicative.toAdd (DFunLike.congr_fun hg (r t))
  have yH:(b2 ℤ (r t)).toAdd=e (Finsupp.single t 1):=by
   simp[e,boundary]
  rw[LinearMap.comp_apply,boundary,Finsupp.linearCombination_single,map_smul,
   ht,yH,LinearMap.id_apply]
  change x•c (e.symm (e (Finsupp.single t 1)))=_
  rw[e.symm_apply_apply]
  simp[c,Finsupp.smul_single]
 exact Function.LeftInverse.injective
  (show Function.LeftInverse f (boundary ℚ r)from fun v=>DFunLike.congr_fun left v)
lemma jV(R:Type*)[CommRing R](r:T→FreeGroup B)
  (hV:F→FreeGroup L)(e:F→T)(a:L→B)(he:Function.Injective e)
  (eG:∀i,FreeGroup.map a (hV i)=r (e i))
  (inj:Function.Injective (boundary R r)):
  Function.Injective (boundary R hV):=by
 change LinearIndependent R (fun j=>(b2 R (r j)).toAdd)at inj
 change LinearIndependent R (fun i=>(b2 R (hV i)).toAdd)
 apply LinearIndependent.of_comp (Finsupp.lmapDomain R R a)
 have hc:(Finsupp.lmapDomain R R a)∘(fun i=>(b2 R (hV i)).toAdd)=
   (fun j=>(b2 R (r j)).toAdd)∘e:=by
  funext i
  rw[Function.comp_apply,Function.comp_apply,←kr,eG]
 rw[hc]
 exact inj.comp e he
end wa
namespace bd
variable{J A:Type}{r:J→FreeGroup A}
lemma inj(h:bd.{u} r):Function.Injective (boundary ℚ r):=by
 obtain⟨I,U,w,hi,hs⟩:=h
 exact i7 ℚ r w
  (lx _ ⟨hi,fQ ℤ _ hs⟩)
end bd
section xO
variable{D A V E J P:Type}(X:aT D A V E J P)
def bQ(i:D):FreeGroup A:=
 if(X.ao i).2 then FreeGroup.of (X.ai i)else(FreeGroup.of (X.ai i))⁻¹
def bH(w:List D):FreeGroup A:=
 (w.map (bQ X)).prod
end xO
end
end aa
namespace aa
open ab.cr
section
lemma bd.oj{J B:Type}{r:J→FreeGroup B}
  (sK:bd.{u} r)(j:J):r j≠1:=
 gH sK.inj j
namespace kS
section um
variable{A B J:Type*}{r:J→FreeGroup A}{s:J→FreeGroup B}
lemma pO{G:Type*}[Group G]{v w:J→G}
  (hc:∀j,IsConj (v j) (w j)):
  Subgroup.normalClosure (Set.range w)≤Subgroup.normalClosure (Set.range v):=by
 apply Subgroup.normalClosure_le_normal
 rintro _ ⟨j,rfl⟩
 exact Subgroup.conjugatesOfSet_subset_normalClosure
  (Group.mem_conjugatesOfSet_iff.mpr ⟨v j,Set.mem_range_self j,hc j⟩)
def s9(e:FreeGroup A≃*FreeGroup B)
  (hc:∀j,IsConj (e (r j)) (s j)):vN r≃*vN s:=by
 refine QuotientGroup.congr (Subgroup.normalClosure (Set.range r))
  (Subgroup.normalClosure (Set.range s)) e ?_
 change Subgroup.map e.toMonoidHom _=_
 rw[Subgroup.map_normalClosure _ e.toMonoidHom e.surjective,←Set.range_comp]
 exact le_antisymm (pO (fun j=>(hc j).symm)) (pO hc)
lemma jW(R:Type*)[CommRing R](e:FreeGroup A≃*FreeGroup B)
  (hc:∀j,IsConj (e (r j)) (s j))(hi:Function.Injective (boundary R r)):
  Function.Injective (boundary R s):=by
 let f:=Finsupp.linearCombination R
  (fun b=>(b2 R (e.symm (FreeGroup.of b))).toAdd)
 have hf:(AddMonoidHom.toMultiplicative f.toAddMonoidHom).comp (b2 R)=
   (b2 R).comp e.symm.toMonoidHom:=by
  refine FreeGroup.ext_hom _ _ fun b=> ?_
  rw[MonoidHom.comp_apply,gV]
  change Multiplicative.ofAdd (f (Finsupp.single b 1))=b2 R (e.symm (FreeGroup.of b))
  simp[f]
 have hd:f.comp (boundary R s)=boundary R r:=by
  apply Finsupp.lhom_ext
  intro j x
  have hj:f (b2 R (s j)).toAdd=(b2 R (r j)).toAdd:=by
   have h:f (b2 R (s j)).toAdd=(b2 R (e.symm (s j))).toAdd:=
    congrArg Multiplicative.toAdd (DFunLike.congr_fun hf (s j))
   obtain⟨c,v5⟩:=isConj_iff.mp (hc j)
   rw[h,←v5,map_mul e.symm,map_mul e.symm,map_inv e.symm,e.symm_apply_apply,
    map_mul (b2 R),map_mul (b2 R),map_inv (b2 R),
    mul_comm _ (b2 R (r j)),mul_inv_cancel_right]
  rw[LinearMap.comp_apply,boundary,boundary,Finsupp.linearCombination_single,
   Finsupp.linearCombination_single,map_smul,hj]
 intro v v' hv
 apply hi
 rw[←hd]
 exact congrArg f hv
end um
section mT
variable{A B U:Type*}
def dV(U:Type*)(e:FreeGroup A≃*FreeGroup B):
  FreeGroup (A⊕U)→*FreeGroup (B⊕U):=
 FreeGroup.lift (Sum.elim (fun a=>FreeGroup.map Sum.inl (e (FreeGroup.of a)))
  (fun u=>FreeGroup.of (Sum.inr u)))
@[simp] lemma jX (e : FreeGroup A ≃* FreeGroup B) (x : FreeGroup A) :
  dV U e (FreeGroup.map Sum.inl x)=FreeGroup.map Sum.inl (e x):=by
 have h:(dV U e).comp (FreeGroup.map Sum.inl)=
   (FreeGroup.map Sum.inl).comp e.toMonoidHom:=by
  refine FreeGroup.ext_hom _ _ fun a=> ?_
  simp[dV]
 exact DFunLike.congr_fun h x
@[simp] lemma wb (e : FreeGroup A ≃* FreeGroup B) (u : U) :
  dV U e (FreeGroup.of (Sum.inr u))=FreeGroup.of (Sum.inr u):=by
 simp[dV]
lemma jY(U:Type*)(e:FreeGroup A≃*FreeGroup B):
  (dV U e.symm).comp (dV U e)=MonoidHom.id _:=by
 refine FreeGroup.ext_hom _ _ fun x=> ?_
 cases x with
 | inl a=>
  change dV U e.symm (dV U e (FreeGroup.of (Sum.inl a)))=_
  rw[←FreeGroup.map.of,jX,jX,e.symm_apply_apply,FreeGroup.map.of]
  rfl
 | inr u=>simp
def rH(U:Type*)(e:FreeGroup A≃*FreeGroup B):
  FreeGroup (A⊕U)≃*FreeGroup (B⊕U):=
 MonoidHom.toMulEquiv (dV U e) (dV U e.symm)
  (jY U e) (jY U e.symm)
end mT
section qB
variable{A:Type*}
def pP(a:A)(p q:A→ℤ):FreeGroup A→*FreeGroup A:=
 FreeGroup.lift fun b=>FreeGroup.of a^p b*FreeGroup.of b*FreeGroup.of a^q b
@[simp] lemma om (a : A) (p q : A → ℤ) (b : A) :
  pP a p q (FreeGroup.of b)=
   FreeGroup.of a^p b*FreeGroup.of b*FreeGroup.of a^q b:=
 FreeGroup.lift_apply_of
lemma kT (a:A)(p q:A→ℤ)(hp:p a=0)(hq:q a=0):
  (pP a (-p) (-q)).comp (pP a p q)=MonoidHom.id _:=by
 refine FreeGroup.ext_hom _ _ fun b=> ?_
 have ha:pP a (-p) (-q) (FreeGroup.of a)=FreeGroup.of a:=by
  simp[hp,hq]
 rw[MonoidHom.comp_apply,om,map_mul,map_mul,map_zpow,map_zpow,ha,om,
  Pi.neg_apply,Pi.neg_apply,zpow_neg,zpow_neg,←mul_assoc,mul_inv_cancel_left,
  inv_mul_cancel_right]
 rfl
def pQ(a:A)(p q:A→ℤ)(hp:p a=0)(hq:q a=0):
  FreeGroup A≃*FreeGroup A:=
 MonoidHom.toMulEquiv (pP a p q) (pP a (-p) (-q))
  (kT a p q hp hq)
  (by simpa only[neg_neg]using
    kT a (-p) (-q) (by simp[hp]) (by simp[hq]))
@[simp] lemma qC (a : A) (p q : A → ℤ) (hp : p a = 0) (hq : q a = 0) (b : A) :
  pQ a p q hp hq (FreeGroup.of b)=
   FreeGroup.of a^p b*FreeGroup.of b*FreeGroup.of a^q b:=
 om a p q b
end qB
end kS
namespace bd
variable{A B J:Type}{r:J→FreeGroup A}{s:J→FreeGroup B}
lemma ic(h:bd.{u} r)(e:FreeGroup A≃*FreeGroup B)
  (hc:∀j,IsConj (e (r j)) (s j)):bd.{u} s:=by
 obtain⟨I,U,w,hi,hg⟩:=h
 let E:=kS.rH U e
 have v5:∀t,IsConj (E (cA r w t)) (cA s (E∘w) t):=by
  rintro(j | i)
  ·obtain⟨c,v5⟩:=isConj_iff.mp (hc j)
   change IsConj (kS.dV U e (FreeGroup.map Sum.inl (r j)))
    (FreeGroup.map Sum.inl (s j))
   rw[kS.jX,←v5,map_mul,map_mul,map_inv]
   exact isConj_iff.mpr ⟨_,rfl⟩
  ·exact IsConj.refl _
 let f:=kS.s9 E v5
 exact⟨I,U,E∘w,kS.jW ℤ E v5 hi,
  ⟨fun x y=>f.symm.injective (hg.elim _ _)⟩⟩
end bd
end
end aa
namespace aa
open Topology ab.Topology
open scoped Topology.Homotopy
lemma eA{X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
  (e:ContinuousMap.HomotopyEquiv X Y)(x:X)
  (hx:¬fK (FundamentalGroup X x)):
  ¬fK (FundamentalGroup Y (e x)):=by
 let E:=FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
 let φ:FundamentalGroup X x≃*FundamentalGroup Y (e x):=
  E.fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk x)
 rintro⟨χ,v3⟩
 exact hx ⟨χ.comp φ.toMonoidHom,v3.comp φ.surjective⟩
end aa
namespace aa.aP
open Set Metric Topology ab.Topology
open cC.ah.aN
open scoped unitInterval Topology.Homotopy
abbrev V:=Fin 2→ℝ
abbrev u3:=sphere (0:V) 1
def dF:C(u3,aO 2):=
 ⟨fun x=>⟨x.val,sphere_subset_closedBall x.property⟩,
   continuous_subtype_val.subtype_mk _⟩
end aa.aP
namespace aa
open Set Metric Topology ab.Topology
open cC.ah.aN
open scoped unitInterval Topology.Homotopy
namespace aP
section rI
abbrev mU (n:ℕ):=I^(Fin n)
variable{n:ℕ}
def eM:C(mU n,aO n) where
 toFun x:=⟨fun i=>2*(x i:ℝ)-1,by
  rw[mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw[Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith[(x i).2.1],by linarith[(x i).2.2]⟩⟩
 continuous_toFun:=by fun_prop
lemma iG(x:aO n)(i:Fin n):-1≤x.val i∧x.val i≤1:=by
 have hx:=x.property
 rw[mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]at hx
 simpa only[Real.norm_eq_abs,abs_le]using hx i
def d1:C(aO n,mU n) where
 toFun x i:=⟨(x.val i+1)/2,by
  obtain⟨wc,wd⟩:=iG x i
  exact⟨by linarith,by linarith⟩⟩
 continuous_toFun:=by
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  have hv:Continuous (fun x:aO n=>x.val i):=
   (continuous_apply i).comp continuous_subtype_val
  exact(hv.add (continuous_const (y:=(1:ℝ)))).div_const (2:ℝ)
lemma d2(x:aO n):eM (d1 x)=x:=by
 apply Subtype.ext
 funext i
 change 2*((x.val i+1)/2)-1=x.val i
 ring
lemma dC (x:mU n):d1 (eM x)=x:=by
 funext i
 apply Subtype.ext
 change(2*(x i:ℝ)-1+1)/2=(x i:ℝ)
 ring
lemma eo{x:mU n}(hx:x∈Cube.boundary (Fin n)):(eM x).val∈sphere 0 1:=by
 have h:=(eM x).property
 rw[mem_closedBall,dist_zero_right]at h
 rw[mem_sphere,dist_zero_right]
 apply h.eq_of_not_lt
 intro hl
 obtain⟨i,hi⟩:=hx
 have yi:=(pi_norm_lt_iff zero_lt_one).mp hl i
 change ‖2*(x i:ℝ)-1‖ <1 at yi
 rcases hi with hi | hi<;>norm_num[hi]at yi
lemma i8{x:aO n}(hx:x.val∈sphere 0 1):d1 x∈Cube.boundary (Fin n):=by
 rw[mem_sphere,dist_zero_right]at hx
 by_contra hn
 have h: ‖x.val‖ <1:=by
  apply(pi_norm_lt_iff zero_lt_one).mpr
  intro i
  obtain⟨wc,wd⟩:=iG x i
  rw[Real.norm_eq_abs,abs_lt]
  constructor
  ·apply lt_of_le_of_ne wc
   intro hi
   apply hn
   refine⟨i,Or.inl (Subtype.ext ?_)⟩
   change(x.val i+1)/2=(0:ℝ)
   linarith
  ·apply lt_of_le_of_ne wd
   intro hi
   apply hn
   refine⟨i,Or.inr (Subtype.ext ?_)⟩
   change(x.val i+1)/2=(1:ℝ)
   linarith
 exact h.ne hx
end rI
end aP
end aa
namespace aa.dB
open Set Metric Topology ab.Topology
open cC.ah.aN cC.ah.aL
open scoped unitInterval Topology.Homotopy
variable{X Y J:Type*}[TopologicalSpace X][TopologicalSpace Y]{n:ℕ}
open aP in
lemma vO(y:Y)(hp:Subsingleton (π_ n Y y))
  (f:C(aO n,Y))(hb:∀z:aO n, ‖z.val‖ =1→f z=y):
  f.HomotopicRel (ContinuousMap.const _ y) {z | ‖z.val‖ =1}:=by
 let g:Ω^ (Fin n) Y y:=⟨f.comp eM,fun z hz=>hb (eM z)
  (by simpa only[mem_sphere,dist_zero_right]using eo hz)⟩
 have hh:GenLoop.Homotopic g GenLoop.const:=
  Quotient.exact (hp.elim (⟦g⟧:π_ n Y y) ⟦GenLoop.const⟧)
 obtain⟨H⟩:=hh
 refine ⟨{ toFun := fun p => H (p.1, d1 p.2)
           continuous_toFun:=H.continuous.comp
            (continuous_fst.prodMk (d1.continuous.comp continuous_snd))
           map_zero_left:= ?_
           map_one_left:=fun z=>H.apply_one (d1 z)
           prop':= ?_}⟩
 ·intro z
  exact(H.apply_zero (d1 z)).trans (congrArg f (d2 z))
 ·intro t z hz
  have hr:z.val∈sphere 0 1:=by rw[mem_sphere,dist_zero_right];exact hz
  exact(H.eq_fst t (i8 hr)).trans (congrArg f (d2 z))
open ab.e5 in
def attach(a:ay X J n)(j:J):C(bo n,a.aF):=
 ⟨fun b=>⟨a.an j (aG n b),a.boundary _ _ (by
   change ‖b.val‖ =1
   simpa only[mem_sphere,dist_zero_right]using b.property)⟩,
   ((a.an j).continuous.comp (aG n).continuous).subtype_mk _⟩
lemma dT (a:ay X J n)(l:C(a.aF,Y))(d:J→C(aO n,Y))
  (h:∀j (z:aO n) (hz: ‖z.val‖ =1),
    d j z=l ⟨a.an j z,a.boundary j z hz⟩):
  ∃g:C(X,Y),(∀x:a.aF,g x.val=l x)∧∀j z,g (a.an j z)=d j z:=by
 let u:C(a.kO,Y):=
  ⟨Sum.elim l (fun p=>d p.1 p.2),
    continuous_sum_dom.mpr ⟨l.continuous,continuous_sigma fun j=>(d j).continuous⟩⟩
 let q:C(a.kO,X):=⟨a.q,a.aQ.continuous⟩
 have hq:IsQuotientMap q:=a.aQ
 have fD (p:a.kO) (hp:a.q p∈a.aF):u p=l ⟨a.q p,hp⟩:=by
  rcases p with x | ⟨j,z⟩
  ·rfl
  ·have he:=(a.h8 _).mpr hp
   change a.ej (a.an j z)=1 at he
   rw[a.c1]at he
   exact h j z he
 have hf:Function.FactorsThrough u q:=by
  intro p r he
  change a.q p=a.q r at he
  by_cases hp:a.q p∈a.aF
  ·have hr:a.q r∈a.aF:=he▸hp
   exact(fD p hp).trans ((congrArg l (Subtype.ext he)).trans (fD r hr).symm)
  have hr:a.q r∉a.aF:=he▸hp
  rcases p with x | ⟨j,z⟩
  ·exact(hp x.property).elim
  rcases r with x | ⟨k,w⟩
  ·exact(hr x.property).elim
  have hz:=lt_of_le_of_ne (ay.bj z) (fun h=>hp (a.boundary j z h))
  have hw:=lt_of_le_of_ne (ay.bj w) (fun h=>hr (a.boundary k w h))
  obtain⟨rfl,rfl⟩:=a.bx j k z w hz hw he
  rfl
 exact⟨hq.lift u hf,
  fun x=>DFunLike.congr_fun (hq.lift_comp u hf) (.inl x),
  fun j z=>DFunLike.congr_fun (hq.lift_comp u hf) (.inr ⟨j,z⟩)⟩
end aa.dB
namespace aa
open Set Metric Topology
open cC.ah.aN cC.ah.aL
variable{X J K:Type*}[TopologicalSpace X][T2Space X][CompactSpace X][Finite J][Finite K]{n:ℕ}(a:ay X (J⊕K) n)
def ks:Set X:=
 {x | x∈a.aF∨∃k z,a.an (.inr k) z=x}
omit [CompactSpace X] [Finite J]in
lemma iI:IsClosed (ks a):=by
 let d:C((Σ _:K,aO n),X):=
  ⟨fun u=>a.an (.inr u.1) u.2,continuous_sigma fun k=>(a.an (.inr k)).continuous⟩
 have he:ks a=a.aF∪range d:=by
  ext x
  constructor
  ·rintro(h|⟨k,z,h⟩)
   ·exact .inl h
   ·exact .inr ⟨⟨k,z⟩,h⟩
  ·rintro(h|⟨⟨k,z⟩,h⟩)
   ·exact .inl h
   ·exact .inr ⟨k,z,h⟩
 rw[he]
 exact a.c0.union (isCompact_range d.continuous).isClosed
def br:ay X J n where
 aF:=ks a
 c0:=iI a
 an j:=a.an (.inl j)
 boundary j z h:= .inl (a.boundary (.inl j) z h)
 bK j z hz:=by
  rintro(h|⟨k,w,h⟩)
  ·exact a.bK (.inl j) z hz h
  rcases (ay.bj w).lt_or_eq with hw|hw
  ·exact Sum.inl_ne_inr (a.bx (.inl j) (.inr k) z w hz hw h.symm).1
  ·exact a.bK (.inl j) z hz (h▸a.boundary (.inr k) w hw)
 bx j k z w hz hw h:=
  (a.bx (.inl j) (.inl k) z w hz hw h).imp_left Sum.inl.inj
 aQ := by
  let:CompactSpace (ks a):=isCompact_iff_compactSpace.mp (iI a).isCompact
  refine IsQuotientMap.of_surjective_continuous ?_
   (continuous_sum_dom.mpr ⟨continuous_subtype_val,
       continuous_sigma fun j=>(a.an (.inl j)).continuous⟩)
  intro x
  obtain⟨w|⟨j|k,z⟩,rfl⟩:=a.aQ.surjective x
  ·exact⟨.inl ⟨w.val,.inl w.property⟩,rfl⟩
  ·exact⟨.inr ⟨j,z⟩,rfl⟩
  ·exact⟨.inl ⟨a.an (.inr k) z,.inr ⟨k,z,rfl⟩⟩,rfl⟩
lemma br.f3(x:X):
  x∈(br a).aF↔x∈a.aF∨∃k z,a.an (.inr k) z=x:=Iff.rfl
end aa
namespace aa
open Set Metric Topology ab.Topology ab.cr
open cC.ah.aN cC.ah.aL
open scoped unitInterval Topology.Homotopy
namespace aK
variable{X Y J L:Type*}[TopologicalSpace X][TopologicalSpace Y]
structure cE(L:Type*)(x:X)where
 edge:L→Path x x
 aQ:IsQuotientMap (Sum.elim (fun _:Unit=>x)
  (fun p:Σ _:L,I=>edge p.1 p.2))
 dA:∀l t,edge l t=x→t=0∨t=1
 bx:∀l k s t,edge l s≠x→edge l s=edge k t→l=k∧s=t
lemma kU{X:Type*}[TopologicalSpace X]{L:Type}[Finite L]
  {x:X}(b:cE L x):CompactSpace X:=
 b.aQ.surjective.compactSpace b.aQ.continuous
lemma cE.dT{x:X}(b:cE L x)(y:Y)(p:L→Path y y):
  ∃f:C(X,Y),f x=y∧∀l t,f (b.edge l t)=p l t:=by
 let u:C(Unit⊕(Σ _:L,I),Y):=
  ⟨Sum.elim (fun _=>y) (fun z=>p z.1 z.2),
    continuous_sum_dom.mpr ⟨continuous_const,continuous_sigma fun l=>(p l).continuous⟩⟩
 let q:C(Unit⊕(Σ _:L,I),X):=
  ⟨Sum.elim (fun _=>x) (fun z=>b.edge z.1 z.2),b.aQ.continuous⟩
 have hq:IsQuotientMap q:=b.aQ
 have ax (z) (hz:q z=x):u z=y:=by
  rcases z with _ | ⟨l,t⟩
  ·rfl
  rcases b.dA l t hz with rfl | rfl
  ·exact(p l).source
  ·exact(p l).target
 have hf:Function.FactorsThrough u q:=by
  intro z w he
  by_cases hz:q z=x
  ·exact(ax z hz).trans (ax w (he.symm.trans hz)).symm
  rcases z with _ | ⟨l,s⟩
  ·exact(hz rfl).elim
  rcases w with _ | ⟨k,t⟩
  ·exact(hz he).elim
  obtain⟨rfl,rfl⟩:=b.bx l k s t hz he
  rfl
 exact⟨hq.lift u hf,DFunLike.congr_fun (hq.lift_comp u hf) (.inl ()),
  fun l t=>DFunLike.congr_fun (hq.lift_comp u hf) (.inr ⟨l,t⟩)⟩
abbrev u4 {x:X} (p:Path x x):FundamentalGroup X x:=
 FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)
end aK
end aa
namespace aa.aK
open Set Metric Topology ab.Topology ab.cr
open cC.ah.aN cC.ah.aL
open scoped unitInterval Topology.Homotopy
open aP
variable{X J L:Type*}[TopologicalSpace X]
def aB(u v:I):aO 2:=eM (fun i=>if i=0 then u else v)
def U(z:aO 2):=d1 z 0
def Vt(z:aO 2):=d1 z 1
lemma ec:Continuous U:=(continuous_apply _).comp d1.continuous
lemma da:Continuous Vt:=(continuous_apply _).comp d1.continuous
lemma bg(z:aO 2):aB (U z) (Vt z)=z:=by
 refine(congrArg eM ?_).trans (d2 z)
 funext i
 rcases (show i=0∨i=1 by omega)with rfl | rfl<;>rfl
lemma bz(z:aO 2)(hz: ‖z.val‖ =1):
  Vt z=0∨U z=0∨U z=1∨Vt z=1:=by
 have h:z.val∈sphere 0 1:=by rw[mem_sphere,dist_zero_right];exact hz
 obtain⟨i,hi⟩:=i8 h
 rcases (show i=0∨i=1 by omega)with rfl | rfl
 ·exact hi.elim (fun a=> .inr (.inl a)) (fun a=> .inr (.inr (.inl a)))
 ·exact hi.elim Or.inl (fun a=> .inr (.inr (.inr a)))
structure we(a:ay X J 2)(r:J→FreeGroup L)where
 pt:a.aF
 b:cE L pt
 dU:J→Path pt pt
 bA:∀j,FreeGroup.lift (fun l=>u4 (b.edge l)) (r j)=u4 (dU j)
 a3:∀j u,a.an j (aB u 0)=(dU j u).val
 bV:∀j u v,u=0∨u=1∨v=1→a.an j (aB u v)=pt.val
end aa.aK
namespace aa.cu
open Set Metric Topology cC.ah.aN
open scoped unitInterval
open aK
variable(g:C(I,I))
def rJ (s t : I) : I :=
 ⟨(1 - (t : ℝ)) * (g s : ℝ) + (t : ℝ) * (s : ℝ),by
   constructor
   ·exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (g s).property.1)
        (mul_nonneg t.property.1 s.property.1)
   ·calc
        _≤(1-(t:ℝ))*1+(t:ℝ)*1:=add_le_add
         (mul_le_mul_of_nonneg_left (g s).property.2 (sub_nonneg.mpr t.property.2))
         (mul_le_mul_of_nonneg_left s.property.2 t.property.1)
        _=1:=by rw[mul_one,mul_one,sub_add_cancel]⟩
lemma jZ{Y:Type*}[TopologicalSpace Y]{s t:Y→I}
  (hs:Continuous s)(ht:Continuous t):Continuous (fun x=>rJ g (s x) (t x)):=by
 have uP:=continuous_subtype_val.comp ht
 exact(((continuous_const.sub uP).mul (continuous_subtype_val.comp (g.continuous.comp hs))).add
  (uP.mul (continuous_subtype_val.comp hs))).subtype_mk _
lemma rK(h0:g 0=0)(t:I):rJ g 0 t=0:=by
 apply Subtype.ext
 simp[rJ,h0]
lemma tT (h1:g 1=1)(t:I):rJ g 1 t=1:=by
 apply Subtype.ext
 simp[rJ,h1]
lemma gW(s:I):rJ g s 0=g s:=by
 apply Subtype.ext
 simp[rJ]
lemma wg(s:I):rJ g s 1=s:=by
 apply Subtype.ext
 simp[rJ]
lemma oo(h0:g 0=0)(h1:g 1=1)(t:I):
  Function.Surjective (fun s=>rJ g s t):=by
 intro u
 have hc:Continuous (fun s=>rJ g s t):=jZ g continuous_id continuous_const
 apply intermediate_value_univ 0 1 hc
 change u∈Icc (rJ g 0 t) (rJ g 1 t)
 rw[rK g h0,tT g h1]
 exact⟨u.property.1,u.property.2⟩
lemma ta(hm:Monotone g){t:I}(ht:t≠0):
  StrictMono (fun s=>rJ g s t):=by
 intro a b sJ
 have cj:0<(t:ℝ):=unitInterval.pos_iff_ne_zero.mpr ht
 exact add_lt_add_of_le_of_lt
  (mul_le_mul_of_nonneg_left (show(g a:ℝ)≤g b from hm sJ.le)
    (sub_nonneg.mpr t.property.2))
  (mul_lt_mul_of_pos_left (show(a:ℝ)<b from sJ) cj)
def jt:C(aO 2,aO 2):=
 aP.eM.comp ⟨fun z i=>if i=0 then rJ g (U z) (Vt z)else Vt z,by
  apply continuous_pi
  intro i
  by_cases h:i=0
  ·simp only[h,ite_true]
   exact jZ g ec da
  ·simp only[h,ite_false]
   exact da⟩
lemma ly(z:aO 2):jt g z=aB (rJ g (U z) (Vt z)) (Vt z):=rfl
lemma cm(s t:I):U (aB s t)=s:=by
 rw[U,aB,aP.dC]
 rfl
lemma er(s t:I):Vt (aB s t)=t:=by
 rw[Vt,aB,aP.dC]
 rfl
lemma i9(s t:I):jt g (aB s t)=aB (rJ g s t) t:=by
 rw[ly,cm,er]
lemma a3(s:I):jt g (aB s 0)=aB (g s) 0:=by
 rw[i9,gW]
lemma bV(h0:g 0=0)(h1:g 1=1)(s t:I)
  (h:s=0∨s=1∨t=1):jt g (aB s t)=aB s t:=by
 rw[i9]
 rcases h with rfl|rfl|rfl
 ·rw[rK g h0]
 ·rw[tT g h1]
 ·rw[wg]
lemma surjective(h0:g 0=0)(h1:g 1=1):Function.Surjective (jt g):=by
 intro z
 obtain⟨s,hs⟩:=oo g h0 h1 (Vt z) (U z)
 exact⟨aB s (Vt z),(i9 g _ _).trans
  ((congrArg (fun u=>aB u (Vt z)) hs).trans (bg z))⟩
lemma eS(z:aO 2):Vt (jt g z)=Vt z:=er _ _
lemma j0(hm:Monotone g){z w:aO 2}(hz:Vt z≠0)
  (he:jt g z=jt g w):z=w:=by
 have ht:Vt z=Vt w:=(eS g z).symm.trans
  ((congrArg Vt he).trans (eS g w))
 have hs:=congrArg U he
 rw[ly,ly,cm,cm,←ht]at hs
 have xP:U z=U w:=(ta g hm hz).injective hs
 exact(bg z).symm.trans ((congrArg₂ aB xP ht).trans (bg w))
lemma uo(hm:Monotone g)(z w:aO 2):
  jt g z=jt g w↔z=w∨Vt z=0∧Vt w=0∧g (U z)=g (U w):=by
 constructor
 ·intro he
  by_cases hz:Vt z=0
  ·have hw:Vt w=0:=by rw[←eS g w,←he,eS,hz]
   refine .inr ⟨hz,hw,?_⟩
   have hh:=congrArg U he
   rwa[ly,ly,cm,cm,hz,hw,gW,gW]at hh
  ·exact .inl (j0 g hm hz he)
 ·rintro(rfl|⟨hz,hw,he⟩)
  ·rfl
  ·rw[ly,ly,hz,hw,gW,gW,he]
private lemma m9{z:aO 2}(hz:Vt z=0): ‖z.val‖ =1:=by
 have h:(aB (U z) (Vt z)).val∈sphere 0 1:=
  aP.eo ⟨1,.inl hz⟩
 rwa[bg,mem_sphere,dist_zero_right]at h
private lemma iJ(h0:g 0=0)(h1:g 1=1)
  {z:aO 2}(hz: ‖z.val‖ =1)(ht:Vt z≠0):jt g z=z:=by
 have h:=bV g h0 h1 (U z) (Vt z) ((bz z hz).resolve_left ht)
 rwa[bg]at h
lemma qD(hm:Monotone g)(h0:g 0=0)(h1:g 1=1)(z:aO 2):
  ‖(jt g z).val‖ =1↔ ‖z.val‖ =1:=by
 by_cases ht:Vt z=0
 ·exact iff_of_true (m9 ((eS g z).trans ht)) (m9 ht)
 constructor
 ·intro he
  have kV:=iJ g h0 h1 he ((eS g z).trans_ne ht)
  have h:=j0 g hm ht kV.symm
  rwa[←h]at he
 ·intro he
  rwa[iJ g h0 h1 he ht]
lemma qE(hm:Monotone g)(h0:g 0=0)(h1:g 1=1)(z:aO 2):
  ‖(jt g z).val‖ <1↔ ‖z.val‖ <1:=by
 have bound (w:aO 2): ‖w.val‖ ≤1:=by
  simpa only[mem_closedBall,dist_zero_right]using w.property
 rw[lt_iff_le_and_ne,lt_iff_le_and_ne,ne_eq,ne_eq,qD g hm h0 h1]
 exact and_congr_left_iff.mpr fun _=>iff_of_true (bound _) (bound _)
end aa.cu
namespace aa.b6
open Set Topology cC.ah.aN
open scoped unitInterval
open aK
def X(s:I):ℝ:=max (-1) (min (4*(s:ℝ)-2) 1)
def Y(s:I):ℝ:=min 1 (min (4*(s:ℝ)) (4-4*(s:ℝ)))
private lemma first(s:I)(h:4*(s:ℝ)≤1):
  X s=-1∧Y s=4*(s:ℝ):=by
 unfold X Y
 rw[min_eq_left (by linarith:4*(s:ℝ)-2≤1),max_eq_left (by linarith),
  min_eq_left (by linarith:4*(s:ℝ)≤4-4*(s:ℝ)),min_eq_right h]
 exact⟨rfl,rfl⟩
private lemma eJ(s:I)(h:1≤4*(s:ℝ))(k:4*(s:ℝ)≤3):
  X s=4*(s:ℝ)-2∧Y s=1:=by
 unfold X Y
 rw[min_eq_left (by linarith:4*(s:ℝ)-2≤1),max_eq_right (by linarith),
  min_eq_left (le_min h (by linarith))]
 exact⟨rfl,rfl⟩
private lemma gR(s:I)(h:3≤4*(s:ℝ)):
  X s=1∧Y s=4-4*(s:ℝ):=by
 unfold X Y
 rw[min_eq_right (by linarith:1≤4*(s:ℝ)-2),max_eq_right (by norm_num),
  min_eq_right (by linarith:4-4*(s:ℝ)≤4*(s:ℝ)),min_eq_right (by linarith)]
 exact⟨rfl,rfl⟩
private lemma jJ(s:I):max |X s| (Y s)=1:=by
 rcases le_total (4*(s:ℝ)) 1 with h|h
 ·rw[(first s h).1,(first s h).2,abs_neg,abs_one,max_eq_left h]
 rcases le_total (4*(s:ℝ)) 3 with k|k
 ·rw[(eJ s h k).1,(eJ s h k).2,max_eq_right]
  exact abs_le.mpr ⟨by linarith,by linarith⟩
 ·rw[(gR s k).1,(gR s k).2,abs_one,max_eq_left (by linarith)]
private lemma recover(s:I):4*(s:ℝ)=2+X s*(2-Y s):=by
 rcases le_total (4*(s:ℝ)) 1 with h|h
 ·rw[(first s h).1,(first s h).2];ring
 rcases le_total (4*(s:ℝ)) 3 with k|k
 ·rw[(eJ s h k).1,(eJ s h k).2];ring
 ·rw[(gR s k).1,(gR s k).2];ring
private lemma bk(x y:ℝ)(hy:0≤y)(hr:max |x| y=1):
  ∃s:I,X s=x∧Y s=y:=by
 rcases max_eq_iff.mp hr with⟨hx,h⟩|⟨he,h⟩
 ·rw[hx]at h
  rcases (abs_eq zero_le_one).mp hx with rfl|rfl
  ·let s:I:=⟨(4-y)/4,by constructor<;>linarith⟩
   have hs:4*(s:ℝ)=4-y:=by dsimp[s];ring
   obtain⟨ha,hb⟩:=gR s (by linarith)
   exact⟨s,ha,by rw[hb,hs];ring⟩
  ·let s:I:=⟨y/4,by constructor<;>linarith⟩
   have hs:4*(s:ℝ)=y:=by dsimp[s];ring
   obtain⟨ha,hb⟩:=first s (by linarith)
   exact⟨s,ha,hb.trans hs⟩
 ·obtain⟨hl,hu⟩:=abs_le.mp h
  let s:I:=⟨(x+2)/4,by constructor<;>linarith⟩
  have hs:4*(s:ℝ)=x+2:=by dsimp[s];ring
  obtain⟨ha,hb⟩:=eJ s (by linarith) (by linarith)
  exact⟨s,by linarith,hb.trans he.symm⟩
def yl(t s:I):I:=⟨(1+(t:ℝ)*X s)/2,by
 have hx: |X s| ≤1:=(le_max_left _ _).trans_eq (jJ s)
 have he: |(t:ℝ)*X s| ≤1:=by
  rw[abs_mul,abs_of_nonneg t.property.1]
  exact(mul_le_of_le_one_left (abs_nonneg _) t.property.2).trans hx
 obtain⟨hl,hu⟩:=abs_le.mp he
 constructor<;>linarith⟩
def yI(t s:I):I:=⟨(t:ℝ)*Y s,by
 have hy:0≤Y s:=by
  have:=s.property.1
  have:=s.property.2
  exact le_min zero_le_one (le_min (by linarith) (by linarith))
 exact⟨mul_nonneg t.property.1 hy,
  (mul_le_of_le_one_left hy t.property.2).trans ((le_max_right _ _).trans_eq (jJ s))⟩⟩
def e3:C(I×I,aO 2):=
 aP.eM.comp ⟨fun z i=>if i=0 then yl z.1 z.2 else yI z.1 z.2,by
  apply continuous_pi
  intro i
  by_cases h:i=0
  ·simp only[h,ite_true]
   unfold yl X
   apply Continuous.subtype_mk
   fun_prop
  ·simp only[h,ite_false]
   unfold yI Y
   apply Continuous.subtype_mk
   fun_prop⟩
private lemma tU(t s:I):e3 (t,s)=aB (yl t s) (yI t s):=rfl
private lemma lz(t s:I):2*(U (e3 (t,s)):ℝ)-1=(t:ℝ)*X s:=by
 rw[tU,cu.cm]
 dsimp[yl]
 ring
private lemma lA(t s:I):(Vt (e3 (t,s)):ℝ)=(t:ℝ)*Y s:=by
 rw[tU,cu.er]
 rfl
def dH:C(aO 2,I):=
 ⟨fun z=>⟨max |2*(U z:ℝ)-1| (Vt z:ℝ),by
   have:=(U z).property.1
   have:=(U z).property.2
   exact⟨(abs_nonneg _).trans (le_max_left _ _),
    max_le (abs_le.mpr ⟨by linarith,by linarith⟩) (Vt z).property.2⟩⟩,by
   apply Continuous.subtype_mk
   exact((continuous_const.mul (continuous_subtype_val.comp ec)).sub
    continuous_const).abs.max (continuous_subtype_val.comp da)⟩
lemma eN(t s:I):dH (e3 (t,s))=t:=by
 apply Subtype.ext
 change max |2*(U (e3 (t,s)):ℝ)-1| (Vt (e3 (t,s)):ℝ)=(t:ℝ)
 rw[lz,lA,abs_mul,abs_of_nonneg t.property.1,←mul_max_of_nonneg _ _ t.property.1,
  jJ,mul_one]
private lemma md(z w:aO 2)
  (hx:2*(U z:ℝ)-1=2*(U w:ℝ)-1)
  (hy:(Vt z:ℝ)=(Vt w:ℝ)):z=w:=
 (bg z).symm.trans ((congrArg₂ aB (Subtype.ext (by linarith:(U z:ℝ)=U w))
   (Subtype.ext hy)).trans (bg w))
lemma b7:Function.Surjective e3:=by
 intro z
 let x:=2*(U z:ℝ)-1
 let y:=(Vt z:ℝ)
 let t:=dH z
 have ht:max |x| y=(t:ℝ):=rfl
 have hy:0≤y:=(Vt z).property.1
 have wh:∃s:I,(t:ℝ)*X s=x∧(t:ℝ)*Y s=y:=by
  rcases t.property.1.eq_or_lt with h|h
  ·have wc: |x| ≤0:=(le_max_left _ _).trans_eq (ht.trans h.symm)
   have wd:y≤0:=(le_max_right _ _).trans_eq (ht.trans h.symm)
   exact⟨0,by rw[←h,zero_mul,abs_eq_zero.mp (le_antisymm wc (abs_nonneg _))],
    by rw[←h,zero_mul];exact le_antisymm hy wd⟩
  ·have hr:max |x/(t:ℝ)| (y/(t:ℝ))=1:=by
    rw[abs_div,abs_of_nonneg h.le,max_div_div_right h.le,ht,div_self h.ne']
   obtain⟨s,hx,hs⟩:=bk _ _ (div_nonneg hy h.le) hr
   exact⟨s,by rw[hx,mul_div_cancel₀ _ h.ne'],by rw[hs,mul_div_cancel₀ _ h.ne']⟩
 obtain⟨s,hx,hs⟩:=wh
 exact⟨(t,s),md _ _ ((lz t s).trans hx) ((lA t s).trans hs)⟩
lemma u5(x y:I×I)(h:e3 x=e3 y):
  x.1=y.1∧(x.1=0∨x.2=y.2):=by
 rcases x with⟨t,s⟩
 rcases y with⟨u,r⟩
 have he:=congrArg dH h
 rw[eN,eN]at he
 subst u
 refine⟨rfl,or_iff_not_imp_left.mpr fun hn=> ?_⟩
 have ht:(t:ℝ)≠0:=(show 0<(t:ℝ)from unitInterval.pos_iff_ne_zero.mpr hn).ne'
 have hx:X s=X r:=by
  apply mul_left_cancel₀ ht
  rw[←lz,h,lz]
 have hy:Y s=Y r:=by
  apply mul_left_cancel₀ ht
  rw[←lA,h,lA]
 have eq:=recover s
 rw[hx,hy,←recover]at eq
 exact Subtype.ext (by linarith:(s:ℝ)=r)
lemma left(t s:I)(h:2*(s:ℝ)=1-(t:ℝ)):
  e3 (t,0)=aB s 0:=by
 apply md
 ·rw[lz,cu.cm,(first 0 (by simp)).1]
  linarith
 ·rw[lA,cu.er,(first 0 (by simp)).2]
  simp
lemma right(t s:I)(h:2*(s:ℝ)=1+(t:ℝ)):
  e3 (t,1)=aB s 0:=by
 apply md
 ·rw[lz,cu.cm,(gR 1 (by norm_num)).1]
  linarith
 ·rw[lA,cu.er,(gR 1 (by norm_num)).2]
  norm_num
lemma zero(s:I):e3 (0,s)=e3 (0,0):=by
 apply md<;>simp only[lz,lA,Set.Icc.coe_zero,zero_mul]
lemma oq(u v:I)(h:u=0∨u=1∨v=1):
  dH (aB u v)=1:=by
 apply Subtype.ext
 change max |2*(U (aB u v):ℝ)-1| (Vt (aB u v):ℝ)=((1:I):ℝ)
 rw[cu.cm,cu.er,Set.Icc.coe_one]
 rcases h with rfl|rfl|rfl
 ·simpa using max_eq_left v.property.2
 ·norm_num[max_eq_left v.property.2]
 ·have:=u.property.1
  have:=u.property.2
  rw[Set.Icc.coe_one,max_eq_right (abs_le.mpr ⟨by linarith,by linarith⟩)]
lemma one(s:I):
  ∃u v:I,e3 (1,s)=aB u v∧(u=0∨u=1∨v=1):=by
 let z:=e3 (1,s)
 refine⟨U z,Vt z,(bg z).symm,?_⟩
 have hr:max |2*(U z:ℝ)-1| (Vt z:ℝ)=1:=
  congrArg Subtype.val (eN 1 s)
 rcases max_eq_iff.mp hr with⟨hx,_⟩|⟨hy,_⟩
 ·rcases (abs_eq zero_le_one).mp hx with h|h
  ·exact .inr (.inl (Subtype.ext (by linarith:(U z:ℝ)=1)))
  ·exact .inl (Subtype.ext (by linarith:(U z:ℝ)=0))
 ·exact .inr (.inr (Subtype.ext hy))
end aa.b6
namespace aa
open Set Topology
open scoped unitInterval
lemma rL{X Y J:Type*}[TopologicalSpace X][T2Space X]
  [TopologicalSpace Y][CompactSpace Y][Finite J]
  (p:C(X,Y))(s:C(Y,X))(xc:∀y,p (s y)=y)(b:J→C(I×I,X))
  (bk:∀x,(∃y,s y=x)∨∃j t r,b j (t,r)=x)
  (dr:∀j t r,p (b j (t,r))=p (b j (t,1)))
  (right:∀j t,s (p (b j (t,1)))=b j (t,1))
  (bh:∀j t r,t=0∨t=1→b j (t,r)=b j (t,1))
  (dA:∀j t r,t≠0→t≠1→ r≠1→∀y,b j (t,r)≠s y)
  (inj:∀j k t r u v,t≠0→t≠1→ r≠1→
    b j (t,r)=b k (u,v)→j=k∧t=u∧r=v):
  ∃H:C(I×X,X),(∀x,H (0,x)=x)∧(∀t x,p (H (t,x))=p x)∧
   ∀x y,p x=p y→H (1,x)=H (1,y):=by
 let W:=Y⊕(Σ _:J,I×I)
 let q:C(W,X):=⟨Sum.elim s (fun z=>b z.1 z.2),
  continuous_sum_dom.mpr ⟨s.continuous,continuous_sigma fun j=>(b j).continuous⟩⟩
 have b7:Function.Surjective q:=by
  intro x
  rcases bk x with⟨y,h⟩|⟨j,t,r,h⟩
  ·exact⟨.inl y,h⟩
  ·exact⟨.inr ⟨j,t,r⟩,h⟩
 have xQ:=IsQuotientMap.of_surjective_continuous b7 q.continuous
 let f:C(Y,C(I,X)):=(s.comp (ContinuousMap.fst:C(Y×I,Y))).curry
 let d (j:J):C(I×I,C(I,X)):=
  (⟨fun z=>b j (z.1.1,max z.2 z.1.2),by fun_prop⟩:C((I×I)×I,X)).curry
 let w:C(W,C(I,X)):=⟨Sum.elim f (fun z=>d z.1 z.2),
  continuous_sum_dom.mpr ⟨f.continuous,continuous_sigma fun j=>(d j).continuous⟩⟩
 have kV (z:W) (u:I) (y:Y) (hz:q z=s y):w z u=q z:=by
  rcases z with y'|⟨j,t,r⟩
  ·rfl
  change b j (t,max u r)=b j (t,r)
  by_cases ht:t=0∨t=1
  ·exact(bh j t _ ht).trans (bh j t _ ht).symm
  by_cases hr:r=1
  ·rw[hr,max_eq_right (show u≤(1:I)from le_top)]
  exact(dA j t r (fun h=>ht (.inl h)) (fun h=>ht (.inr h)) hr y hz).elim
 have j1:Function.FactorsThrough w q:=by
  intro z z' h
  by_cases hz:∃y,q z=s y
  ·obtain⟨y,hy⟩:=hz
   exact ContinuousMap.ext fun u=>(kV z u y hy).trans
    (h.trans (kV z' u y (h.symm.trans hy)).symm)
  rcases z with y|⟨j,t,r⟩
  ·exact(hz ⟨y,rfl⟩).elim
  rcases z' with y|⟨k,u,v⟩
  ·exact(hz ⟨y,h⟩).elim
  have ht:¬(t=0∨t=1):=fun he=>
   hz ⟨_,(bh j t r he).trans (right j t).symm⟩
  have hr:r≠1:=by
   rintro rfl
   exact hz ⟨_,(right j t).symm⟩
  obtain⟨rfl,rfl,rfl⟩:=inj j k t r u v (fun h=>ht (.inl h)) (fun h=>ht (.inr h)) hr h
  rfl
 let H:=(xQ.lift w j1).uncurry.comp ContinuousMap.prodSwap
 have val (u:I) (z:W):H (u,q z)=w z u:=
  DFunLike.congr_fun (DFunLike.congr_fun (xQ.lift_comp w j1) z) u
 have gR (x:X):H (1,x)=s (p x):=by
  obtain⟨z,rfl⟩:=b7 x
  rw[val]
  rcases z with y|⟨j,t,r⟩
  ·exact congrArg s (xc y).symm
  change b j (t,max 1 r)=s (p (b j (t,r)))
  rw[max_eq_left (show r≤(1:I)from le_top),dr,right]
 refine⟨H,?_,?_,fun x y h=>(gR x).trans ((congrArg s h).trans (gR y).symm)⟩
 ·intro x
  obtain⟨z,rfl⟩:=b7 x
  rw[val]
  rcases z with y|⟨j,t,r⟩
  ·rfl
  change b j (t,max 0 r)=b j (t,r)
  rw[max_eq_right (show(0:I)≤r from bot_le)]
 ·intro u x
  obtain⟨z,rfl⟩:=b7 x
  rw[val]
  rcases z with y|⟨j,t,r⟩
  ·rfl
  exact(dr j t (max u r)).trans (dr j t r).symm
end aa
namespace aa.bu
open Set Metric Topology
open cC.ah.aN
open scoped unitInterval
open aP
abbrev S:=Metric.sphere (0:Fin 2→ℝ) 1
def os (t:I):I:=
 ⟨min 1 (2*(t:ℝ)),le_min zero_le_one (by linarith[t.2.1]),min_le_left _ _⟩
def fD(t:I):I:=
 ⟨max 0 (2*(t:ℝ)-1),le_max_left _ _,max_le zero_le_one (by linarith[t.2.2])⟩
lemma jw:Continuous os:=
 (continuous_const.min (continuous_const.mul continuous_subtype_val)).subtype_mk _
lemma j2:Continuous fD:=
 (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub
   continuous_const)).subtype_mk _
lemma tV(t:I):os t=1∨fD t=0:=by
 rcases le_total 1 (2*(t:ℝ))with h | h
 ·exact Or.inl (Subtype.ext (min_eq_left h))
 ·exact Or.inr (Subtype.ext (max_eq_left (sub_nonpos.mpr h)))
lemma c2(u v:I)(h:u=1∨v=0):∃t:I,os t=u∧fD t=v:=by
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
def gd(u v:I):mU 2:=fun i=>if i=0 then u else v
lemma ur(z:mU 2):gd (z 0) (z 1)=z:=by
 funext i
 rcases (show i=0∨i=1 by omega)with rfl | rfl<;>rfl
lemma jx{Z:Type*}[TopologicalSpace Z]{f g:Z→I}
  (hf:Continuous f)(hg:Continuous g):Continuous (fun z=>gd (f z) (g z)):=by
 apply continuous_pi
 intro i
 by_cases h:i=0
 ·simpa only[gd,h,ite_true]using hf
 ·simpa only[gd,h,ite_false]using hg
def first:C(I,S) where
 toFun t:=⟨(eM (gd (os t) (fD t))).val,by
  apply eo
  rcases tV t with h|h
  ·exact⟨0,Or.inr h⟩
  ·exact⟨1,Or.inl h⟩⟩
 continuous_toFun:=by
  apply continuous_induced_rng.mpr
  have h:=continuous_subtype_val.comp
   (eM.continuous.comp (jx jw j2))
  exact h
def qF:C(I,S) where
 toFun t:=⟨(eM (gd (fD t) (os t))).val,by
  apply eo
  rcases tV t with h|h
  ·exact⟨1,Or.inr h⟩
  ·exact⟨0,Or.inl h⟩⟩
 continuous_toFun:=by
  apply continuous_induced_rng.mpr
  have h:=continuous_subtype_val.comp
   (eM.continuous.comp (jx j2 jw))
  exact h
lemma tb:first 0=qF 0:=by
 have he:os 0=fD 0:=Subtype.ext (by norm_num[os,fD])
 apply Subtype.ext
 change(eM (gd (os 0) (fD 0))).val=(eM (gd (fD 0) (os 0))).val
 rw[he]
def xR:C(I⊕I,S):=
 ⟨Sum.elim first qF,continuous_sum_dom.mpr ⟨first.continuous,qF.continuous⟩⟩
lemma ps:IsQuotientMap xR:=by
 apply IsQuotientMap.of_surjective_continuous _ xR.continuous
 intro z
 let q:=d1 (dF z)
 have he:eM (gd (q 0) (q 1))=dF z:=by
  rw[ur]
  exact d2 _
 have hx:(q 0=1∨q 1=0)∨(q 1=1∨q 0=0):=by
  obtain⟨i,hi⟩:=i8 (x:=dF z) z.property
  rcases (show i=0∨i=1 by omega)with rfl|rfl
  ·exact hi.elim (fun h=> .inr (.inr h)) (fun h=> .inl (.inl h))
  ·exact hi.elim (fun h=> .inl (.inr h)) (fun h=> .inr (.inl h))
 rcases hx with h|h
 ·obtain⟨t,hu,hv⟩:=c2 _ _ h
  refine⟨Sum.inl t,Subtype.ext ?_⟩
  change(eM (gd (os t) (fD t))).val=_
  rw[hu,hv,he]
  rfl
 ·obtain⟨t,hu,hv⟩:=c2 _ _ h
  refine⟨Sum.inr t,Subtype.ext ?_⟩
  change(eM (gd (fD t) (os t))).val=_
  rw[hu,hv,he]
  rfl
end aa.bu
namespace aa
open Set Metric Topology
open scoped unitInterval
open aK aP
private lemma ot(z:bu.S): ‖(dF z).val‖ =1:=by
 change ‖z.val‖ =1
 simpa only[mem_sphere,dist_zero_right]using z.property
lemma eB(z:bu.S):
  ∃s r:I,z.val=(aB s r).val∧(s=0∨s=1∨r=1∨r=0):=by
 refine⟨U (dF z),Vt (dF z),congrArg Subtype.val (bg (dF z)).symm,?_⟩
 rcases bz (dF z) (ot z)with h|h|h|h
 ·exact .inr (.inr (.inr h))
 ·exact .inl h
 ·exact .inr (.inl h)
 ·exact .inr (.inr (.inl h))
lemma fj(s r:I)(h:s=0∨s=1∨r=1∨r=0):
  (aB s r).val∈sphere 0 1:=by
 apply eo
 rcases h with h|h|h|h
 ·exact⟨0,Or.inl h⟩
 ·exact⟨0,Or.inr h⟩
 ·exact⟨1,Or.inr h⟩
 ·exact⟨1,Or.inl h⟩
variable{X:Type*}[TopologicalSpace X](H:C(I×I,X))(closed:∀t:I,H (t,1)=H (t,0))
def ou:C(I×bu.S,X) where
 toFun p:=if(Vt (dF p.2)).val≤(1:ℝ)/2 then H (p.1,U (dF p.2))else H (p.1,0)
 continuous_toFun:=by
  refine Continuous.if_le
   (H.continuous.comp (continuous_fst.prodMk (ec.comp
     (dF.continuous.comp continuous_snd))))
   (H.continuous.comp (continuous_fst.prodMk continuous_const))
   (continuous_subtype_val.comp (da.comp (dF.continuous.comp continuous_snd)))
   continuous_const ?_
  rintro⟨t,z⟩ he
  change(Vt (dF z)).val=(1:ℝ)/2 at he
  change H (t,U (dF z))=H (t,0)
  rcases bz (dF z) (ot z)with h|h|h|h
  ·norm_num[h]at he
  ·rw[h]
  ·rw[h,closed]
  ·norm_num[h]at he
lemma na(t s r:I)(z:bu.S)(eq:z.val=(aB s r).val):
  ou H closed (t,z)=if r=0 then H (t,s)else H (t,0):=by
 have he:dF z=aB s r:=Subtype.ext eq
 have hh:=bz (dF z) (ot z)
 change(if(Vt (dF z)).val≤(1:ℝ)/2 then H (t,U (dF z))else H (t,0))=_
 rw[he,cu.cm,cu.er]at hh⊢
 rcases hh with h|h|h|h
 ·norm_num[h]
 ·simp[h]
 ·simp[h,closed]
 ·norm_num[h]
section e4
variable{J:Type*}(H:J→C(I×I,X))(closed:∀j t,H j (t,1)=H j (t,0))
def ov(j:J):C(bu.S,X):=
 ⟨fun z=>ou (H j) (closed j) (1,z),
   (ou (H j) (closed j)).continuous.comp (continuous_const.prodMk continuous_id)⟩
lemma ip(j:J)(s:I)(z:bu.S)(eq:z.val=(aB s 0).val):
  ov H closed j z=H j (1,s):=by
 exact(na (H j) (closed j) 1 s 0 z eq).trans (if_pos rfl)
lemma ja(j:J)(s r:I)(z:bu.S)(eq:z.val=(aB s r).val)
  (gn:s=0∨s=1∨r=1):ov H closed j z=H j (1,0):=by
 refine(na (H j) (closed j) 1 s r z eq).trans ?_
 rcases gn with h|h|h
 ·simp[h]
 ·simp[h,closed]
 ·simp[h]
end e4
end aa
namespace aa
open Set Metric Topology
open cC.ah.aN cC.ah.aL
open scoped unitInterval
namespace b6
private lemma qG(t r s:I)(ht:t≠0)
  (he:e3 (t,r)=aK.aB s 0):r=0∨r=1:=by
 rcases le_total (2*(s:ℝ)) 1 with h|h
 ·let u:I:=⟨1-2*(s:ℝ),sub_nonneg.mpr h,by linarith[s.property.1]⟩
  have hu:2*(s:ℝ)=1-(u:ℝ):=by dsimp[u];ring
  exact .inl ((u5 (t,r) (u,0) (he.trans (left u s hu).symm)).2.resolve_left ht)
 ·let u:I:=⟨2*(s:ℝ)-1,sub_nonneg.mpr h,by linarith[s.property.2]⟩
  have hu:2*(s:ℝ)=1+(u:ℝ):=by dsimp[u];ring
  exact .inr ((u5 (t,r) (u,1) (he.trans (right u s hu).symm)).2.resolve_left ht)
lemma iq(t r:I)(zC:t≠0)(zD:t≠1)(zE:r≠0)(zF:r≠1):
  ‖(e3 (t,r)).val‖ <1:=by
 apply lt_of_le_of_ne (ay.bj _)
 intro h
 let z:=e3 (t,r)
 rcases aK.bz z h with hv|hs
 ·have eq:z=aK.aB (aK.U z) 0:=
   (aK.bg z).symm.trans (congrArg (aK.aB (aK.U z)) hv)
  exact(qG t r _ zC eq).elim zE zF
 ·exact zD ((eN t r).symm.trans
   ((congrArg dH (aK.bg z).symm).trans (oq _ _ hs)))
lemma pw(t:I): ‖(e3 (t,0)).val‖ =1:=by
 let u:I:=⟨(1-(t:ℝ))/2,by constructor<;>linarith[t.property.1,t.property.2]⟩
 rw[left t u (by dsimp[u];ring)]
 simpa only[mem_sphere,dist_zero_right]using fj u 0 (.inr (.inr (.inr rfl)))
end b6
variable{X Y J K:Type*}[TopologicalSpace X][T2Space X][CompactSpace X][TopologicalSpace Y][CompactSpace Y][Finite J][Finite K](a:ay X (J⊕K) 2)
def bs (j:K)(t r:I):(br a).aF:=
 ⟨a.an (.inr j) (b6.e3 (t,r)),(br.f3 a _).mpr
   (.inr ⟨j,_,rfl⟩)⟩
lemma fk(j:K)(t r:I):
  (bs a j t r).val=a.an (.inr j) (b6.e3 (t,r)):=rfl
lemma ow(p:C((br a).aF,Y))(s:C(Y,(br a).aF))
  (xc:∀y,p (s y)=y)(jK:∀y,(s y).val∈a.aF)
  (bk:∀x:a.aF,(∃y,(s y).val=x.val)∨
    ∃j t,a.an (.inr j) (b6.e3 (t,0))=x.val)
  (dr:∀j t r,p (bs a j t r)=p (bs a j t 1))
  (right:∀j t,s (p (bs a j t 1))=bs a j t 1)
  (bV:∀j u v,u=0∨u=1∨v=1→
    a.an (.inr j) (aK.aB u v)=a.an (.inr j) (aK.aB 0 0))
  (dA:∀j t,t≠0→t≠1→∀y,bs a j t 0≠s y)
  (inj:∀j k t u,t≠0→t≠1→
    bs a j t 0=bs a k u 0→j=k∧t=u):
  ∃H:C(I×(br a).aF,(br a).aF),
   (∀x,H (0,x)=x)∧(∀t x,p (H (t,x))=p x)∧
   ∀x y,p x=p y→H (1,x)=H (1,y):=by
 let b (j:K):C(I×I,(br a).aF):=
  ⟨fun z=>bs a j z.1 z.2,
    ((a.an (.inr j)).continuous.comp b6.e3.continuous).subtype_mk _⟩
 have bh (j:K) (t r:I) (ht:t=0∨t=1):
   bs a j t r=bs a j t 1:=by
  apply Subtype.ext
  rw[fk,fk]
  rcases ht with rfl|rfl
  ·rw[b6.zero,b6.zero 1]
  ·obtain⟨u,v,h,hs⟩:=b6.one r
   obtain⟨u',v',h',xP⟩:=b6.one 1
   rw[h,h',bV _ _ _ hs,bV _ _ _ xP]
 have sL (j:K) (t r:I) (ht:t≠0) (uP:t≠1) (hr:r≠1):
   ∀y,bs a j t r≠s y:=by
  by_cases h:r=0
  ·subst r
   exact dA j t ht uP
  intro y he
  have gL:(bs a j t r).val∈a.aF:=he.symm▸jK y
  exact a.bK (.inr j) _ (b6.iq t r ht uP h hr) gL
 refine rL p s xc b ?_ dr right bh sL ?_
 ·intro x
  rcases (br.f3 a _).mp x.property with h|⟨j,z,h⟩
  ·rcases bk ⟨x.val,h⟩with⟨y,hy⟩|⟨j,t,he⟩
   ·exact .inl ⟨y,Subtype.ext hy⟩
   ·exact .inr ⟨j,t,0,Subtype.ext he⟩
  ·obtain⟨⟨t,r⟩,rfl⟩:=b6.b7 z
   exact .inr ⟨j,t,r,Subtype.ext h⟩
 ·intro j k t r u v ht uP hr he
  change bs a j t r=bs a k u v at he
  have rM:bs a k u v≠bs a k u 1:=
   fun h=>sL j t r ht uP hr _ (he.trans (h.trans (right k u).symm))
  have hu:¬(u=0∨u=1):=fun h=>rM (bh k u v h)
  have hv:v≠1:=fun h=>rM (congrArg (bs a k u) h)
  have eq:=congrArg Subtype.val he
  rw[fk,fk]at eq
  by_cases h:r=0
  ·subst r
   have hv0:v=0:=by
    by_contra hn
    have pR:=b6.iq u v (fun h=>hu (.inl h)) (fun h=>hu (.inr h)) hn hv
    exact a.bK (.inr k) _ pR (eq▸a.boundary (.inr j) _ (b6.pw t))
   subst v
   exact(inj j k t u ht uP he).imp_right fun h=>⟨h,rfl⟩
  have pR:=b6.iq t r ht uP h hr
  have xd: ‖(b6.e3 (u,v)).val‖ <1:=
   lt_of_le_of_ne (ay.bj _) fun zG=>
    a.bK (.inr j) _ pR (eq.symm▸a.boundary (.inr k) _ zG)
  obtain⟨hj,hz⟩:=a.bx (.inr j) (.inr k) _ _ pR xd eq
  obtain⟨zH,zI⟩:=b6.u5 (t,r) (u,v) hz
  exact⟨Sum.inr.inj hj,zH,zI.resolve_left ht⟩
end aa
namespace aa.gM
open Set Metric Topology
open cC.ah.aN (aO cM)
variable{X:Type*}[TopologicalSpace X]{n:ℕ}
lemma wj[T2Space X](p:PartialEquiv (Fin n→ℝ) X)
  (source:p.source=ball 0 1)(sZ:ContinuousOn p (closedBall 0 1))
  (inj:∀{x y},x∈ball 0 1→y∈closedBall 0 1→p x=p y→x=y):
  ContinuousOn p.symm p.target:=by
 have jb {x} (hx:x∈p.target):p.symm x∈ball 0 1:=by
  rw[←source]
  exact p.map_target hx
 apply _root_.continuousOn_iff.mpr
 intro x hx t ht zJ
 let B:Set (Fin n→ℝ):=closedBall 0 1\t
 have hc:IsCompact B:=(isCompact_closedBall _ _).diff ht
 have zK:=hc.image_of_continuousOn (sZ.mono sdiff_subset)
 refine⟨(p '' B)ᶜ,zK.isClosed.isOpen_compl,?_,?_⟩
 ·rintro⟨z,hz,he⟩
  have eq:=inj (jb hx) hz.1 ((p.right_inv hx).trans he.symm)
  exact hz.2 (eq▸zJ)
 ·rintro y ⟨hy,y8⟩
  by_contra hn
  exact hy ⟨p.symm y,⟨ball_subset_closedBall (jb y8),hn⟩,p.right_inv y8⟩
variable(f:C(aO n,X))
open scoped Classical in
def gT (z:Fin n→ℝ):X:=
 if h:z∈closedBall 0 1 then f ⟨z,h⟩else f (cM n)
lemma cI(z:Fin n→ℝ)(hz:z∈closedBall 0 1):
  gT f z=f ⟨z,hz⟩:=by simp[gT,hz]
lemma continuous:ContinuousOn (gT f) (closedBall 0 1):=by
 apply continuousOn_iff_continuous_domRestrict.mpr
 have eq:(closedBall 0 1).domRestrict (gT f)=(f:aO n→X):=
  funext fun z=>cI f _ z.property
 rw[eq]
 exact f.continuous
variable(inj:∀z w:aO n, ‖z.val‖ <1→f z=f w→z=w)
include inj in
lemma unique{x y:Fin n→ℝ}(hx:x∈ball 0 1)(hy:y∈closedBall 0 1)
  (eq:gT f x=gT f y):x=y:=by
 rw[cI f _ (ball_subset_closedBall hx),cI f _ hy]at eq
 have lt: ‖x‖ <1:=by simpa only[mem_ball,dist_zero_right]using hx
 exact congrArg Subtype.val (inj ⟨x,ball_subset_closedBall hx⟩ ⟨y,hy⟩ lt eq)
def qH:PartialEquiv (Fin n→ℝ) X:=
 Set.InjOn.toPartialEquiv (gT f) (ball 0 1)
  (fun _ hx _ hy he=>unique f inj hx (ball_subset_closedBall hy) he)
lemma ox[T2Space X]:
  ContinuousOn (qH f inj).symm (qH f inj).target:=
 wj (qH f inj) rfl (continuous f) (unique f inj)
end aa.gM
namespace aa
open Set Topology
open scoped unitInterval
structure aE(V E:Type)(v:E×Bool→V)where
 aU:Type u
 [rp:TopologicalSpace aU]
 [iK:T2Space aU]
 [me:CompactSpace aU]
 point:V→aU
 aS:E→C(I,aU)
 zero:∀e,aS e 0=point (v (e,true))
 one:∀e,aS e 1=point (v (e,false))
 jG:Function.Injective point
 dA:∀e t i,aS e t=point i→t=0∨t=1
 jP:∀e f s t,s≠0→s≠1→aS e s=aS f t→e=f∧s=t
 bk:∀x,(∃i,point i=x)∨∃e t,aS e t=x
instance aE.iT{V E:Type}{v:E×Bool→V}(A:aE V E v):TopologicalSpace A.aU:=A.rp
instance aE.iH{V E:Type}{v:E×Bool→V}(A:aE V E v):T2Space A.aU:=A.iK
instance aE.iC{V E:Type}{v:E×Bool→V}(A:aE V E v):CompactSpace A.aU:=A.me
lemma oy{V E:Type}[Finite V][Finite E](v:E×Bool→V):
  Nonempty (aE.{u} V E v):=by
 classical
 let X:=(V→ℝ)×(E→ℝ×ℝ)
 let a (i:V):V→ℝ:=Pi.single i 1
 let p (i:V):X:=(a i,0)
 let u (t:I):=(t:ℝ)*(1-(t:ℝ))
 let q (e:E) (t:I):X:=
  ((1 - (t : ℝ)) • a (v (e,true)) + (t : ℝ) • a (v (e,false)),
    Pi.single e (u t,u t*(t:ℝ)))
 have wk (e:E) (t:I):(q e t).2 e=(u t,u t*(t:ℝ)):=
  by simp[q]
 have sL {e f:E} (mN:e≠f) (t:I):(q f t).2 e=0:=
  Pi.single_eq_of_ne mN _
 have sZ (e:E):Continuous (q e):=by
  refine Continuous.prodMk ?_ (continuous_pi fun f=> ?_)
  ·fun_prop
  ·change Continuous (fun t=>(q e t).2 f)
   by_cases hf:f=e
   ·subst f
    simp only[wk]
    unfold u
    fun_prop
   ·simp only[sL hf]
    exact continuous_const
 have zero (e:E):q e 0=p (v (e,true)):=by
  simp[q,u,p,show((0,0):ℝ×ℝ)=0 from rfl]
 have one (e:E):q e 1=p (v (e,false)):=by
  simp[q,u,p,show((0,0):ℝ×ℝ)=0 from rfl]
 have bh (s:I) (hs:u s=0):s=0∨s=1:=by
  rcases mul_eq_zero.mp hs with h|h
  ·exact .inl (Subtype.ext h)
  ·exact .inr (Subtype.ext (sub_eq_zero.mp h).symm)
 let S:Set X:=range p∪⋃e,range (q e)
 have hc:IsCompact S:=(finite_range p).isCompact.union
  (isCompact_iUnion fun e=>isCompact_range (sZ e))
 let:CompactSpace S:=isCompact_iff_compactSpace.mp hc
 let h:S≃ₜ ULift.{u} S:=Homeomorph.ulift.symm
 let point (i:V):=h ⟨p i,.inl (mem_range_self i)⟩
 let aS (e:E):C(I,ULift.{u} S):=
  ⟨fun t=>h ⟨q e t,.inr (mem_iUnion.mpr ⟨e,mem_range_self t⟩)⟩,
    h.continuous.comp ((sZ e).subtype_mk _)⟩
 refine⟨{
  aU:=ULift.{u} S
  point:=point
  aS:=aS
  zero:=fun e=>congrArg h (Subtype.ext (zero e))
  one:=fun e=>congrArg h (Subtype.ext (one e))
  jG:= ?_
  dA:= ?_
  jP:= ?_
  bk:= ?_}⟩
 ·intro i j he
  have eq:a i i=a j i:=congrArg (fun z:S=>z.val.1 i) (h.injective he)
  by_contra hn
  simp[a,hn]at eq
 ·intro e t i he
  have eq:(q e t).2 e=0:=congrArg (fun z:S=>z.val.2 e) (h.injective he)
  rw[wk]at eq
  exact bh t (congrArg Prod.fst eq)
 ·intro e f s t wm wq he
  have eq:(q e s).2 e=(q f t).2 e:=congrArg (fun z:S=>z.val.2 e) (h.injective he)
  have nz:u s≠0:=fun h=>(bh s h).elim wm wq
  rw[wk]at eq
  have ef:e=f:=by
   by_contra hn
   rw[sL hn]at eq
   exact nz (congrArg Prod.fst eq)
  subst f
  rw[wk]at eq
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
open cC.ah.aN (aO cM)
open cC.ah.aL
open scoped unitInterval
namespace aa.aK.bB
def time:C(aO 1,I):=
 ⟨fun z=>aP.d1 z 0,(continuous_apply _).comp aP.d1.continuous⟩
lemma d3:Function.Injective time:=by
 intro z w h
 have he:aP.d1 z=aP.d1 w:=by
  funext i
  rw[Fin.eq_zero i]
  exact h
 exact(aP.d2 z).symm.trans
  ((congrArg aP.eM he).trans (aP.d2 w))
lemma pS(s:I):∃z,time z=s:=by
 refine⟨aP.eM (fun _:Fin 1=>s),?_⟩
 exact congrFun (aP.dC (fun _:Fin 1=>s)) 0
lemma es (z:aO 1)(hz:z.val∈sphere 0 1):
  time z=0∨time z=1:=by
 obtain⟨i,hi⟩:=aP.i8 hz
 rw[Fin.eq_zero i]at hi
 exact hi
end aa.aK.bB
namespace aa.aE.bB
open aK.bB (time pS es d3)
inductive Cell (V E J:Type):ℕ→Type u where
 | point (i:V):Cell V E J 0
 | edge (e:E):Cell V E J 1
 | face (j:J):Cell V E J 2
variable{V E J:Type}{v:E×Bool→V}{n:ℕ}
def aJ:V≃Cell.{u} V E J 0:=
 Equiv.ofBijective Cell.point
  ⟨fun _ _ h=>Cell.point.inj h,by intro i;cases i;exact⟨_,rfl⟩⟩
def a1:E≃Cell.{u} V E J 1:=
 Equiv.ofBijective Cell.edge
  ⟨fun _ _ h=>Cell.edge.inj h,by intro i;cases i;exact⟨_,rfl⟩⟩
def aR:J≃Cell.{u} V E J 2:=
 Equiv.ofBijective Cell.face
  ⟨fun _ _ h=>Cell.face.inj h,by intro i;cases i;exact⟨_,rfl⟩⟩
lemma oz(n:ℕ)(hn:2<n):IsEmpty (Cell.{u} V E J n):=by
 constructor
 intro i
 cases i<;>omega
lemma iL:∀ᶠ n in Filter.atTop,IsEmpty (Cell.{u} V E J n):=
 Filter.eventually_atTop.mpr ⟨3,fun n hn=>oz n hn⟩
lemma mf[Finite V][Finite E][Finite J](n:ℕ):Finite (Cell.{u} V E J n):=by
 match n with
 | 0=>exact Finite.of_surjective aJ aJ.surjective
 | 1=>exact Finite.of_surjective a1 a1.surjective
 | 2=>exact Finite.of_surjective aR aR.surjective
 | k+3=>
  let:IsEmpty (Cell.{u} V E J (k+3)):=oz _ (by omega)
  infer_instance
variable{X:Type u}[TopologicalSpace X]
structure u6(G:aE.{u} V E v)(a:ay X J 2)where
 ax:G.aU≃ₜ a.aF
variable{G:aE.{u} V E v}{a:ay X J 2}(m:u6 G a)
def dP:(n:ℕ)→Cell.{u} V E J n→C(aO n,X)
 | _, .point i=>ContinuousMap.const _ (m.ax (G.point i)).val
 | _, .edge e=>⟨fun z=>(m.ax (G.aS e (time z))).val,
   continuous_subtype_val.comp (m.ax.continuous.comp
    ((G.aS e).continuous.comp time.continuous))⟩
 | _, .face j=>a.an j
private lemma pT (z:aO 1)(hz: ‖z.val‖ <1):
  ¬(time z=0∨time z=1):=by
 intro h
 have hh:=aP.eo (x:=aP.d1 z) ⟨0,h⟩
 rw[aP.d2,mem_sphere,dist_zero_right]at hh
 exact hz.ne hh
lemma c9(c d:Cell.{u} V E J n)(x y:aO n)(hx: ‖x.val‖ <1)
  (he:dP m n c x=dP m n d y):c=d∧x=y:=by
 cases c with
 | point i=>
  cases d with
  | point k=>
   have h:G.point i=G.point k:=m.ax.injective (Subtype.ext he)
   exact⟨congrArg Cell.point (G.jG h),Subsingleton.elim _ _⟩
 | edge e=>
  cases d with
  | edge f=>
   have h:G.aS e (time x)=G.aS f (time y):=m.ax.injective (Subtype.ext he)
   have dA:=pT x hx
   obtain⟨rfl,ht⟩:=G.jP e f _ _ (fun h=>dA (.inl h)) (fun h=>dA (.inr h)) h
   exact⟨rfl,d3 ht⟩
 | face j=>
  cases d with
  | face k=>
   change a.an j x=a.an k y at he
   have hy: ‖y.val‖ <1:=by
    apply lt_of_le_of_ne (ay.bj _)
    intro eq
    exact a.bK j x hx (he.symm▸a.boundary k y eq)
   obtain⟨rfl,h⟩:=a.bx j k x y hx hy he
   exact⟨rfl,h⟩
lemma u7{k:ℕ}(c:Cell.{u} V E J n)(d:Cell.{u} V E J k)
  (x:aO n)(y:aO k)(hx: ‖x.val‖ <1)(h:k<n):
  dP m n c x≠dP m k d y:=by
 cases c<;>cases d<;>try omega
 ·rename_i e i
  intro he
  exact pT x hx (G.dA e (time x) i (m.ax.injective (Subtype.ext he)))
 ·rename_i j i
  intro he
  change a.an j x=(m.ax (G.point i)).val at he
  exact a.bK j x hx (he.symm▸Subtype.property _)
 ·rename_i j e
  intro he
  change a.an j x=(m.ax (G.aS e (time y))).val at he
  exact a.bK j x hx (he.symm▸Subtype.property _)
abbrev gT (c:Cell.{u} V E J n):=gM.gT (dP m n c)
lemma cI(c:Cell.{u} V E J n)(z:Fin n→ℝ)(hz:z∈closedBall 0 1):
  gT m c z=dP m n c ⟨z,hz⟩:=
 gM.cI (dP m n c) z hz
lemma nc(c:Cell.{u} V E J n)(x y:aO n)(hx: ‖x.val‖ <1)
  (he:dP m n c x=dP m n c y):x=y:=
 (c9 m c c x y hx he).2
def an(n:ℕ)(c:Cell.{u} V E J n):PartialEquiv (Fin n→ℝ) X:=
 gM.qH (dP m n c) (nc m c)
lemma en:
  (univ:Set (Σ n,Cell.{u} V E J n)).PairwiseDisjoint
    (fun z=>an m z.1 z.2 '' ball 0 1):=by
 rintro⟨n,c⟩ _ ⟨k,d⟩ _ hn
 apply Set.disjoint_left.mpr
 rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
 change gT m d y=gT m c x at he
 let z:aO n:=⟨x,ball_subset_closedBall hx⟩
 let w:aO k:=⟨y,ball_subset_closedBall hy⟩
 rw[cI m d _ w.property,cI m c _ z.property]at he
 have hz: ‖z.val‖ <1:=by simpa only[mem_ball,dist_zero_right]using hx
 have hw: ‖w.val‖ <1:=by simpa only[mem_ball,dist_zero_right]using hy
 rcases lt_trichotomy n k with h|h|h
 ·exact u7 m d c w z hw h he
 ·subst k
  have eq:=(c9 m d c w z hw he).1
  subst d
  exact hn rfl
 ·exact u7 m c d z w hz h he.symm
lemma lB(c:Cell.{u} V E J n)(z:aO n):
  dP m n c z∈an m n c '' closedBall 0 1:=
 ⟨z.val,z.property,cI m c z.val z.property⟩
lemma oA(i:V):
  (m.ax (G.point i)).val∈an m 0 (Cell.point i)'' closedBall 0 1:=
 lB m (Cell.point i) (cM 0)
lemma pU(y:a.aF):
  ∃(n:ℕ) (_:n<2) (c:Cell.{u} V E J n),y.val∈an m n c '' closedBall 0 1:=by
 obtain⟨x,rfl⟩:=m.ax.surjective y
 rcases G.bk x with⟨i,rfl⟩|⟨e,t,rfl⟩
 ·exact⟨0,by decide,Cell.point i,oA m i⟩
 ·obtain⟨z,rfl⟩:=pS t
  exact⟨1,by decide,Cell.edge e,lB m (.edge e) z⟩
lemma n2(n:ℕ)(c:Cell.{u} V E J n):
  MapsTo (an m n c) (sphere 0 1)
   (⋃k,⋃(_:k<n),⋃d,an m k d '' closedBall 0 1):=by
 intro x hx
 let z:aO n:=⟨x,sphere_subset_closedBall hx⟩
 change gT m c x∈_
 rw[cI m c _ z.property]
 cases c with
 | point i=>
  rw[Subsingleton.elim x 0,mem_sphere,dist_self]at hx
  exact(zero_ne_one hx).elim
 | edge e=>
  refine mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨by decide,mem_iUnion.mpr ?_⟩⟩
  change∃i,(m.ax (G.aS e (time z))).val∈an m 0 i '' closedBall 0 1
  rcases es z hx with h|h
  ·rw[h,G.zero]
   exact⟨_,oA m _⟩
  ·rw[h,G.one]
   exact⟨_,oA m _⟩
 | face j=>
  have hz: ‖z.val‖ =1:=by simpa only[mem_sphere,dist_zero_right]using hx
  obtain⟨k,hk,d,hd⟩:=pU m ⟨a.an j z,a.boundary j z hz⟩
  exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hk,mem_iUnion.mpr ⟨d,hd⟩⟩⟩
lemma bk:(⋃n,⋃c,an m n c '' closedBall 0 1)=univ:=by
 apply eq_univ_of_forall
 intro x
 obtain⟨p,rfl⟩:=a.aQ.surjective x
 rcases p with y|⟨j,z⟩
 ·obtain⟨k,_,d,hd⟩:=pU m y
  exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨d,hd⟩⟩
 ·exact mem_iUnion.mpr ⟨2,mem_iUnion.mpr ⟨Cell.face j,lB m (.face j) z⟩⟩
variable[Finite J][Finite E][Finite V][T2Space X]
abbrev cw:CWComplex (univ:Set X):=
 CWComplex.mkFinite _ (Cell.{u} V E J) (an m) iL mf
  (fun _ _=>rfl) (fun n c=>gM.continuous (dP m n c))
  (fun n c=>gM.ox (dP m n c) (nc m c))
  (en m) (n2 m) (bk m)
def aZ:aY.{u} where
 cU:=X
 ag:=univ
 cw:=cw m
 pj:=oz (V:=V) (E:=E) (J:=J)
lemma rN:CWComplex.Finite (aZ m).ag:=
 { eventually_isEmpty_cell := iL (V := V) (E := E) (J := J)
   finite_cell:=mf (V:=V) (E:=E) (J:=J)}
def pV:X≃ₜ (aZ m).ag:=(Homeomorph.Set.univ X).symm
end aa.aE.bB
end
namespace aa.aK.cE
open Topology
open scoped unitInterval
variable{X:Type u}[TopologicalSpace X]{L:Type}{x:X}
def c2(s:Bool):C(I,I):=
 if s then ContinuousMap.id I else⟨unitInterval.symm,unitInterval.continuous_symm⟩
private lemma gf(s:Bool)(t:I):
  c2 s t=if s then t else σ t:=by cases s<;>rfl
private lemma kt(s:Bool)(t:I):c2 s (c2 s t)=t:=by
 cases s<;>simp[gf]
lemma pW(s:Bool)(t:I)(h:c2 s t=0∨c2 s t=1):
  t=0∨t=1:=by
 rw[←kt s t]
 cases s<;>rcases h with h | h<;>simp[h,gf]
variable(b:cE L x)(gu:L→Bool)[CompactSpace X][T2Space X]
def ku:aE.{u} Unit L (fun _=>()) where
 aU:=X
 point _:=x
 aS l:=(b.edge l).toContinuousMap.comp (c2 (gu l))
 zero l:=by
  change b.edge l (c2 (gu l) 0)=x
  cases gu l<;>simp[gf]
 one l:=by
  change b.edge l (c2 (gu l) 1)=x
  cases gu l<;>simp[gf]
 jG:=fun _ _ _=>Subsingleton.elim _ _
 dA l t _ h:=pW (gu l) t (b.dA l _ h)
 jP:=by
  intro l k s t wm wq he
  have dA:b.edge l (c2 (gu l) s)≠x:=
   fun h=>(pW (gu l) s (b.dA l _ h)).elim wm wq
  obtain⟨rfl,ht⟩:=b.bx l k (c2 (gu l) s) (c2 (gu k) t) dA he
  exact⟨rfl,(kt (gu l) s).symm.trans
   ((congrArg (c2 (gu l)) ht).trans (kt (gu l) t))⟩
 bk:=by
  intro y
  obtain⟨_|⟨l,t⟩,rfl⟩:=b.aQ.surjective y
  ·exact .inl ⟨(),rfl⟩
  ·exact .inr ⟨l,c2 (gu l) t,congrArg (b.edge l) (kt (gu l) t)⟩
@[simp] lemma vP(i:Unit):(b.ku gu).point i=x:=rfl
@[simp] lemma jc (l : L) (t : I) :
  (b.ku gu).aS l t=b.edge l (if gu l then t else σ t):=
 congrArg (b.edge l) (gf (gu l) t)
end aa.aK.cE
namespace aa.aC
open Set Metric Topology ab.Topology ab.cX
open cC.ah.aL aa.aK
open scoped unitInterval
variable{X:Type u}[TopologicalSpace X][T2Space X][CWComplex (univ:Set X)]
abbrev aI (X:Type u) [TopologicalSpace X] [CWComplex (univ:Set X)]:=
 RelCWComplex.cell (univ:Set X) 0
abbrev edge (X:Type u) [TopologicalSpace X] [CWComplex (univ:Set X)]:=
 RelCWComplex.cell (univ:Set X) 1
abbrev aX (X:Type u) [TopologicalSpace X] [T2Space X] [CWComplex (univ:Set X)]:=
 fE (univ:Set X) 2
def point(v:aI X):aX X:=
 gP 1 (cL 0 v (cC.ah.aN.cM 0))
def aS(e:edge X):C(I,aX X):=
 (cL 1 e).comp ⟨fun t=>aP.eM (fun _:Fin 1=>t),
   aP.eM.continuous.comp (continuous_pi fun _=>continuous_id)⟩
lemma cQ(x:fE (univ:Set X) 1):
  ∃v:aI X,gP 1 x=point v:=by
 obtain⟨p,hp⟩:=cY (C:=(univ:Set X)) 0 x
 rcases p with y|⟨v,z⟩
 ·have hy:y.val∈(CWComplex.skeletonLT (univ:Set X) 0:Set X):=y.property
  rw[CWComplex.skeletonLT_zero_eq_empty]at hy
  exact hy.elim
 ·change cL 0 v z=x at hp
  rw[←hp,Subsingleton.elim z (cC.ah.aN.cM 0)]
  exact⟨v,rfl⟩
lemma f6(e:edge X)(t:I)(h:t=0∨t=1):
  ∃v:aI X,aS e t=point v:=by
 let z:=aP.eM (fun _:Fin 1=>t)
 have hz:z.val∈sphere 0 1:=aP.eo ⟨0,h⟩
 obtain⟨v,hv⟩:=cQ (b1 1 e ⟨z.val,hz⟩)
 exact⟨v,hv⟩
def left(e:edge X):aI X:=(f6 e 0 (.inl rfl)).choose
def right(e:edge X):aI X:=(f6 e 1 (.inr rfl)).choose
lemma pX(e:edge X):aS e 0=point (left e):=
 (f6 e 0 (.inl rfl)).choose_spec
lemma rO(e:edge X):aS e 1=point (right e):=
 (f6 e 1 (.inr rfl)).choose_spec
lemma bk(x:aX X):(∃v:aI X,x=point v)∨
  ∃(e:edge X) (t:I),x=aS e t:=by
 obtain⟨p,hp⟩:=cY (C:=(univ:Set X)) 1 x
 rcases p with y|⟨e,z⟩
 ·rw[←hp]
  exact .inl (cQ y)
 ·refine .inr ⟨e,bB.time z,?_⟩
  have hz:aP.eM (fun _:Fin 1=>bB.time z)=z:=by
   apply bB.d3
   exact congrFun (aP.dC (fun _:Fin 1=>bB.time z)) 0
  change cL 1 e z=x at hp
  exact hp.symm.trans (congrArg (cL 1 e) hz.symm)
lemma jy(hd:e7 (univ:Set X))(x:X):
  Nonempty (aI X):=by
 let a:=bc 2 hd
 have aF:Nonempty (aX X):=by
  obtain⟨p,_⟩:=a.aQ.surjective x
  rcases p with y|⟨j,_⟩
  ·exact⟨y⟩
  ·let z:=aP.eM (fun _:Fin 2=>(0:I))
   have hz:z.val∈sphere 0 1:=aP.eo ⟨0,.inl rfl⟩
   rw[mem_sphere,dist_zero_right]at hz
   exact⟨⟨a.an j z,a.boundary j z hz⟩⟩
 obtain⟨y⟩:=aF
 rcases bk y with⟨v,_⟩|⟨e,_⟩
 ·exact⟨v⟩
 ·exact⟨left e⟩
end aa.aC
namespace aa
open Topology ab.Topology
open scoped unitInterval
section Continuous
variable{X Y X' Y':Type*}[TopologicalSpace X][TopologicalSpace X'][TopologicalSpace Y][TopologicalSpace Y']
lemma gA{f:C(X,Y)}{g:C(X',Y')}
  (p:C(X,X'))(r:C(Y',Y))(qI:f.Homotopic (r.comp (g.comp p)))
  (fR:¬f.Nullhomotopic):¬g.Nullhomotopic:=by
 intro trivial
 obtain⟨y,h⟩:=(trivial.comp_left p).comp_right r
 exact fR ⟨y,qI.trans h⟩
lemma eT{f:C(X,Y)}{g:C(X',Y')}
  (e:ContinuousMap.HomotopyEquiv X' X)(r:C(Y',Y))
  (qI:(f.comp e.toFun).Homotopic (r.comp g))
  (fR:¬f.Nullhomotopic):¬g.Nullhomotopic:=by
 apply gA e.invFun r _ fR
 exact((ContinuousMap.Homotopic.refl f).comp e.right_inv.symm).trans
  (qI.comp (ContinuousMap.Homotopic.refl e.invFun))
lemma kI{f:C(X,Y)}{g:C(X',Y')}
  (p:C(X,X'))(e:ContinuousMap.HomotopyEquiv Y Y')
  (qI:(e.toFun.comp f).Homotopic (g.comp p))
  (fR:¬f.Nullhomotopic):¬g.Nullhomotopic:=by
 apply gA p e.invFun _ fR
 exact(e.left_inv.symm.comp (ContinuousMap.Homotopic.refl f)).trans
  ((ContinuousMap.Homotopic.refl e.invFun).comp qI)
def cd(q:C(X,Y)):Prop:=
 ∀x y,q x=q y→JoinedIn {z | q z=q x} x y
lemma cd.iZ{q:C(X,Y)}(h:cd q)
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
lemma lC{A B:aY.{u}}(q:C(A.ag,B.ag))
  (hf:CWComplex.Finite A.ag)(hc:ConnectedSpace A.ag)
  (b7:Function.Surjective q)(mg:cd q)(x:A.ag)
  (none:¬fK (FundamentalGroup A.ag x)):
  ¬fK (FundamentalGroup B.ag (q x)):=by
 let:CompactSpace A.ag:=isCompact_iff_compactSpace.mp
  (ab.cX.ct A.ag)
 let:LocallyPathConnectedSpace A.ag:=A.eI
 let:PathConnectedSpace A.ag:= .of_locallyPathConnectedSpace
 let:ConnectedSpace B.ag:=b7.connectedSpace q.continuous
 rintro⟨χ,v3⟩
 obtain⟨E,t,p,hp,e,he,yJ⟩:=l3 B (q x) χ v3
 have hr:(FundamentalGroup.map q x).range≤(FundamentalGroup.mapOfEq p he).range:=by
  rw[←yJ]
  rintro _ ⟨w,rfl⟩
  exact lW none (χ.comp (FundamentalGroup.map q x)) w
 obtain⟨g,⟨-,hg⟩,-⟩:=hp.1.existsUnique_continuousMap_lifts_of_range_le (f:=q) he hr
 have hq:=q.continuous.isClosedMap.isQuotientMap q.continuous b7
 have xS:=mg.iZ (p:=p) hp.1 g hg
 apply hp.sU (hq.lift g xS)
 intro y
 obtain⟨w,rfl⟩:=b7 y
 exact(congrArg p (DFunLike.congr_fun (hq.lift_comp g xS) w)).trans (congrFun hg w)
end aa
namespace aa
open Finset ab.ba
variable{D A V E J P:Type*}
def aV(e:E×Bool):E×Bool:=(e.1,!e.2)
structure rP(X:aT D A V E J P)(W:X.bU)where
 bL:P→ℕ→E×Bool
 aM:∀(e:E) (b:Bool),X.aD (e, !b)=X.dG (X.aD (e,b))
 dc:∀p t,t<X.k (X.aw p)→X.aD (bL p t)=W.au p
 gX:∀p t,t<X.k (X.aw p)→
  X.aI (aV (bL p t))=X.aI (bL (W.next p) t)
 ie:∀p e,e∈X.jS (W.au p) p↔
  ∃t,t<X.k (X.aw p)∧bL p t=e
 kv:∀p e,e∈X.jS (X.dG (W.au p)) p↔
  ∃t,t<X.k (X.aw p)∧aV (bL p t)=e
namespace rP
variable{X:aT D A V E J P}{W:X.bU}(U:rP X W)
def lr(e:E):Prop:=∃p t,t<X.k (X.aw p)∧(U.bL p t).1=e
lemma kx(p:P)(t:ℕ)(ht:t<X.k (X.aw p)):
  X.aD (aV (U.bL p t))=X.dG (W.au p):=
 (U.aM _ _).trans (congrArg X.dG (U.dc p t ht))
lemma pY(e:E×Bool)(s3:U.lr e.1):
  ∃i,∃p∈X.eR (X.ai i),e∈X.jS i p:=by
 obtain⟨p,t,ht,h⟩:=s3
 rcases ko (U.bL p t).2 e.2 with b|b
 ·exact⟨W.au p,p,(W.bS _ _).mpr rfl,(U.ie p e).mpr
   ⟨t,ht,Prod.ext h b⟩⟩
 ·exact⟨X.dG (W.au p),p,(W.bS _ _).mpr (X.eL _).symm,
   (U.kv p e).mpr ⟨t,ht,Prod.ext h b⟩⟩
private lemma oB{i:D}{p:P}{e:E×Bool}
  (hp:p∈X.eR (X.ai i))(he:e∈X.jS i p):
  (i=W.au p∧∃t,t<X.k (X.aw p)∧U.bL p t=e)∨
  (i=X.dG (W.au p)∧∃t,t<X.k (X.aw p)∧aV (U.bL p t)=e):=by
 rcases X.dt ((W.bS _ _).mp hp).symm with rfl|rfl
 ·exact .inl ⟨rfl,(U.ie _ _).mp he⟩
 ·exact .inr ⟨rfl,(U.kv _ _).mp he⟩
lemma j3(e:E):U.lr e↔X.lr e:=by
 constructor
 ·intro h
  obtain⟨i,p,hp,he⟩:=U.pY (e,true) h
  exact⟨i,p,hp,true,he⟩
 ·rintro⟨i,p,hp,b,h⟩
  rcases U.oB hp h with⟨_,t,ht,he⟩|⟨_,t,ht,he⟩<;>
   exact⟨p,t,ht,congrArg Prod.fst he⟩
include U in
lemma u2(gG:∀p,X.dd (W.au (W.next p)) (W.next p)=X.dG (W.au p))
  (kp:∀i,∀p∈X.eR (X.ai i),X.dd i p≠i):X.l4 where
 kp:=kp
 s3 e h:=U.pY e ((U.j3 _).mpr h)
 l5 i p hp e he:=by
  rcases U.oB hp he with⟨rfl,t,ht,rfl⟩|⟨rfl,t,ht,rfl⟩
  ·obtain⟨q,rfl⟩:=X.jU W p
   have hh:t<X.k (X.aw q):=by rwa[W.c9]at ht
   exact⟨U.dc _ _ ht,aV (U.bL q t),
    (U.j3 _).mp ⟨q,t,hh,rfl⟩,U.gX _ _ hh,(U.kx q t hh).trans (gG q).symm⟩
  ·have hh:t<X.k (X.aw (W.next p)):=by rwa[W.c9]
   exact⟨U.kx _ _ ht,U.bL (W.next p) t,
    (U.j3 _).mp ⟨W.next p,t,hh,rfl⟩,(U.gX _ _ ht).symm,
    (U.dc _ _ hh).trans (W.s4 p).symm⟩
end rP
end aa
namespace aa
open Finset ab.ba
variable{D A V E J P:Type*}(X:aT D A V E J P)
lemma ig(i:D):X.dG i≠i:=by
 intro he
 have hb:=congrArg (fun x=>(X.ao x).2) he
 simp[aT.dG]at hb
variable(aM:∀(e:E) (b:Bool),X.aD (e,!b)=X.dG (X.aD (e,b)))
include aM in
lemma iM{e:E}{b c:Bool}(he:X.aD (e,b)=X.aD (e,c)):
  b=c:=by
 rcases ko c b with h|h
 ·exact h.symm
 ·rw[←h,aM]at he
  exact(ig X _ he).elim
variable[DecidableEq D]
variable[DecidableEq P][Fintype E][DecidableEq E]
def av(i:D)(S:Finset P):Finset E:=
 (X.jv i S).image Prod.fst
def dL(i:D)(S:Finset P)(e:E):Prop:=
 ∃b,X.aD (e,b)=i∧∃p∈S,(e,b)∈X.jS i p
include aM in
lemma fl(i:D)(S:Finset P)(e:E):
  e∈av X i S↔
   dL X i S e∧dL X i (X.eR (X.ai i)\S) e:=by
 constructor
 ·intro he
  obtain⟨⟨f,b⟩,hf,rfl⟩:=mem_image.mp he
  obtain⟨hi,left,right⟩:=(mem_filter.mp hf).2
  exact⟨⟨b,hi,left⟩,⟨b,hi,right⟩⟩
 ·rintro⟨⟨b,hb,left⟩,⟨c,hc,right⟩⟩
  obtain rfl:=iM X aM (hb.trans hc.symm)
  exact mem_image.mpr ⟨(e,_),mem_filter.mpr ⟨mem_univ _,hb,left,right⟩,rfl⟩
include aM in
lemma nL(i:D)(S:Finset P):
  Set.InjOn Prod.fst (↑(X.jv i S):Set (E×Bool)):=by
 rintro⟨e,b⟩ he ⟨f,c⟩ hf eq
 change e=f at eq
 subst f
 have dc:=(mem_filter.mp he).2.1.trans (mem_filter.mp hf).2.1.symm
 exact Prod.ext rfl (iM X aM dc)
include aM in
lemma oC (i:D)(S:Finset P):
  (av X i S).card=(X.jv i S).card:=
 card_image_of_injOn (nL X aM i S)
end aa
namespace aa
open Finset ab.ba
abbrev fm:=ℕ→ℕ×ℕ
def lS(p:fm):Prop:=∀d,(p d).2≤(p d).1
def gg(a b:ℕ×ℕ):Prop:=
 a.1<b.1∨(a.1=b.1∧b.2<a.2)
def qJ(M:ℕ)(p q:fm):Prop:=
 ∃d∈Icc 1 M,(∀t∈Icc 1 M,d<t→p t=q t)∧gg (p d) (q d)
def mh(M:ℕ)(S:Set fm)(q:fm):Prop:=
 ∀p∈S,¬qJ M p q
private lemma j4{α:Type*}(S:Set α)(hS:S.Nonempty)(f:α→ℕ):
  ∃p∈S,∀q∈S,f p≤f q:=by
 classical
 have ye:∃n,∃p∈S,f p=n:=by
  obtain⟨p,hp⟩:=hS
  exact⟨f p,p,hp,rfl⟩
 obtain⟨p,hp,eq⟩:=Nat.find_spec ye
 refine⟨p,hp,fun q hq=> ?_⟩
 rw[eq]
 exact Nat.find_min' ye ⟨q,hq,rfl⟩
private lemma uu(S:Set fm)(hS:S.Nonempty)
  (pZ:∀p∈S,lS p)(d:ℕ):
  ∃p∈S,∀q∈S,¬gg (q d) (p d):=by
 obtain⟨a,ha,ma⟩:=j4 S hS (fun p=>(p d).1)
 let T:={p∈S | (p d).1=(a d).1}
 obtain⟨b,hb,mb⟩:=j4 T ⟨a,ha,rfl⟩ (fun p=>(p d).1-(p d).2)
 refine⟨b,hb.1,?_⟩
 intro q hq lt
 rcases lt with l|⟨e,l⟩
 ·exact(ma q hq).not_gt (l.trans_eq hb.2)
 ·have:=mb q ⟨hq,e.trans hb.2⟩
  have:=pZ q hq d
  omega
lemma oD(M:ℕ)(S:Set fm)(hS:S.Nonempty)
  (pZ:∀p∈S,lS p):∃p∈S,mh M S p:=by
 induction M generalizing S with
 | zero=>
  obtain⟨p,hp⟩:=hS
  refine⟨p,hp,?_⟩
  rintro q _ ⟨d,hd,_⟩
  simp at hd
 | succ M ih=>
  obtain⟨p,hp,rp⟩:=uu S hS pZ (M+1)
  let T:={q∈S | q (M+1)=p (M+1)}
  obtain⟨q,hq,mq⟩:=ih T ⟨p,hp,rfl⟩ (fun q h=>pZ q h.1)
  refine⟨q,hq.1,?_⟩
  rintro r hr ⟨d,hd,wT,lt⟩
  obtain⟨dl,du⟩:=mem_Icc.mp hd
  by_cases h:d=M+1
  ·subst d
   rw[hq.2]at lt
   exact rp r hr lt
  ·have eq:=wT (M+1) (mem_Icc.mpr ⟨by omega,le_rfl⟩) (by omega)
   refine mq r ⟨hr,eq.trans hq.2⟩ ⟨d,mem_Icc.mpr ⟨dl,by omega⟩,?_,lt⟩
   intro e he
   exact wT e (mem_Icc.mpr ⟨(mem_Icc.mp he).1,Nat.le_succ_of_le (mem_Icc.mp he).2⟩)
lemma oE{α:Type*}(S:Set α)(hS:S.Nonempty)
  (p:α→fm)(bZ:α→ℕ)(pZ:∀x∈S,lS (p x)):
  ∃x∈S,mh (bZ x) (p '' {y∈S | bZ y≤bZ x}) (p x):=by
 obtain⟨a,ha,ma⟩:=j4 S hS bZ
 let T:={y∈S | bZ y≤bZ a}
 obtain⟨_,⟨x,hx,rfl⟩,fi⟩:=oD (bZ a) (p '' T)
  ⟨p a,a,⟨ha,le_rfl⟩,rfl⟩ (by rintro _ ⟨y,hy,rfl⟩;exact pZ y hy.1)
 refine⟨x,hx.1,?_⟩
 rw[le_antisymm hx.2 (ma x hx.1)]
 exact fi
lemma j5{M d:ℕ}{p q:fm}(hd:d∈Icc 1 M)
  (tail:∀t,d≤t→p t=q t∨gg (p t) (q t))
  (u8:gg (p d) (q d)):qJ M p q:=by
 let T:=(Icc 1 M).filter fun t=>p t≠q t
 have y9:d∈T:=by
  refine mem_filter.mpr ⟨hd,?_⟩
  intro he
  rw[he]at u8
  simp[gg]at u8
 let u:=T.max' ⟨d,y9⟩
 have hu:u∈T:=T.max'_mem _
 obtain⟨zL,ne⟩:=mem_filter.mp hu
 refine⟨u,zL,?_,(tail u (T.le_max' d y9)).resolve_left ne⟩
 intro t ht zM
 by_contra hn
 exact zM.not_ge (T.le_max' _ (mem_filter.mpr ⟨ht,hn⟩))
variable{D A V E J P:Type*}(X:aT D A V E J P)
variable[Fintype A]
def dQ(n:ℕ):ℕ:=if 0<n then 1 else 0
def eC (d:ℕ):ℕ×ℕ:=
 (X.l6 d,∑a,dQ (X.af a d).card)
lemma mV(d:ℕ):
  (eC X d).2=(univ.filter fun a=>0<(X.af a d).card).card:=by
 rw[card_filter]
 rfl
lemma px:lS (eC X):=by
 intro d
 apply sum_le_sum
 intro a _
 unfold dQ
 split<;>omega
variable{M:ℕ}{S:Set fm}
variable[DecidableEq A]
def fo(a:A)(d n:ℕ):ℕ×ℕ:=
 (n+∑b∈univ.erase a,(X.af b d).card,
   dQ n+∑b∈univ.erase a,dQ (X.af b d).card)
lemma jd(a:A)(d:ℕ):
  eC X d=fo X a d (X.af a d).card:=by
 unfold fo eC aT.l6
 rw[add_sum_erase univ (fun b=>(X.af b d).card) (mem_univ a),
  add_sum_erase univ (fun b=>dQ (X.af b d).card) (mem_univ a)]
section kS
variable[DecidableEq D]
def gh(H:Finset D)(i:D)(d:ℕ):ℕ×ℕ:=
 fo X (X.ai i) d (X.fP H d)
lemma oF{d:ℕ}(hd:d∈Icc 1 M){H:Finset D}{i:D}
  (hi:i∈H)(m8:∀x∈H,x≠i→∀y,X.Adj d x y→y∈H)
  (jb:∃j∈H,X.Adj d i j):
  qJ M (gh X H i) (eC X):=by
 apply j5 hd
 ·intro t ht
  have le:X.fP H t≤(X.af (X.ai i) t).card:=by
   rw[X.gU hi ht m8]
   exact card_le_card (filter_subset _ _)
  rw[gh,jd X (X.ai i)]
  rcases le.eq_or_lt with he|hl
  ·exact .inl (congrArg (fo X (X.ai i) t) he)
  ·exact .inr (.inl (Nat.add_lt_add_right hl _))
 ·rw[gh,jd X (X.ai i),X.gU hi le_rfl m8]
  left
  apply Nat.add_lt_add_right
  apply card_lt_card
  obtain⟨j,hj,p,hp,rfl⟩:=jb
  exact filter_ssubset.mpr ⟨p,hp,fun no=>no hj⟩
lemma qK(u9:mh M S (eC X))
  (p0:∀i H,i∈H→X.dG i∉H→ gh X H i∈S):
  X.bT M:=by
 intro i H hi ho d hd m8 jb
 exact u9 _ (p0 i H hi ho) (oF X hd hi m8 jb)
end kS
section xT
variable[DecidableEq P]
def fq(a:A)(H:Finset P)(q d:ℕ):ℕ×ℕ:=
 let b:=if 0<q∧d≤q then 1 else 0
 let s:=(X.af a d∩H).card
 let t:=(X.af a d\H).card
 (X.l6 d+2*b,dQ (s+b)+dQ (t+b)+
   ∑a'∈univ.erase a,dQ (X.af a' d).card)
lemma oG(a:A)(H:Finset P){q d:ℕ}(hq:q<d):
  fq X a H q d=((eC X d).1,(eC X d).2+
   if 0<(X.af a d∩H).card∧0<(X.af a d\H).card then 1 else 0):=by
 have hb:¬(0<q∧d≤q):=fun h=>hq.not_ge h.2
 simp only[fq,if_neg hb,Nat.mul_zero,Nat.add_zero]
 apply Prod.ext
 ·rfl
 ·rw[jd X a d]
  simp only[fo,dQ]
  have:=card_inter_add_card_sdiff (X.af a d) H
  split_ifs<;>omega
lemma oH{d q:ℕ}(a:A)(H:Finset P)(hd:d∈Icc 1 M)
  (hq:q<d)(hs:(X.af a d∩H).Nonempty)
  (ht:(X.af a d\H).Nonempty):
  qJ M (fq X a H q) (eC X):=by
 apply j5 hd
 ·intro t h
  rw[oG X a H (hq.trans_le h)]
  split
  ·exact .inr (.inr ⟨rfl,Nat.lt_succ_self _⟩)
  ·exact .inl rfl
 ·rw[oG X a H hq,if_pos (And.intro (card_pos.mpr hs) (card_pos.mpr ht))]
  exact .inr ⟨rfl,Nat.lt_succ_self _⟩
variable[DecidableEq D][Fintype E][DecidableEq E]
lemma vb(u9:mh M S (eC X))
  (split:∀i H,H⊆X.eR (X.ai i)→H.Nonempty→(X.eR (X.ai i)\H).Nonempty→
    (X.jv i H).card≤M→fq X (X.ai i) H (X.jv i H).card∈S):
  X.ds M:=by
 intro i H sub ne oI le d hd hq hs ht
 exact u9 _ (split i H sub ne oI le) (oH X _ _ hd hq hs ht)
end xT
end aa
namespace aa
open Topology ab.Topology ab.ba ab.cr
open Finset
structure ak where
 a2:aY.{u}
 b3:aY.{u}
 sf:CWComplex.Finite a2.ag
 sc:ConnectedSpace a2.ag
 tf:CWComplex.Finite b3.ag
 f:C(a2.ag,b3.ag)
 b7:Function.Surjective f
 bt:ℕ
 aA:ℕ
 aJ:ℕ
 a1:ℕ
 aR:ℕ
 af:ℕ
 X:aT (Fin bt) (Fin aA) (Fin aJ) (Fin a1) (Fin aR) (Fin af)
 W:X.bU
 gG:∀p,X.dd (W.au (W.next p)) (W.next p)=X.dG (W.au p)
 aj:rP X W
 cj:∀j,0<X.k j
 iN:¬f.Nullhomotopic→Function.Surjective X.aI
 ed:Fin aJ≃RelCWComplex.cell a2.ag 0
namespace ak
def cn(m:ak):fm:=eC m.X
def bZ(m:ak):ℕ:=univ.sup m.X.k
lemma bound(m:ak)(j:Fin m.aR):m.X.k j≤ m.bZ:=
 le_sup (f:=m.X.k) (mem_univ j)
def wU(m:ak):Prop:=
 ∃x:m.a2.ag,¬fK (FundamentalGroup m.a2.ag x)
def bI(m:ak):Prop:=¬m.f.Nullhomotopic
noncomputable def eU(m:ak)(i:Fin m.aJ):m.a2.ag:=
 letI:=m.a2.cN
 (aC.point (X:=m.a2.ag) (m.ed i)).val
lemma je(m:ak):Nonempty (Fin m.aJ):=by
 obtain⟨x⟩:=m.sc.toNonempty
 let:=m.a2.cN
 obtain⟨v⟩:=aC.jy (X:=m.a2.ag) m.a2.pj x
 exact⟨m.ed.symm v⟩
lemma cx(A:aY)(h:CWComplex.Finite A.ag):
  letI:=A.cN
  CWComplex.Finite (Set.univ:Set A.ag):=by
 let:=A.cN
 apply CWComplex.finite_of_finite_cells
 exact CWComplex.finite_cells_of_finite (C:=A.ag) (finite:=h)
end ak
end aa
namespace aa
open Topology ab.Topology
namespace ak
def iO(m n:ak.{u}):Prop:=
 ∃(e:ContinuousMap.HomotopyEquiv n.a2.ag m.a2.ag)
  (r:C(n.b3.ag,m.b3.ag)),(m.f.comp e.toFun).Homotopic (r.comp n.f)
lemma iO.xe{m n:ak.{u}}(h:iO m n)
  (z:m.wU)(cB:m.bI):n.wU∧n.bI:=by
 obtain⟨e,r,qI⟩:=h
 obtain⟨x,hx⟩:=z
 exact⟨⟨_,eA e.symm x hx⟩,eT e r qI cB⟩
end ak
end aa
namespace aa
open Set Topology ab.Topology
open scoped unitInterval
namespace kW
structure eO(X:Type u)[TopologicalSpace X](R:X→X→Prop)where
 aU:Type u
 [rp:TopologicalSpace aU]
 [me:CompactSpace aU]
 [iK:T2Space aU]
 dr:C(X,aU)
 aQ:IsQuotientMap dr
 j6:∀x y,dr x=dr y↔R x y
instance eO.iT{X:Type u}[TopologicalSpace X]{R:X→X→Prop}(A:eO X R):TopologicalSpace A.aU:=A.rp
instance eO.iC{X:Type u}[TopologicalSpace X]{R:X→X→Prop}(A:eO X R):CompactSpace A.aU:=A.me
instance eO.iH{X:Type u}[TopologicalSpace X]{R:X→X→Prop}(A:eO X R):T2Space A.aU:=A.iK
variable{X:Type u}{Y:Type v}[TopologicalSpace X][TopologicalSpace Y]
lemma rQ[CompactSpace X][T2Space X]{q:C(X,Y)}
  (hq:IsQuotientMap q)(vM:IsClosed {z:X×X | q z.1=q z.2}):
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
  exact((vM.inter (hS.preimage continuous_fst)).isCompact.image continuous_snd).isClosed
 have j6 (y:Y):IsClosed {x | q x=y}:=by
  obtain⟨x,rfl⟩:=hq.surjective y
  exact vM.preimage (continuous_id.prodMk (continuous_const (y:=x)))
 apply(t2Space_iff Y).mpr
 intro y z ne
 have yj:Disjoint {x | q x=y} {x | q x=z}:=
  Set.disjoint_left.mpr fun _ hy hz=>ne (Eq.trans (Eq.symm hy) hz)
 obtain⟨U,V,hu,hv,sy,sz,d⟩:=normal_separation (j6 y) (j6 z) yj
 refine⟨(q '' Uᶜ)ᶜ,(q '' Vᶜ)ᶜ,(closed _ hu.isClosed_compl).isOpen_compl,
  (closed _ hv.isClosed_compl).isOpen_compl,?_,?_,Set.disjoint_left.mpr ?_⟩
 ·rintro⟨x,hx,he⟩
  exact hx (sy he)
 ·rintro⟨x,hx,he⟩
  exact hx (sz he)
 ·intro w hw uh
  obtain⟨x,rfl⟩:=hq.surjective w
  exact Set.disjoint_left.mp d
   (show x∈U from Classical.byContradiction fun hn=>hw ⟨x,hn,rfl⟩)
   (show x∈V from Classical.byContradiction fun hn=>uh ⟨x,hn,rfl⟩)
def lD[CompactSpace X][T2Space X](R:X→X→Prop)
  (ng:Equivalence R)(closed:IsClosed {z:X×X | R z.1 z.2}):
  eO X R:=by
 let s:Setoid X:=⟨R,ng⟩
 let q:C(X,Quotient s):=⟨Quotient.mk s,continuous_quotient_mk'⟩
 have hq:IsQuotientMap q:=isQuotientMap_quotient_mk'
 have eq (x y:X):q x=q y↔R x y:=Quotient.eq
 letI:CompactSpace (Quotient s):=hq.surjective.compactSpace q.continuous
 letI:T2Space (Quotient s):=rQ hq (by simpa only[eq]using closed)
 exact{aU:=Quotient s,dr:=q,aQ:=hq,j6:=eq}
end kW
end aa
namespace aa.ak
open Topology ab.Topology ab.ba
open cC.ah.aL
open scoped unitInterval
variable{m:ak.{u}}
structure d4(m:ak.{u})where
 af:Fin m.aR→List (Fin m.af)
 aw:∀j p,p∈af j↔m.X.aw p=j
 unique:∀j,(af j).Nodup
 aj:ay m.b3.ag (Fin m.aR) 2
 bJ:aK.we aj
  (fun j=>bH m.X ((af j).map m.W.au))
 trace:∀j t,bJ.dU j t=bJ.pt∨
  ∃p∈af j,∃s:I,bJ.b.edge (m.X.ai (m.W.au p)) s=bJ.dU j t
 cU:bd.{u} (fun j=>bH m.X ((af j).map m.W.au))
end aa.ak
namespace aa.aC
open Set Metric Topology ab.Topology ab.cX
open scoped unitInterval
open RelCWComplex aK
variable{X:Type*}[TopologicalSpace X][T2Space X][CWComplex (univ:Set X)]
variable(hd:e7 (univ:Set X))(e:edge X)(h:∀j:cell (univ:Set X) 2,Disjoint (cellFrontier 2 j) (openCell 1 e))
private def c2(t:I):aO 1:=aP.eM (fun _:Fin 1=>t)
private lemma jf(t:I):bB.time (c2 t)=t:=
 congrFun (aP.dC (fun _:Fin 1=>t)) 0
private lemma gY{t:I}(ht:¬(t=0∨t=1)):
  (c2 t).val∈ball 0 1:=by
 rw[mem_ball]
 apply lt_of_le_of_ne (mem_closedBall.mp (c2 t).property)
 intro eq
 have he:=bB.es (c2 t) eq
 rw[jf]at he
 exact ht he
lemma bb(t:I):
  (aS e t).val∉openCell 1 e↔t=0∨t=1:=by
 constructor
 ·intro hn
  by_contra ht
  exact hn ⟨(c2 t).val,gY ht,rfl⟩
 ·intro ht
  have hb:(c2 t).val∈sphere 0 1:=aP.eo ⟨0,ht⟩
  exact(disjoint_skeletonLT_openCell (j:=e) le_rfl).notMem_of_mem_left
   (cellFrontier_subset_skeletonLT 1 e ⟨(c2 t).val,hb,rfl⟩)
lemma lE:Set.range ((cq (aX X)).comp (aS e))=closedCell 1 e:=by
 apply Subset.antisymm
 ·rintro _ ⟨t,rfl⟩
  exact⟨(c2 t).val,(c2 t).property,rfl⟩
 ·rintro _ ⟨v,hv,rfl⟩
  let z:aO 1:=⟨v,hv⟩
  refine⟨bB.time z,?_⟩
  have he:c2 (bB.time z)=z:=bB.d3 (jf _)
  exact congrArg (fun u:aO 1=>RelCWComplex.map 1 e u.val) he
lemma gI(s t:I)(he:(aS e s).val=(aS e t).val):
  s=t∨(s=0∨s=1)∧(t=0∨t=1):=by
 by_cases hs:s=0∨s=1
 ·refine .inr ⟨hs,(bb e t).mp ?_⟩
  rw[←he]
  exact(bb e s).mpr hs
 have ht:¬(t=0∨t=1):=by
  rw[←bb e t,←he,bb e s]
  exact hs
 have eq:c2 s=c2 t:=by
  refine Subtype.ext ((RelCWComplex.map 1 e).injOn ?_ ?_ he)
  ·rw[source_eq]
   exact gY hs
  ·rw[source_eq]
   exact gY ht
 exact .inl ((jf s).symm.trans ((congrArg bB.time eq).trans (jf t)))
end aa.aC
namespace aa.aC
open Set Metric Topology ab.Topology ab.cX aa.aK
open scoped unitInterval
variable{X:Type*}[TopologicalSpace X][T2Space X][CWComplex (univ:Set X)]
def p3(b:Bool):I≃ₜ I:=
 if b then Homeomorph.refl I else unitInterval.symmHomeomorph
def fu(e:edge X)(b:Bool):C(I,X):=
 ((cq (aX X)).comp (aS e)).comp ⟨p3 b,(p3 b).continuous⟩
@[simp] lemma vQ (e : edge X) (t : I) :
  fu e true t=(aS e t).val:=rfl
@[simp] lemma vc (e : edge X) (t : I) :
  fu e false t=(aS e (unitInterval.symm t)).val:=rfl
open RelCWComplex
lemma py(e:edge X)(b:Bool)(t:I):
  fu e (!b) t=fu e b (unitInterval.symm t):=by
 cases b<;>simp
lemma iP(e:edge X)(b:Bool):
  fu e (!b) 0=fu e b 1:=by
 rw[py,unitInterval.symm_zero]
end aa.aC
namespace aa.ak
open Topology ab.Topology
open scoped unitInterval
abbrev pz (m:ak):=Fin m.a1×Bool
def a6(m:ak)(edge:Fin m.a1≃RelCWComplex.cell m.a2.ag 1)
  (a:m.pz):C(I,m.a2.ag):=
 letI:=m.a2.cN
 aC.fu (X:=m.a2.ag) (edge a.1) a.2
structure lF(m:ak.{u})where
 edge:Fin m.a1≃RelCWComplex.cell m.a2.ag 1
 aD:Fin m.bt→C(I,m.b3.ag)
 dx:∀a,m.a6 edge a 0=m.eU (m.X.aI a)
 bA:∀a t,m.f (m.a6 edge a t)=aD (m.X.aD a) t
 mW:letI:=m.a2.cN
  ∀(j:RelCWComplex.cell (Set.univ:Set m.a2.ag) 2) (e:Fin m.a1),
  ¬Disjoint (RelCWComplex.cellFrontier 2 j) (RelCWComplex.openCell (C:=(Set.univ:Set m.a2.ag)) 1 (edge e))→
   m.aj.lr e
end aa.ak
namespace aa
structure bE{J R:Type*}(w:J→List R)(aw:R→J)where
 next:R→R
 gL:∀j p,p∈w j↔aw p=j
 bq:∀j,∃p,aw p=j
 c9:∀p,aw (next p)=aw p
 gr:∀p q,aw p=aw q→∃n:ℕ,next^[n] p=q
 order:∀j p (u v:List R),w j=u++p::v→next p=(v++u).getLast?.getD p
namespace bE
variable{J R:Type*}{w:J→List R}{aw:R→J}(C:bE w aw)
lemma uv:Function.Bijective C.next:=by
 constructor
 ·intro p q eq
  obtain⟨i,hi⟩:=C.gr (C.next p) p (C.c9 p)
  obtain⟨k,hk⟩:=C.gr (C.next q) q (C.c9 q)
  rw[eq]at hi
  have xg:C.next^[i+1] (C.next q)=C.next q:=by
   rw[Nat.add_comm,Function.iterate_add_apply,hi]
   exact eq
  calc
   p=C.next^[i+1] q:=by rw[Function.iterate_add_apply,Function.iterate_one,hi]
   _=C.next^[i+1] (C.next^[k] (C.next q)):=by rw[hk]
   _=q:=by rw[←Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,xg,hk]
 ·intro p
  obtain⟨i,hi⟩:=C.gr (C.next p) p (C.c9 p)
  exact⟨C.next^[i] p,(Function.iterate_succ_apply' C.next i p).symm.trans hi⟩
lemma fv{p q:R}{u v:List R}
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
lemma iQ(j:J)(p:R)(u v:List R)(aW:w j=u++p::v):
  (∃x,u=x++[C.next p])∨(u=[]∧∃x,p::v=x++[C.next p]):=
 fv (C.order j p u v aW)
lemma iB(j:J)(p:R)(nM:aw p=j):
  (∃x y,w j=x++C.next p::p::y)∨(∃x,w j=p::x++[C.next p])∨
  (w j=[p]∧C.next p=p):=by
 obtain⟨u,v,aW⟩:=List.append_of_mem ((C.gL j p).mpr nM)
 rcases C.iQ j p u v aW with⟨x,hx⟩|⟨rfl,x,hx⟩
 ·exact .inl ⟨x,v,by rw[aW,hx,List.append_assoc];rfl⟩
 ·cases x with
  | nil=>
   obtain⟨hp,rfl⟩:=List.cons.inj hx
   exact .inr (.inr ⟨aW,hp.symm⟩)
  | cons a t=>
   obtain⟨rfl,_⟩:=List.cons.inj hx
   exact .inr (.inl ⟨t,aW.trans hx⟩)
lemma qL(p:R)(u v x y:List R)(hd:(u++p::v).Nodup)
  (he:u++p::v=x++p::y):u=x∧v=y:=by
 classical
 have cj (s t:List R) (h:(s++p::t).Nodup):
   (s++p::t).idxOf p=s.length:=by
  have xh:p∉s:=fun hp=>
   (List.nodup_append.mp h).2.2 p hp p List.mem_cons_self rfl
  simp[List.idxOf_append_of_notMem xh]
 have za:=cj u v hd
 rw[he,cj x y (he▸hd)]at za
 obtain⟨eq,h⟩:=List.append_inj he za.symm
 exact⟨eq,(List.cons.inj h).2⟩
private lemma b2(l:List R)(f:R→R)
  (order:∀p u v,l=u++p::v→f p=(v++u).getLast?.getD p)
  (p q:R)(u b v:List R)(aW:l=u++p::b++q::v):
  f^[b.length+1] q=p:=by
 have gd (x y:R) (s t:List R) (h:l=s++x::y::t):f y=x:=by
  have he:=order y (s++[x]) t (by rw[List.append_assoc];exact h)
  rwa[←List.append_assoc,List.getLast?_concat]at he
 induction b generalizing p u with
 | nil=>exact gd p q u v (by simpa using aW)
 | cons a b ih=>
  have sub:l=(u++[p])++a::b++q::v:=by
   simpa only[List.append_assoc,List.cons_append,List.nil_append]using aW
  rw[List.length_cons,Function.iterate_succ_apply',ih a (u++[p]) sub]
  exact gd p a u (b++q::v) (by simpa only[List.append_assoc,List.cons_append]using aW)
lemma xU(l:List R)(f:R→R)
  (order:∀p u v,l=u++p::v→f p=(v++u).getLast?.getD p)
  (p q:R)(hp:p∈l)(hq:q∈l):∃n:ℕ,f^[n] p=q:=by
 cases l with
 | nil=>simp at hp
 | cons a l=>
  obtain⟨i,hi⟩:∃i:ℕ,f^[i] p=a:=by
   rcases List.mem_cons.mp hp with he|ht
   ·exact⟨0,he⟩
   obtain⟨u,v,hu⟩:=List.append_of_mem ht
   exact⟨_,b2 _ f order a p [] u v (by rw[hu];rfl)⟩
  obtain⟨x,hx⟩:∃x,a::l=x++[f a]:=by
   rcases fv (order a [] l rfl)with⟨x,h⟩|⟨_,x,h⟩
   ·simp at h
   ·exact⟨x,h⟩
  obtain⟨k,hk⟩:∃k:ℕ,f^[k] (f a)=q:=by
   rw[hx]at hq
   rcases List.mem_append.mp hq with hq|he
   ·obtain⟨u,v,hu⟩:=List.append_of_mem hq
    exact⟨_,b2 _ f order q (f a) u v [] (by rw[hx,hu])⟩
   ·exact⟨0,(List.mem_singleton.mp he).symm⟩
  exact⟨k+(i+1),by rw[Function.iterate_add_apply,Function.iterate_succ_apply',hi,hk]⟩
noncomputable def ni(w:J→List R)(aw:R→J)
  (hw:∀j p,p∈w j↔aw p=j)(hn:∀j,(w j).Nodup)
  (mN:∀j,w j≠[]):bE w aw:=by
 have split (p:R):∃t:List R×List R,w (aw p)=t.1++p::t.2:=by
  obtain⟨u,v,h⟩:=List.append_of_mem ((hw (aw p) p).mpr rfl)
  exact⟨(u,v),h⟩
 let uQ (p:R):=Classical.choose (split p)
 have hc (p:R):w (aw p)=(uQ p).1++p::(uQ p).2:=
  Classical.choose_spec (split p)
 let f (p:R):=((uQ p).2++(uQ p).1).getLast?.getD p
 have order (j:J) (p:R) (u v:List R) (h:w j=u++p::v):
   f p=(v++u).getLast?.getD p:=by
  have ho:=(hw j p).mp (by simp[h])
  subst j
  obtain⟨yK,yL⟩:=qL p _ _ u v ((hc p)▸hn (aw p)) ((hc p).symm.trans h)
  unfold f
  rw[yK,yL]
 refine⟨f,hw,?_,?_,?_,order⟩
 ·intro j
  obtain⟨p,hp⟩:=List.exists_mem_of_ne_nil _ (mN j)
  exact⟨p,(hw j p).mp hp⟩
 ·intro p
  apply(hw (aw p) (f p)).mp
  obtain⟨u,v,h⟩:=List.append_of_mem ((hw (aw p) p).mpr rfl)
  rcases fv (order _ p u v h)with⟨x,hx⟩|⟨rfl,x,hx⟩
  ·rw[h,hx]
   exact List.mem_append.mpr (.inl (by simp))
  ·rw[h,List.nil_append,hx]
   simp
 ·intro p q eq
  exact xU _ f (order (aw p)) p q ((hw _ _).mpr rfl) ((hw _ _).mpr eq.symm)
end bE
end aa
namespace aa.ak
open Topology ab.Topology cC.ah.aN
open scoped unitInterval
def bC (m:ak.{u})(j:RelCWComplex.cell m.a2.ag 2)(z:aO 2):
  m.a2.ag:=
 letI:=m.a2.cN
 RelCWComplex.map (C:=(Set.univ:Set m.a2.ag)) 2 j z.val
structure al(m:ak.{u})where
 a2:lF m
 b3:d4 m
 face:(Σ j:Fin m.aR,Fin (m.X.k j))≃RelCWComplex.cell m.a2.ag 2
 bQ:∀i t,a2.aD i t=(b3.bJ.b.edge (m.X.ai i)
  (if(m.X.ao i).2 then t else unitInterval.symm t)).val
 lu:∀j z,m.f (m.bC (face j) z)=b3.aj.an j.1 z
 order:∀(j:Fin m.aR) (p:Fin m.af) (u v:List (Fin m.af)),
  b3.af j=u++p::v→m.W.next p=(v++u).getLast?.getD p
 a3:∀(j:Fin m.aR) (k:Fin (m.X.k j)) (p:Fin m.af)
  (u v:List (Fin m.af)),b3.af j=u++p::v→∀t s:I,
  (s:ℝ)*((b3.af j).length:ℝ)=(v.length:ℝ)+(t:ℝ)→
  m.bC (face ⟨j,k⟩) (aK.aB s 0)=m.a6 a2.edge (m.aj.bL p k.val) t
 bV:∀j u v,u=0∨u=1∨v=1→
  m.bC (face j) (aK.aB u v)=m.bC (face j) (aK.aB 0 0)
def lG(m:ak.{u}):Prop:=Nonempty (al m)
namespace al
open ab.Topology.aY.SI
variable{m:ak.{u}}(P:al m)
def bD:bE P.b3.af m.X.aw:=
 ⟨m.W.next,P.b3.aw,m.W.bq,m.W.c9,m.W.gr,P.order⟩
lemma et(j:Fin m.aR):P.b3.af j≠[]:=by
 obtain⟨a,h⟩:=m.W.bq j
 exact List.ne_nil_of_mem ((P.b3.aw j a).mpr h)
lemma mi(cB:m.bI)(v:Fin m.aJ):m.f (m.eU v)=P.b3.bJ.pt.val:=by
 obtain⟨a,rfl⟩:=m.iN cB v
 rw[←P.a2.dx,P.a2.bA,P.bQ]
 cases (m.X.ao (m.X.aD a)).2<;>simp
def cv(P:al m)(a:m.pz)(t:I):aC.aX m.a2.ag:=
 aC.aS (X:=m.a2.ag) (P.a2.edge a.1) (if a.2 then t else unitInterval.symm t)
lemma eu(P:al m)(a:m.pz)(t:I):
  (cv P a t).val=m.a6 P.a2.edge a t:=by
 rcases a with⟨i,_|_⟩<;>rfl
lemma gZ{α:Type*}(l:List α)(hl:l≠[])(x:ℝ)(hx:0≤x)
  (xV:x≤l.length):
  ∃(p:α) (u v:List α) (t:I),l=u++p::v∧x=(v.length:ℝ)+t:=by
 induction l with
 | nil=>exact(hl rfl).elim
 | cons p v ih=>
  by_cases h:(v.length:ℝ)≤x
  ·have h':x≤(v.length:ℝ)+1:=by
    simpa only[List.length_cons,Nat.cast_add,Nat.cast_one]using xV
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
open Set Metric Topology ab.Topology cC.ah.aN
open scoped unitInterval
open ab.Topology.aY.SI
variable{m:ak.{u}}
private lemma mj{X:Type*}[TopologicalSpace X][T2Space X]
  [CWComplex (univ:Set X)]{a b:aC.edge X}{x:X}
  (hc:x∈RelCWComplex.closedCell 1 a)(ho:x∈RelCWComplex.openCell 1 b):
  a=b:=by
 obtain⟨z,hz,rfl⟩:=hc
 rcases (mem_closedBall.mp hz).lt_or_eq with hi|hb
 ·by_contra hn
  exact(RelCWComplex.disjoint_openCell_of_ne (C:=(univ:Set X)) (by simp[hn]:
   (⟨1,a⟩:Σ n,RelCWComplex.cell (univ:Set X) n)≠⟨1,b⟩)).notMem_of_mem_left
   ⟨z,hi,rfl⟩ ho
 ·have fD:=RelCWComplex.cellFrontier_subset_skeletonLT 1 a ⟨z,hb,rfl⟩
  exact((RelCWComplex.disjoint_skeletonLT_openCell (j:=b) le_rfl).notMem_of_mem_left
   fD ho).elim
lemma kJ(edge:Fin m.a1≃RelCWComplex.cell m.a2.ag 1)
  (a:m.pz)(t:I):
  m.a6 edge a t∈RelCWComplex.closedCell (C:=(univ:Set m.a2.ag)) 1 (edge a.1):=by
 rw[←aC.lE (X:=m.a2.ag)]
 rcases a with⟨i,_|_⟩
 ·exact⟨unitInterval.symm t,rfl⟩
 ·exact⟨t,rfl⟩
lemma lH(T:d4 m)
  (edge:Fin m.a1≃RelCWComplex.cell m.a2.ag 1)
  (face:(Σ j:Fin m.aR,Fin (m.X.k j))≃RelCWComplex.cell m.a2.ag 2)
  (a3:∀(j:Fin m.aR) (k:Fin (m.X.k j)) (p:Fin m.af)
    (u v:List (Fin m.af)),T.af j=u++p::v→∀t s:I,
    (s:ℝ)*((T.af j).length:ℝ)=(v.length:ℝ)+(t:ℝ)→
    m.bC (face ⟨j,k⟩) (aK.aB s 0)=m.a6 edge (m.aj.bL p k.val) t)
  (bV:∀j u v,u=0∨u=1∨v=1→
    m.bC (face j) (aK.aB u v)=m.bC (face j) (aK.aB 0 0)):
  letI:=m.a2.cN
  ∀(j:RelCWComplex.cell (univ:Set m.a2.ag) 2) (e:Fin m.a1),
   ¬Disjoint (RelCWComplex.cellFrontier 2 j)
      (RelCWComplex.openCell (C:=(univ:Set m.a2.ag)) 1 (edge e))→
   m.aj.lr e:=by
 intro j e h
 obtain⟨⟨i,k⟩,rfl⟩:=face.surjective j
 obtain⟨x,⟨w,hw,rfl⟩,ho⟩:=Set.not_disjoint_iff.mp h
 let z:aO 2:=⟨w,sphere_subset_closedBall hw⟩
 have hz: ‖z.val‖ =1:=by rwa[mem_sphere,dist_zero_right]at hw
 have wh:∃s:I,m.bC (face ⟨i,k⟩) z=m.bC (face ⟨i,k⟩) (aK.aB s 0):=by
  rcases aK.bz z hz with h0|hs
  ·exact⟨aK.U z,by rw[←h0,aK.bg]⟩
  ·exact⟨0,by rw[←aK.bg z];exact bV _ _ _ hs⟩
 obtain⟨s,hs⟩:=wh
 have ne:T.af i≠[]:=by
  obtain⟨p,hp⟩:=m.W.bq i
  exact List.ne_nil_of_mem ((T.aw i p).mpr hp)
 have hn:0≤((T.af i).length:ℝ):=Nat.cast_nonneg _
 obtain⟨p,u,v,t,aW,time⟩:=al.gZ _ ne _ (mul_nonneg s.property.1 hn)
  (mul_le_of_le_one_left hn s.property.2)
 have nM:=(T.aw i p).mp (by simp[aW])
 refine⟨p,k.val,by rw[nM];exact k.isLt,edge.injective ?_⟩
 change m.bC (face ⟨i,k⟩) z∈RelCWComplex.openCell
  (C:=(univ:Set m.a2.ag)) 1 (edge e)at ho
 rw[hs,a3 i k p u v aW t s time]at ho
 exact mj (X:=m.a2.ag)
  (m.kJ edge (m.aj.bL p k.val) t) ho
end aa.ak
namespace aa.aC
open Set Metric Topology ab.Topology ab.cX
open cC.ah.aL
open scoped unitInterval
private lemma fw{X Y:Type*}[TopologicalSpace X][PreconnectedSpace X]
  [TopologicalSpace Y][DiscreteTopology Y](f:C(X,Y))(x y:X):f x=f y:=
 isPreconnected_univ.constant f.continuous.continuousOn (mem_univ x) (mem_univ y)
private lemma qM{Y:Type*}[TopologicalSpace Y][DiscreteTopology Y]
  (f:C(bu.S,Y))(z:bu.S):f (bu.first 0)=f z:=by
 obtain⟨w,rfl⟩:=bu.ps.surjective z
 rcases w with t|t
 ·exact fw (f.comp bu.first) 0 t
 ·rw[bu.tb]
  exact fw (f.comp bu.qF) 0 t
variable{X:Type*}[TopologicalSpace X][T2Space X][CWComplex (univ:Set X)][CWComplex.Finite (univ:Set X)][ConnectedSpace X]
omit [CWComplex.Finite (univ:Set X)]in
lemma oJ(hd:e7 (univ:Set X)){Y:Type*}
  [TopologicalSpace Y][DiscreteTopology Y](l:C(aX X,Y))(x y:aX X):
  l x=l y:=by
 let a:=bc 2 hd
 let d:=fun j=>ContinuousMap.const (aO 2) (l (dB.attach a j (bu.first 0)))
 obtain⟨g,hl,_⟩:=dB.dT a l d (fun j z hz=>
  qM (l.comp (dB.attach a j)) ⟨z.val,by rw[mem_sphere,dist_zero_right];exact hz⟩)
 exact(hl x).symm.trans ((fw g x.val y.val).trans (hl y))
lemma eD (hd : e7 (univ : Set X)) (e : edge X) (v : aI X) :
  ∃f:edge X,∃b:Bool,fu f b 0=(point v).val:=by
 classical
 by_contra hn
 let:CompactSpace X:=isCompact_univ_iff.mp (ct univ)
 let:Finite (aI X):=RelCWComplex.FiniteType.finite_cell 0
 let V:=fE (univ:Set X) 1
 let:Finite V:=Finite.of_injective (fun x:V=>(cQ x).choose) (by
  intro x y he
  have nV:=(cQ x).choose_spec.trans
   ((congrArg point he).trans (cQ y).choose_spec.symm)
  exact Subtype.ext (congrArg (fun z:aX X=>z.val) nV))
 let p:V:=cL 0 v (cC.ah.aN.cM 0)
 let l:C(V,ℕ):=⟨fun x=>if x=p then 1 else 0,continuous_of_discreteTopology⟩
 let d:=fun _:edge X=>ContinuousMap.const (aO 1) (0:ℕ)
 have gn (f : edge X) (y : bo 1) :
   d f ⟨y.val,sphere_subset_closedBall y.property⟩=l (b1 1 f y):=by
  have ne:b1 1 f y≠p:=by
   intro he
   let z:aO 1:=⟨y.val,sphere_subset_closedBall y.property⟩
   have hz:aP.eM (fun _:Fin 1=>aK.bB.time z)=z:=by
    apply aK.bB.d3
    exact congrFun (aP.dC (fun _:Fin 1=>aK.bB.time z)) 0
   have ht:(aS f (aK.bB.time z)).val=(point v).val:=
    (congrArg (fun w:aO 1=>(cL 1 f w).val) hz).trans
          (congrArg (fun w:V=>w.val) he)
   rcases aK.bB.es z y.property with h|h
   ·rw[h]at ht
    exact hn ⟨f,true,ht⟩
   ·rw[h]at ht
    exact hn ⟨f,false,(iP f true).trans ht⟩
  change 0=if b1 1 f y=p then 1 else 0
  rw[if_neg ne]
 let z:=cC.ah.aN.cM 1
 have hh:=oJ hd (gQ 1 l d gn) (gP 1 p) (cL 1 e z)
 rw[eb,gp]at hh
 simp[l,d]at hh
end aa.aC
namespace aa.oK
open Set Metric Topology ab.Topology
open scoped unitInterval
variable{X Y:Type u}[TopologicalSpace X][CWComplex (univ:Set X)][TopologicalSpace Y][T2Space Y]{q:C(X,Y)}{K:ℕ→Type u}
lemma oL(A:aY.{u})(n:ℕ)(i:RelCWComplex.cell A.ag n)
  (z:Fin n→ℝ)(hz:RelCWComplex.map n i z∈A.ag):
  letI:=A.cN
  (RelCWComplex.map (C:=(univ:Set A.ag)) n i z).val=RelCWComplex.map n i z:=by
 classical
 let:=A.cN
 change(if hv:RelCWComplex.map n i z∈A.ag then
   (⟨RelCWComplex.map n i z,hv⟩:A.ag)
  else⟨_,RelCWComplex.openCell_subset_complex n i (RelCWComplex.map_zero_mem_openCell n i)⟩).val
   =RelCWComplex.map n i z
 rw[dif_pos hz]
end aa.oK
namespace aa.ak.al
open Set Metric Topology ab.Topology cC.ah.aN
open scoped unitInterval
variable{m:ak.{u}}(P:al m)(F:Finset (Fin m.aR))(L:Finset (Fin m.aA))
def an(A:aY.{u})(j:RelCWComplex.cell A.ag 2)(z:aO 2):A.ag:=
 letI:=A.cN
 RelCWComplex.map (C:=(univ:Set A.ag)) 2 j z.val
end aa.ak.al
namespace aa.ak.al
open Set Metric Topology ab.Topology cC.ah.aN
open scoped unitInterval
variable{m:ak.{u}}(P:al m)(F:Finset (Fin m.aR))(L:Finset (Fin m.aA))
lemma mX(A:aY.{u})(j:RelCWComplex.cell A.ag 2):
  Continuous (an A j):=by
 let:=A.cN
 exact continuousOn_iff_continuous_domRestrict.mp
  (RelCWComplex.continuousOn (C:=(univ:Set A.ag)) 2 j)
lemma nj{α:Type*}(l u:List α)(p:α)(v:List α)(aW:l=u++p::v)
  (t:I):∃s:I,(s:ℝ)*(l.length:ℝ)=(v.length:ℝ)+(t:ℝ):=by
 have le:v.length+1≤l.length:=by simp[aW]
 have lt:0<(l.length:ℝ):=by exact_mod_cast(show 0<l.length by omega)
 have bound:(v.length:ℝ)+1≤(l.length:ℝ):=by exact_mod_cast le
 exact⟨⟨(v.length+(t:ℝ))/l.length,div_nonneg (add_nonneg (Nat.cast_nonneg _)
  t.property.1) lt.le,(div_le_one lt).mpr ((add_le_add_right t.property.2 _).trans bound)⟩,
  div_mul_cancel₀ _ lt.ne'⟩
end aa.ak.al
namespace aa
open Set Topology ab.Topology
open scoped unitInterval
open ab.Topology.aY.SI
structure cp(A:aY.{u})(V E:Type)where
 ed:V≃RelCWComplex.cell A.ag 0
 edge:E≃RelCWComplex.cell A.ag 1
namespace cp
variable{A:aY.{u}}{V E:Type}(G:cp A V E)
def point(v:V):A.ag:=(aC.point (X:=A.ag) (G.ed v)).val
def a6(a:E×Bool):C(I,A.ag):=
 aC.fu (X:=A.ag) (G.edge a.1) a.2
def aI(a:E×Bool):V:=
 G.ed.symm (if a.2 then aC.left (X:=A.ag) (G.edge a.1)
  else aC.right (X:=A.ag) (G.edge a.1))
lemma dx(a:E×Bool):G.a6 a 0=G.point (G.aI a):=by
 rcases a with⟨e,b⟩
 unfold a6 point aI
 rw[G.ed.apply_symm_apply]
 cases b<;>simp
 ·exact aC.rO (X:=A.ag) (G.edge e)
 ·exact aC.pX (X:=A.ag) (G.edge e)
lemma bh(a:E×Bool):G.a6 a 1=G.point (G.aI (aV a)):=
 (aC.iP (X:=A.ag) (G.edge a.1) a.2).symm.trans (G.dx (aV a))
lemma ch:Function.Injective G.point:=by
 intro v w he
 apply G.ed.injective
 have gL (i:V):G.point i∈RelCWComplex.openCell (C:=(univ:Set A.ag)) 0 (G.ed i):=
  RelCWComplex.map_zero_mem_openCell (C:=(univ:Set A.ag)) 0 (G.ed i)
 have eq:=RelCWComplex.eq_of_not_disjoint_openCell
  (C:=(univ:Set A.ag)) (Set.not_disjoint_iff.mpr
    ⟨G.point v,gL v,Set.mem_of_eq_of_mem he (gL w)⟩)
 exact eq_of_heq (Sigma.mk.inj eq).2
lemma b7(hf:CWComplex.Finite A.ag)(hc:ConnectedSpace A.ag)(e:E):
  Function.Surjective G.aI:=by
 let:CWComplex.Finite (univ:Set A.ag):=ak.cx A hf
 intro v
 obtain⟨i,b,he⟩:=aC.eD (X:=A.ag) A.pj (G.edge e) (G.ed v)
 obtain⟨a,rfl⟩:=G.edge.surjective i
 exact⟨(a,b),G.ch ((G.dx (a,b)).symm.trans he)⟩
end cp
end aa
namespace aa
open Topology ab.Topology ab.ba
open scoped unitInterval
structure jg(A:aY.{u})(V E D B J R:Type)where
 aX:cp A V E
 gj:D≃B×Bool
 aD:E×Bool→D
 au:R→D
 aw:R→J
 k:J→ℕ
 bh:R→ℕ→E×Bool
 aW:J→List R
 bD:bE aW aw
 aM:∀e b,aD (e,!b)=gj.symm ((gj (aD (e,b))).1,!(gj (aD (e,b))).2)
 bA:∀p t,t<k (aw p)→aD (bh p t)=au p
 aS:∀j,Fin (k j)→I→A.ag
 closed:∀j i,aS j i 1=aS j i 0
 jh:∀j (i:Fin (k j)) p u v,aW j=u++p::v→∀t s:I,
  (s:ℝ)*((aW j).length:ℝ)=(v.length:ℝ)+(t:ℝ)→
  aS j i s=aX.a6 (bh p i.val) t
namespace jg
variable{A:aY.{u}}{V E D B J R:Type}(M:jg A V E D B J R)
lemma tc(p:R)(n:ℕ)(hn:n<M.k (M.aw p)):
  M.aX.aI (aV (M.bh p n))=
   M.aX.aI (M.bh (M.bD.next p) n):=by
 let j:=M.aw p
 let i:Fin (M.k j):=⟨n,hn⟩
 apply M.aX.ch
 rw[←M.aX.bh,←M.aX.dx]
 have vd (u v:List R) (left:M.aW j=p::u)
   (right:M.aW j=v++[M.bD.next p]):
   M.aX.a6 (M.bh p n) 1=M.aX.a6 (M.bh (M.bD.next p) n) 0:=
  (M.jh j i p [] u left 1 1 (by simp[left])).symm.trans
    ((M.closed j i).trans (M.jh j i _ v [] right 0 0 (by simp)))
 rcases M.bD.iB j p rfl with⟨x,y,w⟩|⟨x,w⟩|⟨w,eq⟩
 ·have eq:M.aW j=(x++[M.bD.next p])++p::y:=by
   rw[w,List.append_assoc];rfl
  obtain⟨s,hs⟩:=ak.al.nj _ _ _ _ eq 1
  have xP:(s:ℝ)*((M.aW j).length:ℝ)=((p::y).length:ℝ)+((0:I):ℝ):=by
   simpa using hs
  exact(M.jh j i p _ _ eq 1 s hs).symm.trans (M.jh j i _ x (p::y) w 0 s xP)
 ·exact vd (x++[M.bD.next p]) (p::x) w w
 ·exact vd [] [] w (by rw[w,eq];rfl)
def dG(d:D):D:=M.gj.symm ((M.gj d).1,!(M.gj d).2)
lemma diff(d:D):M.dG d≠d:=by
 intro he
 have eq:=congrArg (fun x=>(M.gj x).2) he
 simp[dG]at eq
def oM:Equiv.Perm R:=Equiv.ofBijective _ M.bD.uv
open scoped Classical in
def di[Fintype R]:aT D B V E J R where
 ao:=M.gj
 aI:=M.aX.aI
 aD:=M.aD
 k:=M.k
 eR b:=Finset.univ.filter fun p=>(M.gj (M.au p)).1=b
 aw:=M.aw
 dd d p:=if d=M.au p then M.dG (M.au (M.oM.symm p))
  else M.au (M.bD.next p)
 jS d p:=(Finset.range (M.k (M.aw p))).image fun t=>
  if d=M.au p then M.bh p t else aV (M.bh p t)
variable[Fintype R]
def gk:M.di.bU where
 au:=M.au
 next:=M.bD.next
 bS a p:=by
  classical
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
 bq:=M.bD.bq
 c9:=M.bD.c9
 gr:=M.bD.gr
 s4 p:=by
  classical
  change(if M.dG (M.au p)=M.au p then _ else _)=_
  rw[if_neg (M.diff _)]
lemma gG(p:R):M.di.dd (M.gk.au (M.gk.next p)) (M.gk.next p)=
  M.di.dG (M.gk.au p):=by
 classical
 have he:M.oM.symm (M.bD.next p)=p:=M.oM.symm_apply_apply p
 simp only[di,gk,ite_true,he]
 rfl
def aj:rP M.di M.gk where
 bL:=M.bh
 aM:=M.aM
 dc:=M.bA
 gX:=M.tc
 ie p e:=by
  classical
  simp only[di,gk,ite_true,Finset.mem_image,Finset.mem_range]
 kv p e:=by
  classical
  have ne:M.gj.symm ((M.gj (M.au p)).1,!(M.gj (M.au p)).2)≠M.au p:=M.diff _
  simp only[di,gk,aT.dG,aT.ai,if_neg ne,Finset.mem_image,Finset.mem_range]
end jg
end aa
namespace aa
section
structure d5{J R P:Type}(cj:R→P)(nM:R→J)(jK:J→List P)where
 aW:J→List R
 map:∀j,(aW j).map cj=jK j
 ij:∀j,(aW j).Nodup
 bD:bE aW nM
namespace d5
variable{J R P:Type}(cj:R→P)(nM:R→J)(jK:J→List P)
lemma rR(inj:Function.Injective cj)
  (gL:∀j p,p∈jK j↔∃r,cj r=p∧nM r=j)
  (nd:∀j,(jK j).Nodup)(ne:∀j,jK j≠[]):
  Nonempty (d5 cj nM jK):=by
 have zN (j:J) (p:{p//p∈jK j}):∃r,cj r=p.val∧nM r=j:=
  (gL _ _).mp p.property
 choose t9 gN using zN
 let w (j:J):=(jK j).attach.map (t9 j)
 have eq (j:J):(w j).map cj=jK j:=by
  unfold w
  rw[List.map_map,show cj∘t9 j=Subtype.val from funext fun p=>(gN j p).1]
  simp
 have hw (j:J) (p:R):p∈w j↔nM p=j:=by
  have ih:cj p∈jK j↔p∈w j:=by
   conv=>lhs;rw[←eq j]
   exact List.mem_map_of_injective inj
  rw[←ih,gL]
  exact⟨fun⟨r,hr,hj⟩=>inj hr▸hj,fun hj=>⟨p,rfl,hj⟩⟩
 have ij (j:J):(w j).Nodup:=
  List.Nodup.of_map cj ((eq j).symm▸nd j)
 have bq (j:J):w j≠[]:=by
  intro he
  exact ne j ((eq j).symm.trans (by rw[he];rfl))
 exact⟨⟨w,eq,ij,bE.ni w nM hw ij bq⟩⟩
end d5
end
end aa
namespace aa
open scoped unitInterval
variable{α:Type*}
namespace p4
variable(a7:α→Bool)
private def cF:List α→ℝ→ℝ
 | [],_=>0
 | p::v,x=>cF v x+
   if a7 p then max 0 (min 1 (x-(v.length:ℝ)))else 0
private lemma lI(l:List α):Continuous (cF a7 l):=by
 induction l with
 | nil=>exact continuous_const
 | cons p v ih=>
  change Continuous (fun x=>cF a7 (p::v) x)
  simp only[cF]
  cases h:a7 p
  ·simpa only[Bool.false_eq_true,ite_false,add_zero]using ih
  ·simp only[ite_true]
   exact ih.add (continuous_const.max (continuous_const.min
    (continuous_id.sub continuous_const)))
private lemma mY(l:List α):Monotone (cF a7 l):=by
 induction l with
 | nil=>exact monotone_const
 | cons p v ih=>
  intro x y h
  rw[cF,cF]
  apply add_le_add (ih h)
  split
  ·exact max_le_max le_rfl (min_le_min le_rfl (sub_le_sub h le_rfl))
  ·exact le_rfl
private lemma qA(p:α)(v:List α){x:ℝ}(hx:x≤v.length):
  cF a7 (p::v) x=cF a7 v x:=by
 have h:min 1 (x-(v.length:ℝ))≤0:=(min_le_right _ _).trans (sub_nonpos.mpr hx)
 simp[cF,max_eq_left h]
private lemma zero(l:List α):cF a7 l 0=0:=by
 induction l with
 | nil=>rfl
 | cons p v ih=>exact(qA a7 p v (Nat.cast_nonneg _)).trans ih
private lemma wt(l:List α)(x:ℝ)(hx:(l.length:ℝ)≤x):
  cF a7 l x=((l.filter a7).length:ℝ):=by
 induction l with
 | nil=>simp[cF]
 | cons p v ih=>
  rw[List.length_cons,Nat.cast_add,Nat.cast_one]at hx
  have hv:(v.length:ℝ)≤x:=(le_add_of_nonneg_right zero_le_one).trans hx
  have hs:1≤x-(v.length:ℝ):=le_sub_iff_add_le'.mpr hx
  rw[cF,ih hv,min_eq_left hs,max_eq_right zero_le_one]
  cases h:a7 p<;>simp[h]
private lemma rS(u:List α)(p:α)(v:List α)(t:I):
  cF a7 (u++p::v) ((v.length:ℝ)+t)=
   ((v.filter a7).length:ℝ)+(if a7 p then(t:ℝ)else 0):=by
 induction u with
 | nil=>
  rw[List.nil_append,cF,wt a7 v _ (le_add_of_nonneg_right t.property.1),
   add_sub_cancel_left,min_eq_right t.property.2,max_eq_right t.property.1]
 | cons a u ih=>
  have hu:(v.length:ℝ)+(t:ℝ)≤((u++p::v).length:ℝ):=by
   rw[List.length_append,List.length_cons,Nat.cast_add,Nat.cast_add,Nat.cast_one]
   exact(add_le_add_right t.property.2 _).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  rw[List.cons_append,qA a7 a _ hu,ih]
end p4
open p4 in
lemma uw (l : List α) (a7 : α → Bool) (mN : l.filter a7 ≠ []) :
  ∃ g : C(I,I), Monotone g ∧ g 0 = 0 ∧ g 1 = 1 ∧
   ∀(u:List α) (p:α) (v:List α),l=u++p::v→∀s t:I,
    (s:ℝ)*(l.length:ℝ)=(v.length:ℝ)+(t:ℝ)→
    (g s:ℝ)*((l.filter a7).length:ℝ)=
          ((v.filter a7).length:ℝ)+(if a7 p then(t:ℝ)else 0):=by
 let a:=(l.length:ℝ)
 let b:=((l.filter a7).length:ℝ)
 have ha:0≤a:=Nat.cast_nonneg _
 have hb:0<b:=Nat.cast_pos.mpr (List.length_pos_iff.mpr mN)
 let f (s:I):ℝ:=cF a7 l ((s:ℝ)*a)/b
 have hc:Continuous f:=((lI a7 l).comp
  (continuous_subtype_val.mul continuous_const)).div_const b
 have hm:Monotone f:=fun _ _ h=>div_le_div_of_nonneg_right
  (mY a7 l (mul_le_mul_of_nonneg_right h ha)) hb.le
 have h0:f 0=0:=by simp[f,zero]
 have h1:f 1=1:=by
  change(cF a7 l ((1:I)*a)/b)=1
  rw[Set.Icc.coe_one,one_mul,wt a7 l a le_rfl]
  exact div_self hb.ne'
 have hr (s:I):f s∈Set.Icc (0:ℝ) 1:=
  ⟨h0.symm.trans_le (hm (show(0:I)≤ s from s.property.1)),
   (hm (show s≤(1:I)from s.property.2)).trans_eq h1⟩
 let g:C(I,I):=⟨fun s=>⟨f s,hr s⟩,hc.subtype_mk hr⟩
 refine⟨g,fun _ _ h=>hm h,Subtype.ext h0,Subtype.ext h1,?_⟩
 intro u p v he s t hs
 change cF a7 l ((s:ℝ)*(l.length:ℝ))/b*b=_
 rw[div_mul_cancel₀ _ hb.ne',hs,he]
 exact rS a7 u p v t
end aa
namespace aa
open Set Topology
open scoped unitInterval
private lemma ir{X Y ι:Type*}[TopologicalSpace X][Finite ι]
  (A:Set X)(dK:IsPreconnected A)(B:ι→Set X)
  (closed:∀i,IsClosed (B i))(mO:∀x∈A,∃i,x∈B i)
  (f:X→Y)(xW:∀i,∀x∈A,x∈B i→∀y∈A,y∈B i→f x=f y)
  (s:X)(hs:s∈A)(t:X)(ht:t∈A):f s=f t:=by
 classical
 let oN (P:Y→Prop):=⋃i,⋃(_:∃x∈A,x∈B i∧P (f x)),B i
 have hc (P:Y→Prop):IsClosed (oN P):=
  isClosed_iUnion_of_finite fun i=>isClosed_iUnion_of_finite fun _=>closed i
 have hm (P:Y→Prop) (x:X) (hx:x∈A):x∈oN P↔P (f x):=by
  simp only[oN,mem_iUnion]
  constructor
  ·rintro⟨i,⟨y,hy,zO,hp⟩,xM⟩
   exact xW i y hy zO x hx xM▸hp
  ·intro hp
   obtain⟨i,hi⟩:=mO x hx
   exact⟨i,⟨x,hx,hi,hp⟩,hi⟩
 by_contra ne
 let P:=fun y=>f s=y
 let Q:=fun y=>f s≠y
 have hu:A⊆oN P∪oN Q:=by
  intro x hx
  exact(em (f s=f x)).imp (hm P x hx).mpr (hm Q x hx).mpr
 obtain⟨z,hz,hp,hq⟩:=isPreconnected_closed_iff.mp dK _ _ (hc P) (hc Q) hu
  ⟨s,hs,(hm P s hs).mpr rfl⟩ ⟨t,ht,(hm Q t ht).mpr ne⟩
 exact(hm Q z hz).mp hq ((hm P z hz).mp hp)
private lemma td(n:ℕ)(hn:0<n)(x:ℝ)(hx:0≤x)(hu:x≤n):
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
private lemma iu{α:Type*}(l:List α)(d:Fin l.length):
  ∃(p:α) (u v:List α),l=u++p::v∧v.length=d.val:=by
 let j:=l.length-(d.val+1)
 have hj:j<l.length:=by dsimp[j];omega
 refine⟨l[j],l.take j,l.drop (j+1),?_,?_⟩
 ·rw[←List.drop_eq_getElem_cons hj,List.take_append_drop]
 ·rw[List.length_drop]
  dsimp[j]
  omega
lemma qN{α Y:Type*}(l:List α)(hl:l≠[])(a7:α→Bool)
  (g:C(I,I))(mono:Monotone g)
  (wu:∀(p:α) (u v:List α),l=u++p::v→∀t s:I,
    (s:ℝ)*(l.length:ℝ)=(v.length:ℝ)+(t:ℝ)→
    (g s:ℝ)*((l.filter a7).length:ℝ)=
      ((v.filter a7).length:ℝ)+(if a7 p then(t:ℝ)else 0))
  (f:I→Y)
  (fS:∀(p:α) (u v:List α),l=u++p::v→a7 p=false→∀s t:I,
    (v.length:ℝ)≤(s:ℝ)*l.length→(s:ℝ)*l.length≤(v.length:ℝ)+1→
    (v.length:ℝ)≤(t:ℝ)*l.length→(t:ℝ)*l.length≤(v.length:ℝ)+1→
    f s=f t)
  (s t:I)(c9:g s=g t):f s=f t:=by
 have hn:=List.length_pos_iff.mpr hl
 have hp:(0:ℝ)<l.length:=Nat.cast_pos.mpr hn
 let ji:=fun x:I=>(x:ℝ)*l.length
 let B:=fun d:Fin l.length=>ji ⁻¹' Icc (d.val:ℝ) (d.val+1:ℝ)
 have closed (d:Fin l.length):IsClosed (B d):=
  isClosed_Icc.preimage (continuous_subtype_val.mul continuous_const)
 have mO (x:I) (_:x∈uIcc s t):∃d,x∈B d:=
  td _ hn (ji x) (mul_nonneg x.property.1 hp.le)
   (mul_le_of_le_one_left hp.le x.property.2)
 have wv (x:I) (hx:x∈uIcc s t):g x=g s:=by
  rcases mem_uIcc.mp hx with⟨a,b⟩|⟨a,b⟩
  ·exact le_antisymm ((mono b).trans_eq c9.symm) (mono a)
  ·exact le_antisymm (mono b) (c9.le.trans (mono a))
 refine ir _ isPreconnected_uIcc B closed mO f ?_
  s left_mem_uIcc t right_mem_uIcc
 intro d x hx xX y hy xY
 obtain⟨p,u,v,e,hv⟩:=iu l d
 change ji x∈Icc (d.val:ℝ) (d.val+1:ℝ)at xX
 change ji y∈Icc (d.val:ℝ) (d.val+1:ℝ)at xY
 rw[←hv]at xX xY
 cases hk:a7 p with
 | false=>exact fS p u v e hk x y xX.1 xX.2 xY.1 xY.2
 | true=>
  have pA (z:I) (hz:z∈uIcc s t)
    (hb:ji z∈Icc (v.length:ℝ) (v.length+1:ℝ)):
    (g s:ℝ)*((l.filter a7).length:ℝ)=
      ((v.filter a7).length:ℝ)+(ji z-v.length):=by
   let r:I:=⟨ji z-v.length,sub_nonneg.mpr hb.1,sub_le_iff_le_add'.mpr hb.2⟩
   have hh:=wu p u v e r z (add_sub_cancel _ _).symm
   rw[wv z hz,if_pos hk]at hh
   exact hh
  have hh:=add_left_cancel ((pA x hx xX).symm.trans (pA y hy xY))
  have he:ji x=ji y:=sub_left_inj.mp hh
  exact congrArg f (Subtype.ext (mul_right_cancel₀ hp.ne' he))
end aa
namespace aa.ak.al
open Set Topology ab.Topology cC.ah.aN
open scoped unitInterval
variable{m:ak.{u}}(P:al m)(F:Finset (Fin m.aR))(L:Finset (Fin m.aA))(j:Fin m.aR)(hj:j∉F)
lemma qO{α:Type*}(f:α→Bool)(l:List α)(a:α)(u v:List α)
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
end aa.ak.al
namespace aa.bd
open ab.cr
lemma oO{J A J' A':Type}{r:J→FreeGroup A}{s:J'→FreeGroup A'}
  (h:bd.{u} r)(e:J'≃J)(a:A'≃A)
  (eG:∀i,FreeGroup.map a (s i)=r (e i)):bd.{u} s:=by
 have he:bd.{u} (r∘e):=by
  obtain⟨I,U,w,hi,hg⟩:=h
  let E:=Equiv.sumCongr e (Equiv.refl I)
  have re:cA (r∘e) w=cA r w∘E:=by
   funext i
   cases i<;>rfl
  refine⟨I,U,w,?_,?_⟩
  ·rw[re]
   change LinearIndependent ℤ (fun i=>(b2 ℤ (cA r w i)).toAdd)at hi
   exact hi.comp E E.injective
  ·unfold vN
   rw[re,E.surjective.range_comp]
   exact hg
 let g:FreeGroup A'≃*FreeGroup A:=
  MonoidHom.toMulEquiv (FreeGroup.map a) (FreeGroup.map a.symm)
   (by ext x;simp) (by ext x;simp)
 apply he.ic g.symm
 intro i
 have eq:g.symm ((r∘e) i)=s i:=g.symm_apply_eq.mpr (eG i).symm
 rw[eq]
end aa.bd
namespace aa.ak
open Set Topology ab.Topology
open scoped unitInterval
lemma c3(m:ak)(a:m.pz):
  m.X.ai (m.X.aD (a.1,true))=m.X.ai (m.X.aD a):=by
 rcases a with⟨e,b⟩
 cases b
 ·exact(congrArg m.X.ai (m.aj.aM e false)).trans (m.X.eL _)
 ·rfl
end aa.ak
namespace aa.aK
open Set Topology ab.ba
open scoped unitInterval
variable{Y R:Type*}[TopologicalSpace Y]{x:Y}
private lemma rT{k:I}(r:Path (0:I) k)(s:Path k (1:I))
  (q a b:Path x x)(left:∀t,q (r t)=a t)(right:∀t,q (s t)=b t):
  u4 b*u4 a=u4 q:=by
 let c:=r.trans s
 have eq:q.reparam c c.continuous c.source c.target=a.trans b:=by
  refine Path.ext (funext fun t=> ?_)
  change q ((r.trans s) t)=(a.trans b) t
  rw[Path.trans_apply,Path.trans_apply]
  split
  ·exact left _
  ·exact right _
 have wN:q.Homotopic (a.trans b):=by
  rw[←eq]
  exact⟨Path.Homotopy.reparam q c c.continuous c.source c.target⟩
 exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr wN).symm
private lemma rU(n:ℕ):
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
lemma oP(l:List R)(mN:l≠[])(f:R→Path x x)(q:Path x x)
  (nk:∀p u v,l=u++p::v→∀t s:I,
    (s:ℝ)*(l.length:ℝ)=(v.length:ℝ)+(t:ℝ)→q s=f p t):
  (l.map (fun p=>u4 (f p))).prod=u4 q:=by
 induction l generalizing q with
 | nil=>exact(mN rfl).elim
 | cons p l ih=>
  rw[List.map_cons,List.prod_cons]
  by_cases h:l=[]
  ·subst l
   have eq:q=f p:=Path.ext (funext fun t=>nk p [] [] rfl t t (by simp))
   simp[eq]
  obtain⟨k,r,s,hr,hs⟩:=rU l.length
  have right (t:I):q (s t)=f p t:=by
   exact nk p [] l rfl t (s t) (by
    rw[List.length_cons,Nat.cast_add,Nat.cast_one]
    exact hs t)
  have yM:q k=x:=by
   have h0:=right 0
   rwa[s.source,(f p).source]at h0
  let a:Path x x:=⟨⟨fun t=>q (r t),q.continuous.comp r.continuous⟩,
   (congrArg q r.source).trans q.source,(congrArg q r.target).trans yM⟩
  have yN (b:R) (u v:List R) (he:l=u++b::v) (t w:I)
    (ht:(w:ℝ)*(l.length:ℝ)=(v.length:ℝ)+(t:ℝ)):a w=f b t:=by
   apply nk b (p::u) v (congrArg (List.cons p) he) t (r w)
   rw[List.length_cons,Nat.cast_add,Nat.cast_one,hr,ht]
  rw[ih h a yN]
  exact rT r s q a (f p) (fun _=>rfl) right
variable{D A V E J P:Type}
private def ew(X:aT D A V E J P)(b:cE A x)(i:D):Path x x:=
 if(X.ao i).2 then b.edge (X.ai i)else(b.edge (X.ai i)).symm
private lemma oQ(X:aT D A V E J P)(b:cE A x)(i:D):
  FreeGroup.lift (fun a=>u4 (b.edge a)) (bQ X i)=u4 (ew X b i):=by
 unfold bQ ew
 split
 ·exact FreeGroup.lift_apply_of
 ·rw[map_inv,FreeGroup.lift_apply_of]
  rfl
lemma jH(X:aT D A V E J P)(l:List R)(mN:l≠[])
  (au:R→D)(b:cE A x)(q:Path x x)
  (nk:∀p u v,l=u++p::v→∀t s:I,
    (s:ℝ)*(l.length:ℝ)=(v.length:ℝ)+(t:ℝ)→
    q s=b.edge (X.ai (au p)) (if(X.ao (au p)).2 then t else unitInterval.symm t)):
  FreeGroup.lift (fun a=>u4 (b.edge a)) (bH X (l.map au))=u4 q:=by
 have hi (p:R) (u v:List R) (he:l=u++p::v) (t s:I)
   (ht:(s:ℝ)*(l.length:ℝ)=(v.length:ℝ)+(t:ℝ)):
   q s=ew X b (au p) t:=by
  rw[nk p u v he t s ht,ew]
  split<;>rfl
 rw[←oP l mN (fun p=>ew X b (au p)) q hi]
 simp only[bH,map_list_prod,List.map_map,Function.comp_def,oQ]
end aa.aK
namespace aa.ak
open Topology ab.Topology
open cC.ah.aL
open scoped unitInterval
def j7 (n : ak.{u}) (w : Fin n.aR → List (Fin n.af))
  (ij:∀j,(w j).Nodup)(gL:∀j p,p∈w j↔n.X.aw p=j)
  (aj:ay n.b3.ag (Fin n.aR) 2)
  (pt:aj.aF)(b:aK.cE (Fin n.aA) pt)
  (dU:Fin n.aR→Path pt pt)
  (a3:∀j t,aj.an j (aK.aB t 0)=(dU j t).val)
  (bV:∀j s t,s=0∨s=1∨t=1→aj.an j (aK.aB s t)=pt.val)
  (nk:∀j p u v,w j=u++p::v→∀t s:I,
    (s:ℝ)*((w j).length:ℝ)=(v.length:ℝ)+(t:ℝ)→
    dU j s=b.edge (n.X.ai (n.W.au p))
        (if(n.X.ao (n.W.au p)).2 then t else unitInterval.symm t))
  (cU:bd.{u} (fun j=>bH n.X ((w j).map n.W.au))):
  d4 n:=by
 have ne (j:Fin n.aR):w j≠[]:=by
  obtain⟨p,hp⟩:=n.W.bq j
  exact List.ne_nil_of_mem ((gL j p).mpr hp)
 refine⟨w,gL,ij,aj,⟨pt,b,dU,?_,a3,bV⟩,?_,cU⟩
 ·intro j
  exact aK.jH n.X (w j) (ne j) n.W.au b (dU j) (nk j)
 ·intro j s
  have hn:0≤((w j).length:ℝ):=Nat.cast_nonneg _
  obtain⟨p,u,v,t,aW,time⟩:=al.gZ _ (ne j) _ (mul_nonneg s.property.1 hn)
   (mul_le_of_le_one_left hn s.property.2)
  exact .inr ⟨p,by simp[aW],_,(nk j p u v aW t s time).symm⟩
end aa.ak
namespace aa.ak
open Finset ab.ba
def b0(m:ak)(H:Finset (Fin m.bt)):
  Finset (Σ _:Fin m.bt,Fin m.af):=
 H.sigma fun x=>(m.X.eR (m.X.ai x)).filter fun p=>m.X.dd x p∉H
lemma kK(m:ak)(H:Finset (Fin m.bt))(d:ℕ):
  ((m.b0 H).filter fun z => d ≤ m.X.k (m.X.aw z.2)).card =
    m.X.fP H d:=by
 have eq:((m.b0 H).filter fun z=>d≤ m.X.k (m.X.aw z.2))=
   H.sigma (fun x=>(m.X.af (m.X.ai x) d).filter fun p=>m.X.dd x p∉H):=by
  ext ⟨x,p⟩
  simp only[b0,aT.af,mem_sigma,mem_filter]
  exact⟨fun⟨⟨hx,ho,hr⟩,hd⟩=>⟨hx,⟨ho,hd⟩,hr⟩,
   fun⟨hx,⟨ho,hd⟩,hr⟩=>⟨⟨hx,ho,hr⟩,hd⟩⟩
 rw[eq,card_sigma]
 rfl
lemma oR{A B:Type*}{S:Finset A}{T:Finset B}
  (e:↥S≃↥T)(f:A→ℕ)(g:B→ℕ)
  (xZ:∀x:S,f x.val=g (e x).val)(d:ℕ):
  (S.filter fun x=>d≤f x).card=(T.filter fun y=>d≤g y).card:=by
 refine card_bij (fun x hx=>(e ⟨x,(mem_filter.mp hx).1⟩).val) ?_ ?_ ?_
 ·intro x hx
  let a:S:=⟨x,(mem_filter.mp hx).1⟩
  exact mem_filter.mpr ⟨(e a).property,(mem_filter.mp hx).2.trans_eq (xZ a)⟩
 ·intro x hx y hy he
  exact congrArg Subtype.val (e.injective (Subtype.ext he))
 ·intro y hy
  obtain⟨a,ha⟩:=e.surjective ⟨y,(mem_filter.mp hy).1⟩
  have hd:d≤f a.val:=by
   rw[xZ,ha]
   exact(mem_filter.mp hy).2
  exact⟨a.val,mem_filter.mpr ⟨a.property,hd⟩,congrArg Subtype.val ha⟩
structure eV(m n:ak.{u})(i:Fin m.bt)(H:Finset (Fin m.bt))where
 eE:Fin m.aA≃Fin n.aA
 jK:∀a,a≠m.X.ai i→↥(n.X.eR (eE a))≃↥(m.X.eR a)
 p0:↥(n.X.eR (eE (m.X.ai i)))≃↥(m.b0 H)
 oS:∀a ha p,
  n.X.k (n.X.aw p.val)=m.X.k (m.X.aw (jK a ha p).val)
 ml:∀p,
  n.X.k (n.X.aw p.val)=m.X.k (m.X.aw (p0 p).val.2)
namespace eV
variable{m n:ak.{u}}{i:Fin m.bt}{H:Finset (Fin m.bt)}(w:eV m n i H)
include w
lemma ux:n.bZ≤ m.bZ:=by
 apply Finset.sup_le
 intro j _
 obtain⟨p,rfl⟩:=n.W.bq j
 obtain⟨a,ha⟩:=w.eE.surjective (n.X.ai (n.W.au p))
 have hp:=(n.W.bS _ p).mpr ha.symm
 by_cases he:a=m.X.ai i
 ·subst a
  exact(w.ml ⟨p,hp⟩).trans_le (m.bound _)
 ·exact(w.oS a he ⟨p,hp⟩).trans_le (m.bound _)
lemma ve(a:Fin m.aA)(ha:a≠m.X.ai i)(d:ℕ):
  (n.X.af (w.eE a) d).card=(m.X.af a d).card:=
 oR (w.jK a ha) (fun p=>n.X.k (n.X.aw p))
  (fun p=>m.X.k (m.X.aw p)) (w.oS a ha) d
lemma te(d:ℕ):
  (n.X.af (w.eE (m.X.ai i)) d).card=m.X.fP H d:=
 (oR w.p0 (fun p=>n.X.k (n.X.aw p))
   (fun z=>m.X.k (m.X.aw z.2)) w.ml d).trans (m.kK H d)
lemma p5(d:ℕ)(g:ℕ→ℕ):
  (∑b∈univ.erase (w.eE (m.X.ai i)),g (n.X.af b d).card)=
    ∑a∈univ.erase (m.X.ai i),g (m.X.af a d).card:=by
 symm
 refine sum_bij (fun a _=>w.eE a) ?_ ?_ ?_ ?_
 ·exact fun a ha=>mem_erase.mpr
   ⟨w.eE.injective.ne (mem_erase.mp ha).1,mem_univ _⟩
 ·exact fun _ _ _ _ he=>w.eE.injective he
 ·intro b hb
  obtain⟨a,rfl⟩:=w.eE.surjective b
  have mN:a≠m.X.ai i:=fun he=>(mem_erase.mp hb).1 (congrArg w.eE he)
  exact⟨a,mem_erase.mpr ⟨mN,mem_univ _⟩,rfl⟩
 ·exact fun a ha=>congrArg g (w.ve a (mem_erase.mp ha).1 d).symm
lemma tg:n.cn=gh m.X H i:=by
 funext d
 rw[cn,jd n.X (w.eE (m.X.ai i)),w.te]
 exact Prod.ext (congrArg (m.X.fP H d+·) (w.p5 d id))
  (congrArg (dQ (m.X.fP H d)+·) (w.p5 d dQ))
end eV
end aa.ak
namespace aa.ak
open Finset
variable(m:ak.{u})(H:Finset (Fin m.bt))
def dR(p:Fin m.af):Prop:=
 (m.W.au p∈H∧m.X.dd (m.W.au p) p∉H)∨
   (m.X.dd (m.W.au p) p∈H∧m.W.au p∉H)
instance(p:Fin m.af):Decidable (m.dR H p):=by
 unfold dR
 infer_instance
lemma lJ(p:Fin m.af):
  m.dR H (m.W.next p)↔
   (m.W.au (m.W.next p)∈H∧m.X.dG (m.W.au p)∉H)∨
   (m.X.dG (m.W.au p)∈H∧m.W.au (m.W.next p)∉H):=by
 rw[dR,m.gG]
def fT:Equiv.Perm (Fin m.af):=by
 have h:Function.Surjective m.W.next:=m.X.jU m.W
 exact Equiv.ofBijective _ ⟨Finite.injective_iff_surjective.mpr h,h⟩
def dy(p:Fin m.af):Σ _:Fin m.bt,Fin m.af:=
 if m.W.au p∈H then⟨m.W.au p,p⟩else
  let q:=m.fT.symm p
  ⟨m.X.dG (m.W.au q),q⟩
def gl(a:Σ _:Fin m.bt,Fin m.af):=
 if a.1=m.W.au a.2 then a.2 else m.W.next a.2
lemma vh(p:Fin m.af)(hp:m.dR H p):
  m.dy H p∈m.b0 H:=by
 rcases hp with⟨h,k⟩|⟨h,k⟩
 ·rw[dy,if_pos h,b0,mem_sigma,mem_filter]
  exact⟨h,(m.W.bS _ _).mpr rfl,k⟩
 ·let q:=m.fT.symm p
  have eq:m.W.next q=p:=m.fT.apply_symm_apply p
  have he:=m.gG q
  rw[eq]at he
  rw[dy,if_neg k,b0,mem_sigma,mem_filter]
  rw[he]at h
  exact⟨h,(m.W.bS _ _).mpr (m.X.eL _).symm,by
   change m.X.dd (m.X.dG (m.W.au q)) q∉H
   rw[m.W.s4,eq]
   exact k⟩
lemma tW(a:Σ _:Fin m.bt,Fin m.af)
  (ha:a∈m.b0 H):m.dR H (m.gl a)∧m.dy H (m.gl a)=a:=by
 obtain⟨i,p⟩:=a
 simp only[b0,mem_sigma,mem_filter]at ha
 obtain⟨hi,hp,ho⟩:=ha
 rcases m.X.dt ((m.W.bS _ _).mp hp).symm with h|h
 ·subst i
  simp only[gl,ite_true,dy,hi]
  exact⟨.inl ⟨hi,ho⟩,trivial⟩
 ·subst i
  rw[m.W.s4]at ho
  have yO:m.fT.symm (m.W.next p)=p:=m.fT.symm_apply_apply p
  simp only[gl,if_neg (ig m.X _),lJ,dy,if_neg ho,yO]
  exact⟨.inr ⟨hi,ho⟩,trivial⟩
def lK:{p:Fin m.af//m.dR H p}≃↥(m.b0 H) where
 toFun p:=⟨m.dy H p.val,m.vh H _ p.property⟩
 invFun a:=⟨m.gl a.val,(m.tW H _ a.property).1⟩
 left_inv p:=by
  apply Subtype.ext
  change m.gl (m.dy H p.val)=p.val
  unfold dy
  split
  ·simp[gl]
  ·simp only[gl,if_neg (ig m.X _)]
   exact m.fT.apply_symm_apply p.val
 right_inv a:=Subtype.ext (m.tW H _ a.property).2
lemma rV(p:{p:Fin m.af//m.dR H p}):
  m.X.aw (m.lK H p).val.2=m.X.aw p.val:=by
 change m.X.aw (m.dy H p.val).2=_
 unfold dy
 split
 ·rfl
 ·exact(m.W.c9 _).symm.trans (congrArg m.X.aw (m.fT.apply_symm_apply _))
end aa.ak
namespace aa.ak
variable(m:ak.{u})(i:Fin m.bt)(H:Finset (Fin m.bt))
abbrev ky:={p:Fin m.af//m.dR H p}
abbrev d6:=
 {p:Fin m.af//m.X.ai (m.W.au p)≠m.X.ai i}⊕m.ky H
def cy(p:Fin m.af):List (m.d6 i H):=
 (if h:m.X.ai (m.W.au p)≠m.X.ai i then[.inl ⟨p,h⟩]else[])++
   (if h:m.dR H p then[.inr ⟨p,h⟩]else[])
def ca:m.d6 i H→Fin m.aA×Bool
 | .inl p=>m.X.ao (m.W.au p.val)
 | .inr p=>m.X.ao (if m.W.au p.val∈H then i else m.X.dG i)
end aa.ak
namespace aa.ak
variable(m:ak.{u})(H:Finset (Fin m.bt))
abbrev bR:=Fin m.af⊕m.ky H
def bn(p:Fin m.af):List (m.bR H):=
 [.inl p]++if h:m.dR H p then[.inr ⟨p,h⟩]else[]
def a0:(Fin m.a1⊕Fin m.aJ)×Bool→Fin m.aJ×Bool
 | (.inl e,b)=>(m.X.aI (e,b),decide (m.X.aD (e,b)∈H))
 | (.inr v,b)=>(v,!b)
def a8:(Fin m.a1⊕Fin m.aJ)×Bool→(Fin m.aA⊕Unit)×Bool
 | (.inl e,b)=>(.inl (m.X.ai (m.X.aD (e,b))),(m.X.ao (m.X.aD (e,b))).2)
 | (.inr _,b)=>(.inr (),b)
def d7:m.bR H→(Fin m.aA⊕Unit)×Bool
 | .inl p=>(.inl (m.X.ai (m.W.au p)),(m.X.ao (m.W.au p)).2)
 | .inr p=>(.inr (),decide (m.W.au p.val∈H))
def b4:m.bR H→ℕ→(Fin m.a1⊕Fin m.aJ)×Bool
 | .inl p,t=>(.inl (m.aj.bL p t).1,(m.aj.bL p t).2)
 | .inr p,t=>(.inr (m.X.aI (m.aj.bL p.val t)),decide (m.W.au p.val∈H))
def bF:m.bR H→Fin m.aR
 | .inl p=>m.X.aw p
 | .inr p=>m.X.aw p.val
end aa.ak
namespace aa
open Topology ab.Topology
open cC.ah.aL
open scoped unitInterval
namespace aE
open ab.Topology.aY.SI
variable{V E:Type}{v:E×Bool→V}
structure j8(G:aE.{u} V E v){J:Type}(r:J→C(bu.S,G.aU))where
 aZ:aY.{u}
 finite:CWComplex.Finite aZ.ag
 aj:ay aZ.ag J 2
 ax:G.aU≃ₜ aj.aF
 aJ:V≃RelCWComplex.cell aZ.ag 0
 a1:E≃RelCWComplex.cell aZ.ag 1
 aR:J≃RelCWComplex.cell aZ.ag 2
 attach:∀j z,dB.attach aj j z=ax (r j z)
 point:∀i,(aC.point (aJ i)).val=(ax (G.point i)).val
 aS:∀e t,(aC.aS (a1 e) t).val=(ax (G.aS e t)).val
 an:∀j z,ak.al.an aZ (aR j) z=aj.an j z
end aE
end aa
namespace aa.aE
open Set Topology
open scoped unitInterval
variable{V E:Type}{v:E×Bool→V}(G:aE.{u} V E v)[Finite V][Finite E]{Y:Type*}[TopologicalSpace Y]
lemma dT (p:V→Y)(q:E→C(I,Y))
  (zero:∀e,q e 0=p (v (e,true)))(one:∀e,q e 1=p (v (e,false))):
  ∃f:C(G.aU,Y),(∀i,f (G.point i)=p i)∧∀e t,f (G.aS e t)=q e t:=by
 let:TopologicalSpace V:=⊥
 let:DiscreteTopology V:=⟨rfl⟩
 let d:C(V⊕(Σ _:E,I),G.aU):=
  ⟨Sum.elim G.point (fun z=>G.aS z.1 z.2),
    continuous_sum_dom.mpr ⟨continuous_of_discreteTopology,
     continuous_sigma fun e=>(G.aS e).continuous⟩⟩
 let u:C(V⊕(Σ _:E,I),Y):=
  ⟨Sum.elim p (fun z=>q z.1 z.2),
    continuous_sum_dom.mpr ⟨continuous_of_discreteTopology,
     continuous_sigma fun e=>(q e).continuous⟩⟩
 have hd:IsQuotientMap d:=by
  refine IsQuotientMap.of_surjective_continuous ?_ d.continuous
  intro x
  rcases G.bk x with⟨i,rfl⟩|⟨e,t,rfl⟩
  ·exact⟨.inl i,rfl⟩
  ·exact⟨.inr ⟨e,t⟩,rfl⟩
 have ax (z i) (hz:d z=G.point i):u z=p i:=by
  rcases z with j|⟨e,t⟩
  ·exact congrArg p (G.jG hz)
  rcases G.dA e t i hz with rfl|rfl
  ·exact(zero e).trans (congrArg p (G.jG ((G.zero e).symm.trans hz)))
  ·exact(one e).trans (congrArg p (G.jG ((G.one e).symm.trans hz)))
 have j1:Function.FactorsThrough u d:=by
  intro z w he
  by_cases h:∃i,d z=G.point i
  ·obtain⟨i,hi⟩:=h
   exact(ax z i hi).trans (ax w i (he.symm.trans hi)).symm
  rcases z with i|⟨e,s⟩
  ·exact(h ⟨i,rfl⟩).elim
  rcases w with j|⟨f,t⟩
  ·exact(h ⟨j,he⟩).elim
  have wm:s≠0:=by rintro rfl;exact h ⟨_,G.zero e⟩
  have wq:s≠1:=by rintro rfl;exact h ⟨_,G.one e⟩
  obtain⟨rfl,rfl⟩:=G.jP e f s t wm wq he
  rfl
 exact⟨hd.lift u j1,fun i=>DFunLike.congr_fun (hd.lift_comp u j1) (.inl i),
  fun e t=>DFunLike.congr_fun (hd.lift_comp u j1) (.inr ⟨e,t⟩)⟩
end aa.aE
namespace aa.ak
open ab.ba
open scoped unitInterval
variable(m:ak.{u})(H:Finset (Fin m.bt))
def b5:(Fin m.aA⊕Unit)×Bool→Bool
 | (.inl l,b)=>decide (m.X.ao.symm (l,b)∈H)
 | (.inr (),b)=> !b
lemma fU(a:(Fin m.a1⊕Fin m.aJ)×Bool):
  m.b5 H (m.a8 a)=(m.a0 H a).2:=by
 rcases a with⟨e|i,b⟩
 ·simp[b5,a8,a0,aT.ai]
 ·rfl
lemma ik(a:(Fin m.a1⊕Fin m.aJ)×Bool):
  m.a8 (aV a)=aV (m.a8 a):=by
 rcases a with⟨e|i,b⟩
 ·simp[a8,aV,m.aj.aM,aT.ai,aT.dG]
 ·rfl
lemma pB
  (S:aE.{u} (Fin m.aJ×Bool) (Fin m.a1⊕Fin m.aJ) (m.a0 H))
  (T:aE.{v} Bool (Fin m.aA⊕Unit) (m.b5 H)):
  ∃f:C(S.aU,T.aU),
   (∀a,f (S.point a)=T.point a.2)∧
   ∀(a:(Fin m.a1⊕Fin m.aJ)×Bool) (t:I),
    f (S.aS a.1 (if a.2 then t else σ t))=
    T.aS (m.a8 a).1 (if(m.a8 a).2 then t else σ t):=by
 let j9 (a:(Fin m.a1⊕Fin m.aJ)×Bool) (t:I):=
  T.aS (m.a8 a).1 (if(m.a8 a).2 then t else σ t)
 have first (a):j9 a 0=T.point (m.a0 H a).2:=by
  rw[←m.fU]
  unfold j9
  generalize m.a8 a=q
  rcases q with⟨e,_|_⟩<;>simp[T.zero,T.one]
 have w8 (e) (t:I):j9 (e,true) (σ t)=j9 (e,false) t:=by
  have h:m.a8 (e,false)=aV (m.a8 (e,true)):=
   m.ik (e,true)
  unfold j9
  rw[h]
  cases he:(m.a8 (e,true)).2<;>simp[aV,he]
 let d (e:Fin m.a1⊕Fin m.aJ):C(I,T.aU):=
  ⟨j9 (e,true),by
    unfold j9
    by_cases h:(m.a8 (e,true)).2=true
    ·simp only[if_pos h]
     exact(T.aS _).continuous
    ·simp only[if_neg h]
     exact(T.aS _).continuous.comp unitInterval.continuous_symm⟩
 have gR (e):d e 1=T.point (m.a0 H (e,false)).2:=by
  change j9 (e,true) 1=_
  rw[←unitInterval.symm_zero,w8,first]
 obtain⟨f,hv,hd⟩:=S.dT (fun a=>T.point a.2) d (fun e=>first (e,true)) gR
 refine⟨f,hv,?_⟩
 rintro⟨e,_|_⟩ t
 ·exact(hd e (σ t)).trans (w8 e t)
 ·exact hd e t
end aa.ak
namespace aa
open Topology ab.Topology
open cC.ah.aL
open scoped unitInterval
def cb.ai{L:Type}(a:L×Bool):FreeGroup L:=
 if a.2 then FreeGroup.of a.1 else(FreeGroup.of a.1)⁻¹
structure cR(J L:Type)(w:J→List (L×Bool))where
 aZ:aY.{u}
 finite:CWComplex.Finite aZ.ag
 aj:ay aZ.ag J 2
 pt:aj.aF
 b:aK.cE L pt
 dU:J→Path pt pt
 a3:∀j s,aj.an j (aK.aB s 0)=(dU j s).val
 bV:∀j s r,s=0∨s=1∨r=1→aj.an j (aK.aB s r)=pt.val
 fx:∀j a u v,w j=u++a::v→∀t s:I,
  (s:ℝ)*((w j).length:ℝ)=(v.length:ℝ)+(t:ℝ)→
  dU j s=b.edge a.1 (if a.2 then t else unitInterval.symm t)
end aa
namespace aa
open Set Topology ab.Topology
open cC.ah.aN cC.ah.aL
open scoped unitInterval
open ab.Topology.aY.SI
variable{V E L J R K:Type}
structure cb(V E L J R K:Type)where
 aI:E×Bool→V
 aD:E×Bool→L×Bool
 au:R→L×Bool
 bh:R→ℕ→E×Bool
 aw:R→J
 k:J→ℕ
 face:(Σ j,Fin (k j))≃K
 w:J→List R
 bD:bE w aw
 ij:∀j,(w j).Nodup
 cj:∀j,0<k j
 aM:∀e b,aD (e,!b)=((aD (e,b)).1,!(aD (e,b)).2)
 bA:∀p t,t<k (aw p)→aD (bh p t)=au p
 gX:∀p t,t<k (aw p)→
  aI (aV (bh p t))=aI (bh (bD.next p) t)
 b7:Function.Surjective (fun e=>(aD (e,true)).1)
namespace cb
variable(W:cb V E L J R K)
def aW(j:J):=(W.w j).map W.au
def a6(G:aE.{u} V E W.aI)(a:E×Bool)(t:I):=
 G.aS a.1 (if a.2 then t else unitInterval.symm t)
structure c4 where
 G:aE.{u} V E W.aI
 r:K→C(bu.S,G.aU)
 A:G.j8 r
 B:cR.{u} J L W.aW
 f:C(A.aZ.ag,B.aZ.ag)
 b7:Function.Surjective f
 edge:∀a t,f (A.ax (W.a6 G a t)).val=
  (B.b.edge (W.aD a).1 (if(W.aD a).2 then t else unitInterval.symm t)).val
 ck:∀j z,f (A.aj.an (W.face j) z)=B.aj.an j.1 z
 a3:∀j (k:Fin (W.k j)) p u v,W.w j=u++p::v→∀t s:I,
  (s:ℝ)*((W.w j).length:ℝ)=(v.length:ℝ)+(t:ℝ)→
  A.aj.an (W.face ⟨j,k⟩) (aK.aB s 0)=(A.ax (W.a6 G (W.bh p k.val) t)).val
 bV:∀i s t,s=0∨s=1∨t=1→
  A.aj.an i (aK.aB s t)=A.aj.an i (aK.aB 0 0)
end cb
end aa
namespace aa.ak.al
open Set Topology ab.Topology
open cC.ah.aL
open scoped unitInterval
open ab.Topology.aY.SI
variable{m:ak.{u}}(P:al m)
lemma nm(x:aC.aX m.a2.ag):m.f x.val∈P.b3.aj.aF:=by
 have lL (a:m.pz) (t:I):m.f (m.a6 P.a2.edge a t)∈P.b3.aj.aF:=by
  rw[P.a2.bA,P.bQ]
  exact Subtype.property _
 rcases aC.bk x with⟨v,rfl⟩|⟨e,t,rfl⟩
 ·by_cases he:Nonempty (Fin m.a1)
  ·let:CWComplex.Finite (univ:Set m.a2.ag):=cx _ m.sf
   let:=m.sc
   obtain⟨g,b,hg⟩:=aC.eD (X:=m.a2.ag)
    m.a2.pj (P.a2.edge he.some) v
   obtain⟨i,rfl⟩:=P.a2.edge.surjective g
   rw[←hg]
   exact lL (i,b) 0
  ·obtain⟨y|⟨j,z⟩,hy⟩:=P.b3.aj.aQ.surjective (m.f (aC.point v).val)
   ·rw[←hy]
    exact y.property
   ·obtain⟨p,_⟩:=m.W.bq j
    exact(he ⟨(m.aj.bL p 0).1⟩).elim
 ·obtain⟨i,rfl⟩:=P.a2.edge.surjective e
  exact lL (i,true) t
lemma pC (x:m.a2.ag):
  x∈aC.aX m.a2.ag↔m.f x∈P.b3.aj.aF:=by
 refine⟨fun hx=>P.nm ⟨x,hx⟩,?_⟩
 let a:=bc (X:=m.a2.ag) 2 m.a2.pj
 obtain⟨y|⟨i,z⟩,rfl⟩:=a.aQ.surjective x
 ·exact fun _=>y.property
 obtain⟨j,rfl⟩:=P.face.surjective i
 change m.f (m.bC (P.face j) z)∈P.b3.aj.aF→_
 rw[P.lu]
 intro hx
 rcases (ay.bj z).lt_or_eq with hi|hb
 ·exact(P.b3.aj.bK _ _ hi hx).elim
 ·exact a.boundary _ _ hb
def rW:C(aC.aX m.a2.ag,P.b3.aj.aF):=
 ⟨fun x=>⟨m.f x.val,P.nm x⟩,
   (m.f.continuous.comp continuous_subtype_val).subtype_mk _⟩
lemma qP(x:aC.aX m.a2.ag):
  (P.rW x).val=m.f x.val:=rfl
lemma pD:Function.Surjective P.rW:=by
 intro y
 obtain⟨x,hx⟩:=m.b7 y.val
 exact⟨⟨x,(P.pC x).mpr (hx.symm▸y.property)⟩,Subtype.ext hx⟩
end aa.ak.al
namespace aa.ak
open Finset Topology ab.Topology
open scoped unitInterval
open ab.Topology.aY.SI
lemma al.fy{m:ak.{u}}(P:al m)(e:Fin m.a1):
  Function.Surjective (fun a=>m.X.ai (m.X.aD (a,true))):=by
 intro l
 let b:=P.b3.bJ.b
 let r:I:=⟨1/2,by constructor<;>norm_num⟩
 have dA:b.edge l r≠P.b3.bJ.pt:=by
  intro he
  rcases b.dA l r he with h|h<;>
   have hh:=congrArg Subtype.val h<;>norm_num[r]at hh
 obtain⟨x,hx⟩:=P.pD (b.edge l r)
 have yP:∃(a:m.pz) (t:I),x.val=m.a6 P.a2.edge a t:=by
  rcases aC.bk x with⟨v,hv⟩|⟨g,t,hg⟩
  ·let:CWComplex.Finite (Set.univ:Set m.a2.ag):=cx _ m.sf
   let:=m.sc
   obtain⟨g,d,hd⟩:=aC.eD (X:=m.a2.ag)
    m.a2.pj (P.a2.edge e) v
   obtain⟨a,rfl⟩:=P.a2.edge.surjective g
   exact⟨(a,d),0,(congrArg Subtype.val hv).trans hd.symm⟩
  ·obtain⟨a,rfl⟩:=P.a2.edge.surjective g
   exact⟨(a,true),t,congrArg Subtype.val hg⟩
 obtain⟨a,t,ht⟩:=yP
 have he:=congrArg Subtype.val hx
 rw[P.qP,ht,P.a2.bA,P.bQ]at he
 exact⟨a.1,(m.c3 a).trans
  (b.bx l _ r _ dA (Subtype.ext he.symm)).1.symm⟩
variable(m:ak.{u})(i:Fin m.bt)(H:Finset (Fin m.af))
def rename(p:Fin m.af):Option (Fin m.aA):=
 if p∈m.X.eR (m.X.ai i)\H then none else some (m.X.ai (m.W.au p))
lemma rX(p:Fin m.af):
  (m.rename i H p).getD (m.X.ai i)=m.X.ai (m.W.au p):=by
 unfold rename
 split
 ·rename_i hp
  exact((m.W.bS _ _).mp (mem_sdiff.mp hp).1).symm
 ·rfl
lemma dS(p:Fin m.af)(hp:p∈H)
  (ho:p∈m.X.eR (m.X.ai i))(t:ℕ)(ht:t< m.X.k (m.X.aw p)):
  dL m.X i H (m.aj.bL p t).1:=by
 rcases m.X.dt ((m.W.bS _ _).mp ho).symm with h|h
 ·subst i
  exact⟨(m.aj.bL p t).2,m.aj.dc p t ht,p,hp,
   (m.aj.ie _ _).mpr ⟨t,ht,rfl⟩⟩
 ·subst i
  exact⟨!(m.aj.bL p t).2,m.aj.kx p t ht,p,hp,
   (m.aj.kv _ _).mpr ⟨t,ht,rfl⟩⟩
lemma uy (P : m.al) (sub : H ⊆ m.X.eR (m.X.ai i))
  (eQ:H.Nonempty)(mF:(m.X.eR (m.X.ai i)\H).Nonempty)
  (qQ:(av m.X i H).card=0):
  ∃cf:Fin m.a1→Option (Fin m.aA),Function.Surjective cf∧
   (∀e,(cf e).getD (m.X.ai i)=m.X.ai (m.X.aD (e,true)))∧
   (∀p t,t< m.X.k (m.X.aw p)→cf (m.aj.bL p t).1=m.rename i H p):=by
 classical
 let L:=m.X.eR (m.X.ai i)\H
 let cf (e:Fin m.a1):=
  if dL m.X i L e then none else some (m.X.ai (m.X.aD (e,true)))
 have xi (e:Fin m.a1) (he:dL m.X i L e):
   m.X.ai (m.X.aD (e,true))=m.X.ai i:=by
  obtain⟨d,hd,_⟩:=he
  exact(m.c3 (e,d)).trans (congrArg m.X.ai hd)
 have bA (p : Fin m.af) (t : ℕ) (ht : t < m.X.k (m.X.aw p)) :
   cf (m.aj.bL p t).1=m.rename i H p:=by
  let e:=(m.aj.bL p t).1
  have eq:m.X.ai (m.X.aD (e,true))=m.X.ai (m.W.au p):=
   (m.c3 _).trans (congrArg m.X.ai (m.aj.dc p t ht))
  have zP:dL m.X i L e↔p∈L:=by
   constructor
   ·intro he
    have ho:=(m.W.bS _ p).mpr (eq.symm.trans (xi e he))
    refine mem_sdiff.mpr ⟨ho,fun hp=> ?_⟩
    have w5:=(fl m.X m.aj.aM i H e).mpr
          ⟨m.dS i H p hp ho t ht,he⟩
    exact(card_pos.mpr ⟨e,w5⟩).ne' qQ
   ·intro hp
    exact m.dS i L p hp (mem_sdiff.mp hp).1 t ht
  change cf e=_
  exact if_congr zP rfl (congrArg some eq)
 refine⟨cf,?_,?_,bA⟩
 ·obtain⟨p,hp⟩:=eQ
  obtain⟨q,hq⟩:=mF
  rintro(_|a)
  ·exact⟨_,(bA q 0 (m.cj _)).trans (if_pos hq)⟩
  ·by_cases ha:a=m.X.ai i
   ·have zQ:p∉L:=fun h=>(mem_sdiff.mp h).2 hp
    refine⟨_,(bA p 0 (m.cj _)).trans ?_⟩
    rw[rename,if_neg zQ,(m.W.bS _ p).mp (sub hp),ha]
   ·obtain⟨e,he⟩:=P.fy (m.aj.bL p 0).1 a
    have hn:¬dL m.X i L e:=fun h=>ha (he.symm.trans (xi e h))
    exact⟨e,(if_neg hn).trans (congrArg some he)⟩
 ·intro e
  unfold cf
  split
  ·rename_i he
   exact(xi e he).symm
  ·rfl
end aa.ak
namespace aa.ak
variable(m:ak.{u})(H:Finset (Fin m.bt))
def ee:m.bR H→Fin m.af
 | .inl p=>p
 | .inr p=>p.val
lemma gv(p:Fin m.af)(q:m.bR H):
  q∈m.bn H p↔m.ee H q=p:=by
 rcases q with q|⟨q,hq⟩
 ·unfold bn
  split<;>simp[ee]
 ·by_cases he:q=p
  ·subst q
   simp[bn,ee,hq]
  ·unfold bn
   split<;>simp[ee,Subtype.ext_iff,he]
lemma iw(l:List (Fin m.af))(nd:l.Nodup):
  (l.flatMap (m.bn H)).Nodup:=by
 apply List.nodup_flatMap.mpr
 constructor
 ·intro p _
  unfold bn
  split<;>simp
 ·refine List.Pairwise.imp ?_ nd
  intro p q hp a ha hb
  exact hp (((m.gv H p a).mp ha).symm.trans ((m.gv H q a).mp hb))
def g3(p:Fin m.af):m.bR H:=
 if h:m.dR H p then .inr ⟨p,h⟩else .inl p
private lemma rY(l:List (Fin m.af)):
  (l.flatMap (m.bn H)).getLast? =l.getLast?.map (m.g3 H):=by
 induction l with
 | nil=>rfl
 | cons p l ih=>
  rw[List.flatMap_cons,List.getLast?_append,ih,List.getLast?_cons]
  cases l.getLast? with
  | some q=>rfl
  | none=>
   change(m.bn H p).getLast? =some (m.g3 H p)
   unfold g3 bn
   split<;>rfl
namespace al
variable{m:ak.{u}}(P:al m)(H:Finset (Fin m.bt))
def bW(j:Fin m.aR):=(P.b3.af j).flatMap (m.bn H)
lemma lM(j:Fin m.aR)(p:m.bR H):
  p∈P.bW H j↔m.bF H p=j:=by
 simp only[bW,List.mem_flatMap,m.gv,P.b3.aw]
 have h:m.X.aw (m.ee H p)=m.bF H p:=by cases p<;>rfl
 exact⟨fun⟨q,hq,eq⟩=>h.symm.trans ((congrArg m.X.aw eq).trans hq),
  fun he=>⟨_,h.trans he,rfl⟩⟩
def c5:bE (P.bW H) (m.bF H):=by
 refine bE.ni _ _ (P.lM H) (fun j=>m.iw H _ (P.b3.unique j)) ?_
 intro j
 obtain⟨p,hp⟩:=m.W.bq j
 exact List.ne_nil_of_mem ((P.lM H j (.inl p)).mpr hp)
lemma nN(p:m.ky H):
  (P.c5 H).next (.inr p)= .inl p.val:=by
 let j:=m.X.aw p.val
 obtain⟨u,v,w⟩:=List.append_of_mem ((P.b3.aw j p.val).mpr rfl)
 have he:P.bW H j=(u.flatMap (m.bn H)++[.inl p.val])++
   .inr p::v.flatMap (m.bn H):=by
  rw[bW,w,List.flatMap_append,List.flatMap_cons,List.append_assoc]
  rw[bn,dif_pos p.property]
  rfl
 rw[(P.c5 H).order _ _ _ _ he,←List.append_assoc,List.getLast?_concat]
 rfl
lemma nO(p:Fin m.af):
  (P.c5 H).next (.inl p)=m.g3 H (m.W.next p):=by
 let j:=m.X.aw p
 obtain⟨u,v,w⟩:=List.append_of_mem ((P.b3.aw j p).mpr rfl)
 let oI:List (m.bR H):=if h:m.dR H p then[.inr ⟨p,h⟩]else[]
 let f:=m.bn H
 have he:P.bW H j=u.flatMap f++ .inl p::(oI++v.flatMap f):=by
  rw[bW,w,List.flatMap_append,List.flatMap_cons]
  change _++(([.inl p]++oI)++_)=_
  rw[List.append_assoc];rfl
 have hs: .inl p::((oI++v.flatMap f)++u.flatMap f)=(p::(v++u)).flatMap f:=by
  rw[List.flatMap_cons,List.flatMap_append,List.append_assoc]
  change _=([.inl p]++oI)++_
  rw[List.append_assoc];rfl
 rw[(P.c5 H).order _ _ _ _ he,P.order _ _ _ _ w]
 apply Option.some.inj
 rw[←List.getLast?_cons,hs,m.rY,List.getLast?_cons]
 rfl
lemma rZ(p:m.bR H)(t:ℕ)
  (ht:t< m.X.k (m.bF H p)):
  m.a0 H (aV (m.b4 H p t))=
   m.a0 H (m.b4 H ((P.c5 H).next p) t):=by
 rcases p with p|p
 ·have hn:t< m.X.k (m.X.aw (m.W.next p)):=by rw[m.W.c9];exact ht
  rw[P.nO]
  change(m.X.aI (aV (m.aj.bL p t)),
   decide (m.X.aD (aV (m.aj.bL p t))∈H))=_
  rw[m.aj.gX p t ht,m.aj.kx p t ht]
  unfold g3
  split
  ·rename_i h
   rw[b4,a0]
   rw[m.lJ]at h
   rcases h with⟨h,k⟩|⟨h,k⟩<;>simp[h,k]
  ·rename_i h
   rw[b4,a0,Prod.mk.eta,m.aj.dc _ t hn]
   rw[m.lJ]at h
   by_cases a:m.W.au (m.W.next p)∈H<;>
    by_cases b:m.X.dG (m.W.au p)∈H<;>simp[a,b]at h⊢
 ·rw[P.nN]
  simp only[b4,aV,a0,Bool.not_not,Prod.mk.eta,
   m.aj.dc p.val t ht]
def cG(cB:m.bI):
  cb (Fin m.aJ×Bool) (Fin m.a1⊕Fin m.aJ) (Fin m.aA⊕Unit)
   (Fin m.aR) (m.bR H) (Σ j:Fin m.aR,Fin (m.X.k j)) where
 aI:=m.a0 H
 aD:=m.a8
 au:=m.d7 H
 bh:=m.b4 H
 aw:=m.bF H
 k:=m.X.k
 face:=Equiv.refl _
 w:=P.bW H
 bD:=P.c5 H
 ij j:=m.iw H _ (P.b3.unique j)
 cj:=m.cj
 aM := by
  rintro(e|v) b
  ·simp only[a8,m.aj.aM,ab.ba.aT.ai,
       ab.ba.aT.dG,
       Equiv.apply_symm_apply]
  ·rfl
 bA:=by
  rintro(p|p) t ht
  ·rw[b4,a8,Prod.mk.eta,m.aj.dc p t ht,d7]
  ·rfl
 gX:=P.rZ H
 b7:=by
  obtain⟨v⟩:=m.je
  rintro(a|⟨⟩)
  ·obtain⟨⟨e,b⟩,_⟩:=m.iN cB v
   obtain⟨f,hf⟩:=P.fy e a
   exact⟨.inl f,congrArg Sum.inl hf⟩
  ·exact⟨.inr v,rfl⟩
end al
end aa.ak
namespace aa
open Set Topology
open scoped unitInterval
variable{α X:Type*}[TopologicalSpace X]
private def th(n:ℕ)(f:C(I×I,X)):C(I×ℝ,X):=
 f.comp ⟨fun z=>(z.1,projIcc 0 1 zero_le_one (z.2-n)),
  continuous_fst.prodMk (continuous_projIcc.comp (continuous_snd.sub continuous_const))⟩
private lemma ka(n:ℕ)(f:C(I×I,X))(t r:I):
  th n f (t,(n:ℝ)+(r:ℝ))=f (t,r):=by
 change f (t,projIcc 0 1 zero_le_one ((n:ℝ)+(r:ℝ)-n))=_
 rw[add_sub_cancel_left,projIcc_of_mem _ r.property]
private lemma ti(l:List α)(ne:l≠[])(f:α→C(I×I,X))
  (mZ:∀(u:List α) (p q:α) (v:List α),l=u++q::p::v→
    ∀t:I,f p (t,1)=f q (t,0)):
  ∃h:C(I×ℝ,X),∀(u:List α) (p:α) (v:List α),l=u++p::v→
   ∀t r:I,h (t,(v.length:ℝ)+(r:ℝ))=f p (t,r):=by
 induction l with
 | nil=>exact(ne rfl).elim
 | cons a l ih=>
  cases l with
  | nil=>
   refine⟨th 0 (f a),?_⟩
   intro u p v aW t r
   cases u with
   | nil=>
    obtain⟨rfl,rfl⟩:=List.cons.inj aW
    exact ka _ _ _ _
   | cons x u=>simp at aW
  | cons b l=>
   obtain⟨h,hh⟩:=ih (by simp) (fun u p q v aW=>
    mZ (a::u) p q v (congrArg (List.cons a) aW))
   let n:=(b::l).length
   let g:=th n (f a)
   have x0 (z:I×ℝ) (hz:z.2=n):h z=g z:=by
    rcases z with⟨t,s⟩
    change s=n at hz
    subst s
    have left:h (t,(n:ℝ))=f b (t,1):=by
     simpa only[n,List.length_cons,Nat.cast_succ,Set.Icc.coe_one]using
      hh [] b l rfl t 1
    have right:g (t,(n:ℝ))=f a (t,0):=by
     simpa only[Set.Icc.coe_zero,add_zero]using ka n (f a) t 0
    exact left.trans ((mZ [] b a l rfl t).trans right.symm)
   let k:C(I×ℝ,X):=⟨fun z=>if z.2≤(n:ℝ)then h z else g z,
    h.continuous.if_le g.continuous continuous_snd continuous_const x0⟩
   refine⟨k,?_⟩
   intro u p v aW t r
   cases u with
   | nil=>
    obtain⟨rfl,rfl⟩:=List.cons.inj aW
    let z:=(t,(n:ℝ)+(r:ℝ))
    have bound:(n:ℝ)≤z.2:=le_add_of_nonneg_right r.property.1
    change(if z.2≤(n:ℝ)then h z else g z)=_
    rw[←ka n (f a) t r]
    split
    ·rename_i yG
     exact x0 z (le_antisymm yG bound)
    ·rfl
   | cons x u=>
    have tail:b::l=u++p::v:=(List.cons.inj aW).2
    have hn:v.length+1≤n:=by
     change v.length+1≤(b::l).length
     rw[tail,List.length_append,List.length_cons]
     omega
    have bound:(v.length:ℝ)+(r:ℝ)≤n:=
     (add_le_add_right r.property.2 _).trans (by exact_mod_cast hn)
    change(if(v.length:ℝ)+(r:ℝ)≤n then h _ else g _)=_
    rw[if_pos bound]
    exact hh u p v tail t r
lemma kX(l:List α)(ne:l≠[])(f:α→C(I×I,X))
  (mZ:∀(u:List α) (p q:α) (v:List α),l=u++q::p::v→
    ∀t:I,f p (t,1)=f q (t,0)):
  ∃h:C(I×I,X),∀(u:List α) (p:α) (v:List α),l=u++p::v→
   ∀t s r:I,(s:ℝ)*(l.length:ℝ)=(v.length:ℝ)+(r:ℝ)→
    h (t,s)=f p (t,r):=by
 obtain⟨h,hh⟩:=ti l ne f mZ
 refine⟨h.comp ⟨fun z=>(z.1,(z.2:ℝ)*(l.length:ℝ)),
  continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).mul continuous_const)⟩,?_⟩
 intro u p v aW t s r time
 change h (t,(s:ℝ)*(l.length:ℝ))=_
 rw[time]
 exact hh u p v aW t r
end aa
namespace aa
open Set Topology
open scoped unitInterval
namespace cR
open aK
variable{J L:Type}{G:Type*}[TopologicalSpace G]{x:G}(b:cE L x)(w:J→List (L×Bool))
def fA(a:L×Bool):Path x x:=
 if a.2 then b.edge a.1 else(b.edge a.1).symm
lemma g4(a:L×Bool)(t:I):
  fA b a t=b.edge a.1 (if a.2 then t else unitInterval.symm t):=by
 unfold fA
 split<;>rfl
def xj(p:J→Path x x):Prop:=
 ∀j a u v,w j=u++a::v→∀t s:I,
  (s:ℝ)*((w j).length:ℝ)=(v.length:ℝ)+(t:ℝ)→
  p j s=b.edge a.1 (if a.2 then t else unitInterval.symm t)
lemma mg(ne:∀j,w j≠[]):∃p,xj b w p:=by
 let f (a:L×Bool):C(I×I,G):=
  ⟨fun z=>fA b a z.2,(fA b a).continuous.comp continuous_snd⟩
 have mZ (j:J) (u:List (L×Bool)) (a c:L×Bool) (v:List (L×Bool))
   (_:w j=u++c::a::v) (t:I):f a (t,1)=f c (t,0):=
  (fA b a).target.trans (fA b c).source.symm
 choose h val using fun j=>kX (w j) (ne j) f (mZ j)
 have first (j:J):h j (0,0)=x:=by
  let a:=(w j).getLast (ne j)
  have hw:w j=(w j).dropLast++a::[]:=
   (List.dropLast_append_getLast (ne j)).symm
  rw[val j _ _ _ hw 0 0 0 (by simp)]
  exact(fA b a).source
 have gR (j:J):h j (0,1)=x:=by
  obtain⟨a,v,hw⟩:=List.exists_cons_of_ne_nil (ne j)
  rw[val j [] a v hw 0 1 1 (by simp[hw])]
  exact(fA b a).target
 let p (j:J):Path x x:=⟨⟨fun s=>h j (0,s),(h j).continuous.comp
  (continuous_const.prodMk continuous_id)⟩,first j,gR j⟩
 exact⟨p,fun j a u v hw t s ht=>(val j u a v hw 0 s t ht).trans (g4 b a t)⟩
variable(p:J→Path x x)
def r0(j:J):C(I×I,G):=
 ⟨fun z=>p j z.2,(p j).continuous.comp continuous_snd⟩
lemma closed(j:J)(t:I):r0 p j (t,1)=r0 p j (t,0):=
 (p j).target.trans (p j).source.symm
def jJ(j:J):C(bu.S,G):=ov (r0 p) (closed p) j
end cR
end aa
namespace aa.mm
open Set Metric Topology ab.e5
variable{G J:Type u}[TopologicalSpace G]
structure d8(r:J→C(bu.S,G))where
 aU:Type u
 [rp:TopologicalSpace aU]
 [me:CompactSpace aU]
 [iK:T2Space aU]
 cq:C(G,aU)
 injective:Function.Injective cq
 ck:J→C(aO 2,aU)
 boundary:∀j s,ck j (aG 2 s)=cq (r j s)
 en:∀j (z:aO 2), ‖z.val‖ <1→∀g,ck j z≠cq g
 unique:∀j (z:aO 2), ‖z.val‖ <1→∀k w,ck j z=ck k w→j=k∧z=w
 bk:∀x,(∃g,cq g=x)∨∃j z,ck j z=x
instance d8.iT{r:J→C(bu.S,G)}(A:d8 r):TopologicalSpace A.aU:=A.rp
instance d8.iC{r:J→C(bu.S,G)}(A:d8 r):CompactSpace A.aU:=A.me
instance d8.iH{r:J→C(bu.S,G)}(A:d8 r):T2Space A.aU:=A.iK
namespace vi
abbrev kO (G J:Type u):=G⊕Σ _:J,aO 2
abbrev u3 (G J:Type u):=G⊕Σ _:J,bu.S
def jM:C(u3 G J,kO G J):=
 ⟨Sum.elim Sum.inl (fun p=> .inr ⟨p.1,aG 2 p.2⟩),
  continuous_sum_dom.mpr ⟨continuous_inl,continuous_sigma fun _=>
   continuous_inr.comp (continuous_sigmaMk.comp (aG 2).continuous)⟩⟩
lemma kY:Function.Injective (jM (G:=G) (J:=J)):=by
 rintro(g|⟨j,s⟩) (h|⟨k,t⟩) he
 ·exact congrArg Sum.inl (Sum.inl.inj he)
 ·cases he
 ·cases he
 ·obtain⟨rfl,zR⟩:=Sigma.mk.inj (Sum.inr.inj he)
  have yQ:aG 2 s=aG 2 t:=eq_of_heq zR
  have hs:s=t:=Subtype.ext (congrArg (fun z:aO 2=>z.val) yQ)
  rw[hs]
variable(r:J→C(bu.S,G))
def nn:C(u3 G J,G):=
 ⟨Sum.elim id (fun p=>r p.1 p.2),
   continuous_sum_dom.mpr ⟨continuous_id,continuous_sigma fun j=>(r j).continuous⟩⟩
def vM(x y:kO G J):Prop:=
 x=y∨∃a b:u3 G J,jM a=x∧jM b=y∧nn r a=nn r b
lemma ng:Equivalence (vM r) where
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
  obtain rfl:=kY hc
  exact .inr ⟨a,d,rfl,rfl,he.trans hd⟩
variable[CompactSpace G][T2Space G][Finite J]
lemma closed:IsClosed {z:kO G J×kO G J | vM r z.1 z.2}:=by
 let f:u3 G J×u3 G J→kO G J×kO G J:=fun v=>(jM v.1,jM v.2)
 have hf:Continuous f:=(jM.continuous.comp continuous_fst).prodMk
  (jM.continuous.comp continuous_snd)
 let K:={v:u3 G J×u3 G J | nn r v.1=nn r v.2}
 have hk:IsClosed K:=isClosed_eq ((nn r).continuous.comp continuous_fst)
  ((nn r).continuous.comp continuous_snd)
 have he:{z:kO G J×kO G J | vM r z.1 z.2}=
   {z | z.1=z.2}∪f '' K:=by
  ext ⟨x,y⟩
  constructor
  ·rintro(h|⟨a,b,rfl,rfl,h⟩)
   ·exact .inl h
   ·exact .inr ⟨(a,b),h,rfl⟩
  ·rintro(h|⟨⟨a,b⟩,sJ,yd⟩)
   ·exact .inl h
   ·exact .inr ⟨a,b,congrArg Prod.fst yd,congrArg Prod.snd yd,sJ⟩
 rw[he]
 exact(isClosed_eq continuous_fst continuous_snd).union (hk.isCompact.image hf).isClosed
omit [CompactSpace G] [T2Space G] [Finite J]in
lemma bK{j:J}{z:aO 2}(hz: ‖z.val‖ <1){y:kO G J}
  (h:vM r (.inr ⟨j,z⟩) y):(.inr ⟨j,z⟩:kO G J)=y:=by
 rcases h with he|⟨a,b,he,_⟩
 ·exact he
 rcases a with g|⟨k,s⟩
 ·cases he
 obtain⟨rfl,hs⟩:=Sigma.mk.inj (Sum.inr.inj he)
 have eq:aG 2 s=z:=eq_of_heq hs
 rw[←eq]at hz
 have pR: ‖s.val‖ =1:=by simpa only[mem_sphere,dist_zero_right]using s.property
 exact False.elim (hz.ne pR)
omit [CompactSpace G] [T2Space G] [Finite J]in
lemma r2{a:u3 G J}{g:G}(h:jM a= .inl g):nn r a=g:=
 congrArg (nn r) (kY (show jM a=jM (.inl g:u3 G J)from h))
def qR:d8 r:=by
 let p:=kW.lD (vM r) (ng r) (closed r)
 refine
  { aU := p.aU
    cq:=⟨fun g=>p.dr (.inl g),p.dr.continuous.comp continuous_inl⟩
    injective:= ?_
    ck:=fun j=>⟨fun z=>p.dr (.inr ⟨j,z⟩),
     p.dr.continuous.comp (continuous_inr.comp continuous_sigmaMk)⟩
    boundary:= ?_
    en:= ?_
    unique:= ?_
    bk:= ?_}
 ·intro g h he
  rcases (p.j6 _ _).mp he with he|⟨a,b,ha,hb,sJ⟩
  ·exact Sum.inl.inj he
  ·exact(r2 r ha).symm.trans (sJ.trans (r2 r hb))
 ·intro j s
  exact(p.j6 _ _).mpr (.inr ⟨.inr ⟨j,s⟩,.inl (r j s),rfl,rfl,rfl⟩)
 ·intro j z hz g he
  cases bK r hz ((p.j6 _ _).mp he)
 ·intro j z hz k w he
  obtain⟨rfl,hw⟩:=Sigma.mk.inj (Sum.inr.inj (bK r hz ((p.j6 _ _).mp he)))
  exact⟨rfl,eq_of_heq hw⟩
 ·intro x
  obtain⟨g|⟨j,z⟩,rfl⟩:=p.aQ.surjective x
  ·exact .inl ⟨g,rfl⟩
  ·exact .inr ⟨j,z,rfl⟩
end vi
end aa.mm
namespace aa.aE
open Set Metric Topology
open cC.ah.aN cC.ah.aL
open ab.e5 (aG)
open mm
variable{V E J:Type}{v:E×Bool→V}(G:aE.{u} V E v)(r:J→C(bu.S,G.aU))
abbrev g5 [Finite J]:=
 vi.qR (fun j:ULift.{u} J=>r j.down)
namespace lN
variable[Finite J]{X:Type u}[TopologicalSpace X][T2Space X](e:(G.g5 r).aU≃ₜ X)
def cq:C(G.aU,X):=
 ⟨fun x=>e ((G.g5 r).cq x),e.continuous.comp (G.g5 r).cq.continuous⟩
def ck(j:J):C(aO 2,X):=
 ⟨fun z=>e ((G.g5 r).ck ⟨j⟩ z),e.continuous.comp ((G.g5 r).ck ⟨j⟩).continuous⟩
omit [T2Space X]in
lemma jJ(j:J)(z:bu.S):
  ck G r e j (aG 2 z)=cq G r e (r j z):=
 congrArg e ((G.g5 r).boundary ⟨j⟩ z)
def aj:ay X J 2 where
 aF:=range (cq G r e)
 c0:=(isCompact_range (cq G r e).continuous).isClosed
 an:=ck G r e
 boundary:=by
  intro j z hz
  let s:bu.S:=⟨z.val,by rwa[mem_sphere,dist_zero_right]⟩
  exact⟨r j s,(jJ G r e j s).symm⟩
 bK:=by
  rintro j z hz ⟨y,hy⟩
  exact(G.g5 r).en ⟨j⟩ z hz y (e.injective hy.symm)
 bx:=by
  intro j k z w hz _ he
  obtain⟨h,h'⟩:=(G.g5 r).unique ⟨j⟩ z hz ⟨k⟩ w (e.injective he)
  exact⟨congrArg ULift.down h,h'⟩
 aQ := by
  let:CompactSpace (range (cq G r e)):=
   isCompact_iff_compactSpace.mp (isCompact_range (cq G r e).continuous)
  refine IsQuotientMap.of_surjective_continuous ?_
   (continuous_sum_dom.mpr ⟨continuous_subtype_val,
       continuous_sigma fun j=>(ck G r e j).continuous⟩)
  intro y
  obtain⟨w,rfl⟩:=e.surjective y
  rcases (G.g5 r).bk w with⟨x,rfl⟩|⟨⟨j⟩,z,rfl⟩
  ·exact⟨.inl ⟨cq G r e x,mem_range_self x⟩,rfl⟩
  ·exact⟨.inr ⟨j,z⟩,rfl⟩
def ax:G.aU≃ₜ (aj G r e).aF:=
 Continuous.homeoOfEquivCompactToT2
  (f:=Equiv.ofInjective (cq G r e) (e.injective.comp (G.g5 r).injective))
  ((cq G r e).continuous.subtype_mk _)
lemma attach(j:J)(s:bu.S):
  dB.attach (aj G r e) j s=ax G r e (r j s):=
 Subtype.ext (jJ G r e j s)
end lN
end aa.aE
namespace aa.aE
open Set Topology ab.Topology
open cC.ah.aN (aO cM)
open cC.ah.aL
open scoped unitInterval
open ab.Topology.aY.SI
variable{V E J:Type}{v:E×Bool→V}[Finite V][Finite E][Finite J]
namespace bB
variable{X:Type u}[TopologicalSpace X][T2Space X]{G:aE.{u} V E v}{a:ay X J 2}(m:u6 G a)
lemma m0(n:ℕ)(i:Cell.{u} V E J n)(z:aO n):
  RelCWComplex.map (C:=(univ:Set (aZ m).ag)) n i z.val=
   pV m (dP m n i z):=by
 apply Subtype.ext
 exact(oK.oL (aZ m) n i z.val (mem_univ _)).trans
  (cI m i z.val z.property)
end bB
lemma np(G:aE.{u} V E v)(r:J→C(bu.S,G.aU)):Nonempty (G.j8 r):=by
 let e:=Homeomorph.refl (G.g5 r).aU
 let m:bB.u6 G (lN.aj G r e):=⟨lN.ax G r e⟩
 let h:=bB.pV m
 refine⟨{
  aZ:=bB.aZ m
  finite:=bB.rN m
  aj:=lN.aj G r h
  ax:=lN.ax G r h
  aJ:=bB.aJ
  a1:=bB.a1
  aR:=bB.aR
  attach:=lN.attach G r h
  point:=fun i=>bB.m0 m 0 (.point i) (cM 0)
  aS:= ?_
  an:=fun j z=>bB.m0 m 2 (.face j) z}⟩
 intro i t
 let z:=aP.eM (fun _:Fin 1=>t)
 have ht:aK.bB.time z=t:=congrFun
  (aP.dC (fun _:Fin 1=>t)) 0
 refine(bB.m0 m 1 (.edge i) z).trans ?_
 exact congrArg (fun s=>(lN.ax G r h (G.aS i s)).val) ht
end aa.aE
namespace aa
open Set Topology ab.Topology
open scoped unitInterval
private def aE.tX{L:Type}[Finite L]
  (G:aE.{u} Unit L (fun _=>()))
  {X:Type u}[TopologicalSpace X][T2Space X](h:G.aU≃ₜ X):
  aK.cE L (h (G.point ())) where
 edge l:=⟨⟨h∘G.aS l,h.continuous.comp (G.aS l).continuous⟩,
  congrArg h (G.zero l),congrArg h (G.one l)⟩
 aQ := by
  refine IsQuotientMap.of_surjective_continuous ?_
   (continuous_sum_dom.mpr ⟨continuous_const,continuous_sigma fun l=>
       h.continuous.comp (G.aS l).continuous⟩)
  intro x
  obtain⟨y,rfl⟩:=h.surjective x
  rcases G.bk y with⟨⟨⟩,rfl⟩|⟨l,t,rfl⟩
  ·exact⟨.inl (),rfl⟩
  ·exact⟨.inr ⟨l,t⟩,rfl⟩
 dA l t e:=G.dA l t () (h.injective e)
 bx l k s t ne e:=G.jP l k s t
  (by rintro rfl;exact ne (congrArg h (G.zero l)))
  (by rintro rfl;exact ne (congrArg h (G.one l))) (h.injective e)
open cR in
lemma r3{J L:Type}[Finite J][Finite L](w:J→List (L×Bool))
  (ne:∀j,w j≠[]):Nonempty (cR.{u} J L w):=by
 obtain⟨G⟩:=oy.{u} (fun _:L×Bool=>())
 obtain⟨p,hp⟩:=mg (G.tX (Homeomorph.refl _)) w ne
 obtain⟨A⟩:=G.np (jJ p)
 let q (j:J):=(p j).map A.ax.continuous
 refine⟨⟨A.aZ,A.finite,A.aj,_,G.tX A.ax,q,?_,?_,?_⟩⟩
 ·intro j s
  let z:bu.S:=⟨_,fj s 0 (.inr (.inr (.inr rfl)))⟩
  exact congrArg Subtype.val ((A.attach j z).trans
   (congrArg A.ax (ip (r0 p) (closed p) j s z rfl)))
 ·intro j s r gn
  let z:bu.S:=⟨_,fj s r (gn.imp_right fun h=>h.imp_right Or.inl)⟩
  exact congrArg Subtype.val ((A.attach j z).trans (congrArg A.ax
   ((ja (r0 p) (closed p) j s r z rfl gn).trans (p j).source)))
 ·exact fun j l u v hw t s ht=>congrArg A.ax (hp j l u v hw t s ht)
end aa
namespace aa.cb
open Set Topology
open scoped unitInterval
variable{V E L J R K:Type}(W:cb V E L J R K)
lemma pE(j:J):W.aW j≠[]:=by
 obtain⟨p,hp⟩:=W.bD.bq j
 exact List.ne_nil_of_mem (List.mem_map.mpr ⟨p,(W.bD.gL j p).mpr hp,rfl⟩)
lemma iu(B:cR.{u} J L W.aW)(j:J)(p:R)
  (u v:List R)(hw:W.w j=u++p::v)(t s:I)
  (ht:(s:ℝ)*((W.w j).length:ℝ)=(v.length:ℝ)+(t:ℝ)):
  B.dU j s=B.b.edge (W.au p).1
   (if(W.au p).2 then t else unitInterval.symm t):=by
 refine B.fx j (W.au p) (u.map W.au) (v.map W.au) ?_ t s ?_
 ·rw[aW,hw,List.map_append,List.map_cons]
 ·rwa[aW,List.length_map,List.length_map]
lemma qS[Finite V][Finite E][Nonempty V]
  (G:aE.{u} V E W.aI)(B:cR.{u} J L W.aW):
  ∃f:C(G.aU,B.aj.aF),Function.Surjective f∧(∀i,f (G.point i)=B.pt)∧
   ∀a t,f (W.a6 G a t)=
    B.b.edge (W.aD a).1 (if(W.aD a).2 then t else unitInterval.symm t):=by
 let p (e:E):=cR.fA B.b (W.aD (e,true))
 obtain⟨f,pt,edge⟩:=G.dT (fun _=>B.pt) (fun e=>(p e).toContinuousMap)
  (fun e=>(p e).source) (fun e=>(p e).target)
 have pA (a:E×Bool) (t:I):f (W.a6 G a t)=
   B.b.edge (W.aD a).1 (if(W.aD a).2 then t else unitInterval.symm t):=by
  rcases a with⟨e,_|_⟩
  ·change f (G.aS e (unitInterval.symm t))=
    B.b.edge (W.aD (e,false)).1
     (if(W.aD (e,false)).2 then t else unitInterval.symm t)
   have x1:W.aD (e,false)=((W.aD (e,true)).1,!(W.aD (e,true)).2):=
    W.aM e true
   refine(edge e _).trans ((cR.g4 B.b _ _).trans ?_)
   rw[x1]
   cases (W.aD (e,true)).2<;>simp
  ·exact(edge e t).trans (cR.g4 B.b _ t)
 refine⟨f,?_,pt,pA⟩
 intro y
 obtain⟨_|⟨l,t⟩,rfl⟩:=B.b.aQ.surjective y
 ·exact⟨_,pt (Classical.arbitrary V)⟩
 ·obtain⟨e,rfl⟩:=W.b7 l
  let a:E×Bool:=(e,true)
  change∃x,f x=B.b.edge (W.aD a).1 t
  by_cases h:(W.aD a).2=true
  ·exact⟨W.a6 G a t,by rw[pA,if_pos h]⟩
  ·exact⟨W.a6 G a (unitInterval.symm t),by rw[pA,if_neg h,unitInterval.symm_symm]⟩
end aa.cb
namespace aa.cb
open scoped unitInterval
variable{V E L J R K:Type}(W:cb V E L J R K)(G:aE.{u} V E W.aI)
lemma kz(a:E×Bool):W.a6 G a 0=G.point (W.aI a):=by
 rcases a with⟨e,_|_⟩<;>simp[a6,G.zero,G.one]
lemma vj(a:E×Bool):W.a6 G a 1=G.point (W.aI (aV a)):=by
 rcases a with⟨e,_|_⟩<;>simp[a6,aV,G.zero,G.one]
lemma p6(p:R)(n:ℕ)(hn:n<W.k (W.aw p)):
  W.a6 G (W.bh p n) 1=W.a6 G (W.bh (W.bD.next p) n) 0:=by
 rw[W.vj,W.kz,W.gX p n hn]
lemma gJ(j:J):W.w j≠[]:=by
 obtain⟨p,hp⟩:=W.bD.bq j
 exact List.ne_nil_of_mem ((W.bD.gL j p).mpr hp)
private lemma vk(j:J)(k:Fin (W.k j)):
  ∃h:C(I×I,G.aU),(∀t,h (t,1)=h (t,0))∧
   ∀p u v,W.w j=u++p::v→∀t s:I,
    (s:ℝ)*((W.w j).length:ℝ)=(v.length:ℝ)+(t:ℝ)→
    h (1,s)=W.a6 G (W.bh p k.val) t:=by
 let d (a:E×Bool):C(I×I,G.aU):=
  ⟨fun z=>W.a6 G a z.2,by
    rcases a with⟨e,_|_⟩
    ·exact(G.aS e).continuous.comp (unitInterval.continuous_symm.comp continuous_snd)
    ·exact(G.aS e).continuous.comp continuous_snd⟩
 let f (p:R):=d (W.bh p k.val)
 have mZ (u:List R) (p q:R) (v:List R) (aW:W.w j=u++q::p::v) (t:I):
   f p (t,1)=f q (t,0):=by
  have eq:=W.bD.order j p (u++[q]) v (by rw[aW,List.append_assoc];rfl)
  rw[←List.append_assoc,List.getLast?_concat]at eq
  have nM:=(W.bD.gL j p).mp (by simp[aW])
  rw[←show W.bD.next p=q from eq]
  exact W.p6 G p k.val (by rw[nM];exact k.isLt)
 obtain⟨h,val⟩:=kX (W.w j) (W.gJ j) f mZ
 refine⟨h,?_,fun p u v w t s=>val u p v w 1 s t⟩
 intro t
 obtain⟨a,v,w⟩:=List.exists_cons_of_ne_nil (W.gJ j)
 obtain⟨x,hx⟩:=((W.bD.iQ j a [] v w).resolve_left (by simp)).2
 have nM:=(W.bD.gL j a).mp (by simp[w])
 rw[val [] a v w t 1 1 (by simp[w]),val x _ [] (w.trans hx) t 0 0 (by simp)]
 exact W.p6 G a k.val (by rw[nM];exact k.isLt)
lemma tY:
  ∃f:K→C(I×I,G.aU),(∀i t,f i (t,1)=f i (t,0))∧
   ∀j (k:Fin (W.k j)) p u v,W.w j=u++p::v→∀t s:I,
    (s:ℝ)*((W.w j).length:ℝ)=(v.length:ℝ)+(t:ℝ)→
    f (W.face ⟨j,k⟩) (1,s)=W.a6 G (W.bh p k.val) t:=by
 choose h closed val using fun q:Σ j,Fin (W.k j)=>W.vk G q.1 q.2
 refine⟨fun i=>h (W.face.symm i),fun i=>closed _,?_⟩
 intro j k p u v aW t s time
 change h (W.face.symm (W.face ⟨j,k⟩)) (1,s)=_
 rw[W.face.symm_apply_apply]
 exact val ⟨j,k⟩ p u v aW t s time
end aa.cb
namespace aa.cb
open Set Topology ab.Topology
open cC.ah.aN
open scoped unitInterval
variable{V E L J R K:Type}(W:cb V E L J R K)
private lemma nY(j:J)(s:I):
  ∃p u v,∃t:I,W.w j=u++p::v∧
   (s:ℝ)*((W.w j).length:ℝ)=(v.length:ℝ)+(t:ℝ):=
 ak.al.gZ _ (W.gJ j) _ (mul_nonneg s.2.1 (Nat.cast_nonneg _))
  (mul_le_of_le_one_left (Nat.cast_nonneg _) s.2.2)
lemma nq[Finite V][Finite E][Finite J][Finite R][Finite K][Finite L]
  [Nonempty V]:∃S:c4.{u} W,∀i,S.f (S.A.ax (S.G.point i)).val=S.B.pt.val:=by
 obtain⟨G⟩:=oy.{u} W.aI
 obtain⟨H,closed,a6⟩:=W.tY G
 let r:=ov H closed
 obtain⟨A⟩:=G.np r
 obtain⟨B⟩:=r3.{u} W.aW W.pE
 obtain⟨f,b7,pt,edge⟩:=W.qS G B
 have tY (j:Σ j,Fin (W.k j)) (s:I):
   f (H (W.face j) (1,s))=B.dU j.1 s:=by
  obtain⟨p,u,v,t,aW,time⟩:=W.nY j.1 s
  have nM:=(W.bD.gL j.1 p).mp (by simp[aW])
  have hk:j.2.val<W.k (W.aw p):=by rw[nM];exact j.2.isLt
  rw[a6 j.1 j.2 p u v aW t s time,edge,W.bA p j.2.val hk,
   W.iu B j.1 p u v aW t s time]
 let l:C(A.aj.aF,B.aZ.ag):=
  ⟨fun x=>(f (A.ax.symm x)).val,
    continuous_subtype_val.comp (f.continuous.comp A.ax.symm.continuous)⟩
 let d (i:K):=B.aj.an (W.face.symm i).1
 have jJ (i:K) (z:aO 2) (hz: ‖z.val‖ =1):
   d i z=l ⟨A.aj.an i z,A.aj.boundary i z hz⟩:=by
  obtain⟨j,rfl⟩:=W.face.surjective i
  let y:bu.S:=⟨z.val,by rwa[Metric.mem_sphere,dist_zero_right]⟩
  obtain⟨s,t,eq,gn⟩:=eB y
  have he:z=aK.aB s t:=Subtype.ext eq
  change B.aj.an (W.face.symm (W.face j)).1 z=
   (f (A.ax.symm (dB.attach A.aj (W.face j) y))).val
  rw[A.attach,A.ax.symm_apply_apply,W.face.symm_apply_apply,he]
  change _=(f (ov H closed (W.face j) y)).val
  by_cases ht:t=0
  ·subst t
   rw[ip H closed _ s y eq,tY,B.a3]
  ·have h:s=0∨s=1∨t=1:=
    gn.imp_right fun h=>h.imp_right fun h=>h.resolve_right ht
   rw[ja H closed _ s t y eq h,tY,(B.dU j.1).source,B.bV _ _ _ h]
 obtain⟨g,fD,ck⟩:=dB.dT A.aj l d jJ
 have lu (j:Σ j,Fin (W.k j)) (z:aO 2):
   g (A.aj.an (W.face j) z)=B.aj.an j.1 z:=by
  refine(ck (W.face j) z).trans ?_
  simp only[d,W.face.symm_apply_apply]
 have aX (x:G.aU):g (A.ax x).val=(f x).val:=by
  refine(fD (A.ax x)).trans ?_
  change(f (A.ax.symm (A.ax x))).val=_
  rw[A.ax.symm_apply_apply]
 have a3 (i:K) (s:I):A.aj.an i (aK.aB s 0)=(A.ax (H i (1,s))).val:=by
  let y:bu.S:=⟨_,fj s 0 (.inr (.inr (.inr rfl)))⟩
  exact congrArg Subtype.val ((A.attach i y).trans
   (congrArg A.ax (ip H closed i s y rfl)))
 refine⟨⟨G,r,A,B,g,?_,?_,lu,?_,?_⟩,?_⟩
 ·intro y
  obtain⟨x|⟨j,z⟩,rfl⟩:=B.aj.aQ.surjective y
  ·obtain⟨a,rfl⟩:=b7 x
   exact⟨_,aX a⟩
  ·exact⟨_,lu ⟨j,⟨0,W.cj j⟩⟩ z⟩
 ·intro a t
  rw[aX,edge]
 ·intro j k p u v aW t s time
  rw[a3,a6 j k p u v aW t s time]
 ·intro i s t gn
  let y:bu.S:=⟨_,fj s t
   (gn.imp_right fun h=>h.imp_right Or.inl)⟩
  rw[a3]
  exact congrArg Subtype.val ((A.attach i y).trans
   (congrArg A.ax (ja H closed i s t y rfl gn)))
 ·intro i
  exact(aX _).trans (congrArg Subtype.val (pt i))
lemma aU[Finite V][Finite E][Finite J][Finite R][Finite K][Finite L]
  [Nonempty V]:Nonempty (c4.{u} W):=
 ⟨W.nq.choose⟩
end aa.cb
namespace aa.ak.al
open Set Topology ab.Topology
open cC.ah.aN
open scoped unitInterval
variable{m:ak.{u}}(P:al m)(H:Finset (Fin m.bt))(cB:m.bI)
include P cB in
lemma vl(p:m.bR H):
  m.b5 H (aV (m.d7 H p))=
   m.b5 H (m.d7 H ((P.c5 H).next p)):=by
 have bA (q:m.bR H):
   m.a8 (m.b4 H q 0)=m.d7 H q:=
  (P.cG H cB).bA q 0 (m.cj _)
 have h:(m.a0 H (aV (m.b4 H p 0))).2=
   (m.a0 H (m.b4 H ((P.c5 H).next p) 0)).2:=
  congrArg Prod.snd ((P.cG H cB).gX p 0 (m.cj _))
 rwa[←m.fU,←m.fU,m.ik,bA,bA]at h
def cH(cB:m.bI):
  cb Bool (Fin m.aA⊕Unit) (Fin m.aA⊕Unit)
   (Fin m.aR) (m.bR H) (Fin m.aR) where
 aI:=m.b5 H
 aD:=id
 au:=m.d7 H
 bh p _:=m.d7 H p
 aw:=m.bF H
 k _:=1
 face:={
  toFun:=Sigma.fst
  invFun:=fun j=>⟨j,0⟩
  left_inv:=by
   rintro⟨j,k⟩
   rw[Subsingleton.elim k 0]
  right_inv:=fun _=>rfl}
 w:=P.bW H
 bD:=P.c5 H
 ij:=(P.cG H cB).ij
 cj _:=Nat.zero_lt_one
 aM _ _:=rfl
 bA _ _ _:=rfl
 gX p _ _:=P.vl H cB p
 b7:=Function.surjective_id
structure gm(S:(P.cG H cB).c4.{u})(T:(P.cH H cB).c4.{u})where
 map:C(S.A.aZ.ag,T.A.aZ.ag)
 edge:∀a t,map (S.A.ax ((P.cG H cB).a6 S.G a t)).val=
  (T.A.ax ((P.cH H cB).a6 T.G (m.a8 a) t)).val
 ck:∀j z,map (S.A.aj.an j z)=T.A.aj.an j.1 z
lemma r4(S:(P.cG H cB).c4.{u})(T:(P.cH H cB).c4.{u}):
  Nonempty (P.gm H cB S T):=by
 obtain⟨f,_,edge⟩:=m.pB H S.G T.G
 have a6 (a:(Fin m.a1⊕Fin m.aJ)×Bool) (t:I):
   f ((P.cG H cB).a6 S.G a t)=
    (P.cH H cB).a6 T.G (m.a8 a) t:=edge a t
 let l:C(S.A.aj.aF,T.A.aZ.ag):=
  ⟨fun x=>(T.A.ax (f (S.A.ax.symm x))).val,continuous_subtype_val.comp
    (T.A.ax.continuous.comp (f.continuous.comp S.A.ax.symm.continuous))⟩
 have ax (x:S.G.aU):l (S.A.ax x)=(T.A.ax (f x)).val:=by
  change(T.A.ax (f (S.A.ax.symm (S.A.ax x)))).val=_
  rw[S.A.ax.symm_apply_apply]
 have a3 (j:Σ j:Fin m.aR,Fin (m.X.k j)) (s:I):
   ∃x:S.G.aU,S.A.aj.an j (aK.aB s 0)=(S.A.ax x).val∧
    T.A.aj.an j.1 (aK.aB s 0)=(T.A.ax (f x)).val:=by
  obtain⟨p,u,v,t,w,time⟩:=gZ _ ((P.cG H cB).gJ j.1) _
   (mul_nonneg s.2.1 (Nat.cast_nonneg _)) (mul_le_of_le_one_left (Nat.cast_nonneg _) s.2.2)
  have nM:=((P.cG H cB).bD.gL j.1 p).mp (by simp[w])
  have pA:m.a8 ((P.cG H cB).bh p j.2.val)=
    (P.cG H cB).au p:=
   (P.cG H cB).bA p j.2.val (by rw[nM];exact j.2.isLt)
  refine⟨_,S.a3 j.1 j.2 p u v w t s time,?_⟩
  rw[a6,pA]
  exact T.a3 j.1 (0:Fin 1) p u v w t s time
 have jJ (j:Σ j:Fin m.aR,Fin (m.X.k j)) (z:aO 2) (hz: ‖z.val‖ =1):
   T.A.aj.an j.1 z=l ⟨S.A.aj.an j z,S.A.aj.boundary j z hz⟩:=by
  have x2:∃x:S.G.aU,S.A.aj.an j z=(S.A.ax x).val∧
    T.A.aj.an j.1 z=(T.A.ax (f x)).val:=by
   rcases aK.bz z hz with h|h
   ·rw[←aK.bg z,h]
    exact a3 j _
   ·rw[←aK.bg z,S.bV _ _ _ h,T.bV _ _ _ h]
    exact a3 j 0
  obtain⟨x,hx,hy⟩:=x2
  exact hy.trans ((ax x).symm.trans (congrArg l (Subtype.ext hx.symm)))
 obtain⟨g,hl,hd⟩:=dB.dT S.A.aj l (fun j=>T.A.aj.an j.1) jJ
 refine⟨⟨g,?_,hd⟩⟩
 intro a t
 rw[hl,ax,a6]
end aa.ak.al
namespace aa
open Set Topology
open scoped unitInterval
variable{V E V' E':Type}
structure cK(v:E×Bool→V)(w:E'×Bool→V')where
 R:Set E
 point:V→V'
 edge:{e//e∉R}≃E'
 b7:Function.Surjective point
 eW:∀(e:R) (b:Bool),point (v (e.val,true))=point (v (e.val,b))
 c9:∀(r:V→V→Prop),Equivalence r→
  (∀(e:R) (b c:Bool),r (v (e.val,b)) (v (e.val,c)))→
  ∀x y,point x=point y→ r x y
 bh:∀e:{e//e∉R},∀b:Bool,point (v (e.val,b))=w (edge e,b)
namespace cK
variable{v:E×Bool→V}{w:E'×Bool→V'}(D:cK v w)(G:aE.{u} V E v)(F:aE.{u'} V' E' w)
structure wV where
 f:C(G.aU,F.aU)
 b7:Function.Surjective f
 aJ:∀i,f (G.point i)=F.point (D.point i)
 erase:∀e:D.R,∀t,f (G.aS e.val t)=F.point (D.point (v (e.val,true)))
 a7:∀e:{e//e∉D.R},∀t,f (G.aS e.val t)=F.aS (D.edge e) t
lemma wV.kA{D:cK v w}{G:aE.{u} V E v}
  {F:aE.{u'} V' E' w}(g:D.wV G F)(e:E')(t:I):
  g.f (G.aS (D.edge.symm e).val t)=F.aS e t:=by
 rw[g.a7,D.edge.apply_symm_apply]
lemma wV.g6{D:cK v w}{G:aE.{u} V E v}
  {F:aE.{u'} V' E' w}(g:D.wV G F)
  (r:G.aU→G.aU→Prop)(hr:Equivalence r)
  (fS:∀(e:D.R) (s t:I),r (G.aS e.val s) (G.aS e.val t))
  (x y:G.aU)(h:g.f x=g.f y):r x y:=by
 have wW (z:G.aU):
   (∃i,r z (G.point i)∧g.f z=F.point (D.point i))∨
   ∃(e:{e//e∉D.R}) (t:I),¬(t=0∨t=1)∧G.aS e.val t=z:=by
  rcases G.bk z with⟨i,rfl⟩|⟨e,t,rfl⟩
  ·exact .inl ⟨i,hr.refl _,g.aJ i⟩
  by_cases he:e∈D.R
  ·refine .inl ⟨v (e,true),?_,g.erase ⟨e,he⟩ t⟩
   rw[←G.zero]
   exact fS ⟨e,he⟩ t 0
  by_cases ht:t=0∨t=1
  ·rcases ht with rfl|rfl
   ·rw[G.zero]
    exact .inl ⟨_,hr.refl _,g.aJ _⟩
   ·rw[G.one]
    exact .inl ⟨_,hr.refl _,g.aJ _⟩
  exact .inr ⟨⟨e,he⟩,t,ht,rfl⟩
 rcases wW x with⟨a,rx,hx⟩|⟨e,s,hs,rfl⟩<;>
  rcases wW y with⟨b,ry,hy⟩|⟨d,t,ht,rfl⟩
 ·refine hr.trans rx (hr.trans ?_ (hr.symm ry))
  refine D.c9 (fun i j=>r (G.point i) (G.point j))
   ⟨fun _=>hr.refl _,fun h=>hr.symm h,fun h k=>hr.trans h k⟩ ?_ a b
   (F.jG (hx.symm.trans (h.trans hy)))
  intro e i j
  cases i<;>cases j<;>simp only[←G.zero,←G.one]<;>exact fS e _ _
 ·rw[hx,g.a7]at h
  exact(ht (F.dA _ t _ h.symm)).elim
 ·rw[g.a7,hy]at h
  exact(hs (F.dA _ s _ h)).elim
 ·rw[g.a7,g.a7]at h
  obtain⟨he,rfl⟩:=F.jP _ _ s t (fun h=>hs (.inl h)) (fun h=>hs (.inr h)) h
  rw[D.edge.injective he]
  exact hr.refl _
lemma map[Finite E][Finite V]:Nonempty (D.wV G F):=by
 classical
 let q (e:E):C(I,F.aU):=
  if h:e∈D.R then ContinuousMap.const _ (F.point (D.point (v (e,true))))
  else F.aS (D.edge ⟨e,h⟩)
 have zero (e:E):q e 0=F.point (D.point (v (e,true))):=by
  by_cases h:e∈D.R
  ·unfold q
   rw[dif_pos h]
   rfl
  ·unfold q
   rw[dif_neg h,F.zero,←D.bh]
 have one (e:E):q e 1=F.point (D.point (v (e,false))):=by
  by_cases h:e∈D.R
  ·unfold q
   rw[dif_pos h]
   exact congrArg F.point (D.eW ⟨e,h⟩ false)
  ·unfold q
   rw[dif_neg h,F.one,←D.bh]
 obtain⟨f,aJ,aS⟩:=G.dT (fun i=>F.point (D.point i)) q zero one
 have erase (e:D.R) (t:I):
   f (G.aS e.val t)=F.point (D.point (v (e.val,true))):=by
  rw[aS]
  unfold q
  rw[dif_pos e.property]
  rfl
 have a7 (e:{e//e∉D.R}) (t:I):
   f (G.aS e.val t)=F.aS (D.edge e) t:=by
  rw[aS]
  unfold q
  rw[dif_neg e.property]
 refine⟨⟨f,?_,aJ,erase,a7⟩⟩
 intro y
 rcases F.bk y with⟨j,rfl⟩|⟨e,t,rfl⟩
 ·obtain⟨i,rfl⟩:=D.b7 j
  exact⟨_,aJ i⟩
 ·obtain⟨d,rfl⟩:=D.edge.surjective e
  exact⟨_,a7 d t⟩
end cK
end aa
namespace aa.ak
open Set ab.ba
def mn{A B:Type}(v:A×Bool→Bool)(a:A)
  (bh:Function.Surjective (fun b=>v (a,b)))
  (edge:{e//e∉({a}:Set A)}≃B):
  cK v (fun _:B×Bool=>()) where
 R:={a}
 point _:=()
 edge:=edge
 b7 _:=⟨true,rfl⟩
 eW _ _:=rfl
 c9:=by
  intro r _ dT x y _
  obtain⟨b,rfl⟩:=bh x
  obtain⟨c,rfl⟩:=bh y
  exact dT ⟨a,rfl⟩ b c
 bh _ _:=rfl
variable(m:ak.{u})(i:Fin m.bt)(H:Finset (Fin m.bt))
def qT:
  {e//e∉({.inr ()}:Set (Fin m.aA⊕Unit))}≃Fin m.aA where
 toFun:=by
  rintro⟨l|⟨⟩,h⟩
  ·exact l
  ·exact(h rfl).elim
 invFun l:=⟨.inl l,by simp⟩
 left_inv:=by
  rintro⟨l|⟨⟩,h⟩
  ·rfl
  ·exact(h rfl).elim
 right_inv _:=rfl
def qU:
  {e//e∉({.inl (m.X.ai i)}:Set (Fin m.aA⊕Unit))}≃Fin m.aA where
 toFun e:=Sum.elim id (fun _=>m.X.ai i) e.val
 invFun l:=
  if h:l=m.X.ai i then⟨.inr (),by simp⟩else⟨.inl l,by simpa using h⟩
 left_inv:=by
  rintro⟨l|⟨⟩,h⟩
  ·have ne:l≠m.X.ai i:=by simpa using h
   simp[ne]
  ·simp
 right_inv:=by
  intro l
  by_cases h:l=m.X.ai i<;>simp[h]
def wx:cK (m.b5 H) (fun _:Fin m.aA×Bool=>()):=
 mn (m.b5 H) (.inr ()) (fun b=>⟨!b,Bool.not_not b⟩) m.qT
variable(hi:i∈H)(ho:m.X.dG i∉H)
include hi ho in
lemma oT:
  Function.Surjective (fun b:Bool=>m.b5 H (.inl (m.X.ai i),b)):=by
 intro b
 cases b
 ·refine⟨!(m.X.ao i).2,?_⟩
  change decide (m.X.dG i∈H)=false
  exact decide_eq_false ho
 ·refine⟨(m.X.ao i).2,?_⟩
  simp[b5,aT.ai,hi]
def nZ(hi:i∈H)(ho:m.X.dG i∉H):
  cK (m.b5 H) (fun _:Fin m.aA×Bool=>()):=
 mn (m.b5 H) (.inl (m.X.ai i))
  (m.oT i H hi ho) (m.qU i)
lemma m1:Set.InjOn (m.b5 H) {z | z.1∈(m.nZ i H hi ho).R}:=by
 rintro⟨e,b⟩ he ⟨f,c⟩ hf h
 change e= .inl (m.X.ai i)at he
 change f= .inl (m.X.ai i)at hf
 subst e f
 exact Prod.ext rfl (Finite.injective_iff_surjective.mpr (m.oT i H hi ho) h)
@[simp] lemma jz (l : Fin m.aA) :
  Sum.inl l∈(m.nZ i H hi ho).R↔l=m.X.ai i:=
 ⟨fun h=>Sum.inl.inj h,fun h=>congrArg Sum.inl h⟩
@[simp] lemma nP (j : Unit) :
  Sum.inr j∉(m.nZ i H hi ho).R:=by
 change Sum.inr j≠(Sum.inl (m.X.ai i):Fin m.aA⊕Unit)
 simp
end aa.ak
namespace aa
open cC.ah.aN
open scoped unitInterval
open ak.al
lemma pF{R X:Type*}(l:List R)(a7:R→Bool)
  (mN:l.filter a7≠[])(g:C(I,I))(hm:Monotone g)(_h0:g 0=0)(_h1:g 1=1)
  (tZ:∀(u:List R) (p:R) (v:List R),l=u++p::v→∀s t:I,
    (s:ℝ)*(l.length:ℝ)=(v.length:ℝ)+(t:ℝ)→
    (g s:ℝ)*((l.filter a7).length:ℝ)=
      ((v.filter a7).length:ℝ)+(if a7 p then(t:ℝ)else 0))
  (f d:I→X)
  (fS:∀(a:R) (u v:List R),l=u++a::v→a7 a=false→∀s t:I,
    (v.length:ℝ)≤(s:ℝ)*l.length→(s:ℝ)*l.length≤(v.length:ℝ)+1→
    (v.length:ℝ)≤(t:ℝ)*l.length→(t:ℝ)*l.length≤(v.length:ℝ)+1→
    f s=f t)
  (d9:∀(a:R) (u v:List R),l=u++a::v→a7 a=true→∀t s r:I,
    (s:ℝ)*(l.length:ℝ)=(v.length:ℝ)+(t:ℝ)→
    (r:ℝ)*((l.filter a7).length:ℝ)=((v.filter a7).length:ℝ)+(t:ℝ)→
    f s=d r)(s:I):f s=d (g s):=by
 have jK:l≠[]:=by rintro rfl;exact mN rfl
 have cj:0<((l.filter a7).length:ℝ):=Nat.cast_pos.mpr (List.length_pos_iff.mpr mN)
 obtain⟨a,u,v,t,aW,ht⟩:=gZ _ mN _ (mul_nonneg (g s).property.1 cj.le)
  (mul_le_of_le_one_left cj.le (g s).property.2)
 obtain⟨ha,x,y,hx,hy⟩:=qO a7 l a u v aW
 obtain⟨r,hr⟩:=nj l x a y hx t
 have hs:(g s:ℝ)*((l.filter a7).length:ℝ)=
   ((y.filter a7).length:ℝ)+(t:ℝ):=by rw[hy];exact ht
 have he:=tZ x a y hx r t hr
 rw[if_pos ha]at he
 have c9:g s=g r:=Subtype.ext (mul_right_cancel₀ cj.ne' (hs.trans he.symm))
 exact(qN l jK a7 g hm (fun p u v w t s=>tZ u p v w s t)
  f fS s r c9).trans (d9 a x y hx ha t r (g s) hr hs)
lemma wy{X:Type*}(g:C(I,I))(h0:g 0=0)(h1:g 1=1)
  (f d:aO 2→X)
  (a3:∀s,f (aK.aB s 0)=d (aK.aB (g s) 0))
  (xk:∀u v,u=0∨u=1∨v=1→f (aK.aB u v)=f (aK.aB 0 0))
  (xl:∀u v,u=0∨u=1∨v=1→d (aK.aB u v)=d (aK.aB 0 0))
  (z:aO 2)(hz: ‖z.val‖ =1):f z=d (cu.jt g z):=by
 rcases aK.bz z hz with h|h
 ·rw[←aK.bg z,h,cu.a3,a3]
 ·rw[←aK.bg z,cu.bV g h0 h1 _ _ h,xk _ _ h,xl _ _ h,a3,h0]
end aa
namespace aa
open Set Metric Topology ab.Topology
open cC.ah.aN cC.ah.aL
open scoped unitInterval
lemma qV{X Y J K:Type*}[TopologicalSpace X][TopologicalSpace Y]
  (a:ay X J 2)(b:ay Y K 2)(i:J≃K)(g:C(a.aF,b.aF))
  (time:J→C(I,I))(mono:∀j,Monotone (time j))
  (zero:∀j,time j 0=0)(one:∀j,time j 1=1)
  (jJ:∀j (z:aO 2) (hz: ‖z.val‖ =1),
    b.an (i j) (cu.jt (time j) z)=(g ⟨a.an j z,a.boundary j z hz⟩).val):
  ∃q:C(X,Y),
   (∀x:a.aF,q x.val=(g x).val)∧
   (∀j z,q (a.an j z)=b.an (i j) (cu.jt (time j) z))∧
   (Function.Surjective g→Function.Surjective q)∧
   ∀x y,q x=q y↔x=y∨
    ∃u v:a.aF,u.val=x∧v.val=y∧g u=g v:=by
 let d (j:J):=(b.an (i j)).comp (cu.jt (time j))
 obtain⟨q,fD,aj⟩:=dB.dT a ((cq b.aF).comp g) d jJ
 have an (j:J) (z:aO 2):
   q (a.an j z)=b.an (i j) (cu.jt (time j) z):=aj j z
 refine⟨q,fD,an,?_,?_⟩
 ·intro uZ y
  obtain⟨v|⟨k,w⟩,rfl⟩:=b.aQ.surjective y
  ·obtain⟨u,rfl⟩:=uZ v
   exact⟨u.val,fD u⟩
  ·obtain⟨j,rfl⟩:=i.surjective k
   obtain⟨z,rfl⟩:=cu.surjective (time j) (zero j) (one j) w
   exact⟨a.an j z,an j z⟩
 have sL (x:X) (hx:x∉a.aF):
   ∃(j:J) (z:aO 2), ‖z.val‖ <1∧ ‖(cu.jt (time j) z).val‖ <1∧
    a.an j z=x:=by
  obtain⟨v|⟨j,z⟩,rfl⟩:=a.aQ.surjective x
  ·exact(hx v.property).elim
  ·have hz:=lt_of_le_of_ne (ay.bj z) (fun h=>hx (a.boundary j z h))
   exact⟨j,z,hz,(cu.qE _ (mono j) (zero j) (one j) z).mpr hz,rfl⟩
 have gL (x:X):q x∈b.aF↔x∈a.aF:=by
  constructor
  ·intro h
   by_contra hx
   obtain⟨j,z,_,hz,rfl⟩:=sL x hx
   rw[an]at h
   exact b.bK (i j) _ hz h
  ·intro hx
   exact(fD ⟨x,hx⟩).symm▸(g ⟨x,hx⟩).property
 intro x y
 constructor
 ·intro he
  have c9:x∈a.aF↔y∈a.aF:=by rw[←gL,←gL,he]
  by_cases hx:x∈a.aF
  ·have hy:=c9.mp hx
   exact .inr ⟨⟨x,hx⟩,⟨y,hy⟩,rfl,rfl,Subtype.ext
    ((fD ⟨x,hx⟩).symm.trans (he.trans (fD ⟨y,hy⟩)))⟩
  have hy:y∉a.aF:=mt c9.mpr hx
  obtain⟨j,z,hz,xH,rfl⟩:=sL x hx
  obtain⟨k,w,_,uh,rfl⟩:=sL y hy
  rw[an,an]at he
  obtain⟨hk,eq⟩:=b.bx (i j) (i k) _ _ xH uh he
  obtain rfl:=i.injective hk
  rcases (cu.uo _ (mono j) z w).mp eq with rfl|⟨hv,_,_⟩
  ·exact .inl rfl
  ·have h:(aK.aB (aK.U z) (aK.Vt z)).val∈sphere 0 1:=
    aP.eo ⟨1,.inl hv⟩
   rw[aK.bg,mem_sphere,dist_zero_right]at h
   exact(hz.ne h).elim
 ·rintro(rfl|⟨u,v,rfl,rfl,h⟩)
  ·rfl
  ·exact(fD u).trans ((congrArg (cq b.aF) h).trans (fD v).symm)
end aa
namespace aa
open Topology Set
open scoped unitInterval
variable{Y Y' ι:Type*}[TopologicalSpace Y][TopologicalSpace Y']
structure cW(q:C(Y,Y'))(D:Set Y)(P:ι→Set Y):Prop where
 x3:Function.Surjective q
 g6:∀x y,q x=q y↔x=y∨∃i,x∈P i∧y∈P i
 closed:∀i,IsClosed (P i)
 bx:∀⦃i j⦄,i≠j→Disjoint (P i) (P j)
 bk:D=⋃i,P i
 zb:∀i,ContractibleSpace (P i)
namespace cW
variable{q:C(Y,Y')}{D:Set Y}{P:ι→Set Y}(h:cW q D P)
include h
lemma k7(i:ι):P i⊆D:=
 h.bk.symm▸subset_iUnion P i
lemma x4[Finite ι][CompactSpace Y][T2Space Y](k:∀i,C(I×P i,Y)):
  ∃K:C(I×D,Y),∀i (t:I) (x:P i),
   K (t,⟨x.val,h.k7 i x.property⟩)=k i (t,x):=by
 let:∀i,CompactSpace (P i):=
  fun i=>isCompact_iff_compactSpace.mp (h.closed i).isCompact
 let r:C((Σ i,I×P i),I×D):=
  ⟨fun z=>(z.2.1,⟨z.2.2.val,h.k7 z.1 z.2.2.property⟩),
    continuous_sigma fun i=>continuous_fst.prodMk
     ((continuous_subtype_val.comp continuous_snd).subtype_mk
       (fun z=>h.k7 i z.2.property))⟩
 have hr:IsQuotientMap r:=by
  apply IsQuotientMap.of_surjective_continuous _ r.continuous
  rintro⟨t,x,hx⟩
  rw[h.bk]at hx
  obtain⟨i,hi⟩:=mem_iUnion.mp hx
  exact⟨⟨i,t,x,hi⟩,rfl⟩
 let f:C((Σ i,I×P i),Y):=
  ⟨fun z=>k z.1 z.2,continuous_sigma fun i=>(k i).continuous⟩
 have hf:Function.FactorsThrough f r:=by
  rintro⟨i,t,x⟩ ⟨j,s,y⟩ he
  have ht:t=s:=congrArg Prod.fst he
  have hx:x.val=y.val:=congrArg (fun z:I×D=>z.2.val) he
  have sH:i=j:=by
   by_contra mN
   exact disjoint_left.mp (h.bx mN) x.property (hx.symm▸y.property)
  subst j
  exact congrArg (k i) (Prod.ext ht (Subtype.ext hx))
 exact⟨hr.lift f hf,fun i t x=>DFunLike.congr_fun (hr.lift_comp f hf) ⟨i,t,x⟩⟩
end cW
variable[CWComplex (Set.univ:Set Y)]
lemma jI[Finite ι][T2Space Y][T2Space Y']
  [CWComplex.Finite (Set.univ:Set Y)]
  (D:CWComplex.Subcomplex (Set.univ:Set Y))(P:ι→Set Y)(q:C(Y,Y'))
  (h:cW q D P):
  ∃e:ContinuousMap.HomotopyEquiv Y Y',e.toFun=q:=by
 let:CompactSpace Y:=⟨ab.cX.ct Set.univ⟩
 have vm (i:ι):∃a:P i,
   Nonempty ((ContinuousMap.id (P i)).Homotopy (ContinuousMap.const (P i) a)):=
  (contractible_iff_id_nullhomotopic _).mp (h.zb i)
 choose a ha using vm
 let c (i:ι):=(ha i).some
 let k (i:ι):C(I×P i,Y):=
  ⟨fun z=>(c i z).val,continuous_subtype_val.comp (c i).continuous⟩
 obtain⟨K,hK⟩:=h.x4 k
 have zero:∀d:D,K (0,d)=(ContinuousMap.id Y) d.val:=by
  rintro⟨x,hx⟩
  change x∈(D:Set Y)at hx
  rw[h.bk]at hx
  obtain⟨i,hi⟩:=mem_iUnion.mp hx
  exact(hK i 0 ⟨x,hi⟩).trans (congrArg Subtype.val ((c i).apply_zero ⟨x,hi⟩))
 obtain⟨H,z,vn⟩:=ab.cX.jR D
  (ContinuousMap.id Y) K zero
 have r5 (i:ι) (t:I) (x:P i):H (t,x.val)=(c i (t,x)).val:=
  (vn t ⟨x.val,h.k7 i x.property⟩).trans (hK i t x)
 have gR (i:ι) (x:P i):H (1,x.val)=(a i).val:=
  (r5 i 1 x).trans (congrArg Subtype.val ((c i).apply_one x))
 have jb (i:ι) (t:I) (x:P i):H (t,x.val)∈P i:=
  (r5 i t x).symm▸(c i (t,x)).property
 apply ab.n5.tS q h.x3 H z
 ·intro x y he
  rcases (h.g6 x y).mp he with rfl | ⟨i,hx,hy⟩
  ·rfl
  ·exact(gR i ⟨x,hx⟩).trans (gR i ⟨y,hy⟩).symm
 ·intro t x y he
  rcases (h.g6 x y).mp he with rfl | ⟨i,hx,hy⟩
  ·rfl
  ·exact(h.g6 _ _).mpr (.inr ⟨i,jb i t ⟨x,hx⟩,jb i t ⟨y,hy⟩⟩)
def bO(q:C(Y,Y')):Prop:=
 ∃(D:CWComplex.Subcomplex (Set.univ:Set Y)) (ι:Type) (_:Finite ι)
  (P:ι→Set Y),cW q D P
lemma bO.mk[Finite ι](D:CWComplex.Subcomplex (Set.univ:Set Y))
  (P:ι→Set Y)(q:C(Y,Y'))(h:cW q D P):bO q:=by
 let e:=(Finite.equivFin ι).symm
 refine⟨D,Fin (Nat.card ι),inferInstance,P∘e,h.x3,?_,fun i=>h.closed (e i),
  fun _ _ mN=>h.bx (e.injective.ne mN),h.bk.trans (e.surjective.iUnion_comp P).symm,
  fun i=>h.zb (e i)⟩
 intro x y
 rw[h.g6]
 refine or_congr_right ?_
 exact⟨fun⟨i,hi⟩=>by
  obtain⟨j,rfl⟩:=e.surjective i
  exact⟨j,hi⟩,fun⟨j,hj⟩=>⟨e j,hj⟩⟩
lemma bO.ng[T2Space Y][T2Space Y'][CWComplex.Finite (Set.univ:Set Y)]
  {q:C(Y,Y')}(h:bO q):
  ∃e:ContinuousMap.HomotopyEquiv Y Y',e.toFun=q:=by
 obtain⟨D,ι,hi,P,hP⟩:=h
 exact jI D P q hP
end aa
namespace aa
open Set Topology ab.Topology
open scoped unitInterval
namespace aC
variable{X ι:Type*}[TopologicalSpace X][T2Space X][CWComplex (univ:Set X)]
lemma nQ[Finite ι](p:ι→edge X):
  ∃D:CWComplex.Subcomplex (univ:Set X),
   (D:Set X)=⋃i,range ((cq (aX X)).comp (aS (p i))):=by
 let U:=⋃i,range ((cq (aX X)).comp (aS (p i)))
 have hc:IsClosed U:=isClosed_iUnion_of_finite fun i=>
  (isCompact_range ((cq (aX X)).comp (aS (p i))).continuous).isClosed
 let gS (n:ℕ):={i:RelCWComplex.cell (univ:Set X) n | RelCWComplex.openCell n i⊆U}
 refine⟨RelCWComplex.Subcomplex.mk U gS hc ?_,rfl⟩
 rw[empty_union]
 apply Subset.antisymm
 ·exact iUnion_subset fun _=>iUnion_subset fun i=>i.property
 ·intro x hx
  obtain⟨i,t,rfl⟩:=mem_iUnion.mp hx
  by_cases h:t=0∨t=1
  ·obtain⟨v,hv⟩:=f6 (p i) t h
   have hp:(point v).val∈U:=by
    rw[←hv]
    exact mem_iUnion.mpr ⟨i,t,rfl⟩
   have a7:v∈gS 0:=by
    rintro _ ⟨z,_,rfl⟩
    rw[Subsingleton.elim z 0]
    exact hp
   refine mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨⟨v,a7⟩,?_⟩⟩
   change(aS (p i) t).val∈RelCWComplex.openCell 0 v
   rw[hv]
   exact RelCWComplex.map_zero_mem_openCell 0 v
  ·have a7:p i∈gS 1:=by
    refine(RelCWComplex.openCell_subset_closedCell 1 (p i)).trans ?_
    rw[←lE (p i)]
    exact subset_iUnion (fun j=>range ((cq (aX X)).comp (aS (p j)))) i
   exact mem_iUnion.mpr ⟨1,mem_iUnion.mpr ⟨⟨p i,a7⟩,Classical.byContradiction
    fun hn=>h ((bb (p i) t).mp hn)⟩⟩
end aC
namespace aE
variable{V E J:Type}{v:E×Bool→V}(G:aE.{u} V E v)
private lemma r6(e:E)(t:I)(h:t=0∨t=1):
  ∃b:Bool,t=(if b then 0 else 1)∧G.aS e t=G.point (v (e,b)):=by
 rcases h with rfl|rfl
 ·exact⟨true,rfl,G.zero e⟩
 ·exact⟨false,rfl,G.one e⟩
lemma kc(R:Set E)(iR:Set.InjOn v {a:E×Bool | a.1∈R})
  (e f:R)(s t:I)(he:G.aS e.val s=G.aS f.val t):e=f∧s=t:=by
 by_cases hs:s=0∨s=1
 ·obtain⟨b,hb,hp⟩:=G.r6 e.val s hs
  have ht:=G.dA _ t _ (he.symm.trans hp)
  obtain⟨c,hc,hq⟩:=G.r6 f.val t ht
  have eq:(e.val,b)=(f.val,c):=iR e.property f.property
   (G.jG (hp.symm.trans (he.trans hq)))
  obtain⟨ef,rfl⟩:=Prod.mk.inj eq
  exact⟨Subtype.ext ef,hb.trans hc.symm⟩
 ·exact(G.jP _ _ s t (fun h=>hs (.inl h)) (fun h=>hs (.inr h)) he).imp_left
   fun h=>Subtype.ext h
namespace j8
open ab.Topology.aY.SI
variable{G:aE.{u} V E v}{r:J→C(bu.S,G.aU)}(A:G.j8 r){Y:Type*}[TopologicalSpace Y]
lemma oU(q:C(A.aZ.ag,Y))(R:Set E)[Finite R]
  (iR:Set.InjOn v {a:E×Bool | a.1∈R})
  (b7:Function.Surjective q)
  (g6:∀x y,q x=q y↔x=y∨∃e:R,
    (∃t,(A.ax (G.aS e.val t)).val=x)∧(∃t,(A.ax (G.aS e.val t)).val=y)):
  bO q:=by
 let d (e:R):C(I,A.aZ.ag):=
  ⟨fun t=>(A.ax (G.aS e.val t)).val,
    continuous_subtype_val.comp (A.ax.continuous.comp (G.aS e.val).continuous)⟩
 have eq (e f:R) (s t:I) (he:d e s=d f t):e=f∧s=t:=
  G.kc R iR e f s t (A.ax.injective (Subtype.ext he))
 obtain⟨D,hD⟩:=aC.nQ (X:=A.aZ.ag) (fun e:R=>A.a1 e.val)
 refine bO.mk D (fun e=>range (d e)) q
  ⟨b7,g6,fun e=>(isCompact_range (d e).continuous).isClosed,?_,?_,?_⟩
 ·intro e f zS
  apply Set.disjoint_left.mpr
  rintro _ ⟨s,rfl⟩ ⟨t,he⟩
  exact zS (eq e f s t he.symm).1
 ·rw[hD]
  exact iUnion_congr fun e=>congrArg Set.range (funext (A.aS e.val))
 ·intro e
  have hi:Function.Injective (d e):=fun s t he=>(eq e e s t he).2
  let h:I≃ₜ range (d e):=Continuous.homeoOfEquivCompactToT2
   (f:=Equiv.ofInjective (d e) hi) ((d e).continuous.subtype_mk _)
  let:ContractibleSpace I:=
   (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,left_mem_Icc.mpr zero_le_one⟩
  exact h.symm.contractibleSpace
end j8
end aE
end aa
namespace aa
open scoped unitInterval
structure kZ{J R:Type}(w:J→List R)(a7:R→Bool)where
 time:J→C(I,I)
 ne:∀j,(w j).filter a7≠[]
 mono:∀j,Monotone (time j)
 zero:∀j,time j 0=0
 one:∀j,time j 1=1
 tZ:∀j u p v,w j=u++p::v→∀s t:I,
  (s:ℝ)*((w j).length:ℝ)=(v.length:ℝ)+(t:ℝ)→
  (time j s:ℝ)*(((w j).filter a7).length:ℝ)=
    ((v.filter a7).length:ℝ)+(if a7 p then(t:ℝ)else 0)
def kZ.ni{J R Q:Type}{w:J→List R}{a7:R→Bool}{v:J→List Q}
  {jM:Q→R}(eq:∀j,(w j).filter a7=(v j).map jM)
  (ne:∀j,v j≠[]):kZ w a7:=
 have h:∀j,(w j).filter a7≠[]:=
  fun j=>by simpa only[eq,ne_eq,List.map_eq_nil_iff]using ne j
 let ht:=fun j=>uw _ _ (h j)
 ⟨fun j=>(ht j).choose,h,fun j=>(ht j).choose_spec.1,
   fun j=>(ht j).choose_spec.2.1,fun j=>(ht j).choose_spec.2.2.1,
   fun j=>(ht j).choose_spec.2.2.2⟩
private lemma uz{R Q:Type}(jM:Q→R)(w:List Q)(p:R)
  (u v:List R)(eq:w.map jM=u++p::v):
  ∃q x y,jM q=p∧w=x++q::y∧y.map jM=v:=by
 induction u generalizing w with
 | nil=>
  cases w with
  | nil=>simp at eq
  | cons q y=>exact⟨q,[],y,(List.cons.inj eq).1,rfl,(List.cons.inj eq).2⟩
 | cons a u ih=>
  cases w with
  | nil=>simp at eq
  | cons b w=>
   obtain⟨q,x,y,h,rfl,k⟩:=ih w (List.cons.inj eq).2
   exact⟨q,b::x,y,h,rfl,k⟩
lemma pG{R Q:Type}{l:List R}{w:List Q}{a7:R→Bool}
  (jM:Q→R)(he:l.filter a7=w.map jM)(p:R)(u v:List R)
  (aW:l=u++p::v)(hp:a7 p=true)(t s:I)
  (time:(s:ℝ)*((l.filter a7).length:ℝ)=((v.filter a7).length:ℝ)+(t:ℝ)):
  ∃q x y,jM q=p∧w=x++q::y∧(s:ℝ)*(w.length:ℝ)=(y.length:ℝ)+(t:ℝ):=by
 have eq:w.map jM=u.filter a7++p::v.filter a7:=by
  rw[←he,aW,List.filter_append,List.filter_cons_of_pos hp]
 obtain⟨q,x,y,h,hx,hy⟩:=uz _ _ _ _ _ eq
 rw[he,←hy,List.length_map,List.length_map]at time
 exact⟨q,x,y,h,hx,time⟩
end aa
namespace aa.cb.c4
open Set Topology ab.Topology
open cC.ah.aN cC.ah.aL
open scoped unitInterval
open ab.Topology.aY.SI
variable{V E L J R K V' E':Type}{W:cb V E L J R K}(S:W.c4.{u}){v':E'×Bool→V'}{F:aE.{v} V' E' v'}{D:cK W.aI v'}{Y K':Type*}[TopologicalSpace Y]
variable(g:D.wV S.G F)(b:ay Y K' 2)(ax:F.aU≃ₜ b.aF)(r7:K≃K'){a7:R→Bool}(d:kZ W.w a7)
def g7:Prop:=
 ∀j (z:aO 2), ‖z.val‖ =1→∀x:S.G.aU,
  S.A.aj.an (W.face j) z=(S.A.ax x).val→
  b.an (r7 (W.face j)) (cu.jt (d.time j.1) z)=(ax (g.f x)).val
lemma eX{Q:Type}{w:J→List Q}{jM:Q→R}
  (yR:∀j,(W.w j).filter a7=(w j).map jM)
  (fS:∀p t,t<W.k (W.aw p)→a7 p=false→(W.bh p t).1∈D.R)
  (xm:∀j (k:Fin (W.k j)) p u v,w j=u++p::v→
    ∀t s:I,(s:ℝ)*((w j).length:ℝ)=(v.length:ℝ)+(t:ℝ)→
    b.an (r7 (W.face ⟨j,k⟩)) (aK.aB s 0)=
     (ax (g.f (W.a6 S.G (W.bh (jM p) k.val) t))).val)
  (bV:∀a s r,s=0∨s=1∨r=1→
    b.an a (aK.aB s r)=b.an a (aK.aB 0 0)):
  S.g7 g b ax r7 d:=by
 classical
 let eval (a:K) (x:S.A.aZ.ag):Y:=
  if h:x∈S.A.aj.aF then(ax (g.f (S.A.ax.symm ⟨x,h⟩))).val
  else b.an (r7 a) (aK.aB 0 0)
 have kB (a:K) (x:S.G.aU):
   eval a (S.A.ax x).val=(ax (g.f x)).val:=by
  unfold eval
  rw[dif_pos (S.A.ax x).property]
  exact congrArg (fun y=>(ax (g.f y)).val) (S.A.ax.symm_apply_apply x)
 have a3 (j:J) (k:Fin (W.k j)) (s:I):
   eval (W.face ⟨j,k⟩) (S.A.aj.an (W.face ⟨j,k⟩) (aK.aB s 0))=
   b.an (r7 (W.face ⟨j,k⟩)) (aK.aB (d.time j s) 0):=by
  refine pF _ a7 (d.ne j) (d.time j) (d.mono j) (d.zero j) (d.one j) (d.tZ j)
   (fun r=>eval (W.face ⟨j,k⟩) (S.A.aj.an (W.face ⟨j,k⟩) (aK.aB r 0)))
   (fun r=>b.an (r7 (W.face ⟨j,k⟩)) (aK.aB r 0)) ?_ ?_ s
  ·intro p u v w uA x y hx xN hy zT
   have nM:=(W.bD.gL j p).mp (by simp[w])
   let e:D.R:=⟨(W.bh p k.val).1,fS p k.val (by rw[nM];exact k.isLt) uA⟩
   let tx:I:=⟨(x:ℝ)*(W.w j).length-v.length,
    sub_nonneg.mpr hx,sub_le_iff_le_add'.mpr xN⟩
   let ty:I:=⟨(y:ℝ)*(W.w j).length-v.length,
    sub_nonneg.mpr hy,sub_le_iff_le_add'.mpr zT⟩
   rw[S.a3 j k p u v w tx x (add_sub_cancel _ _).symm,
    S.a3 j k p u v w ty y (add_sub_cancel _ _).symm,kB,kB]
   exact congrArg (fun z=>(ax z).val) ((g.erase e _).trans (g.erase e _).symm)
  ·intro p u v he hp t x r hx hr
   rw[S.a3 j k p u v he t x hx,kB]
   obtain⟨q,a,c,rfl,aW,h⟩:=pG jM (yR j) p u v he hp t r hr
   exact(xm j k q a c aW t r h).symm
 rintro⟨j,k⟩ z hz x hx
 have h:=wy (d.time j) (d.zero j) (d.one j)
  (fun w=>eval (W.face ⟨j,k⟩) (S.A.aj.an (W.face ⟨j,k⟩) w))
  (b.an (r7 (W.face ⟨j,k⟩))) (a3 j k)
  (fun u v hs=>congrArg (eval _) (S.bV _ u v hs)) (bV _) z hz
 exact h.symm.trans ((congrArg (eval _) hx).trans (kB _ x))
lemma drop[Finite E](tj:S.g7 g b ax r7 d):
  ∃q:C(S.A.aZ.ag,Y),
   (∀x,q (S.A.ax x).val=(ax (g.f x)).val)∧
   (∀j z,q (S.A.aj.an (W.face j) z)=
     b.an (r7 (W.face j)) (cu.jt (d.time j.1) z))∧
   Function.Surjective q∧cd q∧
   (Set.InjOn W.aI {a | a.1∈D.R}→bO q):=by
 classical
 let l:C(S.A.aj.aF,b.aF):=⟨fun x=>ax (g.f (S.A.ax.symm x)),
  ax.continuous.comp (g.f.continuous.comp S.A.ax.symm.continuous)⟩
 have vR (x:S.G.aU):l (S.A.ax x)=ax (g.f x):=by
  change ax (g.f (S.A.ax.symm (S.A.ax x)))=_
  rw[S.A.ax.symm_apply_apply]
 let τ (a:K):=d.time (W.face.symm a).1
 have jJ (a:K) (z:aO 2) (hz: ‖z.val‖ =1):
   b.an (r7 a) (cu.jt (τ a) z)=
    (l ⟨S.A.aj.an a z,S.A.aj.boundary a z hz⟩).val:=by
  obtain⟨j,rfl⟩:=W.face.surjective a
  obtain⟨x,hx⟩:=S.A.ax.surjective ⟨S.A.aj.an (W.face j) z,S.A.aj.boundary _ _ hz⟩
  rw[←hx,vR]
  simp only[τ,Equiv.symm_apply_apply]
  exact tj j z hz x (congrArg Subtype.val hx.symm)
 obtain⟨q,fD,an,uZ,g6⟩:=qV S.A.aj b r7 l τ
  (fun a=>d.mono (W.face.symm a).1) (fun a=>d.zero (W.face.symm a).1)
  (fun a=>d.one (W.face.symm a).1) jJ
 have b7:Function.Surjective l:=by
  intro y
  obtain⟨x,rfl⟩:=ax.surjective y
  obtain⟨z,rfl⟩:=g.b7 x
  exact⟨S.A.ax z,vR z⟩
 let oV (e:D.R):C(I,S.A.aZ.ag):=
  ⟨fun t=>(S.A.ax (S.G.aS e.val t)).val,
    continuous_subtype_val.comp (S.A.ax.continuous.comp (S.G.aS e.val).continuous)⟩
 have on_erased (e:D.R) (s t:I):q (oV e s)=q (oV e t):=by
  rw[g6]
  exact .inr ⟨S.A.ax (S.G.aS e.val s),S.A.ax (S.G.aS e.val t),
   rfl,rfl,by rw[vR,vR,g.erase e,g.erase e]⟩
 have p7 (r:S.A.aZ.ag→S.A.aZ.ag→Prop) (hr:Equivalence r)
   (lL:∀(e:D.R) (s t:I),r (oV e s) (oV e t))
   (x y:S.A.aZ.ag) (h:q x=q y):r x y:=by
  rcases (g6 x y).mp h with rfl|⟨u,v,rfl,rfl,hl⟩
  ·exact hr.refl _
  obtain⟨x,rfl⟩:=S.A.ax.surjective u
  obtain⟨y,rfl⟩:=S.A.ax.surjective v
  rw[vR,vR]at hl
  exact g.g6 (fun a b=>r (S.A.ax a).val (S.A.ax b).val)
   ⟨fun _=>hr.refl _,fun h=>hr.symm h,fun h k=>hr.trans h k⟩
   lL x y (ax.injective hl)
 refine⟨q,fun x=>(fD _).trans (congrArg Subtype.val (vR x)),?_,uZ b7,?_,?_⟩
 ·intro j z
  rw[an]
  simp only[τ,Equiv.symm_apply_apply]
 ·intro x y he
  refine p7 (fun a b=>JoinedIn {z | q z=q a} a b) ?_ ?_ x y he
  ·refine⟨fun _=>JoinedIn.refl (by exact rfl),?_,?_⟩
   ·intro a b h
    exact h.symm.mono (fun _ hz=>Eq.trans hz (Eq.symm h.target_mem))
   ·intro a b c h k
    exact h.trans (k.mono (fun _ hz=>Eq.trans hz h.target_mem))
  ·intro e s t
   let:ContractibleSpace I:=
    (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,left_mem_Icc.mpr zero_le_one⟩
   let p:=PathConnectedSpace.somePath s t
   exact⟨p.map (oV e).continuous,fun u=>on_erased e (p u) s⟩
 ·intro iR
  apply S.A.oU q D.R iR (uZ b7)
  intro x y
  constructor
  ·refine p7 (fun a b=>a=b∨∃e:D.R,a∈range (oV e)∧b∈range (oV e))
    ?_ (fun e s t=> .inr ⟨e,⟨s,rfl⟩,⟨t,rfl⟩⟩) x y
   refine⟨fun _=> .inl rfl,?_,?_⟩
   ·rintro a b (rfl|⟨e,ha,hb⟩)
    ·exact .inl rfl
    ·exact .inr ⟨e,hb,ha⟩
   ·rintro a b c (rfl|⟨e,ha,⟨s,rfl⟩⟩) h
    ·exact h
    rcases h with rfl|⟨f,⟨t,ht⟩,hc⟩
    ·exact .inr ⟨e,ha,⟨s,rfl⟩⟩
    have he:f=e:=(S.G.kc D.R iR f e t s
     (S.A.ax.injective (Subtype.ext ht))).1
    subst f
    exact .inr ⟨e,ha,hc⟩
  ·rintro(he|⟨e,⟨t,rfl⟩,⟨r,rfl⟩⟩)
   ·exact congrArg q he
   exact on_erased e t r
end aa.cb.c4
namespace aa.ak.al
open Set Topology ab.Topology
open cC.ah.aN cC.ah.aL
open scoped unitInterval
open ab.Topology.aY.SI
variable{m:ak.{u}}{P:al m}{H:Finset (Fin m.bt)}{cB:m.bI}{S:(P.cG H cB).c4.{u}}{T:(P.cH H cB).c4.{u}}
lemma gm.aB(g:P.gm H cB S T)
  {Y:Type u}[TopologicalSpace Y](p:C(S.A.aZ.ag,Y))
  (b:ay Y (Fin m.aR) 2)
  {F:aE.{u} Unit (Fin m.aA) (fun _=>())}
  {D:cK (m.b5 H) (fun _:Fin m.aA×Bool=>())}
  (f:D.wV T.G F)(ax:F.aU≃ₜ b.aF)
  {a7:m.bR H→Bool}(d:kZ (P.bW H) a7)
  (edge:∀e t,p (S.A.ax (S.G.aS e t)).val=
    (ax (f.f ((P.cH H cB).a6 T.G (m.a8 (e,true)) t))).val)
  (ck:∀j z,p (S.A.aj.an j z)=b.an j.1 (cu.jt (d.time j.1) z)):
  ∃r:C(T.A.aZ.ag,Y),p=r.comp g.map∧
   (Set.InjOn (m.b5 H) {a | a.1∈D.R}→bO r):=by
 have aF (x:S.G.aU):∃y:T.G.aU,
   g.map (S.A.ax x).val=(T.A.ax y).val∧p (S.A.ax x).val=(ax (f.f y)).val:=by
  have bk:∃e t,S.G.aS e t=x:=by
   rcases S.G.bk x with⟨⟨v,_|_⟩,hv⟩|he
   ·exact⟨.inr v,0,(S.G.zero (.inr v)).trans hv⟩
   ·exact⟨.inr v,1,(S.G.one (.inr v)).trans hv⟩
   ·exact he
  obtain⟨e,t,rfl⟩:=bk
  exact⟨_,g.edge (e,true) t,edge e t⟩
 have jJ:T.g7 f b ax (Equiv.refl _) d:=by
  intro j z hz y hy
  let a:Σ j:Fin m.aR,Fin (m.X.k j):=⟨j.1,⟨0,m.cj j.1⟩⟩
  obtain⟨x,hx⟩:=S.A.ax.surjective ⟨S.A.aj.an a z,S.A.aj.boundary _ _ hz⟩
  have eq:(S.A.ax x).val=S.A.aj.an a z:=congrArg Subtype.val hx
  obtain⟨u,hu,hp⟩:=aF x
  have he:u=y:=T.A.ax.injective (Subtype.ext
   (hu.symm.trans ((congrArg g.map eq).trans ((g.ck a z).trans hy))))
  subst u
  exact(ck a z).symm.trans ((congrArg p eq.symm).trans hp)
 obtain⟨r,fD,an,_,_,oU⟩:=T.drop f b ax (Equiv.refl _) d jJ
 refine⟨r,?_,oU⟩
 apply ContinuousMap.ext
 intro x
 obtain⟨y|⟨j,z⟩,rfl⟩:=S.A.aj.aQ.surjective x
 ·obtain⟨w,rfl⟩:=S.A.ax.surjective y
  obtain⟨u,hu,hp⟩:=aF w
  exact hp.trans ((fD u).symm.trans (congrArg r hu.symm))
 ·exact(ck j z).trans
   ((an ⟨j.1,(0:Fin 1)⟩ z).symm.trans (congrArg r (g.ck j z).symm))
end aa.ak.al
namespace aa.ak
open Set
variable(m:ak.{u})(i:Fin m.bt)(H:Finset (Fin m.bt))
abbrev ix:=
 {e:Fin m.a1//m.X.ai (m.X.aD (e,true))≠m.X.ai i}⊕Fin m.aJ
def kd:m.ix i→Fin m.a1⊕Fin m.aJ:=
 Sum.map Subtype.val id
def x5:Set (Fin m.a1⊕Fin m.aJ):=
 { e | match e with
   | .inl _=>False
   | .inr _=>True}
def oW:Set (Fin m.a1⊕Fin m.aJ):=
 { a | match a with
   | .inl e=>m.X.ai (m.X.aD (e,true))=m.X.ai i
   | .inr _=>False}
def r8(x y:Fin m.aJ×Bool):Prop:=
 ∃e:m.oW i,∃b c:Bool,m.a0 H (e.val,b)=x∧
  m.a0 H (e.val,c)=y
def lO:Type:=Quot (m.r8 i H)
def eP:Fin m.aJ×Bool→m.lO i H:=Quot.mk _
lemma gw:Function.Surjective (m.eP i H):=by
 intro x
 exact Quot.inductionOn x (fun y=>⟨y,rfl⟩)
instance:Finite (m.lO i H):=Finite.of_surjective _ (m.gw i H)
def nt(a:m.ix i×Bool):m.lO i H:=
 m.eP i H (m.a0 H (m.kd i a.1,a.2))
end aa.ak
namespace aa.ak
open Set
variable(m:ak.{u})(i:Fin m.bt)(H:Finset (Fin m.bt))
def vo:{e//e∉m.x5}≃Fin m.a1 where
 toFun:=by
  rintro⟨e|j,h⟩
  ·exact e
  ·exact(h trivial).elim
 invFun e:=⟨.inl e,fun h=>h.elim⟩
 left_inv:=by
  rintro⟨e|j,h⟩
  ·rfl
  ·exact(h trivial).elim
 right_inv _:=rfl
def t3:cK (m.a0 H) m.X.aI where
 R:=m.x5
 point:=Prod.fst
 edge:=m.vo
 b7 j:=⟨(j,false),rfl⟩
 eW:=by
  rintro⟨e|j,h⟩ b
  ·exact False.elim h
  ·rfl
 c9:=by
  rintro r _ dT ⟨a,b⟩ ⟨x,y⟩ he
  change a=x at he
  subst x
  simpa only[a0,Bool.not_not]using dT ⟨.inr a,trivial⟩ (!b) (!y)
 bh:=by
  rintro⟨e|j,h⟩ b
  ·rfl
  ·exact(h trivial).elim
lemma qW:
  Set.InjOn (m.a0 H) {a | a.1∈(m.t3 H).R}:=by
 rintro⟨e|a,b⟩ h ⟨f|j,c⟩ k he
 ·exact False.elim h
 ·exact False.elim h
 ·exact False.elim k
 ·change(a,!b)=(j,!c)at he
  obtain⟨rfl,zU⟩:=Prod.mk.inj he
  have hb:b=c:=by simpa using congrArg Bool.not zU
  rw[hb]
lemma pH(e:m.ix i):m.kd i e∉m.oW i:=by
 rcases e with e|j
 ·exact e.property
 ·exact fun h=>h.elim
def tk:{e//e∉m.oW i}≃m.ix i where
 toFun:=by
  rintro⟨e|j,h⟩
  ·exact .inl ⟨e,h⟩
  ·exact .inr j
 invFun e:=⟨m.kd i e,m.pH i e⟩
 left_inv:=by rintro⟨e|j,h⟩<;>rfl
 right_inv:=by rintro(⟨e,h⟩|j)<;>rfl
def m2:cK (m.a0 H) (m.nt i H) where
 R:=m.oW i
 point:=m.eP i H
 edge:=m.tk i
 b7:=m.gw i H
 eW e b:=Quot.sound (show m.r8 i H _ _ from⟨e,true,b,rfl,rfl⟩)
 c9:=by
  intro r hr dT x y he
  let s:Setoid (Fin m.aJ×Bool):=⟨r,hr⟩
  let f:m.lO i H→Quotient s:=Quot.lift (Quotient.mk s) (by
   rintro _ _ ⟨e,b,c,rfl,rfl⟩
   exact Quotient.sound (dT e b c))
  exact(@Quotient.eq _ s x y).mp (congrArg f he)
 bh:=by rintro⟨e|j,h⟩ b<;>rfl
end aa.ak
namespace aa
open Set Topology ab.Topology
open cC.ah.aN cC.ah.aL
open scoped unitInterval
open ab.Topology.aY.SI
variable{V E L J R K:Type}
namespace cb
variable{W:cb V E L J R K}
structure ke(W:cb V E L J R K)where
 v:ℕ
 e:ℕ
 l:ℕ
 d:ℕ
 j:ℕ
 r:ℕ
 ed:Fin v≃V
 edge:Fin e≃E
 ai:Fin l≃L
 gj:Fin d≃Fin l×Bool
 face:Fin j≃J
 cj:Fin r≃R
 gB:d5 cj (fun p=>face.symm (W.aw (cj p))) (fun a=>W.w (face a))
lemma oX(W:cb V E L J R K)[Finite V][Finite E][Finite L][Finite J][Finite R]:
  Nonempty W.ke:=by
 let f:=(Finite.equivFin J).symm
 let p:=(Finite.equivFin R).symm
 have gL (j:Fin (Nat.card J)) (a:R):
   a∈W.w (f j)↔∃q,p q=a∧f.symm (W.aw (p q))=j:=by
  rw[W.bD.gL]
  constructor
  ·intro h
   exact⟨p.symm a,p.apply_symm_apply _,by rw[p.apply_symm_apply,h,f.symm_apply_apply]⟩
  ·rintro⟨q,rfl,h⟩
   exact f.symm_apply_eq.mp h
 have ne (j:J):W.w j≠[]:=by
  obtain⟨x,hx⟩:=W.bD.bq j
  exact List.ne_nil_of_mem ((W.bD.gL _ _).mpr hx)
 obtain⟨C⟩:=d5.rR p _ _ p.injective gL (fun j=>W.ij _) (fun j=>ne _)
 exact⟨⟨_,_,_,_,_,_,(Finite.equivFin V).symm,(Finite.equivFin E).symm,
  (Finite.equivFin L).symm,(Finite.equivFin (Fin (Nat.card L)×Bool)).symm,f,p,C⟩⟩
namespace ke
variable(C:W.ke)(S:W.c4.{u})
def aX:cp S.A.aZ (Fin C.v) (Fin C.e):=
 ⟨C.ed.trans S.A.aJ,C.edge.trans S.A.a1⟩
def k(j:Fin C.j):=W.k (C.face j)
def gS:(Σ j:Fin C.j,Fin (C.k j))≃K:=
 (Equiv.sigmaCongr C.face (fun _=>Equiv.refl _)).trans W.face
def aR:=C.gS.trans S.A.aR
def jj(a:E×Bool):Fin C.e×Bool:=(C.edge.symm a.1,a.2)
def cf(a:L×Bool):Fin C.d:=C.gj.symm (C.ai.symm a.1,a.2)
lemma a6(a:E×Bool)(t:I):
  (C.aX S).a6 (C.jj a) t=(S.A.ax (W.a6 S.G a t)).val:=by
 rcases a with⟨e,_|_⟩<;>
  simp only[cp.a6,aX,jj,Equiv.trans_apply,C.edge.apply_symm_apply]
 ·exact S.A.aS e (unitInterval.symm t)
 ·exact S.A.aS e t
def df:jg S.A.aZ (Fin C.v) (Fin C.e) (Fin C.d) (Fin C.l)
  (Fin C.j) (Fin C.r) where
 aX:=C.aX S
 gj:=C.gj
 aD a:=C.cf (W.aD (C.edge a.1,a.2))
 au p:=C.cf (W.au (C.cj p))
 aw p:=C.face.symm (W.aw (C.cj p))
 k:=C.k
 bh p t:=C.jj (W.bh (C.cj p) t)
 aW:=C.gB.aW
 bD:=C.gB.bD
 aM e b:=by simp only[cf,W.aM,Equiv.apply_symm_apply]
 bA p t h:=by
  change t<W.k (C.face (C.face.symm _))at h
  rw[C.face.apply_symm_apply]at h
  simp only[jj,Equiv.apply_symm_apply,Prod.mk.eta,W.bA _ _ h]
 aS j k s:=S.A.aj.an (C.gS ⟨j,k⟩) (aK.aB s 0)
 closed j k:=S.bV _ 1 0 (.inr (.inl rfl))
 jh j k p u v aW t s time:=by
  rw[C.a6]
  apply S.a3 (C.face j) k (C.cj p) (u.map C.cj) (v.map C.cj) _ t s
  ·simpa only[←C.gB.map j,List.length_map]using time
  ·rw[←C.gB.map j,aW,List.map_append,List.map_cons]
variable(sc:ConnectedSpace S.A.aZ.ag)(e:E)
def dD:ak.{u} where
 a2:=S.A.aZ
 b3:=S.B.aZ
 sf:=S.A.finite
 sc:=sc
 tf:=S.B.finite
 f:=S.f
 b7:=S.b7
 bt:=C.d
 aA:=C.l
 aJ:=C.v
 a1:=C.e
 aR:=C.j
 af:=C.r
 X:=(C.df S).di
 W:=(C.df S).gk
 gG:=(C.df S).gG
 aj:=(C.df S).aj
 cj j:=W.cj (C.face j)
 iN _:=(C.aX S).b7 S.A.finite sc (C.edge.symm e)
 ed:=(C.aX S).ed
end ke
end cb
end aa
namespace aa
open Set Topology ab.Topology
open cC.ah.aN cC.ah.aL
open scoped unitInterval
open ab.Topology.aY.SI
namespace ak.d4
section bl
variable{X:Type*}[TopologicalSpace X][T2Space X]{D E:Type*}[Finite D]
def k1(a:ay X E 2)[CompactSpace a.aF](e:D≃E):
  ay X D 2 where
 aF:=a.aF
 c0:=a.c0
 an i:=a.an (e i)
 boundary i:=a.boundary (e i)
 bK i:=a.bK (e i)
 bx i j z w hz hw h:=
  (a.bx (e i) (e j) z w hz hw h).imp_left fun he=>e.injective he
 aQ := by
  refine IsQuotientMap.of_surjective_continuous ?_
   (continuous_sum_dom.mpr ⟨continuous_subtype_val,
       continuous_sigma fun j=>(a.an (e j)).continuous⟩)
  intro x
  obtain⟨r,rfl⟩:=a.aQ.surjective x
  rcases r with y|⟨j,z⟩
  ·exact⟨.inl y,rfl⟩
  ·obtain⟨i,rfl⟩:=e.surjective j
   exact⟨.inr ⟨i,z⟩,rfl⟩
def nR{x:X}(b:aK.cE E x)(e:D≃E):
  aK.cE D x where
 edge a:=b.edge (e a)
 dA a:=b.dA (e a)
 bx a c s t ne h:=
  (b.bx (e a) (e c) s t ne h).imp_left fun he=>e.injective he
 aQ:=by
  refine IsQuotientMap.of_surjective_continuous ?_
   (continuous_sum_dom.mpr ⟨continuous_const,continuous_sigma fun a=>(b.edge (e a)).continuous⟩)
  intro y
  obtain⟨r,rfl⟩:=b.aQ.surjective y
  rcases r with u|⟨k,t⟩
  ·exact⟨.inl u,rfl⟩
  ·obtain⟨a,rfl⟩:=e.surjective k
   exact⟨.inr ⟨a,t⟩,rfl⟩
end bl
end ak.d4
variable{V E L J R K:Type}
namespace cb
variable{W:cb V E L J R K}
def eg(W:cb V E L J R K)(j:J):FreeGroup L:=
 ((W.aW j).map cb.ai).prod
namespace ke
variable(C:W.ke)(S:W.c4.{u})(sc:ConnectedSpace S.A.aZ.ag)(e:E)
lemma pA(w:List (Fin C.r)):
  FreeGroup.map C.ai (bH (C.df S).di (w.map (C.df S).gk.au))=
   (((w.map C.cj).map W.au).map cb.ai).prod:=by
 induction w with
 | nil=>simp[bH]
 | cons p w ih=>
  simp only[List.map_cons,bH,List.prod_cons,map_mul]at ih⊢
  rw[ih]
  congr 1
  change FreeGroup.map C.ai
   (if(C.gj (C.cf (W.au (C.cj p)))).2 then
     FreeGroup.of (C.gj (C.cf (W.au (C.cj p)))).1 else
     (FreeGroup.of (C.gj (C.cf (W.au (C.cj p)))).1)⁻¹)=_
  simp only[cf,Equiv.apply_symm_apply,cb.ai]
  split<;>simp
lemma cU(sK:bd.{u} W.eg):
  bd.{u} (fun j=>bH (C.df S).di
   ((C.gB.aW j).map (C.df S).gk.au)):=by
 apply sK.oO C.face C.ai
 intro j
 rw[C.pA,C.gB.map]
 rfl
lemma fx(j:Fin C.j)(p:Fin C.r)(u v:List (Fin C.r))
  (w:C.gB.aW j=u++p::v)(t s:I)
  (time:(s:ℝ)*((C.gB.aW j).length:ℝ)=(v.length:ℝ)+(t:ℝ)):
  S.B.dU (C.face j) s=S.B.b.edge (C.ai (C.gj (C.cf (W.au (C.cj p)))).1)
   (if(C.gj (C.cf (W.au (C.cj p)))).2 then t else unitInterval.symm t):=by
 simp only[cf,Equiv.apply_symm_apply]
 apply S.B.fx (C.face j) (W.au (C.cj p))
  ((u.map C.cj).map W.au) ((v.map C.cj).map W.au) _ t s
 ·simpa only[aW,←C.gB.map j,List.length_map]using time
 ·rw[aW,←C.gB.map j,w,List.map_append,List.map_cons,List.map_append,List.map_cons]
open ak.d4 in
def target(sK:bd.{u} W.eg):ak.d4 (C.dD S sc e):=by
 letI:Finite L:=Finite.of_surjective _ C.ai.surjective
 letI:CompactSpace S.B.aj.aF:=S.B.b.aQ.surjective.compactSpace
  S.B.b.aQ.continuous
 let a:=k1 S.B.aj C.face
 let b:=nR S.B.b C.ai
 exact ak.j7 (C.dD S sc e) C.gB.aW C.gB.ij C.gB.bD.gL
  a S.B.pt b
  (fun j=>S.B.dU (C.face j)) (fun j=>S.B.a3 _) (fun j=>S.B.bV _)
  (C.fx S) (C.cU S sK)
def aD(i:Fin C.d):C(I,S.B.aZ.ag):=
 if(C.gj i).2 then(cq S.B.aj.aF).comp (S.B.b.edge (C.ai (C.gj i).1)).toContinuousMap
 else(cq S.B.aj.aF).comp (S.B.b.edge (C.ai (C.gj i).1)).symm.toContinuousMap
lemma r9(i:Fin C.d)(t:I):
  C.aD S i t=(S.B.b.edge (C.ai (C.gj i).1)
   (if(C.gj i).2 then t else unitInterval.symm t)).val:=by
 unfold aD
 split<;>rfl
lemma bA(a:Fin C.e×Bool)(t:I):
  S.f ((C.aX S).a6 a t)=C.aD S ((C.df S).aD a) t:=by
 have eq:C.jj (C.edge a.1,a.2)=a:=by simp[jj]
 have h:=C.a6 S (C.edge a.1,a.2) t
 rw[eq]at h
 rw[h,S.edge,C.r9]
 simp only[df,cf,Equiv.apply_symm_apply]
lemma an(i:Σ j:Fin C.j,Fin (C.k j))(z:aO 2):
  (C.dD S sc e).bC (C.aR S i) z=S.A.aj.an (C.gS i) z:=
 S.A.an _ _
lemma a3(j:Fin C.j)(k:Fin (C.k j))(p:Fin C.r)(u v:List (Fin C.r))
  (w:C.gB.aW j=u++p::v)(t s:I)
  (time:(s:ℝ)*((C.gB.aW j).length:ℝ)=(v.length:ℝ)+(t:ℝ)):
  (C.dD S sc e).bC (C.aR S ⟨j,k⟩) (aK.aB s 0)=
    (C.aX S).a6 ((C.df S).bh p k.val) t:=by
 rw[C.an]
 exact(C.df S).jh j k p u v w t s time
lemma bV(i:Σ j:Fin C.j,Fin (C.k j))(s t:I)(h:s=0∨s=1∨t=1):
  (C.dD S sc e).bC (C.aR S i) (aK.aB s t)=
    (C.dD S sc e).bC (C.aR S i) (aK.aB 0 0):=by
 rw[C.an,C.an,S.bV _ _ _ h]
lemma fh(sK:bd.{u} W.eg):(C.dD S sc e).lG:=by
 let t:=C.target S sc e sK
 let a:ak.lF (C.dD S sc e):={
  edge:=(C.aX S).edge
  aD:=C.aD S
  dx:=(C.aX S).dx
  bA:=C.bA S
  mW:=ak.lH t (C.aX S).edge (C.aR S)
   (C.a3 S sc e) (C.bV S sc e)}
 refine⟨⟨a,t,C.aR S,C.r9 S,?_,C.gB.bD.order,C.a3 S sc e,C.bV S sc e⟩⟩
 intro i z
 erw[C.an S sc e i z]
 exact S.ck ⟨C.face i.1,i.2⟩ z
end ke
end cb
end aa
namespace aa.ak
open ab.ba
variable(m:ak.{u})(i:Fin m.bt)(H:Finset (Fin m.bt))
private def pI(d:Fin m.bt):FreeGroup (Fin m.aA):=
 if d∈H then bQ m.X i else 1
private def vs (d:Fin m.bt):ℤ:=
 if d∈H then(if(m.X.ao i).2 then 1 else -1)else 0
private lemma oY(d:Fin m.bt):
  FreeGroup.of (m.X.ai i)^m.vs i H d=m.pI i H d:=by
 unfold vs pI bQ
 split_ifs<;>simp
private def g8(b:Bool)(a:Fin m.aA):ℤ:=
 if a=m.X.ai i then 0 else m.vs i H (m.X.ao.symm (a,b))
private def k2:FreeGroup (Fin m.aA)≃*FreeGroup (Fin m.aA):=
 kS.pQ (m.X.ai i) (-(m.g8 i H false)) (m.g8 i H true)
  (by simp[g8]) (by simp[g8])
private lemma sa(d:Fin m.bt)(ne:m.X.ai d≠m.X.ai i):
  m.k2 i H (FreeGroup.of (m.X.ai d))=
   (m.pI i H (m.X.ao.symm (m.X.ai d,false)))⁻¹*
     FreeGroup.of (m.X.ai d)*m.pI i H (m.X.ao.symm (m.X.ai d,true)):=by
 rw[k2,kS.qC,Pi.neg_apply,g8,g8,if_neg ne,if_neg ne,zpow_neg,
  m.oY,m.oY]
private lemma kg(d:Fin m.bt):
  bQ m.X (m.X.dG d)=(bQ m.X d)⁻¹:=by
 simp only[bQ,aT.dG,aT.ai,Equiv.apply_symm_apply]
 cases (m.X.ao d).2<;>simp
private def d9(d:Fin m.bt):FreeGroup (Fin m.aA):=
 if m.X.ai d≠m.X.ai i then bQ m.X d else 1
private lemma qX(hi:i∈H)(ho:m.X.dG i∉H)(d:Fin m.bt):
  m.k2 i H (bQ m.X d)=
   (m.pI i H (m.X.dG d))⁻¹*m.d9 i d*m.pI i H d:=by
 by_cases eq:m.X.ai d=m.X.ai i
 ·have kV:m.k2 i H (bQ m.X i)=bQ m.X i:=by
   unfold bQ
   split<;>simp[k2,g8]
  rw[d9,if_neg (not_not.mpr eq)]
  rcases m.X.dt eq with h|h
  ·subst d
   simp[kV,pI,hi,ho]
  ·subst d
   have x6:m.X.dG (m.X.dG i)=i:=by
    simp[aT.dG,aT.ai]
   rw[m.kg,map_inv,kV,x6]
   simp[pI,hi,ho]
 ·have h:m.X.ao.symm (m.X.ai d,(m.X.ao d).2)=d:=
   m.X.ao.symm_apply_apply d
  rw[d9,if_pos eq]
  unfold bQ
  cases b:(m.X.ao d).2
  ·rw[b]at h
   simp only[Bool.false_eq_true,ite_false,map_inv,m.sa i H d eq,
    mul_inv_rev,inv_inv,h,aT.dG,b,Bool.not_false,mul_assoc]
  ·rw[b]at h
   simp only[ite_true,m.sa i H d eq,h,aT.dG,b,Bool.not_true]
private def eh(p:Fin m.af):FreeGroup (Fin m.aA):=
 m.pI i H (m.X.dd (m.W.au p) p)
private def ei(l:List (Fin m.af)):FreeGroup (Fin m.aA):=
 (((l.flatMap (m.cy i H)).map (m.ca i H)).map cb.ai).prod
private lemma qY(hi:i∈H)(ho:m.X.dG i∉H)(p:Fin m.af):
  (((m.cy i H p).map (m.ca i H)).map cb.ai).prod =
    m.eh i H (m.W.next p)*m.k2 i H (bQ m.X (m.W.au p))*
      (m.eh i H p)⁻¹:=by
 rw[m.qX i H hi ho,eh,m.gG,←mul_assoc,←mul_assoc,mul_inv_cancel,one_mul,
  mul_assoc,cy,List.map_append,List.map_append,List.prod_append]
 apply congrArg₂ (·*·)
 ·unfold d9
  split
  ·simp only[List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,ca]
   rfl
  ·rfl
 ·have x1:cb.ai (m.X.ao (m.X.dG i))=
    (bQ m.X i)⁻¹:=m.kg i
  have c9:cb.ai (m.X.ao i)=bQ m.X i:=rfl
  by_cases h:m.W.au p∈H<;>by_cases k:m.X.dd (m.W.au p) p∈H<;>
   simp[dR,ca,h,k,c9,x1,eh,pI]
private lemma mo(hi:i∈H)(ho:m.X.dG i∉H)
  (p:Fin m.af)(v:List (Fin m.af)):
  m.ei i H (p::v)=
   m.eh i H (m.W.next p)*m.k2 i H (bQ m.X (m.W.au p))*
    (m.eh i H p)⁻¹*m.ei i H v:=by
 unfold ei
 rw[List.flatMap_cons,List.map_append,List.map_append,List.prod_append,
  m.qY i H hi ho]
namespace al
variable{m:ak.{u}}(P:al m)(i:Fin m.bt)(H:Finset (Fin m.bt))(hi:i∈H)(ho:m.X.dG i∉H)
include hi ho
private lemma uB(j:Fin m.aR):
  IsConj (m.k2 i H (bH m.X ((P.b3.af j).map m.W.au)))
   (m.ei i H (P.b3.af j)):=by
 obtain⟨a,l,h⟩:∃a l,P.b3.af j=a::l:=by
  cases h:P.b3.af j with
  | nil=>
   obtain⟨p,hp⟩:=m.W.bq j
   exact(List.ne_nil_of_mem ((P.b3.aw j p).mpr hp) h).elim
  | cons a l=>exact⟨a,l,rfl⟩
 have gR:∃x,P.b3.af j=x++[m.W.next a]:=by
  let c:bE P.b3.af m.X.aw:=
   ⟨m.W.next,P.b3.aw,m.W.bq,m.W.c9,m.W.gr,P.order⟩
  rcases c.iQ j a [] l h with⟨x,hx⟩|⟨_,x,hx⟩
  ·simp at hx
  ·exact⟨x,h.trans hx⟩
 have tl (v:List (Fin m.af)):
   ∀p u,P.b3.af j=u++p::v→
    m.ei i H (p::v)=
     m.eh i H (m.W.next p)*
           m.k2 i H (bH m.X ((p::v).map m.W.au))*
           (m.eh i H (m.W.next a))⁻¹:=by
  induction v with
  | nil=>
   intro p u hw
   obtain⟨x,hx⟩:=gR
   have eq:=congrArg List.getLast? (hx.symm.trans hw)
   rw[List.getLast?_concat,List.getLast?_concat,Option.some.injEq]at eq
   rw[m.mo i H hi ho,eq]
   simp only[ei,List.flatMap_nil,List.map_nil,List.prod_nil,mul_one,
    bH,List.map_cons,List.prod_cons]
  | cons q v ih=>
   intro p u hw
   have uh:P.b3.af j=(u++[p])++q::v:=by
    rw[List.append_assoc];exact hw
   have next:m.W.next q=p:=by
    rw[P.order _ _ _ _ uh,←List.append_assoc,List.getLast?_concat]
    rfl
   rw[m.mo i H hi ho,ih q _ uh,next]
   simp only[bH,List.map_cons,List.prod_cons,map_mul,mul_assoc,inv_mul_cancel_left]
 refine isConj_iff.mpr ⟨m.eh i H (m.W.next a),?_⟩
 rw[h,tl l a [] h]
lemma mr:bd.{u} (fun j=>
  ((((P.b3.af j).flatMap (m.cy i H)).map (m.ca i H)).map cb.ai).prod):=
 P.b3.cU.ic (m.k2 i H) (P.uB i H hi ho)
end al
end aa.ak
namespace aa.ak
variable(m:ak.{u})(i:Fin m.bt)(H:Finset (Fin m.bt))
def n0:m.bR H→Bool
 | .inl _=>true
 | .inr _=>false
def gK:m.bR H→Bool
 | .inl p=>decide (m.X.ai (m.W.au p)≠m.X.ai i)
 | .inr _=>true
def bm:m.d6 i H→m.bR H:=Sum.map Subtype.val id
lemma kh:Function.Injective (m.bm i H):=
 Subtype.val_injective.sumMap Function.injective_id
lemma nS(p:m.d6 i H):
  m.gK i H (m.bm i H p)=true:=by
 rcases p with p|p
 ·exact decide_eq_true p.property
 ·rfl
lemma tq(l:List (Fin m.af)):
  (l.flatMap (m.bn H)).filter (m.n0 H)=l.map Sum.inl:=by
 induction l with
 | nil=>rfl
 | cons p l ih=>
  rw[List.flatMap_cons,List.filter_append,ih,List.map_cons,bn]
  split<;>rfl
lemma lP(l:List (Fin m.af)):
  (l.flatMap (m.bn H)).filter (m.gK i H)=
    (l.flatMap (m.cy i H)).map (m.bm i H):=by
 rw[List.filter_flatMap,List.map_flatMap]
 apply congrArg (fun f=>l.flatMap f)
 funext p
 unfold bn cy
 split_ifs<;>simp_all[gK,bm]
namespace al
variable{m:ak.{u}}(P:al m)(i:Fin m.bt)(H:Finset (Fin m.bt))(cB:m.bI)
lemma sb(j:Fin m.aR):
  ((P.cG H cB).w j).filter (m.n0 H)=(P.b3.af j).map Sum.inl:=
 m.tq H _
lemma oZ(j:Fin m.aR):
  ((P.cG H cB).w j).filter (m.gK i H) =
    ((P.b3.af j).flatMap (m.cy i H)).map (m.bm i H):=
 m.lP i H _
lemma nv(j:Fin m.aR):
  ((P.b3.af j).flatMap (m.cy i H)).Nodup:=by
 apply List.Nodup.of_map (m.bm i H)
 rw[←m.lP]
 exact(m.iw H _ (P.b3.unique j)).filter _
lemma p8(j:Fin m.aR)(p:m.d6 i H):
  p∈(P.b3.af j).flatMap (m.cy i H)↔
   m.bF H (m.bm i H p)=j:=by
 rw[←List.mem_map_of_injective (m.kh i H),←m.lP,
  List.mem_filter,m.nS,and_iff_left rfl]
 exact P.lM H j _
lemma ki(hi:i∈H)(ho:m.X.dG i∉H)(j:Fin m.aR):
  (P.b3.af j).flatMap (m.cy i H)≠[]:=by
 intro he
 apply(P.mr i H hi ho).oj j
 simp[he]
def o0(hi:i∈H)(ho:m.X.dG i∉H):
  bE (fun j=>(P.b3.af j).flatMap (m.cy i H))
   (fun p=>m.bF H (m.bm i H p)):=
 bE.ni _ _ (P.p8 i H) (P.nv i H) (P.ki i H hi ho)
end al
end aa.ak
namespace aa.ak.al
open Set Topology ab.Topology
open cC.ah.aN cC.ah.aL
open scoped unitInterval
open ab.Topology.aY.SI
variable{m:ak.{u}}{P:al m}
structure bl(m:ak.{u})where
 l:ℕ
 d:ℕ
 gj:Fin d≃Fin l×Bool
 cf:Fin m.a1→Fin l
 eR:Fin m.af→Fin l
 lQ:Fin l→Fin m.aA
 b7:Function.Surjective cf
 jK:∀e,lQ (cf e)=m.X.ai (m.X.aD (e,true))
 lift:∀p t,t< m.X.k (m.X.aw p)→cf (m.aj.bL p t).1=eR p
namespace bl
variable(N:bl m)(P:al m)
def gd(p:Fin m.af):=(N.eR p,(m.X.ao (m.W.au p)).2)
def aW(j:Fin m.aR):=(P.b3.af j).map N.gd
def aX(P:al m):cp m.a2 (Fin m.aJ) (Fin m.a1):=
 ⟨m.ed,P.a2.edge⟩
def df:jg m.a2 (Fin m.aJ) (Fin m.a1) (Fin N.d) (Fin N.l)
  (Fin m.aR) (Fin m.af) where
 aX:=aX P
 gj:=N.gj
 aD a:=N.gj.symm (N.cf a.1,(m.X.ao (m.X.aD a)).2)
 au p:=N.gj.symm (N.gd p)
 aw:=m.X.aw
 k:=m.X.k
 bh:=m.aj.bL
 aW:=P.b3.af
 bD:=P.bD
 aM e b:=by
  simp only[m.aj.aM,ab.ba.aT.dG,Equiv.apply_symm_apply]
 bA p t h:=by rw[N.lift p t h,m.aj.dc p t h];rfl
 aS j k s:=m.bC (P.face ⟨j,k⟩) (aK.aB s 0)
 closed j k:=P.bV _ 1 0 (.inr (.inl rfl))
 jh:=P.a3
lemma vt(a:m.pz):N.lQ (N.cf a.1)=m.X.ai (m.X.aD a):=by
 rw[N.jK]
 rcases a with⟨e,_|_⟩
 ·exact(m.X.eL _).symm.trans (congrArg m.X.ai (m.aj.aM e true).symm)
 ·rfl
lemma xo(p:Fin m.af):N.lQ (N.eR p)=m.X.ai (m.W.au p):=by
 rw[←N.lift p 0 (m.cj _),N.vt,m.aj.dc _ _ (m.cj _)]
lemma qZ(j:Fin m.aR):N.aW P j≠[]:=by
 simp[aW,P.et j]
variable(B:cR.{u} (Fin m.aR) (Fin N.l) (N.aW P))
lemma fx(j:Fin m.aR)(p:Fin m.af)(u v:List (Fin m.af))
  (w:P.b3.af j=u++p::v)(t s:I)
  (time:(s:ℝ)*((P.b3.af j).length:ℝ)=(v.length:ℝ)+(t:ℝ)):
  B.dU j s=B.b.edge (N.eR p) (if(m.X.ao (m.W.au p)).2 then t else unitInterval.symm t):=by
 apply B.fx j (N.gd p) (u.map N.gd) (v.map N.gd) _ t s
 ·simpa only[aW,List.length_map]using time
 ·rw[aW,w,List.map_append,List.map_cons]
lemma nY(j:Fin m.aR)(s:I):
  ∃p u v,∃t:I,P.b3.af j=u++p::v∧
   (s:ℝ)*((P.b3.af j).length:ℝ)=(v.length:ℝ)+(t:ℝ):=
 gZ _ (P.et j) _ (mul_nonneg s.2.1 (Nat.cast_nonneg _))
  (mul_le_of_le_one_left (Nat.cast_nonneg _) s.2.2)
end bl
end aa.ak.al
namespace aa
open Set Topology ab.Topology
open cC.ah.aL
open scoped unitInterval
namespace aC
variable{X:Type u}[TopologicalSpace X][T2Space X][CWComplex (univ:Set X)]
lemma fW(e:edge X)(t:I)(i:aI X)(he:aS e t=point i):
  t=0∨t=1:=by
 apply(bb e t).mp
 rw[he]
 intro hx
 have hp:(point i).val∈RelCWComplex.openCell 0 i:=
  RelCWComplex.map_zero_mem_openCell 0 i
 have yQ:=RelCWComplex.eq_of_not_disjoint_openCell
  (Set.not_disjoint_iff.mpr ⟨_,hx,hp⟩)
 exact Nat.one_ne_zero (Sigma.mk.inj yQ).1
lemma jA(e f:edge X)(s t:I)(hs:¬(s=0∨s=1))
  (he:aS e s=aS f t):e=f∧s=t:=by
 have ht:¬(t=0∨t=1):=by
  intro ht
  obtain⟨v,hv⟩:=f6 f t ht
  exact hs (fW e s v (he.trans hv))
 have hx:(aS e s).val∈RelCWComplex.openCell 1 e:=
  Classical.byContradiction fun h=>hs ((bb e s).mp h)
 have hy:(aS f t).val∈RelCWComplex.openCell 1 f:=
  Classical.byContradiction fun h=>ht ((bb f t).mp h)
 rw[he]at hx
 have eq:=RelCWComplex.eq_of_not_disjoint_openCell
  (Set.not_disjoint_iff.mpr ⟨_,hx,hy⟩)
 obtain rfl:e=f:=eq_of_heq (Sigma.mk.inj eq).2
 exact⟨rfl,(gI e s t (congrArg Subtype.val he)).resolve_right
  (fun h=>hs h.1)⟩
end aC
namespace cp
open ab.Topology.aY.SI
variable{A:aY.{u}}{V E:Type}(G:cp A V E)
def t4 (hf : CWComplex.Finite A.ag) : aE.{u} V E G.aI := by
 letI:CWComplex.Finite A.ag:=hf
 letI:CompactSpace A.ag:=
  isCompact_iff_compactSpace.mp (ab.cX.ct _)
 letI:CompactSpace (aC.aX A.ag):=
  isCompact_iff_compactSpace.mp (bc (X:=A.ag) 2 A.pj).c0.isCompact
 refine{
  aU:=aC.aX A.ag
  point:=fun i=>aC.point (X:=A.ag) (G.ed i)
  aS:=fun e=>aC.aS (X:=A.ag) (G.edge e)
  zero:=fun e=>Subtype.ext (G.dx (e,true))
  one:=fun e=>Subtype.ext (G.bh (e,true))
  jG:=fun _ _ he=>G.ch (congrArg Subtype.val he)
  dA:=fun _ t _ he=>aC.fW _ t _ he
  jP := fun e f s t wm wq he =>
   (aC.jA _ _ s t (fun h=>h.elim wm wq) he).imp_left
        (fun h=>G.edge.injective h)
  bk:= ?_}
 intro x
 rcases aC.bk x with⟨i,rfl⟩|⟨e,t,rfl⟩
 ·obtain⟨j,rfl⟩:=G.ed.surjective i
  exact .inl ⟨j,rfl⟩
 ·obtain⟨f,rfl⟩:=G.edge.surjective e
  exact .inr ⟨f,t,rfl⟩
end cp
end aa
namespace aa.ak.al
open Topology ab.Topology
variable{m:ak.{u}}(P:al m)
lemma mv(a:m.pz):(bl.aX P).aI a=m.X.aI a:=by
 apply(bl.aX P).ch
 exact((bl.aX P).dx a).symm.trans (P.a2.dx a)
def pJ:aE.{u} (Fin m.aJ) (Fin m.a1) m.X.aI:=by
 let G:=(bl.aX P).t4 m.sf
 exact{
  aU:=G.aU
  point:=G.point
  aS:=G.aS
  zero e:=(G.zero e).trans (congrArg G.point (P.mv (e,true)))
  one e:=(G.one e).trans (congrArg G.point (P.mv (e,false)))
  jG:=G.jG
  dA:=G.dA
  jP:=G.jP
  bk:=G.bk}
end aa.ak.al
namespace aa.ak.al
open Set Topology ab.Topology
open cC.ah.aN cC.ah.aL
open scoped unitInterval
open ab.Topology.aY.SI
variable{m:ak.{u}}(P:al m)(H:Finset (Fin m.bt))(cB:m.bI)(S:(P.cG H cB).c4.{u})(d:kZ (P.bW H) (m.n0 H))
lemma ts:
  ∃p:C(S.A.aZ.ag,m.a2.ag),bO p∧
   (∀j z,p (S.A.aj.an j z)=m.bC (P.face j) (cu.jt (d.time j.1) z))∧
   (∀(a:m.pz) t,p (S.A.ax ((P.cG H cB).a6 S.G (.inl a.1,a.2) t)).val=
     m.a6 P.a2.edge a t)∧
   (∀v t,p (S.A.ax (S.G.aS (.inr v) t)).val=m.eU v):=by
 let F:=P.pJ
 let b:=bc (X:=m.a2.ag) 2 m.a2.pj
 let ax:F.aU≃ₜ b.aF:=Homeomorph.refl _
 obtain⟨g⟩:=(m.t3 H).map S.G F
 have edge (a:m.pz) (t:I):
   (ax (g.f ((P.cG H cB).a6 S.G (.inl a.1,a.2) t))).val=
     m.a6 P.a2.edge a t:=by
  exact(congrArg (fun x=>(ax x).val)
   (g.kA a.1 (if a.2 then t else σ t))).trans (eu P a t)
 have jJ:S.g7 g b ax P.face d:=by
  refine S.eX g b ax P.face d (P.sb H cB) ?_ ?_ ?_
  ·rintro(p|p) t ht h
   ·cases h
   ·exact trivial
  ·intro j k p u v aW t s hr
   exact(P.a3 j k p u v aW t s hr).trans (edge (m.aj.bL p k.val) t).symm
  ·intro a s r h
   obtain⟨j,rfl⟩:=P.face.surjective a
   exact P.bV j s r h
 obtain⟨p,hp,hd,_,_,hf⟩:=S.drop g b ax P.face d jJ
 refine⟨p,hf (m.qW H),hd,fun a t=>(hp _).trans (edge a t),?_⟩
 intro v t
 have he:=g.erase ⟨.inr v,trivial⟩ t
 exact(hp _).trans (congrArg (fun x=>(ax x).val) he)
end aa.ak.al
namespace aa.ak.al
open Set Topology ab.Topology
open cC.ah.aN
open scoped unitInterval
open ab.Topology.aY.SI
variable{m:ak.{u}}(P:al m)(H:Finset (Fin m.bt))(cB:m.bI)(S:(P.cG H cB).c4.{u})(T:(P.cH H cB).c4.{u})(g:P.gm H cB S T)
lemma tw(d:kZ (P.bW H) (m.n0 H)):
  ∃(p:C(S.A.aZ.ag,m.a2.ag)) (r:C(T.A.aZ.ag,m.b3.ag)),
   bO p∧m.f.comp p=r.comp g.map:=by
 obtain⟨p,hp,pd,pe,pv⟩:=P.ts H cB S d
 let:CompactSpace P.b3.aj.aF:=aK.kU P.b3.bJ.b
 let F:=P.b3.bJ.b.ku (fun _=>true)
 obtain⟨f⟩:=(m.wx H).map T.G F
 let l:C(T.G.aU,P.b3.aj.aF):=f.f
 have a7 (a t):l (T.G.aS (.inl a) t)=P.b3.bJ.b.edge a t:=
  (f.kA a t).trans (P.b3.bJ.b.jc (fun _=>true) a t)
 obtain ⟨r,hr,_⟩ := g.aB (m.f.comp p) P.b3.aj f (Homeomorph.refl _) d
  (by
    rintro(e|v) t
    ·have h:p (S.A.ax (S.G.aS (.inl e) t)).val=m.a6 P.a2.edge (e,true) t:=
         pe (e,true) t
     rw[ContinuousMap.comp_apply,h,P.a2.bA,P.bQ]
     exact congrArg Subtype.val (a7 (m.X.ai (m.X.aD (e,true)))
         (if(m.X.ao (m.X.aD (e,true))).2 then t else σ t)).symm
    ·rw [ContinuousMap.comp_apply,pv,P.mi cB]
     have erase:l (T.G.aS (.inr ()) t)=P.b3.bJ.pt:=
         f.erase ⟨.inr (),rfl⟩ t
     exact congrArg Subtype.val erase.symm)
  (by intro j z;rw[ContinuousMap.comp_apply,pd,P.lu])
 exact⟨p,r,hp,hr⟩
end aa.ak.al
namespace aa.ak
open Set Topology ab.Topology
open cC.ah.aN cC.ah.aL
open scoped unitInterval
open ab.Topology.aY.SI
variable(m:ak.{u})(i:Fin m.bt)(H:Finset (Fin m.bt))
def cS:m.ix i×Bool→Fin m.aA×Bool
 | (.inl e,b)=>m.X.ao (m.X.aD (e.val,b))
 | (.inr _,b)=>m.X.ao (if b then i else m.X.dG i)
def dz:m.d6 i H→ℕ→m.ix i×Bool
 | .inl p,t=>
   let a:=m.aj.bL p.val t
   if h:m.X.ai (m.X.aD (a.1,true))≠m.X.ai i then(.inl ⟨a.1,h⟩,a.2)
   else(.inr (m.X.aI a),a.2)
 | .inr p,t=>(.inr (m.X.aI (m.aj.bL p.val t)),decide (m.W.au p.val∈H))
lemma sL(p:{p:Fin m.af//m.X.ai (m.W.au p)≠m.X.ai i})
  (t:ℕ)(ht:t< m.X.k (m.X.aw p.val)):
  m.X.ai (m.X.aD ((m.aj.bL p.val t).1,true))≠m.X.ai i:=by
 rw[m.c3 (m.aj.bL p.val t),m.aj.dc p.val t ht]
 exact p.property
lemma m3(e:m.ix i)(b:Bool):
  m.cS i (e,!b)=((m.cS i (e,b)).1,!(m.cS i (e,b)).2):=by
 cases e with
 | inl e=>simp only[cS,m.aj.aM,ab.ba.aT.ai,ab.ba.aT.dG,
   Equiv.apply_symm_apply]
 | inr v=>cases b<;>simp[cS,ab.ba.aT.ai,ab.ba.aT.dG]
lemma tz(P:m.al)(v:Fin m.aJ)(e:Fin m.a1):
  Function.Surjective (fun a=>(m.cS i (a,true)).1):=by
 intro l
 by_cases h:l=m.X.ai i
 ·exact⟨.inr v,h.symm⟩
 obtain⟨a,rfl⟩:=P.fy e l
 exact⟨.inl ⟨a,h⟩,rfl⟩
end aa.ak
namespace aa
variable{R S V J:Type}
def kj(a b:R→V):List R→V→V→Prop
 | [],x,y=>x=y
 | p::w,x,y=>b p=y∧kj a b w x (a p)
namespace kj
variable{a b:R→V}
lemma uQ{l r:List R}{x y:V}(h:kj a b (l++r) x y):
  ∃z,kj a b l z y∧kj a b r x z:=by
 induction l generalizing y with
 | nil=>exact⟨y,rfl,h⟩
 | cons p l ih=>
  obtain⟨z,hz,hr⟩:=ih h.2
  exact⟨z,⟨h.1,hz⟩,hr⟩
lemma vv(a7:R→Bool)(l:List R)(x y:V)(h:kj a b l x y)
  (fS:∀p∈l,a7 p=false→b p=a p):
  kj a b (l.filter a7) x y:=by
 induction l generalizing y with
 | nil=>exact h
 | cons p l ih=>
  have iB:=ih _ h.2 (fun q hq=>fS q (List.mem_cons_of_mem _ hq))
  cases eq:a7 p with
  | true=>rw[List.filter_cons_of_pos eq];exact⟨h.1,iB⟩
  | false=>
   rw[List.filter_cons_of_neg (by simp[eq]),←show a p=y from
    (fS _ List.mem_cons_self eq).symm.trans h.1]
   exact iB
lemma rename{c d:S→V}(f:S→R)(l:List S)(x y:V)
  (h:kj a b (l.map f) x y)
  (eq:∀p∈l,c p=a (f p)∧d p=b (f p)):kj c d l x y:=by
 induction l generalizing y with
 | nil=>exact h
 | cons p l ih=>
  obtain⟨s,t⟩:=eq p List.mem_cons_self
  refine⟨t.trans h.1,?_⟩
  rw[s]
  exact ih _ h.2 (fun q hq=>eq q (List.mem_cons_of_mem _ hq))
lemma m8{w:J→List R}{aw:R→J}(C:bE w aw)
  (j:J)(mZ:∀p∈w j,b p=a (C.next p)):
  ∃x,kj a b (w j) x x:=by
 obtain⟨p,hp⟩:=C.bq j
 obtain⟨u,v,eq⟩:=List.append_of_mem ((C.gL j _).mpr hp)
 have ne:w j≠[]:=by simp[eq]
 obtain⟨q,l,wz⟩:=List.exists_cons_of_ne_nil ne
 obtain⟨r,gR⟩:=((C.iQ j q [] l wz).resolve_left (by simp)).2
 have yN (t:List R) (z:R) (oI:List R)
   (au:w j=t++z::oI) (vW:∃d,z::oI=d++[C.next q]):
   kj a b (z::oI) (a (C.next q)) (b z):=by
  induction oI generalizing t z with
  | nil=>
   obtain⟨d,h⟩:=vW
   cases d with
   | nil=>exact⟨rfl,congrArg a (List.cons.inj h).1.symm⟩
   | cons=>simp at h
  | cons h r ih=>
   have iB:=C.order j h (t++[z]) r (by rw[au,List.append_assoc];rfl)
   rw[←List.append_assoc,List.getLast?_concat]at iB
   have hz:b h=a z:=(mZ h (by simp[au])).trans (congrArg a iB)
   refine⟨rfl,?_⟩
   rw[←hz]
   apply ih (t++[z]) h (by rw[au,List.append_assoc];rfl)
   obtain⟨d,hd⟩:=vW
   cases d with
   | nil=>simp at hd
   | cons x d=>exact⟨d,(List.cons.inj hd).2⟩
 refine⟨a (C.next q),?_⟩
 have h:=yN [] q l wz ⟨r,gR⟩
 rw[mZ q (by simp[wz])]at h
 rwa[wz]
lemma tc{w:J→List R}{aw:R→J}(C:bE w aw)
  (p:R){x:V}(h:kj a b (w (aw p)) x x):b p=a (C.next p):=by
 rcases C.iB _ p rfl with⟨l,r,eq⟩|⟨l,eq⟩|⟨eq,hn⟩
 ·rw[eq]at h
  obtain⟨z,_,hz⟩:=uQ h
  exact hz.2.1
 ·rw[eq]at h
  obtain⟨z,_,hz⟩:=uQ h.2
  exact h.1.trans (show x=a (C.next p)from hz.2)
 ·rw[eq]at h
  rw[hn]
  exact h.1.trans h.2
end kj
end aa
namespace aa
open Set Topology ab.Topology
open cC.ah.aN cC.ah.aL
open scoped unitInterval
open ab.Topology.aY.SI
variable{V E L J R K:Type}
namespace cb
variable{W:cb V E L J R K}
lemma tA{V' E' R':Type}{v:E'×Bool→V'}
  (W:cb V E L J R K)(D:cK W.aI v)
  (a7:R→Bool)(jM:R'→R){w:J→List R'}
  (bD:bE w (fun p=>W.aw (jM p)))
  (bh:R'→ℕ→E'×Bool)
  (filter:∀j,(W.w j).filter a7=(w j).map jM)
  (fS:∀p t,t<W.k (W.aw p)→a7 p=false→(W.bh p t).1∈D.R)
  (d9:∀p t,t<W.k (W.aw (jM p))→
    v (bh p t)=D.point (W.aI (W.bh (jM p) t))∧
    v (aV (bh p t))=D.point (W.aI (aV (W.bh (jM p) t))))
  (p:R')(t:ℕ)(ht:t<W.k (W.aw (jM p))):
  v (aV (bh p t))=v (bh (bD.next p) t):=by
 let j:=W.aw (jM p)
 let a:=fun q=>D.point (W.aI (W.bh q t))
 let b:=fun q=>D.point (W.aI (aV (W.bh q t)))
 have x7 (q:R) (h:q∈W.w j):t<W.k (W.aw q):=by
  rw[(W.bD.gL j q).mp h]
  exact ht
 obtain⟨x,hx⟩:=kj.m8 (a:=a) (b:=b) W.bD j
  (fun q h=>congrArg D.point (W.gX q t (x7 q h)))
 have uA (q:R) (h:q∈W.w j) (eq:a7 q=false):b q=a q:=by
  let e:D.R:=⟨_,fS q t (x7 q h) eq⟩
  exact(D.eW e (!(W.bh q t).2)).symm.trans (D.eW e (W.bh q t).2)
 have he:=kj.vv a7 _ _ _ hx uA
 rw[filter]at he
 apply kj.tc (a:=fun q=>v (bh q t)) (b:=fun q=>v (aV (bh q t)))
  bD p (x:=x)
 apply kj.rename jM _ _ _ he
 intro q hq
 apply d9
 rw[(bD.gL j q).mp hq]
 exact ht
end cb
end aa
namespace aa.ak
open Set Topology ab.Topology
open cC.ah.aN cC.ah.aL
open scoped unitInterval
open ab.Topology.aY.SI
variable(m:ak.{u})(i:Fin m.bt)(H:Finset (Fin m.bt))
lemma o1(p:m.d6 i H)(t:ℕ)
  (ht:t< m.X.k (m.bF H (m.bm i H p))):
  (m.kd i (m.dz i H p t).1,(m.dz i H p t).2)=
    m.b4 H (m.bm i H p) t:=by
 rcases p with p|p
 ·rw[dz,dif_pos (m.sL i p t ht)]
  rfl
 ·rfl
lemma sg(p:m.d6 i H)(t:ℕ)
  (ht:t< m.X.k (m.bF H (m.bm i H p))):
  m.cS i (m.dz i H p t)=m.ca i H p:=by
 rcases p with p|p
 ·rw[dz,dif_pos (m.sL i p t ht)]
  exact congrArg m.X.ao (m.aj.dc p.val t ht)
 ·simp[dz,cS,ca]
lemma mw(p:m.bR H)(t:ℕ)(ht:t< m.X.k (m.bF H p))
  (uA:m.gK i H p=false):
  (m.b4 H p t).1∈m.oW i:=by
 rcases p with p|p
 ·change m.X.ai (m.X.aD ((m.aj.bL p t).1,true))=_
  rw[m.c3 (m.aj.bL p t),m.aj.dc _ _ ht]
  simpa[gK]using uA
 ·cases uA
namespace al
variable{m:ak.{u}}(P:al m)(i:Fin m.bt)(H:Finset (Fin m.bt))(cB:m.bI)(hi:i∈H)(ho:m.X.dG i∉H)
def eY:cb (m.lO i H) (m.ix i) (Fin m.aA) (Fin m.aR)
  (m.d6 i H) (Σ j:Fin m.aR,Fin (m.X.k j)) where
 aI:=m.nt i H
 aD:=m.cS i
 au:=m.ca i H
 bh:=m.dz i H
 aw p:=m.bF H (m.bm i H p)
 k:=m.X.k
 face:=Equiv.refl _
 w j:=(P.b3.af j).flatMap (m.cy i H)
 bD:=P.o0 i H hi ho
 ij:=P.nv i H
 cj:=m.cj
 aM:=m.m3 i
 bA:=m.sg i H
 gX:=by
  refine cb.tA (P.cG H cB) (m.m2 i H) (m.gK i H)
   (m.bm i H) (P.o0 i H hi ho) (m.dz i H)
   (P.oZ i H cB) (m.mw i H) ?_
  intro p t ht
  have eq:=m.o1 i H p t ht
  change _=m.eP i H (m.a0 H (m.b4 H (m.bm i H p) t))∧
   _=m.eP i H (m.a0 H (aV (m.b4 H (m.bm i H p) t)))
  rw[←eq]
  exact⟨rfl,rfl⟩
 b7:=by
  obtain⟨v⟩:=m.je
  obtain⟨a,_⟩:=m.iN cB v
  exact m.tz i P v a.1
end al
end aa.ak
namespace aa.ak.al
open Set Topology ab.Topology
open cC.ah.aN cC.ah.aL
open scoped unitInterval
open ab.Topology.aY.SI
variable{m:ak.{u}}(P:al m)(i:Fin m.bt)(H:Finset (Fin m.bt))(cB:m.bI)(hi:i∈H)(ho:m.X.dG i∉H)(S:(P.cG H cB).c4.{u})(N:(P.eY i H cB hi ho).c4.{u})
lemma sh(d:kZ (P.bW H) (m.gK i H)):
  ∃(q:C(S.A.aZ.ag,N.A.aZ.ag))
   (g:(m.m2 i H).wV S.G N.G),Function.Surjective q∧cd q∧
   (∀j z,q (S.A.aj.an j z)=N.A.aj.an j (cu.jt (d.time j.1) z))∧
   ∀x,q (S.A.ax x).val=(N.A.ax (g.f x)).val:=by
 obtain⟨g⟩:=(m.m2 i H).map S.G N.G
 have jJ:S.g7 g N.A.aj N.A.ax (Equiv.refl _) d:=by
  refine S.eX g N.A.aj N.A.ax (Equiv.refl _) d
   (P.oZ i H cB) (m.mw i H) ?_ N.bV
  intro j k p u v w t s h
  have nM:=(P.p8 i H j p).mp (by simp[w])
  have eq:=m.o1 i H p k.val (by rw[nM];exact k.isLt)
  refine(N.a3 j k p u v w t s h).trans ?_
  change(N.A.ax ((P.eY i H cB hi ho).a6 N.G (m.dz i H p k.val) t)).val=
   (N.A.ax (g.f ((P.cG H cB).a6 S.G (m.b4 H (m.bm i H p) k.val) t))).val
  rw[←eq]
  exact congrArg (fun x=>(N.A.ax x).val)
   (g.kA (m.dz i H p k.val).1
     (if(m.dz i H p k.val).2 then t else σ t)).symm
 obtain⟨q,hq,an,uZ,mg,_⟩:=S.drop g N.A.aj N.A.ax (Equiv.refl _) d jJ
 exact⟨q,g,uZ,mg,an,hq⟩
lemma q0(v:m.lO i H):
  N.f (N.A.ax (N.G.point v)).val=N.B.pt.val:=by
 obtain⟨⟨a,b⟩,rfl⟩:=m.gw i H v
 have eq:=N.edge (.inr a,!b) 0
 rw[cb.kz]at eq
 have ed:(P.eY i H cB hi ho).aI (.inr a,!b)=
   m.eP i H (a,b):=by cases b<;>rfl
 rw[ed]at eq
 refine eq.trans (congrArg Subtype.val ?_)
 split
 ·exact(N.B.b.edge _).source
 ·rw[unitInterval.symm_zero]
  exact(N.B.b.edge _).target
end aa.ak.al
namespace aa.ak.al
open Set Topology ab.Topology
open cC.ah.aN cC.ah.aL
open scoped unitInterval
open ab.Topology.aY.SI
variable{m:ak.{u}}(P:al m)(i:Fin m.bt)(H:Finset (Fin m.bt))(cB:m.bI)(hi:i∈H)(ho:m.X.dG i∉H)(S:(P.cG H cB).c4.{u})(N:(P.eY i H cB hi ho).c4.{u})(T:(P.cH H cB).c4.{u})(g:P.gm H cB S T)
lemma si (d : kZ (P.bW H) (m.gK i H)) :
  ∃(q:C(S.A.aZ.ag,N.A.aZ.ag)) (r:C(T.A.aZ.ag,N.B.aZ.ag)),
   Function.Surjective q∧cd q∧bO r∧N.f.comp q=r.comp g.map:=by
 obtain⟨q,h,hq,mg,dq,eq⟩:=P.sh i H cB hi ho S N d
 let:CompactSpace N.B.aj.aF:=aK.kU N.B.b
 let gu (l:Fin m.aA):=if l=m.X.ai i then(m.X.ao i).2 else true
 let F:=N.B.b.ku gu
 obtain⟨f⟩:=(m.nZ i H hi ho).map T.G F
 let l:C(T.G.aU,N.B.aj.aF):=f.f
 have a7 (a) (ha:a≠m.X.ai i) (t):
   l (T.G.aS (.inl a) t)=N.B.b.edge a t:=by
  refine(f.a7 ⟨.inl a,mt (m.jz i H hi ho a).mp ha⟩ t).trans ?_
  change(N.B.b.ku gu).aS a t=_
  rw[aK.cE.jc]
  simp[gu,ha]
  rfl
 have mZ (t):l (T.G.aS (.inr ()) t)=
   N.B.b.edge (m.X.ai i) (if(m.X.ao i).2 then t else σ t):=by
  refine(f.a7 ⟨.inr (),m.nP i H hi ho ()⟩ t).trans ?_
  change(N.B.b.ku gu).aS (m.X.ai i) t=_
  rw[aK.cE.jc]
  simp[gu]
  rfl
 have d9 (a : m.ix i) (t : I) :
   (N.f.comp q) (S.A.ax (S.G.aS (m.kd i a) t)).val=
     (N.B.b.edge (m.cS i (a,true)).1
          (if(m.cS i (a,true)).2 then t else σ t)).val:=by
  rw[ContinuousMap.comp_apply,eq]
  exact(congrArg (fun x=>N.f (N.A.ax x).val) (h.kA a t)).trans (N.edge (a,true) t)
 obtain⟨r,hr,oU⟩:=g.aB (N.f.comp q) N.B.aj f (Homeomorph.refl _) d
  (by
    rintro(a|v) t
    ·let j:=m.X.ai (m.X.aD (a,true))
     let s:=if(m.X.ao (m.X.aD (a,true))).2 then t else σ t
     by_cases ha:j=m.X.ai i
     ·have erase:l (T.G.aS (.inl j) s)=N.B.pt:=
           f.erase ⟨_,(m.jz i H hi ho j).mpr ha⟩ s
      rw[ContinuousMap.comp_apply,eq]
      exact(congrArg (fun x=>N.f (N.A.ax x).val) (h.erase ⟨.inl a,ha⟩ t)).trans
           ((P.q0 i H cB hi ho N _).trans (congrArg Subtype.val erase.symm))
     ·exact(d9 (.inl ⟨a,ha⟩) t).trans (congrArg Subtype.val (a7 j ha s).symm)
    ·exact(d9 (.inr v) t).trans (congrArg Subtype.val (mZ t).symm))
  (by intro j z;rw[ContinuousMap.comp_apply,dq];exact N.ck j _)
 exact⟨q,r,hq,mg,oU (m.m1 i H hi ho),hr⟩
end aa.ak.al
namespace aa.ak
variable(m:ak.{u})(i:Fin m.bt)(H:Finset (Fin m.bt))
abbrev kC (a:Fin m.aA):=
 {p:m.d6 i H//(m.ca i H p).1=a}
lemma iS(p:m.ky H):
  (m.ca i H (.inr p)).1=m.X.ai i:=by
 rw[ca]
 split
 ·rfl
 ·exact m.X.eL i
def iy(a:Fin m.aA)(ha:a≠m.X.ai i):
  ↥(m.X.eR a)≃m.kC i H a:=by
 have vR (p:m.X.eR a):=(m.W.bS a p.val).mp p.property
 let f (p:m.X.eR a):m.kC i H a:=
  ⟨.inl ⟨p.val,(vR p).trans_ne ha⟩,vR p⟩
 apply Equiv.ofBijective f
 constructor
 ·intro p q eq
  exact Subtype.ext (congrArg (fun x:m.kC i H a=>
   m.ee H (m.bm i H x.val)) eq)
 ·rintro⟨p|p,hp⟩
  ·exact⟨⟨p.val,(m.W.bS _ _).mpr hp⟩,rfl⟩
  ·exact(ha (hp.symm.trans (m.iS i H p))).elim
def gx:m.ky H≃m.kC i H (m.X.ai i):=by
 let f (p:m.ky H):m.kC i H (m.X.ai i):=
  ⟨.inr p,m.iS i H p⟩
 apply Equiv.ofBijective f
 constructor
 ·exact fun _ _ he=>Sum.inr.inj (congrArg Subtype.val he)
 ·rintro⟨p|p,hp⟩
  ·exact(p.property hp).elim
  ·exact⟨p,rfl⟩
def q1(n:ak.{u})(r:Fin m.aA≃Fin n.aA)
  (u:Fin n.af≃m.d6 i H)
  (bA:∀p,n.X.ai (n.W.au p)=r (m.ca i H (u p)).1)
  (q2:∀p,n.X.k (n.X.aw p)=
    m.X.k (m.bF H (m.bm i H (u p)))):eV m n i H:=by
 let f (a:Fin m.aA):↥(n.X.eR (r a))≃m.kC i H a:=
  Equiv.subtypeEquiv u (fun p=>by rw[n.W.bS,bA,r.apply_eq_iff_eq])
 refine⟨r,fun a ha=>(f a).trans (m.iy i H a ha).symm,
  ((f _).trans (m.gx i H).symm).trans (m.lK H),?_,?_⟩
 ·intro a ha p
  rw[q2]
  change m.X.k (m.bF H (m.bm i H (f a p).val))=
   m.X.k (m.X.aw ((m.iy i H a ha).symm (f a p)).val)
  obtain⟨q,hq⟩:=(m.iy i H a ha).surjective (f a p)
  rw[←hq,Equiv.symm_apply_apply]
  rfl
 ·intro p
  rw[q2]
  let a:=m.X.ai i
  change m.X.k (m.bF H (m.bm i H (f a p).val))=
   m.X.k (m.X.aw (m.lK H ((m.gx i H).symm (f a p))).val.2)
  obtain⟨q,hq⟩:=(m.gx i H).surjective (f a p)
  rw[←hq,Equiv.symm_apply_apply,m.rV]
  rfl
namespace al
variable{m:ak.{u}}(P:al m)(i:Fin m.bt)(H:Finset (Fin m.bt))(cB:m.bI)(hi:i∈H)(ho:m.X.dG i∉H)
def sj(C:(P.eY i H cB hi ho).ke)
  (S:(P.eY i H cB hi ho).c4.{u})
  (sc:ConnectedSpace S.A.aZ.ag)(e:m.ix i):
  eV m (C.dD S sc e) i H:=by
 refine m.q1 i H (C.dD S sc e) C.ai.symm C.cj ?_ ?_
 ·intro p
  change(C.gj (C.gj.symm (C.ai.symm (m.ca i H (C.cj p)).1,
   (m.ca i H (C.cj p)).2))).1=_
  rw[C.gj.apply_symm_apply]
  rfl
 ·intro p
  change m.X.k (C.face (C.face.symm (m.bF H (m.bm i H (C.cj p)))))=_
  rw[C.face.apply_symm_apply]
  rfl
end al
end aa.ak
namespace aa
open ab.cr
section
namespace ey
variable{J A:Type*}
def k3(a:A):FreeGroup (A⊕Unit):=
 FreeGroup.of (.inl a)*(FreeGroup.of (.inr ()))⁻¹
def tB(a:A)(s:J→FreeGroup (A⊕Unit)):J⊕Unit→FreeGroup (A⊕Unit):=
 Sum.elim s (fun _=>k3 a)
section mT
variable{F G B C:Type*}
private lemma uC (i:F→G)(e:G)(bk:∀g,g=e∨∃f,i f=g)
  (x:G→₀ ℤ):
  ∃(y:F→₀ ℤ) (z:ℤ),
   x=Finsupp.lmapDomain ℤ ℤ i y+Finsupp.single e z:=by
 induction x using Finsupp.induction_linear with
 | zero=>exact⟨0,0,by simp⟩
 | add x x' h h'=>
  obtain⟨y,z,rfl⟩:=h
  obtain⟨y',z',rfl⟩:=h'
  exact⟨y+y',z+z',by rw[map_add,Finsupp.single_add,add_add_add_comm]⟩
 | single g a=>
  rcases bk g with rfl|⟨f,rfl⟩
  ·exact⟨0,a,by simp⟩
  ·exact⟨Finsupp.single f a,0,by simp[Finsupp.lmapDomain_apply]⟩
lemma jW(r:F→FreeGroup B)(s:G→FreeGroup C)
  (i:F→G)(e:G)(bk:∀g,g=e∨∃f,i f=g)
  (p:C→B)(eG:∀j,FreeGroup.map p (s (i j))=r j)
  (a b:C)(uD:a≠b)(c9:p a=p b)
  (mx:s e=FreeGroup.of a*(FreeGroup.of b)⁻¹)
  (inj:Function.Injective (boundary ℤ r)):
  Function.Injective (boundary ℤ s):=by
 let P:=Finsupp.lmapDomain ℤ ℤ p
 let L:=Finsupp.lmapDomain ℤ ℤ i
 have jK:P.comp ((boundary ℤ s).comp L)=boundary ℤ r:=by
  apply Finsupp.lhom_ext
  intro j z
  rw[LinearMap.comp_apply,LinearMap.comp_apply]
  change P (boundary ℤ s (Finsupp.lmapDomain ℤ ℤ i (Finsupp.single j z)))=_
  have lift:L (Finsupp.single j z)=Finsupp.single (i j) z:=by
   simp[L,Finsupp.lmapDomain_apply]
  rw[lift,boundary,boundary,
   Finsupp.linearCombination_single,Finsupp.linearCombination_single,map_smul]
  unfold P
  rw[←kr,eG]
 have zero (z:ℤ):P (boundary ℤ s (Finsupp.single e z))=0:=by
  rw[boundary,Finsupp.linearCombination_single,map_smul]
  unfold P
  rw[←kr,mx,map_mul,map_inv,FreeGroup.map.of,FreeGroup.map.of,c9]
  simp
 have x8 (z:ℤ):(boundary ℤ s (Finsupp.single e z)) a=z:=by
  simp[boundary,mx,gV,Finsupp.single_eq_of_ne uD]
 apply(injective_iff_map_eq_zero _).mpr
 intro x hx
 obtain⟨y,z,rfl⟩:=uC i e bk x
 rw[map_add]at hx
 have hz:=congrArg P hx
 rw[map_add,zero,add_zero,map_zero]at hz
 have hy:y=0:=inj ((DFunLike.congr_fun jK y).symm.trans (hz.trans (map_zero _).symm))
 subst y
 rw[map_zero,map_zero,zero_add]at hx
 have h:z=0:=(x8 z).symm.trans (DFunLike.congr_fun hx a)
 simp[h]
lemma trivial(r:F→FreeGroup B)(s:G→FreeGroup C)
  (i:F→G)(e:G)(p:C→B)(l:B→C)
  (eG:∀j,FreeGroup.map p (s (i j))=r j)
  (a b:C)(iY:∀c,l (p c)=c∨l (p c)=a∧c=b)
  (mx:s e=FreeGroup.of a*(FreeGroup.of b)⁻¹)
  (ht:Subsingleton (vN r)):Subsingleton (vN s):=by
 let q:=PresentedGroup.mk (Set.range s)
 have he:q (FreeGroup.of a)=q (FreeGroup.of b):=by
  have hh:q (s e)=1:=PresentedGroup.one_of_mem (Set.mem_range_self e)
  rwa[mx,map_mul,map_inv,mul_inv_eq_one]at hh
 let f:=q.comp (FreeGroup.map l)
 have iZ:f.comp (FreeGroup.map p)=q:=by
  refine FreeGroup.ext_hom _ _ fun c=> ?_
  unfold f
  rw[MonoidHom.comp_apply,MonoidHom.comp_apply,FreeGroup.map.of,FreeGroup.map.of]
  rcases iY c with c9|⟨tC,hb⟩
  ·rw[c9]
  ·rw[tC,hb,he]
 have ker:Subgroup.normalClosure (Set.range r)≤f.ker:=by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨j,rfl⟩
  apply MonoidHom.mem_ker.mpr
  rw[←eG j,←MonoidHom.comp_apply,iZ]
  exact PresentedGroup.one_of_mem (Set.mem_range_self (i j))
 apply subsingleton_of_forall_eq (1:vN s)
 intro x
 obtain⟨v,rfl⟩:=PresentedGroup.mk_surjective _ x
 have h:=ker (PresentedGroup.mk_eq_one_iff.mp
  (ht.elim (PresentedGroup.mk (Set.range r) (FreeGroup.map p v)) 1))
 exact(DFunLike.congr_fun iZ v).symm.trans (MonoidHom.mem_ker.mp h)
end mT
end ey
namespace bd
variable{J A:Type}{r:J→FreeGroup A}
lemma my(h:bd.{u} r)(a:A)(s:J→FreeGroup (A⊕Unit))
  (eG:∀j,FreeGroup.map (Sum.elim id (fun _:Unit=>a)) (s j)=r j):
  bd.{u} (ey.tB a s):=by
 obtain⟨I,U,w,hi,hg⟩:=h
 let i:J⊕I→(J⊕Unit)⊕I:=Sum.map Sum.inl id
 let e:(J⊕Unit)⊕I:= .inl (.inr ())
 let p:(A⊕Unit)⊕U→A⊕U:=Sum.map (Sum.elim id (fun _=>a)) id
 let l:A⊕U→(A⊕Unit)⊕U:=Sum.map Sum.inl id
 let jK:(A⊕Unit)⊕U:= .inl (.inl a)
 let x9:(A⊕Unit)⊕U:= .inl (.inr ())
 let v:I→FreeGroup ((A⊕Unit)⊕U):=fun j=>FreeGroup.map l (w j)
 let q:=cA (ey.tB a s) v
 have bk:∀g,g=e∨∃f,i f=g:=by
  rintro((j|_)|b)
  ·exact .inr ⟨.inl j,rfl⟩
  ·exact .inl rfl
  ·exact .inr ⟨.inr b,rfl⟩
 have hc:∀j,FreeGroup.map p (q (i j))=cA r w j:=by
  rintro(j|b)
  ·change FreeGroup.map p (FreeGroup.map Sum.inl (s j))=
    FreeGroup.map (Sum.inl:A→A⊕U) (r j)
   rw[←eG j,FreeGroup.map.comp,FreeGroup.map.comp]
   rfl
  ·change FreeGroup.map p (FreeGroup.map l (w b))=w b
   have vx:p∘l=id:=by funext x;cases x<;>rfl
   rw[FreeGroup.map.comp,vx,FreeGroup.map.id]
 have iY:∀c,l (p c)=c∨l (p c)=jK∧c=x9:=by
  rintro((c|_)|u)
  ·exact .inl rfl
  ·exact .inr ⟨rfl,rfl⟩
  ·exact .inl rfl
 have mx:q e=FreeGroup.of jK*(FreeGroup.of x9)⁻¹:=by
  change FreeGroup.map (Sum.inl:A⊕Unit→(A⊕Unit)⊕U) (ey.k3 a)=_
  rw[ey.k3,map_mul,map_inv,FreeGroup.map.of,FreeGroup.map.of]
 exact⟨I,U,v,ey.jW _ q i e bk p hc jK x9 (by simp[jK,x9]) rfl mx hi,
   ey.trivial _ q i e p l hc jK x9 iY mx hg⟩
lemma jk(h:bd.{u} r)(a:A)(s:J→FreeGroup (A⊕Unit))
  (eG:∀j,FreeGroup.map (Sum.elim id (fun _:Unit=>a)) (s j)=r j):
  bd.{u} s:=by
 obtain⟨I,U,w,hi,hg⟩:=h.my a s eG
 let v:Unit⊕I→FreeGroup ((A⊕Unit)⊕U):=
  Sum.elim (fun _=>FreeGroup.map Sum.inl (ey.k3 a)) w
 let e:=(Equiv.sumAssoc J Unit I).symm
 let q:=cA (ey.tB a s) w
 have he:cA s v=q∘e:=by funext x;rcases x with(j|b|i)<;>rfl
 refine⟨Unit⊕I,U,v,?_,?_⟩
 ·apply jV ℤ q _ e id e.injective _ hi
  intro i
  rw[FreeGroup.map.id,he]
  rfl
 ·unfold vN
  rw[he,e.surjective.range_comp]
  exact hg
end bd
end
end aa
namespace aa
open ab.ba
lemma bd.tD{J A B:Type}{r:J→FreeGroup A}{s:J→FreeGroup B}
  (h:bd.{u} r)(a:A)(e:Option A≃B)
  (eG:∀j,FreeGroup.map (fun b=>(e.symm b).getD a) (s j)=r j):
  bd.{u} s:=by
 let c:B≃A⊕Unit:=e.symm.trans (Equiv.optionEquivSumPUnit A)
 let t (j:J):=FreeGroup.map c (s j)
 have jK:Sum.elim id (fun _:Unit=>a)∘c=fun b=>(e.symm b).getD a:=by
  funext b
  change Sum.elim id (fun _:Unit=>a) (Equiv.optionEquivSumPUnit A (e.symm b))=_
  cases e.symm b<;>rfl
 have ht:=h.jk a t (fun j=>by
  unfold t
  rw[FreeGroup.map.comp,jK]
  exact eG j)
 exact ht.oO (Equiv.refl J) c (fun _=>rfl)
namespace ak.al
variable{m:ak.{u}}(P:al m)
lemma bl.vy(N:bl m)(l:List (Fin m.af)):
  FreeGroup.map N.lQ
   (bH (N.df P).di (l.map (N.df P).gk.au))=
   bH m.X (l.map m.W.au):=by
 have ai (p:Fin m.af):
   FreeGroup.map N.lQ (aa.bQ (N.df P).di
    ((N.df P).gk.au p))=aa.bQ m.X (m.W.au p):=by
  simp only[aa.bQ,aT.ai,jg.di,jg.gk,
   bl.df,bl.gd,Equiv.apply_symm_apply]
  split<;>simp only[map_inv,FreeGroup.map.of,N.xo,aT.ai]
 induction l with
 | nil=>simp[bH]
 | cons p l ih=>
  simp only[List.map_cons,bH,List.prod_cons,map_mul]at ih⊢
  rw[ai,ih]
lemma sn(i:Fin m.bt)(H:Finset (Fin m.af))
  (sub:H⊆m.X.eR (m.X.ai i))(eQ:H.Nonempty)
  (mF:(m.X.eR (m.X.ai i)\H).Nonempty)(qQ:(av m.X i H).card=0):
  ∃(N:bl m) (e:Option (Fin m.aA)≃Fin N.l),
   (∀p,N.eR p=e (m.rename i H p))∧
   bd.{u} (fun j=>bH (N.df P).di
      ((P.b3.af j).map (N.df P).gk.au)):=by
 obtain⟨cf,b7,jK,lift⟩:=m.uy i H P sub eQ mF qQ
 let l:=Fintype.card (Option (Fin m.aA))
 let e:Option (Fin m.aA)≃Fin l:=Fintype.equivFin _
 let N:bl m:={
  l:=l
  d:=Fintype.card (Fin l×Bool)
  gj:=(Fintype.equivFin _).symm
  cf:=e∘cf
  eR:=e∘m.rename i H
  lQ:=fun b=>(e.symm b).getD (m.X.ai i)
  b7:=e.surjective.comp b7
  jK:=fun a=>by rw[Function.comp_apply,e.symm_apply_apply];exact jK a
  lift:=fun p t ht=>congrArg e (lift p t ht)}
 exact⟨N,e,fun _=>rfl,P.b3.cU.tD (m.X.ai i) e
  (fun j=>N.vy P (P.b3.af j))⟩
end ak.al
end aa
namespace aa.ak.al
open Set Metric Topology ab.Topology ab.cX ab.ba
open scoped unitInterval
open ab.Topology.aY.SI
variable{m:ak.{u}}(P:al m){L X:Type*}[TopologicalSpace X]{x:X}
private lemma tE(p:Fin m.a1→Path x x):
  ∃f:C(aC.aX m.a2.ag,X),
   (∀v,f (aC.point (X:=m.a2.ag) v)=x)∧
   ∀e t,f (aC.aS (X:=m.a2.ag) (P.a2.edge e) t)=p e t:=by
 let:CWComplex.Finite (univ:Set m.a2.ag):=cx _ m.sf
 let:CompactSpace m.a2.ag:=isCompact_univ_iff.mp (ct univ)
 let c:=ContinuousMap.const (fE (univ:Set m.a2.ag) 1) x
 let d (i:aC.edge m.a2.ag):C(aO 1,X):=
  ⟨fun z=>p (P.a2.edge.symm i) (aK.bB.time z),
    (p (P.a2.edge.symm i)).continuous.comp aK.bB.time.continuous⟩
 have jJ (i:aC.edge m.a2.ag) (z:bo 1):
   d i ⟨z.val,sphere_subset_closedBall z.property⟩=c (b1 1 i z):=by
  let w:aO 1:=⟨z.val,sphere_subset_closedBall z.property⟩
  change p (P.a2.edge.symm i) (aK.bB.time w)=x
  rcases aK.bB.es w z.property with h|h
  ·rw[h,Path.source]
  ·rw[h,Path.target]
 refine⟨gQ (C:=(univ:Set m.a2.ag)) 1 c d jJ,?_,?_⟩
 ·intro v
  exact eb 1 c d jJ (cL 0 v (cC.ah.aN.cM 0))
 ·intro e t
  let z:=aP.eM (fun _:Fin 1=>t)
  have ht:aK.bB.time z=t:=congrFun (aP.dC (fun _:Fin 1=>t)) 0
  refine(gp 1 c d jJ (P.a2.edge e) z).trans ?_
  change p (P.a2.edge.symm (P.a2.edge e)) (aK.bB.time z)=p e t
  rw[ht,P.a2.edge.symm_apply_apply]
variable(b:aK.cE L x)(cf:Fin m.a1→L)
lemma tF:
  ∃f:C(aC.aX m.a2.ag,X),
   (∀v,f (aC.point (X:=m.a2.ag) v)=x)∧
   ∀(a:m.pz) (t:I),f (cv P a t)=
    b.edge (cf a.1) (if(m.X.ao (m.X.aD a)).2 then t else σ t):=by
 let p (e:Fin m.a1):=if(m.X.ao (m.X.aD (e,true))).2 then
  b.edge (cf e)else(b.edge (cf e)).symm
 obtain⟨f,pt,a6⟩:=P.tE p
 refine⟨f,pt,?_⟩
 rintro⟨e,_|_⟩ t
 ·change f (aC.aS (X:=m.a2.ag) (P.a2.edge e) (σ t))=
   b.edge (cf e) (if(m.X.ao (m.X.aD (e,false))).2 then t else σ t)
  have x1:m.X.aD (e,false)=m.X.dG (m.X.aD (e,true)):=m.aj.aM e true
  rw[a6,x1,aT.dG,Equiv.apply_symm_apply]
  cases h:(m.X.ao (m.X.aD (e,true))).2<;>simp[p,h]
 ·change f (aC.aS (X:=m.a2.ag) (P.a2.edge e) t)=
   b.edge (cf e) (if(m.X.ao (m.X.aD (e,true))).2 then t else σ t)
  rw[a6]
  cases h:(m.X.ao (m.X.aD (e,true))).2<;>simp[p,h]
lemma tG(uZ:Function.Surjective cf)(f:C(aC.aX m.a2.ag,X))
  (pt:∀v,f (aC.point (X:=m.a2.ag) v)=x)
  (bA:∀(a:m.pz) (t:I),f (cv P a t)=
    b.edge (cf a.1) (if(m.X.ao (m.X.aD a)).2 then t else σ t)):
  Function.Surjective f:=by
 intro y
 obtain⟨_|⟨l,t⟩,rfl⟩:=b.aQ.surjective y
 ·obtain⟨z⟩:=m.sc.toNonempty
  obtain⟨v⟩:=aC.jy (X:=m.a2.ag) m.a2.pj z
  exact⟨_,pt v⟩
 ·obtain⟨e,rfl⟩:=uZ l
  let a:m.pz:=(e,true)
  change∃w,f w=b.edge (cf a.1) t
  by_cases h:(m.X.ao (m.X.aD a)).2=true
  ·exact⟨cv P a t,by rw[bA,if_pos h]⟩
  ·exact⟨cv P a (σ t),by rw[bA,if_neg h,unitInterval.symm_symm]⟩
end aa.ak.al
namespace aa.ak.al
open Set Topology ab.Topology
open cC.ah.aN cC.ah.aL
open scoped unitInterval
open ab.Topology.aY.SI
variable{m:ak.{u}}{P:al m}
namespace bl
variable(N:bl m)(P:al m)(B:cR.{u} (Fin m.aR) (Fin N.l) (N.aW P))
structure o2(g:C(m.a2.ag,B.aZ.ag)):Prop where
 b7:Function.Surjective g
 bA:∀a t,g (m.a6 P.a2.edge a t)=(B.b.edge (N.cf a.1)
  (if(m.X.ao (m.X.aD a)).2 then t else unitInterval.symm t)).val
 ck:∀j z,g (m.bC (P.face j) z)=B.aj.an j.1 z
lemma qR:∃g,N.o2 P B g:=by
 obtain⟨f,pt,bA⟩:=P.tF B.b N.cf
 have b7:=P.tG B.b N.cf N.b7 f pt bA
 let A:=bc (X:=m.a2.ag) 2 m.a2.pj
 let l:=(cq B.aj.aF).comp f
 let d:=fun i=>B.aj.an (P.face.symm i).1
 have a3 (j:Σ j:Fin m.aR,Fin (m.X.k j)) (s:I)
   (x:aC.aX m.a2.ag) (hx:x.val=m.bC (P.face j) (aK.aB s 0)):
   B.aj.an j.1 (aK.aB s 0)=l x:=by
  obtain⟨a,u,v,t,w,time⟩:=nY P j.1 s
  have nM:=(P.b3.aw j.1 a).mp (by simp[w])
  have ht:j.2.val< m.X.k (m.X.aw a):=by rw[nM];exact j.2.isLt
  have eq:x=cv P (m.aj.bL a j.2.val) t:=by
   apply Subtype.ext
   rw[hx,P.a3 j.1 j.2 a u v w t s time,eu]
  change _=(f x).val
  rw[eq,bA,m.aj.dc a j.2.val ht,N.lift a _ ht,B.a3,N.fx P B j.1 a u v w t s time]
 have jJ (i:RelCWComplex.cell m.a2.ag 2) (z:aO 2) (hz: ‖z.val‖ =1):
   d i z=l ⟨A.an i z,A.boundary i z hz⟩:=by
  obtain⟨j,rfl⟩:=P.face.surjective i
  let x:aC.aX m.a2.ag:=⟨A.an (P.face j) z,A.boundary _ _ hz⟩
  let y:bu.S:=⟨z.val,by rw[Metric.mem_sphere,dist_zero_right];exact hz⟩
  obtain⟨s,r,eq,gn⟩:=eB y
  have he:z=aK.aB s r:=Subtype.ext eq
  have hx:x.val=m.bC (P.face j) (aK.aB s r):=congrArg (m.bC (P.face j)) he
  change B.aj.an (P.face.symm (P.face j)).1 z=l x
  rw[P.face.symm_apply_apply,he]
  by_cases hr:r=0
  ·subst r
   exact a3 j s x hx
  ·have h:s=0∨s=1∨r=1:=by tauto
   rw[B.bV j.1 s r h,←B.bV j.1 0 0 (.inl rfl)]
   exact a3 j 0 x (hx.trans (P.bV j s r h))
 obtain⟨g,fD,ck⟩:=dB.dT A l d jJ
 have lu (j:Σ j:Fin m.aR,Fin (m.X.k j)) (z:aO 2):
   g (m.bC (P.face j) z)=B.aj.an j.1 z:=by
  refine(ck (P.face j) z).trans ?_
  rw[show d (P.face j)=B.aj.an j.1 by simp[d]]
 refine⟨g,?_,?_,lu⟩
 ·intro y
  obtain⟨x|⟨j,z⟩,rfl⟩:=B.aj.aQ.surjective y
  ·obtain⟨a,rfl⟩:=b7 x
   exact⟨_,fD a⟩
  ·exact⟨_,lu ⟨j,⟨0,m.cj j⟩⟩ z⟩
 ·intro a t
  rw[←eu P a t]
  exact(fD (cv P a t)).trans (congrArg Subtype.val (bA a t))
end bl
end aa.ak.al
namespace aa.ak.al.bl
open Set Topology ab.Topology
open cC.ah.aN cC.ah.aL
open scoped unitInterval
open ab.Topology.aY.SI
variable{m:ak.{u}}(N:bl m)(P:al m)(B:cR.{u} (Fin m.aR) (Fin N.l) (N.aW P))
lemma wA(edge:Fin m.a1)(g:C(m.a2.ag,B.aZ.ag))
  (bA:∀a t,g (m.a6 P.a2.edge a t)=
    (B.b.edge (N.cf a.1) (if(m.X.ao (m.X.aD a)).2 then t else σ t)).val)
  (ck:∀j z,g (m.bC (P.face j) z)=B.aj.an j.1 z):
  ∃r:C(B.aZ.ag,m.b3.ag),m.f=r.comp g:=by
 obtain⟨h,_,hl⟩:=B.b.dT P.b3.bJ.pt (fun i=>P.b3.bJ.b.edge (N.lQ i))
 let l:=(cq P.b3.aj.aF).comp h
 have lL (a:m.pz) (t:I):
   ∃y:B.aj.aF,g (m.a6 P.a2.edge a t)=y.val∧
    m.f (m.a6 P.a2.edge a t)=l y:=by
  refine⟨_,bA a t,?_⟩
  rw[P.a2.bA,P.bQ]
  unfold l
  rw[ContinuousMap.comp_apply,hl,N.vt]
  rfl
 have fB (x:aC.aX m.a2.ag):
   ∃y:B.aj.aF,g x.val=y.val∧m.f x.val=l y:=by
  rcases aC.bk x with⟨v,rfl⟩|⟨e,t,rfl⟩
  ·let:CWComplex.Finite (univ:Set m.a2.ag):=cx _ m.sf
   let:=m.sc
   obtain⟨e,b,he⟩:=aC.eD (X:=m.a2.ag)
    m.a2.pj (P.a2.edge edge) v
   obtain⟨i,rfl⟩:=P.a2.edge.surjective e
   rw[←he]
   exact lL (i,b) 0
  ·obtain⟨i,rfl⟩:=P.a2.edge.surjective e
   exact lL (i,true) t
 let a:=bc (X:=m.a2.ag) 2 m.a2.pj
 have jJ (j:Fin m.aR) (z:aO 2) (hz: ‖z.val‖ =1):
   P.b3.aj.an j z=l ⟨B.aj.an j z,B.aj.boundary j z hz⟩:=by
  let i:Σ j:Fin m.aR,Fin (m.X.k j):=⟨j,⟨0,m.cj j⟩⟩
  obtain⟨y,hg,hy⟩:=fB ⟨a.an (P.face i) z,a.boundary _ _ hz⟩
  change g (m.bC (P.face i) z)=y.val at hg
  have he:y=⟨B.aj.an j z,B.aj.boundary j z hz⟩:=
   Subtype.ext (hg.symm.trans (ck i z))
  exact(P.lu i z).symm.trans (hy.trans (congrArg l he))
 obtain⟨r,fD,an⟩:=dB.dT B.aj l P.b3.aj.an jJ
 refine⟨r,ContinuousMap.ext ?_⟩
 intro x
 obtain⟨w|⟨i,z⟩,rfl⟩:=a.aQ.surjective x
 ·obtain⟨y,hg,hy⟩:=fB w
  change m.f w.val=r (g w.val)
  rw[hg,fD,hy]
 ·obtain⟨j,rfl⟩:=P.face.surjective i
  change m.f (m.bC (P.face j) z)=r (g (m.bC (P.face j) z))
  rw[P.lu,ck,an]
end aa.ak.al.bl
namespace aa.ak.al
open Set Topology ab.Topology
open cC.ah.aN cC.ah.aL
open scoped unitInterval
open ab.Topology.aY.SI
variable{m:ak.{u}}{P:al m}
namespace bl
variable(N:bl m)(P:al m)(B:cR.{u} (Fin m.aR) (Fin N.l) (N.aW P)){g:C(m.a2.ag,B.aZ.ag)}(h:N.o2 P B g)(edge:Fin m.a1)
def dD:ak.{u} where
 a2:=m.a2
 b3:=B.aZ
 sf:=m.sf
 tf:=B.finite
 sc:=m.sc
 f:=g
 b7:=h.b7
 bt:=N.d
 aA:=N.l
 aJ:=m.aJ
 a1:=m.a1
 aR:=m.aR
 af:=m.af
 X:=(N.df P).di
 W:=(N.df P).gk
 gG:=(N.df P).gG
 aj:=(N.df P).aj
 cj:=m.cj
 iN _:=(aX P).b7 m.sf m.sc edge
 ed:=m.ed
def aD(i:Fin N.d):C(I,B.aZ.ag):=
 if(N.gj i).2 then(cq B.aj.aF).comp (B.b.edge (N.gj i).1).toContinuousMap
 else(cq B.aj.aF).comp (B.b.edge (N.gj i).1).symm.toContinuousMap
lemma r9(i:Fin N.d)(t:I):
  N.aD P B i t=(B.b.edge (N.gj i).1
   (if(N.gj i).2 then t else unitInterval.symm t)).val:=by
 unfold aD
 split<;>rfl
lemma fh(sK:bd.{u} (fun j=>bH (N.df P).di
  ((P.b3.af j).map (N.df P).gk.au))):
  (N.dD P B h edge).lG:=by
 have zV (j:Fin m.aR) (p:Fin m.af) (u v:List (Fin m.af))
   (w:P.b3.af j=u++p::v) (t s:I)
   (time:(s:ℝ)*((P.b3.af j).length:ℝ)=(v.length:ℝ)+(t:ℝ)):
   B.dU j s=B.b.edge (N.gj (N.gj.symm (N.gd p))).1
    (if(N.gj (N.gj.symm (N.gd p))).2 then t else unitInterval.symm t):=by
  rw[N.gj.apply_symm_apply]
  exact N.fx P B j p u v w t s time
 let R:=j7 (N.dD P B h edge) P.b3.af P.b3.unique P.b3.aw B.aj
  B.pt B.b B.dU B.a3 B.bV zV sK
 have bA (a:m.pz) (t:I):
   g (m.a6 P.a2.edge a t)=N.aD P B ((N.df P).aD a) t:=by
  rw[h.bA,N.r9]
  simp only[df,Equiv.apply_symm_apply]
 let S:lF (N.dD P B h edge):={
  edge:=P.a2.edge
  aD:=N.aD P B
  dx:=(aX P).dx
  bA:=bA
  mW:=P.a2.mW}
 exact⟨⟨S,R,P.face,N.r9 P B,h.ck,P.order,P.a3,P.bV⟩⟩
lemma vz:iO m (N.dD P B h edge):=by
 obtain⟨r,eq⟩:=N.wA P B edge g h.bA h.ck
 exact⟨.refl _,r,show m.f.Homotopic (r.comp g) by rw[eq]⟩
end bl
end aa.ak.al
namespace aa.ak
open Finset ab.ba
structure bX(m n:ak.{u})(a:Fin n.aA)
  (S:Finset (Fin m.af))(q:ℕ)where
 af:↥(n.X.eR a)≃(↥S⊕Fin (if 0<q then 1 else 0))
 mz:∀p:n.X.eR a,n.X.k (n.X.aw p.val)=
  Sum.elim (fun s:S=>m.X.k (m.X.aw s.val)) (fun _=>q) (af p)
namespace bX
variable{m n:ak.{u}}{a:Fin n.aA}{S:Finset (Fin m.af)}{q:ℕ}(h:bX m n a S q)
include h
lemma bound{p:Fin n.af}(hp:p∈n.X.eR a):
  n.X.k (n.X.aw p)≤ max m.bZ q:=by
 rw[h.mz ⟨p,hp⟩]
 cases h.af ⟨p,hp⟩with
 | inl s=>exact(m.bound _).trans (le_max_left _ _)
 | inr _=>exact le_max_right _ _
lemma rD(d:ℕ):(n.X.af a d).card=
  (S.filter fun p=>d≤ m.X.k (m.X.aw p)).card+
    (if 0<q∧d≤q then 1 else 0):=by
 let e9:(↥S⊕Fin (if 0<q then 1 else 0))→ℕ:=
  Sum.elim (fun s:S=>m.X.k (m.X.aw s.val)) (fun _=>q)
 let t5 (k:ℕ):ℕ:=if d≤k then 1 else 0
 rw[aT.af,card_filter,card_filter,←sum_attach,←sum_attach S,
  attach_eq_univ,attach_eq_univ]
 calc
  _=∑z,t5 (e9 z):=by
   apply Fintype.sum_equiv h.af
   intro p
   exact congrArg t5 (h.mz p)
  _=_:=by
   rw[Fintype.sum_sum_type]
   refine congrArg₂ (·+·) rfl ?_
   change(∑_:Fin (if 0<q then 1 else 0),t5 q)=_
   rw[sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
   by_cases hq:0<q<;>simp[hq,t5]
end bX
structure c6(m n:ak.{u})(i:Fin m.bt)
  (H:Finset (Fin m.af))where
 aA:Option (Fin m.aA)≃Fin n.aA
 dd:∀a,a≠m.X.ai i→
  bX m n (aA (some a)) (m.X.eR a) 0
 left:bX m n (aA (some (m.X.ai i)))
  (m.X.eR (m.X.ai i)∩H) (av m.X i H).card
 right:bX m n (aA none)
  (m.X.eR (m.X.ai i)\H) (av m.X i H).card
namespace c6
variable{m n:ak.{u}}{i:Fin m.bt}{H:Finset (Fin m.af)}(h:c6 m n i H)
include h
lemma bZ:n.bZ≤ max m.bZ (av m.X i H).card:=by
 apply Finset.sup_le
 intro j _
 obtain⟨p,rfl⟩:=n.W.bq j
 obtain⟨a,ha⟩:=h.aA.surjective (n.X.ai (n.W.au p))
 have hp:=(n.W.bS _ p).mpr ha.symm
 cases a with
 | none=>exact h.right.bound hp
 | some a=>
  by_cases he:a=m.X.ai i
  ·subst a
   exact h.left.bound hp
  ·exact((h.dd a he).bound hp).trans (max_le_max le_rfl (Nat.zero_le _))
lemma su(a:Fin m.aA)(ha:a≠m.X.ai i)(d:ℕ):
  (n.X.af (h.aA (some a)) d).card=(m.X.af a d).card:=by
 simpa only[aT.af,lt_self_iff_false,false_and,ite_false,add_zero]
  using(h.dd a ha).rD d
lemma tH(d:ℕ):
  (n.X.af (h.aA (some (m.X.ai i))) d).card=
    (m.X.af (m.X.ai i) d∩H).card+
    (if 0<(av m.X i H).card∧d≤(av m.X i H).card then 1 else 0):=by
 rw[h.left.rD,aT.af,filter_inter]
lemma sv(d:ℕ):
  (n.X.af (h.aA none) d).card=
    (m.X.af (m.X.ai i) d\H).card+
    (if 0<(av m.X i H).card∧d≤(av m.X i H).card then 1 else 0):=by
 rw[h.right.rD]
 refine congrArg₂ (·+·) (congrArg Finset.card ?_) rfl
 ext p
 simp only[aT.af,mem_sdiff,mem_filter]
 exact and_assoc.trans (and_congr_right (fun _=>and_comm) |>.trans and_assoc.symm)
lemma o3(d:ℕ)(g:ℕ→ℕ):
  let a:=m.X.ai i
  let q:=(av m.X i H).card
  let b:=if 0<q∧d≤q then 1 else 0
  ∑c,g (n.X.af c d).card=
   g ((m.X.af a d∩H).card+b)+g ((m.X.af a d\H).card+b)+
    ∑c∈univ.erase a,g (m.X.af c d).card:=by
 dsimp only
 rw [← h.aA.sum_comp (fun c => g (n.X.af c d).card),Fintype.sum_option,
  ←add_sum_erase univ (fun c=>g (n.X.af (h.aA (some c)) d).card)
   (mem_univ (m.X.ai i)),h.tH,h.sv,←add_assoc,add_comm
     (g ((m.X.af (m.X.ai i) d\H).card+_))]
 refine congrArg₂ (·+·) rfl (sum_congr rfl ?_)
 intro c hc
 exact congrArg g (h.su c (mem_erase.mp hc).1 d)
lemma cn:n.cn=
  fq m.X (m.X.ai i) H (av m.X i H).card:=by
 funext d
 refine Prod.ext ?_ (h.o3 d dQ)
 change(∑c,(n.X.af c d).card)=m.X.l6 d+
  2*(if 0<(av m.X i H).card∧d≤(av m.X i H).card then 1 else 0)
 have he:=h.o3 d id
 dsimp only[id]at he
 rw[he,aT.l6,←add_sum_erase univ
  (fun c=>(m.X.af c d).card) (mem_univ (m.X.ai i))]
 have hc:=card_inter_add_card_sdiff (m.X.af (m.X.ai i) d) H
 omega
end c6
end aa.ak
namespace aa.ak.al
open Set Topology ab.Topology
open cC.ah.aN cC.ah.aL
open scoped unitInterval
open ab.Topology.aY.SI
variable{m:ak.{u}}{P:al m}
namespace bl
variable(N:bl m)(P:al m)(B:cR.{u} (Fin m.aR) (Fin N.l) (N.aW P)){g:C(m.a2.ag,B.aZ.ag)}(h:N.o2 P B g)(edge:Fin m.a1)
def m4(a:Fin N.l)(S:Finset (Fin m.af))
  (eq:∀p,N.eR p=a↔p∈S):
  bX m (N.dD P B h edge) a S 0:=by
 let n:=N.dD P B h edge
 have gL (p:Fin m.af):p∈n.X.eR a↔p∈S:=by
  refine(n.W.bS a p).trans ?_
  change(N.gj (N.gj.symm (N.gd p))).1=a↔_
  rw[N.gj.apply_symm_apply]
  exact eq p
 let f:↥(n.X.eR a)≃↥S:=Equiv.subtypeEquivRight gL
 exact⟨f.trans (Equiv.sumEmpty _ (Fin 0)).symm,fun _=>rfl⟩
def wB(i:Fin m.bt)(H:Finset (Fin m.af))
  (qQ:(av m.X i H).card=0)
  (e:Option (Fin m.aA)≃Fin N.l)(eq:∀p,N.eR p=e (m.rename i H p)):
  c6 m (N.dD P B h edge) i H:=by
 refine⟨e,?_,?_,?_⟩
 ·intro a ha
  apply N.m4 P B h edge
  intro p
  erw[eq,e.apply_eq_iff_eq,rename]
  simp only[Finset.mem_sdiff,m.W.bS]
  split
  ·rename_i hx
   simp[hx.1,Ne.symm ha]
  ·simp
 ·rw[qQ]
  apply N.m4 P B h edge
  intro p
  erw[eq,e.apply_eq_iff_eq,rename]
  simp only[Finset.mem_inter,Finset.mem_sdiff,m.W.bS]
  split<;>simp_all only[Option.some.injEq,reduceCtorEq]<;>tauto
 ·rw[qQ]
  apply N.m4 P B h edge
  intro p
  erw[eq,e.apply_eq_iff_eq,rename]
  split<;>simp_all
end bl
lemma tI(P:al m)(i:Fin m.bt)(H:Finset (Fin m.af))
  (sub:H⊆m.X.eR (m.X.ai i))(eQ:H.Nonempty)
  (mF:(m.X.eR (m.X.ai i)\H).Nonempty)(qQ:(av m.X i H).card=0):
  ∃n:ak.{u},lG n∧Nonempty (c6 m n i H)∧iO m n:=by
 obtain⟨N,e,eq,sK⟩:=P.sn i H sub eQ mF qQ
 obtain⟨B⟩:=r3.{u} (N.aW P) (N.qZ P)
 obtain⟨g,h⟩:=N.qR P B
 obtain⟨p,_⟩:=eQ
 let edge:=(m.aj.bL p 0).1
 exact⟨N.dD P B h edge,N.fh P B h edge sK,
  ⟨N.wB P B h edge i H qQ e eq⟩,N.vz P B h edge⟩
end aa.ak.al
namespace aa.ak
open Finset
variable(m:ak.{u})(i:Fin m.bt)(H:Finset (Fin m.af))
abbrev g9:=Fin m.a1⊕↥(av m.X i H)
def dj:m.g9 i H→Fin m.a1:=Sum.elim id Subtype.val
def fG(e:Fin m.a1):=(m.X.ao (m.X.aD (e,true))).2
open scoped Classical in
def dM:m.g9 i H→Option (Fin m.aA)
 | .inr _=>none
 | .inl e=>
  if dL m.X i (m.X.eR (m.X.ai i)\H) e∧e∉av m.X i H then
   none
  else some (m.X.ai (m.X.aD (e,true)))
def jl(p:Fin m.af)(t:ℕ):m.g9 i H×Bool:=
 let a:=m.aj.bL p t
 (if h:p∈m.X.eR (m.X.ai i)\H∧a.1∈av m.X i H then
   .inr ⟨a.1,h.2⟩else .inl a.1,a.2)
lemma mA(p:Fin m.af)(t:ℕ):
  (m.dj i H (m.jl i H p t).1,(m.jl i H p t).2)=m.aj.bL p t:=by
 dsimp only[jl]
 split<;>rfl
private lemma dJ{e:Fin m.a1}(he:dL m.X i H e):
  m.X.ai (m.X.aD (e,true))=m.X.ai i:=by
 obtain⟨d,hd,_⟩:=he
 exact(m.c3 (e,d)).trans (congrArg m.X.ai hd)
lemma k4(e:m.g9 i H):
  (m.dM i H e).getD (m.X.ai i)=
    m.X.ai (m.X.aD (m.dj i H e,true)):=by
 rcases e with e|e
 ·rw[dM]
  split
  ·rename_i h
   exact(m.dJ i _ h.1).symm
  ·rfl
 ·exact(m.dJ i H
   ((fl m.X m.aj.aM i H _).mp e.property).1).symm
lemma hH(e:↥(av m.X i H)):
  m.dM i H (.inl e.val)=some (m.X.ai i):=by
 have he:=((fl m.X m.aj.aM i H _).mp e.property).1
 rw[dM,if_neg (fun h=>h.2 e.property),m.dJ i H he]
lemma uE(p:Fin m.af)(t:ℕ)(ht:t< m.X.k (m.X.aw p)):
  m.dM i H (m.jl i H p t).1=m.rename i H p:=by
 let L:=m.X.eR (m.X.ai i)\H
 let e:=(m.aj.bL p t).1
 have eq:m.X.ai (m.X.aD (e,true))=m.X.ai (m.W.au p):=
  (m.c3 _).trans (congrArg m.X.ai (m.aj.dc p t ht))
 dsimp only[jl]
 by_cases hp:p∈L
 ·rw[rename,if_pos hp]
  by_cases he:e∈av m.X i H
  ·rw[dif_pos ⟨hp,he⟩]
   rfl
  ·have h:=m.dS i L p hp (mem_sdiff.mp hp).1 t ht
   rw[dif_neg (fun hh=>he hh.2),dM,if_pos ⟨h,he⟩]
 ·have hn:¬(dL m.X i L e∧e∉av m.X i H):=by
   rintro⟨h,he⟩
   have ho:=(m.W.bS _ p).mpr (eq.symm.trans (m.dJ i L h))
   have hh:p∈H:=by_contra fun h'=>hp (mem_sdiff.mpr ⟨ho,h'⟩)
   exact he ((fl m.X m.aj.aM i H e).mpr
    ⟨m.dS i H p hh ho t ht,h⟩)
  rw[dif_neg (fun hh=>hp hh.1),dM,if_neg hn,rename,if_neg hp,eq]
lemma o4(P:m.al)(cj:0<(av m.X i H).card):
  Function.Surjective (m.dM i H):=by
 obtain⟨e,he⟩:=card_pos.mp cj
 rintro(_|a)
 ·exact⟨.inr ⟨e,he⟩,rfl⟩
 ·by_cases ha:a=m.X.ai i
  ·exact⟨.inl e,(m.hH i H ⟨e,he⟩).trans (congrArg some ha.symm)⟩
  obtain⟨f,hf⟩:=P.fy e a
  refine⟨.inl f,?_⟩
  rw[dM,if_neg]
  ·exact congrArg some hf
  ·exact fun h=>ha (hf.symm.trans (m.dJ i _ h.1))
end aa.ak
namespace aa.ak
open ab.ba
variable(m:ak.{u})(i:Fin m.bt)(H:Finset (Fin m.af))
def bY:Fin (av m.X i H).card≃↥(av m.X i H):=
 (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
lemma lR(e:Fin m.a1):
  (m.X.ao (m.X.aD (e,m.fG e))).2=true:=by
 cases h:m.fG e
 ·have hh:=m.aj.aM e true
  change m.X.aD (e,false)=_ at hh
  rw[hh]
  simp only[aT.dG,Equiv.apply_symm_apply]
  change(!m.fG e)=true
  rw[h];rfl
 ·exact h
lemma sw(e:Fin m.a1):
  (m.X.ao (m.X.aD (e,!m.fG e))).2=false:=by
 simp only[m.aj.aM,aT.dG,Equiv.apply_symm_apply,m.lR,Bool.not_true]
def o5:Fin m.aR⊕Unit→ℕ:=
 Sum.elim m.X.k (fun _=>(av m.X i H).card)
def uF:(Σ j,Fin (m.o5 i H j))≃
  ((Σ j:Fin m.aR,Fin (m.X.k j))⊕↥(av m.X i H)) where
 toFun
  | ⟨.inl j,k⟩=> .inl ⟨j,k⟩
  | ⟨.inr _,k⟩=> .inr (m.bY i H k)
 invFun
  | .inl ⟨j,k⟩=>⟨.inl j,k⟩
  | .inr e=>⟨.inr (),(m.bY i H).symm e⟩
 left_inv:=by
  rintro⟨j|⟨⟩,k⟩
  ·rfl
  ·exact congrArg (fun k=>(⟨.inr (),k⟩:Σ j,Fin (m.o5 i H j)))
     ((m.bY i H).symm_apply_apply k)
 right_inv:=by
  rintro(⟨j,k⟩|e)
  ·rfl
  ·exact congrArg Sum.inr ((m.bY i H).apply_symm_apply e)
def bP:Fin m.af⊕Bool→Option (Fin m.aA)×Bool
 | .inl p=>(m.rename i H p,(m.X.ao (m.W.au p)).2)
 | .inr true=>(some (m.X.ai i),true)
 | .inr false=>(none,false)
def ea:Fin m.af⊕Bool→Fin m.aR⊕Unit
 | .inl p=> .inl (m.X.aw p)
 | .inr _=> .inr ()
variable(aH:0<(av m.X i H).card)
def eZ(aH:0<(av m.X i H).card):
  Fin m.af⊕Bool→ℕ→m.g9 i H×Bool
 | .inl p,t=>m.jl i H p t
 | .inr b,t=>
  let e:=m.bY i H (if h:t<(av m.X i H).card then⟨t,h⟩else⟨0,aH⟩)
  if b then(.inl e.val,m.fG e.val)else(.inr e,!m.fG e.val)
lemma hN(k:Fin (av m.X i H).card):
  m.eZ i H aH (.inr true) k.val=
   (.inl (m.bY i H k).val,m.fG (m.bY i H k).val):=by
 simp only[eZ,dif_pos k.isLt,Fin.eta,ite_true]
lemma gy(k:Fin (av m.X i H).card):
  m.eZ i H aH (.inr false) k.val=
   (.inr (m.bY i H k),!m.fG (m.bY i H k).val):=by
 simp only[eZ,dif_pos k.isLt,Fin.eta,Bool.false_eq_true,ite_false]
namespace al
variable{m:ak.{u}}(P:al m)
def cz:Fin m.aR⊕Unit→List (Fin m.af⊕Bool)
 | .inl j=>(P.b3.af j).map Sum.inl
 | .inr _=>[.inr true,.inr false]
lemma iU(j:Fin m.aR⊕Unit):(P.cz j).Nodup:=by
 rcases j with j|_
 ·exact(P.b3.unique j).map Sum.inl_injective
 ·simp[cz]
def fX:bE P.cz m.ea:=by
 refine bE.ni _ _ ?_ P.iU ?_
 ·rintro(j|⟨⟩) (p|b)
  ·rw[cz,List.mem_map_of_injective Sum.inl_injective,P.b3.aw,
    ea,Sum.inl.injEq]
  ·simp[cz,ea]
  ·simp[cz,ea]
  ·cases b<;>simp[cz,ea]
 ·rintro(j|⟨⟩)
  ·simp[cz,P.et j]
  ·simp[cz]
lemma o6(p:Fin m.af):
  P.fX.next (.inl p)= .inl (m.W.next p):=by
 let j:=m.X.aw p
 obtain⟨u,v,h⟩:=List.append_of_mem ((P.b3.aw j p).mpr rfl)
 have w:P.cz (.inl j)=u.map Sum.inl++ .inl p::v.map Sum.inl:=by
  rw[cz,h,List.map_append,List.map_cons]
 rw[P.fX.order _ _ _ _ w,←List.map_append,List.getLast?_map,
  Option.getD_map,P.order _ _ _ _ h]
lemma o7(b:Bool):P.fX.next (.inr b)= .inr (!b):=by
 cases b
 ·exact P.fX.order (.inr ()) (.inr false) [.inr true] [] rfl
 ·exact P.fX.order (.inr ()) (.inr true) [] [.inr false] rfl
private lemma tJ(p:Fin m.af)(t:ℕ)(ht:t< m.X.k (m.X.aw p)):
  (bl.aX P).aI (aV (m.aj.bL p t))=
    (bl.aX P).aI (m.aj.bL (m.W.next p) t):=by
 apply(bl.aX P).ch
 rw[←cp.dx,←cp.dx]
 change m.a6 P.a2.edge _ 0=m.a6 P.a2.edge _ 0
 rw[P.a2.dx,P.a2.dx,m.aj.gX p t ht]
variable(i:Fin m.bt)(H:Finset (Fin m.af))(aH:0<(av m.X i H).card)
def a5(aH:0<(av m.X i H).card):
  cb (Fin m.aJ) (m.g9 i H) (Option (Fin m.aA))
   (Fin m.aR⊕Unit) (Fin m.af⊕Bool)
   ((Σ j:Fin m.aR,Fin (m.X.k j))⊕↥(av m.X i H)) where
 aI a:=(bl.aX P).aI (m.dj i H a.1,a.2)
 aD a:=(m.dM i H a.1,(m.X.ao (m.X.aD (m.dj i H a.1,a.2))).2)
 au:=m.bP i H
 bh:=m.eZ i H aH
 aw:=m.ea
 k:=m.o5 i H
 face:=m.uF i H
 w:=P.cz
 bD:=P.fX
 ij:=P.iU
 cj:=by
  rintro(j|_)
  ·exact m.cj j
  ·exact aH
 aM e b:=by
  simp only[m.aj.aM,aT.dG,Equiv.apply_symm_apply]
 bA:=by
  rintro(p|b) t ht
  ·rw[eZ,bP,m.uE i H p t ht,m.mA,m.aj.dc p t ht]
  ·let k:Fin (av m.X i H).card:=⟨t,ht⟩
   change(_,_)=m.bP i H (.inr b)
   have he:=m.hN i H aH k
   have hf:=m.gy i H aH k
   dsimp only[k]at he hf
   cases b
   ·rw[hf,bP]
    exact Prod.ext rfl (m.sw _)
   ·rw[he,bP]
    exact Prod.ext (m.hH i H _) (m.lR _)
 gX:=by
  rintro(p|b) t ht
  ·rw[P.o6,eZ,eZ,m.mA]
   have h:=congrArg aV (m.mA i H p t)
   exact(congrArg (bl.aX P).aI h).trans (P.tJ p t ht)
  ·let k:Fin (av m.X i H).card:=⟨t,ht⟩
   have he:=m.hN i H aH k
   have hf:=m.gy i H aH k
   dsimp only[k]at he hf
   rw[P.o7]
   cases b
   ·rw[hf,Bool.not_false,he]
    simp only[aV,Bool.not_not]
    rfl
   ·rw[he,Bool.not_true,hf]
    rfl
 b7:=m.o4 i H P aH
@[simp] lemma tK (j : Fin m.aR) (k : Fin (m.X.k j)) :
  (P.a5 i H aH).face ⟨.inl j,k⟩= .inl ⟨j,k⟩:=rfl
@[simp] lemma hO (k : Fin (av m.X i H).card) :
  (P.a5 i H aH).face ⟨.inr (),k⟩= .inr (m.bY i H k):=rfl
@[simp] lemma kL (k : Fin (av m.X i H).card) :
  (P.a5 i H aH).bh (.inr true) k.val=
    (.inl (m.bY i H k).val,m.fG (m.bY i H k).val):=
 m.hN i H aH k
@[simp] lemma kk (k : Fin (av m.X i H).card) :
  (P.a5 i H aH).bh (.inr false) k.val=
    (.inr (m.bY i H k),!m.fG (m.bY i H k).val):=
 m.gy i H aH k
end al
end aa.ak
namespace aa.ak.al.k5
open Set Topology ab.Topology
open cC.ah.aN cC.ah.aL
open scoped unitInterval
open ab.Topology.aY.SI
variable{m:ak.{u}}{P:al m}{i:Fin m.bt}{H:Finset (Fin m.af)}{aH:0<(av m.X i H).card}(S:(P.a5 i H aH).c4.{u})
lemma left(e:↥(av m.X i H))(t:I):
  S.A.aj.an (.inr e) (b6.e3 (t,0))=
   (S.A.ax ((P.a5 i H aH).a6 S.G (.inr e,m.fG e.val) t)).val:=by
 obtain⟨k,rfl⟩:=(m.bY i H).surjective e
 let s:I:=⟨(1-(t:ℝ))/2,by constructor<;>linarith[t.2.1,t.2.2]⟩
 have hs:2*(s:ℝ)=1-(t:ℝ):=by dsimp[s];ring
 have h:=S.a3 (.inr ()) k (.inr false) [.inr true] [] rfl (unitInterval.symm t) s
  (by change(s:ℝ)*((2:ℕ):ℝ)=((0:ℕ):ℝ)+(1-(t:ℝ));push_cast;linarith)
 rw[P.hO,P.kk]at h
 rw[b6.left t s hs,h]
 simp only[cb.a6]
 cases m.fG (m.bY i H k).val<;>simp
lemma right(e:↥(av m.X i H))(t:I):
  S.A.aj.an (.inr e) (b6.e3 (t,1))=
   (S.A.ax ((P.a5 i H aH).a6 S.G (.inl e.val,m.fG e.val) t)).val:=by
 obtain⟨k,rfl⟩:=(m.bY i H).surjective e
 let s:I:=⟨(1+(t:ℝ))/2,by constructor<;>linarith[t.2.1,t.2.2]⟩
 have hs:2*(s:ℝ)=1+(t:ℝ):=by dsimp[s];ring
 have h:=S.a3 (.inr ()) k (.inr true) [] [.inr false] rfl t s
  (by change(s:ℝ)*((2:ℕ):ℝ)=((1:ℕ):ℝ)+(t:ℝ);push_cast;linarith)
 rw[P.hO,P.kL]at h
 rw[b6.right t s hs,h]
lemma k3(e:↥(av m.X i H))(z:aO 2)(hz: ‖z.val‖ =1):
  ∃a:m.g9 i H,m.dj i H a=e.val∧
   S.A.aj.an (.inr e) z=
    (S.A.ax ((P.a5 i H aH).a6 S.G (a,m.fG e.val) (b6.dH z))).val:=by
 let y:bu.S:=⟨z.val,by rw[Metric.mem_sphere,dist_zero_right];exact hz⟩
 obtain⟨s,r,eq,gn⟩:=eB y
 have he:z=aK.aB s r:=Subtype.ext eq
 subst z
 by_cases hr:r=0
 ·subst r
  rcases le_total (2*(s:ℝ)) 1 with h|h
  ·let t:I:=⟨1-2*(s:ℝ),by constructor<;>linarith[s.2.1]⟩
   exact⟨.inr e,rfl,by rw[←b6.left t s (by dsimp[t];ring),b6.eN,left]⟩
  ·let t:I:=⟨2*(s:ℝ)-1,by constructor<;>linarith[s.2.2]⟩
   exact⟨.inl e.val,rfl,by rw[←b6.right t s (by dsimp[t];ring),b6.eN,right]⟩
 ·have hs:s=0∨s=1∨r=1:=by tauto
  refine⟨.inr e,rfl,?_⟩
  rw[S.bV _ _ _ hs,b6.oq s r hs,←b6.left 1 0 (by norm_num),left]
lemma jK(j:Σ j:Fin m.aR,Fin (m.X.k j))(z:aO 2)(hz: ‖z.val‖ =1):
  ∃a:m.g9 i H×Bool,∃t:I,
   S.A.aj.an (.inl j) z=(S.A.ax ((P.a5 i H aH).a6 S.G a t)).val∧
   m.bC (P.face j) z=m.a6 P.a2.edge (m.dj i H a.1,a.2) t:=by
 let y:bu.S:=⟨z.val,by rw[Metric.mem_sphere,dist_zero_right];exact hz⟩
 obtain⟨s,r,eq,gn⟩:=eB y
 have he:z=aK.aB s r:=Subtype.ext eq
 rw[he]
 suffices vA:∀s:I,∃a:m.g9 i H×Bool,∃t:I,
   S.A.aj.an (.inl j) (aK.aB s 0)=(S.A.ax ((P.a5 i H aH).a6 S.G a t)).val∧
   m.bC (P.face j) (aK.aB s 0)=m.a6 P.a2.edge (m.dj i H a.1,a.2) t by
  by_cases hr:r=0
  ·subst r;exact vA s
  ·have h:s=0∨s=1∨r=1:=by tauto
   rw[S.bV _ s r h,P.bV j s r h]
   exact vA 0
 intro u
 obtain⟨p,x,y,t,w,time⟩:=bl.nY P j.1 u
 refine⟨m.jl i H p j.2.val,t,?_,by rw[m.mA];exact P.a3 j.1 j.2 p x y w t u time⟩
 apply S.a3 (.inl j.1) j.2 (.inl p) (x.map Sum.inl) (y.map Sum.inl) _ t u
 ·change(u:ℝ)*(((P.b3.af j.1).map (Sum.inl (β:=Bool))).length:ℝ)=_
  simpa only[List.length_map]using time
 ·change(P.b3.af j.1).map _=_
  rw[w,List.map_append,List.map_cons]
end aa.ak.al.k5
namespace aa.ak.al.k5
open Set Topology ab.Topology
open cC.ah.aN cC.ah.aL
open scoped unitInterval
open ab.Topology.aY.SI
variable{m:ak.{u}}{P:al m}{i:Fin m.bt}{H:Finset (Fin m.af)}{aH:0<(av m.X i H).card}(S:(P.a5 i H aH).c4.{u})
lemma source(q:C(S.G.aU,aC.aX m.a2.ag))
  (qe:∀a t,q ((P.a5 i H aH).a6 S.G a t)=
    cv P (m.dj i H a.1,a.2) t):
  ∃p:C(S.A.aZ.ag,m.a2.ag),
   (∀a t,p (S.A.ax ((P.a5 i H aH).a6 S.G a t)).val=
     m.a6 P.a2.edge (m.dj i H a.1,a.2) t)∧
   (∀j z,p (S.A.aj.an (.inl j) z)=m.bC (P.face j) z)∧
   (∀e z,p (S.A.aj.an (.inr e) z)=
     m.a6 P.a2.edge (e.val,m.fG e.val) (b6.dH z))∧
   ∀x,p (S.A.ax x).val=(q x).val:=by
 let l:C(S.A.aj.aF,m.a2.ag):=
  (cq (aC.aX m.a2.ag)).comp (q.comp ⟨_,S.A.ax.symm.continuous⟩)
 let d:((Σ j:Fin m.aR,Fin (m.X.k j))⊕↥(av m.X i H))→C(aO 2,m.a2.ag):=
  Sum.elim (fun j=>⟨_,mX m.a2 (P.face j)⟩)
   (fun e=>(m.a6 P.a2.edge (e.val,m.fG e.val)).comp b6.dH)
 have hl (x:S.A.aj.aF) a t
   (eq:x.val=(S.A.ax ((P.a5 i H aH).a6 S.G a t)).val):
   l x=m.a6 P.a2.edge (m.dj i H a.1,a.2) t:=by
  change(q (S.A.ax.symm x)).val=_
  rw[show x=_ from Subtype.ext eq,S.A.ax.symm_apply_apply,qe,eu]
 have jJ (j) (z:aO 2) (hz: ‖z.val‖ =1):
   d j z=l ⟨S.A.aj.an j z,S.A.aj.boundary j z hz⟩:=by
  cases j with
  | inl j=>
   obtain⟨a,t,hx,he⟩:=jK S j z hz
   exact he.trans (hl _ a t hx).symm
  | inr e=>
   obtain⟨a,ha,hx⟩:=k3 S e z hz
   rw[hl _ (a,m.fG e.val) (b6.dH z) hx]
   simp only[ha]
   rfl
 obtain⟨p,fD,ck⟩:=dB.dT S.A.aj l d jJ
 refine⟨p,fun a t=>(fD _).trans (hl _ a t rfl),fun j=>ck (.inl j),
  fun e=>ck (.inr e),?_⟩
 intro x
 refine(fD (S.A.ax x)).trans ?_
 change(q (S.A.ax.symm (S.A.ax x))).val=_
 rw[S.A.ax.symm_apply_apply]
end aa.ak.al.k5
namespace aa
open Set Topology ab.Topology
open scoped unitInterval
namespace aE
lemma my{V E F:Type}[Finite V][Finite E][Finite F]{v:E×Bool→V}
  (G:aE.{u} V E v)(cf:F→E)
  (D:aE.{u} V (E⊕F) (fun a=>v (Sum.elim id cf a.1,a.2))):
  ∃(q:C(D.aU,G.aU)) (s:C(G.aU,D.aU)),
   (∀y,q (s y)=y)∧
   (∀e t,q (D.aS e t)=G.aS (Sum.elim id cf e) t)∧
   (∀e t,s (G.aS e t)=D.aS (.inl e) t)∧
   (∀x,(∃y,s y=x)∨∃e t,D.aS (.inr e) t=x)∧
   (∀e t,t≠0→t≠1→∀y,D.aS (.inr e) t≠s y):=by
 obtain⟨q,qp,qe⟩:=D.dT G.point (fun a=>G.aS (Sum.elim id cf a))
  (fun _=>G.zero _) (fun _=>G.one _)
 obtain⟨s,sp,se⟩:=G.dT D.point (fun e=>D.aS (.inl e))
  (fun _=>D.zero _) (fun _=>D.one _)
 refine⟨q,s,?_,qe,se,?_,?_⟩
 ·intro y
  rcases G.bk y with⟨i,rfl⟩|⟨e,t,rfl⟩
  ·rw[sp,qp]
  ·rw[se,qe]
   rfl
 ·intro x
  rcases D.bk x with⟨i,rfl⟩|⟨e|f,t,rfl⟩
  ·exact .inl ⟨_,sp i⟩
  ·exact .inl ⟨_,se e t⟩
  ·exact .inr ⟨f,t,rfl⟩
 ·intro e t h0 h1 y he
  rcases G.bk y with⟨i,rfl⟩|⟨f,u,rfl⟩
  ·rw[sp]at he
   exact(D.dA _ t i he).elim h0 h1
  ·rw[se]at he
   cases (D.jP _ _ t u h0 h1 he).1
end aE
namespace ak.al
open ab.Topology.aY.SI
variable{m:ak.{u}}(P:al m)(i:Fin m.bt)(H:Finset (Fin m.af))(aH:0<(av m.X i H).card)(S:(P.a5 i H aH).c4.{u})
lemma tL:
  ∃(q:C(S.G.aU,aC.aX m.a2.ag))
   (s:C(aC.aX m.a2.ag,S.G.aU)),
   (∀y,q (s y)=y)∧
   (∀a t,q ((P.a5 i H aH).a6 S.G a t)=
      cv P (m.dj i H a.1,a.2) t)∧
   (∀e t,s (aC.aS (X:=m.a2.ag) (P.a2.edge e) t)=S.G.aS (.inl e) t)∧
   (∀x,(∃y,s y=x)∨∃e t,S.G.aS (.inr e) t=x)∧
   (∀e t,t≠0→t≠1→∀y,S.G.aS (.inr e) t≠s y):=by
 let G:=(bl.aX P).t4 m.sf
 obtain⟨q,s,qs,qe,se,yg,dA⟩:=
  G.my (fun e:↥(av m.X i H)=>e.val) S.G
 exact⟨q,s,qs,fun a t=>qe a.1 (if a.2 then t else unitInterval.symm t),se,yg,dA⟩
end ak.al
end aa
namespace aa.ak.al.k5
open Set Topology ab.Topology
open cC.ah.aN cC.ah.aL
open scoped unitInterval
open ab.Topology.aY.SI
variable{m:ak.{u}}{P:al m}{i:Fin m.bt}{H:Finset (Fin m.af)}{aH:0<(av m.X i H).card}(S:(P.a5 i H aH).c4.{u})
private lemma sx(x:S.G.aU):
  ∃a t,(P.a5 i H aH).a6 S.G a t=x:=by
 rcases S.G.bk x with⟨j,rfl⟩|⟨e,t,rfl⟩
 ·obtain⟨e,_⟩:=Finset.card_pos.mp aH
  obtain⟨a,rfl⟩:=(bl.aX P).b7 m.sf m.sc e j
  exact⟨(.inl a.1,a.2),0,(P.a5 i H aH).kz S.G _⟩
 ·exact⟨(e,true),t,rfl⟩
private lemma pK(e:↥(av m.X i H)):
  m.X.ai (m.X.aD (e.val,m.fG e.val))=m.X.ai i:=by
 have h:=m.k4 i H (.inl e.val)
 rw[m.hH i H e]at h
 exact(m.c3 (e.val,m.fG e.val)).symm.trans h.symm
lemma target(p:C(S.A.aZ.ag,m.a2.ag))
  (fD:∀a t,p (S.A.ax ((P.a5 i H aH).a6 S.G a t)).val=
    m.a6 P.a2.edge (m.dj i H a.1,a.2) t)
  (ck:∀j z,p (S.A.aj.an (.inl j) z)=m.bC (P.face j) z)
  (xt:∀e z,p (S.A.aj.an (.inr e) z)=
    m.a6 P.a2.edge (e.val,m.fG e.val) (b6.dH z)):
  ∃r:C(S.B.aZ.ag,m.b3.ag),m.f.comp p=r.comp S.f:=by
 obtain⟨h,_,hl⟩:=S.B.b.dT P.b3.bJ.pt
  (fun cf=>P.b3.bJ.b.edge (cf.getD (m.X.ai i)))
 let l:=(cq P.b3.aj.aF).comp h
 let W:=P.a5 i H aH
 have fB (x:S.A.aj.aF):
   ∃y:S.B.aj.aF,S.f x.val=y.val∧m.f (p x.val)=l y:=by
  obtain⟨g,rfl⟩:=S.A.ax.surjective x
  obtain⟨a,t,rfl⟩:=sx S g
  refine⟨_,S.edge a t,?_⟩
  rw[fD,P.a2.bA,P.bQ]
  unfold l
  rw[ContinuousMap.comp_apply,hl]
  have cf:(W.aD a).1.getD (m.X.ai i)=
    m.X.ai (m.X.aD (m.dj i H a.1,a.2)):=
   (m.k4 i H a.1).trans (m.c3 (m.dj i H a.1,a.2))
  rw[cf]
  rfl
 let k3:=(cq P.b3.aj.aF).comp
  ((P.b3.bJ.b.edge (m.X.ai i)).toContinuousMap.comp b6.dH)
 let d:Fin m.aR⊕Unit→C(aO 2,m.b3.ag):=
  Sum.elim P.b3.aj.an (fun _=>k3)
 have vB (j:Σ j,Fin (W.k j)) (z:aO 2):
   m.f (p (S.A.aj.an (W.face j) z))=d j.1 z:=by
  rcases j with⟨j|⟨⟩,k⟩
  ·change m.f (p (S.A.aj.an (.inl ⟨j,k⟩) z))=P.b3.aj.an j z
   rw[ck,P.lu]
  ·change m.f (p (S.A.aj.an (.inr (m.bY i H k)) z))=k3 z
   rw[xt,P.a2.bA,P.bQ,pK,m.lR,if_pos rfl]
   rfl
 have jJ (j:Fin m.aR⊕Unit) (z:aO 2) (hz: ‖z.val‖ =1):
   d j z=l ⟨S.B.aj.an j z,S.B.aj.boundary j z hz⟩:=by
  let a:Σ j,Fin (W.k j):=⟨j,⟨0,W.cj j⟩⟩
  obtain⟨y,hg,hy⟩:=fB ⟨S.A.aj.an (W.face a) z,S.A.aj.boundary _ _ hz⟩
  have he:y=⟨S.B.aj.an j z,S.B.aj.boundary j z hz⟩:=
   Subtype.ext (hg.symm.trans (S.ck a z))
  exact(vB a z).symm.trans (hy.trans (congrArg l he))
 obtain⟨r,ax,an⟩:=dB.dT S.B.aj l d jJ
 refine⟨r,ContinuousMap.ext ?_⟩
 intro x
 obtain⟨y|⟨j,z⟩,rfl⟩:=S.A.aj.aQ.surjective x
 ·obtain⟨b,hb,hy⟩:=fB y
  change m.f (p y.val)=r (S.f y.val)
  rw[hb,ax,hy]
 ·obtain⟨a,rfl⟩:=W.face.surjective j
  change m.f (p (S.A.aj.an (W.face a) z))=r (S.f (S.A.aj.an (W.face a) z))
  rw[vB,S.ck,an]
end aa.ak.al.k5
namespace aa
open Set Metric Topology ab.Topology
open cC.ah.aN cC.ah.aL
open ab.e5 (bo aG)
open scoped unitInterval
variable{X Y J:Type*}[TopologicalSpace X][TopologicalSpace Y]{n:ℕ}
namespace dB
lemma o8(a:ay X J n)(f:C(X,Y))(h:C(I×a.aF,Y))
  (au:∀x:a.aF,h (0,x)=f x.val):
  ∃G:C(I×X,Y),(∀x,G (0,x)=f x)∧∀t (x:a.aF),G (t,x.val)=h (t,x):=by
 let l:=(h.comp ContinuousMap.prodSwap).curry
 let w (j:J):=l.comp (attach a j)
 have hz (j:J) (z:bo n):
   w j z 0=(f.comp (a.an j)) (aG n z):=
  au (attach a j z)
 choose d d0 dw using fun j=>ab.cX.pL (f.comp (a.an j)) (w j) (hz j)
 have jJ (j:J) (z:aO n) (he: ‖z.val‖ =1):
   d j z=l ⟨a.an j z,a.boundary j z he⟩:=
  dw j ⟨z.val,by rw[mem_sphere,dist_zero_right];exact he⟩
 obtain⟨g,hl,hd⟩:=dT a l d jJ
 refine⟨g.uncurry.comp ContinuousMap.prodSwap,?_,fun t x=>DFunLike.congr_fun (hl x) t⟩
 intro x
 obtain⟨y|⟨j,z⟩,rfl⟩:=a.aQ.surjective x
 ·exact(DFunLike.congr_fun (hl y) 0).trans (au y)
 ·exact(DFunLike.congr_fun (hd j z) 0).trans (d0 j z)
lemma nx(a:ay X J n)(b:ay Y J n)
  (p:C(X,Y))(e:C(a.aF,b.aF))(fD:∀x:a.aF,p x.val=(e x).val)
  (ck:∀j z,p (a.an j z)=b.an j z){x y:X}(c9:p x=p y):
  x=y∨x∈a.aF∧y∈a.aF:=by
 have sL (u:X) (hu:u∉a.aF):
   ∃(j:J) (z:aO n), ‖z.val‖ <1∧a.an j z=u:=by
  obtain⟨v|⟨j,z⟩,rfl⟩:=a.aQ.surjective u
  ·exact(hu v.property).elim
  ·exact⟨j,z,lt_of_le_of_ne (ay.bj z)
    (fun h=>hu (a.boundary j z h)),rfl⟩
 have gL (u:X):p u∈b.aF↔u∈a.aF:=by
  constructor
  ·intro h
   by_contra hu
   obtain⟨j,z,hz,rfl⟩:=sL u hu
   rw[ck]at h
   exact b.bK j z hz h
  ·intro h
   exact(fD ⟨u,h⟩).symm▸(e ⟨u,h⟩).property
 have sA:x∈a.aF↔y∈a.aF:=by rw[←gL,←gL,c9]
 by_cases hx:x∈a.aF
 ·exact .inr ⟨hx,sA.mp hx⟩
 have hy:y∉a.aF:=mt sA.mpr hx
 obtain⟨j,z,hz,rfl⟩:=sL x hx
 obtain⟨k,w,hw,rfl⟩:=sL y hy
 rw[ck,ck]at c9
 obtain⟨rfl,rfl⟩:=b.bx j k z w hz hw c9
 exact .inl rfl
end dB
lemma nT[CompactSpace X][T2Space Y]
  (a:ay X J n)(b:ay Y J n)(p:C(X,Y))
  (b7:Function.Surjective p)(e:C(a.aF,b.aF))
  (fD:∀x:a.aF,p x.val=(e x).val)
  (ck:∀j z,p (a.an j z)=b.an j z)
  (H:C(I×a.aF,a.aF))(au:∀x,H (0,x)=x)
  (zW:∀t x,e (H (t,x))=e x)
  (xu:∀x y,e x=e y→H (1,x)=H (1,y)):
  ∃E:ContinuousMap.HomotopyEquiv X Y,E.toFun=p:=by
 obtain⟨G,wC,aF⟩:=dB.o8 a (ContinuousMap.id X)
  ((cq a.aF).comp H) (fun x=>congrArg Subtype.val (au x))
 have gn (t:I) (x:a.aF):G (t,x.val)=(H (t,x)).val:=aF t x
 have kV (t:I) (x:a.aF):p (G (t,x.val))=p x.val:=by
  rw[gn,fD,zW,fD]
 apply ab.n5.tS p b7 G wC
 ·intro x y he
  rcases dB.nx a b p e fD ck he with rfl|⟨hx,hy⟩
  ·rfl
  have eq:e ⟨x,hx⟩=e ⟨y,hy⟩:=
   Subtype.ext ((fD ⟨x,hx⟩).symm.trans (he.trans (fD ⟨y,hy⟩)))
  exact(gn 1 ⟨x,hx⟩).trans ((congrArg Subtype.val (xu _ _ eq)).trans
   (gn 1 ⟨y,hy⟩).symm)
 ·intro t x y he
  rcases dB.nx a b p e fD ck he with rfl|⟨hx,hy⟩
  ·rfl
  exact(kV t ⟨x,hx⟩).trans (he.trans (kV t ⟨y,hy⟩).symm)
end aa
namespace aa.ak.al.k5
open Set Topology ab.Topology
open cC.ah.aN cC.ah.aL
open scoped unitInterval
open ab.Topology.aY.SI
private def iz(b:Bool)(t:I):I:=if b then t else σ t
private lemma jm(b:Bool)(t:I):iz b (iz b t)=t:=by
 cases b<;>simp[iz]
private lemma k6(b:Bool)(t:I)(h0:t≠0)(h1:t≠1):
  iz b t≠0∧iz b t≠1:=by
 cases b<;>simp[iz,h0,h1]
variable{m:ak.{u}}{P:al m}{i:Fin m.bt}{H:Finset (Fin m.af)}{aH:0<(av m.X i H).card}(S:(P.a5 i H aH).c4.{u})
lemma ng(p:C(S.A.aZ.ag,m.a2.ag))
  (fD:∀a t,p (S.A.ax ((P.a5 i H aH).a6 S.G a t)).val=
    m.a6 P.a2.edge (m.dj i H a.1,a.2) t)
  (ck:∀j z,p (S.A.aj.an (.inl j) z)=m.bC (P.face j) z)
  (xt:∀e z,p (S.A.aj.an (.inr e) z)=
    m.a6 P.a2.edge (e.val,m.fG e.val) (b6.dH z))
  (q:C(S.G.aU,aC.aX m.a2.ag))
  (s:C(aC.aX m.a2.ag,S.G.aU))
  (xc:∀y,q (s y)=y)
  (qe:∀a t,q ((P.a5 i H aH).a6 S.G a t)=
    cv P (m.dj i H a.1,a.2) t)
  (se:∀e t,s (aC.aS (X:=m.a2.ag) (P.a2.edge e) t)=S.G.aS (.inl e) t)
  (bk:∀x,(∃y,s y=x)∨∃e t,S.G.aS (.inr e) t=x)
  (dA:∀e t,t≠0→t≠1→∀y,S.G.aS (.inr e) t≠s y)
  (fB:∀x,p (S.A.ax x).val=(q x).val):
  ∃E:ContinuousMap.HomotopyEquiv S.A.aZ.ag m.a2.ag,E.toFun=p:=by
 let:CWComplex.Finite S.A.aZ.ag:=S.A.finite
 let:CWComplex.Finite m.a2.ag:=m.sf
 let:CompactSpace S.A.aZ.ag:=
  isCompact_iff_compactSpace.mp (ab.cX.ct _)
 let:CompactSpace m.a2.ag:=
  isCompact_iff_compactSpace.mp (ab.cX.ct _)
 let a:=br S.A.aj
 let ax:=bc (X:=m.a2.ag) 2 m.a2.pj
 let:CompactSpace ax.aF:=isCompact_iff_compactSpace.mp ax.c0.isCompact
 let:CompactSpace (aC.aX m.a2.ag):=‹CompactSpace ax.aF›
 let b:=d4.k1 ax P.face
 have gL (x:a.aF):p x.val∈aC.aX m.a2.ag:=by
  rcases (br.f3 S.A.aj _).mp x.property with h|⟨e,z,he⟩
  ·obtain⟨y,hy⟩:=S.A.ax.surjective ⟨x.val,h⟩
   have hh:(S.A.ax y).val=x.val:=congrArg Subtype.val hy
   rw[←hh,fB]
   exact(q y).property
  ·rw[←he,xt,←eu]
   exact Subtype.property _
 let dr:C(a.aF,aC.aX m.a2.ag):=
  ⟨fun x=>⟨p x.val,gL x⟩,(p.continuous.comp continuous_subtype_val).subtype_mk _⟩
 let cq:C(aC.aX m.a2.ag,a.aF):=
  ⟨fun y=>⟨(S.A.ax (s y)).val,(br.f3 S.A.aj _).mpr
    (.inl (S.A.ax (s y)).property)⟩,
    (continuous_subtype_val.comp (S.A.ax.continuous.comp s.continuous)).subtype_mk _⟩
 have o9 (y):dr (cq y)=y:=
  Subtype.ext ((fB (s y)).trans (congrArg Subtype.val (xc y)))
 have b7:Function.Surjective p:=by
  intro x
  obtain⟨y|⟨j,z⟩,rfl⟩:=b.aQ.surjective x
  ·exact⟨(cq y).val,congrArg Subtype.val (o9 y)⟩
  ·exact⟨_,ck j z⟩
 have sM (e:↥(av m.X i H)) (t:I):
   (bs S.A.aj e t 0).val=
     (S.A.ax (S.G.aS (.inr e) (iz (m.fG e.val) t))).val:=left S e t
 suffices yS:∃K:C(I×a.aF,a.aF),(∀x,K (0,x)=x)∧
   (∀t x,dr (K (t,x))=dr x)∧
   ∀x y,dr x=dr y→K (1,x)=K (1,y) by
  obtain⟨K,h0,hp,h1⟩:=yS
  exact nT a b p b7 dr (fun _=>rfl) ck K h0 hp h1
 refine ow S.A.aj dr cq o9 (fun y=>(S.A.ax (s y)).property)
  ?_ ?_ ?_ (fun j=>S.bV (.inr j)) ?_ ?_
 ·intro x
  obtain⟨u,rfl⟩:=S.A.ax.surjective x
  rcases bk u with⟨y,rfl⟩|⟨e,t,rfl⟩
  ·exact .inl ⟨y,rfl⟩
  ·refine .inr ⟨e,iz (m.fG e.val) t,?_⟩
   exact(sM e _).trans (congrArg (fun r=>(S.A.ax (S.G.aS (.inr e) r)).val)
    (jm _ _))
 ·intro e t r
  apply Subtype.ext
  change p (S.A.aj.an (.inr e) (b6.e3 (t,r)))=
   p (S.A.aj.an (.inr e) (b6.e3 (t,1)))
  rw[xt,b6.eN,right,fD]
  rfl
 ·intro e t
  have yM:dr (bs S.A.aj e t 1)=
    q ((P.a5 i H aH).a6 S.G (.inl e.val,m.fG e.val) t):=by
   apply Subtype.ext
   change p (S.A.aj.an (.inr e) (b6.e3 (t,1)))=_
   rw[right,fB]
  rw[yM,qe]
  apply Subtype.ext
  change(S.A.ax (s (aC.aS (X:=m.a2.ag) (P.a2.edge e.val)
   (iz (m.fG e.val) t)))).val=S.A.aj.an (.inr e) (b6.e3 (t,1))
  rw[se,right]
  rfl
 ·intro e t h0 h1 y he
  obtain⟨yT,yU⟩:=k6 (m.fG e.val) t h0 h1
  exact dA e _ yT yU y (S.A.ax.injective (Subtype.ext
   ((sM e t).symm.trans (congrArg Subtype.val he))))
 ·intro e f t v h0 h1 he
  obtain⟨yT,yU⟩:=k6 (m.fG e.val) t h0 h1
  have eq:=congrArg Subtype.val he
  rw[sM,sM]at eq
  obtain⟨h,ht⟩:=S.G.jP (.inr e) (.inr f) _ _ yT yU
   (S.A.ax.injective (Subtype.ext eq))
  obtain rfl:=Sum.inr.inj h
  exact⟨rfl,(jm _ _).symm.trans
   ((congrArg (iz (m.fG e.val)) ht).trans (jm _ _))⟩
end aa.ak.al.k5
namespace aa.ak.al
open Finset
variable{m:ak.{u}}(P:al m)(i:Fin m.bt)(H:Finset (Fin m.af))(aH:0<(av m.X i H).card)(C:(P.a5 i H aH).ke)(S:(P.a5 i H aH).c4.{u})(sc:ConnectedSpace S.A.aZ.ag)(e:m.g9 i H)
def uG{A B:Type}(p:A⊕B→Prop):
  {x//p x}≃({x//p (.inl x)}⊕{y//p (.inr y)}) where
 toFun
  | ⟨.inl x,h⟩=> .inl ⟨x,h⟩
  | ⟨.inr y,h⟩=> .inr ⟨y,h⟩
 invFun
  | .inl ⟨x,h⟩=>⟨.inl x,h⟩
  | .inr ⟨y,h⟩=>⟨.inr y,h⟩
 left_inv:=by rintro⟨x|y,h⟩<;>rfl
 right_inv:=by rintro(x|y)<;>rfl
def fY(a:Option (Fin m.aA))(T:Finset (Fin m.af))(q:ℕ)
  (jK:∀p,m.rename i H p=a↔p∈T)
  (mx:Fintype.card {b:Bool//(m.bP i H (.inr b)).1=a}=
    if 0<q then 1 else 0)
  (q2:∀b:Bool,(m.bP i H (.inr b)).1=a→
    (av m.X i H).card=q):
  bX m (C.dD S sc e) (C.ai.symm a) T q:=by
 let n:=C.dD S sc e
 let wh:=fun p=>(m.bP i H p).1=a
 have gL (p:Fin C.r):p∈n.X.eR (C.ai.symm a)↔wh (C.cj p):=by
  refine(n.W.bS _ p).trans ?_
  change(C.gj (C.gj.symm (C.ai.symm (m.bP i H (C.cj p)).1,
   (m.bP i H (C.cj p)).2))).1=C.ai.symm a↔_
  rw[C.gj.apply_symm_apply,C.ai.symm.apply_eq_iff_eq]
 let f:↥(n.X.eR (C.ai.symm a))≃{x//wh x}:=
  Equiv.subtypeEquiv C.cj gL
 let g:{p//wh (.inl p)}≃↥T:=Equiv.subtypeEquivRight jK
 let h:{b//wh (.inr b)}≃Fin (if 0<q then 1 else 0):=
  Fintype.equivFinOfCardEq mx
 let k:=(uG wh).trans (Equiv.sumCongr g h)
 refine⟨f.trans k,?_⟩
 intro p
 change m.o5 i H (C.face (C.face.symm (m.ea (C.cj p.val))))=
  Sum.elim (fun x:T=>m.X.k (m.X.aw x.val)) (fun _=>q) (k (f p))
 rw[C.face.apply_symm_apply]
 change m.o5 i H (m.ea (f p).val)=_
 rcases f p with⟨x|b,hb⟩
 ·rfl
 ·exact q2 b hb
def sB:c6 m (C.dD S sc e) i H:=by
 refine⟨C.ai.symm,?_,?_,?_⟩
 ·intro a ha
  apply P.fY i H aH C S sc e
  ·intro p
   simp only[rename,mem_sdiff,m.W.bS]
   split
   ·rename_i h
    simp[h.1,Ne.symm ha]
   ·simp
  ·rw[Fintype.card_subtype,card_filter,Fintype.sum_bool]
   simp[bP,Ne.symm ha]
  ·intro b
   cases b<;>simp[bP,Ne.symm ha]
 ·apply P.fY i H aH C S sc e
  ·intro p
   simp only[rename,mem_inter,mem_sdiff,m.W.bS]
   split<;>simp only[Option.some.injEq,reduceCtorEq]<;>tauto
  ·rw[Fintype.card_subtype,card_filter,Fintype.sum_bool]
   simp[bP,aH]
  ·exact fun _ _=>rfl
 ·apply P.fY i H aH C S sc e
  ·intro p
   unfold rename
   split<;>simp_all
  ·rw[Fintype.card_subtype,card_filter,Fintype.sum_bool]
   simp[bP,aH]
  ·exact fun _ _=>rfl
end aa.ak.al
namespace aa.ak.al
variable{m:ak.{u}}(P:al m)(i:Fin m.bt)(H:Finset (Fin m.af))(aH:0<(av m.X i H).card)
private lemma uH(l:List (Fin m.af)):
  FreeGroup.map (fun x:Option (Fin m.aA)=>x.getD (m.X.ai i))
   ((((l.map Sum.inl).map (m.bP i H)).map cb.ai).prod)=
   bH m.X (l.map m.W.au):=by
 have he (p:Fin m.af):
   FreeGroup.map (fun x:Option (Fin m.aA)=>x.getD (m.X.ai i))
    (cb.ai (m.bP i H (.inl p)))=aa.bQ m.X (m.W.au p):=by
  rw[bP]
  simp only[cb.ai,aa.bQ]
  split<;>simp only[map_inv,FreeGroup.map.of,m.rX]
 induction l with
 | nil=>simp[bH]
 | cons p l ih=>
  simp only[List.map_cons,bH,List.prod_cons,map_mul]at ih⊢
  rw[he,ih]
lemma q3:bd.{u} (P.a5 i H aH).eg:=by
 let W:=P.a5 i H aH
 let e:Option (Fin m.aA)≃Fin m.aA⊕Unit:=Equiv.optionEquivSumPUnit _
 let s (j:Fin m.aR):=FreeGroup.map e (W.eg (.inl j))
 have dr:Sum.elim id (fun _:Unit=>m.X.ai i)∘e=
   fun x=>x.getD (m.X.ai i):=by
  funext x
  cases x<;>rfl
 have h:=P.b3.cU.my (m.X.ai i) s (fun j=>by
  unfold s
  rw[FreeGroup.map.comp,dr]
  exact uH i H (P.b3.af j))
 apply h.oO (Equiv.refl _) e
 rintro(j|⟨⟩)
 ·rfl
 ·change FreeGroup.map e
   (FreeGroup.of (some (m.X.ai i))*((FreeGroup.of none)⁻¹*1))=ey.k3 _
  rw[mul_one,map_mul,map_inv,FreeGroup.map.of,FreeGroup.map.of]
  rfl
end aa.ak.al
namespace aa.ak.al
open Set Topology ab.Topology
open cC.ah.aN cC.ah.aL
open scoped unitInterval
open ab.Topology.aY.SI
variable{m:ak.{u}}(P:al m)
lemma hQ{X U:Type*}[TopologicalSpace X][TopologicalSpace U]
  (E:ContinuousMap.HomotopyEquiv U X)(hc:ConnectedSpace X):ConnectedSpace U:=by
 let:ConnectedSpace X:=hc
 have vC (x:U):connectedComponent x=connectedComponent (E.invFun (E.toFun x)):=by
  let H:=E.left_inv.some.evalAt x
  exact connectedComponent_eq ((isPreconnected_range H.continuous).subset_connectedComponent
   ⟨1,H.target⟩ ⟨0,H.source⟩)
 have:PreconnectedSpace U:=by
  rw[preconnectedSpace_iff_connectedComponent]
  intro x
  apply Set.eq_univ_of_forall
  intro y
  have h:E.invFun (E.toFun y)∈connectedComponent (E.invFun (E.toFun x)):=
   (isPreconnected_range E.invFun.continuous).subset_connectedComponent
     ⟨E.toFun x,rfl⟩ ⟨E.toFun y,rfl⟩
  rw[vC x,connectedComponent_eq h,←vC y]
  exact mem_connectedComponent
 exact⟨hc.toNonempty.map E.invFun⟩
include P in
lemma sC (i:Fin m.bt)(H:Finset (Fin m.af))
  (aH:0<(av m.X i H).card):
  ∃n:ak.{u},lG n∧Nonempty (c6 m n i H)∧iO m n:=by
 obtain⟨a,_⟩:=Finset.card_pos.mp aH
 have:Nonempty (Fin m.aJ):=⟨m.X.aI (a,true)⟩
 let W:=P.a5 i H aH
 obtain⟨S⟩:=cb.aU.{u} W
 obtain⟨q,s,xc,qe,se,yg,dA⟩:=P.tL i H aH S
 obtain⟨p,fD,ck,xt,fB⟩:=k5.source S q qe
 obtain⟨E,eq⟩:=k5.ng S p fD ck xt q s xc qe se yg dA fB
 obtain⟨r,qI⟩:=k5.target S p fD ck xt
 have sc:=hQ E m.sc
 obtain⟨C⟩:=W.oX
 let edge:m.g9 i H:= .inl a
 exact⟨C.dD S sc edge,C.fh S sc edge (P.q3 i H aH),
  ⟨P.sB i H aH C S sc edge⟩,E,r,
  show(m.f.comp E.toFun).Homotopic (r.comp S.f) by rw[eq,qI]⟩
include P in
lemma split(i:Fin m.bt)(H:Finset (Fin m.af))
  (sub:H⊆m.X.eR (m.X.ai i))(eQ:H.Nonempty)
  (mF:(m.X.eR (m.X.ai i)\H).Nonempty):
  ∃n:ak.{u},lG n∧Nonempty (c6 m n i H)∧iO m n:=by
 rcases Nat.eq_zero_or_pos (av m.X i H).card with h|h
 ·exact P.tI i H sub eQ mF h
 ·exact P.sC i H h
end aa.ak.al
namespace aa.ak.al
open Set Topology ab.Topology
open cC.ah.aN cC.ah.aL
open scoped unitInterval
open ab.Topology.aY.SI
variable{m:ak.{u}}(P:al m)
include P in
lemma p0(cB:m.bI)(i:Fin m.bt)(H:Finset (Fin m.bt))
  (hi:i∈H)(ho:m.X.dG i∉H):
  ∃n:ak.{u},lG n∧Nonempty (eV m n i H)∧
   (m.wU→n.wU∧n.bI):=by
 obtain⟨v⟩:=m.je
 have:Nonempty (Fin m.aJ):=⟨v⟩
 have:Nonempty (m.lO i H):=⟨m.eP i H (v,true)⟩
 obtain⟨S⟩:=cb.aU.{u} (P.cG H cB)
 obtain⟨T⟩:=cb.aU.{u} (P.cH H cB)
 obtain⟨N⟩:=cb.aU.{u} (P.eY i H cB hi ho)
 obtain⟨g⟩:=P.r4 H cB S T
 obtain⟨p,r,hp,left⟩:=P.tw H cB S T g
  (kZ.ni (P.sb H cB) P.et)
 obtain⟨q,s,hq,mg,hs,right⟩:=P.si i H cB hi ho S N T g
  (kZ.ni (P.oZ i H cB) (P.ki i H hi ho))
 let:CWComplex.Finite (univ:Set S.A.aZ.ag):=cx _ S.A.finite
 let:CWComplex.Finite (univ:Set T.A.aZ.ag):=cx _ T.A.finite
 obtain⟨a,rfl⟩:=hp.ng
 obtain⟨b,rfl⟩:=hs.ng
 let hc:ConnectedSpace S.A.aZ.ag:=hQ a m.sc
 have sc:=hq.connectedSpace q.continuous
 obtain⟨C⟩:=(P.eY i H cB hi ho).oX
 refine⟨C.dD N sc (.inr v),C.fh N sc (.inr v) (P.mr i H hi ho),
  ⟨P.sj i H cB hi ho C N sc (.inr v)⟩,?_⟩
 rintro⟨x,hx⟩
 have none:=eA a.symm x hx
 have fR:¬g.map.Nullhomotopic:=eT a r (by rw[left]) cB
 exact⟨⟨_,lC (A:=S.A.aZ) (B:=N.A.aZ) q S.A.finite hc hq mg _ none⟩,
  kI (g:=N.f) q b (by rw[right]) fR⟩
end aa.ak.al
namespace aa.ak
open Finset Topology ab.Topology ab.ba
def gz:Set ak.{u}:=
 {m | m.lG∧m.wU∧m.bI}
def sD(m:ak.{u}):Set fm:=
 cn '' {n∈gz.{u} | n.bZ≤ m.bZ}
namespace al
variable{m:ak.{u}}(P:al m)
variable(z:m.wU)(cB:m.bI)(hV:mh m.bZ m.sD m.cn)
include P z cB hV
lemma rb:m.X.bT m.bZ:=by
 apply qK m.X hV
 intro i H hi ho
 obtain⟨n,mk,⟨r7⟩,xe⟩:=P.p0 cB i H hi ho
 exact⟨n,⟨⟨mk,xe z⟩,r7.ux⟩,r7.tg⟩
lemma wD:m.X.ds m.bZ:=by
 apply vb m.X hV
 intro i H sub eQ mF le
 obtain⟨n,mk,⟨r7⟩,sq⟩:=P.split i H sub eQ mF
 have he:=r7.bZ
 have vD:=r7.cn
 rw[oC m.X m.aj.aM i H,max_eq_left le]at he
 rw[oC m.X m.aj.aM i H]at vD
 exact⟨n,⟨⟨mk,sq.xe z cB⟩,he⟩,vD⟩
omit P z cB hV in
lemma pa(uQ:m.X.bT m.bZ):m.X.l4:=by
 apply m.aj.u2 m.gG
 intro i p hp eq
 exact uQ i {i} (mem_singleton_self _) (by simpa using ig m.X i)
  1 (mem_Icc.mpr ⟨le_rfl,(m.cj (m.X.aw p)).trans_le (m.bound _)⟩)
  (fun x hx ne=>(ne (mem_singleton.mp hx)).elim)
  ⟨i,mem_singleton_self _,p,mem_filter.mpr ⟨hp,m.cj _⟩,eq⟩
end al
end aa.ak
namespace aa.nA
open Topology unitInterval
open ab.cr
lemma aA{L:Type}(w:List (L×Bool)):(w.map cb.ai).prod=FreeGroup.mk w:=by
 induction w with
 | nil=>rfl
 | cons a w ih=>
  rw[List.map_cons,List.prod_cons,ih]
  obtain⟨a,_|_⟩:=a<;>rfl
lemma sE{B:Type}(u:FreeGroup B):
  FreeAbelianGroup.toFinsupp (Additive.ofMul (Abelianization.of u):FreeAbelianGroup B)=
   (b2 ℤ u).toAdd:=by
 let f:FreeGroup B→*Multiplicative (B→₀ ℤ):=
  (AddMonoidHom.toMultiplicative (FreeAbelianGroup.toFinsupp (X:=B))).comp Abelianization.of
 have h:f=b2 ℤ:=by
  refine FreeGroup.ext_hom _ _ fun b=> ?_
  rw[gV]
  exact congrArg Multiplicative.ofAdd (FreeAbelianGroup.toFinsupp_of b)
 exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h u)
lemma tM{l m:ℕ}(r:Fin m→FreeGroup (Fin l))(U T:Type)
  (q:T→FreeGroup (Fin l⊕U))
  (ya:Subgroup.normalClosure (Set.range
    (Sum.elim (fun j=>FreeGroup.map Sum.inl (r j)) q))=⊤)
  (uR:LinearIndependent ℤ fun x=>Additive.ofMul (Abelianization.of
    (Sum.elim (fun j=>FreeGroup.map Sum.inl (r j)) q x))):
  bd.{0} (fun j=>(r j)⁻¹):=by
 have wE:cA (fun j=>(r j)⁻¹) (fun t=>(q t)⁻¹)=
   fun x=>(Sum.elim (fun j=>FreeGroup.map Sum.inl (r j)) q x)⁻¹:=by
  funext x
  rcases x with x|x
  ·exact map_inv _ _
  ·rfl
 refine⟨T,U,fun t=>(q t)⁻¹,?_,?_⟩
 ·rw [wE]
  change LinearIndependent ℤ (fun j=>(b2 ℤ
   ((Sum.elim (fun j=>FreeGroup.map Sum.inl (r j)) q j)⁻¹)).toAdd)
  let e:FreeAbelianGroup (Fin l⊕U)≃+((Fin l⊕U)→₀ ℤ):=FreeAbelianGroup.equivFinsupp _
  have h:=uR.map' e.toAddMonoidHom.toIntLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  have hu:=h.units_smul (fun _:Fin m⊕T=>(-1:ℤˣ))
  have eq:(fun j=>(b2 ℤ
    ((Sum.elim (fun j=>FreeGroup.map Sum.inl (r j)) q j)⁻¹)).toAdd)=
    (fun _:Fin m⊕T=>(-1:ℤˣ))•(e.toAddMonoidHom.toIntLinearMap∘fun x=>
      Additive.ofMul (Abelianization.of
       (Sum.elim (fun j=>FreeGroup.map Sum.inl (r j)) q x))):=by
   funext x
   rw[map_inv,toAdd_inv,←sE]
   rw[Pi.smul_apply',Units.neg_smul,one_smul]
   rfl
  rw[eq]
  exact hu
 ·rw [wE]
  apply subsingleton_of_forall_eq (1:vN _)
  intro y
  obtain⟨u,rfl⟩:=PresentedGroup.mk_surjective _ y
  apply PresentedGroup.mk_eq_one_iff.mpr
  have h:(⊤:Subgroup (FreeGroup (Fin l⊕U)))≤_:=ya▸
   Subgroup.normalClosure_le_normal (N:=Subgroup.normalClosure (Set.range fun x=>
    (Sum.elim (fun j=>FreeGroup.map Sum.inl (r j)) q x)⁻¹)) (by
      rintro _ ⟨x,rfl⟩
      exact inv_inv (Sum.elim (fun j=>FreeGroup.map Sum.inl (r j)) q x)▸
       inv_mem (Subgroup.subset_normalClosure ⟨x,rfl⟩))
  exact h (Subgroup.mem_top u)
section yV
variable{m:ℕ}(n:Fin m→ℕ)
def q8(j:Fin m):List (Σ j,Fin (n j)):=
 ((List.finRange (n j)).map fun i=>(⟨j,i⟩:Σ j,Fin (n j))).reverse
lemma hR(j:Fin m):(q8 n j).length=n j:=by simp[q8]
lemma n1(j:Fin m)(p:Σ j,Fin (n j)):p∈q8 n j↔p.1=j:=by
 constructor
 ·intro h
  simp only[q8,List.mem_reverse,List.mem_map]at h
  obtain⟨i,_,rfl⟩:=h
  rfl
 ·rintro rfl
  simp only[q8,List.mem_reverse,List.mem_map]
  exact⟨p.2,List.mem_finRange _,rfl⟩
lemma p9(j:Fin m):(q8 n j).Nodup:=by
 refine List.nodup_reverse.mpr ((List.nodup_finRange _).map ?_)
 intro a b h
 exact eq_of_heq (Sigma.mk.inj h).2
lemma iV{j:Fin m}{i:Fin (n j)}{u v:List (Σ j,Fin (n j))}
  (h:q8 n j=u++⟨j,i⟩::v):v.length=i:=by
 have hl:u.length+(v.length+1)=n j:=by
  rw[←hR n j,h];simp
 have hr:(q8 n j).reverse=v.reverse++⟨j,i⟩::u.reverse:=by simp[h]
 have hg:(q8 n j).reverse[v.length]? =some ⟨j,i⟩:=by
  rw[hr,List.getElem?_append_right (by simp)]
  simp
 rw[q8,List.reverse_reverse,List.getElem?_map]at hg
 obtain⟨a,ha,he⟩:=Option.map_eq_some_iff.mp hg
 obtain⟨y3,ha⟩:=List.getElem?_eq_some_iff.mp ha
 have:=eq_of_heq (Sigma.mk.inj he).2
 subst this
 rw[←ha]
 simp
lemma q4{k:ℕ}(i:Fin k):
  (finRotate k i).val=if i.val+1=k then 0 else i.val+1:=by
 cases k with
 | zero=>exact i.elim0
 | succ k=>
  rw[finRotate_apply,Fin.val_add_one]
  simp[Fin.ext_iff]
lemma vE(W:bE (q8 n) Sigma.fst)(j:Fin m)(i:Fin (n j)):
  W.next ⟨j,i⟩=⟨j,finRotate _ i⟩:=by
 obtain⟨u,v,h⟩:=List.append_of_mem ((n1 n j ⟨j,i⟩).mpr rfl)
 have hs:=W.c9 ⟨j,i⟩
 have ha:=W.iQ j ⟨j,i⟩ u v h
 generalize W.next ⟨j,i⟩=q at hs ha
 obtain⟨j',a⟩:=q
 change j'=j at hs
 subst hs
 have hi:=iV n h
 have hl:u.length+(v.length+1)=n j':=by
  rw[←hR n j',h];simp
 congr 1
 apply Fin.ext
 rw[q4]
 rcases ha with⟨x,hx⟩|⟨hu,x,hx⟩
 ·have hv:=iV n (h.trans (by rw[hx,List.append_assoc];rfl):
   q8 n j'=x++⟨j',a⟩::⟨j',i⟩::v)
  have hx:=congrArg List.length hx
  simp only[List.length_cons,List.length_append,List.length_nil]at hv hx
  rw[if_neg (by omega)]
  omega
 ·subst hu
  have hv:=iV n (h.trans hx:q8 n j'=x++⟨j',a⟩::[])
  simp only[List.length_nil]at hv hl
  rw[if_pos (by omega)]
  exact hv.symm
lemma gZ{k:ℕ}(hk:k≠0)(t:I):
  ∃(i:Fin k) (r:I),(t*k:ℝ)=i+r:=by
 obtain⟨p,u,v,r,h,e⟩:=ak.al.gZ (List.finRange k)
  (by simpa[List.finRange_eq_nil_iff]using hk) (t*k:ℝ)
  (mul_nonneg t.2.1 (Nat.cast_nonneg _))
  (by rw[List.length_finRange];exact mul_le_of_le_one_left (Nat.cast_nonneg _) t.2.2)
 have hl:=congrArg List.length h
 simp only[List.length_finRange,List.length_append,List.length_cons]at hl
 exact⟨⟨v.length,by omega⟩,r,e⟩
end yV
abbrev kO (v e d:ℕ):=Fin v⊕Fin e×I⊕Fin d×I×I
abbrev wF (v e d:ℕ) (s:Fin e×Bool→Fin v) (n:Fin d→ℕ)
  (b:∀k,Fin (n k)→Fin e×Bool) (x y:kO v e d):Prop:=
 (∃a t,x= .inr (.inl (a,bif t then 1 else 0))∧y= .inl (s (a,t)))∨
 ∃k t u,x= .inr (.inr (k,t,u))∧
  ((t=0∨t=1∨u=1)∧y= .inr (.inr (k,0,0))∨
  u=0∧∃(i:Fin (n k)) (r:I),(t*n k:ℝ)=i+r∧
   y= .inr (.inl ((b k i).1,bif (b k i).2 then r else σ r)))
abbrev Q (v e d:ℕ) (s:Fin e×Bool→Fin v) (n:Fin d→ℕ)
  (b:∀k,Fin (n k)→Fin e×Bool):=Quot (wF v e d s n b)
structure kl where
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
namespace kl
variable(D:kl)
abbrev qb:=Q D.v D.e D.d D.s (D.n∘D.c) D.b
abbrev wX:=Q 1 D.l D.m 0 D.n D.w
def k(j:Fin D.m):ℕ:=Fintype.card {x//D.c x=j}
def vF(j:Fin D.m):Fin (D.k j)≃{x//D.c x=j}:=(Fintype.equivFin _).symm
def face:(Σ j,Fin (D.k j))≃Fin D.d:=
 (Equiv.sigmaCongrRight D.vF).trans (Equiv.sigmaFiberEquiv D.c)
lemma pb(x:Σ j,Fin (D.k j)):D.c (D.face x)=x.1:=(D.vF x.1 x.2).2
lemma sF(j:Fin D.m):0<D.k j:=by
 obtain⟨x,hx⟩:=D.hc j
 exact Fintype.card_pos_iff.mpr ⟨⟨x,hx⟩⟩
def uI(j:Fin D.m)(x:{x//D.c x=j})(i:Fin (D.n j)):Fin D.e×Bool:=
 D.b x.1 (Fin.cast (congrArg D.n x.2.symm) i)
def bh(q:Σ j,Fin (D.n j))(t:ℕ):Fin D.e×Bool:=
 D.uI q.1 (D.vF q.1 ⟨t% D.k q.1,Nat.mod_lt _ (D.sF _)⟩) q.2
lemma tN(j:Fin D.m)(x:{x//D.c x=j})(i:Fin (D.n j)):
  D.w j i=(D.p (D.uI j x i).1,(D.uI j x i).2):=by
 obtain⟨x,rfl⟩:=x
 exact D.hw x i
lemma uJ(j:Fin D.m)(x:{x//D.c x=j})(i:Fin (D.n j)):
  D.s (D.uI j x i)=
   D.s ((D.uI j x (finRotate _ i)).1,!(D.uI j x (finRotate _ i)).2):=by
 obtain⟨x,rfl⟩:=x
 exact D.hs x i
lemma qc(x:Σ j,Fin (D.k j))(i:Fin (D.n (D.c (D.face x)))):
  D.bh ⟨x.1,Fin.cast (congrArg D.n (D.pb x)) i⟩ x.2.val=D.b (D.face x) i:=by
 have h:(⟨x.2.val% D.k x.1,Nat.mod_lt _ (D.sF _)⟩:Fin (D.k x.1))=x.2:=
  Fin.ext (Nat.mod_eq_of_lt x.2.2)
 unfold bh
 dsimp only
 rw[h]
 rfl
def iW:cb (Fin D.v) (Fin D.e) (Fin D.l) (Fin D.m) (Σ j,Fin (D.n j)) (Fin D.d) where
 aI a:=D.s (a.1,!a.2)
 aD a:=(D.p a.1,!a.2)
 au q:=((D.w q.1 q.2).1,!(D.w q.1 q.2).2)
 bh:=D.bh
 aw:=Sigma.fst
 k:=D.k
 face:=D.face
 w:=q8 D.n
 bD:=bE.ni _ _ (n1 D.n) (p9 D.n) (fun j h=>D.hn j (by
  rw[←hR D.n j,h];rfl))
 ij:=p9 D.n
 cj:=D.sF
 aM _ _:=rfl
 bA q t _:=by
  unfold bh
  rw[D.tN q.1 (D.vF q.1 ⟨t% D.k q.1,Nat.mod_lt _ (D.sF _)⟩) q.2]
 gX q t _:=by
  obtain⟨j,i⟩:=q
  rw[vE]
  refine Eq.trans ?_ (D.uJ j (D.vF j ⟨t% D.k j,Nat.mod_lt _ (D.sF _)⟩) i)
  unfold aV bh
  simp only[Bool.not_not,Prod.mk.eta]
 b7:=D.hp
lemma eg(j:Fin D.m):D.iW.eg j=(FreeGroup.mk (List.ofFn (D.w j)))⁻¹:=by
 unfold cb.eg
 rw[aA,FreeGroup.inv_mk]
 congr 1
 simp only[cb.aW,iW,q8,FreeGroup.invRev,List.ofFn_eq_map,List.map_reverse,List.map_map]
 rfl
variable(S:D.iW.c4)
def up:kO D.v D.e D.d→S.A.aZ.ag
 | .inl i=>(S.A.ax (S.G.point i)).val
 | .inr (.inl (a,t))=>(S.A.ax (S.G.aS a t)).val
 | .inr (.inr (k,t,u))=>S.A.aj.an k (aK.aB t u)
lemma fC:Continuous fun z:I×I=>aK.aB z.1 z.2:=by
 refine aP.eM.continuous.comp (continuous_pi fun i=> ?_)
 by_cases h:i=0
 ·simpa only[h,if_true]using continuous_fst
 ·simpa only[h,if_false]using continuous_snd
lemma iA:Continuous (D.up S):=by
 refine continuous_sum_dom.mpr ⟨continuous_of_discreteTopology,continuous_sum_dom.mpr ⟨?_,?_⟩⟩
 ·exact continuous_prod_of_discrete_left.mpr fun a=>
   continuous_subtype_val.comp (S.A.ax.continuous.comp (S.G.aS a).continuous)
 ·exact continuous_prod_of_discrete_left.mpr fun a=>
   (S.A.aj.an a).continuous.comp fC
lemma a3(k:Fin D.d)(i:Fin (D.n (D.c k)))(r t:I)
  (h:(t*D.n (D.c k):ℝ)=i+r):
  S.A.aj.an k (aK.aB t 0)=(S.A.ax (D.iW.a6 S.G (D.b k i) r)).val:=by
 obtain⟨x,rfl⟩:=D.face.surjective k
 obtain⟨u,v,aW⟩:=List.append_of_mem ((n1 D.n x.1
  ⟨x.1,Fin.cast (congrArg D.n (D.pb x)) i⟩).mpr rfl)
 have hv:=iV D.n aW
 have e:=S.a3 x.1 x.2 _ u v aW r t (by
  change(t:ℝ)*((q8 D.n x.1).length:ℝ)=_
  rw[hv,hR]
  exact(congrArg (fun j=>(t:ℝ)*(D.n j:ℝ)) (D.pb x).symm).trans h)
 refine e.trans ?_
 change(S.A.ax (D.iW.a6 S.G (D.bh _ x.2.val) r)).val=_
 rw[D.qc]
lemma tO(x y:kO D.v D.e D.d)(h:wF D.v D.e D.d D.s (D.n∘D.c) D.b x y):
  D.up S x=D.up S y:=by
 rcases h with⟨a,_|_,rfl,rfl⟩|⟨k,t,u,rfl,⟨h,rfl⟩|⟨rfl,i,r,h,rfl⟩⟩
 ·exact congrArg (fun z=>(S.A.ax z).val) (S.G.zero a)
 ·exact congrArg (fun z=>(S.A.ax z).val) (S.G.one a)
 ·exact S.bV k t u h
 ·refine(D.a3 S k i r t h).trans ?_
  unfold cb.a6 up
  cases (D.b k i).2<;>rfl
lemma down:∃g:C(S.A.aZ.ag,D.qb),∀x,g (D.up S x)=Quot.mk _ x:=by
 have hq:Continuous (Quot.mk (wF D.v D.e D.d D.s (D.n∘D.c) D.b)):=continuous_quot_mk
 obtain⟨g0,h0,hp⟩:=S.G.dT (Y:=D.qb) (fun i=>Quot.mk _ (.inl i))
  (fun a=>⟨fun t=>Quot.mk _ (.inr (.inl (a,t))),hq.comp (by fun_prop)⟩)
  (fun a=>Quot.sound (.inl ⟨a,false,rfl,rfl⟩))
  (fun a=>Quot.sound (.inl ⟨a,true,rfl,rfl⟩))
 let l:C(S.A.aj.aF,D.qb):=g0.comp ⟨S.A.ax.symm,S.A.ax.symm.continuous⟩
 have hl (y):l (S.A.ax y)=g0 y:=congrArg g0 (S.A.ax.symm_apply_apply y)
 have vA (k:Fin D.d) (t:I) (y:S.A.aj.aF)
   (hy:y.val=S.A.aj.an k (aK.aB t 0)):
   Quot.mk _ (.inr (.inr (k,t,0)))=l y:=by
  obtain⟨i,r,h⟩:=gZ (D.hn (D.c k)) t
  rw[show y=S.A.ax (D.iW.a6 S.G (D.b k i) r)from
   Subtype.ext (hy.trans (D.a3 S k i r t h)),hl]
  refine(Quot.sound (.inr ⟨k,t,0,rfl,.inr ⟨rfl,i,r,h,rfl⟩⟩)).trans (Eq.trans ?_ (hp _ _).symm)
  change(Quot.mk _ (.inr (.inl ((D.b k i).1,bif (D.b k i).2 then r else σ r))):D.qb)=
   Quot.mk _ (.inr (.inl ((D.b k i).1,if(D.b k i).2 then r else σ r)))
  cases (D.b k i).2<;>rfl
 obtain⟨g,h1,h2⟩:=dB.dT S.A.aj l
  (fun k=>⟨fun z=>Quot.mk _ (.inr (.inr (k,aK.U z,aK.Vt z))),
    hq.comp (continuous_inr.comp (continuous_inr.comp (continuous_const.prodMk
     (aK.ec.prodMk aK.da))))⟩) (by
  intro k z hz
  rcases aK.bz z hz with h|h
  ·change(Quot.mk _ (.inr (.inr (k,aK.U z,aK.Vt z))):D.qb)=_
   rw[h]
   exact vA k _ _ (congrArg (S.A.aj.an k) (by rw[←h,aK.bg]))
  ·refine(Quot.sound (.inr ⟨k,_,_,rfl,.inl ⟨h,rfl⟩⟩)).trans (vA k 0 _ ?_)
   change S.A.aj.an k z=_
   rw[←S.bV k _ _ h,aK.bg])
 refine⟨g,?_⟩
 rintro(i|⟨a,t⟩|⟨k,t,u⟩)
 ·exact(h1 _).trans ((hl _).trans (h0 i))
 ·exact(h1 _).trans ((hl _).trans (hp a t))
 ·refine(h2 _ _).trans ?_
  change(Quot.mk _ (.inr (.inr (k,aK.U (aK.aB t u),aK.Vt (aK.aB t u)))):D.qb)=_
  rw[cu.cm,cu.er]
lemma f4:Function.Surjective (D.up S):=by
 intro x
 obtain⟨y|⟨k,z⟩,rfl⟩:=S.A.aj.aQ.surjective x
 ·obtain⟨y,rfl⟩:=S.A.ax.surjective y
  rcases S.G.bk y with⟨i,rfl⟩|⟨a,t,rfl⟩
  ·exact⟨.inl i,rfl⟩
  ·exact⟨.inr (.inl (a,t)),rfl⟩
 ·refine⟨.inr (.inr (k,aK.U z,aK.Vt z)),?_⟩
  change S.A.aj.an k (aK.aB (aK.U z) (aK.Vt z))=_
  rw[aK.bg]
  rfl
lemma pV:∃h:D.qb≃ₜ S.A.aZ.ag,∀x,h (Quot.mk _ x)=D.up S x:=by
 obtain⟨g,hg⟩:=D.down S
 let a:D.qb→S.A.aZ.ag:=Quot.lift (D.up S) (D.tO S)
 have ha:Continuous a:=continuous_quot_lift _ (D.iA S)
 refine⟨⟨⟨a,g,?_,?_⟩,ha,g.continuous⟩,fun _=>rfl⟩
 ·rintro⟨x⟩
  exact hg x
 ·intro y
  obtain⟨x,rfl⟩:=D.f4 S y
  exact congrArg a (hg x)
lemma dU(j:Fin D.m)(i:Fin (D.n j))(r t:I)(h:(t*D.n j:ℝ)=i+r):
  S.B.dU j t=S.B.b.edge (D.w j i).1 (if(D.w j i).2 then σ r else r):=by
 obtain⟨u,v,aW⟩:=List.append_of_mem ((n1 D.n j ⟨j,i⟩).mpr rfl)
 have hv:=iV D.n aW
 refine(S.B.fx j (D.iW.au ⟨j,i⟩) (u.map D.iW.au) (v.map D.iW.au) ?_ r t ?_).trans ?_
 ·change(q8 D.n j).map D.iW.au=_
  rw[aW,List.map_append,List.map_cons]
 ·change(t:ℝ)*(((q8 D.n j).map D.iW.au).length:ℝ)=_
  rw[List.length_map,List.length_map,hv,hR]
  exact h
 ·change S.B.b.edge (D.w j i).1 (if(!(D.w j i).2)then r else σ r)=_
  cases (D.w j i).2<;>rfl
lemma target:∃g:C(S.B.aZ.ag,D.wX),
  g S.B.pt.val=Quot.mk _ (.inl 0)∧
  (∀a t,g (S.B.b.edge a t).val=Quot.mk _ (.inr (.inl (a,σ t))))∧
  ∀j t u,g (S.B.aj.an j (aK.aB t u))=Quot.mk _ (.inr (.inr (j,t,u))):=by
 have hq:Continuous (Quot.mk (wF 1 D.l D.m 0 D.n D.w)):=continuous_quot_mk
 obtain⟨l,h0,hp⟩:=S.B.b.dT (Quot.mk (wF 1 D.l D.m 0 D.n D.w) (.inl 0)) (fun a=>
  { toFun := fun t => Quot.mk _ (.inr (.inl (a,σ t)))
    continuous_toFun:=hq.comp (by fun_prop)
    source':=by
     rw[unitInterval.symm_zero]
     exact Quot.sound (.inl ⟨a,true,rfl,rfl⟩)
    target':=by
     rw[unitInterval.symm_one]
     exact Quot.sound (.inl ⟨a,false,rfl,rfl⟩)})
 have vA (j:Fin D.m) (t:I) (y:S.B.aj.aF) (hy:y=S.B.dU j t):
   Quot.mk _ (.inr (.inr (j,t,0)))=l y:=by
  obtain⟨i,r,h⟩:=gZ (D.hn j) t
  rw[hy,D.dU S j i r t h]
  refine(Quot.sound (.inr ⟨j,t,0,rfl,.inr ⟨rfl,i,r,h,rfl⟩⟩)).trans (Eq.trans ?_ (hp _ _).symm)
  change(Quot.mk _ (.inr (.inl ((D.w j i).1,bif (D.w j i).2 then r else σ r))):D.wX)=
   Quot.mk _ (.inr (.inl ((D.w j i).1,σ (if(D.w j i).2 then σ r else r))))
  cases (D.w j i).2
  ·rfl
  ·simp only[if_true,cond_true,unitInterval.symm_symm]
 obtain⟨g,h1,h2⟩:=dB.dT S.B.aj l
  (fun k=>⟨fun z=>Quot.mk _ (.inr (.inr (k,aK.U z,aK.Vt z))),
    hq.comp (continuous_inr.comp (continuous_inr.comp (continuous_const.prodMk
     (aK.ec.prodMk aK.da))))⟩) (by
  intro j z hz
  rcases aK.bz z hz with h|h
  ·change(Quot.mk _ (.inr (.inr (j,aK.U z,aK.Vt z))):D.wX)=_
   rw[h]
   refine vA j _ _ (Subtype.ext (Eq.trans ?_ (S.B.a3 j (aK.U z))))
   exact congrArg (S.B.aj.an j) (by rw[←h,aK.bg])
  ·refine(Quot.sound (.inr ⟨j,_,_,rfl,.inl ⟨h,rfl⟩⟩)).trans (vA j 0 _ (Subtype.ext ?_))
   change S.B.aj.an j z=_
   rw[(S.B.dU j).source,←S.B.bV j _ _ h,aK.bg])
 refine⟨g,(h1 _).trans h0,fun a t=>(h1 _).trans (hp a t),fun j t u=>(h2 _ _).trans ?_⟩
 change(Quot.mk _ (.inr (.inr (j,aK.U (aK.aB t u),aK.Vt (aK.aB t u)))):D.wX)=_
 rw[cu.cm,cu.er]
structure sG(D:kl):Prop where
 sK:bd.{0} (fun j=>(FreeGroup.mk (List.ofFn (D.w j)))⁻¹)
 qj:ConnectedSpace D.qb
 zc:∃x,¬ab.Topology.fK (FundamentalGroup D.qb x)
 cB:∃f:C(D.qb,D.wX),¬f.Nullhomotopic∧
  ∀x,f (.mk _ x)= .mk _ (x.map 0 (.map (.map D.p id) (.map D.c id)))
def pc(t:ℕ):Set (Σ j,Fin (D.n j)):={x | t≤Nat.card {k//D.c k=x.1}}
def Z(t:ℕ):ℕ×ℕ:=
 ((D.pc t).ncard,((fun x=>(D.w x.1 x.2).1)'' D.pc t).ncard)
def vG:Prop:=
 {x | ∃k i,D.s (D.b k i)=x}.ncard+D.d≤{x | ∃k i,(D.b k i).1=x}.ncard
def mB:Prop:=∃(F:Finset (Fin D.m)) (L:Finset (Fin D.l)),
 F.Nonempty∧F.card=L.card∧∀j∈F,∀i,(D.w j i).1∈L
structure qd(m:ak.{0})where
 edge:Fin D.e≃Fin m.a1
 ed:Fin D.v≃Fin m.aJ
 ai:Fin D.l≃Fin m.aA
 face:Fin D.m≃Fin m.aR
 cj:(Σ j,Fin (D.n j))≃Fin m.af
 k:∀j,m.X.k (face j)=Nat.card {x//D.c x=j}
 aw:∀q,m.X.aw (cj q)=face q.1
 cf:∀q,m.X.ai (m.W.au (cj q))=ai (D.w q.1 q.2).1
 uK:∀a,m.X.lr (edge a)↔∃k i,(D.b k i).1=a
 vH:Fin D.e→Bool
 aI:∀a β,m.X.aI (edge a,β)=ed (D.s (a,xor β (vH a)))
namespace qd
variable{D}{m:ak.{0}}(M:D.qd m)
open Finset
include M
lemma f5(a:Fin D.l)(t:ℕ)(q:Σ j,Fin (D.n j)):
  M.cj q∈m.X.af (M.ai a) t↔q∈D.pc t∧(D.w q.1 q.2).1=a:=by
 unfold ab.ba.aT.af pc
 rw[mem_filter,m.W.bS,M.cf,M.aw,M.k,M.ai.apply_eq_iff_eq]
 exact and_comm
lemma vD:D.Z=m.cn:=by
 classical
 funext t
 apply Prod.ext
 ·change(D.pc t).ncard=∑a,(m.X.af a t).card
  rw[←M.ai.sum_comp,Set.ncard_eq_toFinset_card (D.pc t) (Set.toFinite _),
   card_eq_sum_card_fiberwise (f:=fun q=>(D.w q.1 q.2).1) (t:=univ)
    (fun _ _=>mem_univ _)]
  refine sum_congr rfl fun a _=>card_bij (fun q _=>M.cj q) ?_ ?_ ?_
  ·intro q hq
   rw[mem_filter,Set.Finite.mem_toFinset]at hq
   exact(M.f5 a t q).mpr hq
  ·exact fun _ _ _ _ h=>M.cj.injective h
  ·intro q hq
   obtain⟨q,rfl⟩:=M.cj.surjective q
   exact⟨q,by rw[mem_filter,Set.Finite.mem_toFinset];exact(M.f5 a t q).mp hq,rfl⟩
 ·change((fun x=>(D.w x.1 x.2).1)'' D.pc t).ncard=(eC m.X t).2
  rw[mV,Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  refine card_bij (fun a _=>M.ai a) ?_ ?_ ?_
  ·intro a ha
   obtain⟨q,hq,rfl⟩:=(Set.Finite.mem_toFinset _).mp ha
   exact mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨M.cj q,(M.f5 _ t q).mpr ⟨hq,rfl⟩⟩⟩
  ·exact fun _ _ _ _ h=>M.ai.injective h
  ·intro a ha
   obtain⟨a,rfl⟩:=M.ai.surjective a
   obtain⟨q,hq⟩:=card_pos.mp (mem_filter.mp ha).2
   obtain⟨q,rfl⟩:=M.cj.surjective q
   obtain⟨hr,rfl⟩:=(M.f5 a t q).mp hq
   exact⟨_,(Set.Finite.mem_toFinset _).mpr ⟨q,hr,rfl⟩,rfl⟩
lemma a1:{x | ∃k i,(D.b k i).1=x}.ncard=m.X.cV.card:=by
 rw[Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
 refine card_bij (fun a _=>M.edge a) ?_ ?_ ?_
 ·intro a ha
  have ha:∃k i,(D.b k i).1=a:=by simpa using ha
  exact m.X.el.mpr ((M.uK a).mpr ha)
 ·exact fun _ _ _ _ h=>M.edge.injective h
 ·intro a ha
  obtain⟨a,rfl⟩:=M.edge.surjective a
  exact⟨a,(Set.Finite.mem_toFinset _).mpr ((M.uK a).mp (m.X.el.mp ha)),rfl⟩
lemma aJ:{x | ∃k i,D.s (D.b k i)=x}.ncard=m.X.cD.card:=by
 rw[Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
 refine card_bij (fun a _=>M.ed a) ?_ ?_ ?_
 ·intro a ha
  obtain⟨k,i,rfl⟩:=(Set.Finite.mem_toFinset _).mp ha
  refine mem_image.mpr ⟨(M.edge (D.b k i).1,xor (D.b k i).2 (M.vH (D.b k i).1)),?_,?_⟩
  ·exact mem_product.mpr ⟨m.X.el.mpr ((M.uK _).mpr ⟨k,i,rfl⟩),mem_univ _⟩
  ·rw[M.aI,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
 ·exact fun _ _ _ _ h=>M.ed.injective h
 ·intro x hx
  obtain⟨⟨a,β⟩,ha,rfl⟩:=mem_image.mp hx
  obtain⟨a,rfl⟩:=M.edge.surjective a
  obtain⟨k,i,rfl⟩:=(M.uK a).mp (m.X.el.mp (mem_product.mp ha).1)
  refine⟨_,(Set.Finite.mem_toFinset _).mpr ?_,(M.aI _ β).symm⟩
  by_cases h:xor β (M.vH (D.b k i).1)=(D.b k i).2
  ·exact⟨k,i,by rw[h]⟩
  ·obtain⟨i,rfl⟩:=(finRotate _).surjective i
   refine⟨k,i,(D.hs k i).trans ?_⟩
   rw[Bool.eq_not_of_ne h]
lemma aR:∑j,m.X.k j=D.d:=by
 classical
 rw[←M.face.sum_comp]
 simp_rw[M.k,Nat.card_eq_fintype_card]
 rw[←Fintype.card_sigma,Fintype.card_congr (Equiv.sigmaFiberEquiv D.c),Fintype.card_fin]
lemma wt:D.vG↔¬m.X.cV.card< m.X.cD.card+∑j,m.X.k j:=by
 unfold vG
 rw[M.a1,M.aJ,M.aR,not_lt]
lemma vI:D.mB↔∃(F:Finset (Fin m.aR)) (L:Finset (Fin m.aA)),
  F.Nonempty∧(∀j∈F,∀a,∀p∈m.X.eR a,m.X.aw p=j→a∈L)∧F.card=L.card:=by
 constructor
 ·rintro⟨F,L,ne,eq,h⟩
  refine⟨F.map M.face.toEmbedding,L.map M.ai.toEmbedding,ne.map,?_,by simpa using eq⟩
  rintro j hj a p hp rfl
  obtain⟨q,rfl⟩:=M.cj.surjective p
  rw[m.W.bS,M.cf]at hp
  rw[M.aw]at hj
  subst hp
  exact mem_map_of_mem _ (h _ ((mem_map' M.face.toEmbedding).mp hj) _)
 ·rintro⟨F,L,ne,h,eq⟩
  refine⟨F.map M.face.symm.toEmbedding,L.map M.ai.symm.toEmbedding,ne.map,
   by simpa using eq,?_⟩
  intro j hj i
  obtain⟨j',zX,rfl⟩:=mem_map.mp hj
  refine mem_map.mpr ⟨M.ai (D.w _ i).1,h j' zX _ (M.cj ⟨_,i⟩) ?_ ?_,
   M.ai.symm_apply_apply _⟩
  ·exact(m.W.bS _ _).mpr (M.cf _)
  ·exact(M.aw _).trans (M.face.apply_symm_apply _)
end qd
lemma sG.t6{D:kl}(g:D.sG):
  ∃m∈ak.gz.{0},Nonempty (D.qd m):=by
 have:=g.qj
 have hv:Nonempty (Fin D.v):=by
  obtain⟨⟨i|⟨a,_⟩|⟨k,_⟩⟩⟩:=(inferInstance:Nonempty D.qb)
  ·exact⟨i⟩
  ·exact⟨D.s (a,true)⟩
  ·exact⟨D.s (D.b k ⟨0,Nat.pos_of_ne_zero (D.hn _)⟩)⟩
 obtain⟨S,pt⟩:=D.iW.nq.{0}
 obtain⟨h,hh⟩:=D.pV S
 obtain⟨g',g0,g1,g2⟩:=D.target S
 obtain⟨f,ne,hf⟩:=g.cB
 have hc:ConnectedSpace S.A.aZ.ag:=h.surjective.connectedSpace h.continuous
 have xx:f=g'.comp (S.f.comp ⟨h,h.continuous⟩):=by
  ext ⟨x⟩
  rw[hf]
  change _=g' (S.f (h (Quot.mk _ x)))
  rw[hh]
  rcases x with i|⟨a,t⟩|⟨k,t,u⟩
  ·exact((congrArg g' (pt i)).trans g0).symm
  ·refine((congrArg g' (S.edge (a,true) t)).trans ((g1 _ _).trans ?_)).symm
   change(Quot.mk _ (.inr (.inl (D.p a,σ (σ t)))):D.wX)=_
   rw[unitInterval.symm_symm]
   rfl
  ·obtain⟨x,rfl⟩:=D.face.surjective k
   refine((congrArg g' (S.ck x (aK.aB t u))).trans ((g2 _ _ _).trans ?_)).symm
   rw[←D.pb x]
   rfl
 have cB:¬S.f.Nullhomotopic:=fun hn=>ne (xx▸(hn.comp_left _).comp_right _)
 have hE:Nonempty (Fin D.e):=by
  by_contra he
  rw[not_nonempty_iff]at he
  have hd:IsEmpty (Fin D.d):=⟨fun k=>he.false
   (D.b k ⟨0,Nat.pos_of_ne_zero (D.hn _)⟩).1⟩
  refine cB ⟨S.B.pt.val,?_⟩
  rw[show S.f=ContinuousMap.const _ S.B.pt.val from ContinuousMap.ext fun x=> ?_]
  obtain⟨i|⟨a,_⟩|⟨k,_⟩,rfl⟩:=D.f4 S x
  ·exact pt i
  ·exact he.elim a
  ·exact hd.elim k
 obtain⟨e⟩:=hE
 obtain⟨C⟩:=D.iW.oX
 have sK:bd.{0} D.iW.eg:=by
  rw[show D.iW.eg=_ from funext D.eg]
  exact g.sK
 have au:∀a,(C.aX S).aI (C.jj a)=C.ed.symm (D.iW.aI a):=by
  intro a
  apply(C.aX S).ch
  rw[←(C.aX S).dx,C.a6,cb.kz]
  refine(S.A.point (D.iW.aI a)).symm.trans ?_
  unfold cp.point cb.ke.aX
  rw[Equiv.trans_apply,C.ed.apply_symm_apply]
 refine⟨C.dD S hc e,⟨C.fh S hc e sK,?_,cB⟩,⟨?_⟩⟩
 ·obtain⟨x,hx⟩:=g.zc
  exact⟨h x,eA h.toHomotopyEquiv x hx⟩
 exact{
  edge:=C.edge.symm
  ed:=C.ed.symm
  ai:=C.ai.symm
  face:=C.face.symm
  cj:=C.cj.symm
  k j:=by
   change D.k (C.face (C.face.symm j))=_
   rw[C.face.apply_symm_apply,Nat.card_eq_fintype_card]
   rfl
  aw q:=by
   change C.face.symm (D.iW.aw (C.cj (C.cj.symm q)))=_
   rw[C.cj.apply_symm_apply]
   rfl
  cf q:=by
   change(C.gj (C.cf (D.iW.au (C.cj (C.cj.symm q))))).1=_
   rw[C.cj.apply_symm_apply]
   unfold cb.ke.cf
   rw[C.gj.apply_symm_apply]
   rfl
  uK a:=by
   refine((C.dD S hc e).aj.j3 _).symm.trans ?_
   constructor
   ·rintro⟨q,t,ht,he⟩
    change(C.jj (D.bh (C.cj q) t)).1=_ at he
    exact⟨_,_,C.edge.symm.injective he⟩
   ·rintro⟨k,i,rfl⟩
    obtain⟨x,rfl⟩:=D.face.surjective k
    let q:Σ j,Fin (D.n j):=⟨x.1,Fin.cast (congrArg D.n (D.pb x)) i⟩
    refine⟨C.cj.symm q,x.2.val,?_,?_⟩
    ·change x.2.val<D.k (C.face (C.face.symm (D.iW.aw (C.cj (C.cj.symm q)))))
     rw[C.face.apply_symm_apply,C.cj.apply_symm_apply]
     exact x.2.2
    ·change(C.jj (D.bh (C.cj (C.cj.symm q)) _)).1=_
     rw[C.cj.apply_symm_apply,D.qc]
     rfl
  vH _:=true
  aI a β:=by
   refine(au (a,β)).trans ?_
   rw[Bool.xor_true]
   rfl}
end kl
end aa.nA
namespace aa.nA
open Topology unitInterval ab.Topology
open ab.cr
def yb(B:Prop)(z:ℕ→ℕ×ℕ):Prop:=∃(v e d l m:ℕ) (s:Fin e×Bool→Fin v)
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
lemma qZ{l m:ℕ}{n:Fin m→ℕ}{w:∀j,Fin (n j)→Fin l×Bool}{U T:Type}
  {q:T→FreeGroup (Fin l⊕U)}
  (uR:LinearIndependent ℤ fun x=>Additive.ofMul (Abelianization.of
    (Sum.elim (fun j=>FreeGroup.map Sum.inl (.mk (.ofFn (w j)))) q x)))(j):n j≠0:=by
 intro h
 refine uR.ne_zero (.inl j) ?_
 have hw:List.ofFn (w j)=[]:=List.eq_nil_of_length_eq_zero (by simp[h])
 simp only[Sum.elim_inl]
 rw[hw]
 rfl
lemma tP{l m:ℕ}(r:Fin m→FreeGroup (Fin l))(h:bd.{0} (fun j=>(r j)⁻¹)):
  ∃(U T:Type) (q:T→FreeGroup (Fin l⊕U)),
   Subgroup.normalClosure (Set.range
      (Sum.elim (fun j=>FreeGroup.map Sum.inl (r j)) q))=⊤∧
   LinearIndependent ℤ fun x=>Additive.ofMul (Abelianization.of
      (Sum.elim (fun j=>FreeGroup.map Sum.inl (r j)) q x)):=by
 obtain⟨T,U,q,uR,triv⟩:=h
 let g:=Sum.elim (fun j=>FreeGroup.map Sum.inl (r j)) (fun t=>(q t)⁻¹)
 have wE:cA (fun j=>(r j)⁻¹) q=fun x=>(g x)⁻¹:=by
  funext x
  rcases x with x|x
  ·exact map_inv _ _
  ·exact(inv_inv _).symm
 rw[wE]at uR triv
 refine⟨U,T,fun t=>(q t)⁻¹,?_,?_⟩
 ·change Subgroup.normalClosure (Set.range g)=⊤
  refine top_unique ((?_:⊤≤Subgroup.normalClosure (Set.range fun x=>(g x)⁻¹)).trans
   (Subgroup.normalClosure_le_normal ?_))
  ·intro u _
   exact PresentedGroup.mk_eq_one_iff.mp (triv.elim _ _)
  ·rintro _ ⟨x,rfl⟩
   exact inv_mem (Subgroup.subset_normalClosure ⟨x,rfl⟩)
 ·change LinearIndependent ℤ fun x=>Additive.ofMul (Abelianization.of (g x))
  change LinearIndependent ℤ (fun j=>(b2 ℤ (g j)⁻¹).toAdd)at uR
  let e:FreeAbelianGroup (Fin l⊕U)≃+((Fin l⊕U)→₀ ℤ):=FreeAbelianGroup.equivFinsupp _
  have hu:=uR.units_smul (fun _:Fin m⊕T=>(-1:ℤˣ))
  have eq:(fun _:Fin m⊕T=>(-1:ℤˣ))•(fun j=>(b2 ℤ (g j)⁻¹).toAdd)=
    (e.toAddMonoidHom.toIntLinearMap∘fun x=>Additive.ofMul (Abelianization.of (g x))):=by
   funext x
   rw[Pi.smul_apply',map_inv,toAdd_inv,←sE,Units.neg_smul,one_smul,neg_neg]
   rfl
  rw[eq]at hu
  exact hu.of_comp
lemma m5(B:Prop)(z:ℕ→ℕ×ℕ):
  yb B z↔∃D:kl,D.sG∧D.Z=z∧(B→D.vG∨D.mB):=by
 constructor
 ·rintro⟨v,e,d,l,m,s,p,c,n,w,b,U,T,q,hp,hc,hw,ya,uR,qj,hz,cB,hZ,hB⟩
  let D:kl:=⟨v,e,d,l,m,s,p,c,n,w,b,hp,hc,fun k i=>(hw k i).1,fun k i=>(hw k i).2,
   qZ uR⟩
  refine⟨D,⟨tM _ U T q ya uR,qj,?_,cB⟩,funext fun t=>(hZ t).symm,hB⟩
  obtain⟨x,hx⟩:=hz
  exact⟨x,fun⟨h,hh⟩=>hx h hh⟩
 ·rintro⟨D,g,rfl,hB⟩
  obtain⟨U,T,q,ya,uR⟩:=tP _ g.sK
  obtain⟨x,hx⟩:=g.zc
  exact⟨D.v,D.e,D.d,D.l,D.m,D.s,D.p,D.c,D.n,D.w,D.b,U,T,q,D.hp,D.hc,
   fun k i=>⟨D.hw k i,D.hs k i⟩,ya,uR,g.qj,⟨x,fun h hh=>hx ⟨h,hh⟩⟩,g.cB,
   fun _=>rfl,hB⟩
end aa.nA
namespace aa
open Set Topology
open scoped unitInterval
variable{V E X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
structure kD(a b:E→V)(X:Type*)[TopologicalSpace X]where
 pt:V→X
 sM:E→C(I,X)
 zero:∀e,sM e 0=pt (a e)
 one:∀e,sM e 1=pt (b e)
 jG:Function.Injective pt
 dA:∀e t i,sM e t=pt i→t=0∨t=1
 jP:∀e f s t,s≠0→s≠1→sM e s=sM f t→e=f∧s=t
 bk:∀x,(∃i,x=pt i)∨∃e t,x=sM e t
 closed:∀A:Set X,(∀e,IsClosed (sM e ⁻¹' A))→IsClosed A
namespace kD
variable{a b:E→V}(G:kD a b X)
lemma dT (p:V→Y)(q:E→C(I,Y))
  (zero:∀e,q e 0=p (a e))(one:∀e,q e 1=p (b e)):
  ∃f:C(X,Y),(∀i,f (G.pt i)=p i)∧∀e t,f (G.sM e t)=q e t:=by
 let d:V⊕E×I→X:=Sum.elim G.pt fun z=>G.sM z.1 z.2
 let u:V⊕E×I→Y:=Sum.elim p fun z=>q z.1 z.2
 have hd:Function.Surjective d:=by
  intro x
  rcases G.bk x with⟨i,rfl⟩|⟨e,t,rfl⟩
  ·exact⟨.inl i,rfl⟩
  ·exact⟨.inr ⟨e,t⟩,rfl⟩
 have ax (z i) (hz:d z=G.pt i):u z=p i:=by
  rcases z with j|⟨e,t⟩
  ·exact congrArg p (G.jG hz)
  rcases G.dA e t i hz with rfl|rfl
  ·exact(zero e).trans (congrArg p (G.jG ((G.zero e).symm.trans hz)))
  ·exact(one e).trans (congrArg p (G.jG ((G.one e).symm.trans hz)))
 have j1:Function.FactorsThrough u d:=by
  intro z w he
  by_cases h:∃i,d z=G.pt i
  ·obtain⟨i,hi⟩:=h
   exact(ax z i hi).trans (ax w i (he.symm.trans hi)).symm
  rcases z with i|⟨e,s⟩
  ·exact(h ⟨i,rfl⟩).elim
  rcases w with j|⟨f,t⟩
  ·exact(h ⟨j,he⟩).elim
  have wm:s≠0:=by rintro rfl;exact h ⟨_,G.zero e⟩
  have wq:s≠1:=by rintro rfl;exact h ⟨_,G.one e⟩
  obtain⟨rfl,rfl⟩:=G.jP e f s t wm wq he
  rfl
 choose r hr using hd
 let f:=u∘r
 have val (z):f (d z)=u z:=j1 (hr _)
 have hc:Continuous f:=by
  refine continuous_iff_isClosed.mpr fun S hs=>G.closed _ fun e=> ?_
  have he:G.sM e ⁻¹' (f ⁻¹' S)=q e ⁻¹' S:=by
   ext t
   change f (d (.inr (e,t)))∈S↔u (.inr (e,t))∈S
   rw[val]
  rw[he]
  exact hs.preimage (q e).continuous
 exact⟨⟨f,hc⟩,fun i=>val (.inl i),fun e t=>val (.inr (e,t))⟩
end kD
end aa
namespace aa.aC
open Set Topology
open scoped unitInterval
variable{X:Type u}[TopologicalSpace X][T2Space X][CWComplex (univ:Set X)]
lemma q5 (A : Set (aX X)) (h : ∀ e, IsClosed (aS e ⁻¹' A)) : IsClosed A := by
 let B:Set X:=Subtype.val '' A
 have hc:IsClosed B:=by
  refine CWComplex.isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell (subset_univ B) ?_
  intro n hn e
  by_cases h1:n=1
  ·subst n
   right
   rw[←lE,←image_preimage_eq_inter_range]
   have eq:((ab.Topology.cq (aX X)).comp (aS e)) ⁻¹' B=aS e ⁻¹' A:=by
    ext t
    change(aS e t).val∈B↔aS e t∈A
    exact⟨fun⟨y,hy,he⟩=>Set.mem_of_eq_of_mem (show aS e t=y from(Subtype.ext he).symm) hy,
          fun ht=>⟨_,ht,rfl⟩⟩
   rw[eq]
   exact((h e).isCompact.image (ContinuousMap.continuous _)).isClosed
  ·left
   have ht:(2:ℕ∞)≤n:=by exact_mod_cast(show 2≤n by omega)
   exact Disjoint.mono_left (image_subset_iff.mpr fun y _=>y.property)
    (RelCWComplex.disjoint_skeletonLT_openCell (j:=e) ht)
 simpa only[B,preimage_image_eq _ Subtype.val_injective]using hc.preimage
  (continuous_subtype_val (p:=fun x=>x∈aX X))
lemma ch:Function.Injective (point (X:=X)):=by
 intro v w he
 have gL (i:aI X):(point i).val∈RelCWComplex.openCell (C:=(univ:Set X)) 0 i:=
  RelCWComplex.map_zero_mem_openCell (C:=(univ:Set X)) 0 i
 have eq:=RelCWComplex.eq_of_not_disjoint_openCell
  (C:=(univ:Set X)) (Set.not_disjoint_iff.mpr
    ⟨(point v).val,gL v,Set.mem_of_eq_of_mem (congrArg Subtype.val he) (gL w)⟩)
 exact eq_of_heq (Sigma.mk.inj eq).2
def uL(X:Type u)[TopologicalSpace X][T2Space X][CWComplex (univ:Set X)]:
  kD (left (X:=X)) (right (X:=X)) (aX X) where
 pt:=point
 sM:=aS
 zero:=pX
 one:=rO
 jG:=ch
 dA:=fW
 jP e f s t hs ht:=jA e f s t (not_or.mpr ⟨hs,ht⟩)
 bk:=bk
 closed:=q5
end aa.aC
namespace aa.nA
open Topology unitInterval ab.Topology ab.ba
open cC.ah.aN cC.ah.aL
open ab.Topology.aY.SI
namespace kl
variable(D:kl)
lemma yW:∃f:C(D.qb,D.wX),
  ∀x,f (.mk _ x)= .mk _ (x.map 0 (.map (.map D.p id) (.map D.c id))):=by
 let g:kO D.v D.e D.d→kO 1 D.l D.m:=fun x=>x.map 0 (.map (.map D.p id) (.map D.c id))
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
end kl
namespace q6
variable{m:ak.{0}}(P:m.al)
def o(m:ak.{0})(a:Fin m.a1):Bool:= !(m.X.ao (m.X.aD (a,true))).2
lemma pg(a:Fin m.a1)(β:Bool):
  m.X.ai (m.X.aD (a,β))=m.X.ai (m.X.aD (a,true)):=by
 cases β
 ·rw[show m.X.aD (a,false)=_ from m.aj.aM a true]
  unfold aT.dG aT.ai
  rw[m.X.ao.apply_symm_apply]
 ·rfl
lemma t7(a:Fin m.a1)(β:Bool):
  (!(m.X.ao (m.X.aD (a,β))).2)=(β==o m a):=by
 unfold o
 cases β
 ·rw[show m.X.aD (a,false)=_ from m.aj.aM a true]
  unfold aT.dG
  rw[m.X.ao.apply_symm_apply]
  cases (m.X.ao (m.X.aD (a,true))).2<;>rfl
 ·cases (m.X.ao (m.X.aD (a,true))).2<;>rfl
def aW(j:Fin m.aR):List (Fin m.af):=(P.b3.af j).reverse
def qf(j:Fin m.aR)(i:Fin (aW P j).length):Fin m.af:=(aW P j)[i]
lemma split(j:Fin m.aR)(i:Fin (aW P j).length):
  ∃u v,P.b3.af j=u++qf P j i::v∧v.length=i:=by
 refine⟨((aW P j).drop (i+1)).reverse,((aW P j).take i).reverse,?_,?_⟩
 ·have h:aW P j=(aW P j).take i++qf P j i::(aW P j).drop (i+1):=by
   unfold qf
   rw[Fin.getElem_fin,List.getElem_cons_drop,List.take_append_drop]
  have h':=congrArg List.reverse h
  unfold aW at h'⊢
  rw[List.reverse_reverse]at h'
  simpa using h'
 ·rw[List.length_reverse,List.length_take]
  exact min_eq_left i.2.le
lemma iX(j:Fin m.aR)(i):m.X.aw (qf P j i)=j:=by
 obtain⟨u,v,h,_⟩:=split P j i
 exact(P.b3.aw j _).mp (by simp[h])
lemma oX(j:Fin m.aR)(p:Fin m.af)(u v)
  (h:P.b3.af j=u++p::v)(i:Fin (aW P j).length)(hi:v.length=i):
  qf P j i=p:=by
 have hw:aW P j=v.reverse++p::u.reverse:=by unfold aW;rw[h];simp
 unfold qf
 apply Option.some.inj
 refine(List.getElem?_eq_getElem i.2).symm.trans ((congrArg (·[(i:ℕ)]?) hw).trans ?_)
 rw[List.getElem?_append_right (by simp[hi])]
 simp[hi]
lemma wG(j:Fin m.aR)(i:Fin (aW P j).length):
  m.W.next (qf P j i)=qf P j (finRotate _ i):=by
 obtain⟨u,v,h,hv⟩:=split P j i
 have hl:u.length+(v.length+1)=(aW P j).length:=by
  unfold aW;rw[h];simp;omega
 refine Eq.symm ?_
 rcases P.bD.iQ j _ u v h with⟨x,hx⟩|⟨hu,x,hx⟩
 ·have xN:=congrArg List.length hx
  simp only[List.length_append,List.length_cons,List.length_nil]at xN
  refine oX P j _ x (qf P j i::v) (h.trans (by rw[hx,List.append_assoc];rfl)) _ ?_
  rw[q4,if_neg (by omega),List.length_cons,hv]
 ·subst hu
  refine oX P j _ x [] (h.trans hx) _ ?_
  rw[q4,if_pos (by simp only[List.length_nil]at hl;omega)]
  rfl
def cj:(Σ j,Fin (aW P j).length)≃Fin m.af:=
 Equiv.ofBijective (fun q=>qf P q.1 q.2) (by
  constructor
  ·rintro⟨j,i⟩ ⟨j',i'⟩ h
   change qf P j i=qf P j' i' at h
   obtain rfl:j=j':=by rw[←iX P j i,h,iX]
   have hn:(aW P j).Nodup:=List.nodup_reverse.mpr (P.b3.unique j)
   exact congrArg (Sigma.mk j) (Fin.ext ((hn.getElem_inj_iff).mp h))
  ·intro p
   obtain⟨u,v,h⟩:=List.append_of_mem ((P.b3.aw _ p).mpr rfl)
   have hl:v.length<(aW P (m.X.aw p)).length:=by
    unfold aW;rw[h];simp
   exact⟨⟨_,⟨v.length,hl⟩⟩,oX P _ p u v h _ rfl⟩)
def cell(m:ak.{0}):(Σ j,Fin (m.X.k j))≃Fin (∑j,m.X.k j):=finSigmaFinEquiv
def lift(k:Fin (∑j,m.X.k j))(i:Fin (aW P ((cell m).symm k).1).length):m.pz:=
 m.aj.bL (qf P _ i) ((cell m).symm k).2
lemma q7(k:Fin (∑j,m.X.k j))(i:Fin (aW P ((cell m).symm k).1).length):
  (((cell m).symm k).2:ℕ)< m.X.k (m.X.aw (qf P _ i)):=by
 rw[iX]
 exact((cell m).symm k).2.2
def a2(m:ak.{0})(a:Fin m.a1×Bool):Fin m.aJ:=
 m.X.aI (a.1,xor a.2 (o m a.1))
def rp(j:Fin m.aR)(i:Fin (aW P j).length):Fin m.aA×Bool:=
 (m.X.ai (m.W.au (qf P j i)),!(m.X.ao (m.W.au (qf P j i))).2)
def fD(k:Fin (∑j,m.X.k j))(i:Fin (aW P ((cell m).symm k).1).length):
  Fin m.a1×Bool:=
 ((lift P k i).1,(lift P k i).2==o m (lift P k i).1)
def pq(P:m.al)(e:Fin m.a1):kl where
 v:=m.aJ
 e:=m.a1
 d:=∑j,m.X.k j
 l:=m.aA
 m:=m.aR
 s:=a2 m
 p a:=m.X.ai (m.X.aD (a,true))
 c k:=((cell m).symm k).1
 n j:=(aW P j).length
 w:=rp P
 b:=fD P
 hp:=P.fy e
 hc j:=⟨cell m ⟨j,⟨0,m.cj j⟩⟩,
  congrArg Sigma.fst ((cell m).symm_apply_apply (⟨j,⟨0,m.cj j⟩⟩:Σ j,Fin (m.X.k j)))⟩
 hw k i:=by
  have h:=m.aj.dc _ _ (q7 P k i)
  unfold rp
  rw[←h]
  exact Prod.ext (pg _ _) (t7 _ _)
 hs k i:=by
  have h:=m.aj.gX _ _ (q7 P k i)
  rw[wG]at h
  have e1 (a:m.pz):xor (a.2==o m a.1) (o m a.1)= !a.2:=by
   cases a.2<;>cases o m a.1<;>rfl
  have e2 (a:m.pz):xor (!(a.2==o m a.1)) (o m a.1)=a.2:=by
   cases a.2<;>cases o m a.1<;>rfl
  unfold a2 fD
  dsimp only
  rw[e1,e2]
  exact h
 hn j h:=P.et j (by
  unfold aW at h
  exact List.eq_nil_of_length_eq_zero ((List.length_reverse).symm.trans h))
variable(e:Fin m.a1)
def up:kO m.aJ m.a1 (∑j,m.X.k j)→m.a2.ag
 | .inl i=>m.eU i
 | .inr (.inl (a,t))=>m.a6 P.a2.edge (a,o m a) t
 | .inr (.inr (k,t,u))=>m.bC (P.face ((cell m).symm k)) (aK.aB t u)
lemma qg(a:Fin m.a1)(β:Bool)(t:I):
  m.a6 P.a2.edge (a,!β) (σ t)=m.a6 P.a2.edge (a,β) t:=by
 rw[←P.eu,←P.eu]
 unfold ak.al.cv
 cases β<;>simp
lemma qh(a:m.pz)(r:I):
  m.a6 P.a2.edge (a.1,o m a.1) (bif a.2==o m a.1 then r else σ r)=
   m.a6 P.a2.edge a r:=by
 obtain⟨a,β⟩:=a
 by_cases h:β=o m a
 ·subst h
  simp
 ·rw[show o m a= !β by revert h;cases β<;>cases o m a<;>simp]
  have:(β== !β)=false:=by cases β<;>rfl
  simp only[this,cond_false]
  exact qg P a β r
lemma nB(k:Fin (∑j,m.X.k j))(i:Fin (aW P ((cell m).symm k).1).length)(r t:I)
  (h:(t*(aW P ((cell m).symm k).1).length:ℝ)=i+r):
  m.bC (P.face ((cell m).symm k)) (aK.aB t 0)=m.a6 P.a2.edge (lift P k i) r:=by
 obtain⟨u,v,hw,hv⟩:=split P _ i
 refine P.a3 _ _ _ u v hw r t ?_
 rw[hv,←h]
 unfold aW
 rw[List.length_reverse]
lemma mC (j):Continuous (m.bC j):=
 ((bc (X:=m.a2.ag) 2 m.a2.pj).an j).continuous
lemma iA:Continuous (up P):=by
 refine continuous_sum_dom.mpr ⟨continuous_of_discreteTopology,continuous_sum_dom.mpr ⟨?_,?_⟩⟩
 ·exact continuous_prod_of_discrete_left.mpr fun a=>(m.a6 P.a2.edge (a,o m a)).continuous
 ·exact continuous_prod_of_discrete_left.mpr fun a=>
   (mC _).comp kl.fC
lemma tO(x y)(h:wF m.aJ m.a1 (∑j,m.X.k j) (a2 m)
  (fun k=>(aW P ((cell m).symm k).1).length) (fD P) x y):up P x=up P y:=by
 rcases h with⟨a,_|_,rfl,rfl⟩|⟨k,t,u,rfl,⟨h,rfl⟩|⟨rfl,i,r,h,rfl⟩⟩
 ·refine(P.a2.dx (a,o m a)).trans ?_
  change _=m.eU (m.X.aI (a,xor false (o m a)))
  rw[Bool.false_xor]
 ·change m.a6 P.a2.edge (a,o m a) 1=m.eU (m.X.aI (a,xor true (o m a)))
  rw[Bool.true_xor,←P.a2.dx,←qg P a (o m a) 1,unitInterval.symm_one]
 ·exact P.bV _ t u h
 ·exact(nB P k i r t h).trans (qh P _ r).symm
lemma down:∃g:C(m.a2.ag,(pq P e).qb),∀x,g (up P x)=Quot.mk _ x:=by
 let D:=pq P e
 have hq:Continuous (Quot.mk (wF D.v D.e D.d D.s (D.n∘D.c) D.b)):=continuous_quot_mk
 let G:=aC.uL m.a2.ag
 have bh (a:Fin m.a1) (β:Bool):aC.aS (X:=m.a2.ag) (P.a2.edge a)
   (if β then 0 else 1)=aC.point (X:=m.a2.ag) (m.ed (m.X.aI (a,β))):=by
  apply Subtype.ext
  refine Eq.trans ?_ (P.a2.dx (a,β))
  rw[←P.eu]
  unfold ak.al.cv
  cases β<;>simp
 let q (a:Fin m.a1):C(I,D.qb):=
  ⟨fun t=>Quot.mk _ (.inr (.inl (a,bif o m a then t else σ t))),hq.comp (by
    cases o m a<;>simp only[cond_true,cond_false]<;>fun_prop)⟩
 have qz (a:Fin m.a1) (β:Bool):
   q a (if β then 0 else 1)=Quot.mk _ (.inl (m.X.aI (a,β))):=by
  refine(congrArg (Quot.mk _) ?_).trans
   ((Quot.sound (.inl ⟨a,xor β (o m a),rfl,rfl⟩)).trans (congrArg (Quot.mk _) ?_))
  ·change(Sum.inr (.inl (a,_)):kO D.v D.e D.d)=_
   cases β<;>cases o m a<;>simp
  ·change(Sum.inl (m.X.aI (a,xor (xor β (o m a)) (o m a))):kO D.v D.e D.d)=_
   rw[Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
 obtain⟨g0,h0,hp⟩:=G.dT (Y:=D.qb) (fun i=>Quot.mk _ (.inl (m.ed.symm i)))
  (fun a=>q (P.a2.edge.symm a))
  (fun a=>by
    obtain⟨a,rfl⟩:=P.a2.edge.surjective a
    have h:=(bh a true).symm.trans (G.zero (P.a2.edge a))
    rw[←G.jG h,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact qz a true)
  (fun a=>by
    obtain⟨a,rfl⟩:=P.a2.edge.surjective a
    have h:=(bh a false).symm.trans (G.one (P.a2.edge a))
    rw[←G.jG h,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact qz a false)
 have hw (a:m.pz) (r:I):g0 (P.cv a r)=
   Quot.mk _ (.inr (.inl (a.1,bif a.2==o m a.1 then r else σ r))):=by
  refine(hp (P.a2.edge a.1) _).trans ?_
  rw[Equiv.symm_apply_apply]
  refine congrArg (fun z:I=>Quot.mk (wF D.v D.e D.d D.s (D.n∘D.c) D.b)
   (Sum.inr (Sum.inl (a.1,z)))) ?_
  cases a.2<;>cases o m a.1<;>simp
 let A:=bc (X:=m.a2.ag) 2 m.a2.pj
 have vA (k:Fin D.d) (t:I) (y:aC.aX m.a2.ag)
   (hy:y.val=m.bC (P.face ((cell m).symm k)) (aK.aB t 0)):
   Quot.mk _ (.inr (.inr (k,t,0)))=g0 y:=by
  obtain⟨i,r,h⟩:=gZ (D.hn (D.c k)) t
  rw[show y=P.cv (lift P k i) r from
   Subtype.ext (hy.trans ((nB P k i r t h).trans (P.eu _ _).symm)),hw]
  exact Quot.sound (.inr ⟨k,t,0,rfl,.inr ⟨rfl,i,r,h,rfl⟩⟩)
 obtain⟨g,h1,h2⟩:=dB.dT A g0
  (fun k=>⟨fun z=>Quot.mk _ (.inr (.inr (cell m (P.face.symm k),aK.U z,aK.Vt z))),
    hq.comp (continuous_inr.comp (continuous_inr.comp (continuous_const.prodMk
     (aK.ec.prodMk aK.da))))⟩) (by
  intro k z hz
  have hk:m.bC (P.face ((cell m).symm (cell m (P.face.symm k))))=m.bC k:=by
   rw[Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  rcases aK.bz z hz with h|h
  ·change(Quot.mk _ (.inr (.inr (cell m (P.face.symm k),aK.U z,aK.Vt z))):D.qb)=_
   rw[h]
   refine vA _ _ _ ?_
   rw[hk,←h,aK.bg]
   rfl
  ·refine(Quot.sound (.inr ⟨_,_,_,rfl,.inl ⟨h,rfl⟩⟩)).trans (vA _ 0 _ ?_)
   rw[←P.bV _ _ _ h,hk,aK.bg]
   rfl)
 refine⟨g,?_⟩
 rintro(i|⟨a,t⟩|⟨k,t,u⟩)
 ·refine(h1 (aC.point (X:=m.a2.ag) (m.ed i))).trans ((h0 _).trans ?_)
  rw[Equiv.symm_apply_apply]
  rfl
 ·change g (m.a6 P.a2.edge (a,o m a) t)=_
  rw[←P.eu]
  refine(h1 _).trans ((hw _ _).trans ?_)
  rw[beq_self_eq_true]
  rfl
 ·refine(h2 _ _).trans ?_
  change(Quot.mk _ (.inr (.inr (cell m (P.face.symm (P.face ((cell m).symm k))),
   aK.U (aK.aB t u),aK.Vt (aK.aB t u)))):D.qb)=_
  rw[cu.cm,cu.er,Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  rfl
lemma f4:Function.Surjective (up P):=by
 intro x
 obtain⟨y|⟨k,z⟩,rfl⟩:=
  (bc (X:=m.a2.ag) 2 m.a2.pj).aQ.surjective x
 ·rcases aC.bk y with⟨i,rfl⟩|⟨a,t,rfl⟩
  ·obtain⟨i,rfl⟩:=m.ed.surjective i
   exact⟨.inl i,rfl⟩
  ·obtain⟨a,rfl⟩:=P.a2.edge.surjective a
   refine⟨.inr (.inl (a,bif true==o m a then t else σ t)),?_⟩
   exact qh P (a,true) t
 ·obtain⟨j,rfl⟩:=P.face.surjective k
  refine⟨.inr (.inr (cell m j,aK.U z,aK.Vt z)),?_⟩
  change m.bC (P.face ((cell m).symm (cell m j))) (aK.aB (aK.U z) (aK.Vt z))=_
  rw[aK.bg,Equiv.symm_apply_apply]
  rfl
lemma pV:∃h:(pq P e).qb≃ₜ m.a2.ag,∀x,h (Quot.mk _ x)=up P x:=by
 obtain⟨g,hg⟩:=down P e
 let a:(pq P e).qb→m.a2.ag:=Quot.lift (up P) (tO P)
 have ha:Continuous a:=continuous_quot_lift _ (iA P)
 refine⟨⟨⟨a,g,?_,?_⟩,ha,g.continuous⟩,fun _=>rfl⟩
 ·rintro⟨x⟩
  exact hg x
 ·intro y
  obtain⟨x,rfl⟩:=f4 P y
  exact congrArg a (hg x)
def yc:kO 1 m.aA m.aR→m.b3.ag
 | .inl _=>P.b3.bJ.pt.val
 | .inr (.inl (a,t))=>(P.b3.bJ.b.edge a (σ t)).val
 | .inr (.inr (j,t,u))=>P.b3.aj.an j (aK.aB t u)
lemma wH(x y)
  (h:wF 1 m.aA m.aR 0 (fun j=>(aW P j).length) (rp P) x y):
  yc P x=yc P y:=by
 rcases h with⟨a,_|_,rfl,rfl⟩|⟨j,t,u,rfl,⟨h,rfl⟩|⟨rfl,i,r,h,rfl⟩⟩
 ·exact congrArg Subtype.val (by simp:P.b3.bJ.b.edge a (σ 0)=_)
 ·exact congrArg Subtype.val (by simp:P.b3.bJ.b.edge a (σ 1)=_)
 ·exact(P.b3.bJ.bV j t u h).trans (P.b3.bJ.bV j 0 0 (.inl rfl)).symm
 ·obtain⟨u,v,hw,hv⟩:=split P j i
  have h1:=P.a3 j ⟨0,m.cj j⟩ _ u v hw r t (by
   rw[hv]
   refine Eq.trans ?_ h
   exact congrArg (fun n:ℕ=>(t*n:ℝ)) (List.length_reverse (as:=P.b3.af j)).symm)
  refine(P.lu ⟨j,⟨0,m.cj j⟩⟩ _).symm.trans ((congrArg m.f h1).trans ?_)
  rw[P.a2.bA,m.aj.dc _ _ (by rw[iX];exact m.cj j),P.bQ]
  refine congrArg (fun z=>(P.b3.bJ.b.edge _ z).val) ?_
  change _=σ (bif !(m.X.ao (m.W.au (qf P j i))).2 then r else σ r)
  cases (m.X.ao (m.W.au (qf P j i))).2<;>simp
lemma target:∃g:C(Q 1 m.aA m.aR 0 (fun j=>(aW P j).length) (rp P),
  m.b3.ag),∀x,g (Quot.mk _ x)=yc P x:=by
 refine⟨⟨Quot.lift (yc P) (wH P),continuous_quot_lift _ ?_⟩,fun _=>rfl⟩
 refine continuous_sum_dom.mpr ⟨continuous_const,continuous_sum_dom.mpr ⟨?_,?_⟩⟩
 ·exact continuous_prod_of_discrete_left.mpr fun a:Fin m.aA=>
   continuous_subtype_val.comp ((P.b3.bJ.b.edge a).continuous.comp continuous_symm)
 ·exact continuous_prod_of_discrete_left.mpr fun a:Fin m.aR=>
   (P.b3.aj.an a).continuous.comp kl.fC
lemma eg(j:Fin m.aR):
  (FreeGroup.mk (List.ofFn (rp P j)))⁻¹=
    bH m.X ((P.b3.af j).map m.W.au):=by
 have h:List.ofFn (rp P j)=(aW P j).map
   fun p=>(m.X.ai (m.W.au p),!(m.X.ao (m.W.au p)).2):=by
  refine Eq.trans ?_ (congrArg _ (List.ofFn_getElem (xs:=aW P j)))
  rw[List.map_ofFn]
  rfl
 rw[h,FreeGroup.inv_mk]
 unfold aW bH FreeGroup.invRev
 rw[←List.map_reverse,←List.map_reverse,List.reverse_reverse,List.map_map,List.map_map]
 induction P.b3.af j with
 | nil=>rfl
 | cons a l ih=>
  rw[List.map_cons,List.map_cons,List.prod_cons,←ih]
  unfold bQ
  simp only[Function.comp_apply,Bool.not_not]
  change FreeGroup.mk ([_]++_)=_
  rw[←FreeGroup.mul_mk]
  congr 1
  cases (m.X.ao (m.W.au a)).2<;>rfl
lemma lX (z : m.wU) (cB : m.bI) : (pq P e).sG := by
 obtain⟨h,hh⟩:=pV P e
 obtain⟨g,hg⟩:∃g:C((pq P e).wX,m.b3.ag),∀x,g (Quot.mk _ x)=yc P x:=
  target P
 obtain⟨f,hf⟩:=(pq P e).yW
 have:=m.sc
 refine⟨?_,h.symm.surjective.connectedSpace h.symm.continuous,?_,f,fun hn=>cB ?_,hf⟩
 ·have h:bd.{0} (fun j=>(FreeGroup.mk (List.ofFn (rp P j)))⁻¹):=by
   rw[funext (eg P)]
   exact P.b3.cU
  exact h
 ·obtain⟨x,hx⟩:=z
  exact⟨h.symm x,eA h.symm.toHomotopyEquiv x hx⟩
 ·have xx:m.f=(g.comp f).comp ⟨h.symm,h.symm.continuous⟩:=by
   refine ContinuousMap.ext fun y=> ?_
   obtain⟨x,rfl⟩:=h.surjective y
   change _=g (f (h.symm (h x)))
   rw[h.symm_apply_apply]
   obtain⟨x⟩:=x
   rw[hh,hf,hg]
   rcases x with i|⟨a,t⟩|⟨k,t,u⟩
   ·exact P.mi cB i
   ·refine (P.a2.bA (a,o m a) t).trans ((P.bQ _ _).trans ?_)
    have hd:=t7 (m:=m) a (o m a)
    rw[beq_self_eq_true,Bool.not_eq_true']at hd
    have xx:∀(l:Fin m.aA) (β:Bool),l=m.X.ai (m.X.aD (a,true))→
           β=false→(P.b3.bJ.b.edge l (if β then t else σ t)).val=
            (P.b3.bJ.b.edge (m.X.ai (m.X.aD (a,true))) (σ t)).val:=by
          rintro _ _ rfl rfl
          rfl
    exact xx _ _ (pg a _) hd
   ·exact P.lu _ _
  rw[xx]
  exact(hn.comp_right g).comp_left _
lemma vJ:Nonempty ((pq P e).qd m):=⟨{
 edge:= .refl _
 ed:= .refl _
 ai:= .refl _
 face:= .refl _
 cj:=cj P
 k j:=by
  refine Eq.trans ?_ (Nat.card_congr ((cell m).subtypeEquiv
   (p:=fun x:(Σ j,Fin (m.X.k j))=>x.1=j)
   (q:=fun k=>((cell m).symm k).1=j) fun x=>by rw[Equiv.symm_apply_apply]))
  rw[Nat.card_congr (Equiv.sigmaSubtype (β:=fun j=>Fin (m.X.k j)) j),Nat.card_fin]
  rfl
 aw q:=iX P q.1 q.2
 cf _:=rfl
 uK a := by
  refine(m.aj.j3 _).symm.trans ⟨?_,?_⟩
  ·rintro⟨p,t,ht,he⟩
   obtain⟨⟨j,i⟩,rfl⟩:=(cj P).surjective p
   have uP:t< m.X.k j:=lt_of_lt_of_eq ht (congrArg m.X.k (iX P j i))
   have xx:∀q:Σ j,Fin (m.X.k j),q=⟨j,⟨t,uP⟩⟩→∃i':Fin (aW P q.1).length,
         (m.aj.bL (qf P q.1 i') q.2).1=a:=by
    rintro _ rfl
    exact⟨i,he⟩
   exact⟨cell m ⟨j,⟨t,uP⟩⟩,xx _ (Equiv.symm_apply_apply _ _)⟩
  ·rintro⟨k,i,rfl⟩
   exact⟨qf P _ i,_,q7 P k i,rfl⟩
 vH:=o m
 aI a β:=by
  change _=m.X.aI (a,xor (xor β (o m a)) (o m a))
  rw[Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  rfl}⟩
end q6
lemma wI{m:ak.{0}}(P:m.al)(z:m.wU)(cB:m.bI):
  ∃D:kl,D.sG∧Nonempty (D.qd m):=by
 obtain⟨v⟩:=m.je
 obtain⟨a,_⟩:=m.iN cB v
 exact⟨_,q6.lX P a.1 z cB,q6.vJ P a.1⟩
end aa.nA
namespace aa.nA
open Finset Topology unitInterval ab.Topology ab.ba
lemma qi(m:ak.{0}):m.cn 0=m.cn 1:=by
 have h (a:Fin m.aA):m.X.af a 0=m.X.af a 1:=
  filter_congr fun p _=>⟨fun _=>m.cj _,fun _=>Nat.zero_le _⟩
 change((∑a,(m.X.af a 0).card,∑a,dQ (m.X.af a 0).card):ℕ×ℕ)=
  (∑a,(m.X.af a 1).card,∑a,dQ (m.X.af a 1).card)
 simp only[h]
lemma ph(m:ak.{0}){r:ℕ}(hr:m.bZ<r):(m.cn r).1=0:=by
 change∑a,(m.X.af a r).card=0
 exact sum_eq_zero fun a _=>card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p _ h=>
  not_le_of_gt hr (h.trans (m.bound (m.X.aw p))))
lemma uM(m:ak.{0})(h:0< m.bZ):0<(m.cn m.bZ).1:=by
 have ne:(univ:Finset (Fin m.aR)).Nonempty:=by
  by_contra hn
  rw[not_nonempty_iff_eq_empty]at hn
  unfold ak.bZ at h
  rw[hn]at h
  exact lt_irrefl _ h
 obtain⟨j,_,hj⟩:=exists_mem_eq_sup univ ne m.X.k
 obtain⟨p,hp⟩:=m.W.bq j
 have:p∈m.X.af (m.X.ai (m.W.au p)) m.bZ:=
  mem_filter.mpr ⟨(m.W.bS _ _).mpr rfl,by rw[hp];exact hj.le⟩
 exact(card_pos.mpr ⟨p,this⟩).trans_le
  (single_le_sum (f:=fun a=>(m.X.af a m.bZ).card) (fun _ _=>Nat.zero_le _)
    (mem_univ (m.X.ai (m.W.au p))))
lemma none(yX:∀D:kl,D.sG→D.vG∨D.mB→
  ∃D':kl,D'.sG∧∃t,(∀r>t,D'.Z r=D.Z r)∧(D'.Z t).1<(D.Z t).1)
  (D:kl)(g:D.sG):False:=by
 obtain⟨m,hm,_⟩:=g.t6
 obtain⟨n,hn,yY⟩:=oE ak.gz.{0} ⟨m,hm⟩
  ak.cn ak.bZ (fun n _=>px n.X)
 obtain⟨⟨P⟩,z,cB⟩:=hn
 obtain⟨E,gE,⟨M⟩⟩:=wI P z cB
 have hV:¬(E.vG∨E.mB):=by
  intro h
  obtain⟨E',g',t,eq,lt⟩:=yX E gE h
  obtain⟨m',zY,⟨M'⟩⟩:=g'.t6
  rw[M.vD,M'.vD]at eq lt
  have t0:1≤t:=by
   by_contra ht
   obtain rfl:t=0:=by omega
   rw[qi,qi,eq 1 one_pos]at lt
   exact lt_irrefl _ lt
  have t1:t≤n.bZ:=by
   by_contra ht
   rw[ph n (not_le.mp ht)]at lt
   exact Nat.not_lt_zero _ lt
  have le:m'.bZ≤n.bZ:=by
   by_contra ht
   have ht:=not_le.mp ht
   have hh:=uM m' ((Nat.zero_le _).trans_lt ht)
   rw[eq _ (t1.trans_lt ht),ph n ht]at hh
   exact lt_irrefl _ hh
  exact yY _ ⟨m',⟨zY,le⟩,rfl⟩ ⟨t,mem_Icc.mpr ⟨t0,t1⟩,fun r _ hr=>eq r hr,.inl lt⟩
 have uQ:=P.rb z cB yY
 refine n.X.i6 n.W n.gG (ak.al.pa uQ)
  n.bound ?_ uQ (P.wD z cB yY) ?_
 ·intro F L ne hs eq
  exact hV (.inr (M.vI.mpr ⟨F,L,ne,hs,eq⟩))
 ·by_contra h
  exact hV (.inl (M.wt.mpr h))
lemma uN:OMA.R_wp_whitehead_conjecture_R2.H3:=by
 intro yX z hz
 obtain⟨D,g,_⟩:=(m5 False z).mp hz
 refine none (fun D g h=> ?_) D g
 obtain⟨y,t,hy,h1,h2⟩:=yX D.Z ((m5 True _).mpr ⟨D,g,rfl,fun _=>h⟩)
 obtain⟨D',g',rfl,_⟩:=(m5 False y).mp hy
 exact⟨D',g',t,h1,h2⟩
end aa.nA
theorem OMA.solution:OMA.R_wp_whitehead_conjecture_R2.H3:=aa.nA.uN
