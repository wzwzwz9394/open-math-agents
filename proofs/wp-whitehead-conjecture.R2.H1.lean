import OMAReductions.R_wp_whitehead_conjecture_R2
/-
Credit: @GusEllerm for this adaptation, https://github.com/GusEllerm

Adapted from the Lean formalization by Vasily Ionin of a proof of Whitehead's asphericity conjecture,
https://github.com/madoka-wizard/whitehead-conjecture at commit 1aae4aa7968e74661330b5635e371ce66493bca1,
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Paper: Laurent Bartholdi, Vasily Ionin, Artem Kuzminskiy, Roman Mikhailov, arXiv:2612.22493.
Contains code from OpenAI Math, https://github.com/openai/math at commit 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache License, Version 2.0: the parts in the namespace OAI come from lean/OAI/GroupTheory/Kervaire, and some lemmas
in IdentitySystem (Whisker, Cap, OperatorShift, Alignment in the source) are adapted from the same files.
Changes: ported from Lean 4.36.0 to Lean 4.33.1 and the Mathlib used here (some lemma names and calls), cut into four steps,
the part needed for this step joined into one file with a short new proof that links it to the step's statement; comments and
unused declarations removed, local notation and instance attributes written out, names and spacing shortened by script to fit the size limit.
-/
noncomputable section
universe u v
namespace af
section
abbrev b1 (G:Type u) [Group G] (m:Nat):=
 Monoid.Coprod G (FreeGroup (Fin m))
variable{G:Type u}[Group G]{m:Nat}
def aQ(w:b1 G m)(j:Fin m):Int:=
 Multiplicative.toAdd
  (FreeGroup.lift (fun k:Fin m=>
    Multiplicative.ofAdd (if k=j then(1:Int)else 0))
    (Monoid.Coprod.snd w))
@[simp] lemma t4 (j : Fin m) :
  aQ (1:b1 G m) j=0:=by
 simp[aQ]
@[simp] lemma qH (x y : b1 G m) (j : Fin m) :
  aQ (x*y) j=aQ x j+aQ y j:=by
 simp[aQ]
@[simp] lemma qI (x : b1 G m) (j : Fin m) :
  aQ x⁻¹ j=-aQ x j:=by
 simp[aQ]
@[simp] lemma rv (g : G) (j : Fin m) :
  aQ (Monoid.Coprod.inl g:b1 G m) j=0:=by
 simp[aQ]
@[simp] lemma r6 (i j : Fin m) :
  aQ (Monoid.Coprod.inr (FreeGroup.of i):b1 G m) j=
   if i=j then 1 else 0:=by
 simp[aQ]
lemma pS(a x:b1 G m)(j:Fin m):
  aQ (a*x*a⁻¹) j=aQ x j:=by
 simp only[qH,qI]
 omega
def jI(w:Fin m ->b1 G m):Prop:=
 (forall i j:Fin m,aQ (w i) j=if i=j then 1 else 0) ->
 Function.Injective (fun g:G=>
  QuotientGroup.mk' (Subgroup.normalClosure (Set.range w))
   (Monoid.Coprod.inl g))
def kO(w:Fin m ->b1 G m):
  G→*(b1 G m⧸Subgroup.normalClosure (Set.range w)):=
 (QuotientGroup.mk' (Subgroup.normalClosure (Set.range w))).comp Monoid.Coprod.inl
lemma pT (w:Fin m ->b1 G m):
  Function.Injective (kO w)↔
   ∀g:G,Monoid.Coprod.inl g∈Subgroup.normalClosure (Set.range w)→ g=1:=by
 rw[←MonoidHom.ker_eq_bot_iff,eq_bot_iff]
 constructor
 ·intro h g hg
  apply h
  change QuotientGroup.mk _=1
  exact(QuotientGroup.eq_one_iff _).mpr hg
 ·intro h g hg
  change g=1
  apply h g
  change(QuotientGroup.mk (Monoid.Coprod.inl g):
   b1 G m⧸Subgroup.normalClosure (Set.range w))=1 at hg
  exact(QuotientGroup.eq_one_iff _).mp hg
lemma oL(w:Fin m→b1 G m):
  jI w↔
   ((∀ i j, aQ (w i) j = if i = j then 1 else 0) →
     ∀g:G,Monoid.Coprod.inl g∈Subgroup.normalClosure (Set.range w)→ g=1):=by
 unfold jI
 rw[←pT]
 rfl
def ca{D:Type v}[Fintype D]
  (cU:D→Fin m)(a6:D→Int)(i:Fin m)(s:Int):Nat:=
 (Finset.univ.filter fun d=>cU d=i∧a6 d=s).card
lemma qJ{D:Type v}[Fintype D]
  (w:Fin m→b1 G m)(cU:D→Fin m)(a6:D→Int)
  (hs:∀d,a6 d=1∨a6 d=-1)
  (hw:∀i j,aQ (w i) j=if i=j then 1 else 0)
  (hz:∀j,∑d,a6 d*aQ (w (cU d)) j=0)
  (i:Fin m):
  ca cU a6 i 1=ca cU a6 i (-1):=by
 have uH (d:D):a6 d*aQ (w (cU d)) i=
   (if cU d=i∧a6 d=1 then 1 else 0) -
   (if cU d=i∧a6 d=-1 then 1 else 0):=by
  rw[hw]
  rcases hs d with h | h<;>by_cases he:cU d=i<;>simp[h,he]
 have h:=hz i
 simp only[uH,Finset.sum_sub_distrib,←Finset.sum_filter,Finset.sum_const,
  nsmul_eq_mul,mul_one,sub_eq_zero]at h
 exact Int.ofNat_inj.mp h
lemma qK{D:Type v}[Fintype D]
  (kP:Equiv.Perm D)(a:D→Int)(h:∀d,a (kP d)=-a d):
  ∑d,a d=0:=by
 have he:=Equiv.sum_comp kP a
 simp only[h,Finset.sum_neg_distrib]at he
 omega
end
end af
namespace af.aE
variable{G:Type u}[Group G]{m:ℕ}{D V:Type}
structure dn(G:Type u)(m:ℕ)where
 n:ℕ
 aU:Fin (n+1)→Fin m
 a6:Fin (n+1)→ℤ
 aR:Fin (n+1)→G
 iS:∀i,a6 i=1∨a6 i=-1
abbrev dn.gk (r:dn G m):=Fin (r.n+1)
def dn.next(r:dn G m)(i:r.gk):r.gk:=
 Fin.lastCases (motive:=fun _=>r.gk) 0 Fin.succ i
def dn.iq(r:dn G m)(i:r.gk):r.gk:=
 Fin.cases (motive:=fun _=>r.gk) (Fin.last r.n) Fin.castSucc i
def eb(aU:D→Fin m)(a6:D→ℤ)(aR:D→G)(l:List D):
  b1 G m:=
 (l.map fun d=>(Monoid.Coprod.inr (FreeGroup.of (aU d)):b1 G m)^a6 d*
   Monoid.Coprod.inl (aR d)).prod
def dn.eu(r:dn G m):b1 G m:=
 eb r.aU r.a6 r.aR (List.finRange (r.n+1))
lemma mO(dV:D→Fin m)(s:D→ℤ)(c:D→G)
  (hs:∀d,s d=1∨s d=-1)(l:List D)(j:Fin m):
  aQ (eb dV s c l) j=
   (l.map fun d=>if dV d=j then s d else 0).sum:=by
 induction l with
 | nil=>simp[eb]
 | cons d l ih=>
  unfold eb at*
  rcases hs d with hd | hd<;>by_cases h:dV d=j<;>simp[hd,h,ih]
lemma dn.lW(r:dn G m)(j:Fin m):
  aQ r.eu j=∑i:r.gk,if r.aU i=j then r.a6 i else 0:=by
 rw[eu,mO _ _ _ r.iS,←List.sum_toFinset _ (List.nodup_finRange _)]
 have h:(List.finRange (r.n+1)).toFinset=Finset.univ:=by
  ext i
  simp
 rw[h]
structure a1(G:Type u)(m:ℕ)(D:Type)where
 σ:Equiv.Perm D
 θ:Equiv.Perm D
 aU:D→Fin m
 a6:D→ℤ
 aR:D→G
 a2:∀d,θ (θ d)=d
 cF:∀d,aU (θ d)=aU d
 cn:∀d,a6 (θ d)=-a6 d
def bd(p:Equiv.Perm D):Setoid D:=
 Relation.EqvGen.setoid (fun d e=>p d=e)
def a1.bP(r:a1 G m D):Equiv.Perm D:=r.σ*r.θ
def a1.ag(r:a1 G m D):Setoid D:=bd r.σ⊔bd r.θ
def a1.cO(r:a1 G m D):Prop:=r.ag=⊤
def a1.ew(r:a1 G m D):Prop:=
 Nat.card (Quotient (bd r.σ))+Nat.card (Quotient (bd r.θ))+
  Nat.card (Quotient (bd r.bP))=Nat.card D+2*Nat.card (Quotient r.ag)
def a1.gX(r:a1 G m D)(d:D):ℕ→G
 | 0=>1
 | n+1=>r.aR (r.θ d)*r.gX (r.bP d) n
def a1.dx(r:a1 G m D)(d:D):Prop:=
 ∀n:ℕ,(r.bP^n) d=d→ r.gX d n=1
structure cG(aj:Fin m→dn G m)(V:Type)(r:a1 G m D)where
 cU:V→Fin m
 bA:V→ℤ
 cV:∀v,bA v=1∨bA v=-1
 bQ:(Σ v,(aj (cU v)).gk)↪D
 next:∀v i,r.σ (bQ ⟨v,i⟩)=bQ ⟨v,if bA v=1 then
  (aj (cU v)).next i else(aj (cU v)).iq i⟩
 aU:∀v i,r.aU (bQ ⟨v,i⟩)=(aj (cU v)).aU i
 a6:∀v i,r.a6 (bQ ⟨v,i⟩)=bA v*(aj (cU v)).a6 i
 b9:∀v i,r.aR (bQ ⟨v,i⟩)=if bA v=1 then
  (aj (cU v)).aR i else((aj (cU v)).aR ((aj (cU v)).iq i))⁻¹
structure au(aj:Fin m→dn G m)(D V:Type)where
 aa:a1 G m D
 ao:cG aj V aa
 gs:Function.Surjective ao.bQ
structure an(aj:Fin m→dn G m)(D V:Type)where
 aa:a1 G m D
 ao:cG aj V aa
 aB:D
 bS:List D
 iE:aa.θ aB=aB
 iF:(aB::bS).Nodup
 d4:(aB::(bS++[aB])).IsChain (fun d e=>aa.σ d=e)
 iS:∀d∈bS,aa.a6 d=1∨aa.a6 d=-1
 dg:∀a,ao.bQ a∉aB::bS
 gs:∀d,(∃a,ao.bQ a=d)∨d∈aB::bS∨
  (aa.σ d=d∧aa.θ d=d)
 a7:aa.ew
 a8:D→G
 c9:∀d,aa.aR d=
  a8 (aa.θ d)*(a8 (aa.σ d))⁻¹
variable{aj:Fin m→dn G m}
def an.dW(M:an aj D V):b1 G m:=
 Monoid.Coprod.inl (M.aa.aR M.aB)*
  eb M.aa.aU M.aa.a6 M.aa.aR M.bS
lemma an.rx(M:an aj D V)(h:M.bS=[]):
  M.dW=1:=by
 have tW:M.aa.σ M.aB=M.aB:=by simpa[h]using M.d4
 simp[dW,eb,h,M.c9,M.iE,tW]
lemma au.nw(C:au aj D V)(d:D):
  C.aa.a6 d=1∨C.aa.a6 d=-1:=by
 obtain⟨⟨v,i⟩,rfl⟩:=C.gs d
 rw[C.ao.a6]
 rcases C.ao.cV v with hv | hv<;>
  rcases (aj (C.ao.cU v)).iS i with hi | hi<;>simp[hv,hi]
def ja(aj:Fin m→dn G m):Prop:=
 ∀(D V:Type) [Fintype D] [Fintype V] (C:au aj D V),
  C.aa.cO→C.aa.ew→∀p:D,
     (∀d,¬bd C.aa.bP p d→C.aa.dx d)→C.aa.dx p
lemma au.sE[Fintype D][Fintype V](C:au aj D V)
  (hw:∀i j,aQ (aj i).eu j=if i=j then 1 else 0)(i:Fin m):
  ca C.ao.cU C.ao.bA i 1=ca C.ao.cU C.ao.bA i (-1):=by
 apply qJ (fun k=>(aj k).eu) C.ao.cU C.ao.bA C.ao.cV hw _ i
 intro j
 let a:D→ℤ:=fun d=>if C.aa.aU d=j then C.aa.a6 d else 0
 have wy:∀d,a (C.aa.θ d)=-a d:=by
  intro d
  by_cases hc:C.aa.aU d=j<;>simp[a,C.aa.cF,C.aa.cn,hc]
 let E:=Equiv.ofBijective C.ao.bQ ⟨C.ao.bQ.injective,C.gs⟩
 have he:=E.sum_comp a
 rw[Fintype.sum_sigma,qK _ _ wy]at he
 refine Eq.trans ?_ he
 apply Finset.sum_congr rfl
 intro v _
 rw[dn.lW,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro k _
 change _=if C.aa.aU (C.ao.bQ ⟨v,k⟩)=j then
  C.aa.a6 (C.ao.bQ ⟨v,k⟩)else 0
 rw[C.ao.aU,C.ao.a6]
 split<;>simp
end af.aE
namespace af.aE
variable{G:Type*}[Group G]{m:ℕ}{D V:Type}
private lemma pU[Finite D](f:Equiv.Perm D)(d:D):
  ∃n:ℕ,(f^(n+1)) d=d:=by
 by_contra hn
 have wc:∀a b:ℕ,a<b→(f^a) d≠(f^b) d:=by
  intro a b uI he
  have hb:b=a+(b-a-1+1):=by omega
  rw[hb,pow_add,Equiv.Perm.mul_apply]at he
  exact hn ⟨b-a-1,((f^a).injective he).symm⟩
 apply(Infinite.not_finite (α:=ℕ))
 apply Finite.of_injective (fun n:ℕ=>(f^n) d)
 intro a b he
 exact le_antisymm (le_of_not_gt (fun h=>wc b a h he.symm))
  (le_of_not_gt (fun h=>wc a b h he))
private lemma sO(f:Equiv.Perm D)(d:D)(n:ℕ):
  bd f d ((f^n) d):=by
 induction n with
 | zero=>exact(bd f).refl d
 | succ n ih=>
  rw[pow_succ',Equiv.Perm.mul_apply]
  exact(bd f).trans' ih (Relation.EqvGen.rel _ _ rfl)
lemma a1.lX(r:a1 G m D)(u:D→G)(q:D)
  (hu:∀d,d≠q→ r.aR (r.θ d)=u d*(u (r.bP d))⁻¹)
  (d:D)(n:ℕ)(tb:∀k:ℕ,k<n→(r.bP^k) d≠q):
  r.gX d n=u d*(u ((r.bP^n) d))⁻¹:=by
 induction n generalizing d with
 | zero=>simp[gX]
 | succ n ih=>
  have hd:d≠q:=tb 0 (Nat.zero_lt_succ n)
  have ht (k:ℕ) (hk:k<n):(r.bP^k) (r.bP d)≠q:=by
   simpa only[pow_succ,Equiv.Perm.mul_apply]using tb (k+1) (by omega)
  rw[gX,ih _ ht,hu d hd,pow_succ,Equiv.Perm.mul_apply,mul_assoc,
   inv_mul_cancel_left]
lemma au.oe[Fintype D][Fintype V]{aj:Fin m→dn G m}
  (C:au aj D V)(hb:ja aj)
  (hc:C.aa.cO)(hp:C.aa.ew)(u:D→G)(p:D)
  (hu:∀d,d≠p→C.aa.aR d=
    u (C.aa.θ d)*(u (C.aa.σ d))⁻¹):
  C.aa.aR p=u (C.aa.θ p)*(u (C.aa.σ p))⁻¹:=by
 classical
 let r:=C.aa
 let q:=r.θ p
 have hq:r.θ q=p:=r.a2 p
 have nZ:∀d,d≠q→ r.aR (r.θ d)=u d*(u (r.bP d))⁻¹:=by
  intro d hd
  have gU:r.θ d≠p:=fun h=>hd (r.θ.injective (h.trans hq.symm))
  exact(hu _ gU).trans (by change u (r.θ (r.θ d))*_=_;rw[r.a2];rfl)
 have sF:r.dx q:=by
  apply hb D V C hc hp q
  intro d wz n hn
  have ha (k:ℕ) (_:k<n):(r.bP^k) d≠q:=by
   intro he
   have h:=sO r.bP d k
   rw[he]at h
   exact wz ((bd r.bP).symm' h)
  change(r.bP^n) d=d at hn
  change r.gX d n=1
  rw[r.lX u q nZ d n ha,hn,mul_inv_cancel]
 have tc:=pU r.bP q
 let n:=Nat.find tc
 have hn:(r.bP^(n+1)) q=q:=Nat.find_spec tc
 have ha (k:ℕ) (hk:k<n):(r.bP^k) (r.bP q)≠q:=by
  simpa only[pow_succ,Equiv.Perm.mul_apply]using Nat.find_min tc hk
 have h:=sF _ hn
 rw[pow_succ,Equiv.Perm.mul_apply]at hn
 rw[a1.gX,r.lX u q nZ _ n ha,hn,hq]at h
 have he:r.bP q=r.σ p:=by rw[a1.bP,Equiv.Perm.mul_apply,hq]
 rw[he]at h
 simpa only[mul_inv_rev,inv_inv]using(eq_inv_iff_mul_eq_one.mpr h)
end af.aE
namespace af
section
open Monoid
variable{G:Type u}[Group G]{m:Nat}
inductive aM (w:Fin m→b1 G m):b1 G m→Prop where
 | pos (i:Fin m):aM w (w i)
 | neg (i:Fin m):aM w (w i)⁻¹
 | mul {x y}:aM w x→aM w y→aM w (x*y)
 | bl {x} (g:G):aM w x→
   aM w (Coprod.inl g*x*(Coprod.inl g)⁻¹)
 | bD {x} (j:Fin m):aM w x→
   aM w (Coprod.inr (FreeGroup.of j)*x*(Coprod.inr (FreeGroup.of j))⁻¹)
 | cb {x} (j:Fin m):aM w x→
   aM w ((Coprod.inr (FreeGroup.of j))⁻¹*x*Coprod.inr (FreeGroup.of j))
variable{w:Fin m→b1 G m}{x:b1 G m}
namespace aM
lemma inv(h:aM w x):aM w x⁻¹:=by
 induction h with
 | pos i=>exact neg i
 | neg i=>simpa only[inv_inv]using pos (w:=w) i
 | mul _ _ hx hy=>rw[mul_inv_rev];exact hy.mul hx
 | bl g _ ih=>
  simpa only[mul_inv_rev,inv_inv,mul_assoc]using ih.bl g
 | bD j _ ih=>
  simpa only[mul_inv_rev,inv_inv,mul_assoc]using ih.bD j
 | cb j _ ih=>
  simpa only[mul_inv_rev,inv_inv,mul_assoc]using ih.cb j
lemma wA(h:aM w x)(a:b1 G m):
  aM w (a*x*a⁻¹):=by
 induction a using Coprod.induction_on generalizing x with
 | inl g=>exact h.bl g
 | inr y=>
  induction y using FreeGroup.induction_on generalizing x with
  | C1=>simpa using h
  | of j=>exact h.bD j
  | inv_of j _=>simpa only[map_inv,inv_inv]using h.cb j
  | mul a b ha hb=>
   simpa only[map_mul,mul_inv_rev,mul_assoc]using ha (hb h)
 | mul a b ha hb=>
  simpa only[mul_inv_rev,mul_assoc]using ha (hb h)
lemma mem(h:aM w x):
  x∈Subgroup.normalClosure (Set.range w):=by
 let N:=Subgroup.normalClosure (Set.range w)
 have hc {y:b1 G m} (hy:y∈N) (a:b1 G m):a*y*a⁻¹∈N:=
  Subgroup.normalClosure_normal.conj_mem y hy a
 induction h with
 | pos i=>exact Subgroup.subset_normalClosure ⟨i,rfl⟩
 | neg i=>exact N.inv_mem (Subgroup.subset_normalClosure ⟨i,rfl⟩)
 | mul _ _ hx hy=>exact N.mul_mem hx hy
 | bl g _ ih=>exact hc ih (Coprod.inl g)
 | bD j _ ih=>exact hc ih (Coprod.inr (FreeGroup.of j))
 | cb j _ ih=>
  simpa only[inv_inv]using hc ih (Coprod.inr (FreeGroup.of j))⁻¹
end aM
lemma kn:
  x∈Subgroup.normalClosure (Set.range w)↔x=1∨aM w x:=by
 let H:Subgroup (b1 G m):={
  carrier:={y | y=1∨aM w y}
  one_mem':=Or.inl rfl
  mul_mem':=by
   rintro a b (rfl | ha) hb
   ·simpa only[one_mul]using hb
   ·rcases hb with rfl | hb
    ·rw[mul_one];exact Or.inr ha
    ·exact Or.inr (ha.mul hb)
  inv_mem':=by
   rintro a (rfl | ha)
   ·exact Or.inl inv_one
   ·exact Or.inr ha.inv}
 have:H.Normal:=by
  constructor
  rintro a (rfl | ha) b
  ·exact Or.inl (by simp)
  ·exact Or.inr (ha.wA b)
 constructor
 ·have s8:Subgroup.normalClosure (Set.range w)≤H:=by
   apply Subgroup.normalClosure_le_normal
   rintro _ ⟨i,rfl⟩
   exact Or.inr (.pos i)
  exact fun h=>s8 h
 ·rintro(rfl | h)
  ·exact Subgroup.one_mem _
  ·exact h.mem
lemma gY(w:Fin m→b1 G m):
  jI w↔
   ((∀ i j, aQ (w i) j = if i = j then 1 else 0) →
     ∀g:G,aM w (Coprod.inl g)→ g=1):=by
 rw[oL]
 constructor
 ·exact fun h hw g hg=>h hw g hg.mem
 ·intro h hw g hg
  rcases kn.mp hg with he | hp
  ·simpa using congrArg (Coprod.fst:b1 G m→*G) he
  ·exact h hw g hp
end
end af
namespace af.ry
open Monoid Multiplicative
variable{G D:Type*}[Group G]{m:ℕ}
abbrev l7 (G:Type*):=G×Multiplicative ℤ
abbrev t5 (G:Type*) [Group G]:=Coprod (l7 G) (Multiplicative ℤ)
def mP(j:Fin m):Multiplicative ℤ:=ofAdd (j.val:ℤ)
lemma oM:Function.Injective (mP (m:=m)):=by
 intro i j h
 exact Fin.ext (Int.ofNat_inj.mp (ofAdd.injective h))
def jJ:b1 G m→*t5 G:=
 Coprod.lift (Coprod.inl.comp (MonoidHom.inl G (Multiplicative ℤ)))
  (FreeGroup.lift fun j=>
    Coprod.inl ((1:G),mP j)*Coprod.inr (ofAdd (1:ℤ))*
     (Coprod.inl ((1:G),mP j))⁻¹)
@[simp] lemma n0 (g : G) :
  jJ (m:=m) (Coprod.inl g)=Coprod.inl (g,1):=by
 simp[jJ]
@[simp] lemma iG (j : Fin m) :
  jJ (G := G) (Coprod.inr (FreeGroup.of j)) =
   Coprod.inl ((1:G),mP j)*Coprod.inr (ofAdd (1:ℤ))*
      (Coprod.inl ((1:G),mP j))⁻¹:=by
 simp[jJ]
section td
variable{A:Type*}[Group A]
def te:A→*Equiv.Perm (A×FreeGroup A) where
 toFun a:=
  { toFun := fun p => (a * p.1, p.2)
    invFun:=fun p=>(a⁻¹*p.1,p.2)
    left_inv:=fun p=>Prod.ext (inv_mul_cancel_left a p.1) rfl
    right_inv:=fun p=>Prod.ext (mul_inv_cancel_left a p.1) rfl}
 map_one':=Equiv.Perm.ext fun p=>Prod.ext (one_mul p.1) rfl
 map_mul' a b:=Equiv.Perm.ext fun p=>Prod.ext (mul_assoc a b p.1) rfl
def n1(A:Type*):Equiv.Perm (A×FreeGroup A) where
 toFun p:=(p.1,FreeGroup.of p.1*p.2)
 invFun p:=(p.1,(FreeGroup.of p.1)⁻¹*p.2)
 left_inv _:=Prod.ext rfl (inv_mul_cancel_left _ _)
 right_inv _:=Prod.ext rfl (mul_inv_cancel_left _ _)
def gZ:Coprod A (Multiplicative ℤ)→*Equiv.Perm (A×FreeGroup A):=
 Coprod.lift te (zpowersHom _ (n1 A))
@[simp] lemma oN :
  gZ (A:=A) (Coprod.inr (ofAdd (1:ℤ)))=n1 A:=by
 simp[gZ]
@[simp] lemma fb (a : A) :
  gZ (Coprod.inl a)=te a:=by
 simp[gZ]
end td
lemma oO(j:Fin m)(g:G)(w:FreeGroup (l7 G)):
  gZ (A:=l7 G) (jJ (G:=G) (Coprod.inr (FreeGroup.of j))) ((g,1),w)=
   ((g,1),FreeGroup.of (g,(mP j)⁻¹)*w):=by
 rw[iG,map_mul,map_mul,map_inv,fb,oN]
 simp only[Equiv.Perm.mul_apply]
 change((1*((1:G)⁻¹*g),mP j*((mP j)⁻¹*1)),
  FreeGroup.of ((1:G)⁻¹*g,(mP j)⁻¹*1)*w)=_
 simp
lemma l8(j:Fin m)(g:G)(w:FreeGroup (l7 G)):
  gZ (A:=l7 G) (jJ (G:=G) (Coprod.inr (FreeGroup.of j))⁻¹) ((g,1),w)=
   ((g,1),(FreeGroup.of (g,(mP j)⁻¹))⁻¹*w):=by
 rw[map_inv,map_inv,iG,map_mul,map_mul,map_inv,fb,
   oN,mul_inv_rev,mul_inv_rev,inv_inv]
 simp only[Equiv.Perm.mul_apply]
 change((1*((1:G)⁻¹*g),mP j*((mP j)⁻¹*1)),
  (FreeGroup.of ((1:G)⁻¹*g,(mP j)⁻¹*1))⁻¹*w)=_
 simp
def eval(dV:D→Fin m)(s:D→ℤ)(c:D→G)(l:List D):b1 G m:=
 (l.map (fun d=>(Coprod.inr (FreeGroup.of (dV d)):b1 G m)^(s d)*
   Coprod.inl (c d))).prod
def aR(c:D→G)(l:List D):G:=(l.map c).prod
def ec(dV:D→Fin m)(s:D→ℤ)(c:D→G):
  List D→List (l7 G×Bool)
 | []=>[]
 | d::l=>((c d*aR c l,(mP (dV d))⁻¹),decide (s d=1))::ec dV s c l
lemma fL(dV:D→Fin m)(s:D→ℤ)(c:D→G)(d:D)(l:List D):
  eval dV s c (d::l)=
   ((Coprod.inr (FreeGroup.of (dV d)) : b1 G m) ^ (s d) * Coprod.inl (c d)) *
     eval dV s c l:=rfl
lemma sP(dV:D→Fin m)(s:D→ℤ)(c:D→G)(l:List D)
  (hs:∀d∈l,s d=1∨s d=-1):
  gZ (A:=l7 G) (jJ (G:=G) (m:=m) (eval dV s c l)) ((1,1),1)=
   ((aR c l,1),FreeGroup.mk (ec dV s c l)):=by
 induction l with
 | nil=>
  simp[eval,aR,ec,←FreeGroup.one_eq_mk]
 | cons d l ih=>
  have h:=ih (fun x hx=>hs x (List.mem_cons_of_mem _ hx))
  rw[fL,map_mul,map_mul,map_mul,map_mul,Equiv.Perm.mul_apply,h,
   Equiv.Perm.mul_apply,n0,fb]
  have xX:te (c d,(1:Multiplicative ℤ))
    ((aR c l,1),FreeGroup.mk (ec dV s c l))=
    ((c d*aR c l,1),FreeGroup.mk (ec dV s c l)):=by
   exact Prod.ext (Prod.ext rfl (one_mul _)) rfl
  rw[xX,ec]
  rcases hs d (List.mem_cons_self)with hd | hd
  ·rw[hd,zpow_one,oO]
   rfl
  ·rw[hd,zpow_neg_one,l8]
   rfl
lemma l9(dV:D→Fin m)(s:D→ℤ)(c:D→G)(l:List D)
  (hs:∀d∈l,s d=1∨s d=-1)
  (hn:¬∃ek bI x y,l=ek++x::y::bI∧
    dV x=dV y∧c x=1∧s y=-s x):
  FreeGroup.IsReduced (ec dV s c l):=by
 induction l with
 | nil=>exact FreeGroup.IsReduced.nil
 | cons x l ih=>
  have tf:=ih (fun d hd=>hs d (List.mem_cons_of_mem _ hd)) (by
   rintro⟨ek,bI,d,e,ve,hh⟩
   exact hn ⟨x::ek,bI,d,e,by rw[ve];rfl,hh⟩)
  cases l with
  | nil=>exact FreeGroup.IsReduced.singleton
  | cons y l=>
   rw[ec,ec,FreeGroup.isReduced_cons_cons]
   refine⟨?_,tf⟩
   intro ko
   have oP:dV x=dV y:=oM (inv_inj.mp (congrArg Prod.snd ko))
   have hc:c x=1:=
    (mul_eq_right (a:=c x) (b:=aR c (y::l))).mp (congrArg Prod.fst ko)
   have vf:s x=s y:=by
    by_contra gU
    apply hn
    refine⟨[],l,x,y,rfl,oP,hc,?_⟩
    rcases hs x (by simp)with h | h<;>rcases hs y (by simp)with k | k<;>omega
   change decide (s x=1)=decide (s y=1)
   rw[vf]
lemma pV(dV:D→Fin m)(s:D→ℤ)(c:D→G)(l:List D)
  (hl:l≠[])(hs:∀d∈l,s d=1∨s d=-1)(g:G)
  (he:eval dV s c l=Coprod.inl g):
  ∃ek bI x y,l=ek++x::y::bI∧
   dV x=dV y∧c x=1∧s y=-s x:=by
 have hh:=sP dV s c l hs
 rw[he,n0,fb]at hh
 have ko:FreeGroup.mk (ec dV s c l)=FreeGroup.mk []:=
  congrArg Prod.snd hh.symm
 obtain⟨u,hu,xE⟩:=FreeGroup.Red.exact.mp ko
 by_contra hn
 have wB:=l9 dV s c l hs hn
 have wC:=(wB.red_iff_eq.mp hu).symm.trans (FreeGroup.Red.nil_iff.mp xE)
 cases l with
 | nil=>exact hl rfl
 | cons d l=>simp[ec]at wC
lemma qL(dV:D→Fin m)(s:D→ℤ)(c:D→G)(l:List D)
  (hl:l≠[])(hs:∀d∈l,s d=1∨s d=-1)(a g:G)
  (he:Coprod.inl a*eval dV s c l=Coprod.inl g):
  ∃ek bI x y,l=ek++x::y::bI∧
   dV x=dV y∧c x=1∧s y=-s x:=by
 apply pV dV s c l hl hs (a⁻¹*g)
 rw[map_mul,map_inv,←he,inv_mul_cancel_left]
end af.ry
namespace af.aE
open Monoid
variable{G:Type*}[Group G]{m:ℕ}{aj:Fin m→dn G m}
def aL(aj:Fin m→dn G m)(x:b1 G m):Prop:=
 ∃(D V:Type) (_:Fintype D) (_:Fintype V) (M:an aj D V),
  M.bS≠[]∧M.dW=x
structure eG(aj:Fin m→dn G m):Prop where
 pos:∀i,aL aj (aj i).eu
 neg:∀i,aL aj (aj i).eu⁻¹
 mul:∀{x y},aL aj x→aL aj y→aL aj (x*y)
 bl:∀(a:G) {x},aL aj x→
  aL aj (Coprod.inl a*x*(Coprod.inl a)⁻¹)
 bD:∀(j:Fin m) {x},aL aj x→
  aL aj (Coprod.inr (FreeGroup.of j)*x*(Coprod.inr (FreeGroup.of j))⁻¹)
 cb:∀(j:Fin m) {x},aL aj x→
  aL aj ((Coprod.inr (FreeGroup.of j))⁻¹*x*Coprod.inr (FreeGroup.of j))
lemma eG.oF(uj:eG aj){x:b1 G m}
  (h:aM (fun i=>(aj i).eu) x):aL aj x:=by
 induction h with
 | pos i=>exact uj.pos i
 | neg i=>exact uj.neg i
 | mul _ _ hx hy=>exact uj.mul hx hy
 | bl a _ ih=>exact uj.bl a ih
 | bD j _ ih=>exact uj.bD j ih
 | cb j _ ih=>exact uj.cb j ih
def gV(aj:Fin m→dn G m):Prop:=
 ∀(D V:Type) [Fintype D] [Fintype V] (C:au aj D V),
  C.aa.cO→C.aa.ew→∀(u:D→G) (p:D),
     (∀d,d≠p→C.aa.aR d=u (C.aa.θ d)*(u (C.aa.σ d))⁻¹)→
     C.aa.aR p=u (C.aa.θ p)*(u (C.aa.σ p))⁻¹
lemma ja.sQ(hb:ja aj):gV aj:=by
 intro D V _ _ C hc hp u p hu
 exact C.oe hb hc hp u p hu
def wD(aj:Fin m→dn G m):Prop:=
 ∀(D V:Type) [Fintype D] [Fintype V] (M:an aj D V)
  (ek bI:List D) (x y:D),M.bS=ek++x::y::bI→
     M.aa.σ x=y→M.aa.aU x=M.aa.aU y→
     M.aa.aR x=1→M.aa.a6 y=-M.aa.a6 x→
     ∃N:an aj D V,N.bS=ek++bI∧N.dW=M.dW
variable{D V:Type}
lemma an.tg(M:an aj D V)
  {ek bI:List D}{x y:D}(h:M.bS=ek++x::y::bI):
  M.aa.σ x=y:=by
 have hc:=M.d4
 rw[h]at hc
 simp only[List.append_assoc,List.cons_append]at hc
 change((M.aB::ek)++x::y::(bI++[M.aB])).IsChain _ at hc
 exact(List.isChain_append_cons_cons.mp hc).2.1
lemma an.ma[Fintype D][Fintype V]
  (M:an aj D V)(wE:wD aj)(g:G)(he:M.dW=Coprod.inl g):
  g=1:=by
 suffices∀n:ℕ,∀N:an aj D V,
   N.bS.length=n→N.dW=Coprod.inl g→ g=1 from this _ M rfl he
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih=>
  intro N hn hv
  by_cases h:N.bS=[]
  ·apply(Coprod.inl_injective (N:=FreeGroup (Fin m)))
   rw[map_one,←hv,N.rx h]
  obtain⟨ek,bI,x,y,hl,oP,hx,hy⟩:=
   ry.qL N.aa.aU N.aa.a6 N.aa.aR N.bS h N.iS
    (N.aa.aR N.aB) g hv
  obtain⟨N',uJ,xY⟩:=wE D V N ek bI x y hl (N.tg hl) oP hx hy
  refine ih N'.bS.length ?_ N' rfl (xY.trans hv)
  simp only[hl,uJ,List.length_append,List.length_cons]at hn⊢
  omega
lemma mb(aj:Fin m→dn G m)(uj:eG aj)
  (t6:gV aj→wD aj)
  (oQ:(∀i j,aQ (aj i).eu j=if i=j then 1 else 0)→
    ja aj):
  jI (fun i=>(aj i).eu):=by
 apply(gY _).mpr
 intro hw g hg
 obtain⟨D,V,fD,fV,M,_,he⟩:=uj.oF hg
 exact M.ma (t6 (oQ hw).sQ) g he
end af.aE
namespace bX
namespace aC
section
open Equiv Equiv.Perm
open scoped Classical
variable{D:Type*}[Fintype D][DecidableEq D]
abbrev jK (σ:Equiv.Perm D):=Quotient (SameCycle.setoid σ)
def ax(σ:Equiv.Perm D):ℕ:=Fintype.card (jK σ)
lemma dy{B:Type*}(σ:Equiv.Perm D)(f:D→B)
  (hf:∀d,f (σ d)=f d){x y:D}(h:σ.SameCycle x y):f x=f y:=by
 obtain⟨n,_,_,rfl⟩:=h.exists_pow_eq σ
 suffices∀n:ℕ,f ((σ^n) x)=f x from(this n).symm
 intro n
 induction n with
 | zero=>rfl
 | succ n ih=>simpa only[pow_succ',mul_apply,hf]using ih
omit [Fintype D]in
lemma qM(x y:D)(l m:List D)(h:(x::(l++y::m)).Nodup):
  swap x y*(x::(l++y::m)).formPerm=(x::l).formPerm*(y::m).formPerm:=by
 induction l generalizing x with
 | nil=>simp[List.formPerm_cons_cons]
 | cons a l ih=>
  have rp:y≠x:=fun he↦h.notMem (by simp[he])
  have xZ:y≠a:=fun he↦h.of_cons.notMem (by simp[he])
  have hc:swap x y*swap x a=swap x a*swap a y:=by
   rw[swap_mul_eq_mul_swap]
   simp only[swap_inv,swap_apply_left,swap_apply_of_ne_of_ne rp xZ]
  change swap x y*(swap x a*(a::(l++y::m)).formPerm)=
   (swap x a*(a::l).formPerm)*(y::m).formPerm
  rw[←mul_assoc,hc,mul_assoc,ih a h.of_cons,mul_assoc]
omit [Fintype D] [DecidableEq D]in
lemma kp(l:List D)(σ:Equiv.Perm D)
  (h:∀x∈l,σ x=x)(x:D):σ x∈l↔x∈l:=by
 constructor
 ·intro hx
  have he:=h (σ x) hx
  have hh:σ x=x:=σ.injective he
  rwa[hh]at hx
 ·intro hx
  rwa[h x hx]
lemma iT (σ:Equiv.Perm D){x y:D}
  (gU:x≠y)(bY:σ.SameCycle x y):
  ¬(swap x y*σ).SameCycle x y:=by
 have hx:σ x≠x:=fun hx↦gU (bY.eq_of_left hx)
 have hs:x∈σ.support:=Equiv.Perm.mem_support.mpr hx
 have hl:σ.toList x≠[]:=fun he↦(Equiv.Perm.toList_eq_nil_iff.mp he) hs
 obtain⟨a,t,ht⟩:=List.exists_cons_of_ne_nil hl
 have ha:a=x:=by
  have hh:=σ.toList_getElem_zero x hs
  simpa only[ht,List.getElem_cons_zero]using hh
 subst a
 have hy:y∈t:=by
  have hh:y∈σ.toList x:=Equiv.Perm.mem_toList_iff.mpr ⟨bY,hs⟩
  simpa only[ht,List.mem_cons,or_iff_right (Ne.symm gU)]using hh
 obtain⟨l,m,hm⟩:=List.mem_iff_append.mp hy
 subst t
 have hd:(x::(l++y::m)).Nodup:=ht▸σ.nodup_toList x
 have wF:=qM x y l m hd
 have hL:(x::l).Disjoint (y::m):=by
  intro a ha hb
  exact(List.nodup_append.mp (show((x::l)++(y::m)).Nodup from hd)).2.2 a ha a hb rfl
 let f:D→Prop:=fun d↦d∈x::l
 have r7 (d:D):(x::l).formPerm ((y::m).formPerm d)∈x::l↔d∈x::l:=by
  rw[List.formPerm_mem_iff_mem]
  exact kp (x::l) (y::m).formPerm
   (fun z hz↦List.formPerm_apply_of_notMem (fun x0↦hL hz x0)) d
 have hi (d:D):f ((swap x y*σ) d)=f d:=by
  apply propext
  change(swap x y*σ) d∈x::l↔d∈x::l
  by_cases hc:d∈σ.toList x
  ·have he:σ d=(x::(l++y::m)).formPerm d:=by
    rw[←ht,σ.formPerm_toList]
    exact(SameCycle.cycleOf_apply (Equiv.Perm.mem_toList_iff.mp hc).1).symm
   change swap x y (σ d)∈x::l↔_
   rw[he,←Equiv.Perm.mul_apply,wF]
   exact r7 d
  ·have uK:σ d≠x:=by
    intro he
    apply hc
    rw[Equiv.Perm.mem_toList_iff]
    exact⟨(sameCycle_apply_right.mp (he▸SameCycle.rfl)),hs⟩
   have x1:σ d≠y:=by
    intro he
    apply hc
    rw[Equiv.Perm.mem_toList_iff]
    exact⟨sameCycle_apply_right.mp (he▸bY),hs⟩
   rw[mul_apply,swap_apply_of_ne_of_ne uK x1]
   have x2:d∉x::l:=fun r8↦hc (ht▸(List.mem_append_left (y::m) r8))
   have wG:σ d∉x::l:=by
    intro hh
    apply hc
    rw[Equiv.Perm.mem_toList_iff]
    have x3:σ d∈σ.toList x:=ht▸(List.mem_append_left (y::m) hh)
    exact⟨sameCycle_apply_right.mp (Equiv.Perm.mem_toList_iff.mp x3).1,hs⟩
   simp only[x2,wG]
 intro hn
 have he:=dy (swap x y*σ) f hi hn
 have x4:f x:=by simp[f]
 have x5:¬f y:=fun hy↦hL hy (by simp)
 exact x5 (he▸x4)
end
open Equiv Equiv.Perm
open scoped Classical
variable{D:Type*}[Fintype D][DecidableEq D]
lemma d5(σ:Equiv.Perm D){x y:D}
  (bY:¬σ.SameCycle x y):(swap x y*σ).SameCycle x y:=by
 have gU:x≠y:=fun he↦bY (he▸SameCycle.rfl)
 have vg:∃n:ℕ,0<n∧(σ^n) x=x:=
  ⟨orderOf σ,orderOf_pos σ,by rw[pow_orderOf_eq_one];rfl⟩
 let n:=Nat.find vg
 have hn:0<n∧(σ^n) x=x:=Nat.find_spec vg
 have wH (i:ℕ) (hi:i<n) (x6:0< i):(σ^i) x≠x:=by
  intro he
  exact Nat.find_min vg hi ⟨x6,he⟩
 have x7 (i:ℕ):(σ^i) x≠y:=fun he↦bY ⟨i,by simpa using he⟩
 have hp (i:ℕ) (hi:i<n):((swap x y*σ)^i) x=(σ^i) x:=by
  induction i with
  | zero=>rfl
  | succ i ih=>
   rw[pow_succ',mul_apply,ih (by omega)]
   change swap x y (σ ((σ^i) x))=_
   have he:σ ((σ^i) x)=(σ^(i+1)) x:=by rw[pow_succ',mul_apply]
   rw[he,swap_apply_of_ne_of_ne (wH (i+1) hi (by omega)) (x7 (i+1))]
 have vh:((swap x y*σ)^n) x=y:=by
  obtain⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero hn.1.ne'
  rw[hm,pow_succ',mul_apply,hp m (by omega)]
  change swap x y (σ ((σ^m) x))=y
  have he:σ ((σ^m) x)=x:=by simpa only[hm,pow_succ',mul_apply]using hn.2
  rw[he,swap_apply_left]
 exact⟨n,by simpa using vh⟩
omit [Fintype D]in
lemma n2{B:Type*}(f:D→B){x y:D}(bY:f x=f y)(d:D):
  f (swap x y d)=f d:=by
 by_cases hx:d=x
 ·subst d;simpa using bY.symm
 by_cases hy:d=y
 ·subst d;simpa using bY
 rw[swap_apply_of_ne_of_ne hx hy]
lemma cH(σ:Equiv.Perm D){x y:D}
  (bY:(swap x y*σ).SameCycle x y){d e:D}(ve:σ.SameCycle d e):
  (swap x y*σ).SameCycle d e:=by
 let τ:=swap x y*σ
 let f:D→jK τ:=Quotient.mk _
 have wI (a:D):f (τ a)=f a:=Quotient.sound (SameCycle.rfl.apply_left)
 have th:f x=f y:=Quotient.sound bY
 apply Quotient.exact (s:=SameCycle.setoid τ)
 exact dy σ f (fun a↦by
  have he:σ a=swap x y (τ a):=by simp[τ]
  rw[he,n2 f th,wI]) ve
omit [DecidableEq D]in
lemma d7{B:Type*}[Fintype B](σ:Equiv.Perm D)(f:D→B)
  (vj:Function.Surjective f)(hf:∀x y,σ.SameCycle x y↔f x=f y):
  ax σ=Fintype.card B:=by
 let E:jK σ≃B:=Equiv.ofBijective
  (Quotient.lift f (fun x y h↦(hf x y).mp h)) (by
    constructor
    ·intro x y
     induction x using Quotient.inductionOn with | h x=>
      induction y using Quotient.inductionOn with | h y=>
       exact fun he↦Quotient.sound ((hf x y).mpr he)
    ·intro b
     obtain⟨d,rfl⟩:=vj b
     exact⟨Quotient.mk _ d,rfl⟩)
 exact Fintype.card_congr E
lemma bB (σ : Equiv.Perm D) {x y : D}
  (bY:¬σ.SameCycle x y):ax (swap x y*σ)+1=ax σ:=by
 let τ:=swap x y*σ
 let C:=jK σ
 let q:D→C:=Quotient.mk _
 have hq:q x≠q y:=fun he↦bY (Quotient.exact he)
 let B:={z:C//z≠q y}
 let f:D→B:=fun d↦if hd:q d=q y then⟨q x,hq⟩else⟨q d,hd⟩
 have mQ (d:D):(f d).val=if q d=q y then q x else q d:=by
  dsimp[f]
  split<;>simp_all
 have x8 (d e:D) (he:q d=q e):f d=f e:=by
  apply Subtype.ext
  simp only[mQ,he]
 have wJ (d:D):f (σ d)=f d:=x8 _ _ (Quotient.sound SameCycle.rfl.apply_left)
 have th:f x=f y:=by
  apply Subtype.ext
  simp[mQ,hq]
 have vj:Function.Surjective f:=by
  intro⟨z,hz⟩
  refine⟨z.out,?_⟩
  apply Subtype.ext
  simp only[mQ]
  have he:q z.out=z:=z.out_eq
  rw[he,if_neg hz]
 have rr:τ.SameCycle x y:=d5 σ bY
 have hf (d e : D) : τ.SameCycle d e ↔ f d = f e := by
  constructor
  ·exact dy τ f (fun a↦by
    change f (swap x y (σ a))=f a
    rw[n2 f th,wJ])
  ·intro he
   have hv:=congrArg Subtype.val he
   simp only[mQ]at hv
   by_cases hd:q d=q y<;>by_cases he:q e=q y
   ·exact cH σ rr (Quotient.exact (hd.trans he.symm))
   ·simp only[if_pos hd,if_neg he]at hv
    exact(cH σ rr (Quotient.exact hd)).trans
          (rr.symm.trans (cH σ rr (Quotient.exact hv)))
   ·simp only[if_neg hd,if_pos he]at hv
    exact(cH σ rr (Quotient.exact hv)).trans
          (rr.trans (cH σ rr (Quotient.exact he.symm)))
   ·simp only[if_neg hd,if_neg he]at hv
    exact cH σ rr (Quotient.exact hv)
 rw[d7 τ f vj hf]
 change Fintype.card {z:C//z≠q y}+1=Fintype.card C
 rw[Fintype.card_subtype_compl]
 simp only[Fintype.card_unique]
 have hc:0<Fintype.card C:=Fintype.card_pos_iff.mpr ⟨q x⟩
 omega
lemma bh(σ:Equiv.Perm D){x y:D}(gU:x≠y)
  (bY:σ.SameCycle x y):ax (swap x y*σ)=ax σ+1:=by
 have h:=bB (swap x y*σ) (iT σ gU bY)
 simpa only[←mul_assoc,swap_mul_self,one_mul]using h.symm
end aC
end bX
namespace bX
namespace aC
section
open Equiv Equiv.Perm
open scoped Classical
variable{D:Type*}[Fintype D][DecidableEq D]
def bO(r:Setoid D):ℕ:=Fintype.card (Quotient r)
def a5(r:Setoid D)(x y:D):Setoid D:=r⊔SameCycle.setoid (swap x y)
lemma bj(σ:Equiv.Perm D)(r:Setoid D)(h:∀d,r (σ d) d):
  SameCycle.setoid σ≤r:=by
 intro x y bY
 apply Quotient.exact (s:=r)
 exact dy σ (Quotient.mk r) (fun d↦Quotient.sound (h d)) bY
lemma cJ(r:Setoid D)(x y:D)(bY:r x y):
  SameCycle.setoid (swap x y)≤r:=by
 apply bj
 intro d
 by_cases hx:d=x
 ·subst d;simpa using r.symm' bY
 by_cases hy:d=y
 ·subst d;simpa using bY
 rw[swap_apply_of_ne_of_ne hx hy]
lemma dh(r:Setoid D){x y:D}(h:r x y):a5 r x y=r:=
 sup_eq_left.mpr (cJ r x y h)
omit [Fintype D]in
lemma ed(r:Setoid D)(x y:D):r≤a5 r x y:=le_sup_left
omit [Fintype D]in
lemma jL(r:Setoid D)(x y:D):a5 r x y x y:=by
 apply(le_sup_right:SameCycle.setoid (swap x y)≤a5 r x y)
 have h:(swap x y).SameCycle x (swap x y x):=SameCycle.rfl.apply_right
 change(swap x y).SameCycle x y
 simpa only[swap_apply_left]using h
lemma dz(r:Setoid D){x y:D}(bY:¬r x y):
  bO (a5 r x y)+1=bO r:=by
 let q:D→Quotient r:=Quotient.mk r
 have hq:q x≠q y:=fun he↦bY (Quotient.exact he)
 let B:={z:Quotient r//z≠q y}
 let f:D→B:=fun d↦if hd:q d=q y then⟨q x,hq⟩else⟨q d,hd⟩
 have mQ (d:D):(f d).val=if q d=q y then q x else q d:=by
  dsimp[f];split<;>simp_all
 have x9:r≤Setoid.ker f:=by
  intro d e h
  apply Subtype.ext
  simp only[mQ,show q d=q e from Quotient.sound h]
 have th:f x=f y:=by apply Subtype.ext;simp[mQ,hq]
 have s8:a5 r x y≤Setoid.ker f:=
  sup_le x9 (cJ _ x y th)
 have ya:Setoid.ker f≤a5 r x y:=by
  intro d e he
  have hv:=congrArg Subtype.val he
  simp only[mQ]at hv
  have hr (d e:D) (h:q d=q e):a5 r x y d e:=
   ed r x y (Quotient.exact h)
  have hh:=jL r x y
  by_cases hd:q d=q y<;>by_cases he:q e=q y
  ·exact hr _ _ (hd.trans he.symm)
  ·simp only[if_pos hd,if_neg he]at hv
   exact(a5 r x y).trans' (hr _ _ hd)
    ((a5 r x y).trans' ((a5 r x y).symm' hh) (hr _ _ hv))
  ·simp only[if_neg hd,if_pos he]at hv
   exact(a5 r x y).trans' (hr _ _ hv)
    ((a5 r x y).trans' hh (hr _ _ he.symm))
  ·simp only[if_neg hd,if_neg he]at hv
   exact hr _ _ hv
 have vj:Function.Surjective f:=by
  intro⟨z,hz⟩
  refine⟨z.out,?_⟩
  apply Subtype.ext
  simp only[mQ]
  have he:q z.out=z:=z.out_eq
  rw[he,if_neg hz]
 have hc:bO (a5 r x y)=Fintype.card B:=by
  rw[le_antisymm s8 ya]
  exact Fintype.card_congr (Setoid.quotientKerEquivOfSurjective f vj)
 rw[hc]
 change Fintype.card {z:Quotient r//z≠q y}+1=Fintype.card (Quotient r)
 rw[Fintype.card_subtype_compl]
 simp only[Fintype.card_unique]
 have hc:0<Fintype.card (Quotient r):=Fintype.card_pos_iff.mpr ⟨q x⟩
 omega
lemma fe(σ:Equiv.Perm D)(r:Setoid D)(h:SameCycle.setoid σ≤r)
  (x y:D):SameCycle.setoid (swap x y*σ)≤a5 r x y:=by
 apply bj
 intro d
 exact(a5 r x y).trans'
  ((le_sup_right : SameCycle.setoid (swap x y) ≤ a5 r x y)
    (SameCycle.rfl.apply_left:(swap x y).SameCycle (swap x y (σ d)) (σ d)))
  (ed r x y (h SameCycle.rfl.apply_left))
lemma mR(σ:Equiv.Perm D)(x y:D):
  ax (swap x y*σ)≤ax σ+1:=by
 by_cases he:x=y
 ·subst y
  rw[swap_self]
  change ax σ≤ax σ+1
  omega
 by_cases hc:σ.SameCycle x y
 ·rw[bh σ he hc]
 ·have h:=bB σ hc
  omega
def di(r:Setoid D)(l:List (D×D)):Setoid D:=
 l.foldl (fun r p↦a5 r p.1 p.2) r
def dj(σ:Equiv.Perm D)(l:List (D×D)):Equiv.Perm D:=
 l.foldl (fun σ p↦swap p.1 p.2*σ) σ
lemma rz(σ:Equiv.Perm D)(r:Setoid D)(h:SameCycle.setoid σ≤r)
  (l:List (D×D)):
  ax (dj σ l)+2*bO r≤
   ax σ+l.length+2*bO (di r l):=by
 induction l generalizing σ r with
 | nil=>simp[di,dj]
 | cons p l ih=>
  have hh:=ih (swap p.1 p.2*σ) (a5 r p.1 p.2) (fe σ r h _ _)
  change ax (dj (swap p.1 p.2*σ) l)+2*bO r≤
   ax σ+(l.length+1)+2*bO (di (a5 r p.1 p.2) l)
  by_cases hp:r p.1 p.2
  ·rw[dh r hp]at hh⊢
   have hn:=mR σ p.1 p.2
   omega
  ·have hc:=dz r hp
   have hn:=bB σ (fun he↦hp (h he))
   omega
end
open Equiv Equiv.Perm
open scoped Classical
variable{D:Type*}[Fintype D][DecidableEq D]
omit [DecidableEq D]in
lemma lY:ax (1:Equiv.Perm D)=Fintype.card D:=by
 exact d7 1 id Function.surjective_id (fun _ _↦sameCycle_one)
omit [DecidableEq D]in
lemma g0(σ e:Equiv.Perm D):ax (e*σ*e⁻¹)=ax σ:=by
 apply d7 (e*σ*e⁻¹) (fun d↦(Quotient.mk _ (e⁻¹ d):jK σ))
 ·intro z
  exact⟨e z.out,by simp⟩
 ·intro x y
  rw[sameCycle_conj]
  exact@Quotient.eq D (SameCycle.setoid σ) _ _ |>.symm
omit [DecidableEq D]in
lemma mc(σ θ:Equiv.Perm D):ax (σ*θ)=ax (θ*σ):=by
 have h:=g0 (θ*σ) σ
 simpa only[mul_assoc,mul_inv_cancel,mul_one]using h
lemma ke(σ:Equiv.Perm D)(x y:D):
  SameCycle.setoid (swap x y*σ)⊔SameCycle.setoid (swap x y)=
   SameCycle.setoid σ⊔SameCycle.setoid (swap x y):=by
 apply le_antisymm
 ·exact sup_le (fe σ _ le_rfl x y) le_sup_right
 ·apply sup_le _ le_sup_right
  have h:=fe (swap x y*σ) (SameCycle.setoid (swap x y*σ)) le_rfl x y
  simpa only[←mul_assoc,swap_mul_self,one_mul,a5]using h
omit [Fintype D]in
lemma og(σ:Equiv.Perm D)(l m:List (D×D)):
  dj σ (l++m)=dj (dj σ l) m:=by simp[dj,List.foldl_append]
omit [Fintype D]in
lemma md(r:Setoid D)(l m:List (D×D)):
  di r (l++m)=di (di r l) m:=by simp[di,List.foldl_append]
omit [Fintype D]in
lemma qN(σ τ:Equiv.Perm D)(l:List (D×D)):
  dj (σ*τ) l=dj σ l*τ:=by
 induction l generalizing σ with
 | nil=>rfl
 | cons p l ih=>
  change dj (swap p.1 p.2*(σ*τ)) l=dj (swap p.1 p.2*σ) l*τ
  rw[←mul_assoc,ih]
lemma kQ (θ : Equiv.Perm D) :
  ∃l:List (D×D),dj 1 l=θ∧l.length+ax θ=Fintype.card D∧
   ∀r:Setoid D,di r l=r⊔SameCycle.setoid θ:=by
 generalize hn:θ.support.card=n
 induction n using Nat.strong_induction_on generalizing θ with
 | h n ih=>
  by_cases cY:θ=1
  ·subst θ
   refine⟨[],rfl,by simpa only[List.length_nil,zero_add]using lY,?_⟩
   intro r
   have he:SameCycle.setoid (1:Equiv.Perm D)=⊥:=by ext x y;exact sameCycle_one
   simp[di,he]
  ·obtain⟨x,hx⟩:∃x,θ x≠x:=by
    by_contra! h
    apply cY
    ext x
    exact h x
   let τ:=swap x (θ x)*θ
   have rr:τ.support.card<n:=hn▸card_support_swap_mul hx
   obtain⟨l,hl,vk,ti⟩:=ih τ.support.card rr τ rfl
   refine⟨l++[(x,θ x)],?_,?_,?_⟩
   ·rw[og,hl]
    simp[dj,τ,←mul_assoc]
   ·have hc:=bh θ (Ne.symm hx) (SameCycle.rfl.apply_right)
    change ax τ=ax θ+1 at hc
    simp only[List.length_append,List.length_singleton]
    omega
   ·intro r
    rw[md,ti]
    change a5 (r⊔SameCycle.setoid τ) x (θ x)=_
    rw[a5,sup_assoc,show SameCycle.setoid τ⊔SameCycle.setoid (swap x (θ x))=
          SameCycle.setoid θ⊔SameCycle.setoid (swap x (θ x))from ke θ _ _]
    have hs:SameCycle.setoid (swap x (θ x))≤SameCycle.setoid θ:=
          cJ _ _ _ SameCycle.rfl.apply_right
    rw[sup_eq_left.mpr hs]
lemma jb(σ θ:Equiv.Perm D):
  ax σ+ax θ+ax (σ*θ)≤
   Fintype.card D+2*bO (SameCycle.setoid σ⊔SameCycle.setoid θ):=by
 obtain⟨l,hl,vk,ti⟩:=kQ θ
 have he:dj σ l=θ*σ:=by
  have hh:=qN 1 σ l
  simpa only[one_mul,hl]using hh
 have h:=rz σ (SameCycle.setoid σ) le_rfl l
 rw[he,ti,←mc σ θ]at h
 change ax (σ*θ)+2*ax σ≤
  ax σ+l.length+2*bO (SameCycle.setoid σ⊔SameCycle.setoid θ)at h
 omega
end aC
end bX
namespace bX
namespace aC
section
open Equiv Equiv.Perm
open scoped Classical
variable{D:Type*}[Fintype D][DecidableEq D]
def cL(σ:Equiv.Perm D)(x:D):Equiv.Perm D:=swap x (σ x)*σ
omit [Fintype D]in
lemma fX(σ:Equiv.Perm D)(x:D):cL σ x x=x:=by simp[cL]
omit [Fintype D]in
lemma cz(σ:Equiv.Perm D)(x d:D)(hd:d≠x):
  cL σ x d=if σ d=x then σ x else σ d:=by
 change swap x (σ x) (σ d)=_
 split_ifs with he
 ·rw[he,swap_apply_left]
 ·exact swap_apply_of_ne_of_ne he (fun hh↦hd (σ.injective hh))
lemma kg(σ:Equiv.Perm D){x:D}(hx:σ x≠x):
  ax (cL σ x)=ax σ+1:=
 bh σ hx.symm SameCycle.rfl.apply_right
lemma oh(σ:Equiv.Perm D)(x:D):
  SameCycle.setoid (cL σ x)≤SameCycle.setoid σ:=by
 have h:=fe σ (SameCycle.setoid σ) le_rfl x (σ x)
 rw[dh _ SameCycle.rfl.apply_right]at h
 exact h
lemma kh(σ:Equiv.Perm D){x d e:D}(hx:σ x≠x)
  (hd:d≠x)(he:e≠x):
  (cL σ x).SameCycle d e↔σ.SameCycle d e:=by
 refine⟨fun h↦oh σ x h,?_⟩
 intro h
 let τ:=cL σ x
 let f:D→jK τ:=fun a↦Quotient.mk _ (if a=x then σ x else a)
 have hf (a:D):f (σ a)=f a:=by
  by_cases ha:a=x
  ·subst a
   simp[f,hx]
  by_cases hs:σ a=x
  ·have ht:τ a=σ x:=by simp only[τ,cz σ x a ha,if_pos hs]
   change Quotient.mk _ (if σ a=x then σ x else σ a)=Quotient.mk _ (if a=x then σ x else a)
   rw[if_pos hs,if_neg ha,←ht]
   exact Quotient.sound SameCycle.rfl.apply_left
  ·have ht:τ a=σ a:=by simp only[τ,cz σ x a ha,if_neg hs]
   change Quotient.mk _ (if σ a=x then σ x else σ a)=Quotient.mk _ (if a=x then σ x else a)
   rw[if_neg hs,if_neg ha,←ht]
   exact Quotient.sound SameCycle.rfl.apply_left
 have hh:=dy σ f hf h
 apply Quotient.exact (s:=SameCycle.setoid τ)
 simpa only[f,if_neg hd,if_neg he]using hh
def ag(σ θ:Equiv.Perm D):Setoid D:=SameCycle.setoid σ⊔SameCycle.setoid θ
def a7(σ θ:Equiv.Perm D):Prop:=
 ax σ+ax θ+ax (σ*θ)=Fintype.card D+2*bO (ag σ θ)
lemma dt(σ θ:Equiv.Perm D)(x y:D):
  a5 (ag (swap x y*σ) θ) x y=a5 (ag σ θ) x y:=by
 unfold a5 ag
 have h:=ke σ x y
 simpa only[sup_right_comm]using congrArg (fun r:Setoid D↦r⊔SameCycle.setoid θ) h
lemma cW(σ θ:Equiv.Perm D){x y:D}(gU:x≠y)
  (bY:σ.SameCycle x y)(hp:a7 σ θ):a7 (swap x y*σ) θ:=by
 let r:=ag (swap x y*σ) θ
 have hr:a5 r x y=ag σ θ:=by
  dsimp[r]
  rw[dt]
  exact dh (ag σ θ) ((le_sup_left:SameCycle.setoid σ≤ag σ θ) bY)
 have hv:=bh σ gU bY
 by_cases hc:r x y
 ·have t7:r=ag σ θ:=by simpa only[dh _ hc]using hr
  have hi:=jb (swap x y*σ) θ
  change _≤_+2*bO r at hi
  rw[t7,hv,mul_assoc]at hi
  have hf:¬(σ*θ).SameCycle x y:=by
   intro hh
   have hn:=bh (σ*θ) gU hh
   unfold a7 at hp
   omega
  have xF:=bB (σ*θ) hf
  unfold a7 at hp⊢
  change ax (swap x y*σ)+ax θ+ax ((swap x y*σ)*θ)=_+2*bO r
  rw[hv,t7,mul_assoc]
  omega
 ·have vl:SameCycle.setoid ((swap x y*σ)*θ)≤r:=by
   apply bj
   intro d
   exact r.trans' ((le_sup_left:SameCycle.setoid (swap x y*σ)≤r) SameCycle.rfl.apply_left)
    ((le_sup_right:SameCycle.setoid θ≤r) SameCycle.rfl.apply_left)
  have xF:=bB ((swap x y*σ)*θ) (fun h↦hc (vl h))
  have he:swap x y*((swap x y*σ)*θ)=σ*θ:=by simp[←mul_assoc]
  rw[he]at xF
  have xG:=dz r hc
  rw[hr]at xG
  unfold a7 at hp⊢
  change _=_+2*bO r
  omega
end
section
open Equiv Equiv.Perm
open scoped Classical
variable{D:Type*}[Fintype D][DecidableEq D]
lemma bE(σ θ:Equiv.Perm D)(r:Setoid D)
  (hs:SameCycle.setoid σ≤r)(ht:SameCycle.setoid θ≤r):
  SameCycle.setoid (σ*θ)≤r:=by
 apply bj
 intro d
 exact r.trans' (hs SameCycle.rfl.apply_left) (ht SameCycle.rfl.apply_left)
lemma gu(σ θ:Equiv.Perm D){x:D}(hs:σ x=x)(ht:θ x=x):
  ag σ θ≤Setoid.ker (fun d↦d=x):=by
 apply sup_le
 ·apply bj
  intro d
  change(σ d=x)=(d=x)
  exact propext ⟨fun h↦σ.injective (h.trans hs.symm),fun h↦h▸hs⟩
 ·apply bj
  intro d
  change(θ d=x)=(d=x)
  exact propext ⟨fun h↦θ.injective (h.trans ht.symm),fun h↦h▸ht⟩
lemma cZ(σ θ:Equiv.Perm D){x d:D}
  (hs:σ x=x)(ht:θ x=x)(h:ag σ θ x d):x=d:=by
 have hh:=gu σ θ hs ht h
 change(x=x)=(d=x)at hh
 exact(hh▸rfl:d=x).symm
lemma fY(σ θ:Equiv.Perm D){x y:D}(gU:x≠y)
  (bY:σ.SameCycle x y)(tX:(σ*θ).SameCycle x y)(hp:a7 σ θ):
  ¬ag (swap x y*σ) θ x y:=by
 intro hc
 have hr:ag (swap x y*σ) θ=ag σ θ:=by
  have hh:=dt σ θ x y
  rw[dh _ hc]at hh
  have he:=dh (ag σ θ) ((le_sup_left:SameCycle.setoid σ≤ag σ θ) bY)
  exact hh.trans he
 have hv:=bh σ gU bY
 have hf:=bh (σ*θ) gU tX
 have he:=cW σ θ gU bY hp
 unfold a7 at he hp
 rw[mul_assoc,hv,hf,hr]at he
 omega
def aS(θ:Equiv.Perm D)(x y:D):Equiv.Perm D:=
 swap x y*(swap y (θ x)*θ*swap y (θ x))
omit [Fintype D]in
lemma cp(θ:Equiv.Perm D)(cY:∀d,θ (θ d)=d)
  {x y:D}(bY:x≠y)(hx:θ x≠x)(jM:θ x≠y)(hy:θ y≠y):
  aS θ x y x=x∧aS θ x y y=y∧
  aS θ x y (θ x)=θ y∧aS θ x y (θ y)=θ x:=by
 have rp:θ y≠x:=fun he↦jM (by simpa only[cY]using(congrArg θ he).symm)
 have vm:θ x≠θ y:=fun he↦bY (θ.injective he)
 simp only[aS,mul_apply,swap_apply_of_ne_of_ne bY hx.symm,
  swap_apply_left,swap_apply_right,cY,swap_apply_of_ne_of_ne hy vm.symm,
  swap_apply_of_ne_of_ne rp hy,swap_apply_of_ne_of_ne hx jM,true_and]
omit [Fintype D]in
lemma c5(θ:Equiv.Perm D)(cY:∀d,θ (θ d)=d)
  {x y d:D}(gG:d≠x)(ir:d≠y)(r4:d≠θ x)(tY:d≠θ y):
  aS θ x y d=θ d:=by
 have vn:θ d≠x:=fun h↦r4 (by simpa only[cY]using congrArg θ h)
 have t8:θ d≠y:=fun h↦tY (by simpa only[cY]using congrArg θ h)
 have uk:θ d≠θ x:=fun h↦gG (θ.injective h)
 simp only[aS,mul_apply,swap_apply_of_ne_of_ne ir r4,
  swap_apply_of_ne_of_ne t8 uk,swap_apply_of_ne_of_ne vn t8]
omit [Fintype D]in
lemma gv(θ:Equiv.Perm D)(cY:∀d,θ (θ d)=d)
  {x y:D}(bY:x≠y)(hx:θ x≠x)(jM:θ x≠y)(hy:θ y≠y):
  ∀d,aS θ x y (aS θ x y d)=d:=by
 have hh:=cp θ cY bY hx jM hy
 intro d
 by_cases gG:d=x
 ·subst d;rw[hh.1,hh.1]
 by_cases ir:d=y
 ·subst d;rw[hh.2.1,hh.2.1]
 by_cases r4:d=θ x
 ·subst d;rw[hh.2.2.1,hh.2.2.2]
 by_cases tY:d=θ y
 ·subst d;rw[hh.2.2.2,hh.2.2.1]
 rw[c5 θ cY gG ir r4 tY]
 have vn:θ d≠x:=fun h↦r4 (by simpa only[cY]using(congrArg θ h))
 have t8:θ d≠y:=fun h↦tY (by simpa only[cY]using(congrArg θ h))
 rw[c5 θ cY vn t8 (fun h↦gG (θ.injective h)) (fun h↦ir (θ.injective h)),cY]
lemma me(θ:Equiv.Perm D)
  {x y:D}(bY:x≠y)(hx:θ x≠x):
  ax (aS θ x y)=ax θ+1:=by
 let δ:=swap y (θ x)
 have ht:(δ*θ*δ⁻¹) x=y:=by
  simp only[δ,swap_inv,mul_apply,swap_apply_of_ne_of_ne bY hx.symm,swap_apply_right]
 have hc:=bh (δ*θ*δ⁻¹) bY (ht▸SameCycle.rfl.apply_right)
 rw[g0]at hc
 exact hc
omit [Fintype D]in
lemma oR(σ θ:Equiv.Perm D)(cY:∀d,θ (θ d)=d)
  {x y:D}(bY:x≠y)(lZ:σ x=y)(pR:σ y=x)
  (hx:θ x≠x)(jM:θ x≠y)(hy:θ y≠y):
  (swap x y*σ)*aS θ x y=cL (cL (σ*θ) x) y:=by
 have rp:θ y≠x:=fun he↦jM (by simpa only[cY]using(congrArg θ he).symm)
 have vm:θ x≠θ y:=fun he↦bY (θ.injective he)
 have yb:σ (θ x)≠y:=fun he↦hx (σ.injective (he.trans lZ.symm))
 have wd:σ (θ y)≠x:=fun he↦hy (σ.injective (he.trans pR.symm))
 have vo:σ*swap x y=swap x y*σ:=by
  rw[mul_swap_eq_swap_mul,lZ,pR,swap_comm]
 have uL:cL (σ*θ) x y=σ (θ y):=by
  rw[cz _ _ _ bY.symm,mul_apply,if_neg wd]
 have uM:(swap x y*σ)*aS θ x y=σ*swap y (θ x)*θ*swap y (θ x):=by
  unfold aS
  rw[mul_assoc (swap x y) σ,←mul_assoc σ,vo]
  simp only[←mul_assoc,swap_mul_self,one_mul]
 rw[uM,cL,uL,cL,mul_apply]
 have qu:swap x (σ (θ x))*swap y (σ (θ y))=swap y (σ (θ y))*swap x (σ (θ x)):=by
  rw[swap_mul_eq_mul_swap]
  simp only[swap_inv,swap_apply_of_ne_of_ne bY wd.symm,
   swap_apply_of_ne_of_ne yb (fun he↦vm (σ.injective he))]
 calc
  σ*swap y (θ x)*θ*swap y (θ x)=
    swap x (σ (θ x))*((σ*θ)*swap y (θ x)):=by
   rw[mul_swap_eq_swap_mul σ y (θ x),pR]
   simp only[mul_assoc]
  _=swap x (σ (θ x))*(swap (σ (θ y)) y*(σ*θ)):=by
   rw[mul_swap_eq_swap_mul (σ*θ) y (θ x),mul_apply,mul_apply,cY,lZ]
  _=swap y (σ (θ y))*(swap x (σ (θ x))*(σ*θ)):=by
   rw[swap_comm (σ (θ y)) y,←mul_assoc,qu,mul_assoc]
end
open Equiv Equiv.Perm
open scoped Classical
variable{D:Type*}[Fintype D][DecidableEq D]
lemma gw(σ θ:Equiv.Perm D){x y:D}(lZ:σ x=y):
  a5 (a5 (ag (swap x y*σ) (aS θ x y)) x (θ x)) y (θ x)=
   ag σ θ:=by
 let r:=ag σ θ
 let r':=ag (swap x y*σ) (aS θ x y)
 let R:=a5 (a5 r' x (θ x)) y (θ x)
 have vq:r x y:=(le_sup_left:SameCycle.setoid σ≤r) (lZ▸SameCycle.rfl.apply_right)
 have vr:r x (θ x):=(le_sup_right:SameCycle.setoid θ≤r) SameCycle.rfl.apply_right
 have ha:SameCycle.setoid (swap x y)≤r:=cJ r x y vq
 have hb:SameCycle.setoid (swap y (θ x))≤r:=cJ r y (θ x) (r.trans' (r.symm' vq) vr)
 have yc:r'≤r:=by
  apply sup_le
  ·exact bE _ _ r ha le_sup_left
  ·exact bE _ _ r ha (bE _ _ r (bE _ _ r hb le_sup_right) hb)
 have yd:R≤r:=sup_le (sup_le yc (cJ r x (θ x) vr)) hb
 have vs:r'≤R:=(ed r' x (θ x)).trans (ed _ y (θ x))
 have vt:R y (θ x):=jL _ _ _
 have wK:R x (θ x):=ed _ _ _ (jL _ _ _)
 have xH:SameCycle.setoid (swap x y)≤R:=cJ R x y (R.trans' wK (R.symm' vt))
 have xI:SameCycle.setoid (swap y (θ x))≤R:=cJ R y (θ x) vt
 have hs:SameCycle.setoid σ≤R:=by
  have hh:=bE (swap x y) (swap x y*σ) R xH (le_sup_left.trans vs)
  simpa only[←mul_assoc,swap_mul_self,one_mul]using hh
 have ht:SameCycle.setoid θ≤R:=by
  have hh:=bE _ (swap y (θ x)) R
   (bE (swap y (θ x)) _ R xI
     (bE (swap x y) (aS θ x y) R xH (le_sup_right.trans vs))) xI
  simp only[aS,←mul_assoc,swap_mul_self,one_mul]at hh
  simpa only[mul_assoc,swap_mul_self,mul_one]using hh
 exact le_antisymm yd (sup_le hs ht)
lemma nx(σ θ:Equiv.Perm D)(cY:∀d,θ (θ d)=d)
  {x y:D}(bY:x≠y)(lZ:σ x=y)(pR:σ y=x)
  (hx:θ x≠x)(jM:θ x≠y)(hy:θ y≠y):
  bO (ag (swap x y*σ) (aS θ x y))=bO (ag σ θ)+2:=by
 let r:=ag (swap x y*σ) (aS θ x y)
 have we:=cp θ cY bY hx jM hy
 have uN:(swap x y*σ) x=x:=by simp[lZ]
 have uO:(swap x y*σ) y=y:=by simp[pR]
 have ye:¬r x (θ x):=fun h↦hx (cZ _ _ uN we.1 h).symm
 have vu:r≤Setoid.ker (fun d↦d=y):=gu _ _ uO we.2.1
 have wL:a5 r x (θ x)≤Setoid.ker (fun d↦d=y):=by
  apply sup_le vu
  apply cJ
  change(x=y)=(θ x=y)
  simp only[bY,jM]
 have yf:¬a5 r x (θ x) y (θ x):=by
  intro h
  have he:=wL h
  change(y=y)=(θ x=y)at he
  exact jM (he▸rfl)
 have h1:=dz r ye
 have h2:=dz (a5 r x (θ x)) yf
 have he:=gw σ θ lZ
 change a5 (a5 r x (θ x)) y (θ x)=_ at he
 rw[he]at h2
 change bO r=_
 calc
  bO r=bO (a5 r x (θ x))+1:=h1.symm
  _=(bO (ag σ θ)+1)+1:=by rw[h2.symm]
  _=_:=by omega
lemma oi(σ θ:Equiv.Perm D)(cY:∀d,θ (θ d)=d)
  {x y:D}(bY:x≠y)(lZ:σ x=y)(pR:σ y=x)
  (hx:θ x≠x)(jM:θ x≠y)(hy:θ y≠y)(hp:a7 σ θ):
  a7 (swap x y*σ) (aS θ x y):=by
 have rp:θ y≠x:=fun he↦jM (by simpa only[cY]using(congrArg θ he).symm)
 have yg:(σ*θ) x≠x:=fun he↦jM (σ.injective (he.trans pR.symm))
 have wd:(σ*θ) y≠x:=fun he↦hy (σ.injective (he.trans pR.symm))
 have yh:(σ*θ) y≠y:=fun he↦rp (σ.injective (he.trans lZ.symm))
 have yi:cL (σ*θ) x y≠y:=by rw[cz _ _ _ bY.symm,if_neg wd];exact yh
 have hv:=bh σ bY (lZ▸SameCycle.rfl.apply_right)
 have ht:=me θ bY hx
 have hf:ax ((swap x y*σ)*aS θ x y)=ax (σ*θ)+2:=by
  rw[oR σ θ cY bY lZ pR hx jM hy,kg _ yi,kg _ yg]
 have hc:=nx σ θ cY bY lZ pR hx jM hy
 unfold a7 at hp⊢
 rw[hv,ht,hf,hc]
 omega
end aC
end bX
namespace bX
namespace aC
section
open Equiv Equiv.Perm
open scoped Classical
variable{D:Type*}[Fintype D][DecidableEq D]
abbrev jc (r:Setoid D) (c:Quotient r):={d:D//Quotient.mk r d=c}
def cI(σ:Equiv.Perm D)(r:Setoid D)(h:SameCycle.setoid σ≤r)(c:Quotient r):
  Equiv.Perm (jc r c):=
 σ.subtypePerm (fun d↦by
  have he:Quotient.mk r (σ d)=Quotient.mk r d:=Quotient.sound (h SameCycle.rfl.apply_left)
  exact he▸Iff.rfl)
omit [DecidableEq D]in
lemma ey(σ:Equiv.Perm D)(r:Setoid D)(h:SameCycle.setoid σ≤r):
  (∑c:Quotient r,ax (cI σ r h c))=ax σ:=by
 have he (c:Quotient r):SameCycle.setoid (cI σ r h c)=
   (SameCycle.setoid σ).comap (Subtype.val:jc r c→D):=by
  ext x y
  exact sameCycle_subtypePerm
 have hc:=Fintype.card_congr (Setoid.sigmaQuotientEquivOfLe h)
 rw[Fintype.card_sigma]at hc
 unfold ax
 convert hc using 1
 apply Finset.sum_congr rfl
 intro c _
 exact Fintype.card_congr (Quotient.congrRight (Setoid.ext_iff.mp (he c)))
omit [DecidableEq D]in
lemma oS(r:Setoid D):
  (∑c:Quotient r,Fintype.card (jc r c))=Fintype.card D:=by
 simpa only[Fintype.card_sigma]using Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk r))
lemma pW(σ θ:Equiv.Perm D)(r:Setoid D)
  (hs:SameCycle.setoid σ≤r)(ht:SameCycle.setoid θ≤r)(c:Quotient r):
  cI (σ*θ) r (bE σ θ r hs ht) c=cI σ r hs c*cI θ r ht c:=by
 ext d
 rfl
lemma ki(σ θ:Equiv.Perm D)(c:Quotient (ag σ θ)):
  ag (cI σ (ag σ θ) le_sup_left c)
   (cI θ (ag σ θ) le_sup_right c)=⊤:=by
 let r:=ag σ θ
 let gl:=cI σ r le_sup_left c
 let jN:=cI θ r le_sup_right c
 let r':=ag gl jN
 let f:D→Option (Quotient r'):=fun d↦if h:Quotient.mk r d=c then some (Quotient.mk r' ⟨d,h⟩)else none
 have oT (τ:Equiv.Perm D) (ht:SameCycle.setoid τ≤r)
   (uP:SameCycle.setoid (cI τ r ht c)≤r') (d:D):f (τ d)=f d:=by
  have he:Quotient.mk r (τ d)=Quotient.mk r d:=Quotient.sound (ht SameCycle.rfl.apply_left)
  by_cases hd:Quotient.mk r d=c
  ·have wM:Quotient.mk r (τ d)=c:=he.trans hd
   simp only[f,dif_pos wM,dif_pos hd]
   apply congrArg some
   apply Quotient.sound
   exact uP (SameCycle.rfl.apply_left (x:=(⟨d,hd⟩:jc r c)))
  ·have wM:Quotient.mk r (τ d)≠c:=fun h↦hd (he.symm.trans h)
   simp only[f,dif_neg wM,dif_neg hd]
 have vv:r≤Setoid.ker f:=sup_le
  (bj σ _ (oT σ le_sup_left le_sup_left))
  (bj θ _ (oT θ le_sup_right le_sup_right))
 apply top_unique
 intro d e _
 have ve:r d.val e.val:=Quotient.exact (d.property.trans e.property.symm)
 have hh:=vv ve
 have hd:f d.val=some (Quotient.mk r' d):=by
  dsimp[f]
  split
  ·rfl
  ·exact False.elim (‹¬_› d.property)
 have he:f e.val=some (Quotient.mk r' e):=by
  dsimp[f]
  split
  ·rfl
  ·exact False.elim (‹¬_› e.property)
 change f d.val=f e.val at hh
 rw[hd,he]at hh
 exact Quotient.exact (Option.some.inj hh)
lemma rA{B:Type*}[Fintype B][Nonempty B]:bO (⊤:Setoid B)=1:=by
 let _:Subsingleton (Quotient (⊤:Setoid B)):=Quotient.subsingleton_iff.mpr rfl
 exact Fintype.card_eq_one_iff.mpr ⟨Quotient.mk _ (Classical.arbitrary B),fun _↦Subsingleton.elim _ _⟩
lemma qO (σ θ : Equiv.Perm D) (hp : a7 σ θ) (c : Quotient (ag σ θ)) :
  a7 (cI σ (ag σ θ) le_sup_left c)
   (cI θ (ag σ θ) le_sup_right c):=by
 let r:=ag σ θ
 let gl:=fun c:Quotient r↦cI σ r le_sup_left c
 let jN:=fun c:Quotient r↦cI θ r le_sup_right c
 have wN (c:Quotient r):Nonempty (jc r c):=⟨⟨c.out,c.out_eq⟩⟩
 have xJ (c:Quotient r):bO (ag (gl c) (jN c))=1:=by
  let _:=wN c
  rw[ki,rA]
 let f:Quotient r→ℕ:=fun c↦ax (gl c)+ax (jN c)+ax ((gl c)*(jN c))
 let g:Quotient r→ℕ:=fun c↦Fintype.card (jc r c)+2
 have s8 (c:Quotient r):f c≤g c:=by
  have hh:=jb (gl c) (jN c)
  change _≤_+2*bO (ag (gl c) (jN c))at hh
  simpa only[xJ c,mul_one]using hh
 have rB:∑c,f c=∑c,g c:=by
  simp only[f,g,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,oS]
  rw[ey σ r le_sup_left,ey θ r le_sup_right]
  have hh:=ey (σ*θ) r (bE σ θ r le_sup_left le_sup_right)
  have yj:(∑z,ax ((gl z)*(jN z)))=ax (σ*θ):=by
   calc
    _=∑z,ax (cI (σ*θ) r (bE σ θ r le_sup_left le_sup_right) z):=by
          apply Finset.sum_congr rfl
          intro z _
          exact congrArg ax (pW σ θ r le_sup_left le_sup_right z).symm
    _=_:=hh
  rw[yj]
  change _=_+Fintype.card (Quotient r)*2
  rw[Nat.mul_comm]
  exact hp
 have hc:=(Finset.sum_eq_sum_iff_of_le (fun z (_:z∈Finset.univ)↦s8 z)).mp rB c (Finset.mem_univ c)
 change f c=_+2*bO (ag (gl c) (jN c))
 rw[xJ,mul_one]
 exact hc
end
open Equiv Equiv.Perm
open scoped Classical
variable{D:Type*}[Fintype D][DecidableEq D]
omit [DecidableEq D]in
lemma dL{r:D→D→Prop}(σ:Perm D)
  (hs:∀d,r d (σ d)){x y:D}(bY:σ.SameCycle x y):Relation.ReflTransGen r x y:=by
 obtain⟨n,rfl⟩:=bY.exists_nat_pow_eq
 clear bY
 induction n with
 | zero=>exact .refl
 | succ n ih=>
  rw[pow_succ',mul_apply]
  exact ih.tail (hs _)
omit [DecidableEq D]in
lemma jO (σ θ : Perm D) {x y : D} (h : ag σ θ x y) :
  Relation.ReflTransGen (fun d f↦f=σ d∨f=θ d) x y:=by
 change(SameCycle.setoid σ⊔SameCycle.setoid θ) x y at h
 rw[Setoid.sup_eq_eqvGen]at h
 have hh:Relation.ReflTransGen (fun d f↦f=σ d∨f=θ d) x y∧
   Relation.ReflTransGen (fun d f↦f=σ d∨f=θ d) y x:=by
  induction h with
  | rel x y h=>
   rcases h with h | h
   ·exact⟨dL σ (fun _↦Or.inl rfl) h,
          dL σ (fun _↦Or.inl rfl) h.symm⟩
   ·exact⟨dL θ (fun _↦Or.inr rfl) h,
          dL θ (fun _↦Or.inr rfl) h.symm⟩
  | refl x=>exact⟨.refl,.refl⟩
  | symm x y h ih=>exact ih.symm
  | trans x y z fZ f0 um uo=>exact⟨um.1.trans uo.1,uo.2.trans um.2⟩
 exact hh.1
end aC
end bX
namespace bX
namespace aC
section
open Equiv Equiv.Perm
open scoped Classical
variable{D A:Type*}[Fintype D][DecidableEq D][Group A]
def b9(σ θ:Perm D)(u:D→A)(d:D):A:=u (θ d)*(u (σ d))⁻¹
omit [Fintype D] [DecidableEq D]in
lemma qP(σ θ:Perm D)(cY:∀d,θ (θ d)=d)
  (u c:D→A)(hc:∀d,c ((σ*θ) d)=c d):
  b9 σ θ (fun d↦u d*c d)=b9 σ θ u:=by
 funext d
 have h:=hc (θ d)
 simp only[mul_apply,cY]at h
 simp only[b9,h,mul_inv_rev]
 group
lemma kR(σ θ:Perm D)(cY:∀d,θ (θ d)=d)
  (u:D→A){p q:D}(vm:¬(σ*θ).SameCycle p q):
  ∃v:D→A,b9 σ θ v=b9 σ θ u∧v q=v p:=by
 let φ:=σ*θ
 let c:D→A:=fun d↦if φ.SameCycle d q then(u q)⁻¹*u p else 1
 have hc (d:D):c (φ d)=c d:=by simp only[c,sameCycle_apply_left]
 refine⟨fun d↦u d*c d,qP σ θ cY u c hc,?_⟩
 simp only[c,φ,SameCycle.rfl,ite_true,if_neg vm,mul_one]
 group
omit [DecidableEq D]in
lemma n3(σ θ:Perm D):a7 σ θ↔a7 θ σ:=by
 have hn:ax (σ*θ)=ax (θ*σ):=by
  have hh:=g0 (σ*θ) σ⁻¹
  simpa only[inv_inv,mul_assoc,inv_mul_cancel_left]using hh.symm
 have hc:ag σ θ=ag θ σ:=sup_comm _ _
 unfold a7
 rw[hn,hc]
 omega
omit [Fintype D]in
lemma oU(σ:Perm D){x y:D}(bY:x≠y)(hs:σ x=y)(hz:σ y≠x):
  cL (cL σ x) y=swap x y*(swap x (σ y)*σ):=by
 have tZ:σ y≠y:=fun h↦bY (σ.injective (hs.trans h.symm))
 unfold cL
 rw[hs]
 change swap y (swap x y (σ y))*(swap x y*σ)=_
 rw[swap_apply_of_ne_of_ne hz tZ]
 have hg:swap y (σ y)*swap x y=swap x y*swap x (σ y):=by
  ext d
  by_cases hd:d=x
  ·subst d
   simp only[mul_apply,swap_apply_left,swap_apply_of_ne_of_ne hz tZ]
  by_cases r8:d=y
  ·subst d
   simp only[mul_apply,swap_apply_right,swap_apply_of_ne_of_ne bY hz.symm,
    swap_apply_of_ne_of_ne bY.symm tZ.symm]
  by_cases vw:d=σ y
  ·subst d
   simp only[mul_apply,swap_apply_of_ne_of_ne hz tZ,swap_apply_right,swap_apply_left]
  ·simp only[mul_apply,swap_apply_of_ne_of_ne hd r8,swap_apply_of_ne_of_ne r8 vw,
    swap_apply_of_ne_of_ne hd vw]
 rw[←mul_assoc,hg,mul_assoc]
omit [Fintype D]in
lemma cd(σ:Perm D){x y d:D}(bY:x≠y)(hs:σ x=y)
  (gG:d≠x)(ir:d≠y):
  cL (cL σ x) y d=if σ d=x then σ y else σ d:=by
 have pR:σ d≠y:=fun h↦gG (σ.injective (h.trans hs.symm))
 rw[cz _ _ _ ir,cz _ _ _ gG]
 by_cases tj:σ d=x
 ·rw[if_pos tj,hs,if_pos rfl,cz _ _ _ bY.symm]
  by_cases rp:σ y=x
  ·rw[if_pos rp,hs,rp]
   exact(ir (σ.injective (tj.trans rp.symm))).elim
  ·rw[if_neg rp,if_pos tj]
 ·rw[if_neg tj,if_neg pR,if_neg tj]
lemma oV(σ θ:Perm D)(cY:∀d,θ (θ d)=d)
  {x y:D}(bY:x≠y)(hs:σ x=y)(hz:σ y≠x)
  (hx:θ x≠x)(hy:θ y≠y)(hp:a7 σ θ):
  a7 (cL (cL σ x) y) (aS θ x y):=by
 let τ:=swap x (σ y)*σ
 have tZ:σ y≠y:=fun h↦bY (σ.injective (hs.trans h.symm))
 have t9:τ x=y:=by simp only[τ,mul_apply,hs,swap_apply_of_ne_of_ne bY.symm tZ.symm]
 have wO:τ y=x:=by simp[τ]
 have wg:σ.SameCycle x (σ y):=(hs▸SameCycle.rfl.apply_right).apply_right
 have vx:=cW σ θ hz.symm wg hp
 rw[oU σ bY hs hz]
 by_cases ht:θ x=y
 ·have uP:aS θ x y=swap x y*θ:=by
   simp only[aS,ht,swap_self]
   change swap x y*(1*θ*1)=_
   simp only[one_mul,mul_one]
  rw[uP]
  have uk:=cW θ τ bY (ht▸SameCycle.rfl.apply_right)
   ((n3 _ _).mp vx)
  exact cW τ (swap x y*θ) bY (t9▸SameCycle.rfl.apply_right)
   ((n3 _ _).mp uk)
 ·exact oi τ θ cY bY t9 wO hx ht hy vx
omit [Fintype D] [Group A]in
lemma r9(θ:Perm D)(cY:∀d,θ (θ d)=d)
  (u:D→A){x y:D}(bY:x≠y)(hx:θ x≠x)(hy:θ y≠y)
  (uQ:u (θ x)=u y)(wh:u (θ y)=u x){d:D}(gG:d≠x)(ir:d≠y):
  u (aS θ x y d)=u (θ d):=by
 by_cases ht:θ x=y
 ·have rp:θ y=x:=by simpa only[cY]using congrArg θ ht |>.symm
  have he:aS θ x y=swap x y*θ:=by
   simp only[aS,ht,swap_self]
   change swap x y*(1*θ*1)=_
   simp only[one_mul,mul_one]
  rw[he,mul_apply,swap_apply_of_ne_of_ne]
  ·exact fun h↦ir (by simpa only[cY,ht]using congrArg θ h)
  ·exact fun h↦gG (by simpa only[cY,rp]using congrArg θ h)
 ·have hh:=cp θ cY bY hx ht hy
  by_cases hd:d=θ x
  ·subst d;rw[hh.2.2.1,cY,wh]
  by_cases r8:d=θ y
  ·subst d;rw[hh.2.2.2,cY,uQ]
  rw[c5 θ cY gG ir hd r8]
omit [Fintype D]in
lemma sa(σ θ:Perm D)(cY:∀d,θ (θ d)=d)
  (u:D→A){x y:D}(bY:x≠y)(hs:σ x=y)
  (hx:θ x≠x)(hy:θ y≠y)(hc:b9 σ θ u x=1)(wh:u (θ y)=u x)
  {d:D}(gG:d≠x)(ir:d≠y):
  b9 (cL (cL σ x) y) (aS θ x y) u d=
   if σ d=x then b9 σ θ u d*b9 σ θ u y else b9 σ θ u d:=by
 have uQ:u (θ x)=u y:=by
  have hh:u (θ x)*(u y)⁻¹=1:=by simpa only[b9,hs]using hc
  exact mul_inv_eq_one.mp hh
 unfold b9
 rw[r9 θ cY u bY hx hy uQ wh gG ir,cd σ bY hs gG ir]
 split_ifs with hd
 ·rw[hd,wh]
  group
 ·rfl
end
section
open Equiv Equiv.Perm
open scoped Classical
variable{D B:Type*}[Fintype D][DecidableEq D][Fintype B][DecidableEq B]
omit [Fintype B] [DecidableEq B]in
lemma kS(e:D→B)(σ θ:Perm D)(gl jN:Perm B)
  (hs:∀d,e (σ d)=gl (e d))(ht:∀d,e (θ d)=jN (e d))
  {x y:D}(h:ag σ θ x y):ag gl jN (e x) (e y):=by
 have hl:ag σ θ≤(ag gl jN).comap e:=by
  apply sup_le
  ·apply bj
   intro d
   change ag gl jN (e (σ d)) (e d)
   rw[hs]
   exact(le_sup_left:SameCycle.setoid gl≤ag gl jN) SameCycle.rfl.apply_left
  ·apply bj
   intro d
   change ag gl jN (e (θ d)) (e d)
   rw[ht]
   exact(le_sup_right:SameCycle.setoid jN≤ag gl jN) SameCycle.rfl.apply_left
 exact hl h
end
end aC
end bX
namespace bX
namespace aC
open Equiv Equiv.Perm
open scoped Classical
variable{D E:Type*}[Fintype D][DecidableEq D][Fintype E][DecidableEq E]
omit [Fintype E] [DecidableEq E]in
lemma g1(σ θ:Perm D){x y:D}(bY:¬ag σ θ x y)
  (hp:a7 σ θ):a7 (swap x y*σ) θ:=by
 have tW:¬σ.SameCycle x y:=fun h↦bY ((le_sup_left:SameCycle.setoid σ≤ag σ θ) h)
 have tX:¬(σ*θ).SameCycle x y:=fun h↦bY (bE σ θ (ag σ θ) le_sup_left le_sup_right h)
 have hv:=bB σ tW
 have hf:=bB (σ*θ) tX
 have hc:ag (swap x y*σ) θ x y:=
  (le_sup_left:SameCycle.setoid (swap x y*σ)≤ag (swap x y*σ) θ) (d5 σ tW)
 have hr:=dt σ θ x y
 rw[dh _ hc]at hr
 have xG:=dz (ag σ θ) bY
 unfold a7 at hp⊢
 rw[hr,mul_assoc]
 omega
omit [DecidableEq D] [DecidableEq E]in
lemma mS{B:Type*}[Fintype B](f:D→B)(hf:Function.Surjective f):
  bO (Setoid.ker f)=Fintype.card B:=by
 let e:Quotient (Setoid.ker f)≃B:=Equiv.ofBijective
  (Quotient.lift f (fun _ _ h↦h)) (by
    constructor
    ·intro x y
     induction x using Quotient.inductionOn with | h x=>
      induction y using Quotient.inductionOn with | h y=>
       exact fun h↦Quotient.sound h
    ·intro b;obtain⟨d,rfl⟩:=hf b;exact⟨Quotient.mk _ d,rfl⟩)
 exact Fintype.card_congr e
omit [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]in
lemma qQ(σ:Perm D)(τ:Perm E)(n:ℤ):
  (σ.sumCongr τ)^n=(σ^n).sumCongr (τ^n):=by
 exact(map_zpow (sumCongrHom D E) (σ,τ) n).symm
omit [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]in
lemma mT (σ:Perm D)(τ:Perm E)(x y:D⊕E):
  (σ.sumCongr τ).SameCycle x y↔
    Sum.map (Quotient.mk (SameCycle.setoid σ)) (Quotient.mk (SameCycle.setoid τ)) x=
    Sum.map (Quotient.mk (SameCycle.setoid σ)) (Quotient.mk (SameCycle.setoid τ)) y:=by
 cases x<;>cases y<;>
  simp only[SameCycle,qQ,Equiv.Perm.sumCongr_apply,Sum.map_inl,Sum.map_inr,
   Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,exists_const]
 ·exact⟨fun h↦Quotient.sound (s:=SameCycle.setoid σ) h,fun h↦Quotient.exact h⟩
 ·exact⟨fun h↦Quotient.sound (s:=SameCycle.setoid τ) h,fun h↦Quotient.exact h⟩
omit [DecidableEq D] [DecidableEq E]in
lemma ff(σ:Perm D)(τ:Perm E):
  ax (σ.sumCongr τ)=ax σ+ax τ:=by
 let f:D⊕E→jK σ⊕jK τ:=Sum.map (Quotient.mk _) (Quotient.mk _)
 have hf:Function.Surjective f:=by
  rintro(x|y)
  ·exact⟨Sum.inl x.out,congrArg Sum.inl x.out_eq⟩
  ·exact⟨Sum.inr y.out,congrArg Sum.inr y.out_eq⟩
 rw[d7 (σ.sumCongr τ) f hf (mT σ τ),Fintype.card_sum]
 rfl
lemma eR(σ θ:Perm D)(τ η:Perm E):
  ag (σ.sumCongr τ) (θ.sumCongr η)=
   Setoid.ker (Sum.map (Quotient.mk (ag σ θ)) (Quotient.mk (ag τ η))):=by
 let f:=Sum.map (Quotient.mk (ag σ θ)) (Quotient.mk (ag τ η))
 apply le_antisymm
 ·apply sup_le
  ·apply bj
   intro d
   cases d with
   | inl d=>exact congrArg Sum.inl (Quotient.sound ((le_sup_left:SameCycle.setoid σ≤ag σ θ) SameCycle.rfl.apply_left))
   | inr d=>exact congrArg Sum.inr (Quotient.sound ((le_sup_left:SameCycle.setoid τ≤ag τ η) SameCycle.rfl.apply_left))
  ·apply bj
   intro d
   cases d with
   | inl d=>exact congrArg Sum.inl (Quotient.sound ((le_sup_right:SameCycle.setoid θ≤ag σ θ) SameCycle.rfl.apply_left))
   | inr d=>exact congrArg Sum.inr (Quotient.sound ((le_sup_right:SameCycle.setoid η≤ag τ η) SameCycle.rfl.apply_left))
 ·intro x y h
  change f x=f y at h
  cases x with
  | inl x=>
   cases y with
   | inl y=>
    exact kS Sum.inl σ θ _ _ (fun _↦rfl) (fun _↦rfl) (Quotient.exact (Sum.inl.inj h))
   | inr y=>simp only[f,Sum.map_inl,Sum.map_inr,Sum.inl_ne_inr]at h
  | inr x=>
   cases y with
   | inl y=>simp only[f,Sum.map_inl,Sum.map_inr,Sum.inr_ne_inl]at h
   | inr y=>
    exact kS Sum.inr τ η _ _ (fun _↦rfl) (fun _↦rfl) (Quotient.exact (Sum.inr.inj h))
lemma kT (σ θ:Perm D)(τ η:Perm E)(fZ:a7 σ θ)(f0:a7 τ η):
  a7 (σ.sumCongr τ) (θ.sumCongr η):=by
 have hf:Function.Surjective (Sum.map (Quotient.mk (ag σ θ)) (Quotient.mk (ag τ η))):=by
  rintro(x|y)
  ·exact⟨Sum.inl x.out,congrArg Sum.inl x.out_eq⟩
  ·exact⟨Sum.inr y.out,congrArg Sum.inr y.out_eq⟩
 unfold a7 at fZ f0⊢
 rw[eR,mS _ hf,Fintype.card_sum]
 have he:(σ.sumCongr τ)*(θ.sumCongr η)=(σ*θ).sumCongr (τ*η):=by
  exact(map_mul (sumCongrHom D E) (σ,τ) (θ,η)).symm
 rw[he,ff,ff,ff,Fintype.card_sum]
 change _=_+2*(bO (ag σ θ)+bO (ag τ η))
 omega
omit [Fintype E] [DecidableEq E] [DecidableEq D]in
lemma ny(σ:Perm D):a7 σ 1:=by
 have ho:SameCycle.setoid (1:Perm D)=⊥:=by ext x y;exact sameCycle_one
 unfold a7 ag
 rw[ho,sup_bot_eq,mul_one,lY]
 change ax σ+Fintype.card D+ax σ=Fintype.card D+2*ax σ
 omega
end aC
end bX
namespace bX
namespace aC
section
open Equiv Equiv.Perm
open scoped Classical
variable{D:Type*}[DecidableEq D][Finite D]
def Circle(σ:Perm D)(o:D)(l:List D):Prop:=
 (o::(l++[o])).IsChain (fun x y↦σ x=y)
omit [Finite D] [DecidableEq D]in
lemma oW(σ:Perm D)(o x:D)(l:List D)
  (hc:(x::(l++[o])).IsChain (fun x y↦σ x=y)){d:D}(hd:d∈x::l):
  σ d∈l++[o]:=by
 induction l generalizing x with
 | nil=>
  have r8:d=x:=by simpa using hd
  have hh:σ x=o:=by simpa using hc
  simp[r8,hh]
 | cons y l ih=>
  have hh:=List.isChain_cons_cons.mp hc
  rcases List.mem_cons.mp hd with rfl | hd
  ·simp only[hh.1,List.cons_append,List.mem_cons,true_or]
  ·exact List.mem_cons_of_mem _ (ih y hh.2 hd)
omit [DecidableEq D]in
lemma pX(σ:Perm D)(o:D)(l:List D)(hc:Circle σ o l)(d:D):
  σ.SameCycle o d↔d∈o::l:=by
 have hm:∀d∈o::l,σ d∈o::l:=by
  intro d hd
  have hh:=oW σ o o l hc hd
  simpa[or_comm]using hh
 constructor
 ·intro hd
  obtain⟨n,hn⟩:=hd.exists_nat_pow_eq
  have hi:∀n:ℕ,(σ^n) o∈o::l:=by
   intro n;induction n with
   | zero=>exact List.mem_cons_self
   | succ n ih=>rw[pow_succ',mul_apply];exact hm _ ih
  exact hn▸hi n
 ·intro hd
  let:Trans σ.SameCycle σ.SameCycle σ.SameCycle:=⟨fun fZ f0↦fZ.trans f0⟩
  have yk:(o::(l++[o])).IsChain σ.SameCycle:=
   List.IsChain.imp (R:=fun x y↦σ x=y) (fun x y h↦h▸SameCycle.rfl.apply_right) hc
  rcases List.mem_cons.mp hd with rfl | hd
  ·exact SameCycle.rfl
  ·exact yk.rel_cons (List.mem_append.mpr (Or.inl hd))
omit [DecidableEq D]in
lemma pY(σ:Perm D){x y z:D}(hx:σ x=y)(hy:σ y=x)
  (hz:σ.SameCycle x z):z=x∨z=y:=by
 obtain⟨n,hn⟩:=hz.exists_nat_pow_eq
 have hi:∀n:ℕ,(σ^n) x=x∨(σ^n) x=y:=by
  intro n;induction n with
  | zero=>exact Or.inl rfl
  | succ n ih=>rw[pow_succ',mul_apply];rcases ih with h | h<;>simp only[h,hx,hy,true_or,or_true]
 simpa only[hn]using hi n
omit [Finite D]in
lemma sR(σ:Perm D)(ek bI:List D){d x y:D}
  (hc:(ek++d::x::y::bI).IsChain (fun x y↦σ x=y))
  (bY:x≠y)(oG:∀z∈ek++d::bI,z≠x∧z≠y):
  (ek++d::bI).IsChain (fun a b↦cL (cL σ x) y a=b):=by
 obtain⟨wP,hd,jM,tk⟩:=by
  simpa only[List.isChain_append_cons_cons,List.isChain_cons_cons]using hc
 apply List.isChain_split.mpr
 constructor
 ·apply wP.imp_of_mem_imp
  intro a b ha hb uI
  have vy:a∈ek++d::bI:=by
   simpa only[List.mem_append,List.mem_singleton,List.mem_cons]using
    (List.mem_append.mp ha).imp_right (fun h↦Or.inl (List.mem_singleton.mp h))
  have wQ:b∈ek++d::bI:=by
   simpa only[List.mem_append,List.mem_singleton,List.mem_cons]using
    (List.mem_append.mp hb).imp_right (fun h↦Or.inl (List.mem_singleton.mp h))
  rw[cd σ bY jM (oG a vy).1 (oG a vy).2,uI,if_neg (oG b wQ).1]
 ·cases bI with
  | nil=>exact List.IsChain.singleton _
  | cons z bI=>
   obtain⟨wR,tf⟩:=List.isChain_cons_cons.mp tk
   apply List.isChain_cons_cons.mpr
   constructor
   ·rw[cd σ bY jM (oG d (by simp)).1 (oG d (by simp)).2,hd,if_pos rfl,wR]
   ·apply tf.imp_of_mem_imp
    intro a b ha hb uI
    have vy:a∈ek++d::z::bI:=by simp only[List.mem_append,List.mem_cons];exact Or.inr (Or.inr (List.mem_cons.mp ha))
    have wQ:b∈ek++d::z::bI:=by simp only[List.mem_append,List.mem_cons];exact Or.inr (Or.inr (List.mem_cons.mp hb))
    rw[cd σ bY jM (oG a vy).1 (oG a vy).2,uI,if_neg (oG b wQ).1]
end
end aC
end bX
namespace bX
namespace aC
open Equiv Equiv.Perm
open scoped Classical
variable{D E B:Type*}[DecidableEq D][DecidableEq E]
def eA(σ:Perm D)(τ:Perm E)(o:D)(p:E):Perm (D⊕E):=
 cL (swap (Sum.inl o) (Sum.inr p)*(σ.sumCongr τ)) (Sum.inr p)
lemma oX(σ:Perm D)(τ:Perm E)(o:D)(p:E)(d:D):
  eA σ τ o p (Sum.inl d)=
   if σ d=o then(if τ p=p then Sum.inl o else Sum.inr (τ p))else Sum.inl (σ d):=by
 rw[eA,cz _ _ _ (by simp)]
 simp only[mul_apply,Equiv.Perm.sumCongr_apply,Sum.map_inl,Sum.map_inr]
 by_cases hd:σ d=o
 ·rw[hd,swap_apply_left,if_pos rfl,if_pos rfl]
  by_cases hp:τ p=p
  ·rw[hp,swap_apply_right,if_pos rfl]
  ·rw[swap_apply_of_ne_of_ne (by simp) (by simpa using hp),if_neg hp]
 ·rw[swap_apply_of_ne_of_ne (by simpa using hd) (by simp),if_neg (by simp),if_neg hd]
lemma oY(σ:Perm D)(τ:Perm E)(o:D)(p d:E)(hd:d≠p):
  eA σ τ o p (Sum.inr d)=if τ d=p then Sum.inl o else Sum.inr (τ d):=by
 rw[eA,cz _ _ _ (by simpa using hd)]
 simp only[mul_apply,Equiv.Perm.sumCongr_apply,Sum.map_inr]
 by_cases hp:τ d=p
 ·rw[hp,swap_apply_right,if_neg (by simp),if_pos rfl]
 ·rw[swap_apply_of_ne_of_ne (by simp) (by simpa using hp),if_neg (by simpa using hp),if_neg hp]
lemma pZ(σ:Perm D)(τ:Perm E)(o:D)(p:E):
  eA σ τ o p (Sum.inr p)=Sum.inr p:=fX _ _
omit [DecidableEq E]in
lemma kU(σ:Perm D)(F:B→B)(f:D→B)(o:D)(q:B)
  (x:D)(l:List D)(hc:(x::(l++[o])).IsChain (fun a b↦σ a=b))
  (oG:o∉l)(hf:∀d∈x::l,F (f d)=if σ d=o then q else f (σ d)):
  (f x::(l.map f++[q])).IsChain (fun a b↦F a=b):=by
 induction l generalizing x with
 | nil=>
  have hh:σ x=o:=by simpa using hc
  simp only[List.map_nil,List.nil_append,List.isChain_cons_cons,List.isChain_singleton,and_true,
   hf x (by simp),hh,ite_true]
 | cons d l ih=>
  obtain⟨yl,ht⟩:=List.isChain_cons_cons.mp hc
  have hd:d≠o:=fun h↦oG (by simp[h])
  apply List.isChain_cons_cons.mpr
  constructor
  ·rw[hf x (by simp),yl,if_neg hd]
  ·exact ih d ht (fun h↦oG (by simp[h])) (fun z hz↦hf z (by simp only[List.mem_cons]at hz⊢;tauto))
lemma p0[Finite D][Finite E](σ:Perm D)(τ:Perm E)(o:D)(p:E)
  (l:List D)(m:List E)(hc:Circle σ o l)(hd:Circle τ p m)
  (oG:o∉l)(wS:p∉m):
  Circle (eA σ τ o p) (Sum.inl o) (l.map Sum.inl++m.map Sum.inr):=by
 have hl:=kU σ (eA σ τ o p) Sum.inl o
  (if τ p=p then Sum.inl o else Sum.inr (τ p)) o l hc oG
  (fun d _↦oX σ τ o p d)
 cases m with
 | nil=>
  have hp:τ p=p:=by simpa only[Circle,List.nil_append,List.isChain_cons_cons,List.isChain_singleton,and_true]using hd
  simpa only[Circle,List.map_nil,List.append_nil,hp,ite_true]using hl
 | cons d m=>
  have ym:τ p=d:=(List.isChain_cons_cons.mp hd).1
  have yo:=(List.isChain_cons_cons.mp hd).2
  have r4:d≠p:=fun h↦wS (by simp[h])
  have uJ:(Sum.inl o::(l.map Sum.inl++[Sum.inr d])).IsChain (fun a b↦eA σ τ o p a=b):=by
   simpa only[ym,if_neg r4]using hl
  have hm:=kU τ (eA σ τ o p) Sum.inr p (Sum.inl o) d m yo
   (fun h↦wS (by simp[h])) (fun z hz↦oY σ τ o p z (fun h↦wS (h▸hz)))
  change(Sum.inl o::((l.map Sum.inl++Sum.inr d::m.map Sum.inr)++[Sum.inl o])).IsChain _
  have hx:((Sum.inl o::l.map Sum.inl)++Sum.inr d::(m.map Sum.inr++[Sum.inl o])).IsChain
    (fun a b↦eA σ τ o p a=b):=
   List.isChain_split.mpr ⟨by simpa only[List.cons_append]using uJ,hm⟩
  simpa only[List.cons_append,List.append_assoc]using hx
lemma p3[Fintype D][Fintype E](σ θ:Perm D)(τ η:Perm E)
  (o:D)(p:E)(fZ:a7 σ θ)(f0:a7 τ η):
  a7 (eA σ τ o p) (θ.sumCongr η):=by
 have hc:¬ag (σ.sumCongr τ) (θ.sumCongr η) (Sum.inl o) (Sum.inr p):=by
  rw[eR]
  change¬Sum.inl (Quotient.mk (ag σ θ) o)=Sum.inr (Quotient.mk (ag τ η) p)
  simp
 have hp:=g1 (σ.sumCongr τ) (θ.sumCongr η) hc (kT σ θ τ η fZ f0)
 let μ:=swap (Sum.inl o) (Sum.inr p)*(σ.sumCongr τ)
 by_cases he:μ (Sum.inr p)=Sum.inr p
 ·have hh:cL μ (Sum.inr p)=μ:=by ext d;simp[cL,he]
  change a7 (cL μ (Sum.inr p)) _
  rw[hh]
  exact hp
 ·exact cW μ (θ.sumCongr η) (Ne.symm he) SameCycle.rfl.apply_right hp
end aC
namespace aC
open Equiv Equiv.Perm
open scoped Classical
variable{D:Type*}[Fintype D][DecidableEq D]
lemma jd(σ θ:Perm D){x y:D}
  (hv:¬σ.SameCycle x y)(hf:(σ*θ).SameCycle x y)(hp:a7 σ θ):
  a7 (swap x y*σ) θ:=by
 have gU:x≠y:=fun h↦hv (h▸SameCycle.rfl)
 have hn:=bB σ hv
 have hm:=bh (σ*θ) gU hf
 have hc:ag (swap x y*σ) θ x y:=
  (le_sup_left:SameCycle.setoid (swap x y*σ)≤ag (swap x y*σ) θ) (d5 σ hv)
 have hd:ag σ θ x y:=bE σ θ _ le_sup_left le_sup_right hf
 have hr:=dt σ θ x y
 rw[dh _ hc,dh _ hd]at hr
 unfold a7 at hp⊢
 rw[hr,mul_assoc]
 omega
omit [DecidableEq D]in
lemma oj(θ:Perm D):a7 1 θ:=by
 have h:=ny θ
 unfold a7 ag at h⊢
 simpa only[one_mul,mul_one,sup_comm,Nat.add_comm (ax (1:Perm D))]using h
def oH(σ:Perm D)(o:D):Perm (D⊕Bool):=
 swap (Sum.inl o) (Sum.inr true)*
  (swap (Sum.inl (σ o)) (Sum.inr false)*(σ.sumCongr 1))
lemma oZ(σ θ:Perm D)(o:D)(ho:θ o=o)(hp:a7 σ θ):
  a7 (oH σ o) (θ.sumCongr (swap false true)):=by
 let τ:=σ.sumCongr (1:Perm Bool)
 let η:=θ.sumCongr (swap false true)
 let α:=swap (Sum.inl (σ o)) (Sum.inr false)*τ
 have hc:¬ag τ η (Sum.inl (σ o)) (Sum.inr false):=by
  rw[eR]
  change¬Sum.inl _=Sum.inr _
  simp
 have yp:=g1 τ η hc (kT σ θ 1 (swap false true) hp (oj _))
 have hy:α (Sum.inr true)=Sum.inr true:=by simp[α,τ,swap_apply_def]
 have hv:¬α.SameCycle (Sum.inl o) (Sum.inr true):=fun h↦Sum.inl_ne_inr (h.eq_of_right hy)
 have hf:(α*η).SameCycle (Sum.inl o) (Sum.inr true):=by
  have he:((α*η)^2) (Sum.inl o)=Sum.inr true:=by
   simp[pow_two,α,τ,η,ho,swap_apply_def]
  exact⟨(2:ℤ),by simpa only[zpow_ofNat]using he⟩
 exact jd α η hv hf yp
end aC
end bX
namespace af.aE
open Equiv Equiv.Perm bX.aC
variable{D:Type}
lemma rC[Fintype D](σ:Perm D):
  bd σ=SameCycle.setoid σ:=by
 classical
 apply le_antisymm
 ·intro x y h
  change Relation.EqvGen (fun d e=>σ d=e) x y at h
  induction h with
  | rel a b uI=>
   subst b
   exact SameCycle.rfl.apply_right
  | refl _=>exact SameCycle.rfl
  | symm _ _ _ ih=>exact(SameCycle.setoid σ).symm ih
  | trans _ _ _ _ _ ih jk=>exact(SameCycle.setoid σ).trans' ih jk
 ·apply bj
  intro d
  exact(bd σ).symm (Relation.EqvGen.rel _ _ rfl)
lemma o0(σ θ:Perm D)[Fintype D][DecidableEq D]:
  (Nat.card (Quotient (bd σ))+Nat.card (Quotient (bd θ))+
    Nat.card (Quotient (bd (σ*θ)))=
    Nat.card D+2*Nat.card (Quotient (bd σ⊔bd θ)))↔a7 σ θ:=by
 classical
 have h (s:Setoid D):bO s=Nat.card (Quotient s):=by
  unfold bO
  exact Nat.card_eq_fintype_card.symm
 simp only[rC,a7,h,ax,jK,ag,←Nat.card_eq_fintype_card]
lemma a1.c6{G:Type*}[Group G]{m:ℕ}(r:a1 G m D)
  [Fintype D][DecidableEq D]:
  r.ew↔a7 r.σ r.θ:=
 o0 r.σ r.θ
lemma a1.l0[Fintype D]{G:Type*}[Group G]{m:ℕ}(r:a1 G m D):
  r.cO↔bX.aC.ag r.σ r.θ=⊤:=by
 simp only[a1.cO,a1.ag,rC,bX.aC.ag]
end af.aE
namespace af.aE
variable{G:Type*}[Group G]{m:ℕ}{D V:Type}{aj:Fin m→dn G m}{r:a1 G m D}
lemma cG.qv(A:cG aj V r)(P:D→Prop)
  (hs:∀d,P (r.σ d)↔P d)(v:V)(i:(aj (A.cU v)).gk):
  P (A.bQ ⟨v,i⟩)↔P (A.bQ ⟨v,0⟩):=by
 induction i using Fin.induction with
 | zero=>rfl
 | succ k ih=>
  refine Iff.trans ?_ ih
  by_cases h:A.bA v=1
  ·have nZ:=hs (A.bQ ⟨v,k.castSucc⟩)
   rw[A.next,if_pos h]at nZ
   simpa only[dn.next,Fin.lastCases_castSucc]using nZ
  ·have nZ:=hs (A.bQ ⟨v,k.succ⟩)
   rw[A.next,if_neg h]at nZ
   simpa only[dn.iq,Fin.cases_succ]using nZ.symm
def a1.restrict(r:a1 G m D)(P:D→Prop)
  (hs:∀d,P (r.σ d)↔P d)(ht:∀d,P (r.θ d)↔P d):
  a1 G m (Subtype P) where
 σ:=r.σ.subtypePerm hs
 θ:=r.θ.subtypePerm ht
 aU d:=r.aU d.val
 a6 d:=r.a6 d.val
 aR d:=r.aR d.val
 a2 d:=Subtype.ext (r.a2 d.val)
 cF d:=r.cF d.val
 cn d:=r.cn d.val
lemma cG.nA[Fintype V](A:cG aj V r)
  (h:gV aj)(P:D→Prop)[Fintype (Subtype P)]
  (hs:∀d,P (r.σ d)↔P d)(ht:∀d,P (r.θ d)↔P d)
  (hc:(r.restrict P hs ht).cO)(hp:(r.restrict P hs ht).ew)
  (u:D→G)(p:D)(hm:P p)
  (o1:∀d,P d→∃z,A.bQ z=d)
  (hu:∀d,P d→d≠p→ r.aR d=u (r.θ d)*(u (r.σ d))⁻¹):
  r.aR p=u (r.θ p)*(u (r.σ p))⁻¹:=by
 classical
 let W:={v:V//P (A.bQ ⟨v,0⟩)}
 let f:(Σ v:W,(aj (A.cU v.val)).gk)→Subtype P:=fun z=>
  ⟨A.bQ ⟨z.1.val,z.2⟩,(A.qv P hs _ _).mpr z.1.property⟩
 have wT:Function.Injective f:=by
  rintro⟨⟨v,hv⟩,i⟩ ⟨⟨w,hw⟩,j⟩ he
  have ko:(⟨v,i⟩:Σ v:V,(aj (A.cU v)).gk)=⟨w,j⟩:=
   A.bQ.injective (congrArg Subtype.val he)
  cases ko
  rfl
 have vz:Function.Surjective f:=by
  rintro⟨d,hd⟩
  obtain⟨⟨v,i⟩,hi⟩:=o1 d hd
  have hv:=(A.qv P hs v i).mp (hi.symm▸hd)
  exact⟨⟨⟨v,hv⟩,i⟩,Subtype.ext hi⟩
 let A':cG aj W (r.restrict P hs ht):=
  { cU := fun v => A.cU v.val
    bA:=fun v=>A.bA v.val
    cV:=fun v=>A.cV v.val
    bQ:=⟨f,wT⟩
    next:=fun v i=>Subtype.ext (A.next v.val i)
    aU:=fun v i=>A.aU v.val i
    a6:=fun v i=>A.a6 v.val i
    b9:=fun v i=>A.b9 v.val i}
 let C:au aj (Subtype P) W:=⟨r.restrict P hs ht,A',vz⟩
 exact h _ _ C hc hp (fun d=>u d.val) ⟨p,hm⟩
  (fun d hd=>hu d.val d.property (fun e=>hd (Subtype.ext e)))
open Equiv.Perm bX.aC
lemma cG.mU[Fintype D][Fintype V][DecidableEq D]
  (A:cG aj V r)(h:gV aj)(hp:r.ew)
  (u:D→G)(p:D)
  (o1:∀d,ag r.σ r.θ p d→∃z,A.bQ z=d)
  (hu:∀d,ag r.σ r.θ p d→d≠p→
    r.aR d=u (r.θ d)*(u (r.σ d))⁻¹):
  r.aR p=u (r.θ p)*(u (r.σ p))⁻¹:=by
 classical
 let S:=ag r.σ r.θ
 let c:Quotient S:=Quotient.mk S p
 let P (d:D):=Quotient.mk S d=c
 have hs (d:D):P (r.σ d)↔P d:=by
  have he:Quotient.mk S (r.σ d)=Quotient.mk S d:=
   Quotient.sound ((le_sup_left:SameCycle.setoid r.σ≤S) SameCycle.rfl.apply_left)
  unfold P
  rw[he]
 have ht (d:D):P (r.θ d)↔P d:=by
  have he:Quotient.mk S (r.θ d)=Quotient.mk S d:=
   Quotient.sound ((le_sup_right:SameCycle.setoid r.θ≤S) SameCycle.rfl.apply_left)
  unfold P
  rw[he]
 have r7 {d:D} (hd:P d):S p d:=S.symm' (Quotient.exact hd)
 refine A.nA h P hs ht ?_ ?_ u p rfl
  (fun d hd=>o1 d (r7 hd)) (fun d hd=>hu d (r7 hd))
 ·exact(r.restrict P hs ht).l0.mpr (ki r.σ r.θ c)
 ·exact(r.restrict P hs ht).c6.mpr
   (qO r.σ r.θ (r.c6.mp hp) c)
end af.aE
namespace bX
namespace aC
section
open Equiv Equiv.Perm
open scoped Classical
variable{D A:Type*}[Fintype D][DecidableEq D][Group A]
omit [Fintype D]in
lemma eO(θ:Perm D){x y:D}(ht:θ x=y):
  aS θ x y=swap x y*θ:=by
 simp only[aS,ht,swap_self]
 change swap x y*(1*θ*1)=_
 simp only[one_mul,mul_one]
omit [Fintype D]in
lemma je(θ:Perm D)(cY:∀d,θ (θ d)=d)
  {x y:D}(bY:x≠y)(hx:θ x≠x)(hy:θ y≠y):
  ∀d,aS θ x y (aS θ x y d)=d:=by
 by_cases ht:θ x=y
 ·rw[eO θ ht]
  have t8:θ y=x:=by simpa only[cY]using(congrArg θ ht).symm
  intro d
  by_cases hd:d=x
  ·subst d;simp only[mul_apply,ht,swap_apply_right]
  by_cases r8:d=y
  ·subst d;simp only[mul_apply,t8,swap_apply_left]
  have gG:θ d≠x:=fun h↦r8 (by simpa only[cY,ht]using congrArg θ h)
  have ir:θ d≠y:=fun h↦hd (by simpa only[cY,t8]using congrArg θ h)
  simp only[mul_apply,swap_apply_of_ne_of_ne gG ir,cY,swap_apply_of_ne_of_ne hd r8]
 ·exact gv θ cY bY hx ht hy
omit [Fintype D]in
lemma eS(θ:Perm D)(cY:∀d,θ (θ d)=d)
  {x y:D}(bY:x≠y)(hx:θ x≠x)(hy:θ y≠y):
  aS θ x y x=x∧aS θ x y y=y:=by
 by_cases ht:θ x=y
 ·have rp:θ y=x:=by simpa only[cY]using(congrArg θ ht).symm
  rw[eO θ ht]
  simp only[mul_apply,ht,rp,swap_apply_left,swap_apply_right,and_self]
 ·exact⟨(cp θ cY bY hx ht hy).1,(cp θ cY bY hx ht hy).2.1⟩
def gH(t:D→ℤ)(x y:D)(d:D):ℤ:=if d=x∨d=y then 0 else t d
omit [Fintype D]in
lemma d0(t:D→ℤ){x y d:D}(gG:d≠x)(ir:d≠y):
  gH t x y d=t d:=if_neg (not_or_intro gG ir)
omit [Fintype D]in
lemma l1(θ:Perm D)(cY:∀d,θ (θ d)=d)
  (t:D→ℤ)(ht:∀d,t (θ d)=-t d)
  {x y:D}(bY:x≠y)(hx:θ x≠x)(hy:θ y≠y)(o2:t y=-t x):
  ∀d,gH t x y (aS θ x y d)=-gH t x y d:=by
 have hf:=eS θ cY bY hx hy
 intro d
 by_cases gG:d=x
 ·subst d;rw[hf.1];simp[gH]
 by_cases ir:d=y
 ·subst d;rw[hf.2];simp[gH]
 have vn:aS θ x y d≠x:=fun h↦gG ((aS θ x y).injective (h.trans hf.1.symm))
 have t8:aS θ x y d≠y:=fun h↦ir ((aS θ x y).injective (h.trans hf.2.symm))
 rw[d0 t vn t8,d0 t gG ir]
 by_cases uk:θ x=y
 ·have wU:θ y=x:=by simpa only[cY]using(congrArg θ uk).symm
  rw[eO θ uk,mul_apply,swap_apply_of_ne_of_ne]
  ·exact ht d
  ·exact fun h↦ir (by simpa only[cY,uk]using congrArg θ h)
  ·exact fun h↦gG (by simpa only[cY,wU]using congrArg θ h)
 ·have hs:=cp θ cY bY hx uk hy
  by_cases r4:d=θ x
  ·subst d;rw[hs.2.2.1,ht,ht,o2]
  by_cases tY:d=θ y
  ·subst d;rw[hs.2.2.2,ht,ht,o2];omega
  rw[c5 θ cY gG ir r4 tY,ht]
omit [Fintype D] [Group A]in
lemma iH(θ:Perm D)(cY:∀d,θ (θ d)=d)
  (u:D→A){x y:D}(bY:x≠y)(hx:θ x≠x)(hy:θ y≠y)
  (uQ:u (θ x)=u y){d:D}(gG:d≠x)(ir:d≠y)(r4:d≠θ x):
  u (aS θ x y d)=u (θ d):=by
 by_cases ht:θ x=y
 ·have wU:θ y=x:=by simpa only[cY]using(congrArg θ ht).symm
  rw[eO θ ht,mul_apply,swap_apply_of_ne_of_ne]
  ·exact fun h↦ir (by simpa only[cY,ht]using congrArg θ h)
  ·exact fun h↦gG (by simpa only[cY,wU]using congrArg θ h)
 ·by_cases tY:d=θ y
  ·subst d;rw[(cp θ cY bY hx ht hy).2.2.2,cY,uQ]
  ·rw[c5 θ cY gG ir r4 tY]
end
end aC
end bX
namespace af.aE
open Equiv Equiv.Perm bX.aC
variable{G:Type*}[Group G]{m:ℕ}{D V:Type}{aj:Fin m→dn G m}
lemma kV{D:Type}[DecidableEq D](θ:Perm D)(cY:∀d,θ (θ d)=d)
  (c:D→Fin m)(ht:∀d,c (θ d)=c d){x y:D}
  (bY:x≠y)(hx:θ x≠x)(hy:θ y≠y)(hc:c x=c y):
  ∀d,c (aS θ x y d)=c d:=by
 intro d
 have hf:=eS θ cY bY hx hy
 by_cases gG:d=x
 ·rw[gG,hf.1]
 by_cases ir:d=y
 ·rw[ir,hf.2]
 by_cases r4:d=θ x
 ·subst d
  rw[(cp θ cY bY hx ir hy).2.2.1,ht,ht,hc]
 exact(iH θ cY c bY hx hy ((ht x).trans hc) gG ir r4).trans (ht d)
lemma an.qR[Fintype D][Fintype V][DecidableEq D]
  (M:an aj D V)(h:gV aj){x y:D}
  (bY:x≠y)(lZ:M.aa.σ x=y)(pR:M.aa.σ y≠x)
  (hx:M.aa.θ x≠x)(hy:M.aa.θ y≠y)
  (hc:M.aa.aU x=M.aa.aU y)(o2:M.aa.a6 y=-M.aa.a6 x)
  (wj:M.aa.aR x=1)
  (rD:∀a,¬M.aa.σ.SameCycle (M.ao.bQ a) x)
  (o1:∀d∈M.aB::M.bS,M.aa.σ.SameCycle d x):
  ∃v:D→G,(∀d,M.aa.aR d=b9 M.aa.σ M.aa.θ v d)∧
   v (M.aa.θ y)=v x:=by
 let σ:=M.aa.σ
 let θ:=M.aa.θ
 let t:=M.aa.a6
 let u:=M.a8
 have cY:∀d,θ (θ d)=d:=M.aa.a2
 have hp:=M.aa.c6.mp M.a7
 change σ x=y at lZ
 change σ y≠x at pR
 change θ x≠x at hx
 change θ y≠y at hy
 by_cases sF:(σ*θ).SameCycle x (θ y)
 swap
 ·obtain⟨v,hv,he⟩:=kR σ θ cY u sF
  exact⟨v,fun d=>(M.c9 d).trans (congrFun hv d).symm,he⟩
 by_cases mV:θ x=y
 ·have rp:θ y=x:=by simpa only[cY]using(congrArg θ mV).symm
  exact⟨u,M.c9,congrArg u rp⟩
 have rp:θ y≠x:=fun h↦mV (by simpa only[cY]using(congrArg θ h).symm)
 have tZ:σ y≠y:=fun h↦bY (σ.injective (lZ.trans h.symm))
 let τ:=swap x (σ y)*σ
 let gl:=cL (cL σ x) y
 let jN:=aS θ x y
 let t':=gH t x y
 have wg:σ.SameCycle x (σ y):=(lZ▸SameCycle.rfl.apply_right).apply_right
 have tX:(σ*θ).SameCycle x (σ y):=by simpa only[mul_apply,cY]using sF.apply_right
 have uR:¬ag τ θ x (σ y):=fY σ θ pR.symm wg tX hp
 have t9:τ x=y:=by simp only[τ,mul_apply,lZ,swap_apply_of_ne_of_ne bY.symm tZ.symm]
 have wV:ag gl jN≤ag τ θ:=by
  have hh:=gw τ θ t9
  rw[←oU σ bY lZ pR]at hh
  exact((ed _ _ _).trans (ed _ _ _)).trans_eq hh
 have sS:=cp θ cY bY hx mV hy
 have uN:gl x=x:=by
  dsimp only[gl];rw[cz _ _ _ bY,fX,if_neg bY]
 have uO:gl y=y:=fX _ _
 have tl (d:D) (hd:σ.SameCycle d x) (gG:d≠x) (ir:d≠y):
   gl.SameCycle d (σ y):=by
  apply(kh (cL σ x) (x:=y) (d:=d) (e:=σ y) (by
   rw[cz _ _ _ bY.symm,if_neg pR];exact tZ) ir tZ).mpr
  apply(kh σ (x:=x) (d:=d) (e:=σ y) (by rw[lZ];exact bY.symm) gG pR).mpr
  exact hd.trans wg
 have o3:∀d,ag gl jN (θ x) d→∃vi,M.ao.bQ vi=d:=by
  intro d hd
  rcases M.gs d with h | h | h
  ·exact h
  ·have gG:d≠x:=fun he↦hx (cZ gl jN uN sS.1 ((ag gl jN).symm' (he▸hd))).symm
   have ir:d≠y:=fun he↦mV (cZ gl jN uO sS.2.1 ((ag gl jN).symm' (he▸hd))).symm
   apply False.elim
   apply uR
   exact(ag τ θ).trans' ((le_sup_right:SameCycle.setoid θ≤ag τ θ) SameCycle.rfl.apply_right)
    (wV ((ag gl jN).trans' hd ((le_sup_left:SameCycle.setoid gl≤ag gl jN) (tl d (o1 d h) gG ir))))
  ·change σ d=d∧θ d=d at h
   have gG:d≠x:=fun he↦hx (he▸h.2)
   have ir:d≠y:=fun he↦hy (he▸h.2)
   have r4:d≠θ x:=fun he↦hx (by simpa only[he,cY]using h.2.symm)
   have tY:d≠θ y:=fun he↦hy (by simpa only[he,cY]using h.2.symm)
   have wW:gl d=d:=by dsimp only[gl];rw[cd σ bY lZ gG ir,h.1,if_neg gG]
   have wX:jN d=d:=by dsimp only[jN];rw[c5 θ cY gG ir r4 tY,h.2]
   exact False.elim (r4 (cZ gl jN wW wX ((ag gl jN).symm' hd)))
 have jP (a:Σ v,(aj (M.ao.cU v)).gk):
   M.ao.bQ a≠x∧M.ao.bQ a≠y:=by
  constructor
  ·exact fun he=>rD a (he▸SameCycle.rfl)
  ·intro he
   apply rD a
   change σ.SameCycle _ _
   rw[he,←lZ]
   exact SameCycle.rfl.apply_left
 have nB (v:V) (i:(aj (M.ao.cU v)).gk):
   gl (M.ao.bQ ⟨v,i⟩)=σ (M.ao.bQ ⟨v,i⟩):=by
  dsimp only[gl]
  rw[cd σ bY lZ (jP _).1 (jP _).2,if_neg]
  unfold σ
  rw[M.ao.next]
  exact(jP _).1
 let r:a1 G m D:={
  M.aa with
  σ:=gl
  θ:=jN
  a6:=t'
  a2:=gv θ cY bY hx mV hy
  cF:=kV θ cY _ M.aa.cF bY hx hy hc
  cn:=l1 θ cY t M.aa.cn bY hx hy o2}
 let A:cG aj V r:={
  cU:=M.ao.cU
  bA:=M.ao.bA
  cV:=M.ao.cV
  bQ:=M.ao.bQ
  next:=fun v i=>(nB v i).trans (M.ao.next v i)
  aU:=M.ao.aU
  a6:=fun v i=>(d0 t (jP _).1 (jP _).2).trans (M.ao.a6 v i)
  b9:=M.ao.b9}
 have uQ:u (θ x)=u y:=by
  apply mul_inv_eq_one.mp
  have hh:u (θ x)*(u (σ x))⁻¹=1:=(M.c9 x).symm.trans wj
  rwa[lZ]at hh
 have hh:=A.mU h
  (r.c6.mpr (oV σ θ cY bY lZ pR hx hy hp)) u (θ x) o3 (by
    intro d hd gU
    obtain⟨⟨v,i⟩,rfl⟩:=o3 d hd
    change M.aa.aR _=u (jN _)*(u (gl _))⁻¹
    rw[nB,iH θ cY u bY hx hy uQ (jP _).1 (jP _).2 gU]
    exact M.c9 _)
 obtain⟨⟨v,i⟩,yq⟩:=o3 (θ x) ((ag gl jN).refl _)
 have ko:=(M.c9 (θ x)).symm.trans hh
 change u (θ (θ x))*(u (σ (θ x)))⁻¹=u (jN (θ x))*(u (gl (θ x)))⁻¹ at ko
 have we:gl (θ x)=σ (θ x):=by simpa only[yq]using nB v i
 rw[we,cY,sS.2.2.1]at ko
 exact⟨u,M.c9,(mul_right_cancel ko).symm⟩
end af.aE
namespace bX
section
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology
namespace c1
variable{S E:Type*}[TopologicalSpace S][CompactSpace S][MeasurableSpace S][BorelSpace S][SecondCountableTopology S][NormedAddCommGroup E][NormedSpace ℝ E]{μ:Measure S}[IsFiniteMeasure μ]
omit [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] [NormedSpace ℝ E]in
lemma gm(f:S→E):HasCompactSupport f:=
 (isClosed_closure:IsClosed (tsupport f)).isCompact
omit [SecondCountableTopology S] [NormedSpace ℝ E]in
lemma fG{f:S→E}(hf:Continuous f):Integrable f μ:=
 hf.integrable_of_hasCompactSupport (gm f)
lemma d8{f df:ℝ→S→E}
  (hf:Continuous (Function.uncurry f))(hd:Continuous (Function.uncurry df))
  (uS:∀t x,HasDerivAt (fun u↦f u x) (df t x) t)(t:ℝ):
  HasDerivAt (fun u↦∫x,f u x∂μ) (∫x,df t x∂μ) t:=by
 have yr:IsCompact (Icc (t-1) (t+1)×ˢ (univ:Set S)):=
  isCompact_Icc.prod isCompact_univ
 obtain⟨C,hC⟩:=(yr.image hd).isBounded.exists_norm_le
 have vA (u:ℝ):AEStronglyMeasurable (f u) μ:=
  (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
 have uT:AEStronglyMeasurable (df t) μ:=
  (hd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
 exact(hasDerivAt_integral_of_dominated_loc_of_deriv_le
  (μ:=μ) (s:=Icc (t-1) (t+1)) (bound:=fun _↦C)
  (Icc_mem_nhds (by linarith) (by linarith))
  (Eventually.of_forall vA)
  (fG (hf.comp (continuous_const.prodMk continuous_id))) uT
  (Eventually.of_forall fun x u hu↦hC _ ⟨(u,x),⟨hu,mem_univ _⟩,rfl⟩)
  (integrable_const C)
  (Eventually.of_forall fun x u _↦uS u x)).2
lemma eH{f df:ℝ→S→E}
  (hf:Continuous (Function.uncurry f))(hd:Continuous (Function.uncurry df))
  (uS:∀t x,HasDerivAt (fun u↦f u x) (df t x) t)
  (tn:∀t,(∫x,f t x∂μ)=∫x,f 0 x∂μ)(t:ℝ):
  (∫x,df t x∂μ)=0:=by
 have wY:(fun u↦∫x,f u x∂μ)=fun _:ℝ↦∫x,f 0 x∂μ:=funext tn
 have h:=d8 (μ:=μ) hf hd uS t
 rw[wY]at h
 exact h.unique (hasDerivAt_const t _)
end c1
open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff
namespace fH
variable{E F:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup F][NormedSpace ℝ F]
lemma iu{n:ℕ}
  {f:E→ ContinuousMultilinearMap ℝ (fun _:Fin n↦E) F}
  {V:Fin n→E→E}(hf:ContDiff ℝ ∞ f)(hV:∀i,ContDiff ℝ ∞ (V i)):
  ContDiff ℝ ∞ (fun x↦f x (V · x)):=by
 induction n with
 | zero=>
  let ev:ContinuousMultilinearMap ℝ (fun _:Fin 0↦E) F→L[ℝ] F:=
   { toFun := fun T ↦ T 0
     map_add':=fun _ _↦rfl
     map_smul':=fun _ _↦rfl
     cont:=by fun_prop}
  convert ev.contDiff.comp hf using 1
  funext x
  exact congrArg (f x) (Subsingleton.elim _ _)
 | succ n ih=>
  have hc:ContDiff ℝ ∞ (fun x↦(f x).curryLeft (V 0 x)):=
   by
    let L:ContinuousMultilinearMap ℝ (fun _:Fin (n+1)↦E) F≃L[ℝ]
      E→L[ℝ] ContinuousMultilinearMap ℝ (fun _:Fin n↦E) F:=
     (continuousMultilinearCurryLeftEquiv ℝ (fun _:Fin (n+1)↦E) F).toContinuousLinearEquiv
    exact(L.contDiff.comp hf).clm_apply (hV 0)
  convert ih hc (fun i↦hV i.succ)using 1
  funext x
  change f x (fun i↦V i x)=f x (Fin.cons (V 0 x) (fun i↦V i.succ x))
  congr 1
  funext i
  exact Fin.cases rfl (fun _↦rfl) i
lemma kW{n:ℕ}{dX:E→E [⋀^Fin n]→L[ℝ] F}
  {V:Fin n→E→E}(hf:ContDiff ℝ ∞ dX)(hV:∀i,ContDiff ℝ ∞ (V i)):
  ContDiff ℝ ∞ (fun x↦dX x (V · x)):=by
 exact iu
  ((toContinuousMultilinearMapCLM ℝ : (E [⋀^Fin n]→L[ℝ] F) →L[ℝ]
    ContinuousMultilinearMap ℝ (fun _:Fin n↦E) F).contDiff.comp hf) hV
end fH
namespace e4
open fH c1 VectorField ContinuousAlternatingMap
open scoped ContDiff
variable{S E:Type*}[TopologicalSpace S][CompactSpace S][MeasurableSpace S][BorelSpace S][SecondCountableTopology S][NormedAddCommGroup E][NormedSpace ℝ E]{μ:Measure S}[IsFiniteMeasure μ]
lemma jQ{n:ℕ}{e:S→E}(he:Continuous e)
  {dX:(ℝ×E)→(ℝ×E) [⋀^Fin (n+1)]→L[ℝ] ℝ}
  (hf:ContDiff ℝ ∞ dX)
  {V:Fin (n+2)→(ℝ×E)→(ℝ×E)}(hV:∀i,ContDiff ℝ ∞ (V i))
  (uU:∀p,V 0 p=(1,0))
  (uV:∀(t:ℝ) (i:Fin (n+2)),i≠0→∀(g:(ℝ×E)→ℝ),
    ContDiff ℝ ∞ g→
    (∫x,fderiv ℝ g (t,e x) (V i (t,e x))∂μ)=0)
  (o4:∀(t:ℝ) (x:S) (i j:Fin (n+1)),i≤j→
    dX (t,e x) (Matrix.vecCons (lieBracket ℝ (V i.castSucc) (V j.succ) (t,e x))
     (j.removeNth (i.castSucc.removeNth (fun l↦V l (t,e x)))))=0)
  (qS:∀(t:ℝ) (x:S),
    extDeriv dX (t,e x) (fun l↦V l (t,e x))=0)(sb se:ℝ):
  (∫x,dX (sb,e x) ((0:Fin (n+2)).removeNth (fun l↦V l (sb,e x)))∂μ)=
  (∫x,dX (se,e x) ((0:Fin (n+2)).removeNth (fun l↦V l (se,e x)))∂μ):=by
 let g (i:Fin (n+2)) (p:ℝ×E):=dX p (i.removeNth (V · p))
 have hg (i):ContDiff ℝ ∞ (g i):=kW hf (fun _↦hV _)
 let f (t:ℝ) (x:S):=g 0 (t,e x)
 let df (t:ℝ) (x:S):=fderiv ℝ (g 0) (t,e x) (1,0)
 have hc:Continuous (fun p:ℝ×S↦(p.1,e p.2)):=
  continuous_fst.prodMk (he.comp continuous_snd)
 have wZ:Continuous (Function.uncurry f):=(hg 0).continuous.comp hc
 have ys:Continuous (Function.uncurry df):=
  ((hg 0).continuous_fderiv (by simp)).comp hc |>.clm_apply continuous_const
 have uS (t:ℝ) (x:S):HasDerivAt (fun u↦f u x) (df t x) t:=by
  exact((hg 0).differentiable (by simp) (t,e x)).hasFDerivAt.comp_hasDerivAt t
   ((hasDerivAt_id t).prodMk (hasDerivAt_const t (e x)))
 have ua (t:ℝ) (x:S):
   (∑i:Fin (n+2),(-1:ℝ)^i.val*fderiv ℝ (g i) (t,e x) (V i (t,e x)))=0:=by
  have hb:(∑i:Fin (n+1),∑j≥i,(-1:ℤ)^(i+j:ℕ)•
    dX (t,e x) (Matrix.vecCons (lieBracket ℝ (V i.castSucc) (V j.succ) (t,e x))
     (j.removeNth (i.castSucc.removeNth (fun l↦V l (t,e x))))))=0:=by
   apply Finset.sum_eq_zero
   intro i _
   apply Finset.sum_eq_zero
   intro j hj
   rw[o4 t x i j (Finset.mem_Ici.mp hj),smul_zero]
  have h:=extDeriv_apply_vectorField (hf.differentiable (by simp) (t,e x))
   (fun i↦(hV i).differentiable (by simp) (t,e x))
  rw[qS t x,hb,sub_zero]at h
  simpa only[g,←Int.cast_smul_eq_zsmul ℝ,Int.cast_pow,Int.cast_neg,Int.cast_one,
   smul_eq_mul]using h.symm
 have yt (t:ℝ):(∫x,df t x∂μ)=0:=by
  have hint (i:Fin (n+2)):Integrable
    (fun x↦(-1:ℝ)^i.val*fderiv ℝ (g i) (t,e x) (V i (t,e x))) μ:=
   fG (continuous_const.mul
    ((((hg i).continuous_fderiv (by simp)).comp (continuous_const.prodMk he)).clm_apply
      ((hV i).continuous.comp (continuous_const.prodMk he))))
  have rB:=congrArg (fun a:S→ℝ↦∫x,a x∂μ) (funext (ua t))
  rw[integral_zero,integral_finsetSum _ (fun i _↦hint i),Fin.sum_univ_succ]at rB
  have hz (i:Fin (n+1)):(∫x,(-1:ℝ)^i.succ.val*
     fderiv ℝ (g i.succ) (t,e x) (V i.succ (t,e x))∂μ)=0:=by
   rw[integral_const_mul,uV t i.succ (Fin.succ_ne_zero _) _ (hg _),mul_zero]
  simpa only[Fin.val_zero,pow_zero,one_mul,hz,Finset.sum_const_zero,
   add_zero,uU,df]using rB
 have hd (t:ℝ):HasDerivAt (fun u↦∫x,f u x∂μ) 0 t:=by
  simpa only[yt]using d8 (μ:=μ) wZ ys uS t
 exact is_const_of_deriv_eq_zero (fun t↦(hd t).differentiableAt) (fun t↦(hd t).deriv) sb se
end e4
namespace c1
open NormedSpace
open scoped ContDiff
variable{B:Type*}[NormedRing B][NormedAlgebra ℝ B][CompleteSpace B][StarRing B][ContinuousStar B][StarModule ℝ B]
local instance:NormedAlgebra ℚ B:= .restrictScalars ℚ ℝ B
def qT (a:skewAdjoint.submodule ℝ B)(t:ℝ):unitary B:=
 ⟨exp (t•(a:B)),exp_mem_unitary_of_mem_skewAdjoint (by
   change star (t•(a:B))=-(t•(a:B))
   rw[star_smul,star_trivial,a.property,smul_neg])⟩
variable[CompactSpace (unitary B)][SecondCountableTopology (unitary B)][MeasurableSpace (unitary B)][BorelSpace (unitary B)]{μ:Measure (unitary B)}[IsFiniteMeasure μ][IsMulRightInvariant μ]
lemma eI{g:B→ℝ}(hg:ContDiff ℝ ∞ g)
  (a:skewAdjoint.submodule ℝ B):
  (∫x:unitary B,fderiv ℝ g (x:B) ((x:B)*a)∂μ)=0:=by
 let h:ℝ→unitary B→B:=fun t x↦(x:B)*exp (t•(a:B))
 have hh:Continuous (Function.uncurry h):=by
  exact(continuous_subtype_val.comp continuous_snd).mul
   ((exp_continuous).comp (continuous_fst.smul continuous_const))
 have hf:Continuous (Function.uncurry fun t x↦g (h t x)):=hg.continuous.comp hh
 have hd:Continuous (Function.uncurry fun t x↦fderiv ℝ g (h t x) (h t x*a)):=
  ((hg.continuous_fderiv (by simp)).comp hh).clm_apply (hh.mul continuous_const)
 have uS (t:ℝ) (x:unitary B):HasDerivAt (fun u↦g (h u x))
   (fderiv ℝ g (h t x) (h t x*a)) t:=by
  apply(hg.differentiable (by simp) (h t x)).hasFDerivAt.comp_hasDerivAt
  convert(hasDerivAt_const t (x:B)).mul
   (hasDerivAt_exp_smul_const (a:B) t)using 1
  all_goals first | rfl | simp[h,mul_assoc]
 have tn (t:ℝ):(∫x,g (h t x)∂μ)=∫x,g (h 0 x)∂μ:=by
  simpa[h,qT]using integral_mul_right_eq_self (μ:=μ)
   (fun x:unitary B↦g (x:B)) (qT a t)
 simpa[h]using eH (μ:=μ) hf hd uS tn 0
end c1
namespace ee
open MeasureTheory VectorField
open scoped ContDiff
variable{B:Type*}[NormedRing B][NormedAlgebra ℝ B]
def dA(a:B):(ℝ×B)→L[ℝ] (ℝ×B):=
 (ContinuousLinearMap.inr ℝ ℝ B).comp
   (((ContinuousLinearMap.mul ℝ B).flip a).comp (ContinuousLinearMap.snd ℝ ℝ B))
@[simp] lemma gn(a:B)(p:ℝ×B):dA a p=(0,p.2*a):=rfl
lemma qU(a b:B)(p:ℝ×B):
  lieBracket ℝ (dA a) (dA b) p=dA (a*b-b*a) p:=by
 simp only[lieBracket,ContinuousLinearMap.fderiv,gn,Prod.sub_def,sub_self]
 congr 1
 noncomm_ring
lemma mW(a:B)(p:ℝ×B):
  lieBracket ℝ (fun _:ℝ×B↦(1,0)) (dA a) p=0:=by
 simp[lieBracket]
variable[CompleteSpace B][StarRing B][ContinuousStar B][StarModule ℝ B][CompactSpace (unitary B)][SecondCountableTopology (unitary B)][MeasurableSpace (unitary B)][BorelSpace (unitary B)]{μ:Measure (unitary B)}[IsFiniteMeasure μ][IsMulRightInvariant μ]
lemma g2(t:ℝ){g:(ℝ×B)→ℝ}(hg:ContDiff ℝ ∞ g)
  (a:skewAdjoint.submodule ℝ B):
  (∫x:unitary B,fderiv ℝ g (t,(x:B)) (dA (a:B) (t,(x:B)))∂μ)=0:=by
 let f:B→ℝ×B:=fun x↦(t,x)
 have hf:ContDiff ℝ ∞ f:=contDiff_const.prodMk contDiff_id
 have ko (x:B):
   fderiv ℝ (g∘f) x (x*(a:B))=fderiv ℝ g (t,x) (0,x*(a:B)):=by
  rw[fderiv_comp x (hg.differentiable (by simp) _) (hf.differentiable (by simp) _)]
  have yu:HasFDerivAt f (ContinuousLinearMap.inr ℝ ℝ B) x:=
   (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  rw[yu.fderiv]
  rfl
 simpa only[gn,ko]using
  c1.eI (μ:=μ) (hg.comp hf) a
end ee
namespace fh
variable{B:Type*}[CStarAlgebra B][FiniteDimensional ℂ B]
lemma mX:IsCompact (unitary B:Set B):=by
 apply(isCompact_closedBall (0:B) 1).of_isClosed_subset isClosed_unitary
 intro u hu
 rw[Metric.mem_closedBall,dist_zero_right]
 nontriviality B
 exact(CStarRing.norm_of_mem_unitary hu).le
lemma qV:CompactSpace (unitary B):=
 isCompact_iff_compactSpace.mp mX
end fh
end
end bX
namespace bX
section
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology
open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff
open ContinuousAlternatingMap
open scoped ContDiff
namespace e5
variable{E F G H:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup F][NormedSpace ℝ F][NormedAddCommGroup G][NormedSpace ℝ G][NormedAddCommGroup H][NormedSpace ℝ H]
lemma jf{n:ℕ}[FiniteDimensional ℝ F][FiniteDimensional ℝ H]
  {f:E→F [⋀^Fin n]→L[ℝ] H}
  (hf:ContDiff ℝ ∞ (fun x↦(f x).toContinuousMultilinearMap)):
  ContDiff ℝ ∞ f:=by
 let:FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _:Fin n↦F) H):=
  FiniteDimensional.of_injective ((ContinuousMultilinearMap.toMultilinearMapLinear:ContinuousMultilinearMap ℝ (fun _:Fin n↦F) H→ₗ[ℝ] _))
   ContinuousMultilinearMap.toMultilinearMap_injective
 let L:(F [⋀^Fin n]→L[ℝ] H)→L[ℝ]
   ContinuousMultilinearMap ℝ (fun _:Fin n↦F) H:=toContinuousMultilinearMapCLM ℝ
 obtain⟨R,hR⟩:=L.toLinearMap.exists_leftInverse_of_injective
  (LinearMap.ker_eq_bot.mpr toContinuousMultilinearMap_injective)
 let R':=R.toContinuousLinearMap
 convert R'.contDiff.comp hf using 1
 funext x
 exact(DFunLike.congr_fun hR (f x)).symm
lemma lF{n:ℕ}[FiniteDimensional ℝ F][FiniteDimensional ℝ H]
  {f:E→G [⋀^Fin n]→L[ℝ] H}{g:E→F→L[ℝ] G}
  (hf:ContDiff ℝ ∞ f)(hg:ContDiff ℝ ∞ g):
  ContDiff ℝ ∞ (fun x↦(f x).compContinuousLinearMap (g x)):=by
 apply jf
 exact((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
  (fun _:Fin n↦F) (fun _↦G) H).contDiff.comp (contDiff_pi.mpr fun _↦hg)).clm_apply
    ((toContinuousMultilinearMapCLM ℝ:(G [⋀^Fin n]→L[ℝ] H)→L[ℝ] _).contDiff.comp hf)
lemma mY{n:ℕ}[FiniteDimensional ℝ E][FiniteDimensional ℝ H]
  {f:E→F}{dX:F→F [⋀^Fin n]→L[ℝ] H}
  (hf:ContDiff ℝ ∞ f)(qw:ContDiff ℝ ∞ dX):
  ContDiff ℝ ∞ (fun x↦(dX (f x)).compContinuousLinearMap (fderiv ℝ f x)):=
 lF (qw.comp hf) (hf.fderiv_right (by simp))
lemma iU{n:ℕ}(L:Submodule ℝ F)[FiniteDimensional ℝ L]
  (hL:Module.finrank ℝ L<n)(dX:F [⋀^Fin n]→L[ℝ] ℝ)
  (v:Fin n→F)(hv:∀i,v i∈L):dX v=0:=by
 let w:Fin n→L:=fun i↦⟨v i,hv i⟩
 have w0:¬LinearIndependent ℝ w:=by
  intro h
  have hh:=h.fintype_card_le_finrank
  simp only[Fintype.card_fin]at hh
  omega
 exact(dX.toAlternatingMap.compLinearMap L.subtype).map_linearDependent w w0
lemma fM{n:ℕ}{f:E→F}
  {dX:F→F [⋀^Fin n]→L[ℝ] ℝ}(hf:ContDiff ℝ ∞ f)(qw:ContDiff ℝ ∞ dX)
  (x:E)(v:Fin (n+1)→E)(L:Submodule ℝ F)[FiniteDimensional ℝ L]
  (hL:Module.finrank ℝ L≤n)(hv:∀i,fderiv ℝ f x (v i)∈L):
  extDeriv (fun x↦(dX (f x)).compContinuousLinearMap (fderiv ℝ f x)) x v=0:=by
 rw[extDeriv_pullback (qw.differentiable (by simp) _) hf.contDiffAt (by
  simp only[minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr le_top)]
 exact iU L (by omega) (extDeriv dX (f x)) _ hv
end e5
open MeasureTheory NormedSpace
open scoped ContDiff
namespace fj
variable{B:Type*}[NormedRing B][NormedAlgebra ℝ B][StarRing B][ContinuousStar B][StarModule ℝ B]
def jR(u:unitary B):Submodule ℝ B:=
 (skewAdjoint.submodule ℝ B).map (LinearMap.mulLeft ℝ (u:B))
omit [ContinuousStar B]in
lemma rE(u:unitary B)(d:B)
  (hd:star (u:B)*d∈skewAdjoint.submodule ℝ B):d∈jR u:=by
 refine⟨star (u:B)*d,hd,?_⟩
 change(u:B)*(star (u:B)*d)=d
 rw[←mul_assoc,u.property.2,one_mul]
lemma jS{f:ℝ→B}{d:B}{t:ℝ}
  (hd:HasDerivAt f d t)(hf:∀s,f s∈unitary B):
  d∈jR ⟨f t,hf t⟩:=by
 apply rE
 have ko:(fun s↦star (f s)*f s)=fun _:ℝ↦(1:B):=
  funext fun s↦(hf s).1
 have tp:=hd.star.mul hd
 change HasDerivAt (fun s↦star (f s)*f s) _ t at tp
 rw[ko]at tp
 have hz:=tp.unique (hasDerivAt_const t (1:B))
 change star (star (f t)*d)=-(star (f t)*d)
 rw[star_mul,star_star]
 exact eq_neg_of_add_eq_zero_left hz
omit [ContinuousStar B]in
lemma mf[FiniteDimensional ℝ B](u:unitary B):
  Module.finrank ℝ (jR u)≤Module.finrank ℝ (skewAdjoint.submodule ℝ B):=
 Submodule.finrank_map_le _ _
lemma g3{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
  {f:E→B}{x v:E}(hf:DifferentiableAt ℝ f x)
  (c:ℝ→E)(hc:c 0=x)(hd:HasDerivAt c v 0)
  (hu:∀t,f (c t)∈unitary B):
  fderiv ℝ f x v∈jR ⟨f x,hc▸hu 0⟩:=by
 have hh:=((hc.symm▸hf.hasFDerivAt).comp_hasDerivAt 0 hd)
 simpa only[Function.comp_apply,hc]using jS hh hu
end fj
open Module Set ContinuousAlternatingMap
namespace e6
variable{E F:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup F][NormedSpace ℝ F]
lemma mZ{n:ℕ}(dX:E [⋀^Fin (n+1)]→L[ℝ] F)
  (v:Fin n→E)(w:E)(hw:w∈Submodule.span ℝ (range v)):
  dX (Fin.cons w v)=0:=by
 apply dX.toAlternatingMap.map_linearDependent
 rw[linearIndependent_finCons]
 exact fun h↦h.2 hw
omit [NormedAddCommGroup E] [NormedSpace ℝ E]in
lemma iv{n:ℕ}(v:Fin (n+2)→E)
  (i j:Fin (n+1))(t3:i≤j):
  v '' {l | l≠i.castSucc∧l≠j.succ}=
   range (j.removeNth (i.castSucc.removeNth v)):=by
 ext x
 simp only[mem_image,mem_ofPred_eq,mem_range,Fin.removeNth_apply]
 constructor
 ·rintro⟨l,⟨w1,w2⟩,rfl⟩
  obtain⟨a,rfl⟩:=(Fin.exists_succAbove_eq_iff.mpr w1)
  have ha:a≠j:=by
   intro h
   subst a
   apply w2
   exact Fin.succAbove_of_le_castSucc _ _ t3
  obtain⟨b,rfl⟩:=Fin.exists_succAbove_eq_iff.mpr ha
  exact⟨b,rfl⟩
 ·rintro⟨a,rfl⟩
  refine⟨i.castSucc.succAbove (j.succAbove a),⟨Fin.succAbove_ne _ _, ?_⟩,rfl⟩
  rw[←Fin.succAbove_of_le_castSucc i.castSucc j t3]
  exact fun h↦Fin.succAbove_ne _ _ (Fin.succAbove_right_injective h)
lemma kX{n:ℕ}(dX:E [⋀^Fin (n+1)]→L[ℝ] F)
  (v:Fin (n+2)→E)(c:Fin (n+2)→ℝ)
  (i j:Fin (n+1))(t3:i≤j)
  (hi:c i.castSucc=0)(hj:c j.succ=0):
  dX (Fin.cons (∑l,c l•v l) (j.removeNth (i.castSucc.removeNth v)))=0:=by
 apply mZ
 rw[←iv v i j t3]
 apply Submodule.sum_mem
 intro l _
 by_cases w1:l=i.castSucc
 ·subst l
  simp[hi]
 by_cases w2:l=j.succ
 ·subst l
  simp[hj]
 exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l,⟨w1,w2⟩,rfl⟩)
end e6
namespace et
open MeasureTheory ContinuousAlternatingMap VectorField
open ee fj e5
open scoped ContDiff
variable{B C:Type*}[CStarAlgebra B][CStarAlgebra C][FiniteDimensional ℝ B][FiniteDimensional ℝ C][CompactSpace (unitary B)][MeasurableSpace (unitary B)][BorelSpace (unitary B)]{μ:Measure (unitary B)}[IsFiniteMeasure μ][IsMulRightInvariant μ]
local instance:NormedAlgebra ℚ B:= .restrictScalars ℚ ℝ B
omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ C] [CompactSpace (unitary B)]
 [MeasurableSpace (unitary B)] [BorelSpace (unitary B)]in
lemma qW{f:(ℝ×B)→C}(hf:ContDiff ℝ ∞ f)
  (hu:∀t (x:unitary B),f (t,(x:B))∈unitary C)
  (t:ℝ)(x:unitary B):
  fderiv ℝ f (t,(x:B)) (1,0)∈jR ⟨f (t,(x:B)),hu t x⟩:=by
 apply g3 (hf.differentiable (by simp) _) (fun s↦(t+s,(x:B))) (by simp)
 ·convert((hasDerivAt_const 0 t).add (hasDerivAt_id 0)).prodMk (hasDerivAt_const 0 (x:B))using 1<;>first | rfl | simp
 ·intro s
  exact hu (t+s) x
omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ C] [CompactSpace (unitary B)]
 [MeasurableSpace (unitary B)] [BorelSpace (unitary B)]in
lemma mg{f:(ℝ×B)→C}(hf:ContDiff ℝ ∞ f)
  (hu:∀t (x:unitary B),f (t,(x:B))∈unitary C)
  (t:ℝ)(x:unitary B)(a:skewAdjoint.submodule ℝ B):
  fderiv ℝ f (t,(x:B)) (0,(x:B)*(a:B))∈jR ⟨f (t,(x:B)),hu t x⟩:=by
 apply g3 (hf.differentiable (by simp) _)
  (fun s↦(t,(x:B)*NormedSpace.exp (s•(a:B)))) (by simp)
 ·simpa using(hasDerivAt_const (0:ℝ) t).prodMk ((hasDerivAt_const (0:ℝ) (x:B)).mul
   (hasDerivAt_exp_smul_const (a:B) (0:ℝ)))
 ·intro s
  exact hu t (x*c1.qT a s)
lemma g4{n:ℕ}(a:Fin (n+1)→skewAdjoint.submodule ℝ B)
  {f:(ℝ×B)→C}(hf:ContDiff ℝ ∞ f)
  (hu:∀t (x:unitary B),f (t,(x:B))∈unitary C)
  (w3:Module.finrank ℝ (skewAdjoint.submodule ℝ C)≤n+1)
  (yv:∀t (x:unitary B) (i j:Fin (n+1)),i≠j→
    ∃c:Fin (n+1)→ℝ,c i=0∧c j=0∧
     fderiv ℝ f (t,(x:B)) (0,(x:B)*((a i:B)*(a j:B)-(a j:B)*(a i:B)))=
      ∑l,c l•fderiv ℝ f (t,(x:B)) (0,(x:B)*(a l:B)))
  (dX:C→C [⋀^Fin (n+1)]→L[ℝ] ℝ)(qw:ContDiff ℝ ∞ dX)(sb se:ℝ):
  (∫x:unitary B,dX (f (sb,(x:B)))
    (fun i↦fderiv ℝ f (sb,(x:B)) (0,(x:B)*(a i:B)))∂μ)=
  (∫x:unitary B,dX (f (se,(x:B)))
    (fun i↦fderiv ℝ f (se,(x:B)) (0,(x:B)*(a i:B)))∂μ):=by
 let V:Fin (n+2)→(ℝ×B)→(ℝ×B):=
  Fin.cons (fun _↦(1,0)) (fun i↦dA (a i:B))
 let pull:(ℝ×B)→(ℝ×B) [⋀^Fin (n+1)]→L[ℝ] ℝ:=
  fun p↦(dX (f p)).compContinuousLinearMap (fderiv ℝ f p)
 have hV:∀i,ContDiff ℝ ∞ (V i):=by
  intro i
  refine Fin.cases contDiff_const (fun j↦ ?_) i
  exact(dA (a j:B)).contDiff
 have tq:∀p,V 0 p=(1,0):=fun _↦rfl
 have uV (t:ℝ) (i:Fin (n+2)) (hi:i≠0) (g:(ℝ×B)→ℝ)
   (hg:ContDiff ℝ ∞ g):
   (∫x:unitary B,fderiv ℝ g (t,(x:B)) (V i (t,(x:B)))∂μ)=0:=by
  obtain⟨j,rfl⟩:=Fin.exists_succ_eq.mpr hi
  exact g2 t hg (a j)
 have qS (t:ℝ) (x:unitary B):
   extDeriv pull (t,(x:B)) (fun l↦V l (t,(x:B)))=0:=by
  apply fM hf qw _ _ (jR ⟨_,hu t x⟩)
   ((mf _).trans w3)
  intro i
  refine Fin.cases (qW hf hu t x) (fun j↦ ?_) i
  exact mg hf hu t x (a j)
 have o4 (t:ℝ) (x:unitary B) (i j:Fin (n+1)) (t3:i≤j):
   pull (t,(x:B)) (Matrix.vecCons (lieBracket ℝ (V i.castSucc) (V j.succ) (t,(x:B)))
    (j.removeNth (i.castSucc.removeNth (fun l↦V l (t,(x:B))))))=0:=by
  by_cases hi:i=0
  ·subst i
   apply(pull (t,(x:B))).map_coord_zero 0
   change lieBracket ℝ (fun _:ℝ×B↦(1,0)) (dA (a j:B)) (t,(x:B))=0
   exact mW _ _
  ·obtain ⟨k,rfl⟩ := Fin.exists_succ_eq.mpr hi
   have yw:k.castSucc≠j:=by
    intro ko
    have hh:=Fin.le_iff_val_le_val.mp t3
    simp only[←ko,Fin.val_succ,Fin.val_castSucc]at hh
    omega
   obtain⟨c,yx,yy,hc⟩:=yv t x k.castSucc j yw
   let w:Fin (n+2)→C:=fun l↦fderiv ℝ f (t,(x:B)) (V l (t,(x:B)))
   let c':Fin (n+2)→ℝ:=Fin.cons 0 c
   have sf:fderiv ℝ f (t,(x:B))
     (lieBracket ℝ (V k.succ.castSucc) (V j.succ) (t,(x:B)))=
           ∑l,c' l•w l:=by
    rw[show V k.succ.castSucc=dA (a k.castSucc:B)from rfl,
     show V j.succ=dA (a j:B)from rfl,qU,gn,hc]
    simp only[c',Fin.sum_univ_succ,Fin.cons_zero,zero_smul,Fin.cons_succ,zero_add]
    rfl
   have hz:=e6.kX (dX (f (t,(x:B)))) w
    c' k.succ j t3 (by exact yx) (by exact yy)
   change(dX (f (t,(x:B)))) _=0
   convert hz using 1
   congr 1
   funext l
   refine Fin.cases ?_ (fun l↦ ?_) l
   ·exact sf
   ·rfl
 have hh:=e4.jQ (μ:=μ)
  (e:=fun x:unitary B↦(x:B)) continuous_subtype_val
  (hf:=mY hf qw) hV tq uV o4 qS sb se
 exact hh
end et
end
end bX
namespace bX
section
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology
open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff
open ContinuousAlternatingMap
open scoped ContDiff
open MeasureTheory NormedSpace
open scoped ContDiff
open Module Set ContinuousAlternatingMap
open Matrix Module
open scoped ContDiff Matrix.Norms.L2Operator
namespace ah
section
variable{K R:Type*}[Fintype K][Fintype R][DecidableEq K][DecidableEq R]
abbrev aA (I:Type*):=Matrix I I ℂ
abbrev d1 (K R:Type*):=aA K×aA (K⊕R)×aA R
abbrev b2 (K R:Type*) [Fintype K] [Fintype R]:=
 skewAdjoint.submodule ℝ (aA K)×skewAdjoint.submodule ℝ (aA R)×Matrix R K ℂ
def kY:aA K→L[ℝ] aA (K⊕R):=
 LinearMap.toContinuousLinearMap
  { toFun := fun A ↦ fromBlocks A 0 0 0
    map_add':=by intros;ext i j;cases i<;>cases j<;>simp[fromBlocks]
    map_smul':=by intros;ext i j;cases i<;>cases j<;>simp[fromBlocks]}
def jg:aA R→L[ℝ] aA (K⊕R):=
 LinearMap.toContinuousLinearMap
  { toFun := fun B ↦ fromBlocks 0 0 0 B
    map_add':=by intros;ext i j;cases i<;>cases j<;>simp[fromBlocks]
    map_smul':=by intros;ext i j;cases i<;>cases j<;>simp[fromBlocks]}
def bb(A:aA K)(B:aA R):aA (K⊕R):=fromBlocks A 0 0 B
def oI(Z:Matrix R K ℂ):aA (K⊕R):=fromBlocks 0 (-Zᴴ) Z 0
omit [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]in
lemma rF(Z:Matrix R K ℂ):star (oI Z)=-oI Z:=by
 ext i j
 cases i<;>cases j<;>simp[oI,Matrix.star_apply,Matrix.conjTranspose_apply]
lemma rG(Z Y:Matrix R K ℂ):
  oI Z*oI Y-oI Y*oI Z=
   bb (-Zᴴ*Y+Yᴴ*Z) (-Z*Yᴴ+Y*Zᴴ):=by
 simp only[oI,bb,fromBlocks_multiply,mul_zero,zero_add,add_zero]
 ext i j
 cases i<;>cases j<;>simp[fromBlocks,sub_eq_add_neg]
omit [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]in
lemma jh(A:aA K)(B:aA R):star (bb A B)=bb (star A) (star B):=by
 ext i j
 cases i<;>cases j<;>simp[bb,Matrix.star_apply]
omit [DecidableEq K] [DecidableEq R]in
lemma fk(A C:aA K)(B D:aA R):bb A B*bb C D=bb (A*C) (B*D):=by
 simp[bb,fromBlocks_multiply]
omit [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]in
lemma ts (A C:aA K)(B D:aA R):bb A B-bb C D=bb (A-C) (B-D):=by
 ext i j
 cases i<;>cases j<;>simp[bb,fromBlocks]
def bF(f:ℝ×aA K→aA (K⊕R))(p:ℝ×d1 K R):aA (K⊕R):=
 f (p.1,p.2.1)*p.2.2.1*bb 1 (star p.2.2.2)*star p.2.2.1
omit [DecidableEq K] [DecidableEq R]in
lemma c7(A:aA K)(B:aA R):bb A B=kY A+jg B:=by
 ext i j
 cases i<;>cases j<;>simp[bb,kY,jg,fromBlocks]
end
variable{K R:Type*}[Fintype K][Fintype R][DecidableEq K][DecidableEq R]
omit [Fintype K] [Fintype R]in
lemma m0:bb (1:aA K) (1:aA R)=1:=
 Matrix.fromBlocks_one
lemma dM{A:aA K}{B:aA R}(hA:A∈unitary (aA K))
  (hB:B∈unitary (aA R)):bb A B∈unitary (aA (K⊕R)):=by
 rw[Unitary.mem_iff]at hA hB⊢
 simp only[jh,fk,hA.1,hA.2,hB.1,hB.2,m0,and_self]
lemma bm(p:unitary (d1 K R)):
  (p.val.1∈unitary (aA K))∧(p.val.2.1∈unitary (aA (K⊕R)))∧
    (p.val.2.2∈unitary (aA R)):=by
 have h:=Unitary.mem_iff.mp p.property
 exact⟨⟨congrArg Prod.fst h.1,congrArg Prod.fst h.2⟩,
  ⟨congrArg (Prod.fst∘Prod.snd) h.1,congrArg (Prod.fst∘Prod.snd) h.2⟩,
  ⟨congrArg (Prod.snd∘Prod.snd) h.1,congrArg (Prod.snd∘Prod.snd) h.2⟩⟩
lemma m1{f:ℝ×aA K→aA (K⊕R)}
  (hf:∀t (X:unitary (aA K)),f (t,(X:aA K))∈unitary (aA (K⊕R)))
  (t:ℝ)(p:unitary (d1 K R)):bF f (t,(p:d1 K R))∈unitary (aA (K⊕R)):=by
 obtain⟨hX,hQ,hT⟩:=bm p
 exact(unitary _).mul_mem ((unitary _).mul_mem ((unitary _).mul_mem (hf t ⟨_,hX⟩) hQ)
  (dM ((unitary _).one_mem) (Unitary.star_mem hT))) (Unitary.star_mem hQ)
lemma iw(T:unitary (aA R))(U:aA K)(V:aA R):
  bb U V*bb 1 (star (T:aA R))-bb 1 (star (T:aA R))*bb U V=
   jg (V*star (T:aA R)-star (T:aA R)*V):=by
 rw[fk,fk,ts]
 simp only[mul_one,one_mul,sub_self,bb,jg]
 rfl
def ef(T:unitary (aA R))(V:skewAdjoint.submodule ℝ (aA R)):
  skewAdjoint.submodule ℝ (aA R):=
 ⟨star (T:aA R)*V*T-V,by
   change star (star (T:aA R)*(V:aA R)*T-V)=-_
   rw[star_sub,star_mul,star_mul,star_star,V.property]
   noncomm_ring⟩
lemma kZ(T:unitary (aA R))(V:skewAdjoint.submodule ℝ (aA R)):
  star ((T:aA R)*(ef T V:aA R))=
   (V:aA R)*star (T:aA R)-star (T:aA R)*V:=by
 change star ((T:aA R)*(star (T:aA R)*(V:aA R)*T-V))=_
 rw[mul_sub,←mul_assoc,←mul_assoc,(Unitary.mem_iff.mp T.property).2,one_mul,
  star_sub,star_mul,star_mul,V.property]
 noncomm_ring
end ah
open scoped ComplexOrder
namespace aD
variable{I:Type*}[Fintype I][DecidableEq I]
def du:LinearMap.BilinForm ℝ (skewAdjoint.submodule ℝ (Matrix I I ℂ)) where
 toFun a:=
  { toFun := fun b ↦ -(Matrix.trace ((a : (Matrix I I ℂ)) * (b : (Matrix I I ℂ)))).re
    map_add' b c:=by
     change -(trace ((a:(Matrix I I ℂ))*((b:(Matrix I I ℂ))+(c:(Matrix I I ℂ))))).re=
      -(trace ((a:(Matrix I I ℂ))*(b:(Matrix I I ℂ)))).re+-(trace ((a:(Matrix I I ℂ))*(c:(Matrix I I ℂ)))).re
     rw[mul_add,trace_add,Complex.add_re]
     ring
    map_smul':=by intros;simp}
 map_add' a b:=by
  apply LinearMap.ext
  intro c
  change -(trace (((a:(Matrix I I ℂ))+(b:(Matrix I I ℂ)))*(c:(Matrix I I ℂ)))).re=
   -(trace ((a:(Matrix I I ℂ))*(c:(Matrix I I ℂ)))).re+-(trace ((b:(Matrix I I ℂ))*(c:(Matrix I I ℂ)))).re
  rw[add_mul,trace_add,Complex.add_re]
  ring
 map_smul' r a:=by ext c;simp
lemma l2(a b:(skewAdjoint.submodule ℝ (Matrix I I ℂ))):du a b=-(Matrix.trace ((a:(Matrix I I ℂ))*(b:(Matrix I I ℂ)))).re:=rfl
lemma qX:LinearMap.IsSymm (du (I:=I)):=by
 constructor
 intro a b
 simp only[l2,trace_mul_comm (a:(Matrix I I ℂ)) (b:(Matrix I I ℂ)),RingHom.id_apply]
lemma qY(a:(skewAdjoint.submodule ℝ (Matrix I I ℂ))):du a a=(Matrix.trace ((a:(Matrix I I ℂ))ᴴ*(a:(Matrix I I ℂ)))).re:=by
 have ha:(a:(Matrix I I ℂ))ᴴ=-(a:(Matrix I I ℂ)):=a.property
 simp[ha,l2]
lemma eJ(a:(skewAdjoint.submodule ℝ (Matrix I I ℂ))):du a a=0↔a=0:=by
 rw[qY]
 have hp:=Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (a:(Matrix I I ℂ))).trace_nonneg
 constructor
 ·intro h
  apply Subtype.ext
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  apply Complex.ext h
  exact hp.2.symm
 ·rintro rfl
  simp
def dv(a b:(skewAdjoint.submodule ℝ (Matrix I I ℂ))):(skewAdjoint.submodule ℝ (Matrix I I ℂ)):=
 ⟨(a : (Matrix I I ℂ))*(b : (Matrix I I ℂ))-(b : (Matrix I I ℂ))*(a : (Matrix I I ℂ)), by
   change star ((a:(Matrix I I ℂ))*(b:(Matrix I I ℂ))-(b:(Matrix I I ℂ))*(a:(Matrix I I ℂ)))=-_
   rw[star_sub,star_mul,star_mul,a.property,b.property]
   simp only[neg_mul_neg]
   abel⟩
lemma m2(a b:(skewAdjoint.submodule ℝ (Matrix I I ℂ))):du (dv a b) a=0:=by
 change -(trace (((a:(Matrix I I ℂ))*(b:(Matrix I I ℂ))-(b:(Matrix I I ℂ))*(a:(Matrix I I ℂ)))*(a:(Matrix I I ℂ)))).re=0
 rw[sub_mul,trace_sub,trace_mul_cycle (b:(Matrix I I ℂ)) (a:(Matrix I I ℂ)) (a:(Matrix I I ℂ))]
 simp
lemma mh(a b:(skewAdjoint.submodule ℝ (Matrix I I ℂ))):du (dv a b) b=0:=by
 change -(trace (((a:(Matrix I I ℂ))*(b:(Matrix I I ℂ))-(b:(Matrix I I ℂ))*(a:(Matrix I I ℂ)))*(b:(Matrix I I ℂ)))).re=0
 rw[sub_mul,trace_sub,trace_mul_cycle (a:(Matrix I I ℂ)) (b:(Matrix I I ℂ)) (b:(Matrix I I ℂ))]
 simp
lemma exists_orthogonal_basis:∃b:Basis (Fin (Module.finrank ℝ (skewAdjoint.submodule ℝ (Matrix I I ℂ)))) ℝ (skewAdjoint.submodule ℝ (Matrix I I ℂ)),
  (du (I:=I)).IsOrthoᵢ b:=
 LinearMap.BilinForm.exists_orthogonal_basis qX
lemma gx{J:Type*}[Fintype J](b:Basis J ℝ (skewAdjoint.submodule ℝ (Matrix I I ℂ)))
  (hb:(du (I:=I)).IsOrthoᵢ b)(a:(skewAdjoint.submodule ℝ (Matrix I I ℂ)))(i:J):
  du a (b i)=b.repr a i*du (b i) (b i):=by
 classical
 conv_lhs=>rw[←b.sum_repr a]
 simp only[LinearMap.map_sum₂,LinearMap.map_smul₂,smul_eq_mul]
 rw[Finset.sum_eq_single i]
 ·intro j _ yA
  rw[hb yA,mul_zero]
 ·simp
lemma iI{J:Type*}[Fintype J](b:Basis J ℝ (skewAdjoint.submodule ℝ (Matrix I I ℂ)))
  (hb:(du (I:=I)).IsOrthoᵢ b)(i j:J):
  b.repr (dv (b i) (b j)) i=0:=by
 have h:=m2 (b i) (b j)
 rw[gx b hb]at h
 exact(mul_eq_zero.mp h).resolve_right (fun hz↦b.ne_zero i ((eJ _).mp hz))
lemma g5{J:Type*}[Fintype J](b:Basis J ℝ (skewAdjoint.submodule ℝ (Matrix I I ℂ)))
  (hb:(du (I:=I)).IsOrthoᵢ b)(i j:J):
  b.repr (dv (b i) (b j)) j=0:=by
 have h:=mh (b i) (b j)
 rw[gx b hb]at h
 exact(mul_eq_zero.mp h).resolve_right (fun hz↦b.ne_zero j ((eJ _).mp hz))
end aD
namespace ah
variable{K R:Type*}[Fintype K][Fintype R][DecidableEq K][DecidableEq R]
def a0:b2 K R→ₗ[ℝ] skewAdjoint.submodule ℝ (d1 K R) where
 toFun h:=⟨((h.1:aA K),oI h.2.2,(h.2.1:aA R)),by
  change(star (h.1:aA K),star (oI h.2.2),star (h.2.1:aA R))=-_
  rw[h.1.property,h.2.1.property,rF]
  rfl⟩
 map_add' h g:=by
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change oI (h.2.2+g.2.2)=oI h.2.2+oI g.2.2
  simp only[oI,conjTranspose_add,neg_add_rev,fromBlocks_add]
  congr 1<;>first | simp only[zero_add] | exact add_comm _ _
 map_smul' c h:=by
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  ext i j
  cases i<;>cases j<;>simp[oI,fromBlocks,conjTranspose_smul]
def b3(Z Y:Matrix R K ℂ):skewAdjoint.submodule ℝ (aA R):=
 ⟨-Z*Yᴴ+Y*Zᴴ,by
   change(-Z*Yᴴ+Y*Zᴴ)ᴴ=-(-Z*Yᴴ+Y*Zᴴ)
   simp only[conjTranspose_add,conjTranspose_mul,conjTranspose_neg,
    conjTranspose_conjTranspose]
   simp only[Matrix.mul_neg,Matrix.neg_mul]
   abel⟩
omit [Fintype R] [DecidableEq K] [DecidableEq R]in
@[simp] lemma rt(Y:Matrix R K ℂ):b3 0 Y=0:=by
 apply Subtype.ext
 simp[b3]
omit [Fintype R] [DecidableEq K] [DecidableEq R]in
@[simp] lemma qZ(Z:Matrix R K ℂ):b3 Z 0=0:=by
 apply Subtype.ext
 simp[b3]
@[simp] lemma sT (T:unitary (aA R)):ef T 0=0:=by
 apply Subtype.ext
 simp[ef]
@[simp] lemma ru (b : skewAdjoint.submodule ℝ (aA K)) :
  aD.dv 0 b=0:=by
 apply Subtype.ext
 simp[aD.dv]
@[simp] lemma q0 (a : skewAdjoint.submodule ℝ (aA K)) :
  aD.dv a 0=0:=by
 apply Subtype.ext
 simp[aD.dv]
def aO(T:unitary (aA R))(h g:b2 K R):b2 K R:=
 (aD.dv h.1 g.1,
  aD.dv h.2.1 g.2.1+ef T (b3 h.2.2 g.2.2),0)
variable{IK IR IZ:Type*}[Fintype IK][Fintype IR][Fintype IZ](bK:Basis IK ℝ (skewAdjoint.submodule ℝ (aA K)))(bR:Basis IR ℝ (skewAdjoint.submodule ℝ (aA R)))(bZ:Basis IZ ℝ (Matrix R K ℂ))
def b8:Basis (IK⊕IR⊕IZ) ℝ (b2 K R):=bK.prod (bR.prod bZ)
omit [Fintype IZ]in
lemma g6(w4:(aD.du (I:=K)).IsOrthoᵢ bK)
  (w5:(aD.du (I:=R)).IsOrthoᵢ bR)
  (T:unitary (aA R))(i j:IK⊕IR⊕IZ):
  (b8 bK bR bZ).repr
    (aO T (b8 bK bR bZ i) (b8 bK bR bZ j)) i=0:=by
 rcases i with i | (i | i)<;>rcases j with j | (j | j)<;>
  simp[b8,Basis.prod_apply,aO,
   aD.iI bK w4,aD.iI bR w5]
omit [Fintype IZ]in
lemma gI(w4:(aD.du (I:=K)).IsOrthoᵢ bK)
  (w5:(aD.du (I:=R)).IsOrthoᵢ bR)
  (T:unitary (aA R))(i j:IK⊕IR⊕IZ):
  (b8 bK bR bZ).repr
    (aO T (b8 bK bR bZ i) (b8 bK bR bZ j)) j=0:=by
 rcases i with i | (i | i)<;>rcases j with j | (j | j)<;>
  simp[b8,Basis.prod_apply,aO,
   aD.g5 bK w4,aD.g5 bR w5]
end ah
end
end bX
namespace bX
section
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology
open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff
open ContinuousAlternatingMap
open scoped ContDiff
open MeasureTheory NormedSpace
open scoped ContDiff
open Module Set ContinuousAlternatingMap
open Matrix Module
open scoped ContDiff Matrix.Norms.L2Operator
open scoped ComplexOrder
namespace ah
section
variable{K R:Type*}[Fintype K][Fintype R][DecidableEq K][DecidableEq R]
lemma eT{f:ℝ×aA K→aA (K⊕R)}(hf:ContDiff ℝ ∞ f):
  ContDiff ℝ ∞ (bF f):=by
 unfold bF
 simp only[c7]
 have hX:ContDiff ℝ ∞ (fun p:ℝ×d1 K R↦f (p.1,p.2.1)):=
  hf.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
 have hQ:ContDiff ℝ ∞ (fun p:ℝ×d1 K R↦p.2.2.1):=by fun_prop
 have hT:ContDiff ℝ ∞ (fun p:ℝ×d1 K R↦p.2.2.2):=by fun_prop
 have w6:ContDiff ℝ ∞ (fun p:ℝ×d1 K R↦star p.2.2.2):=(starL ℝ).contDiff.comp hT
 have vc:ContDiff ℝ ∞ (fun p:ℝ×d1 K R↦star p.2.2.1):=(starL ℝ).contDiff.comp hQ
 have hS:ContDiff ℝ ∞ (fun p:ℝ×d1 K R↦kY (K:=K) (R:=R) 1+jg (K:=K) (R:=R) (star p.2.2.2)):=
  contDiff_const.add ((jg (K:=K) (R:=R)).contDiff.comp w6)
 have h1:ContDiff ℝ ∞ (fun p:ℝ×d1 K R↦f (p.1,p.2.1)*p.2.2.1):=hX.mul hQ
 have h2:ContDiff ℝ ∞ (fun p:ℝ×d1 K R↦f (p.1,p.2.1)*p.2.2.1*(kY (K:=K) (R:=R) 1+jg (K:=K) (R:=R) (star p.2.2.2))):=h1.mul hS
 exact h2.mul vc
lemma fN{f:ℝ×aA K→aA (K⊕R)}(hf:ContDiff ℝ ∞ f)
  (p v:ℝ×d1 K R):
  fderiv ℝ (bF f) p v=
   fderiv ℝ f (p.1,p.2.1) (v.1,v.2.1)*p.2.2.1*bb 1 (star p.2.2.2)*star p.2.2.1+
   f (p.1,p.2.1)*v.2.2.1*bb 1 (star p.2.2.2)*star p.2.2.1+
   f (p.1,p.2.1)*p.2.2.1*jg (star v.2.2.2)*star p.2.2.1+
   f (p.1,p.2.1)*p.2.2.1*bb 1 (star p.2.2.2)*star v.2.2.1:=by
 let cX:(ℝ×d1 K R)→L[ℝ] (ℝ×aA K):=
  (ContinuousLinearMap.fst ℝ ℝ (d1 K R)).prod
    ((ContinuousLinearMap.fst ℝ (aA K) (aA (K ⊕ R) × aA R)).comp
      (ContinuousLinearMap.snd ℝ ℝ (d1 K R)))
 let cQ:(ℝ×d1 K R)→L[ℝ] aA (K⊕R):=
  (ContinuousLinearMap.fst ℝ (aA (K⊕R)) (aA R)).comp
    ((ContinuousLinearMap.snd ℝ (aA K) (aA (K ⊕ R) × aA R)).comp
      (ContinuousLinearMap.snd ℝ ℝ (d1 K R)))
 let cT:(ℝ×d1 K R)→L[ℝ] aA R:=
  (ContinuousLinearMap.snd ℝ (aA (K⊕R)) (aA R)).comp
    ((ContinuousLinearMap.snd ℝ (aA K) (aA (K ⊕ R) × aA R)).comp
      (ContinuousLinearMap.snd ℝ ℝ (d1 K R)))
 have hX:=(hf.differentiable (by simp) (cX p)).hasFDerivAt.comp p (cX.hasFDerivAt)
 have hS:=(hasFDerivAt_const (𝕜:=ℝ) (kY (K:=K) (R:=R) 1) p).add
  ((jg (K:=K) (R:=R)).hasFDerivAt.comp p ((starL ℝ).hasFDerivAt.comp p cT.hasFDerivAt))
 have h1:HasFDerivAt (fun z↦f (cX z)*cQ z) _ p:=hX.mul' cQ.hasFDerivAt
 have h2:HasFDerivAt (fun z↦f (cX z)*cQ z*(kY (K:=K) (R:=R) 1+jg (star (cT z)))) _ p:=h1.mul' hS
 have hd:HasFDerivAt (fun z↦f (cX z)*cQ z*(kY (K:=K) (R:=R) 1+jg (star (cT z)))*star (cQ z)) _ p:=
  h2.mul' ((starL ℝ).hasFDerivAt.comp p cQ.hasFDerivAt)
 have ko:(fun x↦(f (cX x)*cQ x)*(kY (K:=K) (R:=R) 1+jg (star (cT x)))*star (cQ x))=
   bF f:=by
  funext x
  simp only[bF,c7]
  rfl
 rw[ko]at hd
 rw[hd.fderiv]
 simp only[_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.comp_apply,
  zero_add,←c7,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,
  smul_eq_mul,Function.comp_apply]
 change f (p.1,p.2.1)*p.2.2.1*bb 1 (star p.2.2.2)*star v.2.2.1+
  (f (p.1,p.2.1) * p.2.2.1 * jg (star v.2.2.2) +
    (f (p.1,p.2.1)*v.2.2.1+fderiv ℝ f (p.1,p.2.1) (v.1,v.2.1)*p.2.2.1)*
      bb 1 (star p.2.2.2))*star p.2.2.1=_
 noncomm_ring
def gp(p:d1 K R):b2 K R→ₗ[ℝ] (ℝ×d1 K R) where
 toFun h:=(0,p*(a0 h:d1 K R))
 map_add' h g:=by
  change(0,p*(a0 (h+g):d1 K R))=_
  rw[map_add]
  change((0:ℝ),p*((a0 h:d1 K R)+(a0 g:d1 K R)))=
   (0,p*(a0 h:d1 K R))+(0,p*(a0 g:d1 K R))
  rw[mul_add]
  exact Prod.ext (zero_add 0).symm rfl
 map_smul' c h:=by
  change(0,p*(a0 (c•h):d1 K R))=_
  rw[map_smul]
  change((0:ℝ),p*(c•(a0 h:d1 K R)))=c•(0,p*(a0 h:d1 K R))
  rw[mul_smul_comm]
  simp only[Prod.smul_mk,smul_zero]
def dN(f:ℝ×aA K→aA (K⊕R))(t:ℝ)(p:d1 K R):
  b2 K R→ₗ[ℝ] aA (K⊕R):=
 (fderiv ℝ (bF f) (t,p)).toLinearMap.comp (gp p)
lemma kq{f:ℝ×aA K→aA (K⊕R)}(hf:ContDiff ℝ ∞ f)
  (t:ℝ)(X:aA K)(Q:aA (K⊕R))(T:unitary (aA R))
  (U:skewAdjoint.submodule ℝ (aA K))(V:skewAdjoint.submodule ℝ (aA R)):
  fderiv ℝ (bF f) (t,X,Q,(T:aA R)) (0,0,Q*bb U V,0)=
  fderiv ℝ (bF f) (t,X,Q,(T:aA R)) (0,0,0,(T:aA R)*ef T V):=by
 have hU:star (U:aA K)=-(U:aA K):=U.property
 have hV:star (V:aA R)=-(V:aA R):=V.property
 rw[fN hf,fN hf]
 simp only[show((0:ℝ),(0:aA K))=0 from rfl,_root_.map_zero,zero_mul,
  mul_zero,star_zero,zero_add,add_zero]
 rw[kZ,star_mul,jh,hU,hV]
 have h:=iw T (U:aA K) (V:aA R)
 have hn:bb (-(U:aA K)) (-(V:aA R))=-bb U V:=by
  ext i j
  cases i<;>cases j<;>simp[bb,fromBlocks]
 rw[hn]
 rw[←h]
 noncomm_ring
lemma m3(h g:b2 K R):
  ((a0 h : d1 K R)*(a0 g : d1 K R)-
    (a0 g:d1 K R)*(a0 h:d1 K R))=
  (a0 (aD.dv h.1 g.1,
    aD.dv h.2.1 g.2.1,0):d1 K R)+
  (0,bb (b3 h.2.2ᴴ g.2.2ᴴ:aA K) (b3 h.2.2 g.2.2:aA R),0):=by
 refine Prod.ext ?_ (Prod.ext ?_ ?_)
 ·simp[a0,aD.dv]
 ·change oI h.2.2*oI g.2.2-oI g.2.2*oI h.2.2=_
  rw[rG]
  simp[a0,oI,b3]
 ·simp[a0,aD.dv]
lemma iV{f:ℝ×aA K→aA (K⊕R)}(hf:ContDiff ℝ ∞ f)
  (t:ℝ)(p:unitary (d1 K R))(h g:b2 K R):
  fderiv ℝ (bF f) (t,(p:d1 K R))
   (0,(p:d1 K R)*((a0 h:d1 K R)*(a0 g:d1 K R)-
     (a0 g:d1 K R)*(a0 h:d1 K R)))=
  fderiv ℝ (bF f) (t,(p:d1 K R))
   (0,(p:d1 K R)*(a0 (aO ⟨p.val.2.2,(bm p).2.2⟩ h g):d1 K R)):=by
 let T:unitary (aA R):=⟨p.val.2.2,(bm p).2.2⟩
 let b:b2 K R:=(aD.dv h.1 g.1,
  aD.dv h.2.1 g.2.1,0)
 let c:b2 K R:=(0,ef T (b3 h.2.2 g.2.2),0)
 have he:aO T h g=b+c:=by simp[aO,b,c]
 have hb:((0:ℝ),(p:d1 K R)*((a0 h:d1 K R)*(a0 g:d1 K R)-
    (a0 g:d1 K R)*(a0 h:d1 K R)))=
   (0,(p:d1 K R)*(a0 b:d1 K R))+
   (0,0,p.val.2.1*bb (b3 h.2.2ᴴ g.2.2ᴴ:aA K) (b3 h.2.2 g.2.2:aA R),0):=by
  rw[m3,mul_add]
  simp only[Prod.mul_def,mul_zero,Prod.add_def,add_zero]
  rfl
 rw[hb,map_add,kq hf t p.val.1 p.val.2.1 T
  (b3 h.2.2ᴴ g.2.2ᴴ) (b3 h.2.2 g.2.2)]
 have hc:((0:ℝ),0,0,p.val.2.2*(ef T (b3 h.2.2 g.2.2):aA R))=
   (0,(p:d1 K R)*(a0 c:d1 K R)):=by
  simp[c,a0,oI,Prod.mul_def]
 change _=fderiv ℝ (bF f) (t,(p:d1 K R))
  (0,(p:d1 K R)*(a0 (aO T h g):d1 K R))
 rw[hc]
 change dN f t p b+dN f t p c=
  dN f t p (aO T h g)
 rw[he,map_add]
end
end ah
namespace dO
open Matrix
variable{K R:Type*}
abbrev iW (K:Type*):=skewAdjoint (Matrix K K ℂ)
lemma g7(T:iW K)(i j:K):star (T.val j i)=-T.val i j:=by
 exact congrFun (congrFun T.property i) j
def k0(T:iW (K⊕R)):iW K:=
 ⟨T.val.toBlocks₁₁,by
   ext i j
   exact g7 T (Sum.inl i) (Sum.inl j)⟩
def k1(T:iW (K⊕R)):iW R:=
 ⟨T.val.toBlocks₂₂,by
   ext i j
   exact g7 T (Sum.inr i) (Sum.inr j)⟩
def aP(ε:ℝ)(A:iW K)(B:iW R)(Z:Matrix R K ℂ):
  Matrix (K⊕R) (K⊕R) ℂ:=
 fromBlocks (ε•A.val) ((2:ℝ)•Zᴴ) ((-2:ℝ)•Z) (-B.val)
lemma kr(ε:ℝ)(A:iW K)(B:iW R)(Z:Matrix R K ℂ):
  aP ε A B Z∈skewAdjoint (Matrix (K⊕R) (K⊕R) ℂ):=by
 change star (aP ε A B Z)=-aP ε A B Z
 ext i j
 rcases i with i | i<;>rcases j with j | j
 ·simp[aP,Matrix.star_apply,Matrix.fromBlocks,g7]
 ·simp[aP,Matrix.star_apply,Matrix.fromBlocks]
 ·simp[aP,Matrix.star_apply,Matrix.fromBlocks]
 ·simp[aP,Matrix.star_apply,Matrix.fromBlocks,g7]
def bG (ε : ℝ) : (iW K × iW R × Matrix R K ℂ) →ₗ[ℝ] iW (K ⊕ R) where
 toFun v:=⟨aP ε v.1 v.2.1 v.2.2,
  kr ε v.1 v.2.1 v.2.2⟩
 map_add' v w:=by
  apply Subtype.ext
  ext i j
  rcases i with i | i<;>rcases j with j | j<;>
   simp[aP,Matrix.fromBlocks,smul_add];abel
 map_smul' c v:=by
  apply Subtype.ext
  ext i j
  rcases i with i | i<;>rcases j with j | j<;>
   simp[aP,Matrix.fromBlocks,smul_comm ε c,smul_comm (2:ℝ) c,
        smul_comm (-2:ℝ) c]
def bz(ε:ℝ)(T:iW (K⊕R)):iW K×iW R×Matrix R K ℂ:=
 (ε⁻¹•k0 T,-k1 T,(-((2:ℝ)⁻¹))•T.val.toBlocks₂₁)
lemma iX(ε:ℝ)(oJ:ε≠0)(T:iW (K⊕R)):
  bG ε (bz ε T)=T:=by
 apply Subtype.ext
 ext i j
 rcases i with i | i<;>rcases j with j | j
 ·simp[bG,bz,aP,k0,
   Matrix.fromBlocks,Matrix.toBlocks₁₁,smul_smul,oJ]
 ·simp[bG,bz,aP,Matrix.fromBlocks,
   Matrix.toBlocks₂₁,smul_smul,g7]
 ·simp[bG,bz,aP,Matrix.fromBlocks,
   Matrix.toBlocks₂₁,smul_smul]
 ·simp[bG,bz,aP,k1,
   Matrix.fromBlocks,Matrix.toBlocks₂₂]
lemma iY(ε:ℝ)(oJ:ε≠0)(v:iW K×iW R×Matrix R K ℂ):
  bz ε (bG ε v)=v:=by
 apply Prod.ext
 ·apply Subtype.ext
  ext i j
  simp[bz,bG,aP,k0,
   Matrix.toBlocks₁₁,Matrix.fromBlocks,oJ]
 ·apply Prod.ext
  ·apply Subtype.ext
   ext i j
   simp[bz,bG,aP,k1,
    Matrix.toBlocks₂₂,Matrix.fromBlocks]
  ·ext i j
   simp[bz,bG,aP,Matrix.toBlocks₂₁,
    Matrix.fromBlocks]
def ks (ε:ℝ)(oJ:ε≠0):
  (iW K×iW R×Matrix R K ℂ)≃ₗ[ℝ] iW (K⊕R):=
 { bG ε with
   invFun:=bz ε
   left_inv:=iY ε oJ
   right_inv:=iX ε oJ}
end dO
end
end bX
namespace bX
section
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology
open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff
open ContinuousAlternatingMap
open scoped ContDiff
open MeasureTheory NormedSpace
open scoped ContDiff
open Module Set ContinuousAlternatingMap
open Matrix Module
open scoped ContDiff Matrix.Norms.L2Operator
open scoped ComplexOrder
open scoped ContDiff
namespace aW
variable(B C:Type*)[CStarAlgebra B][CStarAlgebra C]
structure mi where
 toFun:B→C
 nC:ContDiff ℝ ∞ toFun
 unitary:∀x:unitary B,toFun (x:B)∈unitary C
instance:CoeFun (mi B C) (fun _↦B→C):=⟨mi.toFun⟩
variable{B C}
section q1
variable{E D:Type*}[NormedRing E][NormedAlgebra ℝ E][CompleteSpace E][StarRing E][ContinuousStar E][StarModule ℝ E][NormedAddCommGroup D][NormedSpace ℝ D]
local instance:NormedAlgebra ℚ E:= .restrictScalars ℚ ℝ E
lemma ji{f g:ℝ×E→D}
  (hf:ContDiff ℝ ∞ f)(hg:ContDiff ℝ ∞ g)(t s:ℝ)
  (ko:∀x:unitary E,f (t,(x:E))=g (s,(x:E)))
  (x:unitary E)(a:skewAdjoint.submodule ℝ E):
  fderiv ℝ f (t,(x:E)) (0,(x:E)*(a:E))=
   fderiv ℝ g (s,(x:E)) (0,(x:E)*(a:E)):=by
 let c:ℝ→E:=fun r↦(x:E)*NormedSpace.exp (r•(a:E))
 have w7:c 0=(x:E):=by simp[c]
 have xK:HasDerivAt c ((x:E)*(a:E)) 0:=by
  have he:HasDerivAt (fun r:ℝ↦NormedSpace.exp (r•(a:E))) (a:E) 0:=by
   simpa only[zero_smul,NormedSpace.exp_zero,one_mul]using
    hasDerivAt_exp_smul_const (a:E) (0:ℝ)
  exact he.const_mul (x:E)
 have w8 (r:ℝ):c r∈unitary E:=by
  apply(unitary E).mul_mem x.property
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  change star (r•(a:E))=-(r•(a:E))
  rw[star_smul,star_trivial,a.property,smul_neg]
 have tu:=((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
  ((hasDerivAt_const (0:ℝ) t).prodMk xK))
 have uq:=((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
  ((hasDerivAt_const (0:ℝ) s).prodMk xK))
 have he:(fun r↦f (t,c r))=fun r↦g (s,c r):=funext fun r↦ko ⟨c r,w8 r⟩
 change HasDerivAt (fun r↦f (t,c r)) _ 0 at tu
 change HasDerivAt (fun r↦g (s,c r)) _ 0 at uq
 rw[he]at tu
 simpa only[w7]using tu.unique uq
end q1
end aW
namespace ah
variable{K R:Type*}[Fintype K][Fintype R][DecidableEq K][DecidableEq R]
def n4:ℝ×aA K→aA (K⊕R):=fun p↦bb p.2 (-1)
lemma k2:ContDiff ℝ ∞ (n4 (K:=K) (R:=R)):=by
 change ContDiff ℝ ∞ (fun p:ℝ×aA K↦bb p.2 (-1))
 simp only[c7]
 exact((kY (K:=K) (R:=R)).contDiff.comp contDiff_snd).add contDiff_const
lemma q2(p v:ℝ×aA K):
  fderiv ℝ (n4 (K:=K) (R:=R)) p v=kY v.2:=by
 have hd:=(((kY (K:=K) (R:=R)).hasFDerivAt).comp p
  hasFDerivAt_snd).add (hasFDerivAt_const (jg (K:=K) (R:=R) (-1)) p)
 have he:(fun x:ℝ×aA K↦kY (K:=K) (R:=R) x.2+jg (-1))=n4:=by
  funext x
  exact(c7 _ _).symm
 change HasFDerivAt (fun x:ℝ×aA K↦kY (K:=K) (R:=R) x.2+jg (-1)) _ p at hd
 rw[he]at hd
 rw[hd.fderiv]
 simp
def m4(U:unitary (aA K)):
  skewAdjoint.submodule ℝ (aA K)≃ₗ[ℝ] skewAdjoint.submodule ℝ (aA K) where
 toFun A:=⟨star (U:aA K)*(A:aA K)*U,by
  change star (star (U:aA K)*(A:aA K)*U)=-_
  rw[star_mul,star_mul,star_star,A.property]
  simp[mul_assoc]⟩
 invFun A:=⟨(U:aA K)*(A:aA K)*star (U:aA K),by
  change star ((U:aA K)*(A:aA K)*star (U:aA K))=-_
  rw[star_mul,star_mul,star_star,A.property]
  simp[mul_assoc]⟩
 left_inv A:=by
  apply Subtype.ext
  change(U:aA K)*(star (U:aA K)*(A:aA K)*U)*star (U:aA K)=A
  simp only[mul_assoc,U.property.2,mul_one]
  rw[←mul_assoc,U.property.2,one_mul]
 right_inv A:=by
  apply Subtype.ext
  change star (U:aA K)*((U:aA K)*(A:aA K)*star (U:aA K))*U=A
  simp only[mul_assoc,U.property.1,mul_one]
  rw[←mul_assoc,U.property.1,one_mul]
 map_add' A B:=by apply Subtype.ext;simp[mul_add,add_mul]
 map_smul' c A:=by apply Subtype.ext;simp
def jT (U:unitary (aA K))(V:unitary (aA R)):unitary (aA (K⊕R)):=
 ⟨bb (U:aA K) (V:aA R),dM U.property V.property⟩
def eU(U:unitary (aA K))(V:unitary (aA R)):unitary (d1 K R):=
 ⟨(1,(jT U V : aA (K ⊕ R)),-1), by
   constructor<;>apply Prod.ext
   ·simp
   ·exact Prod.ext (jT U V).property.1 (by simp)
   ·simp
   ·exact Prod.ext (jT U V).property.2 (by simp)⟩
lemma kt(t:ℝ)(U:unitary (aA K))(V:unitary (aA R)):
  bF n4 (t,(eU U V:d1 K R))=1:=by
 change bb 1 (-1)*bb (U:aA K) (V:aA R)*bb 1 (star (-1:aA R))*
  star (bb (U:aA K) (V:aA R))=1
 simp only[jh,fk,star_neg,star_one,one_mul,neg_mul,mul_one,mul_neg,neg_neg,
  U.property.2,V.property.2,m0]
def eg(U:unitary (aA K))(V:unitary (aA R)):
  b2 K R≃ₗ[ℝ] skewAdjoint.submodule ℝ (aA (K⊕R)):=
 ((m4 U).prodCongr (LinearEquiv.refl ℝ _)) |>.trans
   ((dO.ks (K := K) (R := R) 1 one_ne_zero).trans
     (m4 (star (jT U V))))
lemma mj(t:ℝ)(U:unitary (aA K))(V:unitary (aA R))
  (h:b2 K R):
  fderiv ℝ (bF n4) (t,(eU U V:d1 K R))
   (0,(eU U V:d1 K R)*(a0 h:d1 K R))=
   (eg U V h:aA (K⊕R)):=by
 rw[fN k2,q2]
 change kY (1*(h.1:aA K))*bb (U:aA K) (V:aA R)*bb 1 (star (-1:aA R))*
  star (bb (U:aA K) (V:aA R))+
  bb 1 (-1)*(bb (U:aA K) (V:aA R)*oI h.2.2)*bb 1 (star (-1:aA R))*
  star (bb (U:aA K) (V:aA R))+
  bb 1 (-1)*bb (U:aA K) (V:aA R)*jg (star ((-1:aA R)*(h.2.1:aA R)))*
  star (bb (U:aA K) (V:aA R))+
  bb 1 (-1)*bb (U:aA K) (V:aA R)*bb 1 (star (-1:aA R))*
  star (bb (U:aA K) (V:aA R)*oI h.2.2)=_
 have hb:star (h.2.1:aA R)=-(h.2.1:aA R):=h.2.1.property
 simp only[star_mul,star_neg,star_one,jh,rF,one_mul,neg_one_mul,hb,neg_neg]
 change _=star (star (bb (U:aA K) (V:aA R)))*
  dO.aP 1 (m4 U h.1) h.2.1 h.2.2*
   star (bb (U:aA K) (V:aA R))
 rw[star_star,jh]
 have w9 (A:aA K):kY (R:=R) A=fromBlocks A 0 0 0:=rfl
 have xb (B:aA R):jg (K:=K) B=fromBlocks 0 0 0 B:=rfl
 simp only[w9,xb,bb,oI,dO.aP,one_smul,
  m4,fromBlocks_multiply,fromBlocks_neg,
  Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,Matrix.one_mul,Matrix.mul_one]
 have hu:(U:aA K)*(star (U:aA K)*(h.1:aA K))=h.1:=by
  rw[←mul_assoc,U.property.2,one_mul]
 ext i j
 cases i<;>cases j<;>simp[fromBlocks,Matrix.mul_assoc,U.property.2,hu,
  Matrix.mul_add,Matrix.add_mul,Matrix.mul_neg,Matrix.neg_mul,two_smul]
end ah
end
end bX
namespace bX
section
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology
open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff
open ContinuousAlternatingMap
open scoped ContDiff
open MeasureTheory NormedSpace
open scoped ContDiff
open Module Set ContinuousAlternatingMap
open Matrix Module
open scoped ContDiff Matrix.Norms.L2Operator
open scoped ComplexOrder
open scoped ContDiff
namespace ah
variable{K R:Type*}[Fintype K][Fintype R][DecidableEq K][DecidableEq R]
def m5{I:Type*}[Fintype I][DecidableEq I]:
  aA I→ₗ[ℝ] skewAdjoint.submodule ℝ (aA I) where
 toFun A:=⟨(1/2:ℝ)•(A-star A),by
  change star ((1/2:ℝ)•(A-star A))=-((1/2:ℝ)•(A-star A))
  simp only[star_smul,star_sub,star_star,star_trivial]
  rw[←neg_sub A (star A),smul_neg]⟩
 map_add' A B:=by
  apply Subtype.ext
  change(1/2:ℝ)•((A+B)-star (A+B))=
   (1/2:ℝ)•(A-star A)+(1/2:ℝ)•(B-star B)
  rw[star_add]
  module
 map_smul' c A:=by
  apply Subtype.ext
  change(1/2:ℝ)•(c•A-star (c•A))=c•((1/2:ℝ)•(A-star A))
  simp only[star_smul,star_trivial]
  module
@[simp] lemma q3 {I : Type*} [Fintype I] [DecidableEq I]
  (A:skewAdjoint.submodule ℝ (aA I)):m5 (A:aA I)=A:=by
 apply Subtype.ext
 change(1/2:ℝ)•((A:aA I)-star (A:aA I))=A
 rw[A.property]
 module
lemma ml(X A:aA K)(B:Matrix K R ℂ)(C:Matrix R K ℂ)
  (D T:aA R)(hQ:fromBlocks A B C D∈unitary (aA (K⊕R)))
  (ko:bb X (-1)*fromBlocks A B C D=fromBlocks A B C D*bb 1 T):
  X=1∧B=0∧C=0∧T=-1∧A∈unitary (aA K)∧D∈unitary (aA R):=by
 have hh:X*A=A∧X*B=B*T∧-C=C∧-D=D*T:=by
  simpa[bb,fromBlocks_multiply]using ko
 have hC:C=0:=by
  ext i j
  have hc:=congrFun (congrFun hh.2.2.1 i) j
  change -C i j=C i j at hc
  change C i j=0
  linear_combination -(1/2:ℂ)*hc
 subst C
 have hu:=Unitary.mem_iff.mp hQ
 have sG:star A*A=1∧star A*B=0∧Bᴴ*A=0∧Bᴴ*B+star D*D=1:=by
  simpa only[star_eq_conjTranspose,fromBlocks_conjTranspose,fromBlocks_multiply,
   conjTranspose_zero,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,←fromBlocks_one,fromBlocks_inj]using hu.1
 have xc:A*star A=1:=mul_eq_one_comm.mp sG.1
 have hB:B=0:=by
  have h:=congrArg (fun B:Matrix K R ℂ↦A*B) sG.2.1
  simpa only[←Matrix.mul_assoc,xc,Matrix.one_mul,Matrix.mul_zero]using h
 subst B
 have hD:star D*D=1:=by simpa using sG.2.2.2
 have hT:T=-1:=by
  have h:=congrArg (star D*·) hh.2.2.2
  simpa only[mul_neg,←Matrix.mul_assoc,hD,one_mul]using h.symm
 have hX:X=1:=by
  have h:=congrArg (· *star A) hh.1
  simpa only[Matrix.mul_assoc,xc,mul_one]using h
 exact⟨hX,rfl,rfl,hT,⟨sG.1,xc⟩,⟨hD,mul_eq_one_comm.mp hD⟩⟩
lemma om (X : aA K) (Q : unitary (aA (K ⊕ R))) (T : unitary (aA R)) :
  bb X (-1)*(Q:aA (K⊕R))=(Q:aA (K⊕R))*bb 1 (T:aA R)↔
   X=1∧(T:aA R)=-1∧∃(U:unitary (aA K)) (V:unitary (aA R)),
    (Q:aA (K⊕R))=bb (U:aA K) (V:aA R):=by
 constructor
 ·intro h
  have hQ:=Q.property
  rw[←fromBlocks_toBlocks (Q:aA (K⊕R))]at h hQ
  obtain⟨hX,hB,hC,hT,hA,hD⟩:=ml _ _ _ _ _ _ hQ h
  refine⟨hX,hT,⟨_,hA⟩,⟨_,hD⟩,?_⟩
  change(Q:aA (K⊕R))=bb (Q:aA (K⊕R)).toBlocks₁₁ (Q:aA (K⊕R)).toBlocks₂₂
  calc
   _=fromBlocks (Q:aA (K⊕R)).toBlocks₁₁ (Q:aA (K⊕R)).toBlocks₁₂
          (Q:aA (K⊕R)).toBlocks₂₁ (Q:aA (K⊕R)).toBlocks₂₂:=(fromBlocks_toBlocks _).symm
   _=_:=by rw[hB,hC];rfl
 ·rintro⟨rfl,hT,U,V,hQ⟩
  rw[hQ,hT,fk,fk]
  simp
end ah
open NormedSpace Complex
open scoped ContDiff Matrix.Norms.L2Operator
namespace bu
variable{A:Type*}[CStarAlgebra A]
local instance:NormedAlgebra ℚ A:= .restrictScalars ℚ ℝ A
lemma oo(u:unitary A)(uW:(spectrum ℂ (u:A)).Finite):
  ∃a:A,star a=-a∧exp a=(u:A):=by
 let f:ℂ→ℂ:=fun z↦(z.arg:ℂ)*I
 have hf:ContinuousOn f (spectrum ℂ (u:A)):=uW.continuousOn f
 have qx:IsStarNormal (u:A):=inferInstance
 refine⟨cfc f (u:A), ?_, ?_⟩
 ·rw[←cfc_star,←cfc_neg]
  apply cfc_congr
  intro z _
  simp[f,mul_neg]
 ·rw[←CFC.complex_exp_eq_normedSpace_exp,←cfc_comp' Complex.exp f (u:A)
   Complex.continuous_exp.continuousOn hf qx]
  conv_rhs=>rw[←cfc_id' ℂ (u:A)]
  apply cfc_congr
  intro z hz
  have hn:=spectrum.norm_eq_one_of_unitary u.property hz
  simpa only[f,hn,Complex.ofReal_one,one_mul]using Complex.norm_mul_exp_arg_mul_I z
lemma mm(u:unitary A)(uW:(spectrum ℂ (u:A)).Finite):
  ∃p:ℝ→A,ContDiff ℝ ∞ p∧p 0=1∧p 1=(u:A)∧
   ∀t,p t∈unitary A:=by
 obtain⟨a,ha,yB⟩:=oo u uW
 let p:ℝ→A:=fun t↦exp (t•a)
 refine⟨p, ?_, ?_, ?_, ?_⟩
 ·exact(show AnalyticOnNhd ℝ (exp:A→A) Set.univ from
   fun x _↦exp_analytic x).contDiff.comp (contDiff_id.smul contDiff_const)
 ·simp[p]
 ·simpa[p]using yB
 ·intro t
  apply exp_mem_unitary_of_mem_skewAdjoint
  change star (t•a)=-(t•a)
  simp[ha]
lemma b0{I:Type*}[Fintype I][DecidableEq I]
  (u:unitary (Matrix I I ℂ)):
  ∃p:ℝ→Matrix I I ℂ,ContDiff ℝ ∞ p∧p 0=1∧p 1=(u:Matrix I I ℂ)∧
   ∀t,p t∈unitary (Matrix I I ℂ):=
 mm u (Matrix.finite_spectrum _)
end bu
namespace ah
variable{K R:Type*}[Fintype K][Fintype R][DecidableEq K][DecidableEq R]{J:Type*}[Fintype J][DecidableEq J]
lemma m6(t:ℝ)(p:unitary (d1 K R))
  (hp:bF n4 (t,(p:d1 K R))=1):
  ∃(U:unitary (aA K)) (V:unitary (aA R)),p=eU U V:=by
 let Q:unitary (aA (K⊕R)):=⟨p.val.2.1,(bm p).2.1⟩
 let T:unitary (aA R):=⟨p.val.2.2,(bm p).2.2⟩
 have hQ (D:aA (K⊕R)):star (Q:aA (K⊕R))*((Q:aA (K⊕R))*D)=D:=by
  rw[←mul_assoc,Q.property.1,one_mul]
 have m7:bb (1:aA K) (star (T:aA R))*bb 1 (T:aA R)=1:=by
  rw[fk,one_mul,T.property.1,m0]
 have ko:bb p.val.1 (-1)*(Q:aA (K⊕R))=(Q:aA (K⊕R))*bb 1 (T:aA R):=by
  have hh:=congrArg (fun M:aA (K⊕R)↦M*(Q:aA (K⊕R))*bb 1 (T:aA R)) hp
  change bb p.val.1 (-1)*(Q:aA (K⊕R))*bb 1 (star (T:aA R))*star (Q:aA (K⊕R))*
   (Q:aA (K⊕R))*bb 1 (T:aA R)=_ at hh
  simpa only[mul_assoc,hQ,m7,mul_one,one_mul]using hh
 obtain⟨hX,hT,U,V,xd⟩:=(om p.val.1 Q T).mp ko
 refine⟨U,V,Subtype.ext ?_⟩
 exact Prod.ext hX (Prod.ext xd hT)
end ah
end
end bX
namespace bX
section
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology
open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff
open ContinuousAlternatingMap
open scoped ContDiff
open MeasureTheory NormedSpace
open scoped ContDiff
open Module Set ContinuousAlternatingMap
open Matrix Module
open scoped ContDiff Matrix.Norms.L2Operator
open scoped ComplexOrder
open scoped ContDiff
open NormedSpace Complex
open scoped ContDiff Matrix.Norms.L2Operator
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace eK
variable{S E:Type*}[TopologicalSpace S][CompactSpace S][MeasurableSpace S][BorelSpace S][NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]{μ:Measure S}[IsFiniteMeasure μ][μ.IsOpenPosMeasure]
lemma fx{f₀ f₁:S→E}{q4 ub:S→ℝ}
  (ur:Continuous f₀)(vB:Continuous f₁)(uu:Continuous q4)
  (y:E)(vg:∃x,f₀ x=y)(m8:∀x,f₀ x=y→0<q4 x)
  (tn:∀φ:E→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
    (∫x,φ (f₀ x)*q4 x∂μ)=∫x,φ (f₁ x)*ub x∂μ):
  y∈Set.range f₁:=by
 by_contra vC
 let K:Set E:=f₀ '' {x | q4 x≤0}∪Set.range f₁
 have hK:IsCompact K:=by
  apply IsCompact.union
  ·exact(isClosed_le uu continuous_const).isCompact.image ur
  ·exact isCompact_range vB
 have yC:y∉K:=by
  rintro(⟨x,hx,bY⟩ | hy)
  ·exact(not_le_of_gt (m8 x bY)) hx
  ·exact vC hy
 obtain⟨φ,xe,uc,tX,tv,uL⟩:=
  exists_contDiff_tsupport_subset (n:=(⊤:ℕ∞)) (hK.isClosed.isOpen_compl.mem_nhds yC)
 have sH (z:E) (hz:z∈K):φ z=0:=by
  by_contra hn
  exact xe (subset_closure hn) hz
 have ud (x:S):0≤φ (f₀ x)*q4 x:=by
  by_cases hx:q4 x≤0
  ·rw[sH _ (Or.inl ⟨x,hx,rfl⟩),zero_mul]
  ·exact mul_nonneg (tv (mem_range_self _) |>.1) (le_of_not_ge hx)
 obtain⟨uX,uv⟩:=vg
 have tw:φ (f₀ uX)*q4 uX≠0:=by
  rw[uv,uL,one_mul]
  exact(m8 uX uv).ne'
 have wk:0<∫x,φ (f₀ x)*q4 x∂μ:=
  ((tX.continuous.comp ur).mul uu).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) ud tw
 have hz:(∫x,φ (f₁ x)*ub x∂μ)=0:=by
  apply integral_eq_zero_of_ae
  exact Filter.Eventually.of_forall fun x↦by
   change φ (f₁ x)*ub x=0
   rw[sH _ (Or.inr (mem_range_self x)),zero_mul]
 rw[tn φ tX uc,hz]at wk
 exact lt_irrefl _ wk
end eK
namespace ah
open MeasureTheory aW
variable{K R:Type*}[Fintype K][Fintype R][DecidableEq K][DecidableEq R]
lemma nD[Nonempty K]:
  0<Module.finrank ℝ (skewAdjoint.submodule ℝ (aA K)):=by
 apply Module.finrank_pos_iff_exists_ne_zero.mpr
 let a:skewAdjoint.submodule ℝ (aA K):=⟨Complex.I•(1:aA K),by
  change star (Complex.I•(1:aA K))=-(Complex.I•(1:aA K))
  simp⟩
 refine⟨a,?_⟩
 intro h
 have hz:=congrArg (fun a:skewAdjoint.submodule ℝ (aA K)↦(a:aA K)) h
 have hi:=congrFun (congrFun hz (Classical.arbitrary K)) (Classical.arbitrary K)
 simp[a]at hi
end ah
end
end bX
namespace bX
namespace ah
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology
open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff
open ContinuousAlternatingMap
open scoped ContDiff
open MeasureTheory NormedSpace
open scoped ContDiff
open Module Set ContinuousAlternatingMap
open Matrix Module
open scoped ContDiff Matrix.Norms.L2Operator
open scoped ComplexOrder
open scoped ContDiff
open NormedSpace Complex
open scoped ContDiff Matrix.Norms.L2Operator
open MeasureTheory Set Filter
open scoped Topology ContDiff
section
open aW
variable{K L:Type*}[Fintype K][Fintype L][DecidableEq K][DecidableEq L]
lemma fS{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
  {f:E→aA K}{g:E→aA L}(hf:ContDiff ℝ ∞ f)(hg:ContDiff ℝ ∞ g):
  ContDiff ℝ ∞ (fun x↦bb (f x) (g x)):=by
 simp only[c7]
 exact((kY (K:=K) (R:=L)).contDiff.comp hf).add
  ((jg (K:=K) (R:=L)).contDiff.comp hg)
def jU:unitary (aA (L⊕L)):=
 ⟨Matrix.fromBlocks 0 1 1 0,by
   constructor<;>
    simp[star_eq_conjTranspose,Matrix.fromBlocks_conjTranspose,
     Matrix.fromBlocks_multiply,←Matrix.fromBlocks_one]⟩
lemma rH(Y:unitary (aA L)):
  bb (Y:aA L) 1*(jU (L:=L):aA (L⊕L))*bb 1 (star (Y:aA L))*
   star (jU (L:=L):aA (L⊕L))=1:=by
 have hY:(Y:aA L)*(Y:aA L).conjTranspose=1:=Y.property.2
 simp[jU,bb,star_eq_conjTranspose,Matrix.fromBlocks_conjTranspose,
  Matrix.fromBlocks_multiply,←Matrix.fromBlocks_one,hY]
end
section
variable{K R:Type*}[Fintype K][Fintype R][DecidableEq K][DecidableEq R]
def dP:(K→ℂ)→ₗ[ℂ] ((K⊕R)→ℂ) where
 toFun v:=Sum.elim v (fun _↦0)
 map_add' v w:=by ext i;cases i<;>simp
 map_smul' c v:=by ext i;cases i<;>simp
omit [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]in
lemma jV:Function.Injective (dP (K:=K) (R:=R)):=by
 intro v w h
 exact funext fun k↦congrFun h (Sum.inl k)
omit [DecidableEq R]in
lemma iZ(T:aA R)(v:K→ℂ):
  bb 1 T*ᵥ dP v=dP (R:=R) v:=by
 simp only[bb,dP,LinearMap.coe_mk,AddHom.coe_mk,Matrix.fromBlocks_mulVec,
  Function.comp_def,Matrix.one_mulVec,Matrix.zero_mulVec,add_zero,zero_add]
 congr 1
 exact Matrix.mulVec_zero _
lemma m9{f:ℝ×aA K→aA (K⊕R)}(t:ℝ)
  (p:unitary (d1 K R))(hp:bF f (t,(p:d1 K R))=1):
  Fintype.card K≤Module.finrank ℂ
   (LinearMap.ker ((f (t,p.val.1)).mulVecLin-LinearMap.id)):=by
 let Q:unitary (aA (K⊕R)):=⟨p.val.2.1,(bm p).2.1⟩
 let T:unitary (aA R):=⟨p.val.2.2,(bm p).2.2⟩
 have hQ (D:aA (K⊕R)):star (Q:aA (K⊕R))*((Q:aA (K⊕R))*D)=D:=by
  rw[←mul_assoc,Q.property.1,one_mul]
 have m7:bb (1:aA K) (star (T:aA R))*bb 1 (T:aA R)=1:=by
  rw[fk,one_mul,T.property.1,m0]
 have ko:f (t,p.val.1)*(Q:aA (K⊕R))=(Q:aA (K⊕R))*bb 1 (T:aA R):=by
  have hh:=congrArg (fun M:aA (K⊕R)↦M*(Q:aA (K⊕R))*bb 1 (T:aA R)) hp
  change f (t,p.val.1)*(Q:aA (K⊕R))*bb 1 (star (T:aA R))*star (Q:aA (K⊕R))*
   (Q:aA (K⊕R))*bb 1 (T:aA R)=_ at hh
  simpa only[mul_assoc,hQ,m7,mul_one,one_mul]using hh
 have yD:Function.Injective (Q.val.mulVecLin):=by
  intro v w h
  have hh:=congrArg (fun v↦star Q.val*ᵥ v) h
  simpa only[Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,Q.property.1,Matrix.one_mulVec]using hh
 let L:(K→ℂ)→ₗ[ℂ] LinearMap.ker ((f (t,p.val.1)).mulVecLin-LinearMap.id):=
  LinearMap.codRestrict _ (Q.val.mulVecLin.comp dP) (by
   intro v
   change f (t,p.val.1)*ᵥ (Q.val*ᵥ dP v)-Q.val*ᵥ dP v=0
   rw[Matrix.mulVec_mulVec,ko,←Matrix.mulVec_mulVec,iZ,sub_self])
 have hL:Function.Injective L:=by
  intro v w h
  apply jV (R:=R)
  apply yD
  exact congrArg Subtype.val h
 simpa only[Module.finrank_pi,Module.finrank_self,Finset.sum_const,Finset.card_univ,
  smul_eq_mul,mul_one]using LinearMap.finrank_le_finrank_of_injective hL
end
end ah
end bX
namespace af.cE
open bX bX.ah
open scoped ContDiff Matrix.Norms.L2Operator
variable{ι:Type}[Fintype ι]{K R:ι→Type}[∀i,Fintype (K i)][∀i,Fintype (R i)][∀i,DecidableEq (K i)][∀i,DecidableEq (R i)]
abbrev a9 (K:ι→Type):=∀i,aA (K i)
abbrev dB (K R:ι→Type):=∀i,aA (K i⊕R i)
abbrev bH (K R:ι→Type):=∀i,d1 (K i) (R i)
abbrev bT (K R:ι→Type) [∀i,Fintype (K i)] [∀i,Fintype (R i)]:=
 ∀i,b2 (K i) (R i)
def xs (p:bH K R):a9 K:=fun i=>(p i).1
def mN(F:ℝ×a9 K→dB K R)(q:ℝ×bH K R):dB K R:=
 fun i=>F (q.1,xs q.2) i*(q.2 i).2.1*
  bb 1 (star (q.2 i).2.2)*star (q.2 i).2.1
def eB(q:ℝ×a9 K):dB K R:=fun i=>bb (q.2 i) (-1)
def g8(h:bT K R):skewAdjoint.submodule ℝ (bH K R):=
 ⟨fun i=>(a0 (h i)).val,funext fun i=>(a0 (h i)).property⟩
def fT (p:unitary (bH K R))(i:ι):unitary (d1 (K i) (R i)):=
 ⟨p.val i,congrFun p.property.1 i,congrFun p.property.2 i⟩
end af.cE
namespace af.cE
open bX bX.ah bX.aW
open scoped ContDiff Matrix.Norms.L2Operator
variable{ι:Type}[Fintype ι]{K R L:ι→Type}[∀i,Fintype (K i)][∀i,Fintype (R i)][∀i,Fintype (L i)][∀i,DecidableEq (K i)][∀i,DecidableEq (R i)][∀i,DecidableEq (L i)]
def oK(p:unitary (bH K R)):unitary (a9 K):=
 ⟨xs p.val,funext (fun i=>(bm (fT p i)).1.1),
   funext (fun i=>(bm (fT p i)).1.2)⟩
omit [Fintype ι]in
lemma fl(X:unitary (a9 K))(i:ι):X.val i∈unitary (aA (K i)):=
 ⟨congrFun X.property.1 i,congrFun X.property.2 i⟩
omit [Fintype ι]in
lemma rI{F:ℝ×a9 K→dB K R}
  (hu:∀t (X:unitary (a9 K)),F (t,X.val)∈unitary (dB K R))
  (t:ℝ)(p:unitary (bH K R)):mN F (t,p.val)∈unitary (dB K R):=by
 have hh (i:ι):mN F (t,p.val) i∈unitary (aA (K i⊕R i)):=by
  have h:=hu t (oK p)
  exact m1 (f:=fun _=>F (t,xs p.val) i)
   (fun _ _=>⟨congrFun h.1 i,congrFun h.2 i⟩) t (fT p i)
 exact⟨funext (fun i=>(hh i).1),funext (fun i=>(hh i).2)⟩
lemma tx(j:ι){D:Type}[Fintype D][DecidableEq D]
  (U:mi (a9 K) (aA D))(Y:unitary (aA (K j⊕(D⊕D)))):
  ∃H:ℝ×a9 K→aA (K j⊕(D⊕D)),ContDiff ℝ ∞ H∧
   (∀t (X:unitary (a9 K)),H (t,X.val)∈unitary _)∧
   (∀X:unitary (a9 K),H (0,X.val)=bb (X.val j) (-1))∧
   (∀X:unitary (a9 K),H (1,X.val)=
     bb (X.val j) (bb (U X.val) (star (U X.val)))*Y.val):=by
 obtain⟨a,ha,vD,yE,xL⟩:=bu.b0
  (jU (L:=D))
 obtain⟨b,hb,yF,yG,yH⟩:=bu.b0
  (-1:unitary (aA (D⊕D)))
 obtain⟨c,hc,w7,yI,w8⟩:=bu.b0 Y
 refine⟨fun q=>bb (q.2 j)
  (bb (U q.2) 1*a (1-q.1)*bb 1 (star (U q.2))*star (a (1-q.1))*
    b (1-q.1))*c q.1, ?_, ?_, ?_, ?_⟩
 ·have hx:ContDiff ℝ ∞ (fun q:ℝ×a9 K=>q.2 j):=
   (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun i=>aA (K i)) j).contDiff.comp contDiff_snd
  have ht:ContDiff ℝ ∞ (fun q:ℝ×a9 K=>1-q.1):=
   contDiff_const.sub contDiff_fst
  have hU:ContDiff ℝ ∞ (fun q:ℝ×a9 K=>U q.2):=U.nC.comp contDiff_snd
  refine(fS hx ?_).mul (hc.comp contDiff_fst)
  exact((((fS hU contDiff_const).mul (ha.comp ht)).mul
   (fS contDiff_const ((starL ℝ).contDiff.comp hU))).mul
     ((starL ℝ).contDiff.comp (ha.comp ht))).mul (hb.comp ht)
 ·intro t X
  refine(unitary _).mul_mem (dM (fl X j) ?_) (w8 t)
  refine(unitary _).mul_mem ?_ (yH _)
  refine(unitary _).mul_mem ?_ (Unitary.star_mem_iff.mpr (xL _))
  exact(unitary _).mul_mem
   ((unitary _).mul_mem (dM (U.unitary X) (by simp)) (xL _))
   (dM (by simp) (Unitary.star_mem_iff.mpr (U.unitary X)))
 ·intro X
  dsimp only
  rw[sub_zero,yE,rH ⟨U X.val,U.unitary X⟩,yG,w7,one_mul,mul_one]
  rfl
 ·intro X
  dsimp only
  rw[sub_self,vD,yF,yI,star_one,mul_one,mul_one,mul_one,
   fk,mul_one,one_mul]
abbrev fm (L:ι→Type) (i:ι):=L i⊕L i
lemma q5(U:∀i,mi (a9 K) (aA (L i)))
  (Y:∀i,unitary (aA (K i⊕fm L i))):
  ∃F:ℝ×a9 K→dB K (fm L),ContDiff ℝ ∞ F∧
   (∀t (X:unitary (a9 K)),F (t,X.val)∈unitary _)∧
   (∀X:unitary (a9 K),F (0,X.val)=eB (0,X.val))∧
   (∀(X:unitary (a9 K)) (j:ι),F (1,X.val) j=
     bb (X.val j) (bb (U j X.val) (star (U j X.val)))*(Y j).val):=by
 choose H hs hu h0 h1 using(fun j=>tx j (U j) (Y j))
 refine⟨fun q i=>H i q,contDiff_pi.mpr hs, ?_, ?_, ?_⟩
 ·intro t X
  exact⟨funext (fun i=>(hu i t X).1),funext (fun i=>(hu i t X).2)⟩
 ·intro X
  exact funext (fun i=>h0 i X)
 ·intro X j
  exact h1 j X
def jW(K R:ι→Type)
  [∀i,Fintype (K i)][∀i,Fintype (R i)]
  [∀i,DecidableEq (K i)][∀i,DecidableEq (R i)]:Prop:=
 ∀F:ℝ×a9 K→dB K R,ContDiff ℝ ∞ F→
  (∀t (X:unitary (a9 K)),F (t,X.val)∈unitary _)→
  (∀X:unitary (a9 K),F (0,X.val)=eB (0,X.val))→
  ∃p:unitary (bH K R),mN F (1,p.val)=1
lemma mn(U:∀i,mi (a9 K) (aA (L i)))
  (Y:∀i,unitary (aA (K i⊕fm L i)))(xf:jW K (fm L)):
  ∃X:unitary (a9 K),∀j,Fintype.card (K j)≤Module.finrank ℂ
   (LinearMap.ker ((bb (X.val j) (bb (U j X.val) (star (U j X.val)))*
     (Y j).val).mulVecLin-LinearMap.id)):=by
 obtain⟨F,hs,hu,h0,h1⟩:=q5 U Y
 obtain⟨p,hp⟩:=xf F hs hu h0
 refine⟨oK p, ?_⟩
 intro j
 rw[←h1 (oK p) j]
 exact m9 (f:=fun _=>F (1,xs p.val) j) 1 (fT p j) (congrFun hp j)
end af.cE
namespace af.cE
open bX bX.ah bX.aW
open scoped ContDiff Matrix.Norms.L2Operator
variable{ι:Type}[Fintype ι]{K R L:ι→Type}[∀i,Fintype (K i)][∀i,Fintype (R i)][∀i,Fintype (L i)][∀i,DecidableEq (K i)][∀i,DecidableEq (R i)][∀i,DecidableEq (L i)]
open Matrix
variable{A:Type}[Fintype A][DecidableEq A]
def na(K:ι→Type)(cU:A→ι):
  a9 K→ₗ[ℝ] aA (Σ a,K (cU a)) where
 toFun X:=blockDiagonal' (fun a=>X (cU a))
 map_add' X Z:=blockDiagonal'_add (fun a=>X (cU a)) (fun a=>Z (cU a))
 map_smul' c X:=blockDiagonal'_smul c (fun a=>X (cU a))
def q6 (K : ι → Type) [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  (cU:A→ι):mi (a9 K) (aA (Σ a,K (cU a))) where
 toFun:=na K cU
 nC:=(na K cU).toContinuousLinearMap.contDiff
 unitary X:=by
  have fZ:(fun a=>star (X.val (cU a))*X.val (cU a))=
        (1:∀a,aA (K (cU a))):=funext (fun a=>(fl X (cU a)).1)
  have f0:(fun a=>X.val (cU a)*star (X.val (cU a)))=
        (1:∀a,aA (K (cU a))):=funext (fun a=>(fl X (cU a)).2)
  change blockDiagonal' (fun a=>X.val (cU a))∈unitary _
  constructor
  ·rw[star_eq_conjTranspose,blockDiagonal'_conjTranspose,←blockDiagonal'_mul]
   exact(congrArg blockDiagonal' fZ).trans blockDiagonal'_one
  ·rw[star_eq_conjTranspose,blockDiagonal'_conjTranspose,←blockDiagonal'_mul]
   exact(congrArg blockDiagonal' f0).trans blockDiagonal'_one
end af.cE
namespace af.cE
open bX bX.ah
open scoped ContDiff Matrix.Norms.L2Operator
variable{ι:Type}[Fintype ι]{K R:ι→Type}[∀i,Fintype (K i)][∀i,Fintype (R i)][∀i,DecidableEq (K i)][∀i,DecidableEq (R i)]
private def el:(ℝ×bH K R)→L[ℝ] (ℝ×a9 K):=
 (ContinuousLinearMap.id ℝ ℝ).prodMap
   (ContinuousLinearMap.pi fun i=>
     (ContinuousLinearMap.fst ℝ (aA (K i)) (aA (K i⊕R i)×aA (R i))).comp
       (ContinuousLinearMap.proj (φ:=fun j=>d1 (K j) (R j)) i))
private def qy(i:ι):
  (ℝ×bH K R)→L[ℝ] (ℝ×d1 (K i) (R i)):=
 (ContinuousLinearMap.id ℝ ℝ).prodMap
   (ContinuousLinearMap.proj (φ:=fun j=>d1 (K j) (R j)) i)
private def f1(q:ℝ×bH K R):dB K R:=
 fun i=>bF (fun _=>1) (q.1,q.2 i)
omit [Fintype ι]in
private lemma iJ(F:ℝ×a9 K→dB K R):
  mN F=(F∘el)*f1:=by
 funext q i
 change _=F (q.1,xs q.2) i*bF (fun _=>1) (q.1,q.2 i)
 simp only[mN,bF,one_mul,mul_assoc]
private lemma f2:
  ContDiff ℝ ∞ (f1 (K:=K) (R:=R)):=by
 apply contDiff_pi.mpr
 intro i
 exact(eT (K:=K i) (R:=R i) (f:=fun _=>1) contDiff_const).comp
  (qy (K:=K) (R:=R) i).contDiff
lemma nb{F:ℝ×a9 K→dB K R}(hF:ContDiff ℝ ∞ F):
  ContDiff ℝ ∞ (mN F):=by
 rw[iJ]
 have hi:=hF.comp (el (K:=K) (R:=R)).contDiff
 have hg:=f2 (K:=K) (R:=R)
 apply contDiff_pi.mpr
 intro i
 exact(contDiff_pi.mp hi i).mul (contDiff_pi.mp hg i)
def nE(p:unitary (bH K R))(h g:bT K R):bT K R:=
 fun i=>aO
  ⟨(fT p i).val.2.2,(bm (fT p i)).2.2⟩ (h i) (g i)
private lemma nc{E S:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
  [NormedRing S][NormedAlgebra ℝ S]{f g:E→S}{x v w:E}
  (hf:DifferentiableAt ℝ f x)(hg:DifferentiableAt ℝ g x)
  (fZ:fderiv ℝ f x v=fderiv ℝ f x w)(f0:fderiv ℝ g x v=fderiv ℝ g x w):
  fderiv ℝ (f*g) x v=fderiv ℝ (f*g) x w:=by
 rw[fderiv_mul' hf hg]
 simp only[_root_.add_apply,_root_.smul_apply,fZ,f0]
lemma lG{F:ℝ×a9 K→dB K R}(hF:ContDiff ℝ ∞ F)
  (t:ℝ)(p:unitary (bH K R))(h g:bT K R):
  fderiv ℝ (mN F) (t,p.val)
   (0,p.val*((g8 h).val*(g8 g).val-(g8 g).val*(g8 h).val))=
  fderiv ℝ (mN F) (t,p.val) (0,p.val*(g8 (nE p h g)).val):=by
 let x:=(t,p.val)
 let v:ℝ×bH K R:=
  (0,p.val*((g8 h).val*(g8 g).val-(g8 g).val*(g8 h).val))
 let w:ℝ×bH K R:=(0,p.val*(g8 (nE p h g)).val)
 have hx:el v=el w:=by
  refine Prod.ext rfl (funext fun i=> ?_)
  rfl
 have tz:DifferentiableAt ℝ f1 x:=
  f2.differentiable (by simp) x
 have xM:=hF.differentiable (by simp) (el x)
 rw[iJ]
 apply nc (xM.comp x el.differentiableAt) tz
 ·rw[fderiv_comp x xM el.differentiableAt,el.fderiv]
  exact congrArg (fderiv ℝ F (el x)) hx
 ·funext i
  have fZ:=eT (K:=K i) (R:=R i) (f:=fun _=>1) contDiff_const
  let L:=qy (K:=K) (R:=R) i
  have f0:=(fZ.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt
  have e:=(hasFDerivAt_pi'.mp tz.hasFDerivAt i).unique f0
  change(ContinuousLinearMap.proj i |>.comp (fderiv ℝ f1 x)) v=
   (ContinuousLinearMap.proj i |>.comp (fderiv ℝ f1 x)) w
  rw[e]
  exact iV (f:=fun _=>1) contDiff_const t
   (fT p i) (h i) (g i)
end af.cE
namespace af.cE
open bX bX.ah Module
open scoped Matrix.Norms.L2Operator
variable{ι:Type}[Fintype ι][Nonempty ι](K R:ι→Type)[∀i,Fintype (K i)][∀i,Fintype (R i)][∀i,DecidableEq (K i)][∀i,DecidableEq (R i)][∀i,Nonempty (K i)]
lemma mo:
  ∃(n:ℕ) (b:Basis (Fin (n+1)) ℝ (bT K R)),
   ∀ (T : ∀ i, unitary (aA (R i))) (i j : Fin (n+1)),
      let v:bT K R:=fun k=>aO (T k) (b i k) (b j k)
      b.repr v i=0∧b.repr v j=0:=by
 classical
 let J:=fun i=>
  Fin (finrank ℝ (skewAdjoint.submodule ℝ (aA (K i))))⊕
  Fin (finrank ℝ (skewAdjoint.submodule ℝ (aA (R i))))⊕
  Fin (finrank ℝ (Matrix (R i) (K i) ℂ))
 have rJ (i:ι):
   ∃c:Basis (J i) ℝ (b2 (K i) (R i)),
    ∀(T:unitary (aA (R i))) (a b:J i),
     c.repr (aO T (c a) (c b)) a=0∧
     c.repr (aO T (c a) (c b)) b=0:=by
  obtain⟨bK,hK⟩:=aD.exists_orthogonal_basis (I:=K i)
  obtain⟨bR,hR⟩:=aD.exists_orthogonal_basis (I:=R i)
  let bZ:=finBasis ℝ (Matrix (R i) (K i) ℂ)
  exact⟨b8 bK bR bZ,fun T a b=>
   ⟨g6 bK bR bZ hK hR T a b,
    gI bK bR bZ hK hR T a b⟩⟩
 choose c hc using rJ
 have product_frame (T:∀i,unitary (aA (R i))) (i j:Σ k,J k):
   let v:bT K R:=fun k=>aO (T k) (Pi.basis c i k) (Pi.basis c j k)
   (Pi.basis c).repr v i=0∧(Pi.basis c).repr v j=0:=by
  rcases i with⟨k,a⟩
  rcases j with⟨l,b⟩
  by_cases h:k=l
  ·subst l
   simpa only[Pi.basis_repr,Pi.basis_apply,Pi.single_eq_same]using hc k (T k) a b
  ·have fZ (x:b2 (K k) (R k)):aO (T k) x 0=0:=by
    simp[aO]
   have f0 (x:b2 (K l) (R l)):aO (T l) 0 x=0:=by
    simp[aO]
   simp[Pi.single_eq_of_ne h,Pi.single_eq_of_ne (Ne.symm h),fZ,f0]
 let k:=Classical.arbitrary ι
 have hp:0<Fintype.card (Σ i,J i):=
  Fintype.card_pos_iff.mpr ⟨⟨k,Sum.inl ⟨0,nD (K:=K k)⟩⟩⟩
 obtain⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero hp.ne'
 let e:(Σ i,J i)≃Fin (n+1):=(Fintype.equivFin _).trans (finCongr hn)
 refine⟨n,(Pi.basis c).reindex e, ?_⟩
 intro T i j
 simpa only[Basis.repr_reindex_apply,Basis.reindex_apply]using
  product_frame T (e.symm i) (e.symm j)
end af.cE
namespace af.cE
open bX bX.ah
open Module Matrix ContinuousAlternatingMap
open scoped ContDiff Matrix.Norms.L2Operator
variable{ι:Type}[Fintype ι]{K R:ι→Type}[∀i,Fintype (K i)][∀i,DecidableEq (K i)][∀i,Fintype (R i)][∀i,DecidableEq (R i)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 320000 in
abbrev Sk (K R:ι→Type) [∀i,Fintype (K i)] [∀i,Fintype (R i)]:=
 ∀j,skewAdjoint.submodule ℝ (aA (K j⊕R j))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 320000 in
def fI(U:∀j,unitary (aA (K j)))(V:∀j,unitary (aA (R j))):
  bH K R:=fun j↦(eU (U j) (V j)).val
set_option maxRecDepth 4096 in
set_option maxHeartbeats 320000 in
omit [Fintype ι]in
lemma sU(U:∀j,unitary (aA (K j)))(V:∀j,unitary (aA (R j))):
  fI U V∈unitary (bH K R):=by
 constructor
 ·exact funext fun j↦(eU (U j) (V j)).property.1
 ·exact funext fun j↦(eU (U j) (V j)).property.2
set_option maxRecDepth 4096 in
set_option maxHeartbeats 320000 in
lemma g9:
  ContDiff ℝ ∞ (mN (eB (K:=K) (R:=R))):=by
 apply nb
 apply contDiff_pi.mpr
 intro j
 have hj:ContDiff ℝ ∞ (fun q:ℝ×a9 K=>q.2 j):=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun i=>aA (K i)) j).contDiff.comp contDiff_snd
 exact fS (K:=K j) (L:=R j) hj contDiff_const
set_option maxRecDepth 4096 in
set_option maxHeartbeats 320000 in
omit [Fintype ι]in
lemma p4(U:∀j,unitary (aA (K j)))(V:∀j,unitary (aA (R j))):
  mN eB (0,fI U V)=1:=
 funext fun j↦kt 0 (U j) (V j)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 320000 in
omit [Fintype ι]in
lemma p5(p:unitary (bH K R))(hp:mN eB (0,p.val)=1):
  ∃(U:∀j,unitary (aA (K j))) (V:∀j,unitary (aA (R j))),
   p.val=fI U V:=by
 choose U V h using fun j↦m6 0 (fT p j) (congrFun hp j)
 exact⟨U,V,funext fun j↦congrArg Subtype.val (h j)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 320000 in
def dq(U:∀j,unitary (aA (K j)))(V:∀j,unitary (aA (R j))):
  bT K R≃ₗ[ℝ] Sk K R:=
 LinearEquiv.piCongrRight fun j↦eg (U j) (V j)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 320000 in
def dd:dB K R→ₗ[ℝ] Sk K R:=
 LinearMap.piMap fun j↦m5 (I:=K j⊕R j)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 320000 in
lemma mq(U:∀j,unitary (aA (K j)))(V:∀j,unitary (aA (R j)))
  (h:bT K R):
  dd (fderiv ℝ (mN eB) (0,fI U V) (0,fI U V*(g8 h).val))=
   dq U V h:=by
 funext j
 let L:(ℝ×bH K R)→L[ℝ] (ℝ×d1 (K j) (R j)):=
  (ContinuousLinearMap.fst ℝ ℝ (bH K R)).prod
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun i ↦ d1 (K i) (R i)) j).comp
      (ContinuousLinearMap.snd ℝ ℝ (bH K R)))
 let x:=((0:ℝ),fI U V)
 let v:=((0:ℝ),fI U V*(g8 h).val)
 have fZ:=fderiv_apply (g9.differentiable (by simp) x) j
 have f0:=(((eT k2).differentiable (by simp)
  (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
 have hd:(fderiv ℝ (mN eB) x v) j=
   fderiv ℝ (bF n4) (L x) (L v):=by
  change((ContinuousLinearMap.proj (R:=ℝ)
   (φ:=fun i↦aA (K i⊕R i)) j).comp (fderiv ℝ (mN eB) x)) v=_
  rw[←fZ]
  change fderiv ℝ (bF n4∘ L) x v=_
  rw[f0]
  rfl
 change m5 ((fderiv ℝ (mN eB) x v) j)=eg (U j) (V j) (h j)
 rw[hd]
 exact(congrArg (m5 (I:=K j⊕R j))
  (mj 0 (U j) (V j) (h j))).trans (q3 _)
variable{n:ℕ}
set_option maxRecDepth 4096 in
set_option maxHeartbeats 320000 in
def i0(b:Basis (Fin n) ℝ (bT K R)):
  dB K R [⋀^Fin n]→L[ℝ] ℝ where
 toAlternatingMap:=(b.map (dq 1 1)).det.compLinearMap dd
 cont:=by
  let c:=b.map (dq 1 1)
  change Continuous (fun v:Fin n→dB K R↦
   c.det (fun j↦dd (v j)))
  simp only[Basis.det_apply]
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun v:Fin n→dB K R↦(c.coord i) (dd (v j)))
  exact(c.coord i).continuous_of_finiteDimensional.comp
   (dd.continuous_of_finiteDimensional.comp (continuous_apply j))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 320000 in
def bV(b:Basis (Fin n) ℝ (bT K R))(p:bH K R):ℝ:=
 i0 b (fun i↦fderiv ℝ (mN eB) (0,p) (0,p*(g8 (b i)).val))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 320000 in
lemma hH(b:Basis (Fin n) ℝ (bT K R)):
  Continuous (bV b):=by
 apply(i0 b).toContinuousMultilinearMap.cont.comp
 apply continuous_pi
 intro i
 exact((g9.continuous_fderiv (by simp)).comp
  (continuous_const.prodMk continuous_id)).clm_apply
    (continuous_const.prodMk (continuous_id.mul continuous_const))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 320000 in
lemma fJ(b:Basis (Fin n) ℝ (bT K R))
  (U:∀j,unitary (aA (K j)))(V:∀j,unitary (aA (R j))):
  bV b (fI U V)=
   (b.map (dq 1 1)).det (fun i↦dq U V (b i)):=by
 change(b.map (dq 1 1)).det (fun i↦dd
  (fderiv ℝ (mN eB) (0,fI U V) (0,fI U V*(g8 (b i)).val)))=_
 simp only[mq]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 320000 in
lemma k3(b:Basis (Fin n) ℝ (bT K R)):
  bV b (fI 1 1)=1:=by
 rw[fJ]
 exact(b.map (dq 1 1)).det_self
set_option maxRecDepth 4096 in
set_option maxHeartbeats 320000 in
lemma jj(b:Basis (Fin n) ℝ (bT K R))
  (U:∀j,unitary (aA (K j)))(V:∀j,unitary (aA (R j))):
  bV b (fI U V)≠0:=by
 rw[fJ]
 exact((b.map (dq 1 1)).isUnit_det (b.map (dq U V))).ne_zero
set_option maxRecDepth 4096 in
set_option maxHeartbeats 320000 in
lemma ix(b:Basis (Fin n) ℝ (bT K R))
  (U:∀j,unitary (aA (K j)))(V:∀j,unitary (aA (R j))):
  0<bV b (fI U V):=by
 choose u hu using fun j↦bu.b0 (U j)
 choose v hv using fun j↦bu.b0 (V j)
 let A (t:ℝ) (j:ι):unitary (aA (K j)):=⟨u j t,(hu j).2.2.2 t⟩
 let B (t:ℝ) (j:ι):unitary (aA (R j)):=⟨v j t,(hv j).2.2.2 t⟩
 let p:ℝ→bH K R:=fun t↦fI (A t) (B t)
 have hc:Continuous p:=by
  apply continuous_pi
  intro j
  change Continuous (fun t↦((1:aA (K j)),bb (u j t) (v j t),(-1:aA (R j))))
  apply continuous_const.prodMk
  apply Continuous.prodMk _ continuous_const
  simp only[c7]
  exact((kY (K:=K j) (R:=R j)).continuous.comp (hu j).1.continuous).add
   ((jg (K:=K j) (R:=R j)).continuous.comp (hv j).1.continuous)
 have vE:A 0=1:=funext fun j↦Subtype.ext (hu j).2.1
 have vF:B 0=1:=funext fun j↦Subtype.ext (hv j).2.1
 have vG:A 1=U:=funext fun j↦Subtype.ext (hu j).2.2.1
 have vH:B 1=V:=funext fun j↦Subtype.ext (hv j).2.2.1
 let g (t:ℝ):=bV b (p t)
 have hg:Continuous g:=(hH b).comp hc
 have vI:g 0=1:=by
  change bV b (fI (A 0) (B 0))=1
  rw[vE,vF,k3]
 have vJ:g 1=bV b (fI U V):=by
  change bV b (fI (A 1) (B 1))=_
  rw[vG,vH]
 by_contra hn
 have s8:g 1≤0:=by rw[vJ];exact le_of_not_gt hn
 obtain⟨s,_,hs⟩:=intermediate_value_Icc' (show(0:ℝ)≤1 from zero_le_one)
  hg.continuousOn (show(0:ℝ)∈Set.Icc (g 1) (g 0)from⟨s8,by rw[vI];norm_num⟩)
 exact jj b (A s) (B s) hs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 320000 in
omit [Fintype ι]in
lemma lH:
  ∃p:unitary (bH K R),mN eB (0,p.val)=1:=
 ⟨⟨fI 1 1,sU 1 1⟩,p4 1 1⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 320000 in
lemma jX(b:Basis (Fin n) ℝ (bT K R)):
  ∃dX:dB K R [⋀^Fin n]→L[ℝ] ℝ,∀p:unitary (bH K R),
   mN eB (0,p.val)=1→
   0<dX (fun i↦fderiv ℝ (mN eB) (0,p.val) (0,p.val*(g8 (b i)).val)):=by
 refine⟨i0 b, ?_⟩
 intro p hp
 obtain⟨U,V,yJ⟩:=p5 p hp
 change 0<bV b p.val
 rw[yJ]
 exact ix b U V
end af.cE
namespace af.cE
open bX bX.ah bX.aW
open scoped ContDiff Matrix.Norms.L2Operator
variable{ι:Type}[Fintype ι]{K R L:ι→Type}[∀i,Fintype (K i)][∀i,Fintype (R i)][∀i,Fintype (L i)][∀i,DecidableEq (K i)][∀i,DecidableEq (R i)][∀i,DecidableEq (L i)]
open MeasureTheory Module ContinuousAlternatingMap
set_option maxRecDepth 4096 in
set_option maxHeartbeats 350000 in
def sg(p:bH K R):bT K R→ₗ[ℝ] (ℝ×bH K R) where
 toFun h:=(0,p*(g8 h).val)
 map_add' h g:=by
  refine Prod.ext (zero_add 0).symm (funext fun j=> ?_)
  exact congrArg Prod.snd ((gp (p j)).map_add (h j) (g j))
 map_smul' c h:=by
  refine Prod.ext (show(0:ℝ)=c•(0:ℝ)from(smul_zero c).symm) (funext fun j=> ?_)
  exact congrArg Prod.snd ((gp (p j)).map_smul c (h j))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 350000 in
lemma nF{n:ℕ}(b:Basis (Fin n) ℝ (bT K R)):
  Module.finrank ℝ (skewAdjoint.submodule ℝ (dB K R))≤n:=by
 let f:skewAdjoint.submodule ℝ (dB K R)→ₗ[ℝ] Sk K R:=
  { toFun := fun x j => ⟨x.val j, congrFun x.property j⟩
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl}
 have hf:Function.Injective f:=by
  intro x y he
  exact Subtype.ext (funext fun j=>congrArg Subtype.val (congrFun he j))
 have hd:=LinearMap.finrank_le_finrank_of_injective hf
 have hh:=(dq (K:=K) (R:=R) 1 1).finrank_eq
 rw[←hh,finrank_eq_card_basis b,Fintype.card_fin]at hd
 exact hd
variable{n:ℕ}
set_option maxRecDepth 4096 in
set_option maxHeartbeats 350000 in
def qz(b:Basis (Fin n) ℝ (bT K R)):Prop:=
 ∀(T:∀i,unitary (aA (R i))) (i j:Fin n),
  let v:bT K R:=fun k=>aO (T k) (b i k) (b j k)
  b.repr v i=0∧b.repr v j=0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 350000 in
lemma oq(b:Basis (Fin n) ℝ (bT K R))(hb:qz b)
  {F:ℝ×a9 K→dB K R}(hF:ContDiff ℝ ∞ F)
  (t:ℝ)(p:unitary (bH K R))(i j:Fin n):
  ∃c:Fin n→ℝ,c i=0∧c j=0∧
   fderiv ℝ (mN F) (t,p.val) (0,p.val*
    ((g8 (b i)).val*(g8 (b j)).val-(g8 (b j)).val*(g8 (b i)).val))=
    ∑l,c l•fderiv ℝ (mN F) (t,p.val) (0,p.val*(g8 (b l)).val):=by
 let v:=nE p (b i) (b j)
 have hc:b.repr v i=0∧b.repr v j=0:=
  hb (fun k=>⟨(fT p k).val.2.2,(bm (fT p k)).2.2⟩) i j
 refine⟨fun l=>b.repr v l,hc.1,hc.2, ?_⟩
 rw[lG hF]
 let d:=(fderiv ℝ (mN F) (t,p.val)).toLinearMap.comp (sg p.val)
 change d v=∑l,b.repr v l•d (b l)
 simpa only[_root_.map_sum,_root_.map_smul]using congrArg d (b.sum_repr v).symm
set_option maxRecDepth 4096 in
set_option maxHeartbeats 350000 in
lemma p6(b:Basis (Fin (n+1)) ℝ (bT K R))(hb:qz b):
  jW K R:=by
 classical
 intro F hF hu h0
 have hI:=nb hF
 have he (p:unitary (bH K R)):mN F (0,p.val)=mN eB (0,p.val):=by
  have hm:F (0,xs p.val)=eB (0,xs p.val):=h0 (oK p)
  funext j
  simp only[mN,hm]
 obtain⟨vK,vL⟩:=lH (K:=K) (R:=R)
 obtain⟨dX,m8⟩:=jX b
 let vd:ℝ→bH K R→ℝ:=fun t p=>
  dX (fun i=>fderiv ℝ (mN F) (t,p) (0,p*(g8 (b i)).val))
 have vM (p:unitary (bH K R)) (hp:mN F (0,p.val)=1):
   0<vd 0 p.val:=by
  have hd:=ji hI (g9 (K:=K) (R:=R)) 0 0 he p
  dsimp only[vd]
  simp only[hd]
  exact m8 p ((he p).symm.trans hp)
 have hj:Continuous (vd 0):=by
  apply dX.toContinuousMultilinearMap.cont.comp
  apply continuous_pi
  intro j
  exact((hI.continuous_fderiv (by simp)).comp
   (continuous_const.prodMk continuous_id)).clm_apply
     (continuous_const.prodMk (continuous_id.mul continuous_const))
 let:CompactSpace (unitary (bH K R)):=fh.qV
 let:MeasurableSpace (unitary (bH K R)):=borel _
 let:BorelSpace (unitary (bH K R)):=⟨rfl⟩
 let μ:Measure (unitary (bH K R)):=(Measure.haar (G:=unitary (bH K R))).inv
 refine eK.fx (μ:=μ)
  (f₀:=fun p:unitary (bH K R)=>mN F (0,p.val))
  (f₁:=fun p:unitary (bH K R)=>mN F (1,p.val))
  (q4:=fun p=>vd 0 p.val) (ub:=fun p=>vd 1 p.val)
  (hI.continuous.comp (continuous_const.prodMk continuous_subtype_val))
  (hI.continuous.comp (continuous_const.prodMk continuous_subtype_val))
  (hj.comp continuous_subtype_val) 1 ⟨vK,(he vK).trans vL⟩ vM ?_
 intro φ tX _
 have hi:=et.g4 (μ:=μ)
  (fun i=>g8 (b i)) hI (rI hu) (nF b)
  (fun t p i j _=>oq b hb hF t p i j)
  (fun y=>φ y•dX) (tX.smul contDiff_const) 0 1
 simpa only[ContinuousAlternatingMap.smul_apply,smul_eq_mul,vd]using hi
set_option maxRecDepth 4096 in
set_option maxHeartbeats 350000 in
lemma p7[Nonempty ι][∀i,Nonempty (K i)]:jW K R:=by
 obtain⟨n,b,hb⟩:=mo (K:=K) (R:=R)
 exact p6 b hb
end af.cE
namespace af.cE
open bX bX.ah bX.aW
open scoped ContDiff Matrix.Norms.L2Operator
variable{ι:Type}[Fintype ι]{K R L:ι→Type}[∀i,Fintype (K i)][∀i,Fintype (R i)][∀i,Fintype (L i)][∀i,DecidableEq (K i)][∀i,DecidableEq (R i)][∀i,DecidableEq (L i)]
set_option maxHeartbeats 1200000 in
lemma iy[∀i,Nonempty (K i)]
  (U:∀i,mi (a9 K) (aA (L i)))
  (Y:∀i,unitary (aA (K i⊕fm L i))):
  ∃X:unitary (a9 K),∀j,Fintype.card (K j)≤Module.finrank ℂ
   (LinearMap.ker ((bb (X.val j) (bb (U j X.val) (star (U j X.val)))*
     (Y j).val).mulVecLin-LinearMap.id)):=by
 cases isEmpty_or_nonempty ι with
 | inl he=>exact⟨1,fun j=>isEmptyElim j⟩
 | inr hn=>exact mn U Y p7
end af.cE
namespace bX
namespace c0
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology
open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff
open ContinuousAlternatingMap
open scoped ContDiff
open MeasureTheory NormedSpace
open scoped ContDiff
open Module Set ContinuousAlternatingMap
open Matrix Module
open scoped ContDiff Matrix.Norms.L2Operator
open scoped ComplexOrder
open scoped ContDiff
open NormedSpace Complex
open scoped ContDiff Matrix.Norms.L2Operator
open MeasureTheory Set Filter
open scoped Topology ContDiff
open Matrix
section
variable{I J:Type*}[Fintype I][Fintype J][DecidableEq I][DecidableEq J]
def b6(M:Matrix I I ℂ):=Module.finrank ℂ (LinearMap.ker (M.mulVecLin-LinearMap.id))
lemma iK(M:Matrix I I ℂ):
  (M-1).mulVecLin=M.mulVecLin-LinearMap.id:=by
 ext v i
 simp
lemma nG(e:I≃J)(M:Matrix I I ℂ):
  b6 (Matrix.reindex e e M)=b6 M:=by
 have h1:=LinearMap.finrank_range_add_finrank_ker (M-1).mulVecLin
 have h2:=LinearMap.finrank_range_add_finrank_ker ((Matrix.reindex e e M)-1).mulVecLin
 have hm:(Matrix.reindex e e M)-1=Matrix.reindex e e (M-1):=by
  change(Matrix.reindexAlgEquiv ℂ ℂ e) M-1=(Matrix.reindexAlgEquiv ℂ ℂ e) (M-1)
  rw[map_sub,map_one]
 have hr:=Matrix.rank_reindex e e (M-1)
 change Module.finrank ℂ (LinearMap.range ((Matrix.reindex e e (M-1)).mulVecLin))=
  Module.finrank ℂ (LinearMap.range (M-1).mulVecLin)at hr
 rw[←hm]at hr
 rw[iK]at h1 h2 hr
 rw[iK]at hr
 rw[hr]at h2
 have hc:=Fintype.card_congr e
 simp only[Module.finrank_fintype_fun_eq_card]at h1 h2
 unfold b6
 omega
end
open Matrix
variable{I:Type*}[Fintype I][DecidableEq I]
abbrev dr (M:Matrix I I ℂ):=LinearMap.ker (M.mulVecLin-LinearMap.id)
omit [DecidableEq I]in
@[simp] lemma dC (M : Matrix I I ℂ) (v : I → ℂ) :
  v∈dr M↔M.mulVec v=v:=by
 simp[dr,LinearMap.mem_ker,sub_eq_zero]
lemma sh{M:Matrix I I ℂ}(hM:M∈unitary (Matrix I I ℂ))
  {v:I→ℂ}(hv:M.mulVec v=v):(star M).mulVec v=v:=by
 calc
  (star M).mulVec v=(star M).mulVec (M.mulVec v):=congrArg _ hv.symm
  _=v:=by rw[mulVec_mulVec,hM.1,one_mulVec]
def o5 (D P : unitary (Matrix I I ℂ)) :
  (dr ((D : Matrix I I ℂ) * (P : Matrix I I ℂ)) × dr ((D : Matrix I I ℂ) * (P : Matrix I I ℂ))) →ₗ[ℂ]
    dr ((fromBlocks 0 (D : Matrix I I ℂ) (star D : Matrix I I ℂ) 0) *
        (fromBlocks 0 (star P:Matrix I I ℂ) (P:Matrix I I ℂ) 0)) where
 toFun v:=⟨Sum.elim (v.1:I→ℂ) ((star D:Matrix I I ℂ).mulVec v.2),by
  rw[dC]
  have h1:=(dC _ _).mp v.1.property
  have h2:=sh (mul_mem D.property P.property) ((dC _ _).mp v.2.property)
  simp only[star_mul]at h2
  rw[fromBlocks_multiply]
  simp only[zero_mul,mul_zero,zero_add,add_zero]
  rw[fromBlocks_mulVec]
  simp only[zero_mulVec,add_zero,zero_add]
  funext i
  cases i with
  | inl i=>simpa using congrFun h1 i
  | inr i=>
   change((star D:Matrix I I ℂ)*(star P:Matrix I I ℂ)).mulVec
        ((star D:Matrix I I ℂ).mulVec v.2) i=((star D:Matrix I I ℂ).mulVec v.2) i
   have hh:=congrArg ((star D:Matrix I I ℂ).mulVec) h2
   simpa only[mulVec_mulVec,mul_assoc]using congrFun hh i⟩
 map_add' v w:=by
  apply Subtype.ext
  funext i
  cases i<;>simp[mulVec_add]
 map_smul' c v:=by
  apply Subtype.ext
  funext i
  cases i<;>simp[mulVec_smul]
lemma i1(D P:unitary (Matrix I I ℂ)):
  Function.Injective (o5 D P):=by
 intro v w h
 have hh:=congrArg Subtype.val h
 have h1:(v.1:I→ℂ)=w.1:=funext fun i↦congrFun hh (Sum.inl i)
 have h2:(star D:Matrix I I ℂ).mulVec v.2=(star D:Matrix I I ℂ).mulVec w.2:=
  funext fun i↦congrFun hh (Sum.inr i)
 have hi:=congrArg (D:Matrix I I ℂ).mulVec h2
 simp only[mulVec_mulVec]at hi
 exact Prod.ext (Subtype.ext h1) (Subtype.ext (by simpa[D.property.2]using hi))
lemma lI(D P:unitary (Matrix I I ℂ)):
  2*b6 ((D:Matrix I I ℂ)*(P:Matrix I I ℂ))≤
   b6 ((fromBlocks 0 (D:Matrix I I ℂ) (star D:Matrix I I ℂ) 0)*
    (fromBlocks 0 (star P:Matrix I I ℂ) (P:Matrix I I ℂ) 0)):=by
 have h:=LinearMap.finrank_le_finrank_of_injective (i1 D P)
 simpa only[Module.finrank_prod,←two_mul,b6,dr]using h
end c0
end bX
namespace af.cE
open bX bX.ah bX.aW
open scoped ContDiff Matrix.Norms.L2Operator
variable{ι:Type}[Fintype ι]{K R L:ι→Type}[∀i,Fintype (K i)][∀i,Fintype (R i)][∀i,Fintype (L i)][∀i,DecidableEq (K i)][∀i,DecidableEq (R i)][∀i,DecidableEq (L i)]
open Matrix bX.c0
section
variable[DecidableEq ι]{D:ι→Type}[∀i,Fintype (D i)][∀i,DecidableEq (D i)]
omit [∀i,DecidableEq (D i)]in
private lemma q7(M:∀i,aA (D i))(x:∀i,D i→ℂ)(i:ι)(d:D i):
  (blockDiagonal' M).mulVec (fun y=>x y.1 y.2) ⟨i,d⟩=(M i).mulVec (x i) d:=by
 simp only[mulVec,dotProduct,←Finset.univ_sigma_univ,Finset.sum_sigma]
 rw[Fintype.sum_eq_single i]
 ·simp
 ·intro j hj
  exact Finset.sum_eq_zero fun k _=>by
   rw[blockDiagonal'_apply_ne _ _ _ (Ne.symm hj),zero_mul]
omit [∀i,DecidableEq (D i)]in
lemma os (M : ∀ i, aA (D i)) :
  ∑i,b6 (M i)≤b6 (blockDiagonal' M):=by
 let f : (∀ i, dr (M i)) →ₗ[ℂ] dr (blockDiagonal' M) :=
  { toFun := fun x => ⟨fun y => (x y.1).val y.2, by
     rw[dC]
     funext ⟨i,d⟩
     exact(q7 M (fun j=>(x j).val) i d).trans
          (congrFun ((dC _ _).mp (x i).property) d)⟩
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl}
 have hf:Function.Injective f:=by
  intro x y he
  exact funext fun i=>Subtype.ext (funext fun d=>
   congrFun (congrArg Subtype.val he) ⟨i,d⟩)
 have he:=LinearMap.finrank_le_finrank_of_injective hf
 rw[Module.finrank_pi_fintype]at he
 exact he
def jl{E:Type}[Fintype E][DecidableEq E](B Y:unitary (aA E)):
  aA (E⊕E):=
 fromBlocks 0 B.val (star B.val) 0*fromBlocks 0 (star Y.val) Y.val 0
lemma rK(B Y:∀j,unitary (aA (D j)))(k:ι→ℕ)
  (h:∀j,k j≤b6 ((B j).val*(Y j).val)):
  2*(∑j,k j)≤b6 (blockDiagonal' (fun j=>jl (B j) (Y j))):=by
 rw[Finset.mul_sum]
 apply le_trans _ (os (fun j=>jl (B j) (Y j)))
 exact Finset.sum_le_sum fun j _=>
  (Nat.mul_le_mul_left 2 (h j)).trans (lI (B j) (Y j))
end
def fO(X:unitary (a9 K))(U:∀i,mi (a9 K) (aA (L i)))(j:ι):
  unitary (aA (K j⊕fm L j)):=
 ⟨ah.bb (X.val j) (ah.bb (U j X.val) (star (U j X.val))),
  dM (fl X j) (dM ((U j).unitary X)
   (Unitary.star_mem_iff.mpr ((U j).unitary X)))⟩
end af.cE
namespace af.cE
open bX.ah bX.aW bX.c0
open scoped ContDiff Matrix.Norms.L2Operator
variable{ι:Type}[Fintype ι]{K L:ι→Type}[∀i,Fintype (K i)][∀i,Fintype (L i)][∀i,DecidableEq (K i)][∀i,DecidableEq (L i)]
abbrev vN (K:ι→Type) [∀i,Fintype (K i)]:=
 {i:ι//0<Fintype.card (K i)}
abbrev k4 (K:ι→Type) [∀i,Fintype (K i)] (i:vN K):=K i.val
def o6 (K : ι → Type) [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] :
  mi (a9 (k4 K)) (a9 K) where
 toFun X i:=if h:0<Fintype.card (K i)then X ⟨i,h⟩else 1
 nC:=by
  apply contDiff_pi.mpr
  intro i
  by_cases h:0<Fintype.card (K i)
  ·simp only[dif_pos h]
   exact(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun i=>aA (k4 K i)) ⟨i,h⟩).contDiff
  ·simp only[dif_neg h]
   exact contDiff_const
 unitary X:=by
  have hu (i:ι):
        (if h:0<Fintype.card (K i)then X.val ⟨i,h⟩else 1)∈unitary (aA (K i)):=by
   split
   ·exact fl X _
   ·exact one_mem _
  exact⟨funext (fun i=>(hu i).1),funext (fun i=>(hu i).2)⟩
def uY{D:Type}[Fintype D][DecidableEq D](U:mi (a9 K) (aA D)):
  mi (a9 (k4 K)) (aA D) where
 toFun X:=U (o6 K X)
 nC:=U.nC.comp (o6 K).nC
 unitary X:=U.unitary ⟨_,(o6 K).unitary X⟩
lemma nH(U:∀i,mi (a9 K) (aA (L i)))
  (Y:∀j,unitary (aA (K j⊕fm L j))):
  ∃X:unitary (a9 K),∀j,Fintype.card (K j)≤
   b6 ((fO X U j).val*(Y j).val):=by
 let:∀i:vN K,Nonempty (k4 K i):=fun i=>Fintype.card_pos_iff.mp i.property
 obtain⟨X,hX⟩:=iy (K:=k4 K) (L:=fun i=>L i.val)
  (fun i=>uY (U i.val)) (fun i=>Y i.val)
 refine⟨⟨_,(o6 K).unitary X⟩,fun j=> ?_⟩
 by_cases h:0<Fintype.card (K j)
 ·have hj:o6 K X.val j=X.val ⟨j,h⟩:=dif_pos h
  simp only[fO,hj]
  exact hX ⟨j,h⟩
 ·exact(Nat.eq_zero_of_not_pos h).le.trans (Nat.zero_le _)
lemma ku[DecidableEq ι](U:∀i,mi (a9 K) (aA (L i)))
  (Y:∀j,unitary (aA (K j⊕fm L j))):
  ∃X:unitary (a9 K),2*(∑j,Fintype.card (K j))≤
   b6 (Matrix.blockDiagonal' (fun j=>jl (fO X U j) (Y j))):=by
 obtain⟨X,hX⟩:=nH U Y
 exact⟨X,rK (fO X U) Y (fun j=>Fintype.card (K j)) hX⟩
end af.cE
namespace af
section
open Monoid
variable{G:Type u}[Group G]{m:ℕ}
namespace qA
structure dD(G:Type u)(m:ℕ)where
 aU:Fin m
 a6:ℤ
 aR:G
 iS:a6=1∨a6=-1
def dD.dW(d:dD G m):b1 G m:=
 (Coprod.inr (FreeGroup.of d.aU):b1 G m)^d.a6*Coprod.inl d.aR
def cf(l:List (dD G m)):b1 G m:=
 (l.map dD.dW).prod
@[simp] lemma vO:cf ([]:List (dD G m))=1:=rfl
@[simp] lemma qB (d : dD G m) (l : List (dD G m)) :
  cf (d::l)=d.dW*cf l:=by
 simp only[cf,List.map_cons,List.prod_cons]
private lemma q8(f:FreeGroup (Fin m))(x:b1 G m)
  (hx:∃(g:G) (l:List (dD G m)),x=Coprod.inl g*cf l):
  ∃(g:G) (l:List (dD G m)),Coprod.inr f*x=Coprod.inl g*cf l:=by
 induction f using FreeGroup.induction_on generalizing x with
 | C1=>simpa using hx
 | of j=>
  obtain⟨g,l,rfl⟩:=hx
  exact⟨1,⟨j,1,g,Or.inl rfl⟩::l,by simp[dD.dW,mul_assoc]⟩
 | inv_of j _=>
  obtain⟨g,l,rfl⟩:=hx
  exact⟨1,⟨j,-1,g,Or.inr rfl⟩::l,by simp[dD.dW,mul_assoc]⟩
 | mul a b ha hb=>
  rw[map_mul,mul_assoc]
  exact ha _ (hb x hx)
lemma o7(x:b1 G m):
  ∃(g:G) (l:List (dD G m)),x=Coprod.inl g*cf l:=by
 induction x using Coprod.induction_on' with
 | one=>exact⟨1,[],by simp⟩
 | inl_mul g x ih=>
  obtain⟨h,l,rfl⟩:=ih
  exact⟨g*h,l,by rw[map_mul,mul_assoc]⟩
 | inr_mul f x ih=>exact q8 f x ih
lemma o8{x:b1 G m}{g:G}{l:List (dD G m)}
  (he:x=Coprod.inl g*cf l){j:Fin m}(h:aQ x j≠0):l≠[]:=by
 rintro rfl
 exact h (by simp[he])
lemma mr(l:List (dD G m))(hl:l≠[])(g:G):
  ∃r:List (dD G m),r≠[]∧cf r=cf l*Coprod.inl g:=by
 induction l with
 | nil=>exact False.elim (hl rfl)
 | cons d l ih=>
  by_cases h:l=[]
  ·subst l
   exact⟨[{d with aR:=d.aR*g}],by simp,by simp[dD.dW,mul_assoc]⟩
  ·obtain⟨r,_,hr⟩:=ih h
   exact⟨d::r,by simp,by rw[qB,hr,qB,mul_assoc]⟩
lemma kv(x:b1 G m){j:Fin m}(h:aQ x j≠0):
  ∃(g:G) (l:List (dD G m)),l≠[]∧
   cf l=(Coprod.inl g)⁻¹*x*Coprod.inl g:=by
 obtain⟨g,l,he⟩:=o7 x
 obtain⟨r,hr,hv⟩:=mr l (o8 he h) g
 exact⟨g,r,hr,by rw[he,inv_mul_cancel_left,hv]⟩
lemma p8(l:List (dD G m)):
  ((List.finRange l.length).map (fun i=>(l.get i).dW)).prod=cf l:=by
 change((List.finRange l.length).map (dD.dW∘l.get)).prod=_
 rw[←List.map_map,←List.ofFn_eq_map,List.ofFn_get]
 rfl
end qA
lemma mv(w a:Fin m→b1 G m):
  Subgroup.normalClosure (Set.range (fun i=>a i*w i*(a i)⁻¹))=
   Subgroup.normalClosure (Set.range w):=by
 have le (r t:Fin m→b1 G m):
   Subgroup.normalClosure (Set.range (fun i=>t i*r i*(t i)⁻¹))≤
    Subgroup.normalClosure (Set.range r):=by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨i,rfl⟩
  have hi:r i∈Subgroup.normalClosure (Set.range r):=
   Subgroup.subset_normalClosure ⟨i,rfl⟩
  exact Subgroup.normalClosure_normal.conj_mem (r i) hi (t i)
 apply le_antisymm (le w a)
 have he:(fun i=>(a i)⁻¹*(a i*w i*(a i)⁻¹)*((a i)⁻¹)⁻¹)=w:=by
  funext i
  rw[←mul_assoc,←mul_assoc,inv_mul_cancel,one_mul,inv_inv,mul_assoc,
   inv_mul_cancel,mul_one]
 simpa only[he]using le (fun i=>a i*w i*(a i)⁻¹) (fun i=>(a i)⁻¹)
lemma ot(w a:Fin m→b1 G m):
  jI (fun i=>a i*w i*(a i)⁻¹)↔jI w:=by
 simp only[oL,pS,mv]
end
end af
namespace af.aE
section
open Monoid qA
variable{G:Type u}[Group G]{m:ℕ}
lemma mw(l:List (dD G m))(hl:l≠[]):
  ∃r:dn G m,r.eu=cf l:=by
 cases l with
 | nil=>exact False.elim (hl rfl)
 | cons d t=>
  let l:=d::t
  let r:dn G m:={
   n:=t.length
   aU:=fun i=>(l.get i).aU
   a6:=fun i=>(l.get i).a6
   aR:=fun i=>(l.get i).aR
   iS:=fun i=>(l.get i).iS}
  exact⟨r,p8 l⟩
lemma si(x:b1 G m){j:Fin m}(h:aQ x j≠0):
  ∃(r:dn G m) (g:G),r.eu=(Coprod.inl g)⁻¹*x*Coprod.inl g:=by
 obtain⟨g,l,hl,he⟩:=kv x h
 obtain⟨r,hr⟩:=mw l hl
 exact⟨r,g,hr.trans he⟩
lemma rL(w:Fin m→b1 G m)
  (hw:∀i j,aQ (w i) j=if i=j then 1 else 0):
  ∃(aj:Fin m→dn G m) (a:Fin m→G),∀i,
   (aj i).eu=(Coprod.inl (a i))⁻¹*w i*Coprod.inl (a i):=by
 have hn (i:Fin m):aQ (w i) i≠0:=by simp[hw]
 choose aj a ha using fun i=>si (w i) (hn i)
 exact⟨aj,a,ha⟩
lemma o9
  (h:∀aj:Fin m→dn G m,jI (fun i=>(aj i).eu))
  (w:Fin m→b1 G m):jI w:=by
 intro hw
 obtain⟨aj,a,ha⟩:=rL w hw
 have he:(fun i=>(aj i).eu)=
   fun i=>(Coprod.inl (a i))⁻¹*w i*((Coprod.inl (a i))⁻¹)⁻¹:=by
  funext i
  rw[inv_inv,ha]
 have hr:=h aj
 rw[he]at hr
 exact((ot w (fun i=>(Coprod.inl (a i))⁻¹)).mp hr) hw
end
end af.aE
namespace af.aE
variable{G:Type u}[Group G]{m:ℕ}{D V:Type}{aj:Fin m→dn G m}
lemma ou(p:Equiv.Perm D)(f:D→V)
  (h:∀d,f (p d)=f d){x y:D}(bY:bd p x y):f x=f y:=by
 change Relation.EqvGen (fun d e=>p d=e) x y at bY
 induction bY with
 | rel a b uI=>exact(h a).symm.trans (congrArg f uI)
 | refl _=>rfl
 | symm _ _ _ ih=>exact ih.symm
 | trans _ _ _ _ _ ih jk=>exact ih.trans jk
def hJ(p:Equiv.Perm D)(f:D→V)(s:V→D)
  (h:∀d,f (p d)=f d)(hs:∀v,f (s v)=v)
  (ho:∀d,bd p d (s (f d))):Quotient (bd p)≃V where
 toFun:=Quotient.lift f (fun _ _ bY=>ou p f h bY)
 invFun v:=Quotient.mk _ (s v)
 left_inv:=by
  intro q
  refine Quotient.inductionOn q fun d=> ?_
  exact(Quotient.sound (ho d)).symm
 right_inv:=hs
namespace au
variable(C:au aj D V)
private lemma rM(v:V)(i:Fin (aj (C.ao.cU v)).n):
  bd C.aa.σ (C.ao.bQ ⟨v,i.succ⟩) (C.ao.bQ ⟨v,i.castSucc⟩):=by
 by_cases h:C.ao.bA v=1
 ·apply(bd C.aa.σ).symm
  apply Relation.EqvGen.rel
  rw[C.ao.next,if_pos h]
  simp[dn.next]
 ·apply Relation.EqvGen.rel
  rw[C.ao.next,if_neg h]
  simp[dn.iq]
lemma q9:
  Nat.card (Quotient (bd C.aa.σ))=Nat.card V:=by
 let e:=Equiv.ofBijective C.ao.bQ ⟨C.ao.bQ.injective,C.gs⟩
 let f (d:D):=(e.symm d).1
 let s (v:V):=C.ao.bQ ⟨v,0⟩
 have hf (v:V) (i:(aj (C.ao.cU v)).gk):f (C.ao.bQ ⟨v,i⟩)=v:=
  congrArg Sigma.fst (e.symm_apply_apply ⟨v,i⟩)
 refine Nat.card_congr (hJ _ f s ?_ (fun v=>hf v 0) ?_)
 ·intro d
  obtain⟨⟨v,i⟩,rfl⟩:=C.gs d
  rw[C.ao.next,hf,hf]
 ·intro d
  obtain⟨⟨v,i⟩,rfl⟩:=C.gs d
  rw[hf]
  induction i using Fin.induction with
  | zero=>exact(bd C.aa.σ).refl _
  | succ i ih=>exact(bd C.aa.σ).trans' (C.rM v i) ih
lemma jY[Fintype D]:
  2*Nat.card (Quotient (bd C.aa.θ))=Nat.card D:=by
 let P:={d:D//C.aa.a6 d=1}
 let f (d:D):P:=
  if h:C.aa.a6 d=1 then⟨d,h⟩else
   ⟨C.aa.θ d,by rw[C.aa.cn,(C.nw d).resolve_left h];decide⟩
 have hf (d:D):f (C.aa.θ d)=f d:=by
  apply Subtype.ext
  rcases C.nw d with h | h<;>simp[f,C.aa.cn,h,C.aa.a2]
 have hs (v:P):f v.val=v:=by simp[f,v.property]
 have ho (d:D):bd C.aa.θ d (f d).val:=by
  dsimp[f]
  split
  ·exact(bd C.aa.θ).refl _
  ·exact Relation.EqvGen.rel _ _ rfl
 have hq:=Nat.card_congr (hJ _ f Subtype.val hf hs ho)
 let e:D≃P⊕P:=
  { toFun := fun d => if C.aa.a6 d = 1 then Sum.inl (f d) else Sum.inr (f d)
    invFun:=Sum.elim Subtype.val (fun v=>C.aa.θ v.val)
    left_inv:=by
     intro d
     rcases C.nw d with h | h<;>simp[f,h,C.aa.a2]
    right_inv:=by
     rintro(v|v)<;>simp[C.aa.cn,v.property,hf,hs]}
 rw[hq,Nat.card_congr e,Nat.card_sum,two_mul]
lemma vP[Fintype D][Fintype V][Nonempty D]
  (hc:C.aa.cO)(hp:C.aa.ew):
  Nat.card (Quotient (bd C.aa.θ))+2=
   Nat.card V+Nat.card (Quotient (bd C.aa.bP)):=by
 have h:Nat.card (Quotient C.aa.ag)=1:=by
  unfold a1.cO at hc
  rw[hc]
  let:Subsingleton (Quotient (⊤:Setoid D)):=
   ⟨fun x y=>Quotient.inductionOn₂ x y fun _ _=>Quotient.sound trivial⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,⟨Quotient.mk _ (Classical.arbitrary D)⟩⟩
 unfold a1.ew at hp
 rw[C.q9,h,←C.jY]at hp
 omega
lemma gy[Fintype D][Fintype V]
  (hw:∀i j,aQ (aj i).eu j=if i=j then 1 else 0):
  Nat.card V=2*(∑i,ca C.ao.cU C.ao.bA i 1):=by
 classical
 have uw (s:ℤ):
   ∑i,ca C.ao.cU C.ao.bA i s=
    ∑v,if C.ao.bA v=s then 1 else(0:ℕ):=by
  have xg (i:Fin m):ca C.ao.cU C.ao.bA i s=
    ∑v,if C.ao.cU v=i∧C.ao.bA v=s then 1 else(0:ℕ):=by
   rw[←Finset.sum_filter]
   simp[ca]
  simp only[xg]
  rw[Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _=> ?_
  rw[Fintype.sum_eq_single (C.ao.cU v)]
  ·simp
  ·intro i hi
   simp[Ne.symm hi]
 have rB:∑i,ca C.ao.cU C.ao.bA i 1=
   ∑i,ca C.ao.cU C.ao.bA i (-1):=
  Finset.sum_congr rfl fun i _=>C.sE hw i
 rw[two_mul]
 calc
  Nat.card V=∑_v:V,(1:ℕ):=by simp[Nat.card_eq_fintype_card]
  _=_:=by
   conv_rhs=>rhs;rw[rB]
   rw[uw,uw,←Finset.sum_add_distrib]
   exact Finset.sum_congr rfl fun v _=>by
    rcases C.ao.cV v with h | h<;>simp[h]
lemma p9[Fintype D][Fintype V][Nonempty D]
  (hc:C.aa.cO)(hp:C.aa.ew)
  (hw:∀i j,aQ (aj i).eu j=if i=j then 1 else 0):
  Nat.card (Quotient (bd C.aa.θ))+2=
   2*(∑i,ca C.ao.cU C.ao.bA i 1)+
    Nat.card (Quotient (bd C.aa.bP)):=by
 rw[C.vP hc hp,C.gy hw]
end au
end af.aE
namespace af.ry
open Monoid
variable{G D:Type*}[Group G]{m:ℕ}
lemma sj(dV vQ:D→Fin m)(s s':D→ℤ)(c c':D→G)
  (l:List D)(oP:∀z∈l,vQ z=dV z)
  (hs:∀z∈l,s' z=s z)(hc:∀z∈l,c' z=c z):
  eval vQ s' c' l=eval dV s c l:=by
 unfold eval
 apply congrArg List.prod
 apply List.map_congr_left
 intro z hz
 simp only[oP z hz,hs z hz,hc z hz]
lemma n5(dV:D→Fin m)(s:D→ℤ)(c:D→G)(l r:List D):
  eval dV s c (l++r)=eval dV s c l*eval dV s c r:=by
 simp only[eval,List.map_append,List.prod_append]
lemma nI(dV:D→Fin m)(s:D→ℤ)(c:D→G)
  (x y:D)(bI:List D)
  (oP:dV x=dV y)(hc:c x=1)(hs:s y=-s x):
  eval dV s c (x::y::bI)=Coprod.inl (c y)*eval dV s c bI:=by
 rw[fL,fL,oP,hc,hs,map_one,mul_one,zpow_neg]
 simp only[mul_assoc,mul_inv_cancel_left]
lemma uZ[DecidableEq D](σ:Equiv.Perm D)(dV:D→Fin m)
  (s s':D→ℤ)(c c':D→G)(ek bI:List D)(d x y:D)
  (hn:(ek++d::x::y::bI).Nodup)(hd:σ d=x)
  (oP:dV x=dV y)(hc:c x=1)(hs:s y=-s x)
  (vR:∀z∈ek++d::bI,s' z=s z)
  (wm:∀z∈ek++d::bI,c' z=if σ z=x then c z*c y else c z):
  eval dV s' c' (ek++d::bI)=eval dV s c (ek++d::x::y::bI):=by
 obtain⟨_,xh,uR⟩:=List.nodup_append.mp hn
 have vS:d∉ek:=fun h=>uR d h d (by simp) rfl
 have u0:d∉bI:=fun h=>(List.nodup_cons.mp xh).1 (by simp[h])
 have jm (l:List D) (r7:∀z∈l,z∈ek++d::bI) (xi:d∉l):
   eval dV s' c' l=eval dV s c l:=by
  refine sj dV dV s s' c c' l (fun _ _=>rfl) (fun z hz=>vR z (r7 z hz)) ?_
  intro z hz
  have gU:σ z≠x:=fun he=>xi ((σ.injective (he.trans hd.symm))▸hz)
  rw[wm z (r7 z hz),if_neg gU]
 rw[n5,n5,jm ek (by intro z hz;simp[hz]) vS,
  fL,fL,jm bI (by intro z hz;simp[hz]) u0,
  nI dV s c x y bI oP hc hs,vR d (by simp),wm d (by simp),
  if_pos hd,map_mul]
 simp only[mul_assoc]
lemma sV[DecidableEq D](σ:Equiv.Perm D)(dV:D→Fin m)
  (s s':D→ℤ)(c c':D→G)(o:D)(ek bI:List D)(x y:D)
  (hn:(o::(ek++x::y::bI)).Nodup)
  (nJ:(o::((ek++x::y::bI)++[o])).IsChain (fun d e=>σ d=e))
  (ho:s o=0)(oP:dV x=dV y)(hc:c x=1)(hs:s y=-s x)
  (vR:∀z∈o::(ek++bI),s' z=s z)
  (wm:∀z∈o::(ek++bI),c' z=if σ z=x then c z*c y else c z):
  Coprod.inl (c' o)*eval dV s' c' (ek++bI)=
   Coprod.inl (c o)*eval dV s c (ek++x::y::bI):=by
 let d:=(o::ek).getLast (List.cons_ne_nil _ _)
 let hO:=(o::ek).dropLast
 have ue:hO++[d]=o::ek:=List.dropLast_concat_getLast _
 have nK (l:List D):hO++d::l=o::(ek++l):=by
  calc
   _=(hO++[d])++l:=by simp
   _=_:=by rw[ue];rfl
 have xj:(hO++d::x::y::(bI++[o])).IsChain (fun a b=>σ a=b):=by
  rw[nK]
  simpa only[List.append_assoc,List.cons_append]using nJ
 have hd:σ d=x:=(List.isChain_append_cons_cons.mp xj).2.1
 have h:=uZ σ dV s s' c c' hO bI d x y
  (by rw[nK];exact hn) hd oP hc hs
  (by rw[nK];exact vR) (by rw[nK];exact wm)
 rw[nK,nK,fL,fL,vR o List.mem_cons_self,ho,zpow_zero,one_mul]at h
 exact h
end af.ry
namespace af.aE
open Monoid
open scoped Classical
variable{G:Type*}[Group G]{m:ℕ}{D V:Type}{aj:Fin m→dn G m}
def a1.bJ(r:a1 G m D)(u:D→G)(l:List D):b1 G m:=
 (l.map fun d=>(Coprod.inl (u d))⁻¹*
   (Coprod.inr (FreeGroup.of (r.aU d)):b1 G m)^r.a6 d*
   Coprod.inl (u (r.θ d))).prod
lemma a1.pa(r:a1 G m D)(u:D→G)
  (hu:∀d,r.aR d=u (r.θ d)*(u (r.σ d))⁻¹)(o a:D)(l:List D)
  (hc:(a::(l++[o])).IsChain (fun d e=>r.σ d=e)):
  (Coprod.inl (u (r.σ a)))⁻¹*eb r.aU r.a6 r.aR l=
    r.bJ u l*(Coprod.inl (u o))⁻¹:=by
 induction l generalizing a with
 | nil=>
  have h:r.σ a=o:=by simpa using hc
  simp[eb,bJ,h]
 | cons d l ih=>
  obtain⟨ha,ht⟩:=List.isChain_cons_cons.mp hc
  have h:=ih d ht
  unfold eb bJ at h⊢
  simp only[List.map_cons,List.prod_cons,ha,hu d,map_mul,map_inv,mul_assoc]
  rw[h]
  simp only[mul_assoc]
lemma an.cA(M:an aj D V):
  M.dW=Coprod.inl (M.a8 M.aB)*M.aa.bJ M.a8 M.bS*
   (Coprod.inl (M.a8 M.aB))⁻¹:=by
 have h:=M.aa.pa M.a8 M.c9 M.aB M.aB M.bS M.d4
 rw[dW,M.c9,M.iE,map_mul,map_inv,mul_assoc,h,mul_assoc]
def a1.ra(r:a1 G m D)(u:D→G):a1 G m D:=
 {r with aR:=fun d=>u (r.θ d)*(u (r.σ d))⁻¹}
lemma an.pb(M:an aj D V){d:D}
  (hd:d≠M.aB):M.aa.θ d≠M.aB:=
 fun h=>hd (M.aa.θ.injective (h.trans M.iE.symm))
def an.bl(M:an aj D V)(a:G):
  an aj D V:=by
 let u:=Function.update M.a8 M.aB (a*M.a8 M.aB)
 let r:=M.aa.ra u
 have hd (p):M.ao.bQ p≠M.aB:=
  fun h=>M.dg p (List.mem_cons.mpr (Or.inl h))
 let A:cG aj V r:=
  { M.ao with
    b9:=by
     intro v i
     have tW:M.aa.σ (M.ao.bQ ⟨v,i⟩)≠M.aB:=by
      rw[M.ao.next]
      exact hd _
     rw[←M.ao.b9]
     change u (M.aa.θ _)*(u (M.aa.σ _))⁻¹=M.aa.aR _
     rw[M.c9]
     simp only[u,Function.update_of_ne (M.pb (hd _)),Function.update_of_ne tW]}
 exact{M with aa:=r,ao:=A,a8:=u,c9:=fun _=>rfl}
lemma an.kx(M:an aj D V)(a:G):
  (M.bl a).dW=Coprod.inl a*M.dW*(Coprod.inl a)⁻¹:=by
 let u:=Function.update M.a8 M.aB (a*M.a8 M.aB)
 have ht:M.aa.bJ u M.bS=M.aa.bJ M.a8 M.bS:=by
  apply congrArg List.prod
  apply List.map_congr_left
  intro d hd
  have hn:d≠M.aB:=fun h=>(List.nodup_cons.mp M.iF).1 (h▸hd)
  simp only[u,Function.update_of_ne hn,Function.update_of_ne (M.pb hn)]
 rw[cA,cA]
 change Coprod.inl (u M.aB)*M.aa.bJ u M.bS*(Coprod.inl (u M.aB))⁻¹=_
 rw[ht]
 simp only[u,Function.update_self,map_mul,mul_inv_rev,mul_assoc]
lemma aL.bl{x:b1 G m}(h:aL aj x)(g:G):
  aL aj (Coprod.inl g*x*(Coprod.inl g)⁻¹):=by
 obtain⟨D,V,fD,fV,M,hl,rfl⟩:=h
 exact⟨D,V,fD,fV,M.bl g,hl,M.kx g⟩
def k5 (aj : Fin m → dn G m) : Prop :=
 ∀(D V:Type) [Fintype D] [Fintype V] [DecidableEq D] (M:an aj D V)
  (ek bI:List D) (x y:D),M.bS=ek++x::y::bI→
     M.aa.σ x=y→M.aa.aU x=M.aa.aU y→
     M.aa.aR x=1→M.aa.a6 y=-M.aa.a6 x→
     ∃N:an aj D V,N.aB=M.aB∧N.bS=ek++bI∧
        N.aa.aU=M.aa.aU∧
        (∀z∈M.aB::(ek++bI),N.aa.a6 z=M.aa.a6 z)∧
        (∀z∈M.aB::(ek++bI),N.aa.aR z=
          if M.aa.σ z=x then M.aa.aR z*M.aa.aR y else M.aa.aR z)
lemma k5.wE(h:k5 aj):wD aj:=by
 intro D V _ _ M ek bI x y hl tW hc hx hy
 obtain⟨N,ho,uJ,u1,hs,sf⟩:=h D V M ek bI x y hl tW hc hx hy
 refine⟨N,uJ, ?_⟩
 have wy:=M.aa.cn M.aB
 rw[M.iE]at wy
 have hz:M.aa.a6 M.aB=0:=by omega
 have hn:=M.iF
 have nJ:=M.d4
 rw[hl]at hn nJ
 unfold an.dW
 rw[ho,uJ,hl,u1]
 exact ry.sV M.aa.σ M.aa.aU M.aa.a6 N.aa.a6
  M.aa.aR N.aa.aR M.aB ek bI x y hn nJ hz hc hx hy hs sf
structure dQ(aj:Fin m→dn G m):Prop where
 pos:∀i,aL aj (aj i).eu
 neg:∀i,aL aj (aj i).eu⁻¹
 mul:∀{x y},aL aj x→aL aj y→aL aj (x*y)
 bD:∀(j:Fin m) {x},aL aj x→
  aL aj (Coprod.inr (FreeGroup.of j)*x*(Coprod.inr (FreeGroup.of j))⁻¹)
 cb:∀(j:Fin m) {x},aL aj x→
  aL aj ((Coprod.inr (FreeGroup.of j))⁻¹*x*Coprod.inr (FreeGroup.of j))
lemma dQ.tA(h:dQ aj):
  eG aj where
 pos:=h.pos
 neg:=h.neg
 mul:=h.mul
 bl:=fun g _ hx=>hx.bl g
 bD:=h.bD
 cb:=h.cb
end af.aE
namespace af.aE
open Monoid
variable{G:Type*}[Group G]{m:ℕ}
namespace sI
variable{I:Type}
private abbrev gz (I:Type):=(I⊕I)⊕Unit
private abbrev eh (x:I):gz I:= .inl (.inl x)
private abbrev b4 (x:I):gz I:= .inl (.inr x)
private abbrev ky:gz I:= .inr ()
private def kP:Equiv.Perm (gz I):=
 (Equiv.sumComm I I).sumCongr (1:Equiv.Perm Unit)
variable[DecidableEq I](p:Equiv.Perm I)(a:I)
private def f3:Equiv.Perm (gz I):=
 Equiv.swap (b4 a) ky*((p.symm.sumCongr p).sumCongr (1:Equiv.Perm Unit))
private lemma jn:f3 p a ky=b4 a:=by
 simp[f3,ky]
private lemma e7(j:I):f3 p a (eh j)=eh (p.symm j):=by
 simp[f3,eh,b4,ky,Equiv.swap_apply_def]
private lemma en(j:I):f3 p a (b4 j)=
  if p j=a then ky else b4 (p j):=by
 simp[f3,b4,ky,Equiv.swap_apply_def]
private lemma d4(t:List I)(hn:(a::t).Nodup)
  (hc:((a::t)++[a]).IsChain (fun i j=>p i=j)):
  (ky::((a::t).map b4++[ky])).IsChain (fun i j=>f3 p a i=j):=by
 refine List.isChain_cons_cons.mpr ⟨jn p a, ?_⟩
 suffices∀(x:I) (l:List I),a∉l→
   (x::(l++[a])).IsChain (fun i j=>p i=j)→
   (b4 x::(l.map b4++[ky])).IsChain (fun i j=>f3 p a i=j)from
  this a t (List.nodup_cons.mp hn).1 hc
 intro x l
 induction l generalizing x with
 | nil=>
  intro _ h
  have hx:p x=a:=by simpa using h
  simp[en,hx]
 | cons y l ih=>
  intro h bY
  obtain⟨hy,ht⟩:=List.isChain_cons_cons.mp bY
  have gU:y≠a:=fun e=>h (by simp[e])
  refine List.isChain_cons_cons.mpr ⟨?_,ih y (fun he=>h (List.mem_cons_of_mem _ he)) ht⟩
  simp[en,hy,gU]
omit [DecidableEq I]in
private lemma ux(q:Equiv.Perm (gz I))(f:I→ gz I)
  (oT:∀i,bd q (f (p i)) (f i))
  (t:List I)(hc:(a::t).IsChain (fun i j=>p i=j))
  (j:I)(hj:j∈a::t):bd q (f j) (f a):=by
 induction t generalizing a with
 | nil=>
  have:j=a:=by simpa using hj
  rw[this]
 | cons k t ih=>
  obtain⟨e,ht⟩:=List.isChain_cons_cons.mp hc
  rcases List.mem_cons.mp hj with rfl | h
  ·exact(bd q).refl _
  ·exact(bd q).trans' (ih k ht h) (e▸oT a)
omit [DecidableEq I]in
private lemma jY:Nat.card (Quotient (bd (kP (I:=I))))=
  Nat.card (I⊕Unit):=by
 let f:gz I→I⊕Unit:=Sum.elim (Sum.elim Sum.inl Sum.inl) Sum.inr
 let s:I⊕Unit→ gz I:=Sum.elim eh Sum.inr
 refine Nat.card_congr (hJ _ f s ?_ ?_ ?_)
 ·rintro((j|j)|j)<;>rfl
 ·rintro(j|j)<;>rfl
 ·rintro((j|j)|j)
  ·exact(bd kP).refl _
  ·exact Relation.EqvGen.rel _ _ rfl
  ·exact(bd kP).refl _
private lemma sm:Nat.card (Quotient (bd (f3 p a*kP)))=Nat.card I:=by
 let f:gz I→I:=Sum.elim (Sum.elim id p.symm) (fun _=>p.symm a)
 let q:=f3 p a*kP
 have ho (j:I):bd q (b4 j) (eh (p.symm j)):=
  Relation.EqvGen.rel _ _ (e7 p a j)
 refine Nat.card_congr (hJ q f eh ?_ (fun _=>rfl) ?_)
 ·rintro((j|j)|_)
  ·change f (f3 p a (b4 j))=j
   rw[en]
   split
   ·next h=>change p.symm a=j;rw[←h,p.symm_apply_apply]
   ·exact p.symm_apply_apply j
  ·change f (f3 p a (eh j))=p.symm j
   rw[e7]
   rfl
  ·change f (f3 p a ky)=p.symm a
   rw[jn]
   rfl
 ·rintro((j|j)|_)
  ·exact(bd q).refl _
  ·exact ho j
  ·exact(bd q).trans' (Relation.EqvGen.rel _ _ (jn p a)) (ho a)
private lemma a7[Fintype I](t:List I)
  (hc:(a::t).IsChain (fun i j=>p i=j))(he:∀i,i∈a::t):
  Nat.card (Quotient (bd (f3 p a)))+Nat.card (Quotient (bd (kP (I:=I))))+
   Nat.card (Quotient (bd (f3 p a*kP)))=
    Nat.card (gz I)+2*Nat.card (Quotient (bd (f3 p a)⊔bd kP)):=by
 let q:=f3 p a
 have hi (j:I):bd q (eh j) (eh a):=by
  refine ux p a q eh ?_ t hc j (he j)
  intro k
  apply Relation.EqvGen.rel
  rw[show q=f3 p a from rfl,e7,p.symm_apply_apply]
 have hm:bd q ky (b4 a):=Relation.EqvGen.rel _ _ (jn p a)
 have ho (j:I):bd q (b4 j) (b4 a):=by
  refine ux p a q b4 ?_ t hc j (he j)
  intro k
  apply(bd q).symm'
  by_cases h:p k=a
  ·rw[h]
   exact(bd q).trans' (Relation.EqvGen.rel _ _ (by
    change f3 p a (b4 k)=ky
    simp[en,h])) hm
  ·apply Relation.EqvGen.rel
   change f3 p a (b4 k)=b4 (p k)
   simp[en,h]
 have hv:Nat.card (Quotient (bd q))=Nat.card Bool:=by
  let f:gz I→Bool:=Sum.elim (Sum.elim (fun _=>false) (fun _=>true)) (fun _=>true)
  let s (b:Bool):=if b then b4 a else eh a
  refine Nat.card_congr (hJ q f s ?_ ?_ ?_)
  ·rintro((j|j)|_)
   ·change f (f3 p a (eh j))=false
    rw[e7]
    rfl
   ·change f (f3 p a (b4 j))=true
    rw[en]
    split<;>rfl
   ·change f (f3 p a ky)=true
    rw[jn]
    rfl
  ·rintro(_|_)<;>rfl
  ·rintro((j|j)|_)
   ·exact hi j
   ·exact ho j
   ·exact hm
 have uy:Nat.card (Quotient (bd q⊔bd kP))=1:=by
  let S:=bd q⊔bd kP
  have l:bd q≤S:=le_sup_left
  have r:bd kP≤S:=le_sup_right
  have hx:∀d,S d (b4 a):=by
   rintro((j|j)|_)
   ·exact S.trans' (l (hi j)) (r (Relation.EqvGen.rel _ _ rfl))
   ·exact l (ho j)
   ·exact l hm
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩,⟨Quotient.mk _ ky⟩⟩
  intro x y
  exact Quotient.inductionOn₂ x y fun u v=>
   Quotient.sound (S.trans' (hx u) (S.symm' (hx v)))
 unfold q at hv uy
 rw[hv,uy,jY,sm]
 simp[gz,Nat.card_eq_fintype_card]
 omega
private lemma oF(aj:Fin m→dn G m)(i:Fin m)
  (ρ:Equiv.Perm (aj i).gk)(ε:ℤ)
  (s:(aj i).gk→ℤ)(u v:(aj i).gk→G)
  (oJ:ε=1∨ε=-1)
  (hp:∀j,ρ.symm j=if ε=1 then(aj i).next j else(aj i).iq j)
  (hs:∀j,-s j=ε*(aj i).a6 j)
  (hv:∀j,v j*(u (ρ.symm j))⁻¹=if ε=1 then
    (aj i).aR j else((aj i).aR ((aj i).iq j))⁻¹)
  (l:List (aj i).gk)(x:(aj i).gk)(t:List (aj i).gk)
  (hl:l=x::t)(hn:l.Nodup)(he:∀j,j∈l)
  (hc:(l++[x]).IsChain (fun j k=>ρ j=k)):
  aL aj (l.map fun j=>(Coprod.inl (v j))⁻¹*
   (Coprod.inr (FreeGroup.of ((aj i).aU j)):b1 G m)^s j*
   Coprod.inl (u j)).prod:=by
 subst l
 let w:gz (aj i).gk→G:=Sum.elim (Sum.elim u v) (fun _=>1)
 let r:a1 G m (gz (aj i).gk):={
  σ:=f3 ρ x
  θ:=kP
  aU:=Sum.elim (Sum.elim (aj i).aU (aj i).aU) (fun _=>(aj i).aU x)
  a6:=Sum.elim (Sum.elim (fun j=>-s j) s) (fun _=>0)
  aR:=fun d=>w (kP d)*(w (f3 ρ x d))⁻¹
  a2:=by rintro((j|j)|j)<;>rfl
  cF:=by rintro((j|j)|j)<;>rfl
  cn:=by rintro((j|j)|j)<;>simp[kP]}
 let A:cG aj Unit r:={
  cU:=fun _=>i
  bA:=fun _=>ε
  cV:=fun _=>oJ
  bQ:=⟨fun z=>eh z.2,by
   rintro⟨⟨⟩,j⟩ ⟨⟨⟩,k⟩ e
   have h:=Sum.inl.inj (Sum.inl.inj e)
   cases h
   rfl⟩
  next:=by
   intro _ j
   exact(e7 ρ x j).trans (congrArg eh (hp j))
  aU:=fun _ _=>rfl
  a6:=fun _ j=>hs j
  b9:=by
   intro _ j
   change v j*(w (f3 ρ x (eh j)))⁻¹=_
   rw[e7]
   exact hv j}
 let M:an aj (gz (aj i).gk) Unit:={
  aa:=r
  ao:=A
  aB:=ky
  bS:=(x::t).map b4
  iE:=rfl
  iF:=by
   refine List.nodup_cons.mpr ⟨by simp[List.mem_map,ky,b4],hn.map ?_⟩
   exact fun _ _ e=>Sum.inr.inj (Sum.inl.inj e)
  d4:=d4 ρ x t hn hc
  iS:=by
   intro d hd
   obtain⟨j,_,rfl⟩:=List.mem_map.mp hd
   change s j=1∨s j=-1
   have h:=hs j
   rcases oJ with h' | h'<;>rcases (aj i).iS j with xN | xN<;>
    simp only[h',xN,one_mul,neg_one_mul]at h<;>omega
  dg:=by
   rintro⟨_,j⟩
   change eh j∉ky::(x::t).map b4
   simp[List.mem_map,eh,b4,ky]
  gs:=by
   rintro((j|j)|_)
   ·exact Or.inl ⟨⟨(),j⟩,rfl⟩
   ·exact Or.inr (Or.inl (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,he j,rfl⟩)))
   ·exact Or.inr (Or.inl (List.mem_cons.mpr (Or.inl rfl)))
  a7:=a7 ρ x t (List.isChain_append.mp hc).1 he
  a8:=w
  c9:=fun _=>rfl}
 refine⟨_,_,inferInstance,inferInstance,M,List.cons_ne_nil _ _, ?_⟩
 rw[M.cA]
 change Coprod.inl (1:G)*r.bJ w ((x::t).map b4)*
  (Coprod.inl (1:G))⁻¹=_
 rw[map_one,inv_one,one_mul,mul_one]
 unfold a1.bJ
 rw[List.map_map]
 rfl
private def gA(r:dn G m):Equiv.Perm r.gk where
 toFun:=r.next
 invFun:=r.iq
 left_inv:=by
  intro j
  induction j using Fin.lastCases<;>simp[dn.next,dn.iq]
 right_inv:=by
  intro j
  induction j using Fin.cases<;>simp[dn.next,dn.iq]
omit [Group G]in
private lemma uz(r:dn G m):
  (List.finRange (r.n+1)).IsChain (fun j k=>gA r j=k):=by
 apply List.isChain_iff_getElem.mpr
 intro j hj
 simp only[List.length_finRange]at hj
 let i:Fin r.n:=⟨j,by omega⟩
 have fZ:(List.finRange (r.n+1))[j]=i.castSucc:=by
  apply Fin.ext
  rw[List.getElem_finRange]
  rfl
 have f0:(List.finRange (r.n+1))[j+1]=i.succ:=by
  apply Fin.ext
  rw[List.getElem_finRange]
  rfl
 rw[fZ,f0]
 simp[gA,dn.next]
omit [Group G]in
private lemma fU(r:dn G m):
  (List.finRange (r.n+1)++[0]).IsChain (fun j k=>gA r j=k):=by
 refine List.isChain_append.mpr ⟨uz r,List.isChain_singleton _, ?_⟩
 simp[List.finRange_succ_last,gA,dn.next]
omit [Group G]in
private lemma tB(r:dn G m):
  ((List.finRange (r.n + 1)).reverse ++ [Fin.last r.n]).IsChain
    (fun j k=>(gA r).symm j=k):=by
 refine List.isChain_append.mpr ⟨List.isChain_reverse.mpr ?_,List.isChain_singleton _, ?_⟩
 ·exact(uz r).imp (fun _ _ h=>(gA r).symm_apply_eq.mpr h.symm)
 ·simp[List.finRange_succ,gA,dn.iq]
end sI
open sI
lemma aL.uf(aj:Fin m→dn G m)(i:Fin m):
  aL aj (aj i).eu:=by
 have h:=oF aj i (gA (aj i)) (-1) (aj i).a6 (aj i).aR (fun _=>1)
  (Or.inr rfl) (by intro j;simp[gA]) (by intro j;simp)
  (by intro j;simp[gA]) (List.finRange ((aj i).n+1)) 0 _
  List.finRange_succ (List.nodup_finRange _) (by simp) (fU (aj i))
 simpa only[dn.eu,eb,map_one,inv_one,one_mul]using h
lemma aL.ug(aj:Fin m→dn G m)(i:Fin m):
  aL aj (aj i).eu⁻¹:=by
 have h:=oF aj i (gA (aj i)).symm 1 (fun j=>-(aj i).a6 j)
  (fun _=>1) (aj i).aR (Or.inl rfl) (by intro j;simp[gA])
  (by intro j;simp) (by intro j;simp) (List.finRange ((aj i).n+1)).reverse
  (Fin.last (aj i).n) ((List.finRange (aj i).n).map Fin.castSucc).reverse
  (by rw[List.finRange_succ_last];simp) (by simp[List.nodup_finRange])
  (by simp) (tB (aj i))
 unfold dn.eu eb
 rw[List.prod_inv_reverse,List.map_map]
 simpa only[List.map_reverse,Function.comp_def,map_one,mul_one,zpow_neg,
  mul_inv_rev]using h
end af.aE
namespace af.aE
open Monoid Equiv
open scoped Classical
variable{G:Type*}[Group G]{m:ℕ}{D E V W:Type}{aj:Fin m→dn G m}
lemma a1.nL(r:a1 G m D)(u:D→G)(l k:List D):
  r.bJ u (l++k)=r.bJ u l*r.bJ u k:=by
 simp only[bJ,List.map_append,List.prod_append]
lemma a1.kj(r:a1 G m D)(q:a1 G m E)
  (u:D→G)(v:E→G)(f:D→E)(g:G)
  (hb:∀d,q.θ (f d)=f (r.θ d))
  (hc:∀d,q.aU (f d)=r.aU d)
  (hs:∀d,q.a6 (f d)=r.a6 d)
  (hg:∀d,v (f d)=u d*g)(l:List D):
  q.bJ v (l.map f)=(Coprod.inl g)⁻¹*r.bJ u l*Coprod.inl g:=by
 induction l with
 | nil=>simp[bJ]
 | cons d l ih=>
  simp only[bJ,List.map_cons,List.prod_cons]at ih⊢
  rw[ih]
  simp only[hb,hc,hs,hg,map_mul,mul_inv_rev,mul_assoc,mul_inv_cancel_left]
namespace an
variable(M:an aj D V)(N:an aj E W)
def gJ:G:=(N.a8 N.aB)⁻¹*M.a8 M.aB
def cR:D⊕E→G:=
 Sum.elim M.a8 (fun d=>N.a8 d*M.gJ N)
def gK(σ:Perm (D⊕E)):a1 G m (D⊕E) where
 σ:=σ
 θ:=M.aa.θ.sumCongr N.aa.θ
 aU:=Sum.elim M.aa.aU N.aa.aU
 a6:=Sum.elim M.aa.a6 N.aa.a6
 aR:=fun d=>
  M.cR N ((M.aa.θ.sumCongr N.aa.θ) d)*(M.cR N (σ d))⁻¹
 a2:=by
  rintro(d | d)
  ·exact congrArg Sum.inl (M.aa.a2 d)
  ·exact congrArg Sum.inr (N.aa.a2 d)
 cF:=by
  rintro(d | d)
  ·exact M.aa.cF d
  ·exact N.aa.cF d
 cn:=by
  rintro(d | d)
  ·exact M.aa.cn d
  ·exact N.aa.cn d
def ei:List (D⊕E):=M.bS.map Sum.inl++N.bS.map Sum.inr
structure fP where
 σ:Perm (D⊕E)
 left:∀d,M.aa.σ d≠M.aB→σ (.inl d)= .inl (M.aa.σ d)
 right:∀d,d≠N.aB→N.aa.σ d≠N.aB→σ (.inr d)= .inr (N.aa.σ d)
 rb:σ (.inr N.aB)= .inr N.aB
 d4:(Sum.inl M.aB::(M.ei N++[.inl M.aB])).IsChain
  (fun d e=>σ d=e)
 a7:(M.gK N σ).ew
def lz:V⊕W→Fin m:=Sum.elim M.ao.cU N.ao.cU
def pc:(Σ v,(aj (M.lz N v)).gk)→D⊕E
 | ⟨.inl v,i⟩=> .inl (M.ao.bQ ⟨v,i⟩)
 | ⟨.inr w,i⟩=> .inr (N.ao.bQ ⟨w,i⟩)
lemma pd:Function.Injective (M.pc N):=by
 rintro⟨v,i⟩ ⟨w,j⟩ he
 cases v with
 | inl v=>
  cases w with
  | inl w=>
   have h:=M.ao.bQ.injective (Sum.inl.inj he)
   exact congrArg (fun z:Σ v,(aj (M.ao.cU v)).gk=>
    (⟨Sum.inl z.1,z.2⟩:Σ v,(aj (M.lz N v)).gk)) h
  | inr w=>exact False.elim (Sum.inl_ne_inr he)
 | inr v=>
  cases w with
  | inl w=>exact False.elim (Sum.inr_ne_inl he)
  | inr w=>
   have h:=N.ao.bQ.injective (Sum.inr.inj he)
   exact congrArg (fun z:Σ w,(aj (N.ao.cU w)).gk=>
    (⟨Sum.inr z.1,z.2⟩:Σ v,(aj (M.lz N v)).gk)) h
lemma h3(a:Σ v,(aj (M.ao.cU v)).gk):
  M.ao.bQ a≠M.aB:=
 fun h=>M.dg a (List.mem_cons.mpr (Or.inl h))
lemma fo(v:V)(i:(aj (M.ao.cU v)).gk):
  M.aa.σ (M.ao.bQ ⟨v,i⟩)≠M.aB:=by
 rw[M.ao.next]
 exact M.h3 _
def rN (p : M.fP N) :
  cG aj (V⊕W) (M.gK N p.σ) where
 cU:=M.lz N
 bA:=Sum.elim M.ao.bA N.ao.bA
 cV:=by
  rintro(v|w)
  ·exact M.ao.cV v
  ·exact N.ao.cV w
 bQ:=⟨M.pc N,M.pd N⟩
 next := by
  rintro(v | w) i
  ·exact(p.left _ (M.fo v i)).trans (congrArg Sum.inl (M.ao.next v i))
  ·exact(p.right _ (N.h3 _) (N.fo w i)).trans
        (congrArg Sum.inr (N.ao.next w i))
 aU:=by
  rintro(v|w) i
  ·exact M.ao.aU v i
  ·exact N.ao.aU w i
 a6:=by
  rintro(v|w) i
  ·exact M.ao.a6 v i
  ·exact N.ao.a6 w i
 b9 := by
  rintro(v|w) i
  ·refine Eq.trans ?_ (M.ao.b9 v i)
   rw[M.c9]
   change M.a8 (M.aa.θ _)*
       (M.cR N (p.σ (.inl (M.ao.bQ ⟨v,i⟩))))⁻¹=_
   rw[p.left _ (M.fo v i)]
   rfl
  ·refine Eq.trans ?_ (N.ao.b9 w i)
   rw[N.c9]
   change N.a8 (N.aa.θ _)*M.gJ N*
       (M.cR N (p.σ (.inr (N.ao.bQ ⟨w,i⟩))))⁻¹=_
   rw[p.right _ (N.h3 _) (N.fo w i)]
   simp only[cR,Sum.elim_inr,mul_inv_rev,mul_assoc,mul_inv_cancel_left]
def eA(p:M.fP N):an aj (D⊕E) (V⊕W) where
 aa:=M.gK N p.σ
 ao:=M.rN N p
 aB:= .inl M.aB
 bS:=M.ei N
 iE:=congrArg Sum.inl M.iE
 d4:=p.d4
 a7:=p.a7
 a8:=M.cR N
 c9:=fun _=>rfl
 iF:=by
  change((M.aB::M.bS).map Sum.inl++N.bS.map Sum.inr:List (D⊕E)).Nodup
  refine List.nodup_append.mpr ⟨M.iF.map Sum.inl_injective,
   N.iF.of_cons.map Sum.inr_injective,?_⟩
  intro x hx y hy he
  obtain⟨x,_,rfl⟩:=List.mem_map.mp hx
  obtain⟨y,_,rfl⟩:=List.mem_map.mp hy
  exact Sum.inl_ne_inr he
 iS:=by
  intro d hd
  rcases List.mem_append.mp hd with h|h
  ·obtain⟨d,xk,rfl⟩:=List.mem_map.mp h
   exact M.iS d xk
  ·obtain⟨d,xk,rfl⟩:=List.mem_map.mp h
   exact N.iS d xk
 dg:=by
  rintro⟨v|w,i⟩ he
  ·change Sum.inl (M.ao.bQ ⟨v,i⟩)∈(Sum.inl M.aB::M.ei N)at he
   exact M.dg ⟨v,i⟩ (by simpa[ei,List.mem_map]using he)
  ·change Sum.inr (N.ao.bQ ⟨w,i⟩)∈(Sum.inl M.aB::M.ei N)at he
   have hh:N.ao.bQ ⟨w,i⟩∈N.bS:=by simpa[ei,List.mem_map]using he
   exact N.dg ⟨w,i⟩ (List.mem_cons_of_mem _ hh)
 gs:=by
  rintro(d | d)
  ·rcases M.gs d with⟨⟨v,i⟩,hi⟩ | hi | ⟨hd,cY⟩
   ·exact Or.inl ⟨⟨.inl v,i⟩,congrArg Sum.inl hi⟩
   ·exact Or.inr (Or.inl (by simp[ei,List.mem_map];simpa using hi))
   ·by_cases he:d=M.aB
    ·exact Or.inr (Or.inl (List.mem_cons.mpr (Or.inl (congrArg Sum.inl he))))
    exact Or.inr (Or.inr ⟨(p.left d (by rw[hd];exact he)).trans (congrArg Sum.inl hd),
         congrArg Sum.inl cY⟩)
  ·rcases N.gs d with⟨⟨w,i⟩,hi⟩ | hi | ⟨hd,cY⟩
   ·exact Or.inl ⟨⟨.inr w,i⟩,congrArg Sum.inr hi⟩
   ·rcases List.mem_cons.mp hi with he | he
    ·subst d
     exact Or.inr (Or.inr ⟨p.rb,congrArg Sum.inr N.iE⟩)
    ·exact Or.inr (Or.inl (by simp[ei,List.mem_map,he]))
   ·by_cases he:d=N.aB
    ·subst d
     exact Or.inr (Or.inr ⟨p.rb,congrArg Sum.inr N.iE⟩)
    exact Or.inr (Or.inr ⟨(p.right d he (by rw[hd];exact he)).trans (congrArg Sum.inr hd),
         congrArg Sum.inr cY⟩)
lemma rd(p:M.fP N):
  (M.eA N p).dW=M.dW*N.dW:=by
 rw[cA,cA,cA]
 change Coprod.inl (M.a8 M.aB)*
  (M.gK N p.σ).bJ (M.cR N)
    (M.bS.map Sum.inl++N.bS.map Sum.inr)*
  (Coprod.inl (M.a8 M.aB))⁻¹=_
 rw[a1.nL,
  M.aa.kj _ M.a8 _ Sum.inl 1 (fun _=>rfl)
   (fun _=>rfl) (fun _=>rfl) (fun d=>(mul_one _).symm),
  N.aa.kj _ N.a8 _ Sum.inr (M.gJ N)
   (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) (fun _=>rfl)]
 simp only[gJ,map_mul,map_inv,map_one,inv_one,one_mul,mul_one,
  mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel]
lemma rf(p:M.fP N)(hn:M.bS≠[]):
  (M.eA N p).bS≠[]:=by
 change M.bS.map (Sum.inl:D→D⊕E)++N.bS.map Sum.inr≠[]
 intro he
 exact hn (List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1)
end an
lemma aL.qa
  (xl:∀(D E V W:Type) [Fintype D] [Fintype E]
    (M:an aj D V) (N:an aj E W),
    Nonempty (M.fP N))
  {x y:b1 G m}(hx:aL aj x)(hy:aL aj y):
  aL aj (x*y):=by
 obtain⟨D,V,fD,fV,M,hm,rfl⟩:=hx
 obtain⟨E,W,fE,fW,N,_,rfl⟩:=hy
 obtain⟨p⟩:=xl D E V W M N
 exact⟨D⊕E,V⊕W,inferInstance,inferInstance,M.eA N p,
  M.rf N p hm,M.rd N p⟩
end af.aE
namespace af.aE
open bX.aC
variable{G:Type*}[Group G]{m:ℕ}{D E V W:Type}{aj:Fin m→dn G m}
lemma an.lJ[Fintype D][Fintype E]
  (M:an aj D V)(N:an aj E W):
  Nonempty (M.fP N):=by
 classical
 refine⟨{
  σ:=bX.aC.eA M.aa.σ N.aa.σ M.aB N.aB
  left:= ?_
  right:= ?_
  rb:=pZ _ _ _ _
  d4:=p0 M.aa.σ N.aa.σ M.aB N.aB M.bS N.bS
   M.d4 N.d4 (List.nodup_cons.mp M.iF).1 (List.nodup_cons.mp N.iF).1
  a7:= ?_}⟩
 ·intro d hd
  rw[oX,if_neg hd]
 ·intro d hd hn
  rw[oY _ _ _ _ d hd,if_neg hn]
 ·apply(a1.c6 _).mpr
  exact p3 M.aa.σ M.aa.θ N.aa.σ N.aa.θ M.aB N.aB
   (M.aa.c6.mp M.a7) (N.aa.c6.mp N.a7)
lemma aL.mul{x y:b1 G m}(hx:aL aj x)(hy:aL aj y):
  aL aj (x*y):=by
 refine aL.qa ?_ hx hy
 intro D E V W _ _ M N
 exact M.lJ N
end af.aE
namespace af.aE
open Monoid Equiv
variable{G:Type*}[Group G]{m:ℕ}{D V:Type}{aj:Fin m→dn G m}
section
variable[DecidableEq D]
def eP(σ:Perm D)(o:D):Perm (D⊕Bool):=
 swap (Sum.inl o) (Sum.inr true)*
  (swap (Sum.inl (σ o)) (Sum.inr false)*σ.sumCongr 1)
lemma iL(σ:Perm D)(o d:D)(hd:d≠o):
  eP σ o (Sum.inl d)=if σ d=o then Sum.inr true else Sum.inl (σ d):=by
 have h:σ d≠σ o:=fun e=>hd (σ.injective e)
 simp[eP,swap_apply_def,h]
private lemma sn(σ:Perm D)(o a:D)(l:List D)
  (ha:a≠o)(hn:o∉l)(hc:(a::(l++[o])).IsChain (fun d e=>σ d=e)):
  (Sum.inl a::(l.map Sum.inl++[Sum.inr true,Sum.inl o])).IsChain
    (fun d e=>eP σ o d=e):=by
 induction l generalizing a with
 | nil=>
  have h:σ a=o:=by simpa using hc
  have ht:eP σ o (Sum.inr true)=Sum.inl o:=by simp[eP,swap_apply_def]
  simp[iL σ o a ha,h,ht]
 | cons d l ih=>
  obtain⟨yK,ht⟩:=List.isChain_cons_cons.mp hc
  have hd:d≠o:=fun e=>hn (by simp[e])
  refine List.isChain_cons_cons.mpr ⟨?_,ih d hd (fun h=>hn (by simp[h])) ht⟩
  simp[iL σ o a ha,yK,hd]
def an.cq(M:an aj D V):List (D⊕Bool):=
 Sum.inr false::(M.bS.map Sum.inl++[Sum.inr true])
lemma an.pe(M:an aj D V):
  (Sum.inl M.aB::(M.cq++[Sum.inl M.aB])).IsChain
    (fun d e=>eP M.aa.σ M.aB d=e):=by
 have hn:=(List.nodup_cons.mp M.iF).1
 have h:=M.d4
 unfold cq
 cases he:M.bS with
 | nil=>
  have tW:M.aa.σ M.aB=M.aB:=by simpa[he]using h
  simp[eP,swap_apply_def,tW]
 | cons d l=>
  rw[he]at h hn
  obtain⟨hd,ht⟩:=List.isChain_cons_cons.mp h
  have gU:d≠M.aB:=fun e=>hn (by simp[e])
  have hc:=sn M.aa.σ M.aB d l gU (fun yL=>hn (by simp[yL])) ht
  apply List.isChain_cons_cons.mpr
  refine⟨by simp[eP,swap_apply_def], ?_⟩
  apply List.isChain_cons_cons.mpr
  refine⟨by simp[eP,swap_apply_def,hd,gU], ?_⟩
  simpa using hc
def an.cr(M:an aj D V):(D⊕Bool)→G:=
 Sum.elim M.a8 (fun _=>M.a8 M.aB)
def an.ds (M:an aj D V)(j:Fin m)(n:ℤ):
  a1 G m (D⊕Bool) where
 σ:=eP M.aa.σ M.aB
 θ:=M.aa.θ.sumCongr (swap false true)
 aU:=Sum.elim M.aa.aU (fun _=>j)
 a6:=Sum.elim M.aa.a6 (fun b=>if b then -n else n)
 aR:=fun d=>M.cr (M.aa.θ.sumCongr (swap false true) d)*
  (M.cr (eP M.aa.σ M.aB d))⁻¹
 a2:=by
  rintro(d | d)
  ·exact congrArg Sum.inl (M.aa.a2 d)
  ·simp
 cF:=by
  rintro(d | d)
  ·exact M.aa.cF d
  ·rfl
 cn:=by
  rintro(d | d)
  ·exact M.aa.cn d
  ·cases d<;>simp
def an.oH(M:an aj D V)(j:Fin m)(n:ℤ)
  (hn:n=1∨n=-1)(hp:(M.ds j n).ew):
  an aj (D⊕Bool) V:=by
 let r:=M.ds j n
 have hd (p):M.ao.bQ p≠M.aB:=
  fun e=>M.dg p (List.mem_cons.mpr (Or.inl e))
 have oT (v) (i):r.σ (Sum.inl (M.ao.bQ ⟨v,i⟩))=
   Sum.inl (M.aa.σ (M.ao.bQ ⟨v,i⟩)):=by
  have hs:M.aa.σ (M.ao.bQ ⟨v,i⟩)≠M.aB:=by
   rw[M.ao.next]
   exact hd _
  exact(iL _ _ _ (hd _)).trans (if_neg hs)
 let A:cG aj V r:=
  { cU := M.ao.cU
    bA:=M.ao.bA
    cV:=M.ao.cV
    bQ:=M.ao.bQ.trans ⟨Sum.inl,Sum.inl_injective⟩
    next:=fun v i=>(oT v i).trans (congrArg Sum.inl (M.ao.next v i))
    aU:=M.ao.aU
    a6:=M.ao.a6
    b9:=by
     intro v i
     rw[←M.ao.b9,M.c9]
     change M.cr (Sum.inl _)*
      (M.cr (r.σ (Sum.inl (M.ao.bQ ⟨v,i⟩))))⁻¹=_
     rw[oT]
     rfl}
 refine { aa := r, ao := A, aB := Sum.inl M.aB, bS := M.cq
          iE:=congrArg Sum.inl M.iE,iF:= ?_,d4:=M.pe
          iS:= ?_,dg:= ?_,gs:= ?_,a7:=hp
          a8:=M.cr,c9:=fun _=>rfl}
 ·have hl:(M.bS.map (Sum.inl:D→D⊕Bool)++[Sum.inr true]).Nodup:=by
   apply List.nodup_append.mpr
   refine⟨M.iF.of_cons.map Sum.inl_injective,by simp, ?_⟩
   intro a ha b hb
   obtain⟨d,_,rfl⟩:=List.mem_map.mp ha
   exact fun he=>Sum.inl_ne_inr (he.trans (List.mem_singleton.mp hb))
  have ho:=(List.nodup_cons.mp M.iF).1
  exact List.nodup_cons.mpr ⟨by simp[cq,List.mem_map,ho],
   List.nodup_cons.mpr ⟨by simp[List.mem_map],hl⟩⟩
 ·intro d h
  simp only[cq,List.mem_cons,List.mem_append,List.not_mem_nil,or_false]at h
  rcases h with rfl | h | rfl
  ·exact hn
  ·obtain⟨d,r8,rfl⟩:=List.mem_map.mp h
   exact M.iS d r8
  ·change -n=1∨-n=-1
   omega
 ·intro p h
  change(Sum.inl (M.ao.bQ p):D⊕Bool)∈Sum.inl M.aB::M.cq at h
  exact M.dg p (by simpa[cq,List.mem_map]using h)
 ·rintro(d | d)
  ·obtain⟨p,he⟩ | he | ⟨hs,ht⟩:=M.gs d
   ·exact Or.inl ⟨p,congrArg Sum.inl he⟩
   ·exact Or.inr (Or.inl (by simpa[cq,List.mem_map]using he))
   ·by_cases he:d=M.aB
    ·exact Or.inr (Or.inl (by simp[he]))
    ·refine Or.inr (Or.inr ⟨?_,congrArg Sum.inl ht⟩)
     change eP M.aa.σ M.aB (Sum.inl d)=Sum.inl d
     rw[iL _ _ _ he,hs,if_neg he]
  ·cases d<;>exact Or.inr (Or.inl (by simp[cq]))
lemma an.qb(M:an aj D V)(j:Fin m)(n:ℤ)
  (hn:n=1∨n=-1)(hp:(M.ds j n).ew):
  (M.oH j n hn hp).dW=(Coprod.inr (FreeGroup.of j):b1 G m)^n*
    M.dW*((Coprod.inr (FreeGroup.of j):b1 G m)^n)⁻¹:=by
 rw[cA,cA]
 change Coprod.inl (M.a8 M.aB)*
  (M.ds j n).bJ M.cr M.cq*
  (Coprod.inl (M.a8 M.aB))⁻¹=_
 simp only[a1.bJ,cq,List.map_cons,List.map_append,
  List.map_map,List.map_nil,List.prod_append,List.prod_cons,List.prod_nil,
  ds,cr,Perm.sumCongr_apply,Sum.map_inr,
  swap_apply_left,swap_apply_right,Sum.elim_inr,Bool.false_eq_true,ite_false,ite_true,
  zpow_neg,mul_one,mul_assoc,mul_inv_cancel_left,mul_inv_cancel]
 rfl
end
def n6(aj:Fin m→dn G m):Prop:=
 ∀(D V:Type) [Fintype D] [Fintype V] [DecidableEq D]
  (M:an aj D V) (j:Fin m) (n:ℤ),(M.ds j n).ew
lemma aL.pg{x:b1 G m}(h:aL aj x)(xm:n6 aj)
  (j:Fin m)(n:ℤ)(hn:n=1∨n=-1):
  aL aj ((Coprod.inr (FreeGroup.of j):b1 G m)^n*x*
   ((Coprod.inr (FreeGroup.of j):b1 G m)^n)⁻¹):=by
 classical
 obtain⟨D,V,fD,fV,M,_,rfl⟩:=h
 have hp:=xm D V M j n
 exact⟨D⊕Bool,V,inferInstance,fV,M.oH j n hn hp,List.cons_ne_nil _ _,
  M.qb j n hn hp⟩
end af.aE
namespace af.aE
open Monoid
variable{G:Type*}[Group G]{m:ℕ}{aj:Fin m→dn G m}
lemma n7(aj:Fin m→dn G m):n6 aj:=by
 intro D V _ _ _ M j n
 apply((M.ds j n).c6).mpr
 exact bX.aC.oZ _ _ _ M.iE (M.aa.c6.mp M.a7)
lemma aL.bD{x:b1 G m}(h:aL aj x)(j:Fin m):
  aL aj (Coprod.inr (FreeGroup.of j)*x*(Coprod.inr (FreeGroup.of j))⁻¹):=by
 simpa only[zpow_one]using h.pg (n7 aj) j 1 (Or.inl rfl)
lemma aL.cb{x:b1 G m}(h:aL aj x)(j:Fin m):
  aL aj ((Coprod.inr (FreeGroup.of j))⁻¹*x*Coprod.inr (FreeGroup.of j)):=by
 simpa only[zpow_neg,zpow_one,inv_inv]using
  h.pg (n7 aj) j (-1) (Or.inr rfl)
end af.aE
namespace af.aE
open Equiv Equiv.Perm bX.aC
variable{G:Type*}[Group G]{m:ℕ}{D:Type}{aj:Fin m→dn G m}
private lemma rO(ek bI:List D)(x y:D)(hn:(ek++x::y::bI).Nodup):
  x≠y∧(ek++bI).Nodup∧∀z∈ek++bI,z≠x∧z≠y:=by
 obtain⟨hp,hq,u2⟩:=List.nodup_append.mp hn
 obtain⟨hx,hy,tk⟩:=by simpa only[List.nodup_cons]using hq
 have bY:x≠y:=fun h=>hx (by simp[h])
 refine⟨bY,List.nodup_append.mpr ⟨hp,tk,fun a ha b hb=>u2 a ha b (by simp[hb])⟩,?_⟩
 intro z hz
 rcases List.mem_append.mp hz with hh | hh
 ·exact⟨u2 z hh x (by simp),u2 z hh y (by simp)⟩
 ·exact⟨fun h=>hx (by simp[←h,hh]),fun h=>hy (h▸hh)⟩
private lemma ss[DecidableEq D](σ:Perm D)(o:D)(ek bI:List D)(x y:D)
  (hc:Circle σ o (ek++x::y::bI))(bY:x≠y)
  (oG:∀z∈o::(ek++bI),z≠x∧z≠y):
  Circle (cL (cL σ x) y) o (ek++bI):=by
 let L:=o::ek
 have gU:L≠[]:=List.cons_ne_nil _ _
 let d:=L.getLast gU
 let pr:=L.dropLast
 have he:pr++[d]=o::ek:=List.dropLast_concat_getLast gU
 have vT (q:List D):pr++d::q=o::(ek++q):=by
  calc
   _=(pr++[d])++q:=by simp only[List.append_assoc,List.cons_append,List.nil_append]
   _=_:=by rw[he];rfl
 have nJ:(pr++d::x::y::(bI++[o])).IsChain (fun a b=>σ a=b):=by
  change(o::((ek++x::y::bI)++[o])).IsChain _ at hc
  simpa only[vT,List.append_assoc,List.cons_append,List.nil_append]using hc
 have hh:=sR σ pr (bI++[o]) nJ bY (by
  intro z hz
  apply oG z
  have hh:z∈(pr++[d])++bI++[o]:=by simpa using hz
  rw[he]at hh
  simp only[List.mem_append,List.mem_cons,List.not_mem_nil,or_false]at hh⊢
  tauto)
 change(o::((ek++bI)++[o])).IsChain _
 simpa only[vT,List.append_assoc,List.cons_append,List.nil_append]using hh
lemma rP(h:gV aj):k5 aj:=by
 intro D V _ _ _ M ek bI x y hl lZ hc wj o2
 have hn:=M.iF
 have sJ:=M.d4
 rw[hl]at hn sJ
 obtain⟨bY,xh,oG⟩:=rO (M.aB::ek) bI x y (by simpa using hn)
 change∀z∈M.aB::(ek++bI),z≠x∧z≠y at oG
 have ho:=oG M.aB (by simp)
 have u3:x∈M.bS:=by simp[hl]
 have vU:y∈M.bS:=by simp[hl]
 have gA:=pX M.aa.σ M.aB M.bS M.d4
 have xo:=(gA x).mpr (List.mem_cons_of_mem _ u3)
 have pR:M.aa.σ y≠x:=by
  intro hh
  exact(pY M.aa.σ lZ hh xo.symm).elim ho.1 ho.2
 have qC (d:D) (hd:d∈M.bS):M.aa.θ d≠d:=by
  intro hh
  have ht:=M.aa.cn d
  rw[hh]at ht
  rcases M.iS d hd with h | h<;>omega
 have hx:=qC x u3
 have hy:=qC y vU
 have rD (a):¬M.aa.σ.SameCycle (M.ao.bQ a) x:=by
  intro hh
  exact M.dg a ((gA _).mp (xo.trans hh.symm))
 obtain⟨v,hv,xp⟩:=M.qR h bY lZ pR hx hy hc o2 wj rD
  (fun d hd=>((gA d).mpr hd).symm.trans xo)
 let gl:=cL (cL M.aa.σ x) y
 let jN:=aS M.aa.θ x y
 let t':=gH M.aa.a6 x y
 let r:a1 G m D:={
  σ:=gl,θ:=jN,aU:=M.aa.aU,a6:=t',aR:=b9 gl jN v
  a2:=je M.aa.θ M.aa.a2 bY hx hy
  cF:=kV M.aa.θ M.aa.a2 M.aa.aU
   M.aa.cF bY hx hy hc
  cn:=l1 M.aa.θ M.aa.a2 M.aa.a6
   M.aa.cn bY hx hy o2}
 have yM:b9 M.aa.σ M.aa.θ v x=1:=(hv x).symm.trans wj
 have iM (d:D) (gG:d≠x) (ir:d≠y):
   r.aR d=if M.aa.σ d=x then M.aa.aR d*M.aa.aR y
    else M.aa.aR d:=by
  simp only[hv]
  exact sa M.aa.σ M.aa.θ M.aa.a2 v bY lZ hx hy yM xp gG ir
 have gU (a):M.ao.bQ a≠x∧M.ao.bQ a≠y:=
  ⟨fun he=>M.dg a (by rw[he];simp[u3]),
   fun he=>M.dg a (by rw[he];simp[vU])⟩
 have vV (a):M.aa.σ (M.ao.bQ a)≠x:=by
  intro he
  apply rD a
  rw[←he]
  exact SameCycle.rfl.apply_right
 have tC (a):r.σ (M.ao.bQ a)=M.aa.σ (M.ao.bQ a):=
  (cd M.aa.σ bY lZ (gU a).1 (gU a).2).trans (if_neg (vV a))
 let b:cG aj V r:={
  cU:=M.ao.cU,bA:=M.ao.bA,cV:=M.ao.cV
  bQ:=M.ao.bQ
  next:=fun w i=>(tC ⟨w,i⟩).trans (M.ao.next w i)
  aU:=M.ao.aU
  a6:=fun w i=>(d0 M.aa.a6 (gU ⟨w,i⟩).1 (gU ⟨w,i⟩).2).trans
   (M.ao.a6 w i)
  b9:=by
   intro w i
   rw[iM _ (gU _).1 (gU _).2,if_neg (vV _)]
   exact M.ao.b9 w i}
 have sS:=eS M.aa.θ M.aa.a2 bY hx hy
 have xq:gl x=x:=by
  dsimp only[gl]
  rw[cz _ _ _ bY,fX,if_neg bY]
 have xr:gl y=y:=fX _ _
 have jm (d:D) (gG:d≠x) (ir:d≠y) (hf:M.aa.θ d=d):jN d=d:=by
  have vW (z:D) (hz:d≠z):d≠M.aa.θ z:=by
   intro he
   have hh:=congrArg M.aa.θ he
   rw[hf,M.aa.a2]at hh
   exact hz hh
  exact(c5 M.aa.θ M.aa.a2 gG ir
   (vW x gG) (vW y ir)).trans hf
 let N:an aj D V:={
  aa:=r,ao:=b,aB:=M.aB,bS:=ek++bI
  iE:=jm M.aB ho.1 ho.2 M.iE
  iF:=xh
  d4:=ss M.aa.σ M.aB ek bI x y sJ bY oG
  iS:=by
   intro d hd
   have xO:=oG d (List.mem_cons_of_mem _ hd)
   change gH M.aa.a6 x y d=1∨gH M.aa.a6 x y d=-1
   rw[d0 M.aa.a6 xO.1 xO.2]
   exact M.iS d (by rcases List.mem_append.mp hd with h | h<;>simp[hl,h])
  dg:=by
   intro a ha
   change M.ao.bQ a∈M.aB::(ek++bI)at ha
   apply M.dg a
   rw[hl]
   rcases List.mem_cons.mp ha with ha | ha
   ·exact List.mem_cons.mpr (Or.inl ha)
   ·rcases List.mem_append.mp ha with ha | ha<;>simp[ha]
  gs := by
   intro d
   by_cases gG:d=x
   ·subst d;exact Or.inr (Or.inr ⟨xq,sS.1⟩)
   by_cases ir:d=y
   ·subst d;exact Or.inr (Or.inr ⟨xr,sS.2⟩)
   rcases M.gs d with hh | hh | hh
   ·exact Or.inl hh
   ·exact Or.inr (Or.inl (by
        simpa only[hl,List.mem_cons,List.mem_append,gG,ir,false_or]using hh))
   ·refine Or.inr (Or.inr ⟨?_,jm d gG ir hh.2⟩)
    change gl d=d
    dsimp only[gl]
    rw[cd M.aa.σ bY lZ gG ir,hh.1,if_neg gG]
  a7:=r.c6.mpr (oV M.aa.σ M.aa.θ M.aa.a2
   bY lZ pR hx hy (M.aa.c6.mp M.a7))
  a8:=v
  c9:=fun _=>rfl}
 exact⟨N,rfl,rfl,rfl,fun z hz=>
  d0 M.aa.a6 (oG z hz).1 (oG z hz).2,
  fun z hz=>iM z (oG z hz).1 (oG z hz).2⟩
end af.aE
namespace af
open aE
variable{G:Type*}[Group G]{m:ℕ}
lemma aE.qc(aj:Fin m→dn G m):eG aj:=
 dQ.tA {
  pos:=aL.uf aj
  neg:=aL.ug aj
  mul:=aL.mul
  bD:=fun j _ h=>h.bD j
  cb:=fun j _ h=>h.cb j}
lemma iz
  (oQ:∀aj:Fin m→dn G m,
    (∀i j,aQ (aj i).eu j=if i=j then 1 else 0)→ja aj)
  (w:Fin m→b1 G m):jI w:=by
 apply o9 _ w
 intro aj
 exact mb aj (qc aj)
  (fun h=>(rP h).wE) (oQ aj)
end af
namespace af.aE
lemma rg{d q f:ℕ}{s:ℝ}(h:d+4≤2*f+2*q)
  (hu:((d:ℝ)-q)/2+s≤(d:ℝ)/4+((d:ℝ)-f)/2):
  s≤(q:ℝ)-1:=by
 have hr:(d:ℝ)+4≤2*f+2*q:=by exact_mod_cast h
 linarith
namespace au
variable{G:Type*}[Group G]{m:ℕ}{D V:Type}{aj:Fin m→dn G m}(C:au aj D V)[Fintype V]
abbrev aI (i:Fin m):=Fin (ca C.ao.cU C.ao.bA i 1)
variable[Fintype D][Nonempty D]
lemma ph(hc:C.aa.cO)(hp:C.aa.ew)
  (hw:∀i j,aQ (aj i).eu j=if i=j then 1 else 0)
  {f:ℕ}(hf:2*(∑i,ca C.ao.cU C.ao.bA i 1)≤f):
  Fintype.card D+4≤2*f+2*Nat.card (Quotient (bd C.aa.bP)):=by
 have he:=C.p9 hc hp hw
 have hd:=C.jY
 rw[Nat.card_eq_fintype_card (α:=D)]at hd
 omega
end au
end af.aE
namespace af.aE
variable{G:Type*}[Group G]{m:ℕ}{D V:Type}{aj:Fin m→dn G m}
abbrev dn.sW (r:dn G m) (j:Fin m) (s:ℤ):=
 {p:r.gk//r.aU p=j∧r.a6 p=s}
lemma dn.rh(r:dn G m)(j:Fin m):
  aQ r.eu j=
   (Fintype.card (r.sW j 1):ℤ)-Fintype.card (r.sW j (-1)):=by
 have uH (p:r.gk):(if r.aU p=j then r.a6 p else 0)=
   (if r.aU p=j∧r.a6 p=1 then 1 else 0) -
   (if r.aU p=j∧r.a6 p=-1 then 1 else 0):=by
  rcases r.iS p with hp | hp<;>by_cases he:r.aU p=j<;>simp[hp,he]
 rw[r.lW]
 simp only[uH,Finset.sum_sub_distrib,←Finset.sum_filter,Finset.sum_const,
  nsmul_eq_mul,mul_one,sW,Fintype.card_subtype]
namespace jZ
variable(aj:Fin m→dn G m)(K:Fin m→Type)
abbrev cm:=Σ i,K i×(aj i).gk
abbrev e8 (j:Fin m) (s:ℤ):=Σ i,(aj i).sW j s×K i
abbrev wq (j:Fin m):=Σ i,(aj i).sW j (-1)
abbrev ri (j:Fin m) (a:wq aj j):Fin m:=a.1
abbrev gW (j:Fin m):=Σ a:wq aj j,K (ri aj j a)
abbrev fy (j:Fin m):=
 K j⊕ gW aj K j⊕ gW aj K j
def sK(j:Fin m):
  gW aj K j≃e8 aj K j (-1):=
 (Equiv.sigmaAssoc (fun i (_:(aj i).sW j (-1))=>K i)).trans
   (Equiv.sigmaCongrRight fun _=>Equiv.sigmaEquivProd _ _)
variable{aj}(hw:∀i j,aQ (aj i).eu j=if i=j then 1 else 0)
include hw in
lemma sX(i j:Fin m):
  Fintype.card ((aj i).sW j 1)=
   Fintype.card {_u:Unit//i=j}+Fintype.card ((aj i).sW j (-1)):=by
 have h:=(aj i).rh j
 rw[hw]at h
 by_cases e:i=j
 ·simp[e]at h⊢
  omega
 ·simp[e]at h⊢
  omega
def f4(i j:Fin m):
  ({_u:Unit//i=j}⊕(aj i).sW j (-1))≃(aj i).sW j 1:=
 Fintype.equivOfCardEq ((Fintype.card_sum).trans (sX hw i j).symm)
def diagonal(j:Fin m):
  K j≃(Σ i,{_u:Unit//i=j}×K i) where
 toFun k:=⟨j,⟨(),rfl⟩,k⟩
 invFun x:=x.2.1.property▸x.2.2
 left_inv _:=rfl
 right_inv:=by rintro⟨i,⟨⟨⟩,rfl⟩,k⟩;rfl
def tD (j : Fin m) :
  (K j⊕e8 aj K j (-1))≃e8 aj K j 1:=
 ((diagonal K j).sumCongr (Equiv.refl _)).trans
   ((Equiv.sigmaSumDistrib _ _).symm.trans
     (Equiv.sigmaCongrRight fun i=>
        (Equiv.sumProdDistrib _ _ _).symm.trans
          ((f4 hw i j).prodCongr (Equiv.refl (K i)))))
def rj{j:Fin m}{s:ℤ}(x:e8 aj K j s):cm aj K:=
 ⟨x.1,x.2.2,x.2.1.val⟩
def vX(r:Fin m→dn G m):
  (Σ j,e8 r K j 1⊕e8 r K j (-1))≃cm r K where
 toFun x:=Sum.elim (rj K) (rj K) x.2
 invFun x:=⟨(r x.1).aU x.2.2,if h:(r x.1).a6 x.2.2=1 then
  .inl ⟨x.1,⟨x.2.2,rfl,h⟩,x.2.1⟩else
  .inr ⟨x.1,⟨x.2.2,rfl,((r x.1).iS _).resolve_left h⟩,x.2.1⟩⟩
 left_inv:=by
  rintro⟨j,⟨i,⟨p,hc,hs⟩,k⟩ | ⟨i,⟨p,hc,hs⟩,k⟩⟩
  ·subst j
   simp[rj,hs]
  ·subst j
   simp[rj,hs]
 right_inv:=by
  rintro⟨i,k,p⟩
  dsimp
  split<;>rfl
def eQ:(Σ j,fy aj K j)≃cm aj K:=
 (Equiv.sigmaCongrRight fun j=>
   ((Equiv.refl (K j)).sumCongr ((sK aj K j).sumCongr (sK aj K j))).trans
     ((Equiv.sumAssoc _ _ _).symm.trans
       ((tD K hw j).sumCongr (Equiv.refl _)))).trans (vX K aj)
lemma qd(j:Fin m)(k:K j):
  eQ K hw ⟨j, .inl k⟩=⟨j,k,(f4 hw j j (.inl ⟨(),rfl⟩)).val⟩:=rfl
lemma qe(j i:Fin m)(p:(aj i).sW j (-1))(k:K i):
  eQ K hw ⟨j, .inr (.inl ⟨⟨i,p⟩,k⟩)⟩=
   ⟨i,k,(f4 hw i j (.inr p)).val⟩:=rfl
lemma pj(j i:Fin m)(p:(aj i).sW j (-1))(k:K i):
  eQ K hw ⟨j, .inr (.inr ⟨⟨i,p⟩,k⟩)⟩=⟨i,k,p.val⟩:=rfl
lemma l3(j:Fin m)(x:fy aj K j):
  let a:=eQ K hw ⟨j,x⟩
  (aj a.1).aU a.2.2=j:=by
 rcases x with k | ⟨⟨i,p⟩,k⟩ | ⟨⟨i,p⟩,k⟩
 ·exact(f4 hw j j (.inl ⟨(),rfl⟩)).property.1
 ·exact(f4 hw i j (.inr p)).property.1
 ·exact p.property.1
def fU{K:Fin m→Type}(a:cm aj K):Prop:=
 (aj a.1).a6 a.2.2=1
instance{K:Fin m→Type}(a:cm aj K):Decidable (fU a):=
 inferInstanceAs (Decidable ((aj a.1).a6 a.2.2=1))
def su(r:Fin m→dn G m):
  (cm r K⊕cm r K)≃(cm r K⊕cm r K):=
 let f:(cm r K⊕cm r K)→(cm r K⊕cm r K):=
  Sum.elim (fun a=>if fU a then .inl a else .inr a)
   (fun a=>if fU a then .inr a else .inl a)
 have h:Function.Involutive f:=by
  rintro(a|a)<;>by_cases he:fU a<;>simp[f,he]
 ⟨f,f,h,h⟩
def k6:(Σ j,fy aj K j⊕fy aj K j)≃
  (cm aj K⊕cm aj K):=
 (Equiv.sigmaSumDistrib _ _).trans
   (((eQ K hw).sumCongr (eQ K hw)).trans (su K aj))
lemma pk(j:Fin m)(x:fy aj K j):
  let a:=eQ K hw ⟨j,x⟩
  k6 K hw ⟨j,.inl x⟩=if fU a then .inl a else .inr a:=rfl
lemma pl(j:Fin m)(x:fy aj K j):
  let a:=eQ K hw ⟨j,x⟩
  k6 K hw ⟨j,.inr x⟩=if fU a then .inr a else .inl a:=rfl
end jZ
namespace au
variable(C:au aj D V)[Fintype D][Fintype V](hw:∀i j,aQ (aj i).eu j=if i=j then 1 else 0)
abbrev jc (i:Fin m) (s:ℤ):=
 {v:V//C.ao.cU v=i∧C.ao.bA v=s}
def tE(i:Fin m):C.aI i≃C.jc i 1:=
 (Fintype.equivFinOfCardEq (α:=C.jc i 1) (n:=ca C.ao.cU C.ao.bA i 1)
   (Fintype.card_subtype _)).symm
def rQ(i:Fin m):C.aI i≃C.jc i (-1):=
 (Fintype.equivFinOfCardEq (α:=C.jc i (-1)) (n:=ca C.ao.cU C.ao.bA i 1)
   ((Fintype.card_subtype _).trans (C.sE hw i).symm)).symm
def lA:(Σ i,C.aI i⊕C.aI i)≃V:=by
 let f:(Σ i,C.aI i⊕C.aI i)→V:=fun x=>
  Sum.elim (fun k=>(C.tE x.1 k).val) (fun k=>(C.rQ hw x.1 k).val) x.2
 apply Equiv.ofBijective f
 apply(Fintype.bijective_iff_surjective_and_card f).mpr
 constructor
 ·intro v
  rcases C.ao.cV v with hv | hv
  ·let u:C.jc (C.ao.cU v) 1:=⟨v,rfl,hv⟩
   exact⟨⟨_, .inl ((C.tE _).symm u)⟩,
    congrArg Subtype.val ((C.tE _).apply_symm_apply u)⟩
  ·let u:C.jc (C.ao.cU v) (-1):=⟨v,rfl,hv⟩
   exact⟨⟨_, .inr ((C.rQ hw _).symm u)⟩,
    congrArg Subtype.val ((C.rQ hw _).apply_symm_apply u)⟩
 ·have h:=C.gy hw
  rw[Nat.card_eq_fintype_card]at h
  simp only[Fintype.card_sigma,Fintype.card_sum,Finset.sum_add_distrib,
   aI,Fintype.card_fin,h,two_mul]
lemma i2(i:Fin m)(k:C.aI i⊕C.aI i):
  C.ao.cU (C.lA hw ⟨i,k⟩)=i:=by
 cases k with
 | inl k=>exact(C.tE i k).property.1
 | inr k=>exact(C.rQ hw i k).property.1
lemma qf(i:Fin m)(k:C.aI i):
  C.ao.bA (C.lA hw ⟨i,.inl k⟩)=1:=
 (C.tE i k).property.2
lemma qg(i:Fin m)(k:C.aI i):
  C.ao.bA (C.lA hw ⟨i,.inr k⟩)=-1:=
 (C.rQ hw i k).property.2
open jZ
def uA{i:Fin m}{v:V}(h:C.ao.cU v=i):
  (aj i).gk≃(aj (C.ao.cU v)).gk:=
 finCongr (congrArg (fun j=>(aj j).n+1) h.symm)
def aF:(cm aj C.aI⊕cm aj C.aI)≃D:=
 let e:(cm aj C.aI⊕cm aj C.aI)≃
   (Σ i,(C.aI i⊕C.aI i)×(aj i).gk):=
  (Equiv.sigmaSumDistrib _ _).symm.trans
    (Equiv.sigmaCongrRight fun _=>(Equiv.sumProdDistrib _ _ _).symm)
 let f:(Σ i,(C.aI i⊕C.aI i)×(aj i).gk)≃
   (Σ x:(Σ i,C.aI i⊕C.aI i),(aj x.1).gk):=
  (Equiv.sigmaCongrRight fun _=>(Equiv.sigmaEquivProd _ _).symm).trans
    (Equiv.sigmaAssoc (fun i (_:C.aI i⊕C.aI i)=>(aj i).gk)).symm
 let g:(Σ x:(Σ i,C.aI i⊕C.aI i),(aj x.1).gk)≃
   (Σ v,(aj (C.ao.cU v)).gk):=
  Equiv.sigmaCongr (C.lA hw) (fun x=>C.uA (C.i2 hw x.1 x.2))
 ((e.trans f).trans g).trans (Equiv.ofBijective C.ao.bQ ⟨C.ao.bQ.injective,C.gs⟩)
omit [Fintype D] [Fintype V]in
private lemma pn{i:Fin m}{v:V}(h:C.ao.cU v=i)
  {s:ℤ}(hs:C.ao.bA v=s)(p:(aj i).gk):
  let d:=fun j=>C.ao.bQ ⟨v,C.uA h j⟩
  C.aa.aU (d p)=(aj i).aU p∧
  C.aa.a6 (d p)=s*(aj i).a6 p∧
  C.aa.aR (d p)=(if s=1 then(aj i).aR p else
   ((aj i).aR ((aj i).iq p))⁻¹)∧
  C.aa.σ (d p)=d (if s=1 then(aj i).next p else(aj i).iq p):=by
 subst i s
 exact⟨C.ao.aU v p,C.ao.a6 v p,C.ao.b9 v p,C.ao.next v p⟩
lemma dk(i:Fin m)(k:C.aI i)(p:(aj i).gk):
  let d:=fun j=>C.aF hw (.inl ⟨i,k,j⟩)
  C.aa.aU (d p)=(aj i).aU p∧
  C.aa.a6 (d p)=(aj i).a6 p∧
  C.aa.aR (d p)=(aj i).aR p∧
  C.aa.σ (d p)=d ((aj i).next p):=by
 have h:=C.pn (C.i2 hw i (.inl k)) (C.qf hw i k) p
 simp only[one_mul,↓reduceIte]at h
 exact h
lemma dm(i:Fin m)(k:C.aI i)(p:(aj i).gk):
  let d:=fun j=>C.aF hw (.inr ⟨i,k,j⟩)
  C.aa.aU (d p)=(aj i).aU p∧
  C.aa.a6 (d p)=-(aj i).a6 p∧
  C.aa.aR (d p)=((aj i).aR ((aj i).iq p))⁻¹∧
  C.aa.σ (d p)=d ((aj i).iq p):=by
 have h:=C.pn (C.i2 hw i (.inr k)) (C.qg hw i k) p
 simp only[neg_one_mul,show(-1:ℤ)≠1 by decide,↓reduceIte]at h
 exact h
def aT:(Σ j,fy aj C.aI j⊕fy aj C.aI j)≃D:=
 (k6 C.aI hw).trans (C.aF hw)
lemma j0(j:Fin m)(x:fy aj C.aI j):
  let d:=C.aT hw ⟨j,.inl x⟩
  C.aa.aU d=j∧C.aa.a6 d=1:=by
 let a:=eQ C.aI hw ⟨j,x⟩
 have h:(aj a.1).aU a.2.2=j:=l3 C.aI hw j x
 change C.aa.aU (C.aF hw (k6 C.aI hw ⟨j,.inl x⟩))=j∧
  C.aa.a6 (C.aF hw (k6 C.aI hw ⟨j,.inl x⟩))=1
 rw[pk]
 split
 ·rename_i ha
  have hp:=C.dk hw a.1 a.2.1 a.2.2
  exact⟨hp.1.trans h,hp.2.1.trans ha⟩
 ·rename_i ha
  have hn:=C.dm hw a.1 a.2.1 a.2.2
  exact⟨hn.1.trans h,hn.2.1.trans (by rw[((aj a.1).iS _).resolve_left ha,neg_neg])⟩
lemma po(j:Fin m)(x:fy aj C.aI j):
  let d:=C.aT hw ⟨j,.inr x⟩
  C.aa.aU d=j∧C.aa.a6 d=-1:=by
 let a:=eQ C.aI hw ⟨j,x⟩
 have h:(aj a.1).aU a.2.2=j:=l3 C.aI hw j x
 change C.aa.aU (C.aF hw (k6 C.aI hw ⟨j,.inr x⟩))=j∧
  C.aa.a6 (C.aF hw (k6 C.aI hw ⟨j,.inr x⟩))=-1
 rw[pl]
 split
 ·rename_i ha
  have hn:=C.dm hw a.1 a.2.1 a.2.2
  exact⟨hn.1.trans h,hn.2.1.trans (congrArg Neg.neg ha)⟩
 ·rename_i ha
  have hp:=C.dk hw a.1 a.2.1 a.2.2
  exact⟨hp.1.trans h,hp.2.1.trans (((aj a.1).iS _).resolve_left ha)⟩
lemma gL(j:Fin m)(x:fy aj C.aI j):
  ∃y:fy aj C.aI j,C.aa.θ (C.aT hw ⟨j,.inl x⟩)=
   C.aT hw ⟨j,.inr y⟩:=by
 obtain⟨⟨k,y|y⟩,e⟩:=(C.aT hw).surjective
  (C.aa.θ (C.aT hw ⟨j,.inl x⟩))
 ·have hs:=congrArg C.aa.a6 e
  rw[C.aa.cn,(C.j0 hw k y).2,(C.j0 hw j x).2]at hs
  omega
 ·have hc:=congrArg C.aa.aU e
  rw[C.aa.cF,(C.po hw k y).1,(C.j0 hw j x).1]at hc
  subst k
  exact⟨y,e.symm⟩
def sL(j:Fin m):Equiv.Perm (fy aj C.aI j):=by
 let f:=fun x=>(C.gL hw j x).choose
 apply Equiv.ofBijective f
 refine(Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,rfl⟩
 intro x y he
 have h:=(C.gL hw j x).choose_spec
 change C.aa.θ _=C.aT hw ⟨j,.inr (f x)⟩at h
 rw[he,←(C.gL hw j y).choose_spec]at h
 have hx:=(C.aT hw).injective (C.aa.θ.injective h)
 exact Sum.inl.inj (eq_of_heq (Sigma.mk.inj hx).2)
lemma nM(j:Fin m)(x:fy aj C.aI j):
  C.aa.θ (C.aT hw ⟨j,.inl x⟩)=
   C.aT hw ⟨j,.inr (C.sL hw j x)⟩:=
 (C.gL hw j x).choose_spec
lemma sY(j:Fin m)(x:fy aj C.aI j):
  C.aa.θ (C.aT hw ⟨j,.inr x⟩)=
   C.aT hw ⟨j,.inl ((C.sL hw j).symm x)⟩:=by
 have h:=C.nM hw j ((C.sL hw j).symm x)
 rw[Equiv.apply_symm_apply]at h
 rw[←h,C.aa.a2]
end au
end af.aE
namespace bX
namespace ak
open Matrix
open scoped Classical
variable{D:Type*}[Fintype D]
def bw(θ:Equiv.Perm D)(u:D→ℂ):Matrix D D ℂ:=
 fun i j↦if i=θ j then u j else 0
@[simp] lemma nd (θ τ : Equiv.Perm D) (u v : D → ℂ) :
  bw θ u*bw τ v=bw (θ*τ) (fun j↦u (τ j)*v j):=by
 ext i j
 simp only[Matrix.mul_apply,bw]
 rw[Finset.sum_eq_single (τ j)]
 ·simp only
  change(if i=θ (τ j)then u (τ j)else 0)*v j=
   if i=θ (τ j)then u (τ j)*v j else 0
  split_ifs<;>simp
 ·intro k _ hk
  simp[hk]
 ·simp
omit [Fintype D]in
@[simp] lemma nf[DecidableEq D]:bw (Equiv.refl D) (fun _↦1)=1:=by
 ext i j
 by_cases h:i=j<;>simp[bw,Matrix.one_apply,h]
omit [Fintype D]in
lemma l4(θ:Equiv.Perm D)(u:D→ℂ):
  star (bw θ u)=bw θ⁻¹ (fun j↦star (u (θ⁻¹ j))):=by
 ext i j
 simp only[Matrix.star_apply,bw]
 by_cases h:j=θ i
 ·subst j
  simp
 ·have h':i≠θ⁻¹ j:=by
   intro he
   apply h
   simp[he]
  change i≠θ.symm j at h'
  simp[h,h']
lemma jo[DecidableEq D](θ:Equiv.Perm D)(u:D→ℂ)
  (hu:∀d,u d∈unitary ℂ):bw θ u∈unitary (Matrix D D ℂ):=by
 rw[Unitary.mem_iff,l4,nd,nd]
 constructor
 ·simp only[inv_mul_cancel]
  change bw (Equiv.refl D) (fun j↦star (u (θ.symm (θ j)))*u j)=1
  simpa only[Equiv.symm_apply_apply,funext (fun j↦(hu j).1)]using nf (D:=D)
 ·simp only[mul_inv_cancel]
  change bw (Equiv.refl D) (fun j↦u (θ.symm j)*star (u (θ.symm j)))=1
  simpa only[funext (fun j↦(hu (θ.symm j)).2)]using nf (D:=D)
omit [Fintype D]in
lemma f5(θ:Equiv.Perm D)(cY:∀d,θ (θ d)=d)
  (u:D→ℂ)(hu:∀d,u (θ d)=star (u d)):
  star (bw θ u)=bw θ u:=by
 have hi:θ⁻¹=θ:=by ext d;exact(θ.injective (by simp[cY]))
 rw[l4,hi]
 congr 1
 ext d
 simp[hu]
end ak
end bX
namespace af.aE
open bX.ak Matrix jZ
variable{G:Type*}[Group G]{m:ℕ}{D V:Type}{aj:Fin m→dn G m}
lemma au.rR(C:au aj D V)
  [Fintype D][Fintype V][DecidableEq D]
  (hw:∀i j,aQ (aj i).eu j=if i=j then 1 else 0)
  (u:D→ℂ)(hu:∀d,u d∈unitary ℂ)
  (hs:∀d,u (C.aa.θ d)=star (u d)):
  ∃Y:∀j,unitary (Matrix (fy aj C.aI j) (fy aj C.aI j) ℂ),
   bw C.aa.θ u=Matrix.reindex (C.aT hw) (C.aT hw)
    (blockDiagonal' (fun j=>fromBlocks 0 (star (Y j).val) (Y j).val 0)):=by
 let Y:=fun j=>(⟨bw (C.sL hw j) (fun y=>u (C.aT hw ⟨j,.inl y⟩)),
   jo _ _ (fun _=>hu _)⟩:
  unitary (Matrix (fy aj C.aI j) (fy aj C.aI j) ℂ))
 have gB (j:Fin m) (x y:fy aj C.aI j):
   bw C.aa.θ u (C.aT hw ⟨j,.inr x⟩) (C.aT hw ⟨j,.inl y⟩)=
    (Y j).val x y:=by
  simp[Y,bw,C.nM]
 have aU (j:Fin m) (x:fy aj C.aI j⊕fy aj C.aI j):
   C.aa.aU (C.aT hw ⟨j,x⟩)=j:=by
  cases x with
  | inl x=>exact(C.j0 hw j x).1
  | inr x=>exact(C.po hw j x).1
 refine⟨Y,Matrix.ext fun d e=> ?_⟩
 obtain⟨⟨j,x⟩,rfl⟩:=(C.aT hw).surjective d
 obtain⟨⟨k,y⟩,rfl⟩:=(C.aT hw).surjective e
 simp only[Matrix.reindex_apply,submatrix_apply,Equiv.symm_apply_apply]
 by_cases h:j=k
 ·subst k
  rw[blockDiagonal'_apply_eq]
  rcases x with x | x<;>rcases y with y | y
  ·simp[bw,C.nM]
  ·rw[←f5 _ C.aa.a2 _ hs,Matrix.star_apply,gB]
   rfl
  ·exact gB j x y
  ·simp[bw,C.sY]
 ·have hn:C.aT hw ⟨j,x⟩≠C.aa.θ (C.aT hw ⟨k,y⟩):=by
   intro he
   exact h (by simpa only[C.aa.cF,aU]using congrArg C.aa.aU he)
  rw[blockDiagonal'_apply_ne _ _ _ h]
  simp[bw,hn]
end af.aE
namespace bX
namespace ng
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology
open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff
open ContinuousAlternatingMap
open scoped ContDiff
open MeasureTheory NormedSpace
open scoped ContDiff
open Module Set ContinuousAlternatingMap
open Matrix Module
open scoped ContDiff Matrix.Norms.L2Operator
open scoped ComplexOrder
open scoped ContDiff
open NormedSpace Complex
open scoped ContDiff Matrix.Norms.L2Operator
open MeasureTheory Set Filter
open scoped Topology ContDiff
open Matrix
section
open scoped Classical
variable{D Z:Type*}[Fintype D][Fintype Z]
def eL(θ:Equiv.Perm D):Submodule ℝ (D→ℝ) where
 carrier:={γ | ∀d,γ (θ d)=-γ d}
 zero_mem':=by simp
 add_mem':=by
  intro x y hx hy d
  change x (θ d)+y (θ d)=-(x d+y d)
  rw[hx d,hy d,neg_add]
 smul_mem':=by
  intro r x hx d
  change r•x (θ d)=-(r•x d)
  rw[hx d,smul_neg]
def eV(b:D→Z):(D→ℝ)→ₗ[ℝ] (Z→ℝ) where
 toFun γ z:=∑d,if b d=z then γ d else 0
 map_add' γ δ:=by
  ext z
  simp only[Pi.add_apply,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  split_ifs<;>simp
 map_smul' r γ:=by
  ext z
  simp only[Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro d _
  split_ifs<;>simp
omit [Fintype Z]in
lemma iN(b:D→Z)(d:D)(c:ℝ):
  eV b (Pi.single d c)=Pi.single (b d) c:=by
 ext z
 simp only[eV,LinearMap.coe_mk,AddHom.coe_mk]
 rw[Finset.sum_eq_single d]
 ·simp[Pi.single_apply,eq_comm]
 ·intro e _ he
  simp[he]
 ·simp
def nh(θ:Equiv.Perm D)(d:D):D→ℝ:=
 Pi.single d 1-Pi.single (θ d) 1
omit [Fintype D]in
lemma rk(θ:Equiv.Perm D)(cY:∀d,θ (θ d)=d)(d:D):
  nh θ d∈eL θ:=by
 intro e
 change(Pi.single d 1:D→ℝ) (θ e)-(Pi.single (θ d) 1:D→ℝ) (θ e)=
  -((Pi.single d 1:D→ℝ) e-(Pi.single (θ d) 1:D→ℝ) e)
 have he:θ e=d↔e=θ d:=by
  constructor
  ·intro h
   simpa only[cY]using congrArg θ h
  ·intro h
   rw[h,cY]
 simp only[Pi.single_apply,he,Equiv.apply_eq_iff_eq,eq_comm]
 ring
omit [Fintype Z]in
lemma lK(b:D→Z)(θ:Equiv.Perm D)(d:D):
  eV b (nh θ d)=Pi.single (b d) 1-Pi.single (b (θ d)) 1:=by
 rw[nh,map_sub,iN,iN]
def wt(b:D→Z)(θ:Equiv.Perm D)(x y:Z):Prop:=
 ∃d,b d=x∧b (θ d)=y
omit [Fintype Z]in
lemma k7(b:D→Z)(θ:Equiv.Perm D)
  (cY:∀d,θ (θ d)=d){x y:Z}
  (bY:Relation.ReflTransGen (wt b θ) x y):
  Pi.single x 1-Pi.single y 1∈
   LinearMap.range ((eV b).comp (eL θ).subtype):=by
 induction bY with
 | refl=>simp
 | @tail y z bY wR ih=>
  obtain⟨d,rfl,rfl⟩:=wR
  have hd:Pi.single (b d) 1-Pi.single (b (θ d)) 1∈
    LinearMap.range ((eV b).comp (eL θ).subtype):=by
   refine⟨⟨nh θ d,rk θ cY d⟩, ?_⟩
   exact lK b θ d
  convert(LinearMap.range ((eV b).comp (eL θ).subtype)).add_mem ih hd using 1
  ext z
  simp only[Pi.sub_apply,Pi.add_apply]
  ring
lemma rS(b:D→Z)(θ:Equiv.Perm D)(cY:∀d,θ (θ d)=d)
  (tF:∀x y,Relation.ReflTransGen (wt b θ) x y)
  (fp:Z)(η:Z→ℝ)(uh:∑z,η z=0):
  ∃γ:D→ℝ,(∀d,γ (θ d)=-γ d)∧
   ∀z,(∑d,if b d=z then γ d else 0)=η z:=by
 let R:=LinearMap.range ((eV b).comp (eL θ).subtype)
 have he:η=∑z,η z•(Pi.single z 1-Pi.single fp 1):=by
  ext y
  simp only[Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
   mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,uh,zero_mul,sub_zero]
  simp[Pi.single_apply]
 have hm:η∈R:=by
  rw[he]
  apply Submodule.sum_mem
  intro z _
  exact R.smul_mem _ (k7 b θ cY (tF z fp))
 obtain⟨γ,s9⟩:=hm
 refine⟨γ,γ.property,?_⟩
 intro z
 exact congrFun s9 z
end
variable{D Z:Type*}
lemma pq(b:D→Z)(hb:Function.Surjective b)
  (σ θ:Equiv.Perm D)(cY:∀d,θ (θ d)=d)
  (u4:∀d,b (σ (θ d))=b d)
  (tF:∀d e,Relation.ReflTransGen (fun d e=>e=σ d∨e=θ d) d e):
  ∀x y,Relation.ReflTransGen (wt b θ) x y:=by
 intro x y
 obtain⟨d,rfl⟩:=hb x
 obtain⟨e,rfl⟩:=hb y
 have tC:∀a,b (σ a)=b (θ a):=by
  intro a
  simpa only[cY]using u4 (θ a)
 induction tF d e with
 | refl=>exact .refl
 | @tail a c h ha ih=>
  apply Relation.ReflTransGen.tail ih
  rcases ha with rfl | rfl
  ·exact⟨a,rfl,(tC a).symm⟩
  ·exact⟨a,rfl,rfl⟩
end ng
end bX
namespace af.aE.au
open bX.ng
open scoped Classical
variable{G:Type*}[Group G]{m:ℕ}{D V:Type}{aj:Fin m→dn G m}(C:au aj D V)
abbrev cB:=Quotient (bd C.aa.bP)
abbrev db (d:D):C.cB:=Quotient.mk _ d
lemma n8(d:D):C.db (C.aa.σ (C.aa.θ d))=C.db d:=
 (Quotient.sound (s:=bd C.aa.bP) (Relation.EqvGen.rel d _ rfl)).symm
variable[Fintype D]
lemma qh(hc:C.aa.cO):
  ∀x y,Relation.ReflTransGen (wt C.db C.aa.θ) x y:=by
 apply pq C.db (fun z=>⟨z.out,z.out_eq⟩)
  C.aa.σ C.aa.θ C.aa.a2 C.n8
 intro d e
 apply bX.aC.jO
 rw[C.aa.l0.mp hc]
 trivial
lemma ov(hc:C.aa.cO)(fp:C.cB)
  (η:C.cB→ℝ)(uh:∑z,η z=0):
  ∃γ:D→ℝ,(∀d,γ (C.aa.θ d)=-γ d)∧
   ∀z,(∑d,if C.db d=z then γ d else 0)=η z:=by
 obtain⟨γ,s9,hd⟩:=
  rS C.db C.aa.θ C.aa.a2 (C.qh hc) fp η uh
 refine⟨γ,s9,fun z=> ?_⟩
 rw[←hd z]
 apply Finset.sum_congr rfl
 intro d _
 by_cases he:C.db d=z<;>simp[he]
def eo(fp:C.cB)(ε:ℝ)(z:C.cB):ℝ:=
 (if z=fp then(Fintype.card C.cB:ℝ)*ε else 0)-ε
lemma ps (fp:C.cB)(ε:ℝ):
  C.eo fp ε fp=((Fintype.card C.cB:ℝ)-1)*ε:=by
 simp[eo,sub_mul]
lemma ow(fp:C.cB)(ε:ℝ){z:C.cB}(hz:z≠fp):
  C.eo fp ε z=-ε:=by
 simp[eo,hz]
lemma qi(fp:C.cB)(ε:ℝ):
  ∑z,C.eo fp ε z=0:=by
 simp[eo,Finset.sum_sub_distrib]
lemma lL(hc:C.aa.cO)(fp:C.cB)(ε:ℝ):
  ∃γ:D→ℝ,(∀d,γ (C.aa.θ d)=-γ d)∧
   ∀z,(∑d,if C.db d=z then γ d else 0)=C.eo fp ε z:=
 C.ov hc fp _ (C.qi fp ε)
end af.aE.au
namespace af.aE
open scoped Classical
variable{G:Type*}[Group G]{m:ℕ}{D V:Type}{aj:Fin m→dn G m}
private lemma ni(σ:Equiv.Perm D)(P:D→Prop)
  (oT:∀a,P a↔P (σ a)){d e:D}(h:bd σ d e):P d↔P e:=by
 change Relation.EqvGen (fun a b=>σ a=b) d e at h
 induction h with
 | rel a b h=>subst b;exact oT a
 | refl _=>exact Iff.rfl
 | symm _ _ _ ih=>exact ih.symm
 | trans _ _ _ _ _ fZ f0=>exact fZ.trans f0
namespace a1
variable(r:a1 G m D)
lemma pv(d:D)(n k:ℕ):
  r.gX d (n+k)=r.gX d n*r.gX ((r.bP^n) d) k:=by
 induction n generalizing d with
 | zero=>simp[gX]
 | succ n ih=>
  rw[Nat.succ_add,gX,ih,gX,pow_succ,Equiv.Perm.mul_apply,mul_assoc]
lemma qj(d:D)(n:ℕ):
  (r.gX d (n+1))⁻¹=(r.aR (r.θ ((r.bP^n) d)))⁻¹*(r.gX d n)⁻¹:=by
 rw[r.pv d n 1,mul_inv_rev]
 simp only[gX,mul_one]
lemma n9(d:D)(n:ℕ)(hn:(r.bP^n) d=d):
  r.gX d n*r.aR (r.θ d)=r.aR (r.θ d)*r.gX (r.bP d) n:=by
 have he:=r.pv d n 1
 simp only[hn,gX,mul_one]at he
 exact he.symm
lemma pw(d:D):r.dx d↔r.dx (r.bP d):=by
 have tG (n:ℕ):(r.bP^n) (r.bP d)=r.bP d↔(r.bP^n) d=d:=by
  have e:(r.bP^n) (r.bP d)=r.bP ((r.bP^n) d):=by
   rw[←Equiv.Perm.mul_apply,←pow_succ,pow_succ',Equiv.Perm.mul_apply]
  rw[e,r.bP.injective.eq_iff]
 constructor
 ·intro h n hn
  have hd:=(tG n).mp hn
  apply mul_left_cancel (a:=r.aR (r.θ d))
  rw[←r.n9 d n hd,h n hd,one_mul,mul_one]
 ·intro h n hn
  apply mul_right_cancel (b:=r.aR (r.θ d))
  rw[r.n9 d n hn,h n ((tG n).mpr hn),mul_one,one_mul]
lemma ox{d e:D}(h:bd r.bP d e):
  r.dx d↔r.dx e:=
 ni _ _ r.pw h
omit [Group G]in
lemma fq(d:D){i j:ℕ}(t3:i≤j)
  (he:(r.bP^i) d=(r.bP^j) d):(r.bP^(j-i)) d=d:=by
 apply(r.bP^i).injective
 rw[←Equiv.Perm.mul_apply,←pow_add,Nat.add_sub_of_le t3]
 exact he.symm
omit [Group G]in
lemma dR[Finite D](d:D):
  ∃n:ℕ,0<n∧(r.bP^n) d=d:=by
 let f:ℕ→D:=fun n=>(r.bP^n) d
 have hf:¬Function.Injective f:=fun h=>Infinite.not_finite (Finite.of_injective f h)
 obtain⟨i,j,he,gU⟩:=Function.not_injective_iff.mp hf
 rcases lt_or_gt_of_ne gU with h | h
 ·exact⟨_,Nat.sub_pos_of_lt h,r.fq d h.le he⟩
 ·exact⟨_,Nat.sub_pos_of_lt h,r.fq d h.le he.symm⟩
end a1
namespace au
variable(C:au aj D V)[Fintype D]
def bC (z:C.cB):ℕ:=Nat.find (C.aa.dR z.out)
lemma h4(z:C.cB):0<C.bC z:=
 (Nat.find_spec (C.aa.dR z.out)).1
lemma cP(z:C.cB):
  (C.aa.bP^C.bC z) z.out=z.out:=
 (Nat.find_spec (C.aa.dR z.out)).2
lemma h5(z:C.cB){n:ℕ}(hn:0<n)
  (h:(C.aa.bP^n) z.out=z.out):C.bC z≤n:=
 Nat.find_min' (C.aa.dR z.out) ⟨hn,h⟩
def jq(z:C.cB):G:=(C.aa.gX z.out (C.bC z))⁻¹
lemma e9(z:C.cB):
  C.jq z=1↔C.aa.dx z.out:=by
 rw[jq,inv_eq_one]
 refine⟨?_,fun h=>h _ (C.cP z)⟩
 intro h n
 induction n using Nat.strong_induction_on with
 | h n ih=>
  intro hn
  by_cases hz:n=0
  ·simp[hz,a1.gX]
  have s8:=C.h5 z (Nat.pos_of_ne_zero hz) hn
  have wc:n-C.bC z<n:=Nat.sub_lt (Nat.pos_of_ne_zero hz) (C.h4 z)
  have tc:=C.aa.fq z.out s8 ((C.cP z).trans hn.symm)
  have ht:=C.aa.pv z.out (C.bC z) (n-C.bC z)
  rw[Nat.add_sub_of_le s8,C.cP z,h,ih _ wc tc,one_mul]at ht
  exact ht
lemma lM(d:D):
  C.jq (C.db d)=1↔C.aa.dx d:=
 (C.e9 _).trans
   (C.aa.ox (Quotient.exact (C.db d).out_eq))
omit [Fintype D]in
lemma mx(z:C.cB)(i:ℕ):
  C.db ((C.aa.bP^i) z.out)=z:=by
 induction i with
 | zero=>simpa only[pow_zero,Equiv.Perm.one_apply]using z.out_eq
 | succ i ih=>
  rw[pow_succ',Equiv.Perm.mul_apply]
  exact(C.n8 _).trans ih
lemma my(z:C.cB){i j:ℕ}
  (hi:i<C.bC z)(hj:j<C.bC z)
  (he:(C.aa.bP^i) z.out=(C.aa.bP^j) z.out):i=j:=by
 rcases lt_trichotomy i j with h | h | h
 ·have:=C.h5 z (Nat.sub_pos_of_lt h) (C.aa.fq z.out h.le he)
  omega
 ·exact h
 ·have:=C.h5 z (Nat.sub_pos_of_lt h) (C.aa.fq z.out h.le he.symm)
  omega
lemma oy(z:C.cB){d:D}(hd:C.db d=z):
  ∃i<C.bC z,(C.aa.bP^i) z.out=d:=by
 let P (e:D):Prop:=∃i<C.bC z,(C.aa.bP^i) z.out=e
 have hp:=C.h4 z
 have oT (e:D):P e↔P (C.aa.bP e):=by
  constructor
  ·rintro⟨i,hi,rfl⟩
   by_cases h:i+1=C.bC z
   ·refine⟨0,hp,?_⟩
    rw[←Equiv.Perm.mul_apply,←pow_succ',h,C.cP z]
    rfl
   ·exact⟨i+1,by omega,by rw[pow_succ',Equiv.Perm.mul_apply]⟩
  ·rintro⟨i,hi,he⟩
   cases i with
   | zero=>
    refine⟨C.bC z-1,by omega,C.aa.bP.injective ?_⟩
    rw[←Equiv.Perm.mul_apply,←pow_succ',Nat.sub_add_cancel hp,C.cP z]
    exact he
   | succ i=>
    rw[pow_succ',Equiv.Perm.mul_apply]at he
    exact⟨i,by omega,C.aa.bP.injective he⟩
 have h:bd C.aa.bP z.out d:=Quotient.exact (z.out_eq.trans hd.symm)
 exact(ni _ P oT h).mp ⟨0,hp,rfl⟩
def eM(z:C.cB):ℕ:=C.bC z-1
lemma d2(z:C.cB):C.eM z+1=C.bC z:=
 Nat.sub_add_cancel (C.h4 z)
def dE:(Σ z,Fin (C.eM z+1))≃D:=
 Equiv.ofBijective (fun p=>(C.aa.bP^p.2.val) p.1.out) (by
  constructor
  ·rintro⟨z,i⟩ ⟨w,j⟩ he
   change(C.aa.bP^i.val) z.out=(C.aa.bP^j.val) w.out at he
   have hw:z=w:=
    (C.mx z i.val).symm.trans ((congrArg C.db he).trans (C.mx w j.val))
   subst w
   have t3:i=j:=Fin.ext (C.my z
    (by simpa only[C.d2]using i.isLt)
    (by simpa only[C.d2]using j.isLt) he)
   subst j
   rfl
  ·intro d
   obtain⟨i,hi,he⟩:=C.oy (C.db d) rfl
   exact⟨⟨C.db d,⟨i,by rw[C.d2];exact hi⟩⟩,he⟩)
lemma px(z:C.cB):C.dE ⟨z,0⟩=z.out:=rfl
lemma mz(d:D):(C.dE.symm d).1=C.db d:=by
 obtain⟨⟨z,i⟩,rfl⟩:=C.dE.surjective d
 rw[C.dE.symm_apply_apply]
 exact(C.mx z i.val).symm
lemma py(z:C.cB)(i:Fin (C.eM z+1)):
  C.aa.bP (C.dE ⟨z,i⟩)=C.dE ⟨z,i+1⟩:=by
 change C.aa.bP ((C.aa.bP^i.val) z.out)=
  (C.aa.bP^(i+1).val) z.out
 rw[←Equiv.Perm.mul_apply,←pow_succ']
 have hi:i.val<C.bC z:=by simpa only[C.d2]using i.isLt
 have he:(i+1).val=(i.val+1)% C.bC z:=by
  rw[Fin.val_add,Fin.val_one',←C.d2 z,Nat.add_mod_mod]
 rw[he]
 by_cases h:i.val+1=C.bC z
 ·rw[h,Nat.mod_self,C.cP z];rfl
 ·rw[Nat.mod_eq_of_lt (by omega:i.val+1<C.bC z)]
end au
end af.aE
namespace af.aE.au
open Filter Set
open scoped Classical Topology
variable{G:Type*}[Group G]{m:ℕ}{D V:Type}{aj:Fin m→dn G m}(C:au aj D V)[Fintype D]
lemma j1(fp:C.cB)(c:C.cB→G)
  (hc:∀z,z≠fp→c z=1)(p:ℝ→G→ℝ)
  (tH:∀g,Tendsto (fun t=>p t g) (𝓝[≥] 0) (𝓝 (p 0 g)))
  (m8:∀g,0≤p 0 g)(u5:∀g,p 0 g=0→ g=1)
  (xt:∀ε:ℝ,0<ε→ε<1→p (-ε) 1=1-ε)
  (hb:∀ε:ℝ,0<ε→ε<1→
    (∑z,p (C.eo fp ε z) (c z))≤(Fintype.card C.cB:ℝ)-1):
  c fp=1:=by
 let k:=(Fintype.card C.cB:ℝ)-1
 have hk:0≤k:=by
  let:Nonempty C.cB:=⟨fp⟩
  exact sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α:=C.cB))
 have ht:Tendsto (fun ε=>k*ε) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  simpa using(tendsto_nhdsWithin_of_tendsto_nhds
   (tendsto_id (x:=𝓝 (0:ℝ)))).const_mul k
 have uP:Tendsto (fun ε=>k*ε) (𝓝[>] (0:ℝ)) (𝓝[≥] 0):=by
  refine tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩
  filter_upwards [self_mem_nhdsWithin]with ε oJ
  exact mul_nonneg hk (le_of_lt oJ)
 refine u5 _ (le_antisymm
  (le_of_tendsto_of_tendsto ((tH _).comp uP) ht ?_) (m8 _))
 filter_upwards [Ioo_mem_nhdsGT (show(0:ℝ)<1 from zero_lt_one)]with ε oJ
 change p (k*ε) (c fp)≤k*ε
 have h:=hb ε oJ.1 oJ.2
 have he (z:C.cB):p (C.eo fp ε z) (c z)=
   (1-ε)+if z=fp then p (k*ε) (c fp)-(1-ε)else 0:=by
  by_cases hz:z=fp
  ·subst z
   simp[ps,k]
  ·simp[C.ow fp ε hz,hc z hz,xt ε oJ.1 oJ.2,hz]
 rw[Finset.sum_congr rfl (fun z _=>he z)]at h
 simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
  nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]at h
 dsimp only[k]at h⊢
 linarith
end af.aE.au
namespace bX
namespace h6
open Filter
open scoped Topology
variable{H:Type*}[NormedAddCommGroup H][NormedSpace ℂ H]
variable{ι:Type*}{l:Filter ι}
abbrev ab (H:Type*) [NormedAddCommGroup H] [NormedSpace ℂ H]:=H→L[ℂ] H
def ba(T:ι→ab H)(l:Filter ι)(S:ab H):Prop:=
 ∀ξ,Tendsto (fun i=>T i ξ) l (𝓝 (S ξ))
lemma ba.pz{T:ι→ab H}{S:ab H}
  (h:ba T l S){C:ℝ}(xP:0≤C)(hb:∀i, ‖T i‖ ≤C)
  {x:ι→H}{ξ:H}(hx:Tendsto x l (𝓝 ξ)):
  Tendsto (fun i=>T i (x i)) l (𝓝 (S ξ)):=by
 have tq:Tendsto (fun i=>T i (x i-ξ)) l (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _=>norm_nonneg _) (fun i=>(T i).le_of_opNorm_le (hb i) _)
  have uK:Tendsto (fun i=> ‖x i-ξ‖) l (𝓝 0):=by
   simpa using(hx.sub (tendsto_const_nhds (x:=ξ))).norm
  simpa using uK.const_mul C
 have hs:=tq.add (h ξ)
 simpa only[map_sub,sub_add_cancel,zero_add]using hs
lemma ba.mul{T T':ι→ab H}{S S':ab H}
  (h:ba T l S)(h':ba T' l S')
  {C:ℝ}(hC:0≤C)(hb:∀i, ‖T i‖ ≤C):
  ba (fun i=>T i*T' i) l (S*S'):=by
 intro ξ
 exact h.pz hC hb (h' ξ)
lemma ba.pow{T:ι→ab H}{S:ab H}
  (h:ba T l S){C:ℝ}(hC:0≤C)(hb:∀i, ‖T i‖ ≤C)
  (n:ℕ):ba (fun i=>T i^n) l (S^n):=by
 induction n with
 | zero=>intro ξ;simp only[pow_zero];exact tendsto_const_nhds
 | succ n ih=>simpa only[pow_succ']using h.mul ih hC hb
lemma ba.exp[CompleteSpace H]{T:ι→ab H}{S:ab H}
  (h:ba T l S){C:ℝ}(hC:0≤C)(hb:∀i, ‖T i‖ ≤C):
  ba (fun i=>NormedSpace.exp (T i)) l (NormedSpace.exp S):=by
 intro ξ
 let a:ℕ→ℝ:=fun n=>(n.factorial:ℝ)⁻¹
 have hs (R:ab H):HasSum (fun n=>a n•((R^n) ξ))
   (NormedSpace.exp R ξ):=by
  simpa[a]using
   ((ContinuousLinearMap.apply ℂ H ξ).restrictScalars ℝ).hasSum
     (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) R)
 have ht:=tendsto_tsum_of_dominated_convergence
  ((NormedSpace.norm_expSeries_summable' (𝕂:=ℝ) C).mul_right ‖ξ‖)
  (fun n=>(h.pow hC hb n ξ).const_smul (a n)) ?_
 ·simpa only[(hs _).tsum_eq]using ht
 ·filter_upwards []with i n
  calc
   ‖a n•((T i^n) ξ)‖ = ‖a n‖ * ‖(T i^n) ξ‖ :=norm_smul _ _
   _≤ ‖a n‖ *(C^n* ‖ξ‖):=by
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    induction n with
    | zero=>simp
    | succ n ih=>
     rw[pow_succ',mul_apply_eq_comp]
     exact((T i).le_of_opNorm_le (hb i) _).trans
      ((mul_le_mul_of_nonneg_left ih hC).trans_eq (by rw[pow_succ'];ring))
   _= ‖(n.factorial:ℝ)⁻¹•C^n‖ * ‖ξ‖ :=by
    simp only[norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hC n)]
    exact(mul_assoc _ _ _).symm
lemma ba.ui{T:ι→ab H}{S R:ab H}[l.NeBot]
  (h:ba T l S)(hc:∀i,Commute (T i) R):Commute S R:=by
 apply ContinuousLinearMap.ext
 intro ξ
 exact tendsto_nhds_unique (h (R ξ))
  ((R.continuous.tendsto (S ξ)).comp (h ξ) |>.congr fun i =>
    congrArg (fun L:ab H=>L ξ) (hc i).eq.symm)
variable{K:Type*}[NormedAddCommGroup K][InnerProductSpace ℂ K]
open scoped ComplexOrder
lemma ba.tI{T:ι→ab K}{S:ab K}[l.NeBot]
  (h:ba T l S)(hp:∀i,0≤T i):0≤S:=by
 apply(ContinuousLinearMap.nonneg_iff_isPositive _).mpr
 apply(ContinuousLinearMap.isPositive_iff_complex S).mpr
 intro ξ
 have ht:=Filter.Tendsto.inner (𝕜:=ℂ) (h ξ) (tendsto_const_nhds (x:=ξ))
 have hi (i):=Complex.nonneg_iff.mp
  (((ContinuousLinearMap.nonneg_iff_isPositive _).mp (hp i)).inner_nonneg_left ξ)
 have t7:0≤(inner ℂ (S ξ) ξ).re:=
  ge_of_tendsto ((Complex.continuous_re.tendsto _).comp ht) (Eventually.of_forall fun i=>(hi i).1)
 have vY:(inner ℂ (S ξ) ξ).im=0:=
  tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp ht)
   (tendsto_const_nhds.congr fun i=>(hi i).2)
 exact⟨Complex.ext rfl (by simpa using vY.symm),t7⟩
end h6
end bX
namespace bX
namespace al
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
variable{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
abbrev ab (H:Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]:=H→L[ℂ] H
def aV{X:Type*}[TopologicalSpace X](f:C(X,ℝ)):C(X,ℂ):=
 ⟨fun x=>(f x:ℂ),Complex.continuous_ofReal.comp f.continuous⟩
@[simp] lemma nN {X : Type*} [TopologicalSpace X]
  (f:C(X,ℝ))(x:X):aV f x=(f x:ℂ):=rfl
@[simp] lemma pA {X : Type*} [TopologicalSpace X]
  (f g:C(X,ℝ)):aV (f+g)=aV f+aV g:=by ext;simp[aV]
@[simp] lemma oz {X : Type*} [TopologicalSpace X]
  (r:ℝ)(f:C(X,ℝ)):aV (r•f)=(r:ℂ)•aV f:=by
 ext;simp[aV]
def jr(U:ab H)[hU:IsStarNormal U](ξ:H):
  C_c(spectrum ℂ U,ℝ)→ₚ[ℝ] ℝ:= .mk₀ {
 toFun f:=(inner ℂ ξ (cfcHom hU (aV f.toContinuousMap) ξ)).re
 map_add' f g:=by
  have yN:(f+g).toContinuousMap=f.toContinuousMap+g.toContinuousMap:=rfl
  rw[yN,pA,map_add]
  simp
 map_smul' r f:=by
  have yO:(r•f).toContinuousMap=r•f.toContinuousMap:=rfl
  rw[yO,oz,map_smul]
  simp
 } (by
  intro f hf
  have wZ:0≤aV f.toContinuousMap:=by
     intro x
     exact(Complex.zero_le_real).mpr (hf x)
  have hc:0≤cfcHom hU (aV f.toContinuousMap):=
     (cfcHom_nonneg_iff hU).mpr wZ
  exact((ContinuousLinearMap.nonneg_iff_isPositive _).mp hc).re_inner_nonneg_right ξ)
def aq(U:ab H)[IsStarNormal U](ξ:H):Measure (spectrum ℂ U):=
 RealRMK.rieszMeasure (jr U ξ)
instance rT (U:ab H)[IsStarNormal U](ξ:H):
  IsFiniteMeasure (aq U ξ):=by
 dsimp[aq]
 infer_instance
lemma bn(U:ab H)[hU:IsStarNormal U](ξ:H)
  (f:C(spectrum ℂ U,ℝ)):
  ∫z,f z∂aq U ξ=(inner ℂ ξ (cfcHom hU (aV f) ξ)).re:=by
 let fc:C_c(spectrum ℂ U,ℝ):=⟨f,HasCompactSupport.of_compactSpace f⟩
 exact RealRMK.integral_rieszMeasure (jr U ξ) fc
def ep{X:Type*}[TopologicalSpace X](f:C(X,ℂ)):C(X,ℝ):=
 ⟨fun z=>Complex.normSq (f z),Complex.continuous_normSq.comp f.continuous⟩
lemma h7(U:ab H)[hU:IsStarNormal U](ξ:H)
  (f:C(spectrum ℂ U,ℂ)):
  ∫z,ep f z∂aq U ξ= ‖cfcHom hU f ξ‖ ^2:=by
 have hf:aV (ep f)=star f*f:=by
  ext z
  exact Complex.normSq_eq_conj_mul_self
 rw[bn,hf,map_mul,map_star]
 change(inner ℂ ξ (star (cfcHom hU f) (cfcHom hU f ξ))).re=_
 rw[ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
 exact inner_self_eq_norm_sq (𝕜:=ℂ) _
def phase(z:ℂ):ℝ:=Int.fract (z.arg/(2*Real.pi))
@[simp] lemma sZ:phase 1=0:=by simp[phase]
lemma cK(z:ℂ):0≤phase z:=Int.fract_nonneg _
lemma ct(z:ℂ):phase z<1:=Int.fract_lt_one _
lemma dF:Measurable phase:=
 (Complex.measurable_arg.div_const _).fract
lemma js (U:ab H)[IsStarNormal U](ξ:H):
  Integrable (fun z:spectrum ℂ U=>phase z) (aq U ξ):=by
 apply Integrable.mono' (integrable_const (1:ℝ))
  (dF.comp measurable_subtype_coe).aestronglyMeasurable
 filter_upwards []with z
 simpa only[Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (cK _)]using(ct z).le
def aH(U:ab H)[IsStarNormal U](ξ:H):ℝ:=
 ∫z,phase z∂aq U ξ
lemma mA(U:ab H)[IsStarNormal U](ξ:H):
  0≤aH U ξ:=integral_nonneg fun _=>cK _
def eW(U:ab H):C(spectrum ℂ U,ℝ):=
 ⟨fun z=>Complex.normSq ((z:ℂ)-1),
   Complex.continuous_normSq.comp (continuous_subtype_val.sub continuous_const)⟩
lemma lN(U:ab H)[hU:IsStarNormal U]:
  cfcHom hU (aV (eW U))=star (U-1)*(U-1):=by
 let tJ:C(spectrum ℂ U,ℂ):=⟨Subtype.val,continuous_subtype_val⟩
 have hf:aV (eW U)=star (tJ-1)*(tJ-1):=by
  ext z
  exact Complex.normSq_eq_conj_mul_self
 rw[hf,map_mul,map_star,map_sub,map_one]
 have yP:cfcHom hU tJ=U:=cfcHom_id (R:=ℂ) hU
 rw[yP]
lemma lO(U:ab H)[hU:IsStarNormal U](ξ:H):
  ∫z,eW U z∂aq U ξ= ‖U ξ-ξ‖ ^2:=by
 rw[bn,lN]
 change(inner ℂ ξ (star (U-1) ((U-1) ξ))).re=_
 rw[ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
 simpa using inner_self_eq_norm_sq (𝕜:=ℂ) ((U-1) ξ)
lemma mB(U:ab H)[hU:IsStarNormal U]
  (f:ℕ→C(spectrum ℂ U,ℂ))(g:spectrum ℂ U→ℂ)
  (C:ℝ)(xP:0≤C)(hb:∀n z, ‖f n z‖ ≤C)
  (ht:∀z,Tendsto (fun n=>f n z) atTop (𝓝 (g z)))(ξ:H):
  CauchySeq (fun n=>cfcHom hU (f n) ξ):=by
 let F (p:ℕ×ℕ) (z:spectrum ℂ U):ℝ:=
  Complex.normSq (f p.1 z-f p.2 z)
 have hF:∀p,AEStronglyMeasurable (F p) (aq U ξ):=by
  intro p
  exact(Complex.continuous_normSq.comp ((f p.1).continuous.sub
   (f p.2).continuous)).aestronglyMeasurable
 have nO:∀p z, ‖F p z‖ ≤(2*C)^2:=by
  intro p z
  have hd: ‖f p.1 z-f p.2 z‖ ≤2*C:=
   (norm_sub_le _ _).trans (by linarith[hb p.1 z,hb p.2 z])
  simp only[F,Complex.normSq_eq_norm_sq,Real.norm_eq_abs,abs_pow,abs_of_nonneg (norm_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hd 2
 have tH:∀z,Tendsto (fun p:ℕ×ℕ=>F p z) atTop (𝓝 0):=by
  intro z
  rw[←prod_atTop_atTop_eq]
  simpa[F,Function.comp_def]using Complex.continuous_normSq.continuousAt.tendsto.comp
   (((ht z).comp tendsto_fst).sub ((ht z).comp tendsto_snd))
 have hi:Tendsto (fun p:ℕ×ℕ=>∫z,F p z∂aq U ξ)
   atTop (𝓝 0):=by
  simpa using tendsto_integral_filter_of_dominated_convergence
   (fun _=>(2*C)^2) (Eventually.of_forall hF)
   (Eventually.of_forall fun p=>Eventually.of_forall (nO p))
   (integrable_const _) (Eventually.of_forall tH)
 have ko:∀p:ℕ×ℕ,(∫z,F p z∂aq U ξ)=
   ‖cfcHom hU (f p.1) ξ-cfcHom hU (f p.2) ξ‖ ^2:=by
  intro p
  simpa[ep,map_sub,F]using h7 U ξ (f p.1-f p.2)
 simp_rw[ko]at hi
 apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
 simpa only[Function.comp_def,dist_eq_norm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero]using
  Real.continuous_sqrt.continuousAt.tendsto.comp hi
lemma mC (U:ab H)[hU:IsStarNormal U]
  (f:ℕ→C(spectrum ℂ U,ℂ))(g:spectrum ℂ U→ℂ)
  (C:ℝ)(hC:0≤C)(hb:∀n z, ‖f n z‖ ≤C)
  (ht:∀z,Tendsto (fun n=>f n z) atTop (𝓝 (g z))):
  ∃T:ab H,(∀ξ,Tendsto (fun n=>cfcHom hU (f n) ξ) atTop (𝓝 (T ξ)))∧
   ‖T‖ ≤C:=by
 have hc:=fun ξ=>mB U f g C hC hb ht ξ
 choose T hT using fun ξ=>cauchySeq_tendsto_of_complete (hc ξ)
 have qx:∀n, ‖cfcHom hU (f n)‖ ≤C:=by
  intro n
  rw[norm_cfcHom U (f n) hU]
  exact((f n).norm_le hC).mpr (hb n)
 let L:ab H:=ContinuousLinearMap.ofTendstoOfBoundedRange T
  (fun n=>cfcHom hU (f n)) (tendsto_pi_nhds.mpr hT)
  (isBounded_iff_forall_norm_le.mpr ⟨C,by rintro _ ⟨n,rfl⟩;exact qx n⟩)
 refine⟨L,hT,ContinuousLinearMap.opNorm_le_bound L hC fun ξ=> ?_⟩
 apply le_of_tendsto (hT ξ).norm
 exact Eventually.of_forall fun n=>
  (cfcHom hU (f n)).le_of_opNorm_le (qx n) ξ
lemma lB(x:ℝ):
  phase (Complex.exp (x*Complex.I))=Int.fract (x/(2*Real.pi)):=by
 rw[phase,Complex.arg_exp_mul_I]
 apply Int.fract_eq_fract.mpr
 refine⟨-toIocDiv Real.two_pi_pos (-Real.pi) x, ?_⟩
 rw[←sub_div,toIocMod_sub_self]
 simp only[zsmul_eq_mul,Int.cast_neg]
 field_simp
lemma ch(x:ℝ):
  phase (Complex.exp ((2*Real.pi*x:ℝ)*Complex.I))=Int.fract x:=by
 rw[lB]
 congr 1
 field_simp
def b7(n:ℕ)(x:ℝ):ℝ:=min x ((n:ℝ)*(1-x))
lemma i3(n:ℕ):Continuous (b7 n):=by
 unfold b7
 fun_prop
@[simp] lemma sv(n:ℕ):b7 n 0=0:=by
 simp[b7]
@[simp] lemma sM(n:ℕ):b7 n 1=0:=by
 simp[b7]
lemma jt(n:ℕ):
  Continuous (fun z:Circle=>b7 n (phase z)):=by
 apply(Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff.mpr
 have hc:Continuous (b7 n∘Int.fract):=
  (i3 n).continuousOn.comp_fract'' (by simp)
 simpa only[Function.comp_def,Circle.coe_exp,lB,id_eq]using
  hc.comp (continuous_id.div_const (2*Real.pi))
lemma k8(n:ℕ){x:ℝ}(hx:0≤x)(uK:x≤1):
  0≤b7 n x:=by
 exact le_min hx (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr uK))
lemma kz(n:ℕ)(x:ℝ):b7 n x≤x:=min_le_left _ _
lemma kA{x:ℝ}(hx:x<1):
  Tendsto (fun n=>b7 n x) atTop (𝓝 x):=by
 have ht:Tendsto (fun n:ℕ=>(n:ℝ)*(1-x)) atTop atTop:=
  tendsto_natCast_atTop_atTop.atTop_mul_pos (by linarith) tendsto_const_nhds
 apply tendsto_const_nhds.congr'
 filter_upwards [ht.eventually (eventually_ge_atTop x)]with n hn
 exact(min_eq_left hn).symm
def cj(U:ab H)(hU:U∈unitary (ab H))(n:ℕ):
  C(spectrum ℂ U,ℝ):=by
 let j:spectrum ℂ U→Circle:=fun z=>⟨z.val,mem_sphere_zero_iff_norm.mpr
  (CStarRing.norm_of_mem_unitary (spectrum_subset_unitary_of_mem_unitary hU z.property))⟩
 have hj:Continuous j:=continuous_subtype_val.subtype_mk _
 exact⟨_,(jt n).comp hj⟩
lemma dS(U:ab H)(hU:U∈unitary (ab H))
  (n:ℕ)(z:spectrum ℂ U):0≤cj U hU n z:=
 k8 n (cK _) (ct _).le
lemma dT (U:ab H)(hU:U∈unitary (ab H))
  (n:ℕ)(z:spectrum ℂ U):cj U hU n z≤1:=
 (kz n _).trans (ct _).le
lemma eC (U:ab H)(hU:U∈unitary (ab H))
  (z:spectrum ℂ U):Tendsto (fun n=>cj U hU n z) atTop (𝓝 (phase z)):=
 kA (ct _)
lemma dY(U:ab H)(hU:U∈unitary (ab H))
  (ξ:H):letI:=isStarNormal_of_mem_unitary hU
  Tendsto (fun n=>∫z,cj U hU n z∂aq U ξ)
   atTop (𝓝 (aH U ξ)):=by
 let:=isStarNormal_of_mem_unitary hU
 apply tendsto_integral_of_dominated_convergence (fun _=>1)
 ·intro n
  exact(cj U hU n).continuous.aestronglyMeasurable
 ·exact integrable_const _
 ·intro n
  filter_upwards []with z
  rw[Real.norm_eq_abs,abs_of_nonneg (dS U hU n z)]
  exact dT U hU n z
 ·exact Eventually.of_forall (eC U hU)
lemma lC{z:ℂ}(hz: ‖z‖ =1):
  Complex.exp ((2*Real.pi*phase z:ℝ)*Complex.I)=z:=by
 have ha:2*Real.pi*phase z=z.arg-2*Real.pi*
   (Int.floor (z.arg/(2*Real.pi)):ℝ):=by
  unfold phase Int.fract
  field_simp
 change(Circle.exp (2*Real.pi*phase z):ℂ)=z
 rw[ha,Circle.exp_sub,Circle.exp_two_pi_mul_int,div_one]
 simpa only[hz,Complex.ofReal_one,one_mul,Circle.coe_exp]using
  Complex.norm_mul_exp_arg_mul_I z
lemma nP(U:ab H)[hU:IsStarNormal U]
  (f:ℕ→C(spectrum ℂ U,ℂ))(g:C(spectrum ℂ U,ℂ))
  (C:ℝ)(xP:0≤C)(hb:∀n z, ‖f n z‖ ≤C)
  (ht:∀z,Tendsto (fun n=>f n z) atTop (𝓝 (g z)))(ξ:H):
  Tendsto (fun n=>cfcHom hU (f n) ξ) atTop (𝓝 (cfcHom hU g ξ)):=by
 have xu:∀z, ‖g z‖ ≤C:=fun z=>
  le_of_tendsto (ht z).norm (Eventually.of_forall fun n=>hb n z)
 have nO:∀n z, ‖ep (f n-g) z‖ ≤(2*C)^2:=by
  intro n z
  have hd: ‖f n z-g z‖ ≤2*C:=
   (norm_sub_le _ _).trans (by linarith[hb n z,xu z])
  simp only[ep,ContinuousMap.coe_mk,ContinuousMap.sub_apply,
   Complex.normSq_eq_norm_sq,Real.norm_eq_abs,abs_pow,abs_of_nonneg (norm_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hd 2
 have tH:∀z,Tendsto (fun n=>ep (f n-g) z) atTop (𝓝 0):=by
  intro z
  simpa[ep,Function.comp_def]using Complex.continuous_normSq.continuousAt.tendsto.comp
   ((ht z).sub (tendsto_const_nhds (x:=g z)))
 have hi:Tendsto (fun n=>∫z,ep (f n-g) z∂aq U ξ)
   atTop (𝓝 0):=by
  simpa using tendsto_integral_of_dominated_convergence
   (fun _=>(2*C)^2)
   (fun n=>(ep (f n-g)).continuous.aestronglyMeasurable)
   (integrable_const _) (fun n=>Eventually.of_forall (nO n))
   (Eventually.of_forall tH)
 simp_rw[h7,map_sub,sub_apply]at hi
 apply tendsto_iff_norm_sub_tendsto_zero.mpr
 simpa only[Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero]using
  Real.continuous_sqrt.continuousAt.tendsto.comp hi
def j2{X:Type*}[TopologicalSpace X](f:C(X,ℂ)):C(X,ℂ):=
 ⟨fun z=>Complex.exp (f z),Complex.continuous_exp.comp f.continuous⟩
lemma qk{X:Type*}[TopologicalSpace X][CompactSpace X]
  (f:C(X,ℂ)):j2 f=NormedSpace.exp f:=by
 ext z
 symm
 simpa only[ContinuousMap.evalAlgHom_apply,←Complex.exp_eq_exp_ℂ,
  j2,ContinuousMap.coe_mk]using
  (NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ z) (continuous_eval_const z) f)
lemma oA(U:ab H)[hU:IsStarNormal U]
  (f:C(spectrum ℂ U,ℂ)):
  cfcHom hU (j2 f)=NormedSpace.exp (cfcHom hU f):=by
 let:NormedAlgebra ℚ (ab H):=NormedAlgebra.restrictScalars ℚ ℂ (ab H)
 rw[qk]
 exact NormedSpace.map_exp (cfcHom hU) (cfcHom_continuous hU) f
end al
end bX
namespace bX
namespace al
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
section
variable{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
open h6
lemma f6 (U : ab H) (hU : U ∈ unitary (ab H)) :
  letI:=isStarNormal_of_mem_unitary hU
  ∃B:ab H,0≤B∧B≤1∧ ‖B‖ ≤1∧
   NormedSpace.exp ((((2*Real.pi:ℝ):ℂ)*Complex.I)•B)=U∧
   (∀ξ,(inner ℂ ξ (B ξ)).re=aH U ξ)∧
   ∀R,Commute U R→ Commute (star U) R→ Commute B R:=by
 let hN:=isStarNormal_of_mem_unitary hU
 let:=hN
 let f (n:ℕ):C(spectrum ℂ U,ℂ):=aV (cj U hU n)
 have hb:∀n z, ‖f n z‖ ≤1:=by
  intro n z
  simp only[f,nN,Complex.norm_real,Real.norm_eq_abs,
   abs_of_nonneg (dS U hU n z)]
  exact dT U hU n z
 have ht:∀z,Tendsto (fun n=>f n z) atTop (𝓝 (phase z:ℂ)):=by
  intro z
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp (eC U hU z)
 obtain⟨B,hB,u6⟩:=mC U f (fun z=>(phase z:ℂ)) 1 zero_le_one hb ht
 have xQ:ba (fun n=>cfcHom hN (f n)) atTop B:=hB
 have qx:∀n, ‖cfcHom hN (f n)‖ ≤1:=by
  intro n
  rw[norm_cfcHom U (f n) hN]
  exact((f n).norm_le zero_le_one).mpr (hb n)
 have m8:0≤B:=xQ.tI fun n=>
  (cfcHom_nonneg_iff hN).mpr fun z=>
    (Complex.zero_le_real).mpr (dS U hU n z)
 have s8:B≤1:=by
  apply sub_nonneg.mp
  apply h6.ba.tI (T:=fun n=>1-cfcHom hN (f n))
   (l:=atTop)
  ·intro ξ
   simpa only[sub_apply]using(tendsto_const_nhds (x:=(1:ab H) ξ)).sub (hB ξ)
  ·intro n
   have hn:0≤cfcHom hN (1-f n):=by
    apply(cfcHom_nonneg_iff hN).mpr
    intro z
    change 0≤1-(cj U hU n z:ℂ)
    exact sub_nonneg.mpr (by exact_mod_cast dT U hU n z)
   simpa only[map_sub,map_one]using hn
 refine⟨B,m8,s8,u6, ?_, ?_, ?_⟩
 ·let c:ℂ:=((2*Real.pi:ℝ):ℂ)*Complex.I
  have xv:ba (fun n=>c•cfcHom hN (f n)) atTop (c•B):=by
   intro ξ
   exact(hB ξ).const_smul c
  have yQ:∀n, ‖c•cfcHom hN (f n)‖ ≤ ‖c‖ :=by
   intro n
   rw[norm_smul]
   simpa using mul_le_mul_of_nonneg_left (qx n) (norm_nonneg c)
  have s0:=xv.exp (norm_nonneg c) yQ
  have ko (n:ℕ):NormedSpace.exp (c•cfcHom hN (f n))=
    cfcHom hN (j2 (c•f n)):=by
   rw[←map_smul]
   exact(oA U (c•f n)).symm
  let g:C(spectrum ℂ U,ℂ):=(ContinuousMap.id ℂ).restrict (spectrum ℂ U)
  have xu:∀n z, ‖j2 (c•f n) z‖ ≤1:=by
   intro n z
   simp[j2,f,aV,c,Complex.norm_exp,Complex.mul_re]
  have wk:∀z,Tendsto (fun n=>j2 (c•f n) z) atTop (𝓝 (g z)):=by
   intro z
   have hz:=Complex.continuous_exp.continuousAt.tendsto.comp ((ht z).const_mul c)
   have he:Complex.exp (c*(phase z:ℂ))=(z:ℂ):=by
    convert lC (CStarRing.norm_of_mem_unitary
          (spectrum_subset_unitary_of_mem_unitary hU z.property))using 1
    ·congr 1
     simp only[c,Complex.ofReal_mul]
     ring
   simpa only[j2,ContinuousMap.coe_mk,ContinuousMap.smul_apply,
    smul_eq_mul,Function.comp_def,he,g,ContinuousMap.restrict_apply,
    ContinuousMap.id_apply]using hz
  have vZ:=nP U (fun n=>j2 (c•f n)) g 1 zero_le_one xu wk
  apply ContinuousLinearMap.ext
  intro ξ
  apply tendsto_nhds_unique (s0 ξ)
  simpa only[ko,g,cfcHom_id]using vZ ξ
 ·intro ξ
  have yR:=Complex.continuous_re.continuousAt.tendsto.comp
   (Filter.Tendsto.inner (𝕜:=ℂ) (tendsto_const_nhds (x:=ξ)) (hB ξ))
  have xR:=dY U hU ξ
  simp_rw[bn]at xR
  exact tendsto_nhds_unique yR xR
 ·intro R hR u7
  exact xQ.ui fun n=>hR.cfcHom hN u7 (f n)
end
variable{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
def bL(ξ:H):ab H→L[ℂ] ℂ:=
 (innerSL ℂ ξ).comp (ContinuousLinearMap.apply ℂ H ξ)
omit [CompleteSpace H]in
@[simp] lemma de (ξ : H) (T : ab H) :
  bL ξ T=inner ℂ ξ (T ξ):=rfl
lemma k9(ξ:H)(T:ab H):
  bL ξ (star T)=star (bL ξ T):=by
 simp only[de,ContinuousLinearMap.star_eq_adjoint,
  ContinuousLinearMap.adjoint_inner_right]
 exact(inner_conj_symm _ _).symm
lemma iA(U:ab H)[hU:IsStarNormal U](ξ:H)
  (f:C(spectrum ℂ U,ℝ)):
  (((bL ξ (cfcHom hU (aV f))).re : ℝ) : ℂ) =
    bL ξ (cfcHom hU (aV f)):=by
 apply Complex.conj_eq_iff_re.mp
 change star (bL ξ (cfcHom hU (aV f)))=_
 rw[←k9,←map_star]
 congr 2
 ext z
 simp[aV]
lemma cD{E:Type*}[NormedAddCommGroup E]
  (U:ab H)[IsStarNormal U](ξ:H)(f:C(spectrum ℂ U,E)):
  Integrable f (aq U ξ):=by
 apply Integrable.mono' (integrable_const ‖f‖) f.continuous.aestronglyMeasurable
 exact Filter.Eventually.of_forall f.norm_coe_le_norm
lemma fQ(U:ab H)[hU:IsStarNormal U](ξ:H)
  (f:C(spectrum ℂ U,ℂ)):
  ∫z,f z∂aq U ξ=bL ξ (cfcHom hU f):=by
 let fr:C(spectrum ℂ U,ℝ):=⟨fun z=>(f z).re,Complex.continuous_re.comp f.continuous⟩
 let fi:C(spectrum ℂ U,ℝ):=⟨fun z=>(f z).im,Complex.continuous_im.comp f.continuous⟩
 have hf:f=aV fr+Complex.I•aV fi:=by
  ext z
  change f z=((f z).re:ℂ)+Complex.I*((f z).im:ℂ)
  rw[mul_comm Complex.I]
  exact(Complex.re_add_im (f z)).symm
 have hr:=cD U ξ (aV fr)
 have hi:=cD U ξ (aV fi)
 change Integrable (fun z=>(fr z:ℂ)) (aq U ξ)at hr
 change Integrable (fun z=>(fi z:ℂ)) (aq U ξ)at hi
 rw[hf,map_add,map_smul,map_add,map_smul]
 change(∫z,(fr z:ℂ)+Complex.I•(fi z:ℂ)∂aq U ξ)=_
 have wu:Integrable (fun z=>Complex.I•(fi z:ℂ)) (aq U ξ):=by
  exact cD U ξ (Complex.I•aV fi)
 rw[integral_add hr wu,integral_smul]
 simp only[integral_complex_ofReal,bn,
  ←de,iA]
end al
end bX
namespace bX
namespace cx
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
def phase(z:ℂ):ℝ:=Int.fract (z.arg/(2*Real.pi))
@[simp] lemma sZ:phase 1=0:=by simp[phase]
lemma lB(x:ℝ):
  phase (Complex.exp (x*Complex.I))=Int.fract (x/(2*Real.pi)):=by
 rw[phase,Complex.arg_exp_mul_I]
 apply Int.fract_eq_fract.mpr
 refine⟨-toIocDiv Real.two_pi_pos (-Real.pi) x, ?_⟩
 rw[←sub_div,toIocMod_sub_self]
 simp only[zsmul_eq_mul,Int.cast_neg]
 field_simp
lemma ch(x:ℝ):
  phase (Complex.exp ((2*Real.pi*x:ℝ)*Complex.I))=Int.fract x:=by
 rw[lB]
 congr 1
 field_simp
def bU(ε:ℝ):ℂ:=(1-ε^2:ℝ)+ε*Complex.I
lemma ju{ε:ℝ}(oJ:0<ε)(u8:ε<1):
  ‖bU ε‖ <1:=by
 apply(sq_lt_sq₀ (norm_nonneg _) (by positivity:(0:ℝ)≤1)).mp
 rw[←Complex.normSq_eq_norm_sq]
 have uB:ε^2<1:=by nlinarith[mul_pos oJ (sub_pos.mpr u8)]
 simp only[bU,Complex.normSq_apply,Complex.add_re,Complex.ofReal_re,
  Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,
  sub_zero,add_zero,Complex.add_im,Complex.mul_im,mul_one,zero_add,one_pow]
 nlinarith[mul_pos (sq_pos_of_pos oJ) (sub_pos.mpr uB)]
lemma rU(x:ℂ)(hx:x≠0):
  Complex.exp ((2*x.arg:ℝ)*Complex.I)=x/star x:=by
 have hn:(‖x‖ :ℂ)≠0:=by exact_mod_cast norm_ne_zero_iff.mpr hx
 have he:Complex.exp ((x.arg:ℂ)*Complex.I)=x/ ‖x‖ :=by
  exact(eq_div_iff hn).mpr (by simpa[mul_comm]using Complex.norm_mul_exp_arg_mul_I x)
 rw[show((2*x.arg:ℝ):ℂ)*Complex.I=
  (x.arg:ℂ)*Complex.I+(x.arg:ℂ)*Complex.I by push_cast;ring,
  Complex.exp_add,he]
 have uB:(‖x‖ :ℂ)^2=star x*x:=by
  rw[←Complex.ofReal_pow,←Complex.normSq_eq_norm_sq]
  exact Complex.normSq_eq_conj_mul_self
 have xS:star x≠0:=star_ne_zero.mpr hx
 rw[div_mul_div_comm,←pow_two,←pow_two,uB]
 field_simp
lemma la{z:ℂ}(hz: ‖z‖ =1)(tK:z≠1):
  phase z=1/2+(1-z).arg/Real.pi:=by
 have hx:1-z≠0:=sub_ne_zero.mpr tK.symm
 have hc:z*star z=1:=by
  simpa[Complex.normSq_eq_norm_sq,hz]using(Complex.mul_conj z)
 have t7:0<(1-z).re:=by
  have hn:z.re^2+z.im^2=1:=by
   simpa[Complex.normSq_apply,hz,pow_two]using Complex.normSq_eq_norm_sq z
  have hl:z.re≤1:=(Complex.re_le_norm z).trans_eq hz
  have gU:z.re≠1:=by
   intro h
   have hi:z.im=0:=by nlinarith[sq_nonneg z.im]
   exact tK (Complex.ext h hi)
  simpa using sub_pos.mpr (lt_of_le_of_ne hl gU)
 let f:ℝ:=1/2+(1-z).arg/Real.pi
 have yS:-(Real.pi/2)<(1-z).arg:=
  Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl t7)
 have yT:(1-z).arg<Real.pi/2:=
  Complex.arg_lt_pi_div_two_iff.mpr (Or.inl t7)
 have yU:0≤f:=by
  have hh:-(1/2:ℝ)<(1-z).arg/Real.pi:=
   (lt_div_iff₀ Real.pi_pos).mpr (by linarith)
  dsimp[f]
  linarith
 have yV:f<1:=by
  have hh:(1-z).arg/Real.pi<(1/2:ℝ):=
   (div_lt_iff₀ Real.pi_pos).mpr (by linarith)
  dsimp[f]
  linarith
 have hq:(1-z)/star (1-z)=-z:=by
  apply(div_eq_iff (star_ne_zero.mpr hx)).mpr
  simp only[star_sub,star_one]
  linear_combination -hc
 have he:Complex.exp ((2*Real.pi*f:ℝ)*Complex.I)=z:=by
  have ha:((2*Real.pi*f:ℝ):ℂ)*Complex.I=
    (Real.pi:ℂ)*Complex.I+((2*(1-z).arg:ℝ):ℂ)*Complex.I:=by
   dsimp[f]
   push_cast
   field_simp
  rw[ha,Complex.exp_add,Complex.exp_pi_mul_I,rU _ hx,hq]
  ring
 calc
  phase z=phase (Complex.exp ((2*Real.pi*f:ℝ)*Complex.I)):=
   congrArg phase he.symm
  _=Int.fract f:=ch f
  _=1/2+(1-z).arg/Real.pi:=Int.fract_eq_self.mpr ⟨yU,yV⟩
def cM(a z:ℂ):ℝ:=1/2+(1-a*z).arg/Real.pi
lemma h8{a z:ℂ}(ha: ‖a‖ <1)(hz: ‖z‖ ≤1):
  0<(1-a*z).re:=by
 have h:(a*z).re<1:=(Complex.re_le_norm _).trans_lt
  ((norm_mul_le a z).trans_lt<| by nlinarith[norm_nonneg a,norm_nonneg z])
 simpa using sub_pos.mpr h
lemma gC{a z:ℂ}(ha: ‖a‖ <1)(hz: ‖z‖ ≤1):
  cM a z∈Set.Icc (0:ℝ) 1:=by
 have h:=Complex.abs_arg_le_pi_div_two_iff.mpr (h8 ha hz).le
 obtain⟨hl,hu⟩:=abs_le.mp h
 have uJ:-(1/2:ℝ)≤(1-a*z).arg/Real.pi:=
  (le_div_iff₀ Real.pi_pos).mpr (by linarith)
 have xE:(1-a*z).arg/Real.pi≤(1/2:ℝ):=
  (div_le_iff₀ Real.pi_pos).mpr (by linarith)
 dsimp[cM]
 constructor<;>linarith
lemma pB{z:ℂ}(hz: ‖z‖ =1)(tK:z≠1):
  0<(1-z).re:=by
 have hn:z.re^2+z.im^2=1:=by
  simpa[Complex.normSq_apply,hz,pow_two]using Complex.normSq_eq_norm_sq z
 have hl:z.re≤1:=(Complex.re_le_norm z).trans_eq hz
 have gU:z.re≠1:=by
  intro h
  have hi:z.im=0:=by nlinarith[sq_nonneg z.im]
  exact tK (Complex.ext h hi)
 simpa using sub_pos.mpr (lt_of_le_of_ne hl gU)
lemma jv{z:ℂ}(hz: ‖z‖ =1):
  Tendsto (fun ε:ℝ=>cM (bU ε) z)
   (𝓝[>] 0) (𝓝 (phase z)):=by
 have hc:Continuous bU:=by unfold bU;fun_prop
 have yW:Tendsto bU (𝓝[>] (0:ℝ)) (𝓝 1):=by
  simpa[bU]using(hc.tendsto 0).mono_left nhdsWithin_le_nhds
 by_cases tK:z=1
 ·subst z
  have ha:Tendsto (fun ε:ℝ=>(ε:ℂ)-Complex.I)
    (𝓝[>] 0) (𝓝 (-Complex.I)):=by
   have v3:Continuous (fun ε:ℝ=>(ε:ℂ)-Complex.I):=by fun_prop
   simpa using(v3.tendsto 0).mono_left nhdsWithin_le_nhds
  have hs:-Complex.I∈Complex.slitPlane:=by
   simp[Complex.mem_slitPlane_iff]
  have ht:=(Complex.continuousAt_arg hs).tendsto.comp ha
  have he:(fun ε:ℝ=>(1-bU ε).arg)=ᶠ[𝓝[>] 0]
    (fun ε=>((ε:ℂ)-Complex.I).arg):=by
   filter_upwards [self_mem_nhdsWithin]with ε oJ
   rw[show 1-bU ε=(ε:ℂ)*((ε:ℂ)-Complex.I) by
    unfold bU;push_cast;ring]
   exact Complex.arg_real_mul _ oJ
  have uP:=ht.congr' he.symm
  have ko:(1/2:ℝ)+(-Complex.I).arg/Real.pi=0:=by
   rw[Complex.arg_neg_I]
   field_simp
   norm_num
  have xT:=(uP.div_const Real.pi).const_add (1/2:ℝ)
  rw[ko]at xT
  simpa[cM]using xT
 ·have hs:1-z∈Complex.slitPlane:=
   Complex.mem_slitPlane_iff.mpr (Or.inl (pB hz tK))
  have hm:Tendsto (fun ε:ℝ=>bU ε*z) (𝓝[>] 0) (𝓝 z):=by
   simpa using yW.mul_const z
  have ht:=(Complex.continuousAt_arg hs).tendsto.comp
   (tendsto_const_nhds.sub hm)
  simpa[cM,la hz tK]using
   (ht.div_const Real.pi).const_add (1/2:ℝ)
def gM(n:ℕ):ℝ:=1/((n:ℝ)+2)
lemma oa(n:ℕ):0<gM n:=by
 unfold gM
 positivity
lemma pC (n:ℕ):gM n<1:=by
 unfold gM
 apply(div_lt_one (by positivity)).mpr
 have:0≤(n:ℝ):=Nat.cast_nonneg n
 linarith
lemma oB:Tendsto gM atTop (𝓝[>] (0:ℝ)):=by
 apply tendsto_nhdsWithin_iff.mpr
 refine⟨?_,Filter.Eventually.of_forall oa⟩
 change Tendsto (fun n:ℕ=>1/((n:ℝ)+2)) atTop (𝓝 0)
 have h:=(tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp
  (tendsto_add_atTop_nat 2)
 simpa only[Function.comp_def,Nat.cast_add,Nat.cast_ofNat]using h
lemma bg(n:ℕ): ‖bU (gM n)‖ <1:=
 ju (oa n) (pC n)
lemma gN{z:ℂ}(hz: ‖z‖ =1):
  Tendsto (fun n:ℕ=>cM (bU (gM n)) z) atTop (𝓝 (phase z)):=
 (jv hz).comp oB
end cx
end bX
namespace bX
namespace aX
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped Topology
variable{𝕜 E:Type*}[NontriviallyNormedField 𝕜][NormedRing E][NormedAlgebra 𝕜 E]
variable{F:Type*}[NormedAddCommGroup F][NormedSpace 𝕜 F]
lemma f7(τ:E→L[𝕜] F)
  (rr:∀a b:E,τ (a*b)=τ (b*a))
  {f:𝕜→E}{f':E}{x:𝕜}(hf:HasDerivAt f f' x)(n:ℕ):
  HasDerivAt (fun y=>τ (f y^n)) (n•τ (f x^(n-1)*f')) x:=by
 have h:=τ.hasFDerivAt.comp_hasDerivAt x (hf.fun_pow' n)
 apply h.congr_deriv
 rw[map_sum]
 have hs:∀i∈Finset.range n,
   τ (f x^(n.pred-i)*f'*f x^i)=τ (f x^(n-1)*f'):=by
  intro i hi
  rw[rr (_*_) _,←mul_assoc,←pow_add]
  have wu:=Finset.mem_range.mp hi
  have he:i+(n.pred-i)=n-1:=by
   simp only[Nat.pred_eq_sub_one]
   omega
  rw[he]
 simp only[Finset.sum_congr rfl hs,Finset.sum_const,Finset.card_range]
section Complex
variable{B:Type*}[NormedRing B][NormedAlgebra ℂ B][CompleteSpace B]
lemma ob(τ:B→L[ℂ] ℂ)
  (rr:∀a b:B,τ (a*b)=τ (b*a))(U C:B)(z:ℂ)(n:ℕ):
  HasDerivAt (fun y:ℂ=>τ ((U*NormedSpace.exp (y•C))^n))
   ((n:ℂ)*τ ((U*NormedSpace.exp (z•C))^n*C)) z:=by
 have hp:=(hasDerivAt_exp_smul_const C z).const_mul U
 have h:=f7 τ rr hp n
 by_cases hn:n=0
 ·subst n
  simpa using h
 ·apply h.congr_deriv
  rw[nsmul_eq_mul]
  congr 1
  congr 1
  rw[←mul_assoc U,←mul_assoc,←pow_succ]
  congr 2
  omega
end Complex
section ql
variable{A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
open scoped ComplexOrder
local instance:ContinuousFunctionalCalculus ℝ A IsSelfAdjoint:=
 IsSelfAdjoint.instContinuousFunctionalCalculus
lemma nQ(τ:A→L[ℂ] ℂ)
  (ht:∀X Y:A,τ (X*Y)=τ (Y*X))
  (hp:∀X:A,0≤(τ (star X*X)).re)
  {B D:A}(hB:0≤B)(hD:0≤D):0≤(τ (D*B)).re:=by
 let S:=CFC.sqrt B
 let Q:=CFC.sqrt D
 have hS:star S=S:=(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg B)).star_eq
 have hQ:star Q=Q:=(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg D)).star_eq
 have yX:S*S=B:=CFC.sqrt_mul_sqrt_self B hB
 have yY:Q*Q=D:=CFC.sqrt_mul_sqrt_self D hD
 have hh:τ (star (Q*S)*(Q*S))=τ (D*B):=by
  rw[star_mul,hS,hQ]
  calc
   τ (S*Q*(Q*S))=τ (S*(Q*Q)*S):=by simp only[mul_assoc]
   _=τ ((D*S)*S):=by rw[yY,mul_assoc,ht S]
   _=τ (D*B):=by rw[mul_assoc,yX]
 rw[←hh]
 exact hp (Q*S)
end ql
section tL
variable{A:Type*}[NormedRing A][NormedAlgebra ℂ A][CompleteSpace A]
lemma eX(τ:A→L[ℂ] ℂ)
  (rr:∀a b:A,τ (a*b)=τ (b*a))(U C:A)(t:ℝ)(n:ℕ):
  HasDerivAt (fun y:ℝ=>τ ((U*NormedSpace.exp (y•C))^n))
   ((n:ℂ)*τ ((U*NormedSpace.exp (t•C))^n*C)) t:=by
 have hp:=(hasDerivAt_exp_smul_const C t).const_mul U
 have h:=f7 (τ.restrictScalars ℝ) rr hp n
 by_cases hn:n=0
 ·subst n
  simpa using h
 ·apply h.congr_deriv
  change n•τ ((U*NormedSpace.exp (t•C))^(n-1)*
   (U*(NormedSpace.exp (t•C)*C)))=_
  rw[nsmul_eq_mul]
  congr 1
  congr 1
  rw[←mul_assoc U,←mul_assoc,←pow_succ]
  congr 2
  omega
def f8(τ:A→L[ℂ] ℂ)(a:ℂ)(U:A):ℂ:=
 ∑' n:ℕ,(a^(n+1)/(n+1))*τ (U^(n+1))
lemma iO(a:ℂ)(n:ℕ):
  ‖a^(n+1)/(n+1)‖ ≤ ‖a‖ ^(n+1):=by
 rw[norm_div,norm_pow]
 have hn:(1:ℝ)≤ ‖(n:ℂ)+1‖ :=by
  rw[←Nat.cast_add_one,Complex.norm_natCast]
  exact_mod_cast Nat.succ_pos n
 exact(div_le_self (pow_nonneg (norm_nonneg a) _) hn)
omit [CompleteSpace A]in
lemma nj[NormOneClass A](τ:A→L[ℂ] ℂ){a:ℂ}(ha: ‖a‖ <1)
  {U:A}(hU: ‖U‖ ≤1):
  Summable (fun n:ℕ=>(a^(n+1)/(n+1))*τ (U^(n+1))):=by
 apply Summable.of_norm_bounded
  (((summable_geometric_of_norm_lt_one ha).norm.comp_injective
    (fun i j h=>Nat.add_right_cancel h)).mul_right ‖τ‖)
 intro n
 simp only[norm_pow]
 rw[norm_mul]
 apply mul_le_mul (iO a n) ?_ (norm_nonneg _) (by positivity)
 calc
  ‖τ (U^(n+1))‖ ≤ ‖τ‖ * ‖U^(n+1)‖ :=τ.le_opNorm _
  _≤ ‖τ‖ *1:=by
   gcongr
   exact(norm_pow_le _ _).trans (by simpa using pow_le_pow_left₀ (norm_nonneg U) hU (n+1))
  _= ‖τ‖ :=mul_one _
omit [CompleteSpace A]in
lemma kB[NormOneClass A](τ:A→L[ℂ] ℂ)
  {U:A}(hU: ‖U‖ ≤1)(C:A)(n:ℕ):
  ‖τ (U^n*C)‖ ≤ ‖τ‖ * ‖C‖ :=by
 calc
  ‖τ (U^n*C)‖ ≤ ‖τ‖ * ‖U^n*C‖ :=τ.le_opNorm _
  _≤ ‖τ‖ *(‖U^n‖ * ‖C‖):=by gcongr;exact norm_mul_le _ _
  _≤ ‖τ‖ *(1* ‖C‖):=by
   gcongr
   exact(norm_pow_le _ _).trans (by simpa using pow_le_pow_left₀ (norm_nonneg U) hU n)
  _= ‖τ‖ * ‖C‖ :=by rw[one_mul]
lemma i4[NormOneClass A](τ:A→L[ℂ] ℂ)
  (rr:∀a b:A,τ (a*b)=τ (b*a))(U C:A)
  (hb:∀t:ℝ, ‖U*NormedSpace.exp (t•C)‖ ≤1)
  {a:ℂ}(ha: ‖a‖ <1)(t:ℝ):
  HasDerivAt (fun t:ℝ=>f8 τ a (U*NormedSpace.exp (t•C)))
   (∑' n:ℕ,a^(n+1)*τ ((U*NormedSpace.exp (t•C))^(n+1)*C)) t:=by
 unfold f8
 have hs:Summable (fun n:ℕ=> ‖a‖ ^(n+1)*(‖τ‖ * ‖C‖)):=
  ((summable_geometric_of_lt_one (norm_nonneg a) ha).comp_injective
    (show Function.Injective (fun i:ℕ=>i+1)from
      fun i j h=>Nat.add_right_cancel h)).mul_right _
 refine hasDerivAt_tsum
  (g:=fun(n:ℕ) (x:ℝ)=>(a^(n+1)/(n+1))*
    τ ((U*NormedSpace.exp (x•C))^(n+1)))
  (g':=fun(n:ℕ) (x:ℝ)=>a^(n+1)*
    τ ((U*NormedSpace.exp (x•C))^(n+1)*C))
  (y₀:=(0:ℝ)) hs ?_ ?_ ?_ t
 ·intro n x
  have h:=(eX τ rr U C x (n+1)).const_mul
   (a^(n+1)/(n+1))
  apply h.congr_deriv
  rw[Nat.cast_add_one,←mul_assoc,div_mul_cancel₀]
  exact_mod_cast Nat.succ_ne_zero n
 ·intro n x
  rw[norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (kB τ (hb x) C (n+1))
   (pow_nonneg (norm_nonneg a) _)
 ·exact nj τ ha (hb 0)
end tL
section u9
variable{A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
lemma f9(Z:A)(hZ: ‖Z‖ <1):
  0≤1+(∑' n:ℕ,Z^(n+1))+star (∑' n:ℕ,Z^(n+1)):=by
 let P:A:=∑' n:ℕ,Z^n
 have hD:0≤1-star Z*Z:=by
  apply sub_nonneg.mpr
  apply(CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg Z)).mp
  rw[CStarRing.norm_star_mul_self]
  nlinarith[norm_nonneg Z]
 have yZ:Z*P=P-1:=by
  exact(geom_series_mul_shift Z hZ).trans (geom_series_succ Z hZ)
 have m8:=star_left_conjugate_nonneg hD P
 have he:star P*(1-star Z*Z)*P=P+star P-1:=by
  calc
   star P*(1-star Z*Z)*P=star P*P-star (Z*P)*(Z*P):=by
    rw[star_mul]
    noncomm_ring
   _=P+star P-1:=by
    rw[yZ,star_sub,star_one]
    noncomm_ring
 rw[he]at m8
 rw[geom_series_succ Z hZ,star_sub,star_one]
 convert m8 using 1
 noncomm_ring
lemma iB(τ:A→L[ℂ] ℂ)
  (ht:∀X Y:A,τ (X*Y)=τ (Y*X))
  (hp:∀X:A,0≤(τ (star X*X)).re)
  (hs:∀X:A,τ (star X)=star (τ X))
  {B:A}(hB:0≤B)(Z:A)(hZ: ‖Z‖ <1):
  -2*(τ ((∑' n:ℕ,Z^(n+1))*B)).re≤(τ B).re:=by
 let Q:A:=∑' n:ℕ,Z^(n+1)
 have hh:=nQ τ ht hp hB (f9 Z hZ)
 have hq:τ (star Q*B)=star (τ (Q*B)):=by
  calc
   τ (star Q*B)=τ (B*star Q):=ht _ _
   _=τ (star (Q*B)):=by rw[star_mul,hB.star_eq]
   _=star (τ (Q*B)):=hs _
 change 0≤(τ ((1+Q+star Q)*B)).re at hh
 simp only[add_mul,one_mul,map_add,hq,Complex.add_re,
  Complex.star_def,Complex.conj_re]at hh
 change -2*(τ (Q*B)).re≤(τ B).re
 linarith
end u9
variable{A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A][Nontrivial A]
omit [PartialOrder A] [StarOrderedRing A] [Nontrivial A]in
lemma mD(τ:A→L[ℂ] ℂ){a:ℂ}{W:A}(C:A)
  (y0: ‖a•W‖ <1):
  (∑' n:ℕ,a^(n+1)*τ (W^(n+1)*C))=
    τ ((∑' n:ℕ,(a•W)^(n+1))*C):=by
 let Φ:A→L[ℂ] ℂ:=τ.comp ((ContinuousLinearMap.mul ℂ A).flip C)
 have rB:Summable (fun n:ℕ=>(a•W)^(n+1)):=
  (summable_geometric_of_norm_lt_one y0).comp_injective
    (fun i j h=>Nat.add_right_cancel h)
 have he:=Φ.map_tsum rB
 simpa[Φ,smul_pow,smul_mul_assoc]using he.symm
def a3(B:A):A:=((2*Real.pi:ℂ)*Complex.I)•B
omit [Nontrivial A]in
lemma dJ{B:A}(hB:0≤B)(t:ℝ):
  NormedSpace.exp (t•a3 B)∈unitary A:=by
 let:NormedAlgebra ℚ A:=NormedAlgebra.restrictScalars ℚ ℂ A
 apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
 rw[skewAdjoint.mem_iff]
 simp[a3,star_smul,hB.star_eq]
def bt(τ:A→L[ℂ] ℂ)(a:ℂ)(U:A):ℝ:=
 (τ 1).re/2-(f8 τ a U).im/Real.pi
lemma d9(τ:A→L[ℂ] ℂ)
  (ht:∀X Y:A,τ (X*Y)=τ (Y*X))
  {U B:A}(hU:U∈unitary A)(hB:0≤B)
  {a:ℂ}(ha: ‖a‖ <1)(t:ℝ):
  HasDerivAt (fun t:ℝ=>bt τ a
   (U*NormedSpace.exp (t•a3 B)))
   (-2*(τ ((∑' n:ℕ,(a•(U*NormedSpace.exp
     (t•a3 B)))^(n+1))*B)).re) t:=by
 have hb:∀t:ℝ, ‖U*NormedSpace.exp (t•a3 B)‖ ≤1:=by
  intro t
  exact(CStarRing.norm_of_mem_unitary ((unitary A).mul_mem hU
   (dJ hB t))).le
 have hn: ‖a•(U*NormedSpace.exp (t•a3 B))‖ <1:=by
  rw[norm_smul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hb t)) ha
 have h:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
  (i4 τ ht U (a3 B) hb ha t)
 have hd:=(h.div_const Real.pi).const_sub ((τ 1).re/2)
 apply hd.congr_deriv
 rw[mD τ (a3 B) hn]
 change -((τ ((∑' n:ℕ,(a•(U*NormedSpace.exp
  (t•a3 B)))^(n+1))*a3 B)).im/Real.pi)=_
 have y1 (T:A):(τ (T*a3 B)).im=
   (2*Real.pi)*(τ (T*B)).re:=by
  simp[a3,Complex.mul_im]
 rw[y1]
 field_simp
lemma iC (τ:A→L[ℂ] ℂ)
  (ht:∀X Y:A,τ (X*Y)=τ (Y*X))
  (hp:∀X:A,0≤(τ (star X*X)).re)
  (hs:∀X:A,τ (star X)=star (τ X))
  {U B:A}(hU:U∈unitary A)(hB:0≤B)
  {a:ℂ}(ha: ‖a‖ <1)(t:ℝ):
  deriv (fun t:ℝ=>bt τ a
   (U*NormedSpace.exp (t•a3 B))) t≤(τ B).re:=by
 rw[(d9 τ ht hU hB ha t).deriv]
 apply iB τ ht hp hs hB
 rw[norm_smul,CStarRing.norm_of_mem_unitary ((unitary A).mul_mem hU
  (dJ hB t)),mul_one]
 exact ha
lemma j3(τ:A→L[ℂ] ℂ)
  (ht:∀X Y:A,τ (X*Y)=τ (Y*X))
  (hp:∀X:A,0≤(τ (star X*X)).re)
  (hs:∀X:A,τ (star X)=star (τ X))
  {U B:A}(hU:U∈unitary A)(hB:0≤B)
  {a:ℂ}(ha: ‖a‖ <1):
  bt τ a (U*NormedSpace.exp (a3 B))≤
   bt τ a U+(τ B).re:=by
 have hd:=fun t=>d9 τ ht hU hB ha t
 have hc:Continuous (fun t:ℝ=>bt τ a
   (U*NormedSpace.exp (t•a3 B))):=
  continuous_iff_continuousAt.mpr (fun t=>(hd t).continuousAt)
 have hh:=(convex_Icc (0:ℝ) 1).image_sub_le_mul_sub_of_deriv_le
  hc.continuousOn (fun t _=>(hd t).differentiableAt.differentiableWithinAt)
  (fun t _=>iC τ ht hp hs hU hB ha t)
  0 (by simp) 1 (by simp) (by norm_num)
 simpa only[zero_smul,NormedSpace.exp_zero,mul_one,one_smul,sub_zero,
  sub_le_iff_le_add,add_comm]using hh
end aX
end bX
namespace bX
namespace al
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open aX cx
variable{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
def cN (U : ab H) (hU : U ∈ unitary (ab H)) (a : ℂ)
  (ha: ‖a‖ <1):C(spectrum ℂ U,ℂ):=
 ⟨fun z => -Complex.log (1 - a * z), by
   apply Continuous.neg
   apply Continuous.clog
   ·fun_prop
   ·intro z
    apply Complex.mem_slitPlane_iff.mpr
    exact Or.inl (h8 ha
        (CStarRing.norm_of_mem_unitary
          (spectrum_subset_unitary_of_mem_unitary hU z.property)).le)⟩
lemma mE (U : ab H) (hU : U ∈ unitary (ab H))
  {a:ℂ}(ha: ‖a‖ <1):
  HasSum (fun n:ℕ=>(a^(n+1)/(n+1))•
   ((ContinuousMap.id ℂ).restrict (spectrum ℂ U))^(n+1)) (cN U hU a ha):=by
 let Z:C(spectrum ℂ U,ℂ):=(ContinuousMap.id ℂ).restrict (spectrum ℂ U)
 have hZ: ‖Z‖ ≤1:=by
  apply(Z.norm_le zero_le_one).mpr
  intro z
  exact(CStarRing.norm_of_mem_unitary
   (spectrum_subset_unitary_of_mem_unitary hU z.property)).le
 have hs:Summable (fun n:ℕ=>(a^(n+1)/(n+1))•Z^(n+1)):=by
  apply Summable.of_norm_bounded
   ((summable_geometric_of_lt_one (norm_nonneg a) ha).comp_injective
     (fun i j h=>Nat.add_right_cancel h))
  intro n
  rw[norm_smul]
  calc
   ‖a^(n+1)/(n+1)‖ * ‖Z^(n+1)‖ ≤ ‖a‖ ^(n+1)*1:=
    mul_le_mul (iO a n)
          ((norm_pow_le' Z (Nat.succ_pos n)).trans
            (by simpa using pow_le_pow_left₀ (norm_nonneg Z) hZ (n+1)))
          (norm_nonneg _) (by positivity)
   _= ‖a‖ ^(n+1):=mul_one _
 have he:(∑' n:ℕ,(a^(n+1)/(n+1))•Z^(n+1))=cN U hU a ha:=by
  ext z
  have h:=(ContinuousMap.evalCLM ℂ z).map_tsum hs
  rw[ContinuousMap.evalCLM_apply]at h
  rw[h]
  have y2: ‖a*(z:ℂ)‖ <1:=by
   rw[norm_mul,CStarRing.norm_of_mem_unitary
    (spectrum_subset_unitary_of_mem_unitary hU z.property),mul_one]
   exact ha
  change(∑' n:ℕ,(a^(n+1)/(n+1))*(z:ℂ)^(n+1))=
   -Complex.log (1-a*z)
  convert(Complex.hasSum_taylorSeries_neg_log' y2).tsum_eq using 1
  apply tsum_congr
  intro n
  rw[mul_pow,div_mul_eq_mul_div]
 exact he▸hs.hasSum
lemma ga(U:ab H)(hU:U∈unitary (ab H))
  (τ:ab H→L[ℂ] ℂ){a:ℂ}(ha: ‖a‖ <1):
  let hN:=isStarNormal_of_mem_unitary hU
  f8 τ a U=τ (cfcHom hN (cN U hU a ha)):=by
 let hN:=isStarNormal_of_mem_unitary hU
 have hc:=(mE U hU ha).map (cfcHom hN) (cfcHom_continuous hN)
 have ht:=hc.map τ τ.continuous
 apply HasSum.tsum_eq
 convert ht using 1
 ext n
 simp[map_smul,map_pow,cfcHom_id]
def pD (U : ab H) (hU : U ∈ unitary (ab H))
  (a:ℂ)(ha: ‖a‖ <1):C(spectrum ℂ U,ℝ):=
 ⟨fun z=>cM a z,by
   have hc:Continuous (fun z:spectrum ℂ U=>
        1/2-(cN U hU a ha z).im/Real.pi):=by
    exact continuous_const.sub
        ((Complex.continuous_im.comp (cN U hU a ha).continuous).div_const _)
   simpa[cN,cM,Complex.log_im,sub_eq_add_neg,neg_div]
    using hc⟩
@[simp] lemma tM {X : Type*} [TopologicalSpace X] :
  aV (1:C(X,ℝ))=1:=by ext;simp[aV]
lemma cu(U:ab H)[IsStarNormal U](ξ:H):
  ∫_z:spectrum ℂ U,(1:ℝ)∂aq U ξ=(bL ξ 1).re:=by
 simpa using bn U ξ (1:C(spectrum ℂ U,ℝ))
lemma kC (U:ab H)(hU:U∈unitary (ab H))
  (ξ:H){a:ℂ}(ha: ‖a‖ <1):
  let _:=isStarNormal_of_mem_unitary hU
  bt (bL ξ) a U=
   ∫z:spectrum ℂ U,cM a z∂aq U ξ:=by
 let hN:=isStarNormal_of_mem_unitary hU
 have hi:=cD U ξ (cN U hU a ha)
 have he:(fun z:spectrum ℂ U=>cM a z)=
   (fun z=>1/2-(cN U hU a ha z).im/Real.pi):=by
  funext z
  simp[cN,cM,Complex.log_im,sub_eq_add_neg,neg_div]
 have vY:Integrable (fun z=>(cN U hU a ha z).im) (aq U ξ):=
  Complex.imCLM.integrable_comp hi
 have v5:(∫_z:spectrum ℂ U,(1/2:ℝ)∂aq U ξ)=
   (bL ξ 1).re/2:=by
  rw[integral_div,cu]
 change bt (bL ξ) a U=_
 rw[he,integral_sub (integrable_const _) (vY.div_const _),v5,integral_div]
 have tN:=Complex.imCLM.integral_comp_comm hi
 change(∫z,(cN U hU a ha z).im∂aq U ξ)=_ at tN
 rw[tN,fQ]
 exact congrArg (fun z:ℂ=>(bL ξ 1).re/2-z.im/Real.pi)
  (ga U hU (bL ξ) ha)
lemma gb(U:ab H)(hU:U∈unitary (ab H))
  (ξ:H):
  let _:=isStarNormal_of_mem_unitary hU
  Tendsto (fun n=>bt (bL ξ) (bU (gM n)) U)
   atTop (𝓝 (aH U ξ)):=by
 let hN:=isStarNormal_of_mem_unitary hU
 have he (n:ℕ):=kC U hU ξ (bg n)
 simp_rw[he]
 apply tendsto_integral_of_dominated_convergence (fun _=>1)
 ·intro n
  exact(pD U hU _ (bg n)).continuous.aestronglyMeasurable
 ·exact integrable_const _
 ·intro n
  apply Filter.Eventually.of_forall
  intro z
  have hz:=CStarRing.norm_of_mem_unitary
   (spectrum_subset_unitary_of_mem_unitary hU z.property)
  rw[Real.norm_eq_abs,abs_of_nonneg
   ((gC (bg n) hz.le).1)]
  exact(gC (bg n) hz.le).2
 ·apply Filter.Eventually.of_forall
  intro z
  exact gN (CStarRing.norm_of_mem_unitary
   (spectrum_subset_unitary_of_mem_unitary hU z.property))
end al
end bX
namespace bX
section
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
namespace bf
variable{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
abbrev ab:=H→L[ℂ] H
def aZ(S:Set (ab (H:=H))):StarSubalgebra ℂ (ab (H:=H)):=
 StarSubalgebra.centralizer ℂ S
instance(S:Set (ab (H:=H))):IsClosed (aZ S:Set (ab (H:=H))):=
 Set.isClosed_centralizer _
def qD(S:Set (ab (H:=H))):aZ S→L[ℂ] ab (H:=H):=
 (aZ S).toSubalgebra.toSubmodule.subtypeL
local instance:ContinuousFunctionalCalculus ℝ (ab (H:=H)) IsSelfAdjoint:=
 IsSelfAdjoint.instContinuousFunctionalCalculus
lemma tO(S:Set (ab (H:=H))){X:ab (H:=H)}
  (hX:X∈aZ S):CFC.sqrt X∈aZ S:=by
 rw[aZ,StarSubalgebra.mem_centralizer_iff]at hX⊢
 intro R hR
 obtain⟨fZ,f0⟩:=hX R hR
 exact⟨((show Commute X R from fZ.symm).cfcₙ_nnreal NNReal.sqrt).eq.symm,
  ((show Commute X (star R)from f0.symm).cfcₙ_nnreal NNReal.sqrt).eq.symm⟩
instance uC (S:Set (ab (H:=H))):StarOrderedRing (aZ S):=by
 apply StarOrderedRing.of_le_iff
 intro X Y
 constructor
 ·intro h
  change(X:ab (H:=H))≤(Y:ab (H:=H))at h
  have hD:0≤((Y:ab (H:=H))-(X:ab (H:=H))):=sub_nonneg.mpr h
  let Q:aZ S:=⟨CFC.sqrt ((Y:ab (H:=H))-(X:ab (H:=H))),
   tO S ((aZ S).sub_mem Y.property X.property)⟩
  refine⟨Q, ?_⟩
  apply Subtype.ext
  change(Y:ab (H:=H))=(X:ab (H:=H))+
   star (CFC.sqrt ((Y:ab (H:=H))-(X:ab (H:=H))))*CFC.sqrt ((Y:ab (H:=H))-(X:ab (H:=H)))
  rw[(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq,
   CFC.sqrt_mul_sqrt_self _ hD]
  abel
 ·rintro⟨Q,rfl⟩
  change(X:ab (H:=H))≤(X:ab (H:=H))+star (Q:ab (H:=H))*(Q:ab (H:=H))
  exact le_add_of_nonneg_right (star_mul_self_nonneg _)
@[simp] lemma ta (S : Set (ab (H := H))) (X : aZ S) :
  qD S X=(X:ab (H:=H)):=rfl
lemma ck(S:Set (ab (H:=H)))(X:aZ S):
  X∈unitary (aZ S)↔(X:ab (H:=H))∈unitary (ab (H:=H)):=by
 simp only[Unitary.mem_iff]
 constructor
 ·rintro⟨fZ,f0⟩
  exact⟨congrArg Subtype.val fZ,congrArg Subtype.val f0⟩
 ·rintro⟨fZ,f0⟩
  exact⟨Subtype.ext fZ,Subtype.ext f0⟩
end bf
namespace al
open aX cx
variable{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
variable{ι:Type*}[Fintype ι]
def br(ξ:ι→H):ab H→L[ℂ] ℂ:=∑j,bL (ξ j)
omit [CompleteSpace H]in
@[simp] lemma cC (ξ : ι → H) (T : ab H) :
  br ξ T=∑j,bL (ξ j) T:=by simp[br]
def bs (U:ab H)[IsStarNormal U](ξ:ι→H):ℝ:=
 ∑j,aH U (ξ j)
lemma kD(U:ab H)(hU:U∈unitary (ab H))
  (ξ:ι→H){a:ℂ}(ha: ‖a‖ <1):
  bt (br ξ) a U=∑j,bt (bL (ξ j)) a U:=by
 let hN:=isStarNormal_of_mem_unitary hU
 simp_rw[bt,ga U hU _ ha,cC]
 simp only[Complex.re_sum,Complex.im_sum,Finset.sum_div,Finset.sum_sub_distrib]
lemma b5(U:ab H)(hU:U∈unitary (ab H))
  (ξ:ι→H):
  let _:=isStarNormal_of_mem_unitary hU
  Tendsto (fun n=>bt (br ξ) (bU (gM n)) U)
   atTop (𝓝 (bs U ξ)):=by
 let hN:=isStarNormal_of_mem_unitary hU
 simp_rw[kD U hU ξ (bg _)]
 exact tendsto_finsetSum _ (fun j _=>gb U hU (ξ j))
lemma iD(ξ:ι→H)(T:ab H):
  0≤(br ξ (star T*T)).re:=by
 rw[cC,Complex.re_sum]
 apply Finset.sum_nonneg
 intro j _
 change 0≤(inner ℂ (ξ j) (star T (T (ξ j)))).re
 rw[ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
 change 0≤RCLike.re (inner ℂ (T (ξ j)) (T (ξ j)))
 rw[inner_self_eq_norm_sq]
 positivity
lemma pE(ξ:ι→H)(T:ab H):
  br ξ (star T)=star (br ξ T):=by
 simp only[cC,star_sum]
 exact Finset.sum_congr rfl (fun j _=>k9 (ξ j) T)
end al
namespace bf
open aX al cx
variable{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
variable{ι:Type*}[Fintype ι]
def trace(S:Set (ab (H:=H)))(ξ:ι→H):aZ S→L[ℂ] ℂ:=
 (br ξ).comp (qD S)
@[simp] lemma ej (S : Set (ab (H := H))) (ξ : ι → H) (X : aZ S) :
  trace S ξ X=br ξ (X:ab (H:=H)):=rfl
lemma mF(S:Set (ab (H:=H)))(ξ:ι→H)
  (a:ℂ)(X:aZ S):
  f8 (trace S ξ) a X=f8 (br ξ) a (X:ab (H:=H)):=by
 unfold f8
 apply tsum_congr
 intro n
 simp
lemma kE(S:Set (ab (H:=H)))(ξ:ι→H)
  (a:ℂ)(X:aZ S):
  bt (trace S ξ) a X=bt (br ξ) a (X:ab (H:=H)):=by
 simp[bt,mF]
lemma i5(S:Set (ab (H:=H)))(U:aZ S)
  (hU:U∈unitary (aZ S)):
  let _:=isStarNormal_of_mem_unitary ((ck S U).mp hU)
  ∃B:aZ S,0≤B∧NormedSpace.exp (a3 B)=U∧
   ∀ξ:H,(bL ξ (B:ab (H:=H))).re=aH (U:ab (H:=H)) ξ:=by
 have xw:=(ck S U).mp hU
 obtain⟨B,hB,_,_,s0,tP,qu⟩:=f6 (U:ab (H:=H)) xw
 have xx:B∈aZ S:=by
  rw[aZ,StarSubalgebra.mem_centralizer_iff]
  intro R hR
  have hu:=(StarSubalgebra.mem_centralizer_iff ℂ).mp U.property R hR
  have hv:=(StarSubalgebra.mem_centralizer_iff ℂ).mp (star_mem U.property) R hR
  exact⟨(qu R hu.1.symm hv.1.symm).eq.symm,
   (qu (star R) hu.2.symm hv.2.symm).eq.symm⟩
 let Bs:aZ S:=⟨B,xx⟩
 refine⟨Bs,hB, ?_,tP⟩
 apply Subtype.ext
 let:NormedAlgebra ℚ (ab (H:=H)):=NormedAlgebra.restrictScalars ℚ ℂ (ab (H:=H))
 let:NormedAlgebra ℚ (aZ S):=NormedAlgebra.restrictScalars ℚ ℂ (aZ S)
 rw[show((NormedSpace.exp (a3 Bs):aZ S):ab (H:=H))=
   NormedSpace.exp (a3 (Bs:ab (H:=H))) by
  exact NormedSpace.map_exp (aZ S).subtype continuous_subtype_val (a3 Bs)]
 convert s0 using 1
 simp[a3,Bs]
lemma nk[Nontrivial H](S:Set (ab (H:=H)))(ξ:ι→H)
  (ht:∀X Y:aZ S,trace S ξ (X*Y)=trace S ξ (Y*X))
  (U V:aZ S)(hU:U∈unitary (aZ S))(hV:V∈unitary (aZ S)):
  let _:=isStarNormal_of_mem_unitary ((ck S U).mp hU)
  let _:=isStarNormal_of_mem_unitary ((ck S V).mp hV)
  let _:=isStarNormal_of_mem_unitary ((ck S (U*V)).mp ((unitary _).mul_mem hU hV))
  bs ((U*V:aZ S):ab (H:=H)) ξ≤
   bs (U:ab (H:=H)) ξ+bs (V:ab (H:=H)) ξ:=by
 have xw:=(ck S U).mp hU
 have y3:=(ck S V).mp hV
 have xy:=(ck S (U*V)).mp ((unitary _).mul_mem hU hV)
 let hVN:=isStarNormal_of_mem_unitary y3
 obtain⟨B,hB,y4,tP⟩:=i5 S V hV
 have va:(trace S ξ B).re=bs (V:ab (H:=H)) ξ:=by
  simp only[ej,cC,Complex.re_sum,tP,bs]
 have hp (X:aZ S):0≤(trace S ξ (star X*X)).re:=
  iD ξ (X:ab (H:=H))
 have hs (X:aZ S):trace S ξ (star X)=star (trace S ξ X):=
  pE ξ (X:ab (H:=H))
 have nO (n:ℕ):=j3 (trace S ξ) ht hp hs hU hB
  (bg n)
 simp only[y4,va,kE]at nO
 exact le_of_tendsto_of_tendsto
  (b5 _ xy ξ)
  ((b5 _ xw ξ).add tendsto_const_nhds)
  (Filter.Eventually.of_forall nO)
end bf
end
end bX
namespace bX.al
section
def ai(x:ℝ):ℂ:=Complex.exp ((2*Real.pi*x:ℝ)*Complex.I)
@[simp] lemma eD:ai 0=1:=by simp[ai]
@[simp] lemma eY (x y : ℝ) :
  ai (x+y)=ai x*ai y:=by
 simp only[ai,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
@[simp] lemma dw (x : ℝ) : star (ai x) = ai (-x) := by
 unfold ai
 rw[Complex.star_def,←Complex.exp_conj]
 congr 1
 simp only[map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,
  mul_neg,neg_mul]
lemma ay(x:ℝ):ai x∈unitary ℂ:=by
 rw[Unitary.mem_iff]
 simp only[dw,←eY,neg_add_cancel,add_neg_cancel,
  eD,and_self]
end
end bX.al
namespace bX
namespace al
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
section
variable{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
lemma eZ(U:ab H)[hN:IsStarNormal U]
  (f:C(spectrum ℂ U,ℂ))(hf:cfcHom hN f∈unitary (ab H))(ξ:H):
  let _:=isStarNormal_of_mem_unitary hf
  aH (cfcHom hN f) ξ=∫z,phase (f z)∂aq U ξ:=by
 let V:=cfcHom hN f
 let _:=isStarNormal_of_mem_unitary hf
 let f':C(spectrum ℂ U,spectrum ℂ V):=
  ⟨fun z=>⟨f z,by
    rw[show spectrum ℂ V=Set.range f from cfcHom_map_spectrum hN f]
    exact Set.mem_range_self z⟩,
    continuous_induced_rng.mpr f.continuous⟩
 have he (n:ℕ):
   (∫z,cj V hf n z∂aq V ξ)=
     ∫z,cj V hf n (f' z)∂aq U ξ:=by
  change _=∫z,((cj V hf n).comp f') z∂aq U ξ
  rw[bn,bn]
  have hh:=cfcHom_comp hN f f' (fun _=>rfl) (aV (cj V hf n))
  exact congrArg (fun T:ab H=>(inner ℂ ξ (T ξ)).re) hh.symm
 have ht:Tendsto
   (fun n=>∫z,cj V hf n (f' z)∂aq U ξ)
   atTop (𝓝 (∫z,phase (f z)∂aq U ξ)):=by
  apply tendsto_integral_of_dominated_convergence (fun _=>1)
  ·intro n
   exact((cj V hf n).continuous.comp f'.continuous).aestronglyMeasurable
  ·exact integrable_const _
  ·intro n
   filter_upwards []with z
   rw[Real.norm_eq_abs,abs_of_nonneg (dS V hf n (f' z))]
   exact dT V hf n (f' z)
  ·exact Eventually.of_forall fun z=>eC V hf (f' z)
 exact tendsto_nhds_unique (dY V hf ξ)
  (by simpa only[he]using ht)
lemma nR(U:ab H)(hU:U∈unitary (ab H))(ξ:H):
  let _:=isStarNormal_of_mem_unitary hU
  let _:=isStarNormal_of_mem_unitary (Unitary.star_mem hU)
  aH (star U) ξ=∫z,phase (star (z:ℂ))∂aq U ξ:=by
 let hN:=isStarNormal_of_mem_unitary hU
 let f:C(spectrum ℂ U,ℂ):=star ((ContinuousMap.id ℂ).restrict (spectrum ℂ U))
 have hf:cfcHom hN f=star U:=by
  dsimp[f]
  rw[map_star,cfcHom_id]
 have hu:cfcHom hN f∈unitary (ab H):=hf▸Unitary.star_mem hU
 simpa only[hf,f,ContinuousMap.star_apply,ContinuousMap.restrict_apply,
  ContinuousMap.id_apply]using eZ U f hu ξ
lemma oC (U:ab H)(hU:U∈unitary (ab H))(n:ℕ)(ξ:H):
  let _:=isStarNormal_of_mem_unitary hU
  let _:=isStarNormal_of_mem_unitary (pow_mem hU n)
  aH (U^n) ξ=∫z,phase ((z:ℂ)^n)∂aq U ξ:=by
 let hN:=isStarNormal_of_mem_unitary hU
 let f:C(spectrum ℂ U,ℂ):=((ContinuousMap.id ℂ).restrict (spectrum ℂ U))^n
 have hf:cfcHom hN f=U^n:=by
  dsimp[f]
  rw[map_pow,cfcHom_id]
 have hu:cfcHom hN f∈unitary (ab H):=hf▸pow_mem hU n
 simpa only[hf,f,ContinuousMap.pow_apply,ContinuousMap.restrict_apply,
  ContinuousMap.id_apply]using eZ U f hu ξ
end
lemma lb{z:ℂ}(hz: ‖z‖ =1)(x:ℝ):
  phase (ai x*z)=Int.fract (x+phase z):=by
 conv_lhs=>rw[←lC hz]
 change phase (ai x*ai (phase z))=_
 rw[←eY]
 exact ch _
lemma sw{z:ℂ}(hz: ‖z‖ =1):phase (star z)=Int.fract (-phase z):=by
 conv_lhs=>rw[←lC hz]
 change phase (star (ai (phase z)))=_
 rw[dw]
 exact ch _
lemma kF{z:ℂ}(hz: ‖z‖ =1):
  phase z+phase (star z)≤1:=by
 rw[sw hz]
 simpa only[Int.fract_eq_self.mpr ⟨cK z,ct z⟩,add_neg_cancel,Int.fract_zero,zero_add]using
  Int.fract_add_fract_le (phase z) (-phase z)
lemma j4{ι:Type*}{l:Filter ι}{a:ι→ℝ}
  (ha:Tendsto a l (𝓝 0))(vD:∀ᶠ i in l,0≤a i)
  {z:ℂ}(hz: ‖z‖ =1):
  Tendsto (fun i=>phase (ai (a i)*z)) l (𝓝 (phase z)):=by
 have ht:Tendsto (fun i=>a i+phase z) l (𝓝 (phase z)):=by
  simpa only[zero_add]using ha.add_const (phase z)
 have he:(fun i=>phase (ai (a i)*z))=ᶠ[l]
   (fun i=>a i+phase z):=by
  filter_upwards [vD,ht.eventually (gt_mem_nhds (ct z))]with i hi wu
  rw[lb hz,Int.fract_eq_self.mpr ⟨add_nonneg hi (cK z),wu⟩]
 exact ht.congr' he.symm
variable{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
lemma gd(U:ab H)(hU:U∈unitary (ab H))
  (x:ℝ)(ξ:H):
  let _:=isStarNormal_of_mem_unitary hU
  let _:=isStarNormal_of_mem_unitary (Unitary.smul_mem ⟨ai x,
   ay x⟩ hU)
  aH (ai x•U) ξ=
   ∫z,phase (ai x*(z:ℂ))∂aq U ξ:=by
 let hN:=isStarNormal_of_mem_unitary hU
 let f:C(spectrum ℂ U,ℂ):=ai x•
  (ContinuousMap.id ℂ).restrict (spectrum ℂ U)
 have hf:cfcHom hN f=ai x•U:=by
  dsimp[f]
  rw[map_smul,cfcHom_id]
 have hu:cfcHom hN f∈unitary (ab H):=by
  rw[hf]
  exact Unitary.smul_mem ⟨ai x,ay x⟩ hU
 simpa only[hf,f,ContinuousMap.smul_apply,ContinuousMap.restrict_apply,
  ContinuousMap.id_apply,smul_eq_mul]using eZ U f hu ξ
lemma gq(U:ab H)(hU:U∈unitary (ab H))
  (ξ:H){a:ℕ→ℝ}(ha:Tendsto a atTop (𝓝 0))(vD:∀n,0≤a n):
  let _:=isStarNormal_of_mem_unitary hU
  let _:=fun n=>isStarNormal_of_mem_unitary (Unitary.smul_mem
   ⟨ai (a n),ay (a n)⟩ hU)
  Tendsto (fun n=>aH (ai (a n)•U) ξ) atTop (𝓝 (aH U ξ)):=by
 let _:=isStarNormal_of_mem_unitary hU
 simp_rw[gd U hU]
 apply tendsto_integral_of_dominated_convergence (fun _=>1)
 ·intro n
  exact(dF.comp ((continuous_const.mul continuous_subtype_val).measurable)).aestronglyMeasurable
 ·exact integrable_const _
 ·intro n
  filter_upwards []with z
  rw[Real.norm_eq_abs,abs_of_nonneg (cK _)]
  exact(ct _).le
 ·filter_upwards []with z
  exact j4 ha (Eventually.of_forall vD)
   (CStarRing.norm_of_mem_unitary (spectrum_subset_unitary_of_mem_unitary hU z.property))
end al
end bX
namespace bX
namespace al
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
section
lemma nS(d:ℕ):
  (∑j:Fin d,(j.val:ℝ))=(d:ℝ)*((d:ℝ)-1)/2:=by
 induction d with
 | zero=>simp
 | succ d ih=>
  rw[Fin.sum_univ_castSucc]
  simp only[Fin.val_castSucc,Fin.val_last,ih,Nat.cast_add,Nat.cast_one]
  ring
lemma pF (d : ℕ) (hd : 0 < d) (x : ℝ) (hx : 0 ≤ x ∧ x < 1) :
  (∑j:Fin d,Int.fract (x+(j.val:ℝ)/d))=
    ((d:ℝ)-1)/2+Int.fract ((d:ℝ)*x):=by
 let:NeZero d:=⟨Nat.ne_of_gt hd⟩
 have wv:0<(d:ℝ):=by exact_mod_cast hd
 have gG:0≤(d:ℝ)*x:=mul_nonneg wv.le hx.1
 let q:Fin d:=⟨⌊(d:ℝ)*x⌋₊,by
  apply(Nat.floor_lt gG).mpr
  nlinarith⟩
 let r:ℝ:=Int.fract ((d:ℝ)*x)
 have y5:0≤r:=Int.fract_nonneg _
 have hr1:r<1:=Int.fract_lt_one _
 have hqr:(q.val:ℝ)+r=(d:ℝ)*x:=by
  dsimp[q,r]
  rw[natCast_floor_eq_intCast_floor gG,Int.floor_add_fract]
 have v7 (j : Fin d) :
   Int.fract (x+(j.val:ℝ)/d)=(r+((q+j).val:ℝ))/d:=by
  let a:ℕ:=(q.val+j.val)/d
  apply Int.fract_eq_iff.mpr
  refine⟨div_nonneg (add_nonneg y5 (Nat.cast_nonneg _)) wv.le, ?_,
   (a:ℤ), ?_⟩
  ·apply(div_lt_one wv).mpr
   have y6:((q+j).val:ℝ)+1≤d:=by
    exact_mod_cast Nat.succ_le_of_lt (q+j).isLt
   linarith
  ·change x+(j.val:ℝ)/d-(r+((q+j).val:ℝ))/d=(a:ℝ)
   have hm:(q+j).val+d*a=q.val+j.val:=
    Nat.mod_add_div _ _
   have hmR:((q+j).val:ℝ)+(d:ℝ)*(a:ℝ)=
          (q.val:ℝ)+j.val:=by exact_mod_cast hm
   apply(mul_right_inj' wv.ne').mp
   field_simp
   nlinarith
 simp_rw[v7]
 rw[←Finset.sum_div,Finset.sum_add_distrib]
 have he:(∑j:Fin d,((q+j).val:ℝ))=∑j:Fin d,(j.val:ℝ):=
  Equiv.sum_comp (Equiv.addLeft q) (fun j:Fin d=>(j.val:ℝ))
 rw[he,nS]
 simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
 dsimp[r]
 field_simp
 ring
@[simp] lemma ft (x : ℝ) (d : ℕ) :
  ai ((d:ℝ)*x)=ai x^d:=by
 unfold ai
 rw[←Complex.exp_nat_mul]
 congr 1
 push_cast
 ring
lemma s3{z:ℂ}(hz: ‖z‖ =1)(d:ℕ):
  phase (z^d)=Int.fract ((d:ℝ)*phase z):=by
 conv_lhs=>rw[←lC hz]
 change phase (ai (phase z)^d)=_
 rw[←ft]
 exact ch _
lemma pG{z:ℂ}(hz: ‖z‖ =1)(d:ℕ)(hd:0<d):
  (∑j:Fin d,phase (ai ((j.val:ℝ)/d)*z))=
    ((d:ℝ)-1)/2+phase (z^d):=by
 simp_rw[lb hz,add_comm ((_:ℝ)/d) (phase z)]
 rw[pF d hd (phase z) ⟨cK z,ct z⟩,s3 hz]
variable{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
lemma ld(U:ab H)(hU:U∈unitary (ab H))
  (d:ℕ)(hd:0<d)(ξ:H):
  let _:=isStarNormal_of_mem_unitary hU
  let _:=isStarNormal_of_mem_unitary (pow_mem hU d)
  let _:=fun j:Fin d=>isStarNormal_of_mem_unitary
   (Unitary.smul_mem ⟨ai ((j.val:ℝ)/d),ay _⟩ hU)
  (∑j:Fin d,aH (ai ((j.val:ℝ)/d)•U) ξ)=
    ((d:ℝ)-1)/2* ‖ξ‖^2+aH (U^d) ξ:=by
 let _:=isStarNormal_of_mem_unitary hU
 let _:=isStarNormal_of_mem_unitary (pow_mem hU d)
 change(∑j:Fin d,aH (ai ((j.val:ℝ)/d)•U) ξ)=_
 simp_rw[gd U hU]
 have hi (j:Fin d):Integrable
   (fun z:spectrum ℂ U=>phase (ai ((j.val:ℝ)/d)*z))
   (aq U ξ):=by
  apply Integrable.mono' (integrable_const (1:ℝ))
   (dF.comp ((continuous_const.mul continuous_subtype_val).measurable)).aestronglyMeasurable
  filter_upwards []with z
  change |phase _| ≤1
  rw[abs_of_nonneg (cK _)]
  exact(ct _).le
 rw[←integral_finsetSum _ (fun j _=>hi j)]
 have hp:Integrable (fun z:spectrum ℂ U=>phase ((z:ℂ)^d)) (aq U ξ):=by
  apply Integrable.mono' (integrable_const (1:ℝ))
   (dF.comp (continuous_subtype_val.pow d).measurable).aestronglyMeasurable
  filter_upwards []with z
  change |phase _| ≤1
  rw[abs_of_nonneg (cK _)]
  exact(ct _).le
 have he (z:spectrum ℂ U):=pG (CStarRing.norm_of_mem_unitary
  (spectrum_subset_unitary_of_mem_unitary hU z.property)) d hd
 simp_rw[he]
 rw[integral_add (integrable_const _) hp,oC U hU]
 congr 1
 have hm:(∫_z:spectrum ℂ U,(1:ℝ)∂aq U ξ)= ‖ξ‖^2:=by
  rw[cu,de]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) ξ
 rw[←hm,←integral_const_mul]
 simp only[mul_one]
end
open aX cx
variable{H K:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H][NormedAddCommGroup K][InnerProductSpace ℂ K][CompleteSpace K]{ι κ:Type*}[Fintype ι][Fintype κ]
lemma cv
  (U:ab H)(V:ab K)
  (hU:U∈unitary (ab H))(hV:V∈unitary (ab K))
  (ξ:ι→H)(η:κ→K)
  (hm:∀n:ℕ,br ξ (U^n)=br η (V^n)):
  let _:=isStarNormal_of_mem_unitary hU
  let _:=isStarNormal_of_mem_unitary hV
  bs U ξ=bs V η:=by
 let _:=isStarNormal_of_mem_unitary hU
 let _:=isStarNormal_of_mem_unitary hV
 have hs (a:ℂ):bt (br ξ) a U=bt (br η) a V:=by
  have uD:=hm 0
  simp only[pow_zero]at uD
  unfold bt f8
  rw[uD]
  simp_rw[hm]
 exact tendsto_nhds_unique (b5 U hU ξ)
  (by simpa only[hs]using b5 V hV η)
end al
end bX
namespace bX
namespace aG
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
variable{α β γ:Type*}
lemma lf(e:α≃β)(f:ℓ²(α,ℂ)):
  Memℓp (fun j=>f (e.symm j)) 2:=by
 apply memℓp_gen
 exact(e.symm.summable_iff).2 ((lp.memℓp f).summable (by norm_num))
def l5(e:α≃β):ℓ²(α,ℂ)≃ₗ[ℂ] ℓ²(β,ℂ) where
 toFun f:=⟨fun j=>f (e.symm j),lf e f⟩
 invFun f:=⟨fun i=>f (e i),lf e.symm f⟩
 left_inv f:=by ext i;simp
 right_inv f:=by ext i;simp
 map_add' f g:=rfl
 map_smul' c f:=rfl
@[simp] lemma lP (e : α ≃ β) (f : ℓ²(α, ℂ)) (j : β) :
  l5 e f j=f (e.symm j):=rfl
def reindex(e:α≃β):ℓ²(α,ℂ)≃ₗᵢ[ℂ] ℓ²(β,ℂ):=
 (l5 e).isometryOfInner (by
   intro f g
   simp only[lp.inner_eq_tsum,lP]
   exact e.symm.tsum_eq (fun i=>inner ℂ (f i) (g i)))
@[simp] lemma reindex_apply (e : α ≃ β) (f : ℓ²(α, ℂ)) (j : β) :
  reindex e f j=f (e.symm j):=rfl
@[simp] lemma j5(e:α≃β):(reindex e).symm=reindex e.symm:=by
 ext f j
 rfl
def delta(i:α):ℓ²(α,ℂ):=by classical exact lp.single 2 i 1
@[simp] lemma i6 (e : α ≃ β) (i : α) :
  reindex e (delta i)=delta (e i):=by
 classical
 ext j
 simp[reindex_apply,delta,Pi.single_apply,Equiv.symm_apply_eq]
@[simp] lemma c2 (i : α) (f : ℓ²(α, ℂ)) :
  inner ℂ (delta i) f=f i:=by
 classical
 simpa[delta]using lp.inner_single_left (𝕜:=ℂ) i (1:ℂ) f
@[simp] lemma iP (i : α) (f : ℓ²(α, ℂ)) :
  inner ℂ f (delta i)=star (f i):=by
 classical
 simpa[delta]using lp.inner_single_right (𝕜:=ℂ) i (1:ℂ) f
variable{A:Type*}[Group A]
def left(a:A):ℓ²(A,ℂ)≃ₗᵢ[ℂ] ℓ²(A,ℂ):=reindex (Equiv.mulLeft a)
def right(a:A):ℓ²(A,ℂ)≃ₗᵢ[ℂ] ℓ²(A,ℂ):=reindex (Equiv.mulRight a⁻¹)
@[simp] lemma vb (a : A) (f : ℓ²(A, ℂ)) (x : A) :
  left a f x=f (a⁻¹*x):=rfl
@[simp] lemma oc (a : A) (f : ℓ²(A, ℂ)) (x : A) :
  right a f x=f (x*a):=by simp[right]
@[simp] lemma sx(a x:A):left a (delta x)=delta (a*x):=
 i6 (Equiv.mulLeft a) x
@[simp] lemma rV(a x:A):right a (delta x)=delta (x*a⁻¹):=
 i6 (Equiv.mulRight a⁻¹) x
@[simp] lemma v8 (a b : A) (f : ℓ²(A, ℂ)) :
  left (a*b) f=left a (left b f):=by ext x;simp[mul_assoc]
lemma sy(a b:A)(f:ℓ²(A,ℂ)):
  left a (right b f)=right b (left a f):=by ext x;simp[mul_assoc]
abbrev ab (A:Type*):=ℓ²(A,ℂ)→L[ℂ] ℓ²(A,ℂ)
def aN(T:ab A):Prop:=
 ∀a:A,Commute T (right a:ab A)
lemma lg{T:ab A}(hT:aN T)(y:A):
  T (delta y)=right y⁻¹ (T (delta 1)):=by
 have h:=DFunLike.congr_fun (hT y⁻¹).eq (delta 1)
 simpa using h
def trace:ab A→L[ℂ] ℂ:=
 (innerSL ℂ (delta 1)).comp (ContinuousLinearMap.apply ℂ (ℓ²(A,ℂ)) (delta 1))
@[simp] lemma ej (T : ab A) :
  trace T=inner ℂ (delta 1) (T (delta 1)):=rfl
lemma lh{T:ab A}(hT:aN T)
  (h:T (delta 1)=0):T=0:=by
 classical
 apply lp.ext_continuousLinearMap (by norm_num:(2:ENNReal)≠⊤)
 intro i
 apply ContinuousLinearMap.ext
 intro c
 simp only[ContinuousLinearMap.comp_apply,lp.singleContinuousLinearMap_apply,
  zero_apply]
 have hi:T (delta i)=0:=by
  rw[lg hT,h,map_zero]
 have hc:lp.single 2 i c=c•delta i:=by
  simp[delta,←lp.single_smul]
 rw[hc,map_smul,hi,smul_zero]
lemma fA{T:ab A}(hT:aN T):
  trace (star T*T)=0↔T=0:=by
 constructor
 ·intro h
  apply lh hT
  apply(inner_self_eq_zero (𝕜:=ℂ)).mp
  rw[ej]at h
  change inner ℂ (delta 1) (star T (T (delta 1)))=0 at h
  rwa[ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]at h
 ·rintro rfl
  simp
local instance:ContinuousFunctionalCalculus ℝ (ab A) IsSelfAdjoint:=
 IsSelfAdjoint.instContinuousFunctionalCalculus (A:=ab A)
lemma aN.sqrt{T:ab A}(hT:aN T):
  aN (CFC.sqrt T):=by
 intro a
 exact(hT a).cfcₙ_nnreal NNReal.sqrt
lemma gO{T:ab A}(hT:aN T)
  (m8:0≤T):trace T=0↔T=0:=by
 have hs:star (CFC.sqrt T)=CFC.sqrt T:=
  (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T)).star_eq
 constructor
 ·intro ht
  have hz:trace (star (CFC.sqrt T)*CFC.sqrt T)=0:=by
   rwa[hs,CFC.sqrt_mul_sqrt_self T m8]
  have tK:=(fA hT.sqrt).mp hz
  exact(CFC.sqrt_eq_zero_iff T m8).mp tK
 ·rintro rfl
  simp
end aG
end bX
namespace bX
namespace ak
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
section
open aG
variable{D A:Type*}[Group A]
abbrev h9 (D A:Type*):=ℓ²(D×A,ℂ)
abbrev ab (D A:Type*):=h9 D A→L[ℂ] h9 D A
def right(a:A):h9 D A≃ₗᵢ[ℂ] h9 D A:=
 reindex (Equiv.prodCongr (Equiv.refl D) (Equiv.mulRight a⁻¹))
@[simp] lemma oc (a : A) (f : h9 D A) (j : D) (x : A) :
  right a f (j,x)=f (j,x*a):=by simp[right]
@[simp] lemma rV (a x : A) (j : D) :
  right a (delta (j,x))=delta (j,x*a⁻¹):=by simp[right]
@[simp] lemma sA (a : A) :
  star (right (D:=D) a:ab D A)=(right (D:=D) a⁻¹:ab D A):=by
 rw[ContinuousLinearMap.star_eq_adjoint,LinearIsometryEquiv.adjoint_eq_symm]
 ext f ⟨j,x⟩
 simp[right,j5,reindex_apply]
def aN(T:ab D A):Prop:=∀a:A,Commute T (right (D:=D) a:ab D A)
lemma mG{T:ab D A}(hT:aN T)
  (i j:D)(x y:A):T (delta (j,y)) (i,x)=T (delta (j,1)) (i,x*y⁻¹):=by
 have he:T (delta (j,y))=right y⁻¹ (T (delta (j,1))):=by
  have h:=DFunLike.congr_fun (hT y⁻¹).eq (delta (j,1))
  simpa using h
 rw[he,oc]
lemma jw{T:ab D A}(hT:aN T)
  (i j:D)(x:A):
  star (star T (delta (i,1)) (j,x))=T (delta (j,1)) (i,x⁻¹):=by
 calc
  star (star T (delta (i,1)) (j,x))=
    inner ℂ (star T (delta (i,1))) (delta (j,x)):=
   (iP _ _).symm
  _=inner ℂ (delta (i,1)) (T (delta (j,x))):=by
   rw[ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  _=T (delta (j,x)) (i,1):=c2 _ _
  _=T (delta (j,1)) (i,x⁻¹):=by simpa using mG hT i j 1 x
variable[Fintype D]
def trace:ab D A→L[ℂ] ℂ:=
 ∑i:D,(innerSL ℂ (delta (i,(1:A)))).comp
  (ContinuousLinearMap.apply ℂ (h9 D A) (delta (i,1)))
@[simp] lemma ej (T : ab D A) :
  trace T=∑i:D,inner ℂ (delta (i,1)) (T (delta (i,1))):=by simp[trace]
@[simp] lemma lj (T : ab D A) :
  trace T=∑i:D,T (delta (i,1)) (i,1):=by simp
@[simp] lemma s4:trace (1:ab D A)=Fintype.card D:=by
 classical
 simp[delta]
omit [Fintype D]in
lemma gf{S T:ab D A}(hS:aN S)(i:D):
  Summable (fun p:D×A=>S (delta (p.1,1)) (i,p.2⁻¹)*T (delta (i,1)) p):=by
 have h:=lp.summable_inner (𝕜:=ℂ) (star S (delta (i,1))) (T (delta (i,1)))
 apply h.congr
 rintro⟨j,x⟩
 rw[RCLike.inner_apply,mul_comm]
 change star (star S (delta (i,1)) (j,x))*_=_
 rw[jw hS]
lemma fK{S T:ab D A}(hS:aN S):
  trace (S*T)=∑i:D,∑j:D,∑' x:A,
   S (delta (j,1)) (i,x⁻¹)*T (delta (i,1)) (j,x):=by
 rw[ej]
 apply Finset.sum_congr rfl
 intro i _
 change inner ℂ (delta (i,1)) (S (T (delta (i,1))))=_
 rw[←ContinuousLinearMap.adjoint_inner_left,lp.inner_eq_tsum]
 simp only[←ContinuousLinearMap.star_eq_adjoint]
 have he:(∑' p:D×A,inner ℂ (star S (delta (i,1)) p) (T (delta (i,1)) p))=
   ∑' p:D×A,S (delta (p.1,1)) (i,p.2⁻¹)*T (delta (i,1)) p:=by
  apply tsum_congr
  rintro⟨j,x⟩
  rw[RCLike.inner_apply,mul_comm]
  change star (star S (delta (i,1)) (j,x))*_=_
  rw[jw hS]
 rw[he,(gf hS i).tsum_prod,tsum_fintype]
lemma trace_mul_comm{S T:ab D A}(hS:aN S)(hT:aN T):
  trace (S*T)=trace (T*S):=by
 rw[fK hS,fK hT,Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 calc
  (∑' x:A,S (delta (i,1)) (j,x⁻¹)*T (delta (j,1)) (i,x))=
    ∑' x:A,S (delta (i,1)) (j,x)*T (delta (j,1)) (i,x⁻¹):=by
    simpa using(Equiv.inv A).tsum_eq
     (fun x:A=>S (delta (i,1)) (j,x)*T (delta (j,1)) (i,x⁻¹))
  _=_:=tsum_congr fun _=>mul_comm _ _
end
section
open aG al
variable{D A:Type*}[Group A]
def aZ:StarSubalgebra ℂ (ab D A):=
 bf.aZ (Set.range (fun a:A=>(right (D:=D) a:ab D A)))
lemma fa(T:ab D A):T∈aZ↔aN T:=by
 rw[aZ,bf.aZ,StarSubalgebra.mem_centralizer_iff]
 constructor
 ·intro h a
  exact((h (right (D:=D) a) ⟨a,rfl⟩).1).symm
 ·intro h R hR
  obtain⟨a,rfl⟩:=hR
  rw[sA]
  exact⟨(h a).symm,(h a⁻¹).symm⟩
variable[Fintype D]
lemma dU:(trace:ab D A→L[ℂ] ℂ)=
  br (fun i:D=>(delta (i,(1:A)))):=rfl
instance[Nonempty D]:Nontrivial (h9 D A):=by
 classical
 let i:D:=Classical.choice inferInstance
 refine⟨⟨delta (i,(1:A)),0, ?_⟩⟩
 intro h
 have hh:=congrArg (fun f:h9 D A=>f (i,1)) h
 simp[delta]at hh
def phase(U:ab D A)[IsStarNormal U]:ℝ:=
 bs U (fun i:D=>delta (i,(1:A)))
lemma rl[Nonempty D](U V:aZ (D:=D) (A:=A))
  (hU:U∈unitary (aZ (D:=D) (A:=A)))
  (hV:V∈unitary (aZ (D:=D) (A:=A))):
  let _:=isStarNormal_of_mem_unitary ((bf.ck _ U).mp hU)
  let _:=isStarNormal_of_mem_unitary ((bf.ck _ V).mp hV)
  let _:=isStarNormal_of_mem_unitary ((bf.ck _ (U*V)).mp
   ((unitary _).mul_mem hU hV))
  phase ((U*V:aZ (D:=D) (A:=A)):ab D A)≤
   phase (U:ab D A)+phase (V:ab D A):=by
 apply bf.nk _ _ _ U V hU hV
 intro X Y
 change br _ ((X:ab D A)*(Y:ab D A))=
  br _ ((Y:ab D A)*(X:ab D A))
 rw[←dU]
 exact trace_mul_comm ((fa _).mp X.property) ((fa _).mp Y.property)
end
open aG al
variable{D A:Type*}[Fintype D][Group A]
omit [Fintype D]in
lemma aN.mul{S T:ab D A}(hS:aN S)(hT:aN T):
  aN (S*T):=fun a=>(hS a).mul_left (hT a)
omit [Fintype D]in
lemma aN.pow{S:ab D A}(hS:aN S)(n:ℕ):
  aN (S^n):=fun a=>(hS a).pow_left n
omit [Fintype D]in
lemma aN.star{S:ab D A}(hS:aN S):
  aN (star S):=
 (fa _).mp (star_mem ((fa S).mpr hS))
omit [Fintype D] [Group A]in
lemma qm(U Q:ab D A)(hQ:Q∈unitary (ab D A))(n:ℕ):
  (Q*U*star Q)^n=Q*U^n*star Q:=by
 induction n with
 | zero=>simpa using(Unitary.mem_iff.mp hQ).2.symm
 | succ n ih=>
  rw[pow_succ,ih,pow_succ]
  calc(Q*U^n*star Q)*(Q*U*star Q)=
    Q*U^n*(star Q*Q)*U*star Q:=by noncomm_ring
     _=Q*(U^n*U)*star Q:=by rw[(Unitary.mem_iff.mp hQ).1];noncomm_ring
lemma oD(U Q:ab D A)
  (hU:U∈unitary (ab D A))(hQ:Q∈unitary (ab D A))
  (y7:aN U)(xU:aN Q):
  let _:=isStarNormal_of_mem_unitary hU
  let _:=isStarNormal_of_mem_unitary (mul_mem (mul_mem hQ hU) (Unitary.star_mem hQ))
  ak.phase (Q*U*star Q)=ak.phase U:=by
 apply cv _ _
  (mul_mem (mul_mem hQ hU) (Unitary.star_mem hQ)) hU
  (fun i:D=>delta (i,(1:A))) (fun i:D=>delta (i,(1:A)))
 intro n
 rw[←dU,qm U Q hQ n,
  trace_mul_comm (xU.mul (y7.pow n)) xU.star,←mul_assoc,
  (Unitary.mem_iff.mp hQ).1,one_mul]
lemma sB(U:ab D A)(hU:U∈unitary (ab D A))
  (d:ℕ)(hd:0<d):
  let _:=isStarNormal_of_mem_unitary hU
  let _:=isStarNormal_of_mem_unitary (pow_mem hU d)
  let _:=fun j:Fin d=>isStarNormal_of_mem_unitary
   (Unitary.smul_mem ⟨ai ((j.val:ℝ)/d),ay _⟩ hU)
  (∑j:Fin d,ak.phase (ai ((j.val:ℝ)/d)•U))=
    (Fintype.card D:ℝ)*((d:ℝ)-1)/2+ak.phase (U^d):=by
 let _:=isStarNormal_of_mem_unitary hU
 let _:=isStarNormal_of_mem_unitary (pow_mem hU d)
 change(∑j:Fin d,∑i:D,
  aH (ai ((j.val:ℝ)/d)•U) (delta (i,(1:A))))=_
 rw[Finset.sum_comm]
 simp_rw[ld U hU d hd]
 rw[Finset.sum_add_distrib]
 congr 1
 have hn (i:D): ‖delta (i,(1:A))‖ =1:=by
  simp[delta,lp.norm_single]
 simp_rw[hn]
 simp
 ring
end ak
end bX
namespace bX
section
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
namespace ak
section
open aG
open scoped Classical
variable{D A:Type*}
def gg (i : D) : ab D A := by
 classical
 let L:h9 D A→ₗ[ℂ] h9 D A:={
  toFun:=fun f=>⟨fun p=>if p.1=i then f p else 0,
   (lp.memℓp f).mono' (by intro p;split_ifs<;>simp)⟩
  map_add':=by
   intro f g
   ext p
   change(if p.1=i then f p+g p else 0)=
        (if p.1=i then f p else 0)+(if p.1=i then g p else 0)
   split_ifs<;>simp
  map_smul':=by intro c f;ext p;by_cases h:p.1=i<;>simp[h]}
 exact L.mkContinuous 1 (fun f=>by
  rw[one_mul]
  exact lp.norm_mono (by norm_num) (fun p=>by
   change ‖ite (p.1=i) (f p) 0‖ ≤_
   split_ifs<;>simp))
@[simp] lemma ia (i d : D) (f : h9 D A) (a : A) :
  gg i f (d,a)=if d=i then f (d,a)else 0:=by
 classical
 rfl
def j6(i j:D):ab D A:=by
 classical
 exact(gg i).comp
  (reindex (Equiv.prodCongr (Equiv.swap i j) (Equiv.refl A))).toContinuousLinearEquiv.toContinuousLinearMap
@[simp] lemma s5 (i j d : D) (f : h9 D A) (a : A) :
  j6 i j f (d,a)=if d=i then f (j,a)else 0:=by
 classical
 simp only[j6,ContinuousLinearMap.comp_apply,ia,
  LinearIsometryEquiv.coe_toContinuousLinearEquiv,ContinuousLinearEquiv.coe_coe,
  reindex_apply,Equiv.prodCongr_symm,Equiv.symm_swap,Equiv.refl_symm,
  Equiv.prodCongr_apply]
 split_ifs with h
 ·subst d;simp
 ·rfl
lemma lD{T U:ab D A}
  (h:∀p:D×A,T (delta p)=U (delta p)):T=U:=by
 classical
 apply lp.ext_continuousLinearMap (by norm_num:(2:ENNReal)≠⊤)
 intro p
 apply ContinuousLinearMap.ext
 intro c
 have hc:lp.single (E:=fun _:D×A=>ℂ) 2 p c=c•delta p:=by
  ext q
  simp[delta,Pi.single_apply]
 change T (lp.single 2 p c)=U (lp.single 2 p c)
 rw[hc,map_smul,map_smul,h]
lemma jx{T U:ab D A}
  (h:∀p q:D×A,star (T (delta p) q)=U (delta q) p):star T=U:=by
 apply lD
 intro q
 ext p
 calc
  (star T) (delta q) p=inner ℂ (delta p) ((star T) (delta q)):=
    (c2 _ _).symm
  _=inner ℂ (T (delta p)) (delta q):=by
   rw[ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  _=star (T (delta p) q):=iP _ _
  _=U (delta q) p:=h p q
variable[Fintype D]
def aJ(M:Matrix D D ℂ):ab D A:=
 ∑i,∑j,M i j•j6 i j
@[simp] lemma c8 (M : Matrix D D ℂ) (f : h9 D A) (d : D) (a : A) :
  aJ M f (d,a)=∑j,M d j*f (j,a):=by
 classical
 change(∑i,∑j,M i j•j6 (A:=A) i j) f (d,a)=_
 simp only[sum_apply,lp.coeFn_sum,Finset.sum_apply]
 simp[Finset.sum_ite_irrel]
@[simp] lemma er:aJ (1:Matrix D D ℂ)=(1:ab D A):=by
 classical
 ext f ⟨d,a⟩
 simp[Matrix.one_apply]
@[simp] lemma c3 (M N : Matrix D D ℂ) :
  aJ (A:=A) (M*N)=aJ M*aJ N:=by
 ext f ⟨d,a⟩
 simp only[c8,mul_apply_eq_comp,Matrix.mul_apply,
  Finset.sum_mul,Finset.mul_sum]
 rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 exact mul_assoc _ _ _
@[simp] lemma fu (M : Matrix D D ℂ) :
  star (aJ (A:=A) M)=aJ (star M):=by
 classical
 apply jx
 rintro⟨uE,qn⟩ ⟨uF,l6⟩
 by_cases ko:qn=l6
 ·subst l6
  simp[delta,Pi.single_apply,Prod.mk.injEq]
 ·simp[delta,Prod.mk.injEq,ko,Ne.symm ko]
variable[Group A]
lemma cw(M:Matrix D D ℂ):
  aN (aJ (A:=A) M):=by
 intro a
 change aJ M*(right (D:=D) a).toContinuousLinearEquiv.toContinuousLinearMap=_
 ext f ⟨d,x⟩
 simp[mul_apply_eq_comp]
@[simp] lemma mH (M : Matrix D D ℂ) :
  trace (aJ (A:=A) M)=Matrix.trace M:=by
 classical
 simp only[ej,c2,c8,Matrix.trace]
 simp[delta,Pi.single_apply,Prod.mk.injEq]
omit [Group A]in
lemma aY{M:Matrix D D ℂ}(hM:M∈Matrix.unitaryGroup D ℂ):
  aJ (A:=A) M∈unitary (ab D A):=by
 rw[Unitary.mem_iff]at hM⊢
 constructor
 ·rw[fu,←c3,hM.1,er]
 ·rw[fu,←c3,hM.2,er]
end
open aG
open scoped Classical
variable{D A:Type*}[Group A]
def gD(σ:Equiv.Perm D)(a:D→A):Equiv.Perm (D×A) where
 toFun p:=(σ p.1,a p.1*p.2)
 invFun p:=(σ.symm p.1,(a (σ.symm p.1))⁻¹*p.2)
 left_inv p:=by simp
 right_inv p:=by simp
def a4(σ:Equiv.Perm D)(a:D→A):ab D A:=
 (reindex (gD σ a)).toContinuousLinearEquiv.toContinuousLinearMap
@[simp] lemma gE (σ : Equiv.Perm D) (a : D → A)
  (f:h9 D A)(d:D)(x:A):
  a4 σ a f (d,x)=f (σ.symm d,(a (σ.symm d))⁻¹*x):=rfl
@[simp] lemma r5 (σ : Equiv.Perm D) (a : D → A) (d : D) (x : A) :
  a4 σ a (delta (d,x))=delta (σ d,a d*x):=
 i6 _ _
lemma da(σ:Equiv.Perm D)(a:D→A):
  a4 σ a∈unitary (ab D A):=by
 rw[Unitary.mem_iff]
 have hs:star (a4 σ a)=
   (reindex (gD σ a)).symm.toContinuousLinearEquiv.toContinuousLinearMap:=by
  exact LinearIsometryEquiv.adjoint_eq_symm _
 rw[hs]
 constructor<;>ext f p<;>simp[a4,mul_apply_eq_comp]
lemma ea(σ:Equiv.Perm D)(a:D→A):
  aN (a4 σ a):=by
 intro x
 change a4 σ a*(right (D:=D) x:ab D A)=_
 ext f ⟨d,y⟩
 simp[mul_apply_eq_comp,mul_assoc]
@[simp] lemma nm :
  a4 (Equiv.refl D) (fun _=>(1:A))=1:=by
 ext f ⟨d,x⟩
 simp
lemma nn(σ τ:Equiv.Perm D)(a b:D→A):
  a4 σ a*a4 τ b=
   a4 (σ*τ) (fun d=>a (τ d)*b d):=by
 apply lD
 rintro⟨d,x⟩
 simp[mul_apply_eq_comp,mul_assoc]
variable[Fintype D]
def bc(u:D→ℂ):ab D A:=
 aJ (Matrix.diagonal u)
omit [Group A]in
@[simp] lemma rW (u : D → ℂ) (f : h9 D A) (d : D) (x : A) :
  bc u f (d,x)=u d*f (d,x):=by
 classical
 simp[bc,Matrix.diagonal]
omit [Group A]in
@[simp] lemma lk (u : D → ℂ) (d : D) (x : A) :
  bc u (delta (d,x))=u d•delta (d,x):=by
 classical
 ext ⟨e,y⟩
 by_cases h:(e,y)=(d,x)
 ·cases h
  simp[delta]
 ·simp[delta,Ne.symm h]
omit [Group A]in
@[simp] lemma e3:bc (A:=A) (fun _:D=>1)=1:=by
 ext f ⟨d,x⟩
 simp
omit [Group A]in
@[simp] lemma ib (u v : D → ℂ) :
  bc (A:=A) u*bc v=bc (u*v):=by
 ext f ⟨d,x⟩
 simp[mul_apply_eq_comp,mul_assoc]
omit [Group A]in
@[simp] lemma lQ (u : D → ℂ) :
  star (bc (A:=A) u)=bc (star u):=by
 dsimp[bc]
 rw[fu]
 congr 1
 ext i j
 by_cases h:i=j
 ·subst j;simp
 ·simp[Matrix.star_apply,Matrix.diagonal,h,Ne.symm h]
omit [Group A]in
lemma fv(u:D→ℂ)(hu:∀d,u d∈unitary ℂ):
  bc (A:=A) u∈unitary (ab D A):=by
 rw[Unitary.mem_iff,lQ,ib,ib]
 have h1:star u*u=1:=funext fun d=>(Unitary.mem_iff.mp (hu d)).1
 have h2:u*star u=1:=funext fun d=>(Unitary.mem_iff.mp (hu d)).2
 rw[h1,h2]
 exact⟨e3,e3⟩
def av(σ:Equiv.Perm D)(u:D→ℂ)(a:D→A):ab D A:=
 a4 σ a*bc u
@[simp] lemma eE (σ : Equiv.Perm D) (u : D → ℂ) (a : D → A)
  (d:D)(x:A):
  av σ u a (delta (d,x))=u d•delta (σ d,a d*x):=by
 simp[av,mul_apply_eq_comp]
lemma ar(σ:Equiv.Perm D)(u:D→ℂ)(a:D→A)
  (hu:∀d,u d∈unitary ℂ):av σ u a∈unitary (ab D A):=
 mul_mem (da σ a) (fv u hu)
lemma gP(σ:Equiv.Perm D)(u:D→ℂ)(a:D→A):
  aN (av σ u a):=by
 intro x
 exact(ea σ a x).mul_left
  (cw (Matrix.diagonal u) x)
lemma np(σ τ:Equiv.Perm D)(u v:D→ℂ)(a b:D→A):
  av σ u a*av τ v b=
   av (σ*τ) (fun d=>u (τ d)*v d) (fun d=>a (τ d)*b d):=by
 apply lD
 rintro⟨d,x⟩
 simp[mul_apply_eq_comp,smul_smul,mul_assoc,mul_comm (v d)]
end ak
namespace al
@[simp] lemma mI (j : ℕ) : ai j = 1 := by
 unfold ai
 rw[show((2*Real.pi*(j:ℝ):ℝ):ℂ)*Complex.I=
  (j:ℂ)*(2*Real.pi*Complex.I) by push_cast;ring]
 exact Complex.exp_nat_mul_two_pi_mul_I j
lemma jy(j d:ℕ)(hd:0<d):
  ai ((j:ℝ)/d)^d=1:=by
 rw[←ft]
 have r8:(d:ℝ)≠0:=by exact_mod_cast hd.ne'
 rw[mul_div_cancel₀ _ r8,mI]
end al
end
end bX
namespace bX
section
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
namespace ak
open aG al
variable{A:Type*}[Group A]
lemma rm{n:ℕ}(z:ℂ)(hz:z^(n+1)=1)(i:Fin (n+1)):
  z^((finRotate (n+1) i).val)=z*z^i.val:=by
 by_cases hi:i=Fin.last n
 ·subst i
  simp only[finRotate_last,Fin.val_zero,pow_zero,Fin.val_last]
  rw[←pow_succ']
  exact hz.symm
 ·rw[coe_finRotate_of_ne_last hi,pow_succ']
lemma lR(n:ℕ)(z:ℂ)(hz:z^(n+1)=1)
  (u:Fin (n+1)→ℂ)(a:Fin (n+1)→A):
  bc (A := A) (fun i : Fin (n+1) => z^i.val) *
      av (finRotate (n+1)) u a=
   z•(av (finRotate (n+1)) u a*
      bc (fun i:Fin (n+1)=>z^i.val)):=by
 apply lD
 rintro⟨i,x⟩
 simp only[mul_apply_eq_comp,eE,map_smul,
  lk,smul_apply,smul_smul]
 rw[rm z hz i]
 congr 1
 ring
lemma i7(n:ℕ)(z:ℂ)(hz:z^(n+1)=1)
  (xA:z∈unitary ℂ)(u:Fin (n+1)→ℂ)(a:Fin (n+1)→A)
  (hu:∀i,u i∈unitary ℂ):
  let _:=isStarNormal_of_mem_unitary (ar (finRotate (n+1)) u a hu)
  let _:=isStarNormal_of_mem_unitary
   (Unitary.smul_mem ⟨z,xA⟩ (ar (finRotate (n+1)) u a hu))
  ak.phase (z•av (finRotate (n+1)) u a)=
   ak.phase (av (finRotate (n+1)) u a):=by
 classical
 let:DecidableEq (Fin (n+1)):=Classical.decEq _
 let T:=av (finRotate (n+1)) u a
 let Q:=bc (A:=A) (fun i:Fin (n+1)=>z^i.val)
 have hT:T∈unitary (ab (Fin (n+1)) A):=ar (finRotate (n+1)) u a hu
 have hQ:Q∈unitary (ab (Fin (n+1)) A):=
  fv _ (fun i=>pow_mem xA i.val)
 have hc:Q*T*star Q=z•T:=by
  rw[show Q*T=z•(T*Q)from lR n z hz u a,
   smul_mul_assoc,mul_assoc,(Unitary.mem_iff.mp hQ).2,mul_one]
 let _:=isStarNormal_of_mem_unitary hT
 let _:=isStarNormal_of_mem_unitary (Unitary.smul_mem ⟨z,xA⟩ hT)
 simpa only[hc]using oD T Q hT hQ
  (gP _ u a)
  (by simpa only[Q,bc]using
    cw (A:=A) (Matrix.diagonal (fun i:Fin (n+1)=>z^i.val)))
lemma i8(n:ℕ)(u:Fin (n+1)→ℂ)
  (a:Fin (n+1)→A)(hu:∀i,u i∈unitary ℂ):
  let _:=isStarNormal_of_mem_unitary (ar (finRotate (n+1)) u a hu)
  let _:=isStarNormal_of_mem_unitary (pow_mem (ar (finRotate (n+1)) u a hu) (n+1))
  (n+1:ℝ)*ak.phase (av (finRotate (n+1)) u a)=
    (n+1:ℝ)*(n:ℝ)/2+
      ak.phase ((av (finRotate (n+1)) u a)^(n+1)):=by
 let T:=av (finRotate (n+1)) u a
 have hT:=ar (finRotate (n+1)) u a hu
 let _:=isStarNormal_of_mem_unitary hT
 let _:=isStarNormal_of_mem_unitary (pow_mem hT (n+1))
 have h:=sB T hT (n+1) (Nat.succ_pos n)
 have he (j:Fin (n+1)):
   ak.phase (ai ((j.val:ℝ)/↑(n+1:ℕ))•T)=
    ak.phase T:=
  i7 n _ (jy j.val (n+1) (Nat.succ_pos n))
   (ay _) u a hu
 simp_rw[he]at h
 simpa only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
  Nat.cast_add,Nat.cast_one,add_sub_cancel_right]using h
end ak
namespace al
open aX
variable{H K:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H][NormedAddCommGroup K][InnerProductSpace ℂ K][CompleteSpace K]
lemma dc(U:ab H)(V:ab K)
  (hU:U∈unitary (ab H))(hV:V∈unitary (ab K))
  (ξ:H)(η:K)
  (hm:∀n:ℕ,inner ℂ ξ ((U^n) ξ)=inner ℂ η ((V^n) η)):
  let _:=isStarNormal_of_mem_unitary hU
  let _:=isStarNormal_of_mem_unitary hV
  aH U ξ=aH V η:=by
 simpa only[bs,cC,Fintype.sum_unique]using
  cv U V hU hV (fun _:Unit=>ξ) (fun _:Unit=>η)
   (fun n=>by simpa only[cC,Fintype.sum_unique,de]using hm n)
end al
namespace aG
open al
open scoped Classical
variable{A:Type*}[Group A]
def aK(a:A):ab A:=(left a).toContinuousLinearEquiv.toContinuousLinearMap
@[simp] lemma ic (a x : A) :
  aK a (delta x)=delta (a*x):=sx a x
@[simp] lemma jz:aK (1:A)=1:=by
 ext f x
 simp[aK]
lemma fR(a b:A):aK (a*b)=aK a*aK b:=by
 ext f x
 simp[aK,mul_apply_eq_comp]
@[simp] lemma nT (a:A)(n:ℕ):aK (a^n)=aK a^n:=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[pow_succ,fR,ih,pow_succ]
lemma bo(a:A):aK a∈unitary (ab A):=by
 rw[Unitary.mem_iff]
 have hs:star (aK a)=aK a⁻¹:=by
  change ContinuousLinearMap.adjoint (left a).toContinuousLinearEquiv.toContinuousLinearMap=_
  rw[LinearIsometryEquiv.adjoint_eq_symm]
  ext f x
  simp[aK,left,j5,reindex_apply]
 rw[hs,←fR,←fR]
 simp
def bk(z:ℂ)(hz:z∈unitary ℂ)(a:A):ℝ:=
 let _:=isStarNormal_of_mem_unitary (Unitary.smul_mem ⟨z,hz⟩ (bo a))
 aH (z•aK a) (delta 1)
lemma eF(z:ℂ)(a:A)(n:ℕ):
  inner ℂ (delta (1:A)) (((z•aK a)^n) (delta 1))=
   if a^n=1 then z^n else 0:=by
 classical
 rw[smul_pow,←nT]
 simp only[smul_apply,ic,mul_one,inner_smul_right,c2]
 simp[delta,Pi.single_apply,eq_comm]
lemma ll(z:ℂ)(hz:z∈unitary ℂ)(a b:A):
  bk z hz (b*a*b⁻¹)=bk z hz a:=by
 apply dc _ _
  (Unitary.smul_mem ⟨z,hz⟩ (bo _))
  (Unitary.smul_mem ⟨z,hz⟩ (bo _)) (delta 1) (delta 1)
 intro n
 change inner ℂ (delta 1) (((z•aK (b*a*b⁻¹))^n) (delta 1))=
  inner ℂ (delta 1) (((z•aK a)^n) (delta 1))
 rw[eF,eF,conj_pow]
 congr 1
 apply propext
 constructor
 ·intro h
  have hh:=congrArg (fun x=>b⁻¹*x*b) h
  simpa[mul_assoc]using hh
 ·intro h
  simp[h]
end aG
namespace ak
open aG al
variable{D A:Type*}[Fintype D][Group A]
lemma ie(u:D→ℂ)(a:D→A)
  (n:ℕ)(i:D)(x:A):
  (av (Equiv.refl D) u a^n) (delta (i,x))=
    u i^n•delta (i,a i^n*x):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[pow_succ',mul_apply_eq_comp,ih,map_smul,eE]
  simp only[Equiv.refl_apply,smul_smul,pow_succ',mul_assoc]
  congr 1
  ring
lemma j7(u:D→ℂ)(a:D→A)
  (hu:∀i,u i∈unitary ℂ):
  let _:=isStarNormal_of_mem_unitary (ar (Equiv.refl D) u a hu)
  phase (av (Equiv.refl D) u a)=∑i,bk (u i) (hu i) (a i):=by
 let _:=isStarNormal_of_mem_unitary (ar (Equiv.refl D) u a hu)
 apply Finset.sum_congr rfl
 intro i _
 apply dc _ _
  (ar (Equiv.refl D) u a hu)
  (Unitary.smul_mem ⟨u i,hu i⟩ (bo (a i)))
  (delta (i,(1:A))) (delta 1)
 intro n
 classical
 change inner ℂ (delta (i,1)) ((av (Equiv.refl D) u a^n) (delta (i,1)))=
  inner ℂ (delta 1) (((u i•aK (a i))^n) (delta 1))
 rw[ie,eF]
 simp only[mul_one,inner_smul_right,c2]
 simp[delta,Pi.single_apply,eq_comm]
end ak
namespace bW
open Fin.NatCast
variable{D B:Type*}[Monoid B]
def aw(σ:Equiv.Perm D)(b:D→B):ℕ→D→B
 | 0,_=>1
 | n+1,i=>b ((σ^n) i)*aw σ b n i
@[simp] lemma s6 (σ : Equiv.Perm D) (b : D → B) (i : D) :
  aw σ b 0 i=1:=rfl
@[simp] lemma c4 (σ : Equiv.Perm D) (b : D → B) (n : ℕ) (i : D) :
  aw σ b (n+1) i=b ((σ^n) i)*aw σ b n i:=rfl
lemma kk(σ:Equiv.Perm D)(b:D→B)(n m:ℕ)(i:D):
  aw σ b (n+m) i=
   aw σ b n ((σ^m) i)*aw σ b m i:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Nat.succ_add,c4,ih,c4,pow_add]
  simp only[Equiv.Perm.mul_apply,mul_assoc]
lemma es (d:ℕ)[NeZero d](n:ℕ)(i:Fin d):
  ((finRotate d)^n) i=i+(↑n:Fin d):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[pow_succ',Equiv.Perm.mul_apply,finRotate_apply,ih]
  simp[Nat.cast_add,add_assoc]
@[simp] lemma gr(d:ℕ)[NeZero d]:(finRotate d)^d=1:=by
 ext i
 rw[es]
 simp
end bW
namespace ak
open aG bW
variable{D A:Type*}[Fintype D][Group A]
lemma iQ(σ:Equiv.Perm D)(u:D→ℂ)(a:D→A)(n:ℕ):
  av σ u a^n=av (σ^n)
   (aw σ u n) (aw σ a n):=by
 induction n with
 | zero=>
  change 1=a4 (Equiv.refl D) (fun _=>1)*bc (fun _=>1)
  rw[nm,e3,mul_one]
 | succ n ih=>rw[pow_succ',ih,np,pow_succ'];rfl
lemma jA(d:ℕ)[NeZero d](u:Fin d→ℂ)(a:Fin d→A):
  av (finRotate d) u a^d=av (Equiv.refl (Fin d))
   (aw (finRotate d) u d) (aw (finRotate d) a d):=by
 rw[iQ,gr]
 rfl
end ak
namespace bW
variable{D B:Type*}[Monoid B]
lemma cS(H:Submonoid B)(σ:Equiv.Perm D)(b:D→B)
  (hb:∀i,b i∈H)(n:ℕ)(i:D):aw σ b n i∈H:=by
 induction n with
 | zero=>exact H.one_mem
 | succ n ih=>exact H.mul_mem (hb _) ih
lemma iR(σ:Equiv.Perm D)(b:D→B)(d j:ℕ)
  (hd:σ^d=1)(i:D):
  aw σ b d ((σ^j) i)*aw σ b j i=
   aw σ b j i*aw σ b d i:=by
 rw[←kk,Nat.add_comm d j,kk,hd]
 rfl
end bW
namespace ak
open aG al bW
open Fin.NatCast
variable{A:Type*}[Group A]
lemma gQ(d:ℕ)[NeZero d](u:Fin d→ℂ)
  (hu:∀i,u i∈unitary ℂ)(i:Fin d):
  aw (finRotate d) u d i=aw (finRotate d) u d 0:=by
 have h:=iR (finRotate d) u d i.val (gr d) 0
 rw[es]at h
 simp only[zero_add,Fin.cast_val_eq_self]at h
 have gU:aw (finRotate d) u i.val 0≠0:=
  (Unitary.isUnit_coe (U:=⟨_,cS (unitary ℂ) _ u hu _ _⟩)).ne_zero
 apply mul_right_cancel₀ gU
 simpa only[mul_comm (aw (finRotate d) u i.val 0)]using h
lemma gR(d:ℕ)[NeZero d](a:Fin d→A)(i:Fin d):
  aw (finRotate d) a d i =
   aw (finRotate d) a i.val 0*aw (finRotate d) a d 0*
      (aw (finRotate d) a i.val 0)⁻¹:=by
 have h:=iR (finRotate d) a d i.val (gr d) 0
 rw[es]at h
 simp only[zero_add,Fin.cast_val_eq_self]at h
 exact(eq_mul_inv_iff_mul_eq).mpr h
lemma fB(d:ℕ)[NeZero d](u:Fin d→ℂ)
  (a:Fin d→A)(hu:∀i,u i∈unitary ℂ)(i:Fin d):
  bk (aw (finRotate d) u d i)
      (cS (unitary ℂ) _ u hu _ _) (aw (finRotate d) a d i)=
   bk (aw (finRotate d) u d 0)
      (cS (unitary ℂ) _ u hu _ _) (aw (finRotate d) a d 0):=by
 simp only[gQ d u hu i,gR d a i]
 exact ll _ _ _ _
lemma lS(n:ℕ)(u:Fin (n+1)→ℂ)
  (a:Fin (n+1)→A)(hu:∀i,u i∈unitary ℂ):
  let _:=isStarNormal_of_mem_unitary (ar (finRotate (n+1)) u a hu)
  phase (av (finRotate (n+1)) u a)=(n:ℝ)/2+
   bk (aw (finRotate (n+1)) u (n+1) 0)
    (cS (unitary ℂ) _ u hu _ _) (aw (finRotate (n+1)) a (n+1) 0):=by
 let _:=isStarNormal_of_mem_unitary (ar (finRotate (n+1)) u a hu)
 let _:=isStarNormal_of_mem_unitary (pow_mem (ar (finRotate (n+1)) u a hu) (n+1))
 have h:=i8 n u a hu
 have hp:=j7 (aw (finRotate (n+1)) u (n+1))
  (aw (finRotate (n+1)) a (n+1))
  (cS (unitary ℂ) _ u hu (n+1))
 simp_rw[fB (n+1) u a hu]at hp
 simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
  Nat.cast_add,Nat.cast_one]at hp
 have xB:phase (av (finRotate (n+1)) u a^(n+1))=
   (n+1:ℝ)*bk (aw (finRotate (n+1)) u (n+1) 0)
     (cS (unitary ℂ) _ u hu _ _) (aw (finRotate (n+1)) a (n+1) 0):=by
  simpa only[jA]using hp
 dsimp only at h⊢
 rw[xB]at h
 have hn:(0:ℝ)<n+1:=by positivity
 nlinarith
end ak
end
end bX
namespace bX
section
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
namespace aG
open al
open scoped ComplexOrder
variable{A:Type*}[Group A]
@[simp] lemma nq(a:A):star (aK a)=aK a⁻¹:=by
 change ContinuousLinearMap.adjoint (left a).toContinuousLinearEquiv.toContinuousLinearMap=_
 rw[LinearIsometryEquiv.adjoint_eq_symm]
 ext f x
 simp[aK,left,j5,reindex_apply]
lemma jB(a:A):aN (aK a):=by
 intro b
 apply ContinuousLinearMap.ext
 intro f
 exact sy a b f
lemma j8(a:A):bk 1 (one_mem _) a=0↔a=1:=by
 let _:Nontrivial ℓ²(A,ℂ):=by
  classical
  refine⟨⟨delta (1:A),0, ?_⟩⟩
  intro h
  have hh:=congrArg (fun f:ℓ²(A,ℂ)=>f 1) h
  simp[delta]at hh
 let _:=isStarNormal_of_mem_unitary (bo a)
 have hp:bk 1 (one_mem _) a=aH (aK a) (delta 1):=by
  simp only[bk,one_smul]
 obtain⟨B,hB,_,_,s0,tP,qu⟩:=f6 (aK a) (bo a)
 have xx:aN B:=by
  intro b
  apply qu _ (jB a b)
  rw[nq]
  exact jB a⁻¹ b
 constructor
 ·intro hz
  have t7:(trace B).re=0:=by rw[ej,tP,←hp,hz]
  have vY:(trace B).im=0:=by
   exact(Complex.nonneg_iff.mp (((ContinuousLinearMap.nonneg_iff_isPositive _).mp hB).inner_nonneg_right _)).2.symm
  have y8:B=0:=(gO xx hB).mp (Complex.ext t7 vY)
  rw[y8,smul_zero,NormedSpace.exp_zero]at s0
  have he:delta (1:A)=delta a:=by
   simpa only[one_apply_eq_self,ic,mul_one]using
    congrArg (fun T:ab A=>T (delta 1)) s0
  have hv:=congrArg (fun f:ℓ²(A,ℂ)=>f a) he
  classical
  by_contra ha
  simp[delta,ha]at hv
 ·intro ha
  subst a
  simp only[bk,aH]
  apply MeasureTheory.integral_eq_zero_of_ae
  filter_upwards []with z
  have v9:(z:ℂ)∈spectrum ℂ (1:ab A):=by
   simpa only[one_smul,jz]using z.property
  have hz:(z:ℂ)=1:=by
   simpa only[spectrum.one_eq,Set.mem_singleton_iff]using v9
  simp[hz]
lemma gS(a:A){x:ℕ→ℝ}
  (hx:Filter.Tendsto x Filter.atTop (nhds 0))(y9:∀n,0≤x n):
  Filter.Tendsto (fun n=>bk (ai (x n)) (ay _) a)
   Filter.atTop (nhds (bk 1 (one_mem _) a)):=by
 simpa only[bk,one_smul]using
  gq (aK a) (bo a) (delta 1) hx y9
end aG
namespace al
open aX
variable{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
lemma dZ(U:ab H)(hU:U∈unitary (ab H))
  (ξ:H)(za:U ξ=ξ):
  let _:=isStarNormal_of_mem_unitary hU
  aH U ξ=0:=by
 let _:=isStarNormal_of_mem_unitary hU
 have hh:∫z,eW U z∂aq U ξ=0:=by
  simp[lO,za]
 have hi:Integrable (eW U) (aq U ξ):=
  (eW U).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
 have hd:(fun z=>eW U z)=ᵐ[aq U ξ] 0:=
  (integral_eq_zero_iff_of_nonneg (fun z=>Complex.normSq_nonneg _) hi).mp hh
 have hp:(fun z:spectrum ℂ U=>phase z)=ᵐ[aq U ξ] 0:=by
  filter_upwards [hd]with z hz
  have tK:(z:ℂ)=1:=sub_eq_zero.mp (Complex.normSq_eq_zero.mp hz)
  simp[tK]
 exact(integral_congr_ae hp).trans (integral_zero _ _)
lemma jC (U:ab H)(hU:U∈unitary (ab H))(ξ:H):
  let _:=isStarNormal_of_mem_unitary hU
  let _:=isStarNormal_of_mem_unitary (Unitary.star_mem hU)
  aH U ξ+aH (star U) ξ≤ ‖ξ‖^2:=by
 let _:=isStarNormal_of_mem_unitary hU
 let _:=isStarNormal_of_mem_unitary (Unitary.star_mem hU)
 have hi:Integrable (fun z:spectrum ℂ U=>phase (star (z:ℂ))) (aq U ξ):=by
  apply Integrable.mono' (integrable_const (1:ℝ))
   (dF.comp (continuous_subtype_val.star.measurable)).aestronglyMeasurable
  filter_upwards []with z
  change |phase (star (z:ℂ))| ≤1
  rw[abs_of_nonneg (cK _)]
  exact(ct _).le
 change aH U ξ+aH (star U) ξ≤ ‖ξ‖^2
 rw[nR U hU,aH,←integral_add (js U ξ) hi]
 calc
  (∫z,(phase (z:ℂ)+phase (star (z:ℂ)))∂aq U ξ)≤∫_z,(1:ℝ)∂aq U ξ:=by
    apply integral_mono ((js U ξ).add hi) (integrable_const _)
    intro z
    exact kF (CStarRing.norm_of_mem_unitary
     (spectrum_subset_unitary_of_mem_unitary hU z.property))
  _= ‖ξ‖^2:=by
   rw[cu,de]
   exact inner_self_eq_norm_sq (𝕜:=ℂ) ξ
end al
end
end bX
namespace bX
section
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
namespace al
section
variable{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][FiniteDimensional ℂ H]
def cy(E:Submodule ℂ H):
  Module.Basis (Fin (Module.finrank ℂ E)⊕Fin (Module.finrank ℂ Eᗮ)) ℂ H:=
 ((stdOrthonormalBasis ℂ E).toBasis.prod (stdOrthonormalBasis ℂ Eᗮ).toBasis).map
   (E.prodEquivOfIsCompl Eᗮ E.isCompl_orthogonal)
@[simp] lemma dG (E : Submodule ℂ H) (i : Fin (Module.finrank ℂ E)) :
  cy E (.inl i)=(stdOrthonormalBasis ℂ E i:H):=by
 simp[cy,Module.Basis.map_apply,Module.Basis.prod_apply,
  Submodule.coe_prodEquivOfIsCompl']
@[simp] lemma dH (E : Submodule ℂ H) (i : Fin (Module.finrank ℂ Eᗮ)) :
  cy E (.inr i)=(stdOrthonormalBasis ℂ Eᗮ i:H):=by
 simp[cy,Module.Basis.map_apply,Module.Basis.prod_apply,
  Submodule.coe_prodEquivOfIsCompl']
lemma fC (E:Submodule ℂ H):
  Orthonormal ℂ (cy E):=by
 classical
 rw[orthonormal_iff_ite]
 intro i j
 rcases i with i | i<;>rcases j with j | j
 ·simpa only[dG,Submodule.coe_inner,
   Sum.inl.injEq]using(orthonormal_iff_ite.mp (stdOrthonormalBasis ℂ E).orthonormal) i j
 ·simp only[dG,dH,reduceCtorEq,↓reduceIte]
  exact(stdOrthonormalBasis ℂ Eᗮ j).property _ (stdOrthonormalBasis ℂ E i).property
 ·simp only[dG,dH,reduceCtorEq,↓reduceIte]
  exact inner_eq_zero_symm.mp
   ((stdOrthonormalBasis ℂ Eᗮ i).property _ (stdOrthonormalBasis ℂ E j).property)
 ·simpa only[dH,Submodule.coe_inner,
   Sum.inr.injEq]using(orthonormal_iff_ite.mp (stdOrthonormalBasis ℂ Eᗮ).orthonormal) i j
def bq(E:Submodule ℂ H):
  OrthonormalBasis (Fin (Module.finrank ℂ E)⊕Fin (Module.finrank ℂ Eᗮ)) ℂ H:=
 (cy E).toOrthonormalBasis (fC E)
@[simp] lemma kG (E : Submodule ℂ H) (i : Fin (Module.finrank ℂ E)) :
  bq E (.inl i)=(stdOrthonormalBasis ℂ E i:H):=by
 simp[bq,Module.Basis.coe_toOrthonormalBasis]
@[simp] lemma kH (E : Submodule ℂ H) (i : Fin (Module.finrank ℂ Eᗮ)) :
  bq E (.inr i)=(stdOrthonormalBasis ℂ Eᗮ i:H):=by
 simp[bq,Module.Basis.coe_toOrthonormalBasis]
end
section
open aX
variable{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][FiniteDimensional ℂ H]
variable{ι κ:Type*}[Fintype ι][Fintype κ]
omit [FiniteDimensional ℂ H]in
lemma eN(b:OrthonormalBasis ι ℂ H)(T:ab H):
  br b T=LinearMap.trace ℂ H T.toLinearMap:=by
 rw[LinearMap.trace_eq_sum_inner _ b,cC]
 rfl
lemma kl(U:ab H)(hU:U∈unitary (ab H))
  (b:OrthonormalBasis ι ℂ H)(c:OrthonormalBasis κ ℂ H):
  let _:=isStarNormal_of_mem_unitary hU
  bs U b=bs U c:=by
 apply cv U U hU hU b c
 intro n
 rw[eN,eN]
lemma lT (U:ab H)(hU:U∈unitary (ab H))
  (v:H)(hv:U v=v):star U v=v:=by
 calc star U v=star U (U v):=by rw[hv]
    _=(star U*U) v:=rfl
    _=v:=by rw[(Unitary.mem_iff.mp hU).1];rfl
lemma ig(U:ab H)(hU:U∈unitary (ab H))
  (b:OrthonormalBasis ι ℂ H)(E:Submodule ℂ H)
  (hE:∀v:E,U (v:H)=(v:H)):
  let _:=isStarNormal_of_mem_unitary hU
  let _:=isStarNormal_of_mem_unitary (Unitary.star_mem hU)
  bs U b+bs (star U) b≤(Module.finrank ℂ Eᗮ:ℝ):=by
 let _:=isStarNormal_of_mem_unitary hU
 let _:=isStarNormal_of_mem_unitary (Unitary.star_mem hU)
 change bs U b+bs (star U) b≤_
 rw[kl U hU b (bq E),
  kl (star U) (Unitary.star_mem hU) b (bq E)]
 unfold bs
 rw[←Finset.sum_add_distrib,Fintype.sum_sum_type]
 have hz (i:Fin (Module.finrank ℂ E)):
   aH U (bq E (Sum.inl i))+
    aH (star U) (bq E (Sum.inl i))=0:=by
  rw[kG,
   dZ U hU _ (hE _),
   dZ (star U) (Unitary.star_mem hU) _
    (lT U hU _ (hE _))]
  exact zero_add 0
 simp only[hz,Finset.sum_const_zero,zero_add]
 calc
  (∑i:Fin (Module.finrank ℂ Eᗮ),
    (aH U (bq E (.inr i))+
     aH (star U) (bq E (.inr i))))≤
      ∑_i:Fin (Module.finrank ℂ Eᗮ),(1:ℝ):=by
    apply Finset.sum_le_sum
    intro i _
    simpa only[kH,Submodule.norm_coe,
     (stdOrthonormalBasis ℂ Eᗮ).norm_eq_one,one_pow]using
     jC U hU (bq E (.inr i))
  _=(Module.finrank ℂ Eᗮ:ℝ):=by simp
end
variable{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][FiniteDimensional ℂ H]
variable{ι:Type*}[Fintype ι]
lemma nU(U Q:ab H)(hQ:Q∈unitary (ab H))(n:ℕ):
  (Q*U*star Q)^n=Q*U^n*star Q:=by
 induction n with
 | zero=>simpa using(Unitary.mem_iff.mp hQ).2.symm
 | succ n ih=>
  rw[pow_succ,ih,pow_succ]
  have h:=(Unitary.mem_iff.mp hQ).1
  calc(Q*U^n*star Q)*(Q*U*star Q)=
    Q*U^n*(star Q*Q)*U*star Q:=by noncomm_ring
     _=Q*(U^n*U)*star Q:=by rw[h];noncomm_ring
omit [FiniteDimensional ℂ H]in
lemma j9(b:OrthonormalBasis ι ℂ H)(T S:ab H):
  br b (T*S)=br b (S*T):=by
 rw[eN,eN]
 exact LinearMap.trace_mul_comm ℂ T.toLinearMap S.toLinearMap
lemma kI(U Q:ab H)
  (hU:U∈unitary (ab H))(hQ:Q∈unitary (ab H))
  (b:OrthonormalBasis ι ℂ H):
  let _:=isStarNormal_of_mem_unitary hU
  let _:=isStarNormal_of_mem_unitary (mul_mem (mul_mem hQ hU) (Unitary.star_mem hQ))
  bs (Q*U*star Q) b=bs U b:=by
 apply cv _ _
  (mul_mem (mul_mem hQ hU) (Unitary.star_mem hQ)) hU b b
 intro n
 rw[nU U Q hQ n,
  j9 b (Q*U^n) (star Q),←mul_assoc,
  (Unitary.mem_iff.mp hQ).1,one_mul]
lemma ka(U Q:ab H)
  (hU:U∈unitary (ab H))(hQ:Q∈unitary (ab H))
  (tQ:Q*U*star Q=star U)
  (b:OrthonormalBasis ι ℂ H)(E:Submodule ℂ H)
  (hE:∀v:E,U (v:H)=(v:H)):
  let _:=isStarNormal_of_mem_unitary hU
  bs U b≤((Module.finrank ℂ H:ℝ)-Module.finrank ℂ E)/2:=by
 let _:=isStarNormal_of_mem_unitary hU
 let _:=isStarNormal_of_mem_unitary (Unitary.star_mem hU)
 change bs U b≤_
 have ko:bs (star U) b=bs U b:=by
  simpa only[tQ]using kI U Q hU hQ b
 have hb:=ig U hU b E hE
 change bs U b+bs (star U) b≤(Module.finrank ℂ Eᗮ:ℝ)at hb
 rw[ko]at hb
 have hd:(Module.finrank ℂ E:ℝ)+Module.finrank ℂ Eᗮ=Module.finrank ℂ H:=by
  exact_mod_cast E.finrank_add_finrank_orthogonal
 linarith
end al
namespace ak
open aG al aX
open scoped Classical
variable{D A:Type*}[Fintype D][Group A]
omit [Group A]in
@[simp] lemma nV (M : Matrix D D ℂ) (n : ℕ) :
  aJ (A:=A) (M^n)=aJ M^n:=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[pow_succ,c3,ih,pow_succ]
omit [Group A]in
lemma i9(M:Matrix D D ℂ):
  br (EuclideanSpace.basisFun D ℂ) ((Matrix.toEuclideanCLM (n:=D) (𝕜:=ℂ)) M)=Matrix.trace M:=by
 classical
 rw[eN]
 change LinearMap.trace ℂ (EuclideanSpace ℂ D) (Matrix.toEuclideanLin M)=_
 rw[LinearMap.trace_eq_matrix_trace _ (EuclideanSpace.basisFun D ℂ).toBasis]
 simp only[Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.toMatrix_toLin]
lemma mJ(M:Matrix D D ℂ)(hM:M∈Matrix.unitaryGroup D ℂ):
  let _:=isStarNormal_of_mem_unitary (aY (A:=A) hM)
  let _:=isStarNormal_of_mem_unitary (Unitary.map_mem (Matrix.toEuclideanCLM (n:=D) (𝕜:=ℂ)) hM)
  ak.phase (aJ (A:=A) M)=
   bs ((Matrix.toEuclideanCLM (n:=D) (𝕜:=ℂ)) M) (EuclideanSpace.basisFun D ℂ):=by
 classical
 apply cv _ _ (aY (A:=A) hM)
  (Unitary.map_mem (Matrix.toEuclideanCLM (n:=D) (𝕜:=ℂ)) hM)
  (fun i:D=>delta (i,(1:A))) (EuclideanSpace.basisFun D ℂ)
 intro n
 rw[←dU,←nV,mH,
  ←map_pow,i9]
end ak
namespace al
open aX cx
variable{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H][Nontrivial H]
lemma gF{U:ab H}(hU:U^2=1)(z:spectrum ℂ U):
  (z:ℂ)=1∨(z:ℂ)=-1:=by
 have hz:(z:ℂ)^2∈spectrum ℂ (U^2):=by
  rw[spectrum.map_pow]
  exact⟨z,z.property,rfl⟩
 rw[hU]at hz
 exact sq_eq_one_iff.mp (by simpa using hz)
lemma kb(U:ab H)(hU:U∈unitary (ab H))
  (wx:U^2=1)(ξ:H):
  let _:=isStarNormal_of_mem_unitary hU
  aH U ξ=((bL ξ 1).re-(bL ξ U).re)/4:=by
 let hN:=isStarNormal_of_mem_unitary hU
 let f:C(spectrum ℂ U,ℝ):=
  ⟨fun z=>(1-(z:ℂ).re)/4,
    (continuous_const.sub (Complex.continuous_re.comp continuous_subtype_val)).div_const _⟩
 have he:(fun z:spectrum ℂ U=>phase z)=f:=by
  funext z
  rcases gF wx z with hz | hz
  ·simp[f,phase,hz]
  ·simp only[f,ContinuousMap.coe_mk,hz,phase,Complex.arg_neg_one]
   rw[show Real.pi/(2*Real.pi)=(1/2:ℝ) by field_simp]
   norm_num[Int.fract_eq_self.mpr (by norm_num:(0:ℝ)≤1/2∧(1/2:ℝ)<1)]
 have hf:aV f=(1/4:ℂ)•
   (1-(ContinuousMap.id ℂ).restrict (spectrum ℂ U)):=by
  ext z
  rcases gF wx z with hz | hz<;>
   simp[aV,f,hz];norm_num
 change(∫z,phase z∂aq U ξ)=_
 rw[he,bn,hf,map_smul,map_sub,map_one,cfcHom_id]
 simp[Complex.sub_re,Complex.mul_re]
 ring
lemma lU{ι:Type*}[Fintype ι]
  (U:ab H)(hU:U∈unitary (ab H))(wx:U^2=1)(ξ:ι→H):
  let _:=isStarNormal_of_mem_unitary hU
  bs U ξ=((br ξ 1).re-(br ξ U).re)/4:=by
 let _:=isStarNormal_of_mem_unitary hU
 unfold bs
 simp only[kb U hU wx,cC,Complex.re_sum,
  ]
 rw[←Finset.sum_div,Finset.sum_sub_distrib]
end al
end
end bX
namespace bX
section
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
namespace pH
section
open Matrix ak aG
open scoped Classical
variable{I K A:Type*}[Fintype I][Fintype K][Group A]
abbrev wa (I K:Type*):=(K⊕K)×I
def kc(X:Matrix K K ℂ):Matrix (wa I K) (wa I K) ℂ:=
 blockDiagonal fun _:I=>fromBlocks 0 Xᴴ X 0
omit [Fintype I] [Fintype K]in
@[simp] lemma sN (X : Matrix K K ℂ) :
  star (kc (I:=I) X)=kc X:=by
 ext ⟨k,i⟩ ⟨l,j⟩
 rcases k with k | k<;>rcases l with l | l<;>
  by_cases h:i=j<;>simp[kc,Matrix.star_apply,blockDiagonal_apply,fromBlocks,eq_comm,h]
end
end pH
namespace bW
variable{D E B:Type*}[Monoid B]
lemma ij(σ:Equiv.Perm D)(τ:Equiv.Perm E)(e:E→D)
  (he:∀i,σ (e i)=e (τ i))(n:ℕ)(i:E):
  (σ^n) (e i)=e ((τ^n) i):=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only[pow_succ',Equiv.Perm.mul_apply,ih,he]
lemma d6(σ:Equiv.Perm D)(τ:Equiv.Perm E)(e:E→D)
  (he:∀i,σ (e i)=e (τ i))(b:D→B)(n:ℕ)(i:E):
  aw σ b n (e i)=aw τ (b∘e) n i:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw[c4,c4,ij σ τ e he,ih];rfl
end bW
namespace ak
open aG al aX bW
open scoped Classical
variable{D E A:Type*}[Fintype D][Fintype E][Group A]
omit [Fintype E]in
lemma gh(σ:Equiv.Perm D)(u:D→ℂ)(a:D→A)(n:ℕ)(i:D):
  inner ℂ (delta (i,(1:A))) ((av σ u a^n) (delta (i,1)))=
   if(σ^n) i=i∧aw σ a n i=1 then aw σ u n i else 0:=by
 rw[iQ,eE,inner_smul_right,c2]
 simp[delta,Pi.single_apply,Prod.mk.injEq,eq_comm]
lemma gT (σ:Equiv.Perm D)(τ:Equiv.Perm E)
  (e:E↪D)(he:∀i,σ (e i)=e (τ i))
  (u:D→ℂ)(a:D→A)(hu:∀i,u i∈unitary ℂ)(i:E):
  let _:=isStarNormal_of_mem_unitary (ar σ u a hu)
  let _:=isStarNormal_of_mem_unitary (ar τ (u∘e) (a∘e) (fun j↦hu (e j)))
  aH (av σ u a) (delta (e i,(1:A)))=
   aH (av τ (u∘e) (a∘e)) (delta (i,(1:A))):=by
 apply dc _ _ (ar σ u a hu)
  (ar τ (u∘e) (a∘e) (fun j↦hu (e j))) _ _
 intro n
 rw[gh,gh,ij σ τ e he,
  d6 σ τ e he,d6 σ τ e he]
 simp only[EmbeddingLike.apply_eq_iff_eq]
lemma rn{Z:Type*}[Fintype Z](n:Z→ℕ)
  (e:(Σ z,Fin (n z+1))≃D)(σ:Equiv.Perm D)
  (he:∀z i,σ (e ⟨z,i⟩)=e ⟨z,finRotate (n z+1) i⟩)
  (u:D→ℂ)(a:D→A)(hu:∀i,u i∈unitary ℂ):
  let _:=isStarNormal_of_mem_unitary (ar σ u a hu)
  ak.phase (av σ u a)=
   ∑z,((n z:ℝ)/2+bk
    (aw (finRotate (n z+1)) (fun i↦u (e ⟨z,i⟩)) (n z+1) 0)
    (cS (unitary ℂ) _ _ (fun i↦hu (e ⟨z,i⟩)) _ _)
    (aw (finRotate (n z+1)) (fun i↦a (e ⟨z,i⟩)) (n z+1) 0)):=by
 let _:=isStarNormal_of_mem_unitary (ar σ u a hu)
 change(∑i:D,aH (av σ u a) (delta (i,(1:A))))=_
 rw[←e.sum_comp,Fintype.sum_sigma]
 apply Finset.sum_congr rfl
 intro z _
 let ez:Fin (n z+1)↪D:=⟨fun i↦e ⟨z,i⟩,fun i j h↦by
  exact eq_of_heq (Sigma.mk.inj_iff.mp (e.injective h)).2⟩
 have hz (i:Fin (n z+1)):=gT σ (finRotate (n z+1)) ez
  (he z) u a hu i
 let _:=isStarNormal_of_mem_unitary
  (ar (finRotate (n z+1)) (u∘ez) (a∘ez) (fun i↦hu (ez i)))
 trans ak.phase (av (finRotate (n z+1)) (u∘ez) (a∘ez))
 ·apply Finset.sum_congr rfl
  intro i _
  exact hz i
 ·exact lS (n z) (u∘ez) (a∘ez) (fun i↦hu (ez i))
end ak
namespace aG
open al aX MeasureTheory
variable{A:Type*}[Group A]
lemma pI(z:ℂ)(hz:z∈unitary ℂ):
  bk z hz (1:A)=al.phase z:=by
 let _:Nontrivial ℓ²(A,ℂ):=by
  classical
  refine⟨⟨delta (1:A),0, ?_⟩⟩
  intro h
  have hh:=congrArg (fun f:ℓ²(A,ℂ)=>f 1) h
  simp[delta]at hh
 let _:=isStarNormal_of_mem_unitary (Unitary.smul_mem ⟨z,hz⟩ (bo (1:A)))
 change(∫q:spectrum ℂ (z•aK (1:A)),al.phase q
  ∂aq (z•aK (1:A)) (delta 1))=_
 have he (q:spectrum ℂ (z•aK (1:A))):(q:ℂ)=z:=by
  have hq:(q:ℂ)∈spectrum ℂ (algebraMap ℂ (ab A) z):=by
   simpa only[Algebra.algebraMap_eq_smul_one,jz]using q.property
  simpa only[spectrum.scalar_eq,Set.mem_singleton_iff]using hq
 trans∫_q:spectrum ℂ (z•aK (1:A)),
  al.phase z*1∂aq (z•aK (1:A)) (delta 1)
 ·apply integral_congr_ae
  filter_upwards []with q
  simp[he q]
 ·rw[integral_const_mul,cu]
  simp[de,delta]
lemma jD{ε:ℝ}(oJ:0<ε)(zb:ε<1):
  bk (ai (-ε)) (ay _) (1:A)=1-ε:=by
 rw[pI]
 rw[show al.phase (ai (-ε))=Int.fract (-ε)from ch _]
 rw[Int.fract_eq_iff]
 refine⟨by linarith,by linarith,-1,?_⟩
 norm_num
 ring
end aG
namespace bW
open al
variable{D B:Type*}[CommMonoid B]
lemma lV(σ:Equiv.Perm D)(b:D→B)(n:ℕ)(i:D):
  aw σ b n i=∏j∈Finset.range n,b ((σ^j) i):=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[c4,ih,Finset.prod_range_succ,mul_comm]
lemma jE(d:ℕ)[NeZero d](b:Fin d→B):
  aw (finRotate d) b d 0=∏i,b i:=by
 rw[lV,←Fin.prod_univ_eq_prod_range]
 apply Finset.prod_congr rfl
 intro i _
 rw[es]
 simp
lemma ik(d:ℕ)[NeZero d](γ:Fin d→ℝ):
  aw (finRotate d) (fun i↦ai (γ i)) d 0=ai (∑i,γ i):=by
 rw[jE]
 exact(map_sum (show ℝ→+Additive ℂ from
  { toFun := fun x ↦ Additive.ofMul (ai x)
    map_zero':=eD
    map_add':=eY}) _ _).symm
end bW
namespace jF
open bW al ak aG
open scoped Classical
variable{D Z A:Type*}[Fintype D][Fintype Z][Group A]
lemma nW(n:Z→ℕ)(e:(Σ z,Fin (n z+1))≃D)(γ:D→ℝ)(z:Z):
  (∑d,if(e.symm d).1=z then γ d else 0)=∑i,γ (e ⟨z,i⟩):=by
 rw[←e.sum_comp,Fintype.sum_sigma]
 simp
lemma mK(n:Z→ℕ)(e:(Σ z,Fin (n z+1))≃D):
  (∑z,(n z:ℝ))=Fintype.card D-Fintype.card Z:=by
 have hc:=Fintype.card_congr e
 simp only[Fintype.card_sigma,Fintype.card_fin,Finset.sum_add_distrib,Finset.sum_const,
  Finset.card_univ,smul_eq_mul,mul_one]at hc
 have hr:(∑z,(n z:ℝ))+Fintype.card Z=Fintype.card D:=by exact_mod_cast hc
 linarith
lemma kJ (n : Z → ℕ) (e : (Σ z, Fin (n z+1)) ≃ D)
  (σ:Equiv.Perm D)(he:∀z i,σ (e ⟨z,i⟩)=e ⟨z,finRotate (n z+1) i⟩)
  (γ:D→ℝ)(a:D→A)(η:Z→ℝ)
  (uh:∀z,(∑d,if(e.symm d).1=z then γ d else 0)=η z):
  let _:=isStarNormal_of_mem_unitary (ar σ (fun d↦ai (γ d)) a
   (fun d↦ay (γ d)))
  ak.phase (av σ (fun d↦ai (γ d)) a)=
   ((Fintype.card D : ℝ) - Fintype.card Z) / 2 +
     ∑ z, bk (ai (η z)) (ay _)
          (aw (finRotate (n z+1)) (fun i↦a (e ⟨z,i⟩)) (n z+1) 0):=by
 let _:=isStarNormal_of_mem_unitary (ar σ (fun d↦ai (γ d)) a
  (fun d↦ay (γ d)))
 change ak.phase (av σ (fun d↦ai (γ d)) a)=_
 rw[rn n e σ he _ _ (fun d↦ay (γ d)),Finset.sum_add_distrib,←Finset.sum_div,mK n e]
 congr 1
 apply Finset.sum_congr rfl
 intro z _
 have xC:aw (finRotate (n z+1))
   (fun i↦ai (γ (e ⟨z,i⟩))) (n z+1) 0=ai (η z):=by
  rw[ik,←nW n e γ z,uh z]
 simp only[xC]
end jF
end
end bX
namespace af.aE.au
open Filter bX bX.al bX.ak bX.aG
open bX.bW bX.jF
open scoped Classical Topology
variable{G:Type*}[Group G]{m:ℕ}{D V:Type}{aj:Fin m→dn G m}
def d3(t:ℝ)(g:G):ℝ:=
 bk (ai t) (ay _) g
lemma il(g:G):d3 0 g=bk 1 (one_mem _) g:=by
 have h (z:ℂ) (he:z=1) (hz:z∈unitary ℂ):
   bk z hz g=bk 1 (one_mem _) g:=by
  subst z
  rfl
 exact h _ eD (ay _)
lemma oE(g:G):
  Tendsto (fun t=>d3 t g) (𝓝[≥] 0) (𝓝 (d3 0 g)):=by
 rw[il]
 refine tendsto_iff_seq_tendsto.mpr ?_
 intro x hx
 obtain⟨hl,hm⟩:=tendsto_nhdsWithin_iff.mp hx
 have uK:Tendsto (fun n=>max (x n) 0) atTop (𝓝 (0:ℝ)):=by
  simpa using hl.max (tendsto_const_nhds (x:=(0:ℝ)))
 refine(gS g uK (fun n=>le_max_right _ _)).congr' ?_
 filter_upwards [hm]with n hn
 exact congrArg (fun t=>d3 t g) (max_eq_left hn)
lemma nX(g:G):0≤d3 0 g:=by
 rw[il]
 let _:=isStarNormal_of_mem_unitary
  (Unitary.smul_mem ⟨(1:ℂ),one_mem _⟩ (bo g))
 unfold bk
 exact mA _ _
lemma mL(g:G):d3 0 g=0→ g=1:=by
 rw[il]
 exact(j8 g).mp
lemma qo(ε:ℝ)(oJ:0<ε)(u8:ε<1):
  d3 (-ε) (1:G)=1-ε:=
 jD oJ u8
variable(C:au aj D V)[Fintype D]
lemma jG(z:C.cB)(i:Fin (C.eM z+1)):
  C.aa.bP (C.dE ⟨z,i⟩)=
   C.dE ⟨z,finRotate (C.eM z+1) i⟩:=by
 simpa only[finRotate_apply]using C.py z i
omit [Fintype D]in
lemma nY(n:ℕ)(d:D):
  aw C.aa.bP (fun e=>(C.aa.aR (C.aa.θ e))⁻¹) n d=
   (C.aa.gX d n)⁻¹:=by
 induction n with
 | zero=>simp[a1.gX]
 | succ n ih=>rw[c4,ih,C.aa.qj]
lemma ln(z:C.cB):
  aw (finRotate (C.eM z+1))
   (fun i=>(C.aa.aR (C.aa.θ (C.dE ⟨z,i⟩)))⁻¹)
   (C.eM z+1) 0=C.jq z:=by
 have h:=d6 C.aa.bP (finRotate (C.eM z+1))
  (fun i=>C.dE ⟨z,i⟩) (C.jG z)
  (fun d=>(C.aa.aR (C.aa.θ d))⁻¹) (C.eM z+1) 0
 refine h.symm.trans ?_
 rw[C.px,C.d2,C.nY]
 rfl
def pJ(γ:D→ℝ):ℝ:=
 let _:=isStarNormal_of_mem_unitary (ar C.aa.bP
  (fun d=>ai (γ d)) (fun d=>(C.aa.aR (C.aa.θ d))⁻¹)
  (fun _=>ay _))
 ak.phase (av C.aa.bP
  (fun d=>ai (γ d)) (fun d=>(C.aa.aR (C.aa.θ d))⁻¹))
lemma qr(γ:D→ℝ)(η:C.cB→ℝ)
  (uh:∀z,(∑d,if C.db d=z then γ d else 0)=η z):
  C.pJ γ=((Fintype.card D:ℝ)-Fintype.card C.cB)/2+
   ∑z,d3 (η z) (C.jq z):=by
 have h:=kJ C.eM C.dE C.aa.bP
  C.jG γ (fun d=>(C.aa.aR (C.aa.θ d))⁻¹) η (by
   intro z
   rw[←uh z]
   apply Finset.sum_congr rfl
   intro d _
   by_cases he:C.db d=z<;>simp[C.mz,he])
 refine h.trans (congrArg (fun t=>((Fintype.card D:ℝ)-Fintype.card C.cB)/2+t) ?_)
 exact Finset.sum_congr rfl fun z _=>
  congrArg (d3 (η z)) (C.ln z)
lemma gj[Fintype V]
  (hc:C.aa.cO)(hp:C.aa.ew)
  (hw:∀i j,aQ (aj i).eu j=if i=j then 1 else 0)
  (p:D)(ht:∀d,¬bd C.aa.bP p d→C.aa.dx d)
  (hu:∀γ:D→ℝ,(∀d,γ (C.aa.θ d)=-γ d)→
    ∃f:ℕ,2*(∑i,ca C.ao.cU C.ao.bA i 1)≤f∧
     C.pJ γ≤(Fintype.card D:ℝ)/4+((Fintype.card D:ℝ)-f)/2):
  C.aa.dx p:=by
 let:Nonempty D:=⟨p⟩
 apply(C.lM p).mp
 refine C.j1 (C.db p) C.jq ?_ d3
  oE nX mL qo ?_
 ·intro z hz
  apply(C.e9 z).mpr
  apply ht
  intro he
  have h:C.db p=C.db z.out:=Quotient.sound he
  exact hz (h.trans z.out_eq).symm
 ·intro ε _ _
  obtain⟨γ,s9,uh⟩:=C.lL hc (C.db p) ε
  obtain⟨f,hf,tR⟩:=hu γ s9
  rw[C.qr γ _ uh]at tR
  have tS:=C.ph hc hp hw hf
  rw[Nat.card_eq_fintype_card (α:=C.cB)]at tS
  exact rg tS tR
end af.aE.au
namespace af.cE
open Matrix bX.ah bX.c0 bX.aW
open scoped Matrix.Norms.L2Operator
variable{ι D:Type}[DecidableEq ι][Fintype ι][Fintype D][DecidableEq D]{E K L:ι→Type}[∀i,Fintype (E i)][∀i,DecidableEq (E i)][∀i,Fintype (K i)][∀i,DecidableEq (K i)][∀i,Fintype (L i)][∀i,DecidableEq (L i)]
def dI{T:Type}(P:aA T):aA (T⊕T):=fromBlocks 0 P (star P) 0
lemma qs{T:Type}(P:aA T):star (dI P)=dI P:=by
 simp[dI,star_eq_conjTranspose,fromBlocks_conjTranspose]
lemma rX{T:Type}[Fintype T][DecidableEq T](P:unitary (aA T)):
  dI P.val*dI P.val=1:=by
 simp only[dI,fromBlocks_multiply,zero_mul,mul_zero,add_zero,zero_add]
 rw[P.property.2,P.property.1]
 exact fromBlocks_one
abbrev lE (E:ι→Type):=Σ i,E i⊕E i
def nr(e:lE E≃D)(P:∀i,unitary (aA (E i))):aA D:=
 Matrix.reindex e e (blockDiagonal' fun i=>dI (P i).val)
omit [Fintype D] [DecidableEq D] [Fintype ι]in
lemma pK(e:lE E≃D)(P:∀i,unitary (aA (E i))):
  star (nr e P)=nr e P:=by
 unfold nr
 rw[star_eq_conjTranspose,conjTranspose_reindex,blockDiagonal'_conjTranspose]
 exact congrArg (fun M=>Matrix.reindex e e (blockDiagonal' M))
  (funext fun i=>qs (P i).val)
lemma tT (e:lE E≃D)(P:∀i,unitary (aA (E i))):
  nr e P*nr e P=1:=by
 let f:=reindexAlgEquiv ℂ ℂ e
 let B:=blockDiagonal' fun i=>dI (P i).val
 change f B*f B=1
 rw[←map_mul]
 have h:B*B=1:=by
  unfold B
  rw[←blockDiagonal'_mul]
  exact(congrArg blockDiagonal' (funext fun i=>rX (P i))).trans blockDiagonal'_one
 rw[h,map_one]
lemma qt(e:lE E≃D)(P:∀i,unitary (aA (E i))):
  nr e P∈unitary (aA D):=by
 rw[Unitary.mem_iff,pK,tT]
 exact⟨rfl,rfl⟩
lemma pL(e:lE E≃D)(P Y:∀i,unitary (aA (E i))):
  b6 (nr e P*Matrix.reindex e e
   (blockDiagonal' (fun i=>fromBlocks 0 (star (Y i).val) (Y i).val 0)))=
   b6 (blockDiagonal' (fun i=>jl (P i) (Y i))):=by
 let f:=reindexAlgEquiv ℂ ℂ e
 change b6 (f (blockDiagonal' (fun i=>dI (P i).val))*
  f (blockDiagonal' (fun i=>fromBlocks 0 (star (Y i).val) (Y i).val 0)))=_
 rw[←map_mul,←blockDiagonal'_mul]
 exact nG e (blockDiagonal' (fun i=>jl (P i) (Y i)))
abbrev fy (K L:ι→Type) (i:ι):=K i⊕fm L i
lemma pM(e:lE (fy K L)≃D)
  (U:∀i,mi (a9 K) (aA (L i)))
  (Y:∀i,unitary (aA (fy K L i))):
  ∃X:unitary (a9 K),2*(∑j,Fintype.card (K j))≤
   b6 (nr e (fO X U)*Matrix.reindex e e
    (blockDiagonal' (fun i=>fromBlocks 0 (star (Y i).val) (Y i).val 0))):=by
 obtain⟨X,hX⟩:=ku U Y
 exact⟨X,by rw[pL];exact hX⟩
end af.cE
namespace af.aE.au
open bX.ah bX.aW
open bX.ak bX.c0 bX.al
open scoped Matrix.Norms.L2Operator
variable{G:Type*}[Group G]{m:ℕ}{D V:Type}{aj:Fin m→dn G m}(C:au aj D V)[Fintype V]
def qE(j:Fin m):
  mi (cE.a9 C.aI) (aA (jZ.gW aj C.aI j)):=
 cE.q6 C.aI (jZ.ri aj j)
variable[Fintype D](hw:∀i j,aQ (aj i).eu j=if i=j then 1 else 0)
def bx(X:unitary (cE.a9 C.aI)):aA D:=
 cE.nr (C.aT hw) (cE.fO X C.qE)
def tU(γ:D→ℝ):aA D:=
 bw C.aa.θ (fun d=>ai (γ d))
def lq(X:unitary (cE.a9 C.aI))(γ:D→ℝ):aA D:=
 C.bx hw X*C.tU γ
lemma fw(X:unitary (cE.a9 C.aI)):
  star (C.bx hw X)=C.bx hw X:=
 cE.pK _ _
variable[DecidableEq D]
lemma nt(X:unitary (cE.a9 C.aI)):
  C.bx hw X∈unitary (aA D):=
 cE.qt _ _
lemma rY(γ:D→ℝ)(s9:∀d,γ (C.aa.θ d)=-γ d):
  ∃X:unitary (cE.a9 C.aI),
   2*(∑i,ca C.ao.cU C.ao.bA i 1)≤
    b6 (C.lq hw X γ):=by
 obtain⟨Y,hY⟩:=C.rR hw (fun d=>ai (γ d))
  (fun d=>ay _) (fun d=>by rw[s9,dw])
 obtain⟨X,hX⟩:=cE.pM (K:=C.aI)
  (L:=jZ.gW aj C.aI) (C.aT hw) C.qE Y
 refine⟨X, ?_⟩
 unfold lq tU bx
 rw[hY]
 simp only[aI,Fintype.card_fin]at hX
 exact hX
end af.aE.au
namespace af.aE.au
open Matrix bX.ah jZ
open scoped Classical
private structure dK{A K:Type}(M:aA A)(p n:K→A)(X:aA K):Prop where
 gB:∀k l,M (p k) (n l)=X k l
 cU:∀k y,(∀l,n l≠y)→M (p k) y=0
 dV:∀l x,(∀k,p k≠x)→M x (n l)=0
namespace dK
variable{A K B:Type}{M:aA A}{p n:K→A}{X:aA K}
private lemma wb(X:aA K):dK X id id X:=
 ⟨fun _ _=>rfl,fun _ y h=>(h y rfl).elim,fun _ x h=>(h x rfl).elim⟩
private lemma xV(h:dK M p n X):dK (star M) n p (star X) where
 gB k l:=by rw[Matrix.star_apply,h.gB,Matrix.star_apply]
 cU k y hy:=by rw[Matrix.star_apply,h.dV k y hy,star_zero]
 dV l x hx:=by rw[Matrix.star_apply,h.cU l x hx,star_zero]
private lemma uG(h:dK M p n X)(N:aA B):
  dK (bX.ah.bb M N)
   (fun k=> .inl (p k)) (fun k=> .inl (n k)) X where
 gB:=h.gB
 cU:=by
  rintro k (y|y) hy
  ·exact h.cU k y (fun l he=>hy l (congrArg Sum.inl he))
  ·rfl
 dV:=by
  rintro l (x|x) hx
  ·exact h.dV l x (fun k he=>hx k (congrArg Sum.inl he))
  ·rfl
private lemma tV(h:dK M p n X)(N:aA B):
  dK (bX.ah.bb N M)
   (fun k=> .inr (p k)) (fun k=> .inr (n k)) X where
 gB:=h.gB
 cU:=by
  rintro k (y|y) hy
  ·rfl
  ·exact h.cU k y (fun l he=>hy l (congrArg Sum.inr he))
 dV:=by
  rintro l (x|x) hx
  ·rfl
  ·exact h.dV l x (fun k he=>hx k (congrArg Sum.inr he))
private lemma dI(h:dK M p n X):
  dK (cE.dI M) (fun k=> .inl (p k)) (fun k=> .inr (n k)) X where
 gB:=h.gB
 cU:=by
  rintro k (y|y) hy
  ·rfl
  ·exact h.cU k y (fun l he=>hy l (congrArg Sum.inr he))
 dV:=by
  rintro l (x|x) hx
  ·exact h.dV l x (fun k he=>hx k (congrArg Sum.inl he))
  ·rfl
private lemma block{ι:Type}[DecidableEq ι]{E:ι→Type}
  (F:∀i,aA (E i))(i:ι){p n:K→E i}(h:dK (F i) p n X):
  dK (blockDiagonal' F) (fun k=>⟨i,p k⟩) (fun k=>⟨i,n k⟩) X where
 gB k l:=by rw[blockDiagonal'_apply_eq,h.gB]
 cU:=by
  rintro k ⟨j,y⟩ hy
  by_cases e:i=j
  ·subst j
   rw[blockDiagonal'_apply_eq]
   exact h.cU k y (fun l he=>hy l (congrArg (Sigma.mk i) he))
  ·exact blockDiagonal'_apply_ne _ _ _ e
 dV:=by
  rintro l ⟨j,x⟩ hx
  by_cases e:j=i
  ·subst j
   rw[blockDiagonal'_apply_eq]
   exact h.dV l x (fun k he=>hx k (congrArg (Sigma.mk i) he))
  ·exact blockDiagonal'_apply_ne _ _ _ e
private lemma ra(h:dK M p n X)(e:A≃B):
  dK (Matrix.reindex e e M) (fun k=>e (p k)) (fun k=>e (n k)) X where
 gB k l:=by simp only[Matrix.reindex_apply,submatrix_apply,Equiv.symm_apply_apply,h.gB]
 cU k y hy:=by
  obtain⟨y,rfl⟩:=e.surjective y
  simp only[Matrix.reindex_apply,submatrix_apply,Equiv.symm_apply_apply]
  exact h.cU k y (fun l he=>hy l (congrArg e he))
 dV l x hx:=by
  obtain⟨x,rfl⟩:=e.surjective x
  simp only[Matrix.reindex_apply,submatrix_apply,Equiv.symm_apply_apply]
  exact h.dV l x (fun k he=>hx k (congrArg e he))
end dK
variable{G:Type*}[Group G]{m:ℕ}{D V:Type}{aj:Fin m→dn G m}(C:au aj D V)[Fintype V][Fintype D](hw:∀i j,aQ (aj i).eu j=if i=j then 1 else 0)(X:unitary (cE.a9 C.aI))
private def ip(j:Fin m):aA (gW aj C.aI j):=
 blockDiagonal' (fun a:wq aj j=>X.val (ri aj j a))
private def lr(j:Fin m):aA (fy aj C.aI j):=
 bX.ah.bb (X.val j)
  (bX.ah.bb (C.ip X j) (star (C.ip X j)))
private lemma sC{K:Type}(j:Fin m)(f:K→fy aj C.aI j)
  {N:aA K}(h:dK (C.lr X j) f f N):
  dK (C.bx hw X) (fun k=>C.aT hw ⟨j,.inl (f k)⟩)
   (fun k=>C.aT hw ⟨j,.inr (f k)⟩) N:=
 (dK.block (fun t=>cE.dI (C.lr X t)) j h.dI).ra
   (C.aT hw)
omit [Fintype D]in
private lemma pN(j i:Fin m)(p:(aj i).sW j (-1)):
  dK (C.ip X j) (fun k=>⟨⟨i,p⟩,k⟩) (fun k=>⟨⟨i,p⟩,k⟩) (X.val i):=
 dK.block (fun a:wq aj j=>X.val (ri aj j a)) ⟨i,p⟩ (dK.wb _)
private lemma pO(j i:Fin m)(p:(aj i).gk)
  (f:C.aI i→fy aj C.aI j)
  (hf:∀k,eQ C.aI hw ⟨j,f k⟩=⟨i,k,p⟩)
  (h:dK (C.lr X j) f f
    (if(aj i).a6 p=1 then X.val i else star (X.val i))):
  dK (C.bx hw X) (fun k=>C.aF hw (.inl ⟨i,k,p⟩))
   (fun k=>C.aF hw (.inr ⟨i,k,p⟩)) (X.val i):=by
 have H:=C.sC hw X j f h
 have e (z):C.aT hw z=C.aF hw (k6 C.aI hw z):=rfl
 simp only[e,pk,pl,hf]at H
 by_cases hp:(aj i).a6 p=1
 ·simp only[fU,hp,↓reduceIte]at H
  exact H
 ·simp only[fU,hp,↓reduceIte]at H
  have H':=H.xV
  rw[C.fw,star_star]at H'
  exact H'
private lemma jH(i:Fin m)(p:(aj i).gk):
  dK (C.bx hw X) (fun k=>C.aF hw (.inl ⟨i,k,p⟩))
   (fun k=>C.aF hw (.inr ⟨i,k,p⟩)) (X.val i):=by
 suffices∀a:cm aj (fun _=>Unit),
   dK (C.bx hw X) (fun k=>C.aF hw (.inl ⟨a.1,k,a.2.2⟩))
    (fun k=>C.aF hw (.inr ⟨a.1,k,a.2.2⟩)) (X.val a.1)from this ⟨i,(),p⟩
 intro a
 obtain⟨⟨j,_ | ⟨⟨t,q⟩,_⟩ | ⟨⟨t,q⟩,_⟩⟩,rfl⟩:=
  (eQ (fun _=>Unit) hw).surjective a
 ·rw[qd]
  refine C.pO hw X j j _ Sum.inl (fun _=>rfl) ?_
  simp only[show(aj j).a6 (f4 hw j j (.inl ⟨(),rfl⟩)).val=1 from
   (f4 hw j j (.inl ⟨(),rfl⟩)).property.2,↓reduceIte]
  exact(dK.wb (X.val j)).uG
   (bX.ah.bb (C.ip X j) (star (C.ip X j)))
 ·rw[qe]
  refine C.pO hw X j t _ (fun k=> .inr (.inl ⟨⟨t,q⟩,k⟩)) (fun _=>rfl) ?_
  simp only[(f4 hw t j (.inr q)).property.2,↓reduceIte]
  exact((C.pN X j t q).uG (star (C.ip X j))).tV (X.val j)
 ·rw[pj]
  refine C.pO hw X j t _ (fun k=> .inr (.inr ⟨⟨t,q⟩,k⟩)) (fun _=>rfl) ?_
  simp only[q.property.2,show(-1:ℤ)≠1 by decide,↓reduceIte]
  exact((C.pN X j t q).xV.tV (C.ip X j)).tV (X.val j)
lemma rZ(a b:cm aj C.aI):
  C.bx hw X (C.aF hw (.inl a)) (C.aF hw (.inl b))=0:=by
 refine(C.jH hw X a.1 a.2.2).cU a.2.1 _ (fun _ he=> ?_)
 cases (C.aF hw).injective he
lemma r0(a b:cm aj C.aI):
  C.bx hw X (C.aF hw (.inr a)) (C.aF hw (.inr b))=0:=by
 refine(C.jH hw X b.1 b.2.2).dV b.2.1 _ (fun _ he=> ?_)
 cases (C.aF hw).injective he
lemma lu(a b:cm aj C.aI)(h:a.1≠b.1):
  C.bx hw X (C.aF hw (.inl a)) (C.aF hw (.inr b))=0:=by
 refine(C.jH hw X a.1 a.2.2).cU a.2.1 _ (fun _ he=>h ?_)
 have e:=Sum.inr.inj ((C.aF hw).injective he)
 have hr:=congrArg Sigma.fst e
 exact hr
lemma od(a b:cm aj C.aI)(h:a.1≠b.1):
  C.bx hw X (C.aF hw (.inr a)) (C.aF hw (.inl b))=0:=by
 rw[←C.fw hw X,Matrix.star_apply,C.lu hw X b a (Ne.symm h),star_zero]
lemma pP(i:Fin m)(k l:C.aI i)(p q:(aj i).gk):
  C.bx hw X (C.aF hw (.inl ⟨i,k,p⟩)) (C.aF hw (.inr ⟨i,l,q⟩))=
   if p=q then X.val i k l else 0:=by
 split
 ·subst q
  exact(C.jH hw X i p).gB k l
 ·rename_i h
  refine(C.jH hw X i p).cU k _ (fun _ he=>h ?_)
  have e:=Sum.inr.inj ((C.aF hw).injective he)
  exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj e).2)
lemma r2(i:Fin m)(k l:C.aI i)(p q:(aj i).gk):
  C.bx hw X (C.aF hw (.inr ⟨i,k,p⟩)) (C.aF hw (.inl ⟨i,l,q⟩))=
   if p=q then star (X.val i l k)else 0:=by
 rw[←C.fw hw X,Matrix.star_apply,C.pP hw X i l k q p]
 by_cases h:p=q
 ·subst q;simp
 ·simp[h,Ne.symm h]
end af.aE.au
namespace af.aE.au
variable{G:Type*}[Group G]{m:ℕ}{D V:Type}{aj:Fin m→dn G m}
omit [Group G]in
private lemma qF(r:dn G m)(p:r.gk):r.iq (r.next p)=p:=by
 induction p using Fin.lastCases<;>simp[dn.next,dn.iq]
omit [Group G]in
private lemma qG(r:dn G m)(p:r.gk):r.next (r.iq p)=p:=by
 induction p using Fin.cases<;>simp[dn.next,dn.iq]
variable(C:au aj D V)[Fintype V][Fintype D](hw:∀i j,aQ (aj i).eu j=if i=j then 1 else 0)(X:unitary (cE.a9 C.aI))
private lemma km(x y:D):
  C.bx hw X (C.aa.σ x) y=C.bx hw X x (C.aa.σ y)∧
  (C.bx hw X (C.aa.σ x) y≠0→C.aa.aR x=(C.aa.aR y)⁻¹):=by
 obtain⟨a,rfl⟩:=(C.aF hw).surjective x
 obtain⟨b,rfl⟩:=(C.aF hw).surjective y
 rcases a with⟨i,k,p⟩ | ⟨i,k,p⟩<;>rcases b with⟨j,l,q⟩ | ⟨j,l,q⟩
 ·rw[(C.dk hw i k p).2.2.2,(C.dk hw j l q).2.2.2]
  simp[C.rZ]
 ·rw[(C.dk hw i k p).2.2.2,(C.dm hw j l q).2.2.2]
  by_cases h:i=j
  ·subst j
   rw[C.pP,C.pP,(C.dk hw i k p).2.2.1,
    (C.dm hw i l q).2.2.1,inv_inv]
   have he:(aj i).next p=q↔p=(aj i).iq q:=by
    constructor
    ·intro e;rw[←e,qF]
    ·intro e;rw[e,qG]
   simp only[he]
   refine⟨trivial, ?_⟩
   intro gU
   by_cases hp:p=(aj i).iq q
   ·rw[hp]
   ·exact(gU (if_neg hp)).elim
  ·rw[C.lu hw X _ _ h,C.lu hw X _ _ h]
   exact⟨rfl,fun hn=>(hn rfl).elim⟩
 ·rw[(C.dm hw i k p).2.2.2,(C.dk hw j l q).2.2.2]
  by_cases h:i=j
  ·subst j
   rw[C.r2,C.r2,(C.dm hw i k p).2.2.1,
    (C.dk hw i l q).2.2.1]
   have he:p=(aj i).next q↔(aj i).iq p=q:=by
    constructor
    ·intro e;rw[e,qF]
    ·intro e;rw[←e,qG]
   simp only[he]
   refine⟨trivial, ?_⟩
   intro gU
   by_cases hp:(aj i).iq p=q
   ·rw[hp]
   ·exact(gU (if_neg hp)).elim
  ·rw[C.od hw X _ _ h,C.od hw X _ _ h]
   exact⟨rfl,fun hn=>(hn rfl).elim⟩
 ·rw[(C.dm hw i k p).2.2.2,(C.dm hw j l q).2.2.2]
  simp[C.r0]
lemma r3(x y:D):
  C.bx hw X (C.aa.σ x) y=C.bx hw X x (C.aa.σ y):=
 (C.km hw X x y).1
lemma ro(x y:D):
  C.bx hw X (C.aa.σ x) y≠0→C.aa.aR x=(C.aa.aR y)⁻¹:=
 (C.km hw X x y).2
lemma sD(x:D):C.bx hw X x (C.aa.σ x)=0:=by
 obtain⟨a,rfl⟩:=(C.aF hw).surjective x
 rcases a with⟨i,k,p⟩ | ⟨i,k,p⟩
 ·rw[(C.dk hw i k p).2.2.2,C.rZ]
 ·rw[(C.dm hw i k p).2.2.2,C.r0]
end af.aE.au
namespace bX
section
open Matrix Module MeasureTheory
open scoped Matrix.Norms.L2Operator lp ComplexConjugate
namespace ak
open c0 al aG
open scoped Classical
variable{D A:Type*}[Fintype D][Group A]
lemma kK(M Q:Matrix D D ℂ)
  (hM:M∈unitary (Matrix D D ℂ))(hQ:Q∈unitary (Matrix D D ℂ))
  (hc:Q*M*star Q=star M):
  let _:=isStarNormal_of_mem_unitary (aY (A:=A) hM)
  ak.phase (aJ (A:=A) M)≤
   ((Fintype.card D:ℝ)-b6 M)/2:=by
 let L:=Matrix.toEuclideanCLM (n:=D) (𝕜:=ℂ)
 let e:=(WithLp.linearEquiv 2 ℂ (D→ℂ)).symm
 let E:=(dr M).map (e:(D→ℂ)→ₗ[ℂ] EuclideanSpace ℂ D)
 have hE (v:E):L M (v:EuclideanSpace ℂ D)=v:=by
  obtain⟨w,hw,he⟩:=v.property
  rw[←he]
  change WithLp.toLp 2 (M.mulVec w)=WithLp.toLp 2 w
  rw[(dC M w).mp hw]
 have xW:=Unitary.map_mem L hM
 have zc:=Unitary.map_mem L hQ
 have zd:L Q*L M*star (L Q)=star (L M):=by
  rw[←map_star,←map_mul,←map_mul,hc,map_star]
 let _:=isStarNormal_of_mem_unitary xW
 let _:=isStarNormal_of_mem_unitary (aY (A:=A) hM)
 change ak.phase (aJ (A:=A) M)≤_
 rw[mJ M hM]
 have h:=ka (L M) (L Q) xW zc zd
  (EuclideanSpace.basisFun D ℂ) E hE
 have hd:Module.finrank ℂ E=b6 M:=e.finrank_map_eq (dr M)
 rw[hd]at h
 simpa only[finrank_euclideanSpace]using h
end ak
namespace ak
open Matrix aG
open scoped Classical
variable{D:Type*}[Fintype D]
variable{A:Type*}[Group A]
lemma kL(θ:Equiv.Perm D)(u:D→ℂ):
  aJ (A:=A) (bw θ u)=av θ u (fun _↦(1:A)):=by
 ext f ⟨d,a⟩
 simp only[c8,bw]
 rw[Finset.sum_eq_single (θ⁻¹ d)]
 ·simp[av,mul_apply_eq_comp]
 ·intro j _ hj
  have h:d≠θ j:=by intro he;apply hj;simp[he]
  simp[h]
 ·simp
end ak
end
end bX
namespace af.aE
open bX bX.aG bX.al bX.ak bX.c0
open scoped Classical ComplexOrder Matrix.Norms.L2Operator
variable{D G:Type*}[Fintype D][Group G]
lemma fF(σ:Equiv.Perm D)(c:D→G)(Q:Matrix D D ℂ)
  (pQ:∀x y,Q (σ x) y=Q x (σ y))
  (iM:∀x y,Q (σ x) y≠0→c x=(c y)⁻¹):
  a4 σ (fun x=>(c x)⁻¹)*aJ Q*
   a4 σ (fun x=>(c x)⁻¹)=aJ Q:=by
 ext f ⟨i,a⟩
 obtain⟨x,rfl⟩:=σ.surjective i
 simp only[mul_apply_eq_comp,gE,c8,
  Equiv.symm_apply_apply,inv_inv]
 rw[←Equiv.sum_comp σ]
 apply Finset.sum_congr rfl
 intro y _
 rw[σ.symm_apply_apply,←pQ]
 by_cases h:Q (σ x) y=0
 ·simp[h]
 ·rw[iM x y h,mul_inv_cancel_left]
lemma lv(σ:Equiv.Perm D)(c:D→G)(Q:Matrix D D ℂ)
  (m7:∀x,Q x (σ x)=0):
  ak.trace (a4 σ (fun x=>(c x)⁻¹)*aJ Q)=0:=by
 rw[ak.lj]
 apply Finset.sum_eq_zero
 intro i _
 obtain⟨x,rfl⟩:=σ.surjective i
 simp only[mul_apply_eq_comp,gE,c8,Equiv.symm_apply_apply]
 apply Finset.sum_eq_zero
 intro j _
 by_cases h:j=σ x
 ·rw[h,m7,zero_mul]
 ·simp[delta,Prod.mk.injEq,h]
lemma kM(σ θ:Equiv.Perm D)(c:D→G)(u:D→ℂ):
  a4 σ (fun x=>(c x)⁻¹)*aJ (bw θ u)=
   av (σ*θ) u (fun d=>(c (θ d))⁻¹):=by
 rw[kL,av,←mul_assoc,nn]
 simp only[mul_one,av]
variable[Nonempty D]
lemma lx(σ:Equiv.Perm D)(c:D→G)(Q:Matrix D D ℂ)
  (hQ:Q∈unitary (Matrix D D ℂ))(vc:star Q=Q)
  (pQ:∀x y,Q (σ x) y=Q x (σ y))
  (iM:∀x y,Q (σ x) y≠0→c x=(c y)⁻¹)
  (m7:∀x,Q x (σ x)=0):
  let _:=isStarNormal_of_mem_unitary
   (mul_mem (da σ (fun x=>(c x)⁻¹)) (aY hQ))
  ak.phase (a4 σ (fun x=>(c x)⁻¹)*aJ Q)=
   (Fintype.card D:ℝ)/4:=by
 have hU:=mul_mem (da σ (fun x=>(c x)⁻¹)) (aY hQ)
 let _:=isStarNormal_of_mem_unitary hU
 have uB:Q*Q=1:=by simpa only[vc]using hQ.1
 have hu:(a4 σ (fun x=>(c x)⁻¹)*aJ Q)^2=1:=by
  rw[pow_two,←mul_assoc,fF σ c Q pQ iM,
   ←c3,uB,er]
 rw[ak.phase,lU _ hU hu,←dU,
  ak.s4,lv σ c Q m7]
 simp
lemma kd(σ θ:Equiv.Perm D)(γ:D→ℝ)(c:D→G)
  (Q:Matrix D D ℂ)(cY:∀d,θ (θ d)=d)(s9:∀d,γ (θ d)=-γ d)
  (hQ:Q∈unitary (Matrix D D ℂ))(vc:star Q=Q)
  (pQ:∀x y,Q (σ x) y=Q x (σ y))
  (iM:∀x y,Q (σ x) y≠0→c x=(c y)⁻¹)
  (m7:∀x,Q x (σ x)=0):
  let _:=isStarNormal_of_mem_unitary (ar (σ*θ)
   (fun d=>ai (γ d)) (fun d=>(c (θ d))⁻¹) (fun _=>ay _))
  ak.phase (av (σ*θ)
   (fun d=>ai (γ d)) (fun d=>(c (θ d))⁻¹))≤
   (Fintype.card D:ℝ)/4+
     ((Fintype.card D:ℝ)-b6 (Q*bw θ (fun d=>ai (γ d))))/2:=by
 let S:=a4 σ (fun x=>(c x)⁻¹)
 let T:=bw θ (fun d=>ai (γ d))
 have hS:S∈unitary (ak.ab D G):=da _ _
 have hT:T∈unitary (Matrix D D ℂ):=
  jo θ _ (fun d=>ay _)
 have w6:star T=T:=
  f5 θ cY _ (fun d=>by rw[s9,dw])
 have uB:Q*Q=1:=by simpa only[vc]using hQ.1
 have tQ:Q*(Q*T)*star Q=star (Q*T):=by
  rw[←mul_assoc,uB,one_mul,star_mul,w6]
 have hb:=kK (A:=G) (Q*T) Q (mul_mem hQ hT) hQ tQ
 let U:ak.aZ (D:=D) (A:=G):=
  ⟨S*aJ Q,(fa _).mpr
    ((ea σ (fun x=>(c x)⁻¹)).mul (cw _))⟩
 let V:ak.aZ (D:=D) (A:=G):=
  ⟨aJ (Q*T),(fa _).mpr (cw _)⟩
 have hU:U∈unitary (ak.aZ (D:=D) (A:=G)):=
  (bf.ck _ U).mpr (mul_mem hS (aY hQ))
 have hV:V∈unitary (ak.aZ (D:=D) (A:=G)):=
  (bf.ck _ V).mpr (aY (mul_mem hQ hT))
 have xd:((U*V:ak.aZ (D:=D) (A:=G)):
   ak.ab D G)=av (σ*θ)
    (fun d=>ai (γ d)) (fun d=>(c (θ d))⁻¹):=by
  change(S*aJ Q)*aJ (Q*T)=_
  rw[c3,←mul_assoc,mul_assoc S,←c3,uB,
   er,mul_one]
  exact kM σ θ c _
 let _:=isStarNormal_of_mem_unitary (ar (σ*θ)
  (fun d=>ai (γ d)) (fun d=>(c (θ d))⁻¹) (fun d=>ay _))
 let _:=isStarNormal_of_mem_unitary (mul_mem hS (aY hQ))
 let _:=isStarNormal_of_mem_unitary (aY (A:=G) (mul_mem hQ hT))
 have xD:ak.phase (av (σ*θ)
   (fun d=>ai (γ d)) (fun d=>(c (θ d))⁻¹))≤
   ak.phase (S*aJ Q)+
    ak.phase (aJ (A:=G) (Q*T)):=by
  simpa only[xd]using rl U V hU hV
 exact xD.trans (add_le_add (lx σ c Q hQ vc pQ iM m7).le hb)
end af.aE
namespace af
lemma kN{G:Type u}[Group G]{m n:ℕ}
  (w:Fin m→b1 G n)
  (inj:Function.Injective
    ((QuotientGroup.mk' (Subgroup.normalClosure (Set.range w))).comp
      (Monoid.Coprod.inl:G→*b1 G n))):
  ∃(H:Type u) (_:Group H) (ι:G→*H) (x:Fin n→H),
   Function.Injective ι∧∀i,Monoid.Coprod.lift ι (FreeGroup.lift x) (w i)=1:=by
 let N:=Subgroup.normalClosure (Set.range w)
 let q:=QuotientGroup.mk' N
 let ι:=q.comp (Monoid.Coprod.inl:G→*b1 G n)
 let x (j:Fin n):=q (Monoid.Coprod.inr (FreeGroup.of j))
 refine⟨b1 G n⧸N,inferInstance,ι,x,inj, ?_⟩
 have he:q=Monoid.Coprod.lift ι (FreeGroup.lift x):=by
  refine Monoid.Coprod.lift_unique rfl ?_
  apply FreeGroup.ext_hom
  intro j
  rw[FreeGroup.lift_apply_of]
  rfl
 intro i
 rw[←he]
 exact(QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨i,rfl⟩)
end af
namespace af
open bX.c0 aE
variable{G:Type u}[Group G]{m:ℕ}
namespace aE
lemma ly(aj:Fin m→dn G m)
  (hw:∀i j,aQ (aj i).eu j=if i=j then 1 else 0):
  ja aj:=by
 classical
 intro D V _ _ C hc hp p ht
 let:Nonempty D:=⟨p⟩
 apply C.gj hc hp hw p ht
 intro γ s9
 obtain⟨X,hX⟩:=C.rY hw γ s9
 refine⟨b6 (C.lq hw X γ),hX, ?_⟩
 exact kd C.aa.σ C.aa.θ γ C.aa.aR (C.bx hw X)
  C.aa.a2 s9 (C.nt hw X) (C.fw hw X)
  (C.r3 hw X) (C.ro hw X) (C.sD hw X)
end aE
lemma mM(w:Fin m→b1 G m)
  (hw:∀i j,aQ (w i) j=if i=j then 1 else 0):
  Function.Injective (kO w):=
 iz ly w hw
lemma nv(w:Fin m→b1 G m)
  (hw:∀i j,aQ (w i) j=if i=j then 1 else 0):
  ∃(H:Type u) (_:Group H) (ι:G→*H) (x:Fin m→H),
   Function.Injective ι∧∀i,Monoid.Coprod.lift ι (FreeGroup.lift x) (w i)=1:=
 kN w (mM w hw)
end af
section
lemma s7:OMA.R_wp_whitehead_conjecture_R2.H1:=by
 intro G _ m w hw g hg
 obtain⟨H,_,f,x,hf,hx⟩:=af.nv w fun i j=>by
  let e:FreeGroup (Fin m)→*Multiplicative ℤ:=
   FreeGroup.lift (fun k=>Multiplicative.ofAdd (if k=j then(1:ℤ)else 0))
  have h:e (w i).snd=e (FreeGroup.of i):=by
   have h:=congrArg (Abelianization.lift e) (hw i)
   rwa[Abelianization.lift_apply_of,Abelianization.lift_apply_of]at h
  refine(congrArg Multiplicative.toAdd (h.trans FreeGroup.lift_apply_of)).trans ?_
  split_ifs<;>rfl
 have hn:Subgroup.normalClosure (Set.range w)≤
   (Monoid.Coprod.lift f (FreeGroup.lift x)).ker:=
  Subgroup.normalClosure_le_normal (by rintro _ ⟨i,rfl⟩;exact hx i)
 have hk:=hn hg
 rw[MonoidHom.mem_ker,Monoid.Coprod.lift_apply_inl]at hk
 exact hf (hk.trans f.map_one.symm)
end
theorem OMA.solution:OMA.R_wp_whitehead_conjecture_R2.H1:=s7
