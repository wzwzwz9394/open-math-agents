import OMAReductions.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R3
open _root_ renaming DecidableEq->De,Equiv.Perm->Eu,Finset->Fn,Fintype->Ft,Fintype.card->Fi,
 Function.Embedding.ext->Fu,mul_le_mul_of_nonneg_left->AE,mul_le_mul_of_nonneg_right->AC,
 Function.Injective->In,Nat.cast_nonneg->AP
open Real renaming exp->AB,log->rq

/-
Credit: @GusEllerm
This file contains a shortened port of parts of the Lean proof of the polynomial diameter bound for alternating groups by
Matija Bucić, https://github.com/mbucic4/polynomial-diameter-palomar (commit 9834e442632fb44b1041533d8567e115e70bf31a,
folder BabaiDiameter/), licensed under the Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0. Changes: ported to
Lean 4.33.1, merged into one file, only the needed declarations kept, comments removed, names and layout shortened.
The bridge to the statement of this step at the end of the file is new.
-/
section
namespace ag
section
open Finset
namespace ai
variable{A B G C:Type*}[Ft A][Ft B][Ft G][Ft C]
def sq(f:B→ℝ):ℝ:=∑z,(f z)^2
lemma jE (w : C → ℝ) (u v : C → B → ℝ) (da : B → ℝ) (r R : ℝ)
  (hw:∀c,0≤w c)(x5:∑c,w c=1)
  (kX:sq da=∑c,w c*(∑z,u c z*v c z))
  (a7:∑c,w c*sq (u c)≤r^2*sq da)
  (hv:∀c,sq (v c)≤R^2):
  sq da≤(r*R)^2:=by
 let a (c:C):=∑z,u c z*v c z
 have wz:∑c,w c*a c=sq da:=kX.symm
 have wA:0≤∑c,(w c*(a c)^2-2*sq da*(w c*a c)+(sq da)^2*w c):=by
  apply sum_nonneg
  intro c _
  convert mul_nonneg (hw c) (sq_nonneg (a c-sq da))using 1
  ring
 rw[sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,wz,x5]at wA
 have ui:∑c,w c*(a c)^2≤r^2*sq da*R^2:=by
  calc
   _≤∑c,w c*sq (u c)*R^2:=by
    apply sum_le_sum
    intro c _
    rw[mul_assoc]
    apply AE _ (hw c)
    exact(sum_mul_sq_le_sq_mul_sq univ (u c) (v c)).trans
          (AE (hv c) (sum_nonneg fun _ _=>sq_nonneg _))
   _≤_:=by rw[←sum_mul];exact AC a7 (sq_nonneg _)
 by_contra! h
 have hp:0<sq da:=lt_of_le_of_lt (sq_nonneg _) h
 nlinarith only[wA,ui,mul_pos (sub_pos.mpr h) hp]
structure cb(G A B:Type*)[Ft G]where
 w:G→ℝ
 aK:∀g,0≤w g
 bH:∑g,w g=1
 p:G→Eu A
 s:G→B→B
namespace cb
variable(W:cb G A B)
def bg(f:A→B→ℝ)(x:A)(z:B):ℝ:=
 ∑g,W.w g*f (W.p g x) (W.s g z)
def ft(e:A→ℝ)(x:A):ℝ:=∑g,W.w g*e (W.p g x)
omit [Ft B]in
lemma q0(e:A→ℝ):∑x,W.ft e x=∑x,e x:=by
 unfold ft
 rw[sum_comm]
 simp only[←mul_sum,Equiv.sum_comp,←sum_mul,W.bH,one_mul]
omit [Ft A] [Ft B]in
lemma nL{f:A→B→ℝ}(hf:∀x z, |f x z| ≤1)(x:A)(z:B):
  |W.bg f x z| ≤1:=by
 calc
  _≤∑g, |W.w g*f (W.p g x) (W.s g z)| :=abs_sum_le_sum_abs _ _
  _≤∑g,W.w g:=by
   apply sum_le_sum
   intro g _
   rw[abs_mul,abs_of_nonneg (W.aK g)]
   exact mul_le_of_le_one_right (W.aK g) (hf _ _)
  _=1:=W.bH
omit [Ft A] [Ft B]in
lemma q1{f h:A→B→ℝ}{e:A→ℝ}
  (hd:∀x z, |f x z-h x z| ≤e x)(x:A)(z:B):
  |W.bg f x z-W.bg h x z| ≤W.ft e x:=by
 unfold bg ft
 rw[←sum_sub_distrib]
 apply(abs_sum_le_sum_abs _ _).trans
 apply sum_le_sum
 intro g _
 rw[←mul_sub,abs_mul,abs_of_nonneg (W.aK g)]
 exact AE (hd _ _) (W.aK g)
variable(db:A→Prop)[DecidablePred db]
def gU:ℕ→A→ℝ
 | 0=>fun _=>0
 | q+1=>fun x=>(if db x then 1 else 0)+W.ft (gU q) x
omit [Ft A] [Ft B]in
lemma cv(q:ℕ)(x:A):0≤W.gU db q x:=by
 induction q generalizing x with
 | zero=>exact le_rfl
 | succ q ih=>
  rw[gU]
  exact add_nonneg (by split<;>simp)
   (sum_nonneg fun g _=>mul_nonneg (W.aK g) (ih _))
omit [Ft B]in
lemma q2(q:ℕ):
  ∑x,W.gU db q x=(q:ℝ)*∑x:A,(if db x then(1:ℝ)else 0):=by
 induction q with
 | zero=>simp[gU]
 | succ q ih=>
  simp only[gU,sum_add_distrib,W.q0,ih,Nat.cast_succ]
  ring
variable(H:A→(B→ℝ)→Prop)
def aY(f:A→B→ℝ):Prop:=∀x,H x (f x)
def sT (f:A→B→ℝ)(x:A):B→ℝ:=
 if db x then 0 else W.bg f x
omit [Ft A] [Ft B]in
lemma kO(q:ℕ){f:A→B→ℝ}(hf:∀x z, |f x z| ≤1):
  (∀x z, |(W.bg^[q] f) x z| ≤1)∧
  (∀x z, |(W.bg^[q] f) x z-((W.sT db)^[q] f) x z| ≤W.gU db q x):=by
 induction q with
 | zero=>exact⟨hf,by simp[gU]⟩
 | succ q ih=>
  rw[Function.iterate_succ_apply',Function.iterate_succ_apply']
  refine⟨W.nL ih.1, ?_⟩
  intro x z
  rw[gU,sT]
  by_cases hx:db x
  ·simp only[hx,↓reduceIte]
   simp only[Pi.zero_apply,sub_zero]
   exact(W.nL ih.1 x z).trans (le_add_of_nonneg_right
    (sum_nonneg fun g _=>mul_nonneg (W.aK g) (W.cv db q _)))
  ·simp only[hx,↓reduceIte,zero_add]
   exact W.q1 ih.2 x z
omit [Ft A]in
lemma kY(r R:ℝ)(hr:0≤r)(hR:0≤R)
  (hz:∀x,H x 0)
  (dF:∀f,aY H f→aY H (W.bg f))
  (e4:∀(f:A→B→ℝ) (M:ℝ),aY H f→
    (∀y,sq (f y)≤M^2)→∀x,¬db x→sq (W.bg f x)≤(r*M)^2)
  (q:ℕ){f:A→B→ℝ}(hf:aY H f)
  (eR:∀x z, |f x z| ≤1)(uj:∀x,sq (f x)≤R^2)
  (x:A)(z:B):
  |(W.bg^[q] f) x z| ≤W.gU db q x+r^q*R:=by
 have sL (j:ℕ):aY H ((W.sT db)^[j] f)∧
   ∀y,sq (((W.sT db)^[j] f) y)≤(r^j*R)^2:=by
  induction j with
  | zero=>simpa using And.intro hf uj
  | succ j ih=>
   rw[Function.iterate_succ_apply']
   constructor
   ·intro y
    rw[sT]
    split
    ·exact hz _
    ·exact dF _ ih.1 _
   ·intro y
    rw[sT]
    split
    ·simp only[sq,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
           zero_pow,sum_const_zero]
     exact sq_nonneg _
    ·next hy=>
     rw[pow_succ' r j,mul_assoc]
     exact e4 _ _ ih.1 ih.2 _ hy
 have vl:(((W.sT db)^[q] f) x z)^2≤(r^q*R)^2:=
  (single_le_sum (f:=fun y=>(((W.sT db)^[q] f) x y)^2)
    (fun _ _=>sq_nonneg _) (mem_univ z)).trans ((sL q).2 x)
 have wB: |((W.sT db)^[q] f) x z| ≤r^q*R:=by
  rw[←sq_abs]at vl
  exact le_of_sq_le_sq vl (by positivity)
 simpa only[sub_add_cancel]using
  (abs_add_le ((W.bg^[q] f) x z-((W.sT db)^[q] f) x z)
    (((W.sT db)^[q] f) x z)).trans (add_le_add ((W.kO db q eR).2 x z) wB)
end cb
lemma kp(p:A→B→ℝ)(u bound:A→ℝ)(F:A→B→ℝ)
  (hp:∀x z,0≤p x z)(hu:∀x,0≤u x)
  (sU:(∑x,∑z,p x z)=∑x,u x)
  (hb:∀x,0≤bound x)(h1:∀x z,F x z≤1)
  (x6:∀x z,F x z≤bound x):
  (∑x,∑z,p x z*F x z)≤(∑x,u x*bound x)+
    (∑x, |(∑z,p x z)-u x|)/2:=by
 let m (x:A):=∑z,p x z
 have zR (x:A):(∑z,p x z*F x z)≤u x*bound x+
   (|m x-u x| +(m x-u x))/2:=by
  let t:=min 1 (bound x)
  have h0:0≤t:=le_min zero_le_one (hb x)
  have kq:t≤1:=min_le_left _ _
  calc
   _≤ m x*t:=by
    unfold m
    rw[sum_mul]
    exact sum_le_sum fun z _=>AE (le_min (h1 x z) (x6 x z)) (hp x z)
   _=u x*t+(m x-u x)*t:=by ring
   _≤_:=by
    apply add_le_add (AE (min_le_right _ _) (hu x))
    rcases le_total 0 (m x-u x)with h | h
    ·rw[abs_of_nonneg h]
     linarith only[mul_le_of_le_one_right h kq]
    ·rw[abs_of_nonpos h]
     linarith only[mul_nonpos_of_nonpos_of_nonneg h h0]
 have h:=sum_le_sum (s:=univ) fun x _=>zR x
 have iL:(∑x,(m x-u x))=0:=by
  rw[sum_sub_distrib,show(∑x,m x)=∑x,u x from sU,sub_self]
 have nM (a:A→ℝ):(∑x,a x/2)=(∑x,a x)/2:=by
  simp only[div_eq_mul_inv,sum_mul]
 rw[sum_add_distrib,nM,sum_add_distrib,iL,add_zero]at h
 exact h
lemma cb.kr(W:cb G A B)(db:A→Prop)[DecidablePred db]
  (H:A→(B→ℝ)→Prop)(hz:∀x,H x 0)
  (dF:∀f,cb.aY H f→cb.aY H (W.bg f))
  (w:A→C→ℝ)(Y:A→C→A)(U:A→(B→ℝ)→C→B→ℝ)
  (hw:∀x t,0≤w x t)(x5:∀x,∑t,w x t=1)
  (kX:∀x (f:A→B→ℝ) (v:B→ℝ),
    (∑z,v z*W.bg f x z)=
      ∑t,w x t*(∑z,U x v t z*f (Y x t) z))
  (r R:ℝ)(hr:0≤r)(hR:0≤R)
  (a7:∀x,¬db x→∀v,H x v→∑t,w x t*sq (U x v t)≤r^2*sq v)
  (q:ℕ){f:A→B→ℝ}(hf:cb.aY H f)
  (eR:∀x z, |f x z| ≤1)(uj:∀x,sq (f x)≤R^2)
  (p:A→B→ℝ)(hp:∀x z,0≤p x z)(ek:(∑x,∑z,p x z)=1)
  (c:ℝ)(hc:0≤c)(ks:(∑_x:A,c)=1):
  (∑x,∑z,p x z* |(W.bg^[q] f) x z|)≤
    (∑x, |(∑z,p x z)-c|)/2+
    (q:ℝ)*(c*∑x:A,if db x then(1:ℝ)else 0)+r^q*R:=by
 have dc:∀(F:A→B→ℝ) (M:ℝ),cb.aY H F→
   (∀y,sq (F y)≤M^2)→∀x,¬db x→sq (W.bg F x)≤(r*M)^2:=by
  intro F M hF zS x hx
  apply jE (w x) (U x (W.bg F x)) (fun t=>F (Y x t)) _ r M (hw x) (x5 x)
  ·simpa only[sq,pow_two]using kX x F (W.bg F x)
  ·exact a7 x hx _ (dF F hF x)
  ·exact fun _=>zS _
 have ht:=W.kY db H r R hr hR hz dF dc q hf eR uj
 have iM:=kp p (fun _=>c) (fun x=>W.gU db q x+r^q*R)
  (fun x z=> |(W.bg^[q] f) x z|) hp (fun _=>hc) (ek.trans ks.symm)
  (fun x=>add_nonneg (W.cv db q x) (by positivity))
  (W.kO db q eR).1 ht
 have he:(∑x,c*(W.gU db q x+r^q*R))=
   (q:ℝ)*(c*∑x:A,if db x then(1:ℝ)else 0)+r^q*R:=by
  simp only[mul_add,sum_add_distrib]
  rw[←mul_sum,W.q2,←sum_mul,ks]
  ring
 rw[he]at iM
 exact iM.trans_eq (by ring)
end ai
end
section
namespace b1
open Finset
variable{α:Type*}[De α]
def dX(A:Fn α)(f:α→ℝ):ℝ:=
 ∑x∈A,∑y∈A.erase x,f x*f y
lemma kZ(A:Fn α)(f:α→ℝ):
  dX A f=(∑x∈A,f x)^2-∑x∈A,f x^2:=by
 unfold dX
 rw[sq,sum_mul,←sum_sub_distrib]
 apply sum_congr rfl
 intro x hx
 rw[←mul_sum,←sum_erase_add _ f hx]
 ring
lemma k0(A:Fn α)(f:α→ℝ):
  (A.card:ℝ)*dX A f≤((A.card:ℝ)-1)*(∑x∈A,f x)^2:=by
 have cs:=sum_mul_sq_le_sq_mul_sq A (fun _=>(1:ℝ)) f
 simp only[one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one]at cs
 rw[kZ]
 linarith only[cs]
lemma e5(U:Fn α)(k:ℕ)(f:Fn α→α→ℝ):
  (∑S∈U.powersetCard (k+1),∑x∈S,f S x)=
    ∑R∈U.powersetCard k,∑x∈U\R,f (insert x R) x:=by
 rw[sum_sigma',sum_sigma']
 refine sum_bij' (fun p _=>⟨p.1.erase p.2,p.2⟩)
  (fun p _=>⟨insert p.2 p.1,p.2⟩) ?_ ?_ ?_ ?_ ?_
 ·rintro⟨S,x⟩ h
  rcases mem_sigma.mp h with⟨hS,hx⟩
  rcases mem_powersetCard.mp hS with⟨hs,hc⟩
  refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset x S).trans hs, ?_⟩,
   mem_sdiff.mpr ⟨hs hx,notMem_erase _ _⟩⟩
  change(S.erase x).card=k
  rw[card_erase_of_mem hx,hc,Nat.add_sub_cancel]
 ·rintro⟨R,x⟩ h
  rcases mem_sigma.mp h with⟨hR,hx⟩
  rcases mem_powersetCard.mp hR with⟨hs,hc⟩
  rcases mem_sdiff.mp hx with⟨hu,hn⟩
  refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hu hs, ?_⟩,mem_insert_self _ _⟩
  change(insert x R).card=k+1
  rw[card_insert_of_notMem hn,hc]
 ·rintro⟨S,x⟩ h
  have hx:x∈S:=(mem_sigma.mp h).2
  simp only[insert_erase hx]
 ·rintro⟨R,x⟩ h
  have hx:x∉R:=(mem_sdiff.mp (mem_sigma.mp h).2).2
  simp only[erase_insert hx]
 ·rintro⟨S,x⟩ h
  have hx:x∈S:=(mem_sigma.mp h).2
  simp only[insert_erase hx]
def q3(f:Fn α→ℝ)(S:Fn α):=∑x∈S,f (S.erase x)
def k1(U:Fn α)(f:Fn α→ℝ)(R:Fn α):=
 ∑x∈U\R,f (insert x R)
private lemma p0(f:Fn α→ℝ){B:Fn α}{x:α}(hx:x∉B):
  q3 f (insert x B)=f B+∑y∈B,f (insert x (B.erase y)):=by
 unfold q3
 rw[sum_insert hx,erase_insert hx]
 congr 1
 apply sum_congr rfl
 intro y hy
 rw[erase_insert_of_ne (show x≠y from fun h=>hx (h.symm▸hy))]
lemma iN (U : Fn α) (k : ℕ) (f : Fn α → ℝ) :
  (∑S∈U.powersetCard (k+2),(q3 f S)^2)=
    ((U.card - (k+1) : ℕ) : ℝ) * (∑ B ∈ U.powersetCard (k+1), f B ^ 2) +
      ∑R∈U.powersetCard k,dX (U\R) (fun x=>f (insert x R)):=by
 let g:=fun(B:Fn α) (y:α)=>∑x∈U\B,f B*f (insert x (B.erase y))
 calc
  _=∑S∈U.powersetCard (k+2),∑x∈S,f (S.erase x)*q3 f S:=by
   apply sum_congr rfl
   intro S _
   rw[←sum_mul,sq]
   rfl
  _=∑B∈U.powersetCard (k+1),∑x∈U\B,
          f ((insert x B).erase x)*q3 f (insert x B):=
    e5 U (k+1) (fun S x=>f (S.erase x)*q3 f S)
  _=∑B∈U.powersetCard (k+1),
          (((U.card-(k+1):ℕ):ℝ)*(f B)^2+∑y∈B,g B y):=by
   apply sum_congr rfl
   intro B hB
   have hc:(U\B).card=U.card-(k+1):=by
    rw[card_sdiff_of_subset (mem_powersetCard.mp hB).1,(mem_powersetCard.mp hB).2]
   have sV:((U.card-(k+1):ℕ):ℝ)*(f B)^2=
          ∑_x∈U\B,f B^2:=by rw[sum_const,hc,nsmul_eq_mul]
   unfold g
   rw[sV,sum_comm (s:=B),←sum_add_distrib]
   apply sum_congr rfl
   intro x hx
   have hn:=(mem_sdiff.mp hx).2
   rw[erase_insert hn,p0 f hn,mul_add,mul_sum,sq]
  _=_:=by
   rw[sum_add_distrib,←mul_sum,e5 U k g]
   congr 1
   apply sum_congr rfl
   intro R _
   unfold dX
   apply sum_congr rfl
   intro y hy
   unfold g
   rw[erase_insert (mem_sdiff.mp hy).2,sdiff_insert]
lemma k2(U:Fn α)(k:ℕ)(hk:k+2≤U.card)
  (f:Fn α→ℝ):
  ((U.card - k : ℕ) : ℝ) * (∑ S ∈ U.powersetCard (k+2), (q3 f S)^2) ≤
    ((U.card - k : ℕ) : ℝ) * (((U.card - (k+1) : ℕ) : ℝ) *
      ∑B∈U.powersetCard (k+1),f B^2)+
    ((U.card-(k+1):ℕ):ℝ)*(∑R∈U.powersetCard k,(k1 U f R)^2):=by
 rw[iN,mul_add]
 apply add_le_add_right
 rw[mul_sum,mul_sum]
 apply sum_le_sum
 intro R hR
 have hc:(U\R).card=U.card-k:=by
  rw[card_sdiff_of_subset (mem_powersetCard.mp hR).1,(mem_powersetCard.mp hR).2]
 have hq:((U.card-k:ℕ):ℝ)-1=((U.card-(k+1):ℕ):ℝ):=by
  rw[Nat.cast_sub (by omega:k≤U.card),Nat.cast_sub (by omega:k+1≤U.card),
   Nat.cast_add,Nat.cast_one]
  ring
 have h:=k0 (U\R) (fun x=>f (insert x R))
 rw[hc,hq]at h
 exact h
lemma eJ(U:Fn α)(k:ℕ):
  ((U.powersetCard (k+1)).card : ℝ) * ((k+1 : ℕ) : ℝ) =
    ((U.powersetCard k).card:ℝ)*((U.card-k:ℕ):ℝ):=by
 have h:=e5 U k (fun _ _=>1)
 simp only[sum_const,nsmul_eq_mul,mul_one]at h
 calc
  _=∑S∈U.powersetCard (k+1),(S.card:ℝ):=by
   rw[←nsmul_eq_mul,←sum_const]
   exact sum_congr rfl fun S hS=>congrArg Nat.cast (mem_powersetCard.mp hS).2.symm
  _=∑R∈U.powersetCard k,((U\R).card:ℝ):=h
  _=_:=by
   rw[←nsmul_eq_mul,←sum_const]
   apply sum_congr rfl
   intro R hR
   rw[card_sdiff_of_subset (mem_powersetCard.mp hR).1,(mem_powersetCard.mp hR).2]
private lemma rx{a b c j r q m x y z:ℝ}
  (ha:0<a)(hb:0<b)(hc:0<c)(hj:0<j)(hm:0< m)
  (k3:a*j=b*q)(zT:b*r=c*m)
  (h:m*x≤ m*(q*y)+q*z):
  x/j^2/a≤1/j*(y/b)+r/j*(z/m^2/c):=by
 have hx:m*a*j^2*(x/j^2/a)=m*x:=by
  calc
   _=m*(x/j^2/a*a*j^2):=by ring
   _=_:=by rw[div_mul_cancel₀ _ ha.ne',div_mul_cancel₀ _ (pow_ne_zero 2 hj.ne')]
 have hy:m*a*j^2*(1/j*(y/b))=m*(q*y):=by
  calc
   _=m*(a*j)*(1/j*j)*(y/b):=by ring
   _=m*(b*q)*1*(y/b):=by rw[k3,div_mul_cancel₀ _ hj.ne']
   _=m*(q*(y/b*b)):=by ring
   _=_:=by rw[div_mul_cancel₀ _ hb.ne']
 have hz:m*a*j^2*(r/j*(z/m^2/c))=q*z:=by
  calc
   _=m*(a*j)*(r/j*j)*(z/m^2/c):=by ring
   _=m*(b*q)*r*(z/m^2/c):=by rw[k3,div_mul_cancel₀ _ hj.ne']
   _=q*(b*r)*m*(z/m^2/c):=by ring
   _=q*(c*m)*m*(z/m^2/c):=by rw[zT]
   _=q*(z/m^2/c*c*m^2):=by ring
   _=_:=by rw[div_mul_cancel₀ _ hc.ne',div_mul_cancel₀ _ (pow_ne_zero 2 hm.ne')]
 apply(mul_le_mul_iff_right₀ (show 0< m*a*j^2 by positivity)).mp
 rw[mul_add,hx,hy,hz]
 exact h
noncomputable def aJ(U:Fn α)(t:ℕ)(f:Fn α→ℝ):ℝ:=
 (∑S∈U.powersetCard t,f S^2)/(U.powersetCard t).card
noncomputable def up(t:ℕ)(f:Fn α→ℝ)(S:Fn α):ℝ:=q3 f S/t
noncomputable def fu(U:Fn α)(t:ℕ)(f:Fn α→ℝ)(S:Fn α):ℝ:=
 k1 U f S/(U.card-t:ℕ)
private lemma k4{β:Type*}(S:Fn β)(f:β→ℝ)(r:ℝ):
  (∑x∈S,(f x/r)^2)=(∑x∈S,f x^2)/r^2:=by
 simp only[div_pow]
 simp only[div_eq_mul_inv,sum_mul]
lemma gN(U:Fn α)(k:ℕ)(hk:k+2≤U.card)
  (f:Fn α→ℝ):
  aJ U (k+2) (up (k+2) f)≤
   1/((k+2:ℕ):ℝ)*aJ U (k+1) f+
   ((k+1:ℕ):ℝ)/((k+2:ℕ):ℝ)*aJ U k (fu U k f):=by
 have hp (t:ℕ) (ht:t≤U.card):0<((U.powersetCard t).card:ℝ):=
  Nat.cast_pos.mpr (card_pos.mpr (powersetCard_nonempty.mpr ht))
 unfold aJ up fu
 rw[k4,k4]
 exact rx (hp _ hk) (hp (k+1) (by omega)) (hp k (by omega))
  (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  (eJ U (k+1)) (eJ U k) (k2 U k hk f)
end b1
end
section
open Finset
namespace di
variable{ι α:Type*}[De ι][Ft ι][Ft α]
def b7(f:(ι→α)→ℝ):Prop:=
 ∀i z,∑a,f (Function.update z i a)=0
private lemma p3(i:ι)(f:(ι→α)→ℝ)
  (h:∀z,∑a,f (Function.update z i a)=0):
  ∑z,f z=0:=by
 classical
 let e:=Equiv.funSplitAt i α
 rw[←e.symm.sum_comp f,Fintype.sum_prod_type_right]
 apply sum_eq_zero
 intro y _
 cases isEmpty_or_nonempty α with
 | inl hm=>exact sum_of_isEmpty _
 | inr hn=>
  obtain⟨b⟩:=hn
  have sL (a:α):Function.update (e.symm (b,y)) i a=e.symm (a,y):=by
   funext j
   by_cases hj:j=i
   ·subst j;simp[e,Equiv.funSplitAt]
   ·simp[e,Equiv.funSplitAt,hj]
  simpa only[sL]using h (e.symm (b,y))
variable[De α]
private lemma sW{f:(ι→α)→ℝ}(hf:b7 f)
  (S:ι→Fn α)(i:ι):
  ∑z∈Fintype.piFinset (Function.update S i univ),f z=0:=by
 classical
 let U:=Fintype.piFinset (Function.update S i univ)
 have hu:(univ:Fn (ι→α)).filter (·∈U)=U:=by ext;simp
 change∑z∈U,f z=0
 rw[←hu,sum_filter]
 apply p3 i
 intro z
 have sM (a:α):Function.update z i a∈U↔z∈U:=by
  simp only[U,Fintype.mem_piFinset]
  constructor
  ·intro h j
   by_cases hj:j=i
   ·subst j;simp
   ·simpa only[Function.update_of_ne hj]using h j
  ·intro h j
   by_cases hj:j=i
   ·subst j;simp
   ·simpa only[Function.update_of_ne hj]using h j
 by_cases hz:z∈U
 ·simp only[sM,hz,ite_true,hf i z]
 ·simp only[sM,hz,ite_false,sum_const_zero]
lemma sX{f:(ι→α)→ℝ}(hf:b7 f)
  (S:ι→Fn α)(i:ι)(B:Fn α):
  (∑z∈Fintype.piFinset (Function.update S i Bᶜ),f z)=
    -∑z∈Fintype.piFinset (Function.update S i B),f z:=by
 let R:=Function.update S i (univ:Fn α)
 have sL (E:Fn α):
   Fintype.piFinset (Function.update S i E)=
   (Fintype.piFinset R).filter (fun z=>z i∈E):=by
  have h:E⊆R i:=by simp[R]
  simpa only[R,Function.update_idem]using
   Fintype.piFinset_update_eq_filter_piFinset_mem R i h
 rw[sL Bᶜ,sL B,eq_neg_iff_add_eq_zero,add_comm]
 simp only[mem_compl,sum_filter_add_sum_filter_not]
 exact sW hf S i
lemma k5{f:(ι→α)→ℝ}(hf:b7 f)(B:Fn α):
  (∑z∈Fintype.piFinset (fun _:ι=>Bᶜ),f z)=
  (-1:ℝ)^Fi ι*∑z∈Fintype.piFinset (fun _:ι=>B),f z:=by
 let S (T:Fn ι) (j:ι):=if j∈T then Bᶜ else B
 have sL (T:Fn ι):
   (∑z∈Fintype.piFinset (S T),f z)=
   (-1:ℝ)^T.card*∑z∈Fintype.piFinset (fun _:ι=>B),f z:=by
  induction T using Finset.induction_on with
  | empty=>simp[S]
  | @insert i T hi ih=>
   have bI:Function.update (S T) i Bᶜ=S (insert i T):=by
    funext j
    by_cases hj:j=i
    ·subst j;simp[S]
    ·simp[S,hj]
   have bB:Function.update (S T) i B=S T:=by
    funext j
    by_cases hj:j=i
    ·subst j;simp[S,hi]
    ·simp[hj]
   have bg:=sX hf (S T) i B
   rw[bI,bB,ih]at bg
   rw[bg,card_insert_of_notMem hi,pow_succ,mul_neg_one,neg_mul]
 simpa[S]using sL univ
def fv(Y:Fn α)(x:ι→α):Fn α:=Y∪univ.image x
def ax(Y:Fn α)(f:(ι→α)→ℝ):Prop:=
 ∀z,f z≠0→In z∧∀i,z i∉Y
omit [Ft α]in
lemma mx{Y:Fn α}{f:(ι→α)→ℝ}(hs:ax Y f)
  (x:ι→α):
  (∑z∈Fintype.piFinset (fun _:ι=>fv Y x),f z)=
    ∑σ:Eu ι,f (x∘σ):=by
 symm
 refine sum_bij_ne_zero (fun σ _ _=>x∘σ) ?_ ?_ ?_ ?_
 ·intro σ _ _
  refine Fintype.mem_piFinset.mpr ?_
  intro i
  exact mem_union_right _ (mem_image_of_mem x (mem_univ (σ i)))
 ·intro σ _ dD τ _ _ eZ
  have dY:=(hs (x∘σ) dD).1
  have hx:In x:=by
   intro i j uc
   have h:σ.symm i=σ.symm j:=dY (by simpa using uc)
   exact σ.symm.injective h
  exact Equiv.ext (fun i=>hx (congrFun eZ i))
 ·intro z hz dA
  obtain⟨dY,x7⟩:=hs z dA
  have ex (i:ι):∃j,x j=z i:=by
   have h:z i∈fv Y x:=Fintype.mem_piFinset.mp hz i
   obtain⟨j,_,hj⟩:=mem_image.mp ((mem_union.mp h).resolve_left (x7 i))
   exact⟨j,hj⟩
  choose r hr using ex
  have wC:In r:=by
   intro i j he
   exact dY ((hr i).symm.trans ((congrArg x he).trans (hr j)))
  let σ:=Equiv.ofBijective r wC.bijective_of_finite
  have eZ:x∘σ=z:=funext hr
  exact⟨σ,mem_univ _,by rw[eZ];exact dA,eZ⟩
 ·intros;rfl
noncomputable def ak(Y:Fn α)(f:(ι→α)→ℝ)(x:ι→α):ℝ:=
 ∑z∈Fintype.piFinset (fun _:ι=>(fv Y x)ᶜ),f z
lemma p4{Y:Fn α}{f:(ι→α)→ℝ}
  (hf:b7 f)(hs:ax Y f)(x:ι→α):
  ak Y f x=(-1:ℝ)^Fi ι*∑σ:Eu ι,f (x∘σ):=by
 rw[ak,k5 hf,mx hs]
omit [De α]in
private lemma p5(σ:Eu ι)(f:(ι→α)→ℝ):
  ∑x,f (x∘σ)^2=∑x,f x^2:=by
 exact(σ.symm.arrowCongr (Equiv.refl α)).sum_comp (fun x=>f x^2)
lemma my{Y:Fn α}{f:(ι→α)→ℝ}
  (hf:b7 f)(hs:ax Y f):
  ∑x,ak Y f x^2≤
   ((Fi ι).factorial:ℝ)^2*∑x,f x^2:=by
 let d:ℝ:=(Fi ι).factorial
 have ry (x:ι→α):
   ak Y f x^2≤d*∑σ:Eu ι,f (x∘σ)^2:=by
  rw[p4 hf hs x,mul_pow,←pow_mul,Nat.mul_comm,pow_mul,neg_one_sq,one_pow,
   one_mul]
  have cs:=sum_mul_sq_le_sq_mul_sq univ (fun _:Eu ι=>(1:ℝ))
   (fun σ=>f (x∘σ))
  simpa only[one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ,
   Fintype.card_perm,d]using cs
 calc
  _≤∑x,d*∑σ:Eu ι,f (x∘σ)^2:=
   sum_le_sum fun x _=>ry x
  _=_:=by
   rw[←mul_sum,sum_comm]
   simp only[p5,sum_const,nsmul_eq_mul,card_univ,Fintype.card_perm,d]
   rw[sq,mul_assoc]
lemma gO(k m:ℕ)(h:3*k≤ m):
  2^k*k.factorial≤ m.descFactorial k:=by
 calc
  _≤2^k*k^k:=Nat.mul_le_mul_left _ k.factorial_le_pow
  _=(2*k)^k:=(mul_pow _ _ _).symm
  _≤(m+1-k)^k:=Nat.pow_le_pow_left (by omega) _
  _≤_:=Nat.pow_sub_le_descFactorial m k
lemma kt(k m:ℕ)(h:3*k≤ m):
  (k.factorial:ℝ)/(m.descFactorial k:ℝ)≤(1/2:ℝ)^k:=by
 have hp:0< m.descFactorial k:=Nat.descFactorial_pos.mpr (by omega)
 rw[one_div_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
 exact_mod_cast gO k m h
lemma iO{Y:Fn α}{f:(ι→α)→ℝ}
  (hf:b7 f)(hs:ax Y f)(m:ℕ)(hm:3*Fi ι≤ m):
  ∑x,(ak Y f x/(m.descFactorial (Fi ι):ℝ))^2≤
   ((1/2:ℝ)^Fi ι)^2*∑x,f x^2:=by
 let k:=Fi ι
 let d:ℝ:=m.descFactorial k
 calc
  _=(∑x,ak Y f x^2)/d^2:=by simp only[k,d,div_pow,sum_div]
  _≤((k.factorial:ℝ)^2*∑x,f x^2)/d^2:=
    div_le_div_of_nonneg_right (my hf hs) (sq_nonneg _)
  _=((k.factorial:ℝ)/d)^2*∑x,f x^2:=by rw[div_pow,div_mul_eq_mul_div]
  _≤_:=AC
   (pow_le_pow_left₀ (by positivity) (kt k m hm) 2)
   (sum_nonneg fun _ _=>sq_nonneg _)
variable{κ J:Type*}[De κ][Ft κ][De J][Ft J]
def bk(e:J⊕ι≃κ)(α:Type*):
  (κ→α)≃(J→α)×(ι→α):=
 (e.symm.arrowCongr (Equiv.refl α)).trans (Equiv.sumArrowEquivProdArrow J ι α)
omit [De ι] [Ft ι] [De α] [Ft α]
  [De κ] [Ft κ] [De J] [Ft J]in
private lemma fX(e:J⊕ι≃κ)(y:J→α)(z:ι→α)(j:J):
  (bk e α).symm (y,z) (e (.inl j))=y j:=by
 simp[bk]
omit [De ι] [Ft ι] [De α] [Ft α]
  [De κ] [Ft κ] [De J] [Ft J]in
private lemma dI(e:J⊕ι≃κ)(y:J→α)(z:ι→α)(i:ι):
  (bk e α).symm (y,z) (e (.inr i))=z i:=by
 simp[bk]
def sN(e:J⊕ι≃κ)(f:(κ→α)→ℝ)(y:J→α)(z:ι→α):ℝ:=
 f ((bk e α).symm (y,z))
omit [Ft ι] [De α] [Ft κ] [De J] [Ft J]in
lemma nN{f:(κ→α)→ℝ}(hf:b7 f)
  (e:J⊕ι≃κ)(y:J→α):b7 (sN e f y):=by
 intro i z
 refine Eq.trans ?_ (hf (e (.inr i)) ((bk e α).symm (y,z)))
 apply sum_congr rfl
 intro a _
 apply congrArg f
 funext j
 obtain⟨q,rfl⟩:=e.surjective j
 cases q with
 | inl t=>
  rw[fX,Function.update_of_ne (by simp),fX]
 | inr t=>
  by_cases ht:t=i
  ·subst t;rw[dI,Function.update_self,Function.update_self]
  ·rw[dI,Function.update_of_ne ht,Function.update_of_ne (by simp[ht]),dI]
omit [Ft ι] [Ft α] [Ft κ] [De κ] [De J] [De ι]in
lemma gV{f:(κ→α)→ℝ}(hz:∀x,f x≠0→In x)
  (e:J⊕ι≃κ)(y:J→α):ax (univ.image y) (sN e f y):=by
 intro z h
 have inj:=hz ((bk e α).symm (y,z)) h
 constructor
 ·intro i j he
  have eZ:=inj ((dI e y z i).trans (he.trans (dI e y z j).symm))
  exact Sum.inr.inj (e.injective eZ)
 ·intro i hi
  obtain⟨j,_,he⟩:=mem_image.mp hi
  have eZ:=inj ((fX e y z j).trans (he.trans (dI e y z i).symm))
  exact Sum.inl_ne_inr (e.injective eZ)
noncomputable def cQ(eF da:J⊕ι≃κ)(f:(κ→α)→ℝ)(x:κ→α):ℝ:=
 let y:=(bk eF α x).1
 let z:=(bk eF α x).2
 ak (univ.image y) (sN da f y) z/
  ((Fi α-Fi κ).descFactorial (Fi ι):ℝ)
lemma mz{f:(κ→α)→ℝ}(hf:b7 f)
  (hz:∀x,f x≠0→In x)
  (eF da:J⊕ι≃κ)
  (hm:3*Fi ι≤Fi α-Fi κ):
  ∑x,cQ eF da f x^2≤
   ((1/2:ℝ)^Fi ι)^2*∑x,f x^2:=by
 rw[←(bk eF α).symm.sum_comp (fun x=>cQ eF da f x^2),
   ←(bk da α).symm.sum_comp (fun x=>f x^2),
   Fintype.sum_prod_type,Fintype.sum_prod_type,mul_sum]
 apply sum_le_sum
 intro y _
 simpa only[cQ,Equiv.apply_symm_apply,sN]using
  iO (nN hf da y) (gV hz da y) _ hm
omit [De ι] [Ft α] [De κ] [De J]in
lemma ku(eF:J⊕ι≃κ)(x:κ→α):
  fv (univ.image (bk eF α x).1) (bk eF α x).2=
   univ.image x:=by
 ext a
 simp only[fv,mem_union,mem_image,mem_univ,true_and]
 constructor
 ·rintro(⟨j,hj⟩ | ⟨i,hi⟩)
  ·exact⟨eF (.inl j),hj⟩
  ·exact⟨eF (.inr i),hi⟩
 ·rintro⟨k,hk⟩
  obtain⟨j,rfl⟩:=eF.surjective k
  cases j with
  | inl j=>exact Or.inl ⟨j,hk⟩
  | inr i=>exact Or.inr ⟨i,hk⟩
omit [De κ] [De J]in
lemma hO{f:(κ→α)→ℝ}(hz:∀x,f x≠0→In x)
  (eF da:J⊕ι≃κ)(x:κ→α)(hx:In x):
  cQ eF da f x=
   (∑z:ι↪↥(univ.image x)ᶜ,
     sN da f (bk eF α x).1 (fun i=>(z i).val))/
   (Fi (ι↪↥(univ.image x)ᶜ):ℝ):=by
 unfold cQ ak
 dsimp only
 rw[ku,Fintype.card_embedding_eq,Fintype.card_coe,card_compl,
   card_image_of_injective _ hx,card_univ]
 congr 1
 symm
 refine sum_bij_ne_zero (fun z _ _ i=>(z i).val) ?_ ?_ ?_ ?_
 ·intro z _ _
  exact Fintype.mem_piFinset.mpr (fun i=>(z i).property)
 ·intro z _ _ w _ _ he
  exact Fu fun i=>Subtype.ext (congrFun he i)
 ·intro z kv dA
  have hi:=(gV hz da (bk eF α x).1 z dA).1
  let e:ι↪↥(univ.image x)ᶜ:=
   ⟨fun i=>⟨z i,Fintype.mem_piFinset.mp kv i⟩,
    fun _ _ h=>hi (congrArg Subtype.val h)⟩
  exact⟨e,mem_univ _,dA,rfl⟩
 ·intros;rfl
section kP
variable{Ω β:Type*}[Ft β]
lemma mA(S:Fn Ω)(g:Ω→β→ℝ)(c:Ω→ℝ)(R:ℝ)
  (hc:∀ω∈S,0≤c ω)(hR:0≤R)
  (hb:∀ω∈S,∑x,(g ω x)^2≤(c ω)^2*R):
  ∑x,(∑ω∈S,g ω x)^2≤(∑ω∈S,c ω)^2*R:=by
 have p6 (u:Ω) (hu:u∈S) (v:Ω) (hv:v∈S):
   (∑x,g u x*g v x)≤c u*c v*R:=by
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (hc _ hu) (hc _ hv)) hR)
  calc
   _≤(∑x,(g u x)^2)*∑x,(g v x)^2:=
    sum_mul_sq_le_sq_mul_sq univ (g u) (g v)
   _≤(c u^2*R)*(c v^2*R):=mul_le_mul (hb u hu) (hb v hv)
    (sum_nonneg fun _ _=>sq_nonneg _) (mul_nonneg (sq_nonneg _) hR)
   _=_:=by ring
 simp only[sq,sum_mul,mul_sum]
 rw[sum_comm]
 apply sum_le_sum
 intro u hu
 rw[sum_comm]
 exact sum_le_sum (fun v hv=>p6 v hv u hu)
lemma e6{f:(κ→α)→ℝ}(hf:b7 f)
  (hz:∀x,f x≠0→In x)
  (S:Fn Ω)(dA:S.Nonempty)(k:Ω→ℕ)
  (eF da:∀ω,Fin (Fi κ-k ω)⊕Fin (k ω)≃κ)
  (hm:∀ω∈S,3*k ω≤Fi α-Fi κ)
  (C:ℝ)(hc:∑ω∈S,(1/2:ℝ)^k ω≤(S.card:ℝ)*C):
  ∑x,((∑ω∈S,cQ (eF ω) (da ω) f x)/(S.card:ℝ))^2≤
   C^2*∑x,f x^2:=by
 let g:=fun ω=>cQ (eF ω) (da ω) f
 let c:=fun ω=>(1/2:ℝ)^k ω
 have hb (ω:Ω) (zU:ω∈S):
   ∑x,g ω x^2≤c ω^2*∑x,f x^2:=by
  have h:3*Fi (Fin (k ω))≤Fi α-Fi κ:=by
   simpa using hm ω zU
  simpa only[Fintype.card_fin]using mz hf hz (eF ω) (da ω) h
 have ze (ω:Ω) (_:ω∈S):0≤c ω:=by unfold c;positivity
 have cw:0<(S.card:ℝ):=by exact_mod_cast card_pos.mpr dA
 have hC:(∑ω∈S,c ω)/(S.card:ℝ)≤C:=by
  rw[div_le_iff₀ cw,mul_comm]
  exact hc
 have hR:0≤∑x,f x^2:=sum_nonneg fun _ _=>sq_nonneg _
 calc
  _=(∑x,(∑ω∈S,g ω x)^2)/(S.card:ℝ)^2:=by
   simp only[g,div_pow]
   rw[←sum_div]
  _≤((∑ω∈S,c ω)^2*∑x,f x^2)/(S.card:ℝ)^2:=
   div_le_div_of_nonneg_right (mA S g c _ ze hR hb) (sq_nonneg _)
  _=((∑ω∈S,c ω)/(S.card:ℝ))^2*∑x,f x^2:=by
   rw[div_pow,div_mul_eq_mul_div]
  _≤_:=AC
   (pow_le_pow_left₀ (div_nonneg (sum_nonneg ze) cw.le) hC 2) hR
end kP
omit [De α]in
lemma k6(f g:(κ→α)→ℝ)(R:ℝ)
  (hz:∀z,f z≠0→In z)
  (hb:∑z,g z^2≤R*∑z,f z^2):
  (∑z:κ↪α,g z^2)≤R*∑z:κ↪α,f z^2:=by
 classical
 let val:=fun z:κ↪α=>(z:κ→α)
 let U:=(univ:Fn (κ↪α)).image val
 have eq (u:(κ→α)→ℝ):
   (∑z∈U,u z^2)=∑z:κ↪α,u z^2:=by
  unfold U
  rw[sum_image]
  intro a _ b _ h
  exact Fu (fun i=>congrFun h i)
 have wD:(∑z∈U,f z^2)=∑z,f z^2:=by
  refine sum_subset (subset_univ _) ?_
  intro z _ h
  have he:f z=0:=by
   by_contra he
   exact h (mem_image.mpr ⟨⟨z,hz z he⟩,mem_univ _,rfl⟩)
  rw[he,zero_pow (by decide:2≠0)]
 rw[←eq,←eq,wD]
 exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ U)
  (fun _ _ _=>sq_nonneg _)) hb
end di
end
section
namespace cR
lemma extend{α ι:Type*}[Ft α][Ft ι](x y:ι↪α):
  ∃p:Eu α,∀i,p (x i)=y i:=
 Equiv.Perm.exists_extending_pair x y x.injective y.injective
lemma oI{α ι:Type*}[Ft α][Ft ι]
  (B:Fn α)[De α](x y:ι↪↥(Bᶜ)):
  ∃p:Eu α,(∀a∈B,p a=a)∧∀i,p (x i).val=(y i).val:=by
 classical
 obtain⟨q,hq⟩:=extend x y
 let r:=Equiv.refl {a:α//a∉Bᶜ}
 refine⟨Equiv.Perm.subtypeCongr (p:=fun a=>a∈Bᶜ) q r, ?_, ?_⟩
 ·intro a ha
  have hn:a∉Bᶜ:=by simpa using ha
  exact Equiv.Perm.subtypeCongr.right_apply q r hn
 ·intro i
  exact(Equiv.Perm.subtypeCongr.left_apply_subtype q r (x i)).trans
   (congrArg Subtype.val (hq i))
end cR
end
section
open Finset
namespace ai
variable{A B C G:Type*}[Ft G][Ft C]
structure dd(W:cb G A B)(C:Type*)[Ft C]where
 aG:A→C→G→ℝ
 aK:∀x t g,0≤aG x t g
 ib:∀x g,∑t,aG x t g=W.w g
 Y:A→C→A
 j3:∀x t g,aG x t g≠0→W.p g x=Y x t
namespace dd
variable{W:cb G A B}(D:dd W C)
def wt(x:A)(t:C):=∑g,D.aG x t g
lemma eh(x:A)(t:C):0≤D.wt x t:=
 sum_nonneg fun _ _=>D.aK _ _ _
lemma nO(x:A):∑t,D.wt x t=1:=by
 unfold wt
 rw[sum_comm]
 simp only[D.ib]
 exact W.bH
variable(s:G→Eu B)
noncomputable def c6(x:A)(v:B→ℝ)(t:C)(z:B):ℝ:=
 (∑g,D.aG x t g*v ((s g).symm z))/D.wt x t
lemma nb(x:A)(v:B→ℝ)(t:C)(z:B):
  D.wt x t*D.c6 s x v t z=∑g,D.aG x t g*v ((s g).symm z):=by
 unfold c6
 by_cases he:D.wt x t=0
 ·rw[he,zero_mul]
  symm
  apply sum_eq_zero
  intro g hg
  have hi:D.aG x t g≤D.wt x t:=
   single_le_sum (f:=D.aG x t) (fun i _=>D.aK x t i) hg
  rw[le_antisymm (hi.trans he.le) (D.aK x t g),zero_mul]
 ·exact mul_div_cancel₀ _ he
variable[Ft B]
lemma a8(hs:∀g z,W.s g z=s g z)(x:A)(f:A→B→ℝ)(v:B→ℝ):
  (∑z,v z*W.bg f x z)=
    ∑t,D.wt x t*∑z,D.c6 s x v t z*f (D.Y x t) z:=by
 have iP (t:C):D.wt x t*(∑z,D.c6 s x v t z*f (D.Y x t) z)=
   ∑g,D.aG x t g*(∑z,v z*f (W.p g x) (W.s g z)):=by
  rw[mul_sum]
  simp only[←mul_assoc,D.nb,sum_mul]
  rw[sum_comm]
  apply sum_congr rfl
  intro g _
  by_cases h:D.aG x t g=0
  ·simp[h]
  rw[D.j3 x t g h,←Equiv.sum_comp (s g)
   (fun z=>D.aG x t g*v ((s g).symm z)*f (D.Y x t) z)]
  simp only[Equiv.symm_apply_apply,hs,mul_sum,mul_assoc]
 simp only[iP]
 rw[sum_comm (s:=(univ:Fn C))]
 simp only[←sum_mul,D.ib]
 unfold cb.bg
 simp only[mul_sum]
 rw[sum_comm (s:=(univ:Fn B))]
 apply sum_congr rfl
 intro g _
 apply sum_congr rfl
 intro z _
 ring
noncomputable def aJ(x:A)(v:B→ℝ):=
 ∑t,D.wt x t*sq (D.c6 s x v t)
lemma nP(x:A)(v:B→ℝ):
  D.aJ s x v=∑t,∑g,∑h,D.aG x t g*D.aG x t h/D.wt x t*
   (∑z,v ((s g).symm z)*v ((s h).symm z)):=by
 unfold aJ sq
 apply sum_congr rfl
 intro t _
 rw[mul_sum]
 calc
  _=∑z,∑g,∑h,D.aG x t g*D.aG x t h/D.wt x t*
    (v ((s g).symm z)*v ((s h).symm z)):=by
   apply sum_congr rfl
   intro z _
   rw[pow_two,←mul_assoc,D.nb]
   unfold c6
   simp only[div_eq_mul_inv,sum_mul,mul_sum]
   apply sum_congr rfl
   intro g _
   apply sum_congr rfl
   intro h _
   ring
  _=_:=by
   simp only[mul_sum]
   rw[sum_comm]
   apply sum_congr rfl
   intro g _
   rw[sum_comm]
end dd
end ai
end
section
namespace aj
open Module.End Finset
open scoped RealInnerProductSpace
noncomputable section
variable{E F H:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][NormedAddCommGroup F][InnerProductSpace ℝ F][NormedAddCommGroup H][InnerProductSpace ℝ H]
lemma iQ{ι:Type*}[Ft ι]{T:E→ₗ[ℝ] E}
  (hs:T.IsSymmetric)(r:ι→ℝ)(hr:In r)
  (v:ι→E)(hv:∀i,T (v i)=r i•v i):
  ‖∑i,v i‖ ^2=∑i, ‖v i‖ ^2:=by
 classical
 rw[←real_inner_self_eq_norm_sq,sum_inner]
 apply sum_congr rfl
 intro i _
 rw[inner_sum,sum_eq_single i,←real_inner_self_eq_norm_sq]
 ·intro j _ hj
  have eq:=hs (v i) (v j)
  rw[hv,hv,real_inner_smul_left,real_inner_smul_right]at eq
  exact(mul_eq_mul_right_iff.mp eq).resolve_left (fun e=>hj (hr e.symm))
 ·simp
lemma fY[FiniteDimensional ℝ E]
  {T:E→ₗ[ℝ] E}{S:F→ₗ[ℝ] F}
  (ht:T.IsSymmetric)(hs:S.IsSymmetric)
  (A:E→ₗ[ℝ] F)(hA:∀x,S (A x)=A (T x))
  {b:ℝ}(hb:0≤b)
  (he:∀(r:ℝ) (x:E),T x=r•x→ ‖A x‖ ≤b* ‖x‖)
  (x:E): ‖A x‖ ≤b* ‖x‖ :=by
 classical
 let v:Eigenvalues T→E:=fun i=>(ht.diagonalization x i).val
 have dg:x=∑i,v i:=by
  exact(ht.diagonalization.symm_apply_apply x).symm.trans
   (ht.diagonalization_symm_apply (ht.diagonalization x))
 have hv (i:Eigenvalues T):T (v i)=i.val•v i:=
  mem_eigenspace_iff.mp (ht.diagonalization x i).property
 have hw (i:Eigenvalues T):S (A (v i))=i.val•A (v i):=by
  rw[hA,hv,map_smul]
 have dY:In (fun i:Eigenvalues T=>i.val):=Subtype.val_injective
 apply(sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).mp
 rw[dg,map_sum,mul_pow,iQ ht _ dY v hv,
  iQ hs _ dY (fun i=>A (v i)) hw,mul_sum]
 apply sum_le_sum
 intro i _
 rw[←mul_pow]
 exact(sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).mpr (he _ _ (hv i))
lemma dG{T:E→ₗ[ℝ] E}{U:H→ₗ[ℝ] H}
  (L:E→ₗ[ℝ] H)(hL:∀x,U (L x)=L (T x))
  {ξ:ℝ}(hU:∀z, ‖U z‖ ≤ξ* ‖z‖)
  {r:ℝ}{x:E}(he:T x=r•x)(hr:ξ< |r|):L x=0:=by
 by_contra hx
 have h:=hU (L x)
 rw[hL,he,map_smul,norm_smul,Real.norm_eq_abs]at h
 exact(mul_lt_mul_of_pos_right hr (norm_pos_iff.mpr hx)).not_ge h
lemma oJ[FiniteDimensional ℝ E]
  {T:E→ₗ[ℝ] E}{S:F→ₗ[ℝ] F}{U:H→ₗ[ℝ] H}
  (ht:T.IsSymmetric)(hs:S.IsSymmetric)
  (D:E→ₗ[ℝ] F)(L:E→ₗ[ℝ] H)
  (hD:∀x,S (D x)=D (T x))(hL:∀x,U (L x)=L (T x))
  {ξ β:ℝ}(gv:0≤ξ)
  (hU:∀z, ‖U z‖ ≤ξ* ‖z‖)
  (hS:∀y, ‖S y‖ ≤ ‖y‖)
  (k7:∀x, ‖D x‖ ≤ ‖x‖)
  (k8:∀x,L x=0→ ‖D x‖ ≤β* ‖x‖)
  (x:E): ‖S (D x)‖ ≤ max ξ β* ‖x‖ :=by
 have eZ (u:E):S ((S.comp D) u)=(S.comp D) (T u):=
  congrArg S (hD u)
 refine fY ht hs (S.comp D) eZ (gv.trans (le_max_left _ _)) ?_ x
 intro r u hu
 change ‖S (D u)‖ ≤_
 rcases le_or_gt |r| ξ with hr | hr
 ·rw[hD,hu,map_smul,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul (hr.trans (le_max_left _ _)) (k7 u) (norm_nonneg _)
   (gv.trans (le_max_left _ _))
 ·have hz:=dG L hL hU hu hr
  exact(hS _).trans ((k8 _ hz).trans
   (AC (le_max_right _ _) (norm_nonneg _)))
variable{G X Y:Type*}
abbrev aT (X:Type*):=EuclideanSpace ℝ X
def bm[Ft G][Ft X](w:G→ℝ)(a:G→Eu X):
  aT X→ₗ[ℝ] aT X where
 toFun f:=WithLp.toLp 2 (fun x=>∑g,w g*f (a g x))
 map_add' f h:=by
  ext x
  change(∑g,w g*(f (a g x)+h (a g x)))=
   (∑g,w g*f (a g x))+∑g,w g*h (a g x)
  rw[←sum_add_distrib]
  exact sum_congr rfl fun _ _=>mul_add _ _ _
 map_smul' r f:=by
  ext x
  change(∑g,w g*(r*f (a g x)))=r*∑g,w g*f (a g x)
  rw[mul_sum]
  exact sum_congr rfl fun _ _=>mul_left_comm _ _ _
lemma bZ[Ft G][Ft X](w:G→ℝ)(a:G→Eu X)
  (f:aT X)(x:X):
  bm w a f x=∑g,w g*f (a g x):=rfl
lemma el[Ft G][Ft X]
  (w:G→ℝ)(a:G→Eu X)(inv:Eu G)
  (hw:∀g,w (inv g)=w g)
  (ha:∀g x,a (inv g) (a g x)=x):(bm w a).IsSymmetric:=by
 intro f h
 rw[PiLp.inner_apply,PiLp.inner_apply]
 simp only[Real.inner_apply,bZ,sum_mul,mul_sum]
 rw[sum_comm,sum_comm (s:=(univ:Fn X))]
 apply Fintype.sum_equiv inv
 intro g
 apply Fintype.sum_equiv (a g)
 intro x
 rw[hw,ha]
 ring
def pull[Ft X][Ft Y](p:X→Y):aT Y→ₗ[ℝ] aT X where
 toFun f:=WithLp.toLp 2 (fun i=>f (p i))
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma jF[Ft G][Ft X][Ft Y]
  (w:G→ℝ)(a:G→Eu X)(b:G→Eu Y)
  (hs:(bm w b).IsSymmetric)
  (vm:∀y,∃p:X→Y,(∀g x,p (a g x)=b g (p x))∧∃z,p z=y)
  {ξ:ℝ}(gv:0≤ξ)
  (a7:∀u, ‖bm w a u‖ ≤ξ* ‖u‖)
  (f:aT Y): ‖bm w b f‖ ≤ξ* ‖f‖ :=by
 refine fY hs hs (bm w b) (fun _=>rfl) gv ?_ f
 intro r v hv
 rcases le_or_gt |r| ξ with hr | hr
 ·rw[hv,norm_smul,Real.norm_eq_abs]
  exact AC hr (norm_nonneg _)
 have hz:v=0:=by
  ext y
  obtain⟨p,hp,z,rfl⟩:=vm y
  have eZ (u:aT Y):bm w a (pull p u)=pull p (bm w b u):=by
   ext x
   change(∑g,w g*u (p (a g x)))=∑g,w g*u (b g (p x))
   simp only[hp]
  have h:=dG (pull p) eZ a7 hv hr
  exact congrArg (fun u:aT X=>u z) h
 simp[hz]
variable{V:Type*}{t s D:ℕ}
abbrev aa (V:Type*) (s:ℕ):=Fin s↪V
abbrev ay (V:Type*) (t:ℕ):={P:Fn V//P.card=t}
abbrev aM (V:Type*) (t s:ℕ):=ay V t×aa V s×aa V s
def ab(s:ℕ)(g:Eu V):Eu (aa V s):=
 (Equiv.refl (Fin s)).embeddingCongr g
def ch(t:ℕ)(g:Eu V):Eu (ay V t):=
 g.finsetCongr.subtypeEquiv (by intro P;simp[Equiv.finsetCongr_apply])
def aZ(t s:ℕ)(g:Eu V):Eu (aM V t s):=
 (ch t g).prodCongr ((ab s g).prodCongr (ab s g))
lemma iR(g k:Eu V)(h:∀x,k (g x)=x)(y:aM V t s):
  aZ t s k (aZ t s g y)=y:=by
 obtain⟨P,x,z⟩:=y
 have ht (v:aa V s):ab s k (ab s g v)=v:=
  Fu fun i=>h (v i)
 have hp:ch t k (ch t g P)=P:=by
  apply Subtype.ext
  change(P.val.map g.toEmbedding).map k.toEmbedding=P.val
  ext x
  simp only[mem_map]
  constructor
  ·rintro⟨y,⟨a,ha,rfl⟩,he⟩
   have hx:k (g a)=x:=he
   rw[h]at hx
   exact hx▸ha
  ·intro hx
   exact⟨g x,⟨x,hx,rfl⟩,h x⟩
 change(ch t k (ch t g P),ab s k (ab s g x),
  ab s k (ab s g z))=_
 rw[hp,ht,ht]
def q4(p:aM (Fin D) t s)(z:aa V D):aM V t s:=
 (⟨p.1.val.map z,by rw[card_map,p.1.property]⟩,p.2.1.trans z,p.2.2.trans z)
lemma mB(p:aM (Fin D) t s)(g:Eu V)(z:aa V D):
  q4 p (ab D g z)=aZ t s g (q4 p z):=by
 apply Prod.ext
 ·apply Subtype.ext
  change p.1.val.map (ab D g z)=(p.1.val.map z).map g.toEmbedding
  rw[map_map]
  rfl
 ·apply Prod.ext<;>exact Fu fun _=>rfl
lemma nQ[Ft V](hd:t+2*s≤D)(hn:D≤Fi V)
  (y:aM V t s):
  ∃(p:aM (Fin D) t s) (z:aa V D),q4 p z=y:=by
 classical
 obtain⟨P,x,y⟩:=y
 let A:=P.val∪univ.map x∪univ.map y
 have ha:A.card≤D:=by
  have hx:(univ.map x).card=s:=by simp
  have hy:(univ.map y).card=s:=by simp
  have bI:=card_union_le P.val (univ.map x)
  have bB:=card_union_le (P.val∪univ.map x) (univ.map y)
  have hp:=P.property
  unfold A
  omega
 obtain⟨B,hB,cp⟩:=exists_superset_card_eq ha hn
 let e:↥B≃Fin D:=Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans cp)
 let z:aa V D:=e.symm.toEmbedding.trans (Function.Embedding.subtype _)
 have hz (u:↥B):z (e u)=u.val:=by
  change(e.symm (e u)).val=u.val
  rw[e.symm_apply_apply]
 let J:=univ.filter (fun i=>z i∈P.val)
 have hJ:J.map z=P.val:=by
  ext a
  constructor
  ·intro h
   obtain⟨i,hi,rfl⟩:=mem_map.mp h
   exact(mem_filter.mp hi).2
  ·intro h
   have hu:a∈B:=hB (mem_union_left _ (mem_union_left _ h))
   have he:z (e ⟨a,hu⟩)=a:=hz _
   exact mem_map.mpr ⟨e ⟨a,hu⟩,mem_filter.mpr ⟨mem_univ _,he.symm▸h⟩,he⟩
 have bR (v:aa V s) (hv:∀i,v i∈B):
   ∃u:aa (Fin D) s,u.trans z=v:=by
  let u:aa (Fin D) s:=
   ⟨fun i=>e ⟨v i,hv i⟩,by
     intro i j uc
     exact v.injective (congrArg Subtype.val (e.injective uc))⟩
  exact⟨u,Fu fun i=>hz ⟨v i,hv i⟩⟩
 obtain⟨u,hu⟩:=bR x (fun i=>hB<| mem_union_left _<|
  mem_union_right _<| mem_map.mpr ⟨i,mem_univ _,rfl⟩)
 obtain⟨v,hv⟩:=bR y (fun i=>hB<| mem_union_right _<|
  mem_map.mpr ⟨i,mem_univ _,rfl⟩)
 have hj:J.card=t:=by rw[←card_map z,hJ,P.property]
 refine⟨(⟨J,hj⟩,u,v),z, ?_⟩
 exact Prod.ext (Subtype.ext hJ) (Prod.ext hu hv)
lemma iS[Ft V][Ft G]
  (hd:t+2*s≤D)(hn:D≤Fi V)
  (w:G→ℝ)(a:G→Eu V)(inv:Eu G)
  (hw:∀g,w (inv g)=w g)
  (ha:∀g x,a (inv g) (a g x)=x)
  {ξ:ℝ}(gv:0≤ξ)
  (a7:∀u, ‖bm w (fun g=>ab D (a g)) u‖ ≤ξ* ‖u‖)
  (f:aT (aM V t s)):
  ‖bm w (fun g=>aZ t s (a g)) f‖ ≤ξ* ‖f‖ :=by
 apply jF w (fun g=>ab D (a g)) (fun g=>aZ t s (a g))
  (el _ _ inv hw (fun g y=>iR _ _ (ha g) y)) _ gv a7 f
 intro y
 obtain⟨p,z,h⟩:=nQ hd hn y
 exact⟨q4 p,fun g v=>mB p (a g) v,z,h⟩
lemma fZ[Ft V][De V][Ft G]{m i:ℕ}
  (w:G→ℝ)(a:G→Eu V)
  (B:aT (aM V m s)→ₗ[ℝ] aT (aM V i s))(r:ℝ)
  (hB:∀f e,B f e=r*∑P:ay V m,
    if e.1.val⊆P.val then f (P,e.2)else 0)
  (x:aT (aM V m s)):
  bm w (fun g=>aZ i s (a g)) (B x)=
   B (bm w (fun g=>aZ m s (a g)) x):=by
 ext e
 rw[bZ,hB]
 have b4 (g:G):
   B x (aZ i s (a g) e)=r*∑P:ay V m,
    if e.1.val⊆P.val then x (aZ m s (a g) (P,e.2))else 0:=by
  rw[hB]
  apply congrArg (r*·)
  symm
  apply Fintype.sum_equiv (ch m (a g))
  intro P
  have uT:(aZ i s (a g) e).1.val⊆(ch m (a g) P).val↔
    e.1.val⊆P.val:=map_subset_map (f:=(a g).toEmbedding)
  by_cases hc:e.1.val⊆P.val
  ·rw[if_pos hc,if_pos (uT.mpr hc)]
   rfl
  ·rw[if_neg hc,if_neg (mt uT.mp hc)]
 calc
  _=r*∑g,∑P:ay V m,w g*
    (if e.1.val⊆P.val then x (aZ m s (a g) (P,e.2))else 0):=by
   rw[mul_sum]
   apply sum_congr rfl
   intro g _
   rw[b4,←mul_sum,mul_left_comm]
  _=_:=by
   rw[sum_comm]
   apply congrArg (r*·)
   apply sum_congr rfl
   intro P _
   by_cases hc:e.1.val⊆P.val<;>simp[hc,bZ]
lemma iT[Ft V][Ft G]{m i:ℕ}
  (hd:t+2*s≤D)(hn:D≤Fi V)
  (w:G→ℝ)(a:G→Eu V)(inv:Eu G)
  (hw:∀g,w (inv g)=w g)(ha:∀g x,a (inv g) (a g x)=x)
  (B:aT (aM V m s)→ₗ[ℝ] aT (aM V i s))
  (L:aT (aM V m s)→ₗ[ℝ] aT (aM V t s))
  (hB:∀x,bm w (fun g=>aZ i s (a g)) (B x)=
    B (bm w (fun g=>aZ m s (a g)) x))
  (hL:∀x,bm w (fun g=>aZ t s (a g)) (L x)=
    L (bm w (fun g=>aZ m s (a g)) x))
  {ξ β:ℝ}(gv:0≤ξ)
  (a7:∀u, ‖bm w (fun g=>ab D (a g)) u‖ ≤ξ* ‖u‖)
  (hS:∀y, ‖bm w (fun g=>aZ i s (a g)) y‖ ≤ ‖y‖)
  (k7:∀x, ‖B x‖ ≤ ‖x‖)
  (k8:∀x,L x=0→ ‖B x‖ ≤β* ‖x‖)
  (f:aT (aM V m s)):
  ‖bm w (fun g=>aZ i s (a g)) (B f)‖ ≤ max ξ β* ‖f‖ :=by
 have rz (j:ℕ):(bm w (fun g=>aZ j s (a g))).IsSymmetric:=
  el _ _ inv hw (fun g y=>iR _ _ (ha g) y)
 exact oJ (rz m) (rz i) B L hB hL gv
  (iS hd hn w a inv hw ha gv a7) hS k7 k8 f
end
end aj
end
end ag
namespace ag
section
open Finset
namespace al
variable{α:Type*}[De α]
def bU(w:Eu α)(S:Fn α):Fn α:=S.image w\S
noncomputable def ba(w:Eu α)(S:Fn α):ℝ:=
 (1/2:ℝ)^(bU w S).card
def iU(w:Eu α)(S:Fn α):Fn α:=
 S.image w∪S.image w.symm
lemma gW(w:Eu α)(S:Fn α):0≤ba w S:=by
 unfold ba
 positivity
lemma vn(w:Eu α)(S:Fn α)(z:α):
  ba w (insert z S)≤2*ba w S:=by
 have zV:bU w S⊆insert z (bU w (insert z S)):=by
  intro y hy
  obtain⟨h,hs⟩:=mem_sdiff.mp hy
  by_cases he:y=z
  ·exact mem_insert.mpr (.inl he)
  exact mem_insert.mpr (.inr (mem_sdiff.mpr ⟨image_mono w (subset_insert _ _) h,
   fun hh=>(mem_insert.mp hh).elim he hs⟩))
 have hc:=(card_le_card zV).trans (card_insert_le _ _)
 have h:=pow_le_pow_of_le_one (by norm_num:(0:ℝ)≤1/2)
  (by norm_num:(1:ℝ)/2≤1) hc
 rw[pow_succ]at h
 unfold ba
 linarith only[h]
lemma rA(w:Eu α)(S:Fn α)(z:α)(hz:z∉iU w S):
  bU w (insert z S)=if w z=z then bU w S else insert (w z) (bU w S):=by
 have hx:z∉S.image w:=fun h=>hz (mem_union.mpr (.inl h))
 have hw:w z∉S:=fun h=>hz (mem_union.mpr (.inr
  (mem_image.mpr ⟨w z,h,w.symm_apply_apply z⟩)))
 unfold bU
 rw[image_insert]
 ext y
 split
 ·next h=>
  rw[h]
  simp only[mem_sdiff,mem_insert]
  by_cases h':y=z
  ·subst y;simp[hx]
  ·simp[h']
 ·next h=>
  simp only[mem_sdiff,mem_insert]
  by_cases h':y=z
  ·subst y;simp[hx,Ne.symm h]
  by_cases zW:y=w z
  ·subst y;simp[hw,h]
  simp[h',zW]
lemma rB(w:Eu α)(S:Fn α)(z:α)(hz:z∉S):
  ba w (insert z S)≤
   (1/2+(if w z=z then 1/2 else 0)+(if z∈iU w S then 3/2 else 0))*
   ba w S:=by
 have hp:=gW w S
 by_cases hb:z∈iU w S
 ·simp only[hb,↓reduceIte]
  split<;>linarith only[hp,vn w S z]
 have hn:w z∉bU w S:=by
  intro h
  obtain⟨x,hx,he⟩:=mem_image.mp (mem_sdiff.mp h).1
  exact hz (w.injective he▸hx)
 unfold ba
 rw[rA w S z hb]
 by_cases he:w z=z
 ·simp only[hb,he,↓reduceIte]
  exact le_of_eq (by ring)
 ·simp only[hb,he,↓reduceIte,card_insert_of_notMem hn,pow_succ]
  exact le_of_eq (by ring)
variable[Ft α]
def ar(w:Eu α):=univ.filter (fun z=>w z=z)
lemma k9(w:Eu α)(S:Fn α)
  (b4:2*(ar w).card≤Fi α)
  (bh:100*S.card≤Fi α):
  (∑z∈univ\S,ba w (insert z S))≤
    ((univ\S).card:ℝ)*((4/5)*ba w S):=by
 let L:=univ\S
 have hf:(L.filter fun z=>w z=z).card≤(ar w).card:=
  card_le_card (filter_subset_filter _ (subset_univ L))
 have ht:(L.filter fun z=>z∈iU w S).card≤S.card+S.card:=by
  have hs:(L.filter fun z=>z∈iU w S)⊆iU w S:=
   fun _ h=>(mem_filter.mp h).2
  exact(card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
 have hc:L.card=Fi α-S.card:=by
  unfold L
  rw[card_sdiff_of_subset (subset_univ _),card_univ]
 have p7:5*(L.filter fun z=>w z=z).card+
   15*(L.filter fun z=>z∈iU w S).card≤3*L.card:=by omega
 have la:5*((L.filter fun z=>w z=z).card:ℝ)+
   15*((L.filter fun z=>z∈iU w S).card:ℝ)≤3*(L.card:ℝ):=by
  exact_mod_cast p7
 have hh:(∑z∈L,(1/2+(if w z=z then 1/2 else 0)+
   (if z∈iU w S then 3/2 else 0):ℝ))≤L.card*(4/5:ℝ):=by
  rw[sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter]
  simp only[sum_const,nsmul_eq_mul]
  linarith only[la]
 refine(sum_le_sum (s:=L) fun z h=>rB w S z (mem_sdiff.mp h).2).trans ?_
 rw[←sum_mul,←mul_assoc]
 exact AC hh (gW w S)
lemma lb (w : Eu α) (s : ℕ)
  (b4:2*(ar w).card≤Fi α)
  (bh:100*s≤Fi α):
  (∑S∈(univ:Fn α).powersetCard s,ba w S)≤
    (((univ:Fn α).powersetCard s).card:ℝ)*(4/5)^s:=by
 let U:Fn α:=univ
 induction s with
 | zero=>simp[ba,bU]
 | succ s ih=>
  specialize ih (by omega)
  have bC:=b1.eJ U s
  have cw:0<((s+1:ℕ):ℝ):=by positivity
  apply(mul_le_mul_iff_right₀ cw).mp
  calc
   _=∑S∈U.powersetCard (s+1),∑_z∈S,ba w S:=by
    rw[mul_sum]
    apply sum_congr rfl
    intro S hs
    rw[sum_const,nsmul_eq_mul,(mem_powersetCard.mp hs).2]
   _=∑R∈U.powersetCard s,∑z∈U\R,ba w (insert z R):=
    b1.e5 U s (fun S _=>ba w S)
   _≤∑R∈U.powersetCard s,((U.card-s:ℕ):ℝ)*(4/5*ba w R):=by
    apply sum_le_sum
    intro R hr
    obtain⟨dE,cp⟩:=mem_powersetCard.mp hr
    have h:=k9 w R b4 (by omega)
    change((∑z∈U\R,ba w (insert z R))≤
          ((U\R).card:ℝ)*((4/5)*ba w R))at h
    rw[card_sdiff_of_subset dE,cp]at h
    exact h
   _≤((U.card-s:ℕ):ℝ)*(4/5*(((U.powersetCard s).card:ℝ)*(4/5)^s)):=by
    rw[←mul_sum,←mul_sum]
    exact AE (AE ih (by norm_num)) (by positivity)
   _=_:=by
    change _=((s+1:ℕ):ℝ)*(((U.powersetCard (s+1)).card:ℝ)*(4/5)^(s+1))
    rw[pow_succ,←mul_assoc ((s+1:ℕ):ℝ),mul_comm ((s+1:ℕ):ℝ),bC]
    ring
end al
end
section
namespace br
open Finset b1
variable{α:Type*}[De α]
noncomputable def a8(U:Fn α)(m:ℕ)(f g:Fn α→ℝ):ℝ:=
 (∑S∈U.powersetCard m,f S*g S)/(U.powersetCard m).card
def b8(A S:Fn α):ℝ:=if A⊆S then 1 else 0
def e7(U:Fn α)(m d:ℕ)(f:Fn α→ℝ):Prop:=
 ∀A⊆U,A.card<d→a8 U m f (b8 A)=0
omit [De α]in
lemma cF(U:Fn α)(m:ℕ)(f:Fn α→ℝ):
  0≤aJ U m f:=
 div_nonneg (sum_nonneg fun _ _=>sq_nonneg _) (AP _)
omit [De α]in
lemma nR(U:Fn α)(m:ℕ)(f:Fn α→ℝ):
  a8 U m f f=aJ U m f:=by simp only[a8,aJ,sq]
omit [De α]in
lemma mC (U:Fn α)(m:ℕ)(f g:Fn α→ℝ):
  (a8 U m f g)^2≤aJ U m f*aJ U m g:=by
 unfold a8 aJ
 rw[div_pow,div_mul_div_comm,←sq]
 exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)
omit [De α]in
private lemma nc(U:Fn α){m:ℕ}(hm:m≤U.card):
  0<((U.powersetCard m).card:ℝ):=
 Nat.cast_pos.mpr (card_pos.mpr (powersetCard_nonempty.mpr hm))
lemma nS(U:Fn α)(k:ℕ)(f g:Fn α→ℝ):
  a8 U k (fu U k f) g=a8 U (k+1) f (up (k+1) g):=by
 have h:(∑R∈U.powersetCard k,k1 U f R*g R)=
   ∑S∈U.powersetCard (k+1),f S*q3 g S:=by
  unfold k1 q3
  simp only[sum_mul,mul_sum]
  rw[e5 U k (fun S x=>f S*g (S.erase x))]
  apply sum_congr rfl
  intro R _
  apply sum_congr rfl
  intro x hx
  rw[erase_insert (mem_sdiff.mp hx).2]
 have hd:((U.card-k:ℕ):ℝ)*(U.powersetCard k).card=
   ((k+1:ℕ):ℝ)*(U.powersetCard (k+1)).card:=by
  rw[mul_comm,←eJ,mul_comm]
 unfold a8 fu up
 simp only[div_mul_eq_mul_div,←mul_div_assoc]
 have nM (S:Fn (Fn α)) (v:Fn α→ℝ) (r:ℝ):
   (∑x∈S,v x/r)=(∑x∈S,v x)/r:=by
  simp only[div_eq_mul_inv,sum_mul]
 rw[nM,nM,div_div,div_div,h,hd]
lemma nT (A S:Fn α):
  q3 (b8 A) S=((S.card-A.card:ℕ):ℝ)*b8 A S:=by
 by_cases hs:A⊆S
 ·have hf:S.filter (fun x=>A⊆S.erase x)=S\A:=by
   ext x
   rw[mem_filter,mem_sdiff]
   constructor
   ·exact fun h=>⟨h.1,fun hx=>notMem_erase _ _ (h.2 hx)⟩
   ·rintro⟨hx,hn⟩
    exact⟨hx,fun y hy=>mem_erase.mpr ⟨fun e=>hn (e▸hy),hs hy⟩⟩
  unfold q3 b8
  rw[if_pos hs,mul_one,←sum_filter,hf,sum_const,nsmul_eq_mul,mul_one,
   card_sdiff_of_subset hs]
 ·have hn (x:α):¬A⊆S.erase x:=fun h=>hs (h.trans (erase_subset _ _))
  simp[q3,b8,hn,hs]
lemma ca(U:Fn α)(k:ℕ)(f:Fn α→ℝ)(A:Fn α):
  a8 U k (fu U k f) (b8 A)=
   (((k+1-A.card:ℕ):ℝ)/((k+1:ℕ):ℝ))*
   a8 U (k+1) f (b8 A):=by
 rw[nS]
 unfold a8
 rw[←mul_div_assoc,mul_sum]
 congr 1
 apply sum_congr rfl
 intro S hS
 unfold up
 rw[nT,(mem_powersetCard.mp hS).2]
 ring
lemma e7.gw{U:Fn α}{k d:ℕ}{f:Fn α→ℝ}
  (h:e7 U (k+1) d f):e7 U k d (fu U k f):=by
 intro A ha hc
 rw[ca,h A ha hc,mul_zero]
lemma eS{U A:Fn α}{k:ℕ}(ha:A∈U.powersetCard k)
  (f:Fn α→ℝ):
  a8 U k f (b8 A)=f A/(U.powersetCard k).card:=by
 unfold a8
 rw[sum_eq_single_of_mem A ha]
 ·simp[b8]
 ·intro B hb hn
  have dS:¬A⊆B:=by
   intro h
   have hc:B.card≤A.card:=by
    rw[(mem_powersetCard.mp hb).2,(mem_powersetCard.mp ha).2]
   exact hn (eq_of_subset_of_card_le h hc).symm
  simp[b8,dS]
lemma e7.j4{U:Fn α}{k d:ℕ}{f:Fn α→ℝ}
  (h:e7 U k d f)(hk:k<d):aJ U k f=0:=by
 unfold aJ
 have hv:∀A∈U.powersetCard k,f A^2=0:=by
  intro A ha
  have hp:=h A (mem_powersetCard.mp ha).1 (by rw[(mem_powersetCard.mp ha).2];exact hk)
  have hn:0<((U.powersetCard k).card:ℝ):=
   Nat.cast_pos.mpr (card_pos.mpr ⟨A,ha⟩)
  rw[eS ha]at hp
  have hz:=(div_eq_zero_iff.mp hp).resolve_right hn.ne'
  rw[hz,zero_pow (by decide:2≠0)]
 rw[sum_eq_zero hv,zero_div]
noncomputable def dj(d j:ℕ):ℝ:=max (1-(d:ℝ)/j) 0
lemma cm(d j:ℕ):0≤dj d j:=le_max_right _ _
private lemma nd{d j:ℕ}(hj:0<j)(hd:d≤j):
  dj d j=1-(d:ℝ)/j:=
 max_eq_left (sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hj)).mpr (Nat.cast_le.mpr hd)))
private lemma dH{d k:ℕ}(hd:d≤k+1):
  1/((k+2:ℕ):ℝ)+((k+1:ℕ):ℝ)/((k+2:ℕ):ℝ)*dj d (k+1)
   =dj d (k+2):=by
 have bI:0<((k+1:ℕ):ℝ):=Nat.cast_pos.mpr (by omega)
 have bB:0<((k+2:ℕ):ℝ):=Nat.cast_pos.mpr (by omega)
 rw[nd (by omega) hd,nd (by omega) (by omega),div_mul_eq_mul_div,
  ←add_div,mul_sub,mul_one,mul_div_cancel₀ _ bI.ne']
 have he:1+(((k+1:ℕ):ℝ)-d)=((k+2:ℕ):ℝ)-d:=by
  simp only[Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring
 rw[he,sub_div,div_self bB.ne']
private lemma oK{U:Fn α}{k:ℕ}{f:Fn α→ℝ}{c:ℝ}(hc:0≤c)
  (hu:aJ U (k+1) (up (k+1) (fu U k f))≤c*aJ U k (fu U k f)):
  aJ U k (fu U k f)≤c*aJ U (k+1) f:=by
 let g:=fu U k f
 have hs:=mC U (k+1) f (up (k+1) g)
 rw[←nS]at hs
 change(a8 U k g g)^2≤_ at hs
 rw[nR]at hs
 rcases (cF U k g).eq_or_lt with hz | hp
 ·change aJ U k g≤_
  rw[←hz]
  exact mul_nonneg hc (cF _ _ _)
 ·apply(mul_le_mul_iff_left₀ hp).mp
  calc
   aJ U k g*aJ U k g=(aJ U k g)^2:=(sq _).symm
   _≤aJ U (k+1) f*aJ U (k+1) (up (k+1) g):=hs
   _≤aJ U (k+1) f*(c*aJ U k g):=
    AE hu (cF _ _ _)
   _=_:=by ring
private lemma e8(U:Fn α){k:ℕ}(hk:k+1≤U.card)
  (g:Fn α→ℝ):
  a8 U k (fu U k (fun _=>1)) g=a8 U k (fun _=>1) g:=by
 unfold a8
 congr 1
 apply sum_congr rfl
 intro S hs
 have hm:0<((U.card-k:ℕ):ℝ):=Nat.cast_pos.mpr (by omega)
 unfold fu k1
 rw[sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset (mem_powersetCard.mp hs).1,
  (mem_powersetCard.mp hs).2,div_self hm.ne']
private lemma mD(U:Fn α)(hu:1≤U.card)(g:Fn α→ℝ):
  aJ U 1 (up 1 g)=aJ U 0 g:=by
 let gs:=fun S=>g S^2
 calc
  _=a8 U 1 (fun _=>1) (up 1 gs):=by
   unfold aJ a8
   congr 1
   apply sum_congr rfl
   intro S hs
   obtain⟨x,rfl⟩:=card_eq_one.mp (mem_powersetCard.mp hs).2
   simp[up,q3,gs]
  _=a8 U 0 (fu U 0 (fun _=>1)) gs:=(nS U 0 _ _).symm
  _=a8 U 0 (fun _=>1) gs:=e8 U hu _
  _=_:=by simp only[a8,aJ,gs,one_mul]
lemma e7.bg{U:Fn α}{d:ℕ}(k:ℕ)
  (hk:k+1≤U.card){f:Fn α→ℝ}(h:e7 U (k+1) d f):
  aJ U k (fu U k f)≤dj d (k+1)*aJ U (k+1) f:=by
 induction k generalizing f with
 | zero=>
   by_cases hd:d=0
   ·subst d
    apply oK (cm _ _)
    rw[show dj 0 (0+1)=1 by simp[dj],one_mul]
    exact(mD U hk _).le
   ·rw[h.gw.j4 (by omega)]
    exact mul_nonneg (cm _ _) (cF _ _ _)
 | succ k ih=>
   by_cases hs:k+1<d
   ·rw[h.gw.j4 hs]
    exact mul_nonneg (cm _ _) (cF _ _ _)
   have e3:d≤k+1:=by omega
   let g:=fu U (k+1) f
   have hi:=ih (by omega) h.gw
   apply oK (cm _ _)
   calc
    aJ U (k+2) (up (k+2) g)
     ≤1/((k+2:ℕ):ℝ)*aJ U (k+1) g+
      ((k+1:ℕ):ℝ)/((k+2:ℕ):ℝ)*aJ U k (fu U k g):=
     gN U k hk g
    _≤1/((k+2:ℕ):ℝ)*aJ U (k+1) g+
      ((k+1 : ℕ) : ℝ) / ((k+2 : ℕ) : ℝ) *
        (dj d (k+1)*aJ U (k+1) g):=
     add_le_add_right (AE hi (by positivity)) _
    _=_:=by rw[←mul_assoc,←add_mul,dH e3]
noncomputable def bj(U:Fn α)(m:ℕ)(f:Fn α→ℝ)
  (A:Fn α):ℝ:=
 let T:=(U.powersetCard m).filter (fun S=>A⊆S)
 (∑S∈T,f S)/T.card
private lemma dT (U:Fn α){m:ℕ}(hm:m≤U.card)
  (f:Fn α→ℝ)(A:Fn α):
  bj U m f A=a8 U m f (b8 A)/a8 U m (fun _=>1) (b8 A):=by
 unfold a8
 rw[div_div_div_cancel_right₀ (nc U hm).ne']
 simp only[b8,mul_ite,mul_one,mul_zero]
 rw[←sum_filter,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
 rfl
lemma iV(U:Fn α){k:ℕ}(hk:k+1≤U.card)
  (f:Fn α→ℝ){A:Fn α}(ha:A.card≤k):
  bj U (k+1) f A=bj U k (fu U k f) A:=by
 have hc:0<(((k+1-A.card:ℕ):ℝ)/((k+1:ℕ):ℝ)):=
  div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
 rw[dT U hk,dT U (by omega:k≤U.card),
  ←e8 U hk (b8 A),ca,ca,
  mul_div_mul_left _ _ hc.ne']
lemma gX{U A:Fn α}{i:ℕ}(ha:A∈U.powersetCard i)
  (f:Fn α→ℝ):bj U i f A=f A:=by
 have hi:i≤U.card:=powersetCard_nonempty.mp ⟨A,ha⟩
 rw[dT U hi,eS ha,eS ha,
  div_div_div_cancel_right₀ (nc U hi).ne',div_one]
omit [De α]in
private lemma nf{U:Fn α}{i:ℕ}{f g:Fn α→ℝ}
  (h:∀S∈U.powersetCard i,f S=g S):aJ U i f=aJ U i g:=by
 unfold aJ
 congr 1
 exact sum_congr rfl fun S hs=>congrArg (fun x:ℝ=>x^2) (h S hs)
private lemma ic(U:Fn α)(r k:ℕ)(hk:r+k≤U.card)
  (f:Fn α→ℝ):
  e7 U (r+k) (r+1) f↔
   ∀A∈U.powersetCard r,bj U (r+k) f A=0:=by
 constructor
 ·intro h A ha
  rw[dT U hk,h A (mem_powersetCard.mp ha).1 (by
   rw[(mem_powersetCard.mp ha).2]
   omega),zero_div]
 ·intro hz
  induction k generalizing f with
  | zero=>
    intro B _ _
    unfold a8
    have hv:∀A∈U.powersetCard r,f A*b8 B A=0:=by
     intro A ha
     have hA:=hz A ha
     rw[Nat.add_zero,gX ha]at hA
     rw[hA,zero_mul]
    rw[Nat.add_zero,sum_eq_zero hv,zero_div]
  | succ k ih=>
    have hr:e7 U (r+k) (r+1) (fu U (r+k) f):=by
     apply ih (by omega)
     intro A ha
     have mv:A.card≤r+k:=by rw[(mem_powersetCard.mp ha).2];omega
     rw[←iV U (by omega:r+k+1≤U.card) f mv]
     exact hz A ha
    intro B hb hB
    have hv:=hr B hb hB
    rw[ca]at hv
    have hc:0<(((r+k+1-B.card:ℕ):ℝ)/((r+k+1:ℕ):ℝ)):=
     div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    exact(mul_eq_zero.mp hv).resolve_left hc.ne'
lemma fP{U:Fn α}{r m:ℕ}(hr:r≤ m)(hm:m≤U.card)
  (f:Fn α→ℝ):
  e7 U m (r+1) f↔∀A∈U.powersetCard r,bj U m f A=0:=by
 have h:=ic U r (m-r) (by omega) f
 rw[Nat.add_sub_of_le hr]at h
 exact h
private lemma oL(d:ℕ){j m:ℕ}(hj:0<j)(kq:j≤ m):
  dj d j≤dj d m:=by
 apply max_le_max _ le_rfl
 exact sub_le_sub_left
  (div_le_div_of_nonneg_left (AP d) (Nat.cast_pos.mpr hj)
    (Nat.cast_le.mpr kq)) 1
lemma e7.oM{U:Fn α}{d:ℕ}(i k:ℕ)
  (hm:i+k≤U.card){f:Fn α→ℝ}(h:e7 U (i+k) d f):
  aJ U i (bj U (i+k) f)≤
   (∏r∈range k,dj d (i+r+1))*aJ U (i+k) f:=by
 induction k generalizing f with
 | zero=>
   simp only[range_zero,prod_empty,one_mul,Nat.add_zero]
   exact le_of_eq (nf fun _ hS=>gX hS f)
 | succ k ih=>
   have sY:=ih (by omega) h.gw
   have dF:=h.bg (i+k) hm
   have hE:aJ U i (bj U (i+k+1) f)=
     aJ U i (bj U (i+k) (fu U (i+k) f)):=by
    apply nf
    intro S hs
    exact iV U hm f (by rw[(mem_powersetCard.mp hs).2];exact Nat.le_add_right i k)
   rw[prod_range_succ,mul_assoc]
   apply le_trans (le_of_eq hE)
   apply le_trans sY
   exact AE dF (prod_nonneg fun _ _=>cm _ _)
lemma e7.uk{U:Fn α}{i m d:ℕ}
  (hi:i≤ m)(hm:m≤U.card){f:Fn α→ℝ}(h:e7 U m d f):
  aJ U i (bj U m f)≤
   (∏r∈range (m-i),dj d (i+r+1))*aJ U m f:=by
 have he:=Nat.add_sub_of_le hi
 have h':e7 U (i+(m-i)) d f:=by rw[he];exact h
 have hv:=h'.oM i (m-i) (by omega)
 rw[he]at hv
 exact hv
private lemma jG(d i k m:ℕ)(hk:i+k≤ m):
  (∏r∈range k,dj d (i+r+1))≤dj d m^k:=by
 induction k with
 | zero=>simp
 | succ k ih=>
   rw[prod_range_succ,pow_succ]
   exact mul_le_mul (ih (by omega)) (oL d (by omega) hk)
    (cm _ _) (pow_nonneg (cm _ _) _)
lemma e7.dc{U:Fn α}{i m d:ℕ}
  (hi:i≤ m)(hm:m≤U.card){f:Fn α→ℝ}(h:e7 U m d f):
  aJ U i (bj U m f)≤
   max (1-(d:ℝ)/m) 0^(m-i)*aJ U m f:=by
 apply le_trans (h.uk hi hm)
 exact AC (jG d i (m-i) m (by omega))
  (cF _ _ _)
lemma dc{U:Fn α}{i m:ℕ}
  (hi:i≤ m)(hm:m≤U.card)(f:Fn α→ℝ):
  aJ U i (bj U m f)≤aJ U m f:=by
 have h:e7 U m 0 f:=fun _ _ hc=>(Nat.not_lt_zero _ hc).elim
 simpa using h.dc hi hm
lemma ie{ι:Type*}(I:Fn ι){U:Fn α}{i m d:ℕ}
  (hi:i≤ m)(hm:m≤U.card)(F:ι→Fn α→ℝ)
  (h:∀a∈I,e7 U m d (F a)):
  (∑a∈I,aJ U i (bj U m (F a)))≤
    max (1-(d:ℝ)/m) 0^(m-i)*∑a∈I,aJ U m (F a):=by
 rw[mul_sum]
 exact sum_le_sum fun a ha=>(h a ha).dc hi hm
end br
end
section
open Finset
namespace ai
variable{B:Type*}[Ft B]
def d4(M:B→B→ℝ)(v:B→ℝ):=∑i,∑j,M i j*(v i*v j)
def dk(M:B→B→ℝ):=∑i,∑j,M i j^2
lemma ld(M N:B→B→ℝ)(v:B→ℝ):
  d4 (M-N) v=d4 M v-d4 N v:=by
 simp only[d4,Pi.sub_apply,sub_mul,sum_sub_distrib]
lemma ig(M:B→B→ℝ)(v:B→ℝ)(δ:ℝ)(iW:0≤δ)
  (hM:dk M≤δ^2):d4 M v≤δ*sq v:=by
 have sZ:=sum_mul_sq_le_sq_mul_sq ((univ:Fn B)×ˢ (univ:Fn B))
  (fun p=>M p.1 p.2) (fun p=>v p.1*v p.2)
 simp only[sum_product,mul_pow]at sZ
 have prod:(∑i,∑j,v i^2*v j^2)=(sq v)^2:=by
  rw[pow_two]
  simp only[sq,sum_mul_sum]
 rw[prod]at sZ
 apply le_of_sq_le_sq
 ·rw[mul_pow]
  exact sZ.trans (AC hM (sq_nonneg _))
 ·exact mul_nonneg iW (sum_nonneg fun _ _=>sq_nonneg _)
lemma s0{ι:Type*}[Ft ι](K:ι→B→B→ℝ)(v:B→ℝ):
  d4 (fun i j=>∑t,K t i j) v=∑t,d4 (K t) v:=by
 simp only[d4,sum_mul]
 rw[sum_comm (s:=(univ:Fn ι))]
 apply sum_congr rfl
 intro i _
 rw[sum_comm]
lemma rC[De B](s t:Eu B)(a:ℝ)(v:B→ℝ):
  d4 (fun i j=>if s i=t j then a else 0) v=
   a*(∑z,v (s.symm z)*v (t.symm z)):=by
 unfold d4
 have he (i j:B):s i=t j↔t.symm (s i)=j:=(t.symm_apply_eq).symm
 simp only[he,ite_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]
 rw[←Equiv.sum_comp s (fun z=>v (s.symm z)*v (t.symm z))]
 simp only[Equiv.symm_apply_apply,mul_sum]
variable{A G C:Type*}[Ft G][Ft C]{W:cb G A B}
namespace dd
variable[De B](D:dd W C)(s:G→Eu B)
noncomputable def b9(x:A)(i j:B):ℝ:=
 ∑t,∑g,∑h,if s g i=s h j then
  D.aG x t g*D.aG x t h/D.wt x t else 0
lemma dm(x:A)(v:B→ℝ):
  D.aJ s x v=d4 (D.b9 s x) v:=by
 rw[D.nP]
 unfold b9
 simp only[s0,rC]
end dd
end ai
end
section
open Finset
namespace ai
variable{α I J A G:Type*}
def a3(I:Type*)(w:Eu α):Eu (I→α) where
 toFun z i:=w (z i)
 invFun z i:=w.symm (z i)
 left_inv z:=funext fun i=>w.symm_apply_apply (z i)
 right_inv z:=funext fun i=>w.apply_symm_apply (z i)
def en(x:J→α)(z:I→α):Prop:=
 In z∧∀i j,z i≠x j
variable[De I][Ft α]
def aD(X:A→J→α)(x:A)(f:(I→α)→ℝ):Prop:=
 (∀z,¬en (X x) z→f z=0)∧
 (∀z i,∑y,f (Function.update z i y)=0)
lemma gY(X:A→J→α)(x:A):
  aD (I:=I) X x 0:=by simp[aD]
variable[Ft G]
lemma eT (W:cb G A (I→α))(X:A→J→α)(w:G→Eu α)
  (hp:∀g x j,X (W.p g x) j=w g (X x j))
  (hs:∀g z,W.s g z=a3 I (w g) z)
  (f:A→(I→α)→ℝ)(hf:cb.aY (aD X) f):
  cb.aY (aD X) (W.bg f):=by
 intro x
 constructor
 ·intro z hv
  unfold cb.bg
  apply sum_eq_zero
  intro g _
  have rD:¬en (X (W.p g x)) (W.s g z):=by
   rw[hs]
   intro h
   apply hv
   constructor
   ·intro i j uc
    exact h.1 (show w g (z i)=w g (z j) by rw[uc])
   ·intro i j he
    apply h.2 i j
    rw[hp,←he]
    rfl
  rw[(hf _).1 _ rD,mul_zero]
 ·intro z i
  unfold cb.bg
  rw[sum_comm]
  apply sum_eq_zero
  intro g _
  rw[←mul_sum]
  have hu (y:α):W.s g (Function.update z i y)=
    Function.update (W.s g z) i (w g y):=by
   rw[hs,hs]
   funext j
   change w g ((Function.update z i y) j)=
    Function.update (fun k=>w g (z k)) i (w g y) j
   by_cases h:j=i<;>simp[h]
  simp only[hu]
  rw[Equiv.sum_comp (w g) (fun a=>f (W.p g x) (Function.update (W.s g z) i a)),
   (hf _).2,mul_zero]
end ai
end
section
namespace aj
open Finset
open scoped RealInnerProductSpace
noncomputable section
variable{V X G:Type*}
def ah(G:Type*)[Ft G](_:G):ℝ:=(Fi G:ℝ)⁻¹
def aE[Ft G](w:G→ℝ)(g:G):ℝ:=
 w g-ah G g
lemma aR[Ft G][Nonempty G]:
  (∑g:G,ah G g)=1:=by
 have h:(Fi G:ℝ)≠0:=(Nat.cast_pos.mpr Fintype.card_pos).ne'
 simp only[ah,sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ h]
variable[Ft G][Ft X]
lemma s3(w:G→ℝ)(a:G→Eu X)(f:aT X):
  bm w a f=∑g,w g•pull (a g) f:=by
 ext x
 let ev:aT X→ₗ[ℝ] ℝ:=
  {toFun:=fun u=>u x,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
 change(∑g,w g*f (a g x))=ev (∑g,w g•pull (a g) f)
 rw[map_sum]
 rfl
lemma mE(p:Eu X)(f:aT X): ‖pull p f‖ = ‖f‖ :=by
 apply(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
 rw[EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
 exact Equiv.sum_comp p (fun x=> ‖f x‖ ^2)
lemma e9(w:G→ℝ)
  (hw:∀g,0≤w g)(bV:∑g,w g=1)
  (a:G→Eu X)(f:aT X): ‖bm w a f‖ ≤ ‖f‖ :=by
 rw[s3]
 apply(norm_sum_le _ _).trans
 calc
  _=∑g,w g* ‖f‖ :=by
   apply sum_congr rfl
   intro g _
   rw[norm_smul,mE,Real.norm_of_nonneg (hw g)]
  _≤ ‖f‖ :=by rw[←sum_mul,bV,one_mul]
lemma ij(w:G→ℝ)(bV:∑g,w g=1)
  (a:G→Eu X)(f:aT X):
  (∑x,bm w a f x)=∑x,f x:=by
 simp only[bZ]
 rw[sum_comm]
 simp only[←mul_sum,Equiv.sum_comp,←sum_mul,bV,one_mul]
variable[Group G]
lemma eK(a:G→Eu X)
  (ha:∀g h x,a (g*h) x=a g (a h x))(f:aT X)(k:G)(x:X):
  bm (ah G) a f (a k x)=bm (ah G) a f x:=by
 rw[bZ,bZ]
 apply Fintype.sum_equiv (Equiv.mulRight k)
 intro g
 change ah G g*f (a g (a k x))=ah G (g*k)*f (a (g*k) x)
 rw[ha]
 rfl
lemma f0(w:G→ℝ)(bV:∑g,w g=1)
  (a:G→Eu X)(ha:∀g h x,a (g*h) x=a g (a h x))
  (f:aT X):bm w a (bm (ah G) a f)=bm (ah G) a f:=by
 ext x
 rw[bZ]
 simp only[eK a ha,←sum_mul,bV,one_mul]
lemma fa(a:G→Eu X)
  (ha:∀g h x,a (g*h) x=a g (a h x))(wE:∀x,a 1 x=x)
  (f:aT X): ‖f-bm (ah G) a f‖ ≤ ‖f‖ :=by
 have hs:(bm (ah G) a).IsSymmetric:=by
  apply el _ _ (Equiv.inv G) (fun _=>rfl)
  intro g x
  change a g⁻¹ (a g x)=x
  rw[←ha,inv_mul_cancel,wE]
 have he:=hs f (bm (ah G) a f)
 rw[f0 _ aR a ha,real_inner_self_eq_norm_sq]at he
 apply(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
 rw[norm_sub_sq_real,←he]
 linarith only[sq_nonneg ‖bm (ah G) a f‖]
lemma j5(w:G→ℝ)(bV:∑g,w g=1)
  (a:G→Eu X)(ha:∀g h x,a (g*h) x=a g (a h x))
  (f:aT X):
  bm (aE w) a f=bm w a (f-bm (ah G) a f):=by
 rw[map_sub,f0 _ bV a ha]
 ext x
 change(∑g,(w g-ah G g)*f (a g x))=
  (∑g,w g*f (a g x))-∑g,ah G g*f (a g x)
 simp only[sub_mul,sum_sub_distrib]
lemma f1(w:G→ℝ)(hw:∀g,0≤w g)
  (bV:∑g,w g=1)(a:G→Eu X)
  (ha:∀g h x,a (g*h) x=a g (a h x))(wE:∀x,a 1 x=x)
  (f:aT X): ‖bm (aE w) a f‖ ≤ ‖f‖ :=by
 rw[j5 _ bV a ha]
 exact(e9 w hw bV a _).trans (fa a ha wE f)
lemma fQ(w:G→ℝ)
  (bV:∑g,w g=1)(a:G→Eu X)
  (ha:∀g h x,a (g*h) x=a g (a h x))(wE:∀x,a 1 x=x)
  {ξ:ℝ}(gv:0≤ξ)
  (bS:∀u:aT X,(∑x,u x)=0→ ‖bm w a u‖ ≤ξ* ‖u‖)
  (f:aT X): ‖bm (aE w) a f‖ ≤ξ* ‖f‖ :=by
 rw[j5 _ bV a ha]
 have h0:(∑x,(f-bm (ah G) a f) x)=0:=by
  change(∑x,(f x-bm (ah G) a f x))=0
  rw[sum_sub_distrib,ij _ aR,sub_self]
 exact(bS _ h0).trans (AE (fa a ha wE f) gv)
lemma aQ(D:ℕ)(g h:Eu V)(z:aa V D):
  ab D (g*h) z=ab D g (ab D h z):=
 Fu fun _=>rfl
lemma bc(D:ℕ)(z:aa V D):
  ab D (1:Eu V) z=z:=
 Fu fun _=>rfl
lemma j6(i s:ℕ)(g h:Eu V)(z:aM V i s):
  aZ i s (g*h) z=aZ i s g (aZ i s h z):=by
 apply Prod.ext
 ·apply Subtype.ext
  change z.1.val.map (g*h).toEmbedding=
   (z.1.val.map h.toEmbedding).map g.toEmbedding
  rw[map_map]
  rfl
 ·exact Prod.ext (aQ s g h _) (aQ s g h _)
lemma oN(i s:ℕ)(z:aM V i s):
  aZ i s (1:Eu V) z=z:=by
 apply Prod.ext
 ·apply Subtype.ext
  change z.1.val.map (1:Eu V).toEmbedding=z.1.val
  ext x
  rw[mem_map]
  constructor
  ·rintro⟨y,hy,h⟩
   exact(show y=x from h)▸hy
  ·intro hx
   exact⟨x,hx,rfl⟩
 ·exact Prod.ext (bc s _) (bc s _)
variable[Ft V][De V]
lemma eo(i s:ℕ)
  (w:Eu V→ℝ)(hw:∀g,0≤w g)(bV:∑g,w g=1)
  (f:aT (aM V i s)):
  ‖bm (aE w) (aZ i s) f‖ ≤ ‖f‖ :=
 f1 w hw bV _ (j6 i s) (oN i s) f
lemma ep(D:ℕ)
  (w:Eu V→ℝ)(bV:∑g,w g=1){ξ:ℝ}(gv:0≤ξ)
  (bS:∀u:aT (aa V D),(∑x,u x)=0→
    ‖bm w (ab D) u‖ ≤ξ* ‖u‖)(f:aT (aa V D)):
  ‖bm (aE w) (ab D) f‖ ≤ξ* ‖f‖ :=
 fQ w bV _ (aQ D) (bc D) gv bS f
lemma fb{t s D i m:ℕ}
  (hd:t+2*s≤D)(hn:D≤Fi V)
  (w:Eu V→ℝ)(hw:∀g,0≤w g)(bV:∑g,w g=1)
  (b0:∀g,w g⁻¹=w g)
  (B:aT (aM V m s)→ₗ[ℝ] aT (aM V i s))
  (L:aT (aM V m s)→ₗ[ℝ] aT (aM V t s))
  (hB:∀x,bm (aE w) (aZ i s) (B x)=
    B (bm (aE w) (aZ m s) x))
  (hL:∀x,bm (aE w) (aZ t s) (L x)=
    L (bm (aE w) (aZ m s) x))
  {ξ β:ℝ}(gv:0≤ξ)
  (bS:∀u:aT (aa V D),(∑x,u x)=0→
    ‖bm w (ab D) u‖ ≤ξ* ‖u‖)
  (k7:∀x, ‖B x‖ ≤ ‖x‖)
  (k8:∀x,L x=0→ ‖B x‖ ≤β* ‖x‖)
  (f:aT (aM V m s)):
  ‖bm (aE w) (aZ i s) (B f)‖ ≤ max ξ β* ‖f‖ :=by
 have rE (g:Eu V):aE w g⁻¹=aE w g:=by
  simp only[aE,ah,b0]
 exact iT hd hn (aE w) id (Equiv.inv _) rE
  (fun g x=>g.symm_apply_apply x) B L hB hL gv
  (ep D w bV gv bS)
  (eo i s w hw bV) k7 k8 f
end
end aj
end
section
namespace bb
open aj Finset
noncomputable section
variable{V:Type*}[Ft V][De V]{i m s t:ℕ}
def bC (V:Type*)[Ft V](m:ℕ):ℝ:=
 ((univ:Fn V).powersetCard m).card
def lf(V:Type*)[Ft V](m i:ℕ):ℝ:=
 Real.sqrt (bC V m/bC V i)
def beta(m i t:ℕ):ℝ:=
 Real.sqrt (max (1-((t+1:ℕ):ℝ)/m) 0^(m-i))
def bq(x:aT (aM V m s))(p:aa V s×aa V s)(S:Fn V):ℝ:=
 if h:S.card=m then x (⟨S,h⟩,p)else 0
omit [Ft V] [De V]in
@[simp] lemma cH (x : aT (aM V m s)) (p : aa V s × aa V s)
  (S:ay V m):bq x p S.val=x (S,p):=by
 unfold bq
 rw[dif_pos S.property]
omit [De V]in
lemma dn(V:Type*)[Ft V](m:ℕ):0≤bC V m:=AP _
omit [De V]in
lemma gx(hm:m≤Fi V):0<bC V m:=by
 unfold bC
 apply Nat.cast_pos.mpr
 rw[card_pos,powersetCard_nonempty,card_univ]
 exact hm
omit [De V]in
lemma oO(V:Type*)[Ft V](m i:ℕ):
  (lf V m i)^2=bC V m/bC V i:=
 Real.sq_sqrt (div_nonneg (dn _ _) (dn _ _))
lemma nU(m i t:ℕ):
  (beta m i t)^2=max (1-((t+1:ℕ):ℝ)/m) 0^(m-i):=
 Real.sq_sqrt (pow_nonneg (le_max_right _ _) _)
lemma f2(m i t:ℕ):0≤beta m i t:=Real.sqrt_nonneg _
lemma s4(m i t:ℕ):beta m i (min m t)=beta m i t:=by
 by_cases hm:m=0
 ·subst m
  simp[beta]
 have hp:0<(m:ℝ):=Nat.cast_pos.mpr (by omega)
 have hz (r:ℕ) (hr:m≤r):max (1-((r+1:ℕ):ℝ)/m) 0=0:=
  max_eq_right (sub_nonpos.mpr ((one_le_div hp).mpr (Nat.cast_le.mpr (by omega))))
 rcases le_total t m with ht | ht
 ·rw[min_eq_right ht]
 ·unfold beta
  rw[min_eq_left ht,hz m le_rfl,hz t ht]
omit [De V]in
private lemma rF(j:ℕ)(g:ay V j→ℝ)(f:Fn V→ℝ)
  (h:∀S,g S=f S.val):
  (∑S,g S)=∑S∈(univ:Fn V).powersetCard j,f S:=by
 refine sum_bij' (fun S _=>S.val) (fun S hS=>⟨S,(mem_powersetCard.mp hS).2⟩)
  (fun S _=>mem_powersetCard.mpr ⟨subset_univ _,S.property⟩)
  (fun _ _=>mem_univ _) (fun _ _=>rfl) (fun _ _=>rfl) (fun S _=>h S)
omit [De V]in
private lemma jH(j:ℕ)(f:Fn V→ℝ):
  bC V j*b1.aJ univ j f=
   ∑S∈(univ:Fn V).powersetCard j,f S^2:=by
 unfold bC b1.aJ
 by_cases hc:((univ:Fn V).powersetCard j).card=0
 ·rw[card_eq_zero.mp hc]
  simp
 ·exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hc)
omit [De V]in
lemma iX(y:aT (aM V i s))(a:ℝ)
  (F:aa V s×aa V s→Fn V→ℝ)
  (h:∀e:aM V i s,y e=a*F e.2 e.1.val):
  ‖y‖ ^2=bC V i*(a^2*∑p,b1.aJ univ i (F p)):=by
 rw[←real_inner_self_eq_norm_sq,PiLp.inner_apply,Fintype.sum_prod_type,sum_comm]
 rw[mul_sum,mul_sum]
 apply sum_congr rfl
 intro p _
 rw[←mul_assoc,mul_comm _ (a^2),mul_assoc,jH,mul_sum]
 apply rF
 intro S
 rw[Real.inner_apply,h]
 ring
omit [De V]in
lemma iY(x:aT (aM V m s)):
  ‖x‖ ^2=bC V m*∑p,b1.aJ univ m (bq x p):=by
 have h:=iX x 1 (bq x) (by
  rintro⟨S,p⟩
  rw[one_mul]
  exact(cH x p S).symm)
 simpa only[one_pow,one_mul]using h
lemma fL(hi:i≤ m)(hm:m≤Fi V)
  (B:aT (aM V m s)→ₗ[ℝ] aT (aM V i s))
  (hb:∀x (e:aM V i s),
    B x e=lf V m i*br.bj univ m (bq x e.2) e.1.val)
  (x:aT (aM V m s)):
  ‖B x‖ ^2=bC V m*
   ∑p,b1.aJ univ i (br.bj univ m (bq x p)):=by
 rw[iX (B x) (lf V m i)
  (fun p=>br.bj univ m (bq x p)) (hb x)]
 rw[oO,←mul_assoc,mul_div_cancel₀ _ (gx (hi.trans hm)).ne']
lemma k7(hi:i≤ m)(hm:m≤Fi V)
  (B:aT (aM V m s)→ₗ[ℝ] aT (aM V i s))
  (hb:∀x (e:aM V i s),
    B x e=lf V m i*br.bj univ m (bq x e.2) e.1.val)
  (x:aT (aM V m s)): ‖B x‖ ≤ ‖x‖ :=by
 apply(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
 rw[fL hi hm B hb x,iY x]
 apply AE _ (dn _ _)
 exact sum_le_sum fun p _=>br.dc hi (by rw[card_univ];exact hm) (bq x p)
lemma lg(hm:m≤Fi V)(ht:t≤ m)
  (L:aT (aM V m s)→ₗ[ℝ] aT (aM V t s))
  (hl:∀x (e:aM V t s),
    L x e=br.bj univ m (bq x e.2) e.1.val)
  (x:aT (aM V m s))(hz:L x=0)(p:aa V s×aa V s):
  br.e7 univ m (t+1) (bq x p):=by
 apply(br.fP ht (by rw[card_univ];exact hm) (bq x p)).mpr
 intro S hS
 let e:aM V t s:=(⟨S,(mem_powersetCard.mp hS).2⟩,p)
 change br.bj univ m (bq x e.2) e.1.val=0
 rw[←hl x e,hz]
 rfl
lemma k8(hi:i≤ m)(hm:m≤Fi V)(ht:t≤ m)
  (B:aT (aM V m s)→ₗ[ℝ] aT (aM V i s))
  (L:aT (aM V m s)→ₗ[ℝ] aT (aM V t s))
  (hb:∀x (e:aM V i s),
    B x e=lf V m i*br.bj univ m (bq x e.2) e.1.val)
  (hl:∀x (e:aM V t s),
    L x e=br.bj univ m (bq x e.2) e.1.val)
  (x:aT (aM V m s))(hz:L x=0): ‖B x‖ ≤beta m i t* ‖x‖ :=by
 have zX:=f2 m i t
 apply(sq_le_sq₀ (norm_nonneg _) (mul_nonneg zX (norm_nonneg _))).mp
 rw[fL hi hm B hb x,mul_pow,nU,iY x,mul_left_comm _ (bC V m)]
 apply AE _ (dn _ _)
 exact br.ie univ hi (by rw[card_univ];exact hm)
  (bq x) (fun p _=>lg hm ht L hl x hz p)
end
end bb
end
section
open Finset al di
namespace cx
abbrev ay (α:Type*) [Ft α] (s:ℕ):=
 ↥((univ:Fn α).powersetCard s)
variable{α κ Ω O:Type*}[Ft α][De α][Ft κ][De κ][Ft Ω][Ft O]
omit [De α]in
lemma lh{s:ℕ}(h:s≤Fi α):Nonempty (ay α s):=by
 obtain⟨A,hA⟩:=powersetCard_nonempty.mpr (show s≤(univ:Fn α).card by simpa)
 exact⟨⟨A,hA⟩⟩
omit [De α]in
lemma ik{s:ℕ}(A:ay α s):A.val.card=s:=
 (mem_powersetCard.mp A.property).2
lemma oP{s:ℕ}(w:Eu α)(A:ay α s):
  (bU w A.val).card≤ s:=
 (card_le_card sdiff_subset).trans (card_image_le.trans (ik A).le)
lemma iZ(w:Eu α)(s:ℕ)
  (b4:2*(ar w).card≤Fi α)
  (bh:100*s≤Fi α):
  (∑p:ay α s×O,ba w p.1.val)≤
    (Fi (ay α s×O):ℝ)*(4/5)^s:=by
 have b5:(∑A:ay α s,ba w A.val)≤
   (Fi (ay α s):ℝ)*(4/5)^s:=by
  have h:=lb w s b4 bh
  rw[←sum_attach _ (ba w)]at h
  simpa only[ay,Fintype.card_coe,univ_eq_attach]using h
 rw[Fintype.sum_prod_type_right]
 change(∑_:O,∑A:ay α s,ba w A.val)≤_
 rw[sum_const,card_univ,nsmul_eq_mul,
  Fintype.card_prod,Nat.cast_mul,mul_comm (Fi (ay α s):ℝ),mul_assoc]
 exact AE b5 (by positivity)
abbrev lj (κ:Type*) [Ft κ] (k:ℕ):=
 Fin (Fi κ-k)⊕Fin k
lemma kx[Nonempty O](w:Eu α)
  (b4:2*(ar w).card≤Fi α)
  (bh:100*Fi κ≤Fi α)
  (e:Ω≃ay α (Fi κ)×O)(k:Ω→ℕ)
  (hk:∀a,k a=(bU w (e a).1.val).card)
  (eF da:∀a,lj κ (k a)≃κ)
  {f:(κ→α)→ℝ}(hf:b7 f)(hz:∀x,f x≠0→In x):
  (∑x:κ↪α,((∑a,cQ (eF a) (da a) f x)/(Fi Ω:ℝ))^2)≤
    ((4/5:ℝ)^Fi κ)^2*∑x:κ↪α,f x^2:=by
 have hs:Nonempty (ay α (Fi κ)):=lh (by omega)
 have dA:(univ:Fn Ω).Nonempty:=by
  obtain⟨A⟩:=hs
  exact⟨e.symm (A,Classical.arbitrary O),mem_univ _⟩
 have hm (a:Ω) (_:a∈(univ:Fn Ω)):3*k a≤Fi α-Fi κ:=by
  rw[hk]
  have h:=oP w (e a).1
  omega
 have hw:(∑a,(1/2:ℝ)^k a)≤
   ((univ:Fn Ω).card:ℝ)*(4/5)^Fi κ:=by
  rw[card_univ,Fintype.card_congr e]
  refine le_trans ?_ (iZ (O:=O) w _ b4 bh)
  rw[←e.sum_comp (fun p=>ba w p.1.val)]
  exact le_of_eq (sum_congr rfl (fun a _=>by rw[hk];rfl))
 have bound:=e6 hf hz univ dA k eF da hm _ hw
 rw[card_univ]at bound
 exact k6 f (fun x=>(∑a,cQ (eF a) (da a) f x)/
  (Fi Ω:ℝ)) _ hz bound
omit [De α] [De κ]in
noncomputable def bt(A:ay α (Fi κ)):κ≃↥A.val:=
 Fintype.equivOfCardEq (by rw[Fintype.card_coe,ik])
noncomputable def ea(p:ay α (Fi κ)×Eu κ):
  κ↪α where
 toFun i:=(bt p.1 (p.2 i)).val
 inj' _ _ h:=p.2.injective ((bt p.1).injective (Subtype.ext h))
def aS(a:κ↪α):Fn α:=univ.image a
omit [De κ]in
lemma d5(p:ay α (Fi κ)×Eu κ):
  aS (ea p)=p.1.val:=by
 ext a
 constructor
 ·intro ha
  obtain⟨i,_,rfl⟩:=mem_image.mp ha
  exact(bt p.1 (p.2 i)).property
 ·intro ha
  let b:↥p.1.val:=⟨a,ha⟩
  refine mem_image.mpr ⟨p.2.symm ((bt p.1).symm b),mem_univ _, ?_⟩
  change(bt p.1 (p.2 (p.2.symm ((bt p.1).symm b)))).val=a
  rw[Equiv.apply_symm_apply,Equiv.apply_symm_apply]
omit [De κ]in
lemma i0:
  Function.Bijective (ea (κ:=κ) (α:=α)):=by
 constructor
 ·rintro⟨A,σ⟩ ⟨B,τ⟩ he
  have jI:=congrArg aS he
  rw[d5,d5]at jI
  have hAB:A=B:=Subtype.ext jI
  subst B
  have wF:σ=τ:=by
   apply Equiv.ext
   intro i
   apply(bt A).injective
   exact Subtype.ext (congrArg (fun a:κ↪α=>a i) he)
  rw[wF]
 ·intro a
  let A:ay α (Fi κ):=⟨aS a,mem_powersetCard.mpr
   ⟨subset_univ _,(card_image_of_injective _ a.injective).trans card_univ⟩⟩
  let r:κ→↥A.val:=fun i=>⟨a i,mem_image_of_mem a (mem_univ i)⟩
  let t:=(bt A).symm∘r
  have ht:In t:=by
   intro i j he
   exact a.injective (congrArg Subtype.val ((bt A).symm.injective he))
  let σ:Eu κ:=Equiv.ofBijective t ht.bijective_of_finite
  refine⟨(A,σ), ?_⟩
  apply Fu
  intro i
  change(bt A ((bt A).symm (r i))).val=a i
  rw[Equiv.apply_symm_apply]
noncomputable def er:
  (κ↪α)≃ay α (Fi κ)×Eu κ:=
 (Equiv.ofBijective ea i0).symm
omit [De κ]in
lemma es (a:κ↪α):
  aS a=(er a).1.val:=by
 have h:ea (er a)=a:=er.symm_apply_apply a
 exact(congrArg aS h).symm.trans (d5 _)
lemma ky(w:Eu α)
  (b4:2*(ar w).card≤Fi α)
  (bh:100*Fi κ≤Fi α)
  (eF da:∀X:κ↪α,lj κ (bU w (aS X)).card≃κ)
  {f:(κ→α)→ℝ}(hf:b7 f)(hz:∀x,f x≠0→In x):
  (∑x:κ↪α,((∑X,cQ (eF X) (da X) f x)/
    (Fi (κ↪α):ℝ))^2)≤
    ((4/5:ℝ)^Fi κ)^2*∑x:κ↪α,f x^2:=by
 refine kx w b4 bh er
  (fun X=>(bU w (aS X)).card) ?_ eF da hf hz
 intro X
 rw[es]
omit [Ft α]in
private lemma i1(X:κ↪α){k:ℕ}(hk:k≤Fi κ)
  {D:Fn α}(hD:D⊆aS X)
  (e:Fin (Fi κ-k)≃↥D):
  ∃p:lj κ k≃κ,∀j,X (p (.inl j))=(e j).val:=by
 have ex (j:Fin (Fi κ-k)):∃i,X i=(e j).val:=by
  obtain⟨i,_,he⟩:=mem_image.mp (hD (e j).property)
  exact⟨i,he⟩
 choose a ha using ex
 have ia:In a:=by
  intro i j he
  exact e.injective (Subtype.ext ((ha i).symm.trans ((congrArg X he).trans (ha j))))
 let C:=(univ.image a)ᶜ
 have hc:C.card=k:=by
  unfold C
  rw[card_compl,card_image_of_injective _ ia,card_univ,Fintype.card_fin]
  omega
 let b:Fin k≃↥C:=Fintype.equivOfCardEq (by rw[Fintype.card_fin,Fintype.card_coe,hc])
 let p:lj κ k→κ:=Sum.elim a (fun j=>(b j).val)
 have dA (i:Fin (Fi κ-k)) (j:Fin k):a i≠(b j).val:=by
  intro h
  exact mem_compl.mp (b j).property (mem_image.mpr ⟨i,mem_univ _,h⟩)
 have hp:Function.Bijective p:=by
  apply(Fintype.bijective_iff_injective_and_card p).mpr
  constructor
  ·rintro(i|i) (j|j) h
   ·exact congrArg Sum.inl (ia h)
   ·exact False.elim (dA i j h)
   ·exact False.elim (dA j i h.symm)
   ·exact congrArg Sum.inr (b.injective (Subtype.ext h))
  ·simp only[lj,Fintype.card_sum,Fintype.card_fin]
   omega
 exact⟨Equiv.ofBijective p hp,ha⟩
omit [Ft α]in
lemma i2(w:Eu α)(X:κ↪α):
  ∃eF da:lj κ (bU w (aS X)).card≃κ,
   (∀j,X (eF (.inl j))=w (X (da (.inl j))))∧
   (∀j,w (X (da (.inr j)))∉aS X):=by
 let Z:κ↪α:=X.trans w.toEmbedding
 let D:=aS Z∩aS X
 let k:=(bU w (aS X)).card
 have p8:aS Z=(aS X).image w:=by
  unfold aS
  rw[image_image]
  rfl
 have hc:k+D.card=Fi κ:=by
  unfold k bU D
  rw[←p8,card_sdiff_add_card_inter,aS,card_image_of_injective _ Z.injective,card_univ]
 have hk:k≤Fi κ:=by omega
 let e:Fin (Fi κ-k)≃↥D:=Fintype.equivOfCardEq (by
  rw[Fintype.card_fin,Fintype.card_coe];omega)
 obtain⟨eF,hi⟩:=i1 X hk inter_subset_right e
 obtain⟨da,ho⟩:=i1 Z hk inter_subset_left e
 refine⟨eF,da,fun j=>(hi j).trans (ho j).symm,?_⟩
 intro j hj
 have hm:Z (da (.inr j))∈D:=
  mem_inter.mpr ⟨mem_image_of_mem Z (mem_univ _),hj⟩
 obtain⟨i,he⟩:=e.surjective ⟨_,hm⟩
 have h:Z (da (.inl i))=Z (da (.inr j)):=(ho i).trans (congrArg Subtype.val he)
 exact Sum.inl_ne_inr (da.injective (Z.injective h))
end cx
end
section
open Finset cx al di
namespace bL
def fc{A B:Type*}(p:A→B):Prop:=
 ∀b c,∃e:Eu A,∀a,p a=b↔p (e a)=c
lemma cS{A B:Type*}[Ft A][Ft B]{p:A→B}
  (hp:fc p)(f:B→ℝ):
  (∑a,f (p a))=(Fi A:ℝ)*((∑b,f b)/(Fi B:ℝ)):=by
 classical
 cases isEmpty_or_nonempty A with
 | inl h=>simp
 | inr h=>
  let vo:=p (Classical.arbitrary A)
  let c:=Fi {a//p a=vo}
  have card (b:B):Fi {a//p a=b}=c:=by
   obtain⟨e,he⟩:=hp b vo
   exact Fintype.card_congr (e.subtypeEquiv he)
  have eq (g:B→ℝ):(∑a,g (p a))=(c:ℝ)*∑b,g b:=by
   rw[←Fintype.sum_fiberwise' p g,mul_sum]
   apply sum_congr rfl
   intro b _
   rw[sum_const,card_univ,nsmul_eq_mul,card b]
  have bC:=eq (fun _=>1)
  simp only[sum_const,card_univ,nsmul_eq_mul,mul_one]at bC
  have hb:0<(Fi B:ℝ):=by
   exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty B from⟨vo⟩)
  rw[eq,bC,mul_assoc,←mul_div_assoc,mul_comm (Fi B:ℝ),
    mul_div_cancel_right₀ _ hb.ne']
variable{α κ:Type*}[Ft α][De α][Ft κ][De κ]
def c7(x:κ↪α)(h:Eu α):κ↪α:=x.trans h.toEmbedding
omit [De α] [De κ]in
lemma f3(x:κ↪α):fc (c7 x):=by
 intro X Y
 obtain⟨p,hp⟩:=cR.extend X Y
 let e:Eu (Eu α):=
  { toFun := fun h => h.trans p
    invFun:=fun h=>h.trans p.symm
    left_inv:=by intro h;ext;simp
    right_inv:=by intro h;ext;simp}
 refine⟨e,fun h=> ?_⟩
 constructor
 ·intro he
  apply Fu
  intro i
  change p (c7 x h i)=Y i
  rw[he,hp]
 ·intro he
  apply Fu
  intro i
  apply p.injective
  rw[hp]
  exact congrArg (fun z:κ↪α=>z i) he
abbrev oQ (x X:κ↪α):={h:Eu α//c7 x h=X}
omit [Ft α] [De α] [Ft κ] [De κ]in
lemma de{x X:κ↪α}(h:oQ x X)(i:κ):h.val (x i)=X i:=
 congrArg (fun y:κ↪α=>y i) h.property
def oR(x X:κ↪α)(p:Eu α)(hp:∀i,p (x i)=x i):
  Eu (oQ x X) where
 toFun h:=⟨p.symm.trans h.val,by
  apply Fu
  intro i
  change h.val (p.symm (x i))=X i
  rw[show p.symm (x i)=x i from p.symm_apply_eq.mpr (hp i).symm,de]⟩
 invFun h:=⟨p.trans h.val,by
  apply Fu
  intro i
  change h.val (p (x i))=X i
  rw[hp,de]⟩
 left_inv h:=by apply Subtype.ext;ext;simp
 right_inv h:=by apply Subtype.ext;ext;simp
section x8
variable{ι:Type*}
def vq(x X:κ↪α)(u:ι↪α)(hu:∀i,u i∉aS X)(h:oQ x X):
  ι↪↥(aS x)ᶜ where
 toFun i:=⟨h.val.symm (u i),by
  apply mem_compl.mpr
  intro hm
  obtain⟨j,_,hj⟩:=mem_image.mp hm
  apply hu i
  refine mem_image.mpr ⟨j,mem_univ _,?_⟩
  rw[←de h j,hj,Equiv.apply_symm_apply]⟩
 inj' i j he:=u.injective (h.val.symm.injective (congrArg Subtype.val he))
omit [De κ]in
lemma mF[Ft ι](x X:κ↪α)(u:ι↪α)
  (hu:∀i,u i∉aS X):fc (vq x X u hu):=by
 intro y z
 obtain⟨p,b4,hp⟩:=cR.oI (aS x) y z
 let e:=oR x X p (fun i=>b4 _ (mem_image_of_mem x (mem_univ i)))
 refine⟨e,fun h=> ?_⟩
 have he (i:ι):(vq x X u hu (e h) i).val=p (vq x X u hu h i).val:=rfl
 constructor
 ·intro eq
  apply Fu
  intro i
  apply Subtype.ext
  rw[he,eq,hp]
 ·intro eq
  apply Fu
  intro i
  apply Subtype.ext
  apply p.injective
  rw[←he,eq,hp]
end x8
def ei(w h:Eu α)(x:κ↪α):κ→α:=
 fun i=>h.symm (w (h (x i)))
section oS
variable{ι J:Type*}[Ft ι][De ι][Ft J][De J]
omit [De κ] [De J]in
lemma rG(w:Eu α)(x X:κ↪α)(eF da:J⊕ι≃κ)
  (nV:∀j,X (eF (.inl j))=w (X (da (.inl j))))
  (wG:∀i,w (X (da (.inr i)))∉aS X)
  {f:(κ→α)→ℝ}(hz:∀z,f z≠0→In z):
  (∑h:oQ x X,f (ei w h.val x))=
    (Fi (oQ x X):ℝ)*cQ eF da f x:=by
 let u:ι↪α:=⟨fun i=>w (X (da (.inr i))),fun _ _ h=>
  Sum.inr.inj (da.injective (X.injective (w.injective h)))⟩
 have hu:∀i,u i∉aS X:=wG
 let F (z:ι↪↥(aS x)ᶜ):=
  sN da f (bk eF α x).1 (fun i=>(z i).val)
 rw[hO hz eF da x x.injective]
 refine Eq.trans ?_ (cS (mF x X u hu) F)
 apply sum_congr rfl
 intro h _
 apply congrArg f
 apply(bk da α).injective
 rw[Equiv.apply_symm_apply]
 apply Prod.ext
 ·funext j
  change h.val.symm (w (h.val (x (da (.inl j)))))=x (eF (.inl j))
  rw[de,←nV,←de h (eF (.inl j)),Equiv.symm_apply_apply]
 ·funext i
  change h.val.symm (w (h.val (x (da (.inr i)))))=
   h.val.symm (w (X (da (.inr i))))
  rw[de]
end oS
noncomputable def bw(w:Eu α)(f:(κ→α)→ℝ)(x:κ↪α):ℝ:=
 (∑h:Eu α,f (ei w h x))/(Fi (Eu α):ℝ)
omit [De κ]in
lemma nW(w:Eu α)(x:κ↪α)
  (eF da:∀X:κ↪α,lj κ (bU w (aS X)).card≃κ)
  (um:∀X,(∀j,X (eF X (.inl j))=w (X (da X (.inl j))))∧
    (∀j,w (X (da X (.inr j)))∉aS X))
  {f:(κ→α)→ℝ}(hz:∀z,f z≠0→In z):
  bw w f x=
  (∑X,cQ (eF X) (da X) f x)/(Fi (κ↪α):ℝ):=by
 let G (X:κ↪α):=cQ (eF X) (da X) f x
 have hs:(∑h:Eu α,f (ei w h x))=∑h,G (c7 x h):=by
  rw[←Fintype.sum_fiberwise (c7 x) (fun h=>f (ei w h x)),
    ←Fintype.sum_fiberwise' (c7 x) G]
  apply sum_congr rfl
  intro X _
  rw[sum_const,card_univ,nsmul_eq_mul]
  exact rG w x X (eF X) (da X) (um X).1 (um X).2 hz
 have cw:(Fi (Eu α):ℝ)≠0:=by positivity
 rw[bw,hs,cS (f3 x) G,mul_comm,mul_div_cancel_right₀ _ cw]
lemma i3(w:Eu α)
  (b4:2*(ar w).card≤Fi α)
  (bh:100*Fi κ≤Fi α)
  {f:(κ→α)→ℝ}(hf:b7 f)(hz:∀z,f z≠0→In z):
  (∑x:κ↪α,(bw w f x)^2)≤
    ((4/5:ℝ)^Fi κ)^2*∑x:κ↪α,f x^2:=by
 choose eF da um using(i2 (κ:=κ) w)
 refine le_trans ?_ (ky w b4 bh eF da hf hz)
 apply le_of_eq
 apply sum_congr rfl
 intro x _
 rw[nW w x eF da um hz]
end bL
end
end ag
namespace ag
section
open Finset aj
namespace b3
variable{V:Type*}[Ft V][De V]{m i:ℕ}
lemma fM(hi:i≤ m)(A:ay V i):
  (((univ : Fn V).powersetCard m).filter (fun S => A.val ⊆ S)).card =
    (Fi V-i).choose (m-i):=by
 have hc:((univ:Fn V)\A.val).card=Fi V-i:=by
  rw[card_sdiff_of_subset (subset_univ _),card_univ,A.property]
 rw[←hc,←card_powersetCard]
 refine card_bij' (fun S _=>S\A.val) (fun R _=>R∪A.val) ?_ ?_ ?_ ?_
 ·intro S hS
  obtain⟨h,ha⟩:=mem_filter.mp hS
  refine mem_powersetCard.mpr ⟨?_, ?_⟩
  ·intro x hx
   exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
  ·rw[card_sdiff_of_subset ha,(mem_powersetCard.mp h).2,A.property]
 ·intro R hR
  obtain⟨hr,cp⟩:=mem_powersetCard.mp hR
  have hd:Disjoint R A.val:=
   disjoint_left.mpr fun _ hx=>(mem_sdiff.mp (hr hx)).2
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,subset_union_right⟩
  rw[card_union_of_disjoint hd,cp,A.property,Nat.sub_add_cancel hi]
 ·intro S hS
  exact sdiff_union_of_subset (mem_filter.mp hS).2
 ·intro R hR
  have hr:=(mem_powersetCard.mp hR).1
  ext x
  rw[mem_sdiff,mem_union]
  exact⟨fun h=>h.1.resolve_right h.2,
   fun hx=>⟨Or.inl hx,(mem_sdiff.mp (hr hx)).2⟩⟩
end b3
end
section
open Finset
namespace ai
variable{A G C I J α:Type*}[Ft A]
lemma f4{c p δ:ℝ}(hc:0≤c)(iW:0<δ)(E:A→ℝ)
  (h0:∀x,0≤E x)(hE:c*∑x,E x≤p*δ^2):
  c*(∑x,if δ^2<E x then(1:ℝ)else 0)≤p:=by
 apply le_of_mul_le_mul_right _ (pow_pos iW 2)
 rw[mul_assoc,sum_mul]
 apply le_trans _ hE
 apply AE _ hc
 apply sum_le_sum
 intro x _
 split
 ·rw[one_mul];exact le_of_lt ‹_›
 ·rw[zero_mul];exact h0 x
variable[Ft I][De I][Ft α][De α][Ft G][Ft C]
lemma kz(W:cb G A (I→α))(D:dd W C)
  (X:A→J→α)(w:G→Eu α)
  (nX:∀g x j,X (W.p g x) j=w g (X x j))
  (hs:∀g z,W.s g z=a3 I (w g) z)
  (Z:A→(I→α)→(I→α)→ℝ)
  (c p δ q5 r R:ℝ)(hc:0≤c)(ks:(∑_x:A,c)=1)
  (iW:0<δ)(hr:0≤r)(hR:0≤R)(cY:q5+δ≤r^2)
  (hE:c*∑x,dk (D.b9 (fun g=>a3 I (w g)) x-Z x)≤p*δ^2)
  (hZ:∀x (v:(I→α)→ℝ),aD X x v→d4 (Z x) v≤q5*sq v)
  (q:ℕ){f:A→(I→α)→ℝ}(hf:cb.aY (aD X) f)
  (eR:∀x z, |f x z| ≤1)(uj:∀x,sq (f x)≤R^2)
  (μ:A→(I→α)→ℝ)(oT:∀x z,0≤μ x z)(ek:(∑x,∑z,μ x z)=1):
  (∑x,∑z,μ x z* |(W.bg^[q] f) x z|)≤
    (∑x, |(∑z,μ x z)-c|)/2+(q:ℝ)*p+r^q*R:=by
 let s:=fun g=>a3 I (w g)
 let E:=fun x=>dk (D.b9 s x-Z x)
 let db:=fun x=>δ^2<E x
 let _:DecidablePred db:=fun x=>inferInstanceAs (Decidable (δ^2<E x))
 have h0 (x:A):0≤E x:=sum_nonneg fun _ _=>sum_nonneg fun _ _=>sq_nonneg _
 have a7 (x:A) (hx:¬db x) (v:(I→α)→ℝ) (hv:aD X x v):
   ∑t,D.wt x t*sq (D.c6 s x v t)≤r^2*sq v:=by
  change D.aJ s x v≤_
  rw[D.dm]
  have hb:=ig (D.b9 s x-Z x) v δ iW.le (le_of_not_gt hx)
  rw[ld]at hb
  have h:=AC cY
   (show 0≤ sq v from sum_nonneg fun _ _=>sq_nonneg _)
  linarith only[hb,h,hZ x v hv]
 have s5:=W.kr db (aD X) (gY X)
  (eT W X w nX hs) D.wt D.Y (D.c6 s) D.eh D.nO
  (D.a8 s hs) r R hr hR a7 q hf eR uj μ oT ek c hc ks
 apply s5.trans
 exact add_le_add (add_le_add le_rfl (AE
  (f4 hc iW E h0 hE) (AP q))) le_rfl
end ai
end
section
open Finset bL al di
namespace kP
variable{α κ Ω:Type*}[Ft α][De α][Ft κ][De κ][Ft Ω]
lemma bound(w:Ω→Eu α)(b:Ω→ℝ)(hb:∀j,0≤b j)
  (ht:∑j,b j≤1)
  (b4:∀j,b j≠0→2*(ar (w j)).card≤Fi α)
  (bh:100*Fi κ≤Fi α)
  {f:(κ→α)→ℝ}(hf:b7 f)(hz:∀z,f z≠0→In z):
  (∑j,b j*(∑z:κ↪α,f z*bw (w j) f z))≤
    (4/5:ℝ)^Fi κ*∑z:κ↪α,f z^2:=by
 let E:=∑z:κ↪α,f z^2
 let a:=(4/5:ℝ)^Fi κ
 have hE:0≤E:=sum_nonneg fun _ _=>sq_nonneg _
 have ha:0≤a:=by unfold a;positivity
 have lk:=mul_nonneg ha hE
 calc
  _≤∑j,b j*(a*E):=by
   apply sum_le_sum
   intro j _
   by_cases hj:b j=0
   ·simp[hj]
   apply AE _ (hb j)
   have hs:(∑z:κ↪α,f z*bw (w j) f z)^2≤(a*E)^2:=by
    calc
     _≤E*∑z:κ↪α,(bw (w j) f z)^2:=
      sum_mul_sq_le_sq_mul_sq univ (fun z:κ↪α=>f z) (bw (w j) f)
     _≤E*(a^2*E):=
      AE (i3 (w j) (b4 j hj) bh hf hz) hE
     _=_:=by ring
   exact(le_abs_self _).trans ((sq_le_sq.mp hs).trans_eq (abs_of_nonneg lk))
  _=(∑j,b j)*(a*E):=(sum_mul _ _ _).symm
  _≤1*(a*E):=AC ht lk
  _=_:=one_mul _
end kP
end
section
namespace ao
open Finset
noncomputable section
variable{V:Type*}[Ft V][De V]{i s:ℕ}
def ak(x:Fin i↪V):Fn V:=(univ.image x)ᶜ
def cj(x:Fin i↪V)(f:(Fin s→V)→ℝ)
  (z:Fin s→↥(ak x)):ℝ:=f (fun a=>(z a).val)
lemma card(x:Fin i↪V):Fi ↥(ak x)=Fi V-i:=by
 rw[Fintype.card_coe,ak,card_compl,card_image_of_injective _ x.injective,
  card_univ,Fintype.card_fin]
lemma bd{x:Fin i↪V}{a:V}:
  a∈ak x↔∀j,a≠x j:=by
 simp[ak,eq_comm]
variable{x:Fin i↪V}{f:(Fin s→V)→ℝ}
omit [De V]in
private lemma f5
  (hf:ai.aD (fun x:Fin i↪V=>(x:Fin i→V)) x f)
  {z:Fin s→V}(hz:f z≠0):ai.en x z:=by
 by_contra h
 exact hz (hf.1 _ h)
lemma support
  (hf:ai.aD (fun x:Fin i↪V=>(x:Fin i→V)) x f):
  ∀z,cj x f z≠0→In z:=by
 intro z hz a b k3
 have h:=f5 hf (z:=fun t=>(z t).val) hz
 exact h.1 (congrArg Subtype.val k3)
lemma aD
  (hf:ai.aD (fun x:Fin i↪V=>(x:Fin i→V)) x f):
  di.b7 (cj x f):=by
 intro j z
 let u:Fin s→V:=fun t=>(z t).val
 calc
  _=∑a∈ak x,f (Function.update u j a):=by
   refine sum_bij' (fun a _=>a.val) (fun a ha=>⟨a,ha⟩)
    (fun a _=>a.property) (fun _ _=>mem_univ _) (fun _ _=>rfl)
    (fun _ _=>rfl) ?_
   intro a _
   unfold cj
   apply congrArg f
   funext t
   by_cases h:t=j<;>simp[h,u]
  _=∑a,f (Function.update u j a):=by
   apply sum_subset (subset_univ _)
   intro a _ ha
   by_contra dA
   apply ha
   apply bd.mpr
   intro k
   simpa only[Function.update_self]using(f5 hf dA).2 j k
  _=0:=hf.2 u j
lemma s6
  (hf:ai.aD (fun x:Fin i↪V=>(x:Fin i→V)) x f):
  (∑z:Fin s↪↥(ak x),cj x f z^2)=ai.sq f:=by
 classical
 let bR (z:Fin s↪↥(ak x)):Fin s→V:=fun k=>(z k).val
 let S:=univ.image bR
 have hS:(∑z∈S,f z^2)=∑z:Fin s↪↥(ak x),cj x f z^2:=by
  unfold S
  rw[sum_image]
  ·rfl
  ·intro a _ b _ h
   exact Fu fun k=>Subtype.ext (congrFun h k)
 rw[←hS,ai.sq]
 apply sum_subset (subset_univ _)
 intro z _ hz
 have h0:f z=0:=by
  by_contra dA
  have hv:=f5 hf dA
  let v:Fin s↪↥(ak x):=
   ⟨fun k=>⟨z k,bd.mpr (hv.2 k)⟩,
     fun _ _ h=>hv.1 (congrArg Subtype.val h)⟩
  exact hz (mem_image.mpr ⟨v,mem_univ _,rfl⟩)
 rw[h0,zero_pow (by decide:2≠0)]
end
end ao
end
section
open Finset aj bb
namespace b3
noncomputable section
variable{V:Type*}[Ft V][De V]{m i s:ℕ}
def ft(V:Type*)[Ft V][De V](m i s:ℕ)(b:ℝ):
  aT (aM V m s)→ₗ[ℝ] aT (aM V i s) where
 toFun f:=WithLp.toLp 2 (fun e=>
  (b/(Fi V-i).choose (m-i))*
    ∑P:ay V m,if e.1.val⊆P.val then f (P,e.2)else 0)
 map_add' x y:=by
  ext e
  simp only[PiLp.add_apply,←mul_add,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro P _
  split<;>simp
 map_smul' r x:=by
  ext e
  simp only[RingHom.id_apply,PiLp.smul_apply,smul_eq_mul]
  rw[mul_left_comm r]
  congr 1
  rw[mul_sum]
  apply sum_congr rfl
  intro P _
  split<;>simp
lemma oU{G:Type*}[Ft G](w:G→ℝ)(a:G→Eu V)
  (b:ℝ)(x:aT (aM V m s)):
  bm w (fun g=>aZ i s (a g)) (ft V m i s b x)=
   ft V m i s b (bm w (fun g=>aZ m s (a g)) x):=
 fZ w a _ (b/(Fi V-i).choose (m-i)) (fun _ _=>rfl) x
lemma gy(hi:i≤ m)(b:ℝ)(x:aT (aM V m s))(e:aM V i s):
  ft V m i s b x e=b*br.bj univ m (bq x e.2) e.1.val:=by
 change(b/(Fi V-i).choose (m-i))*
  (∑P:ay V m,if e.1.val⊆P.val then x (P,e.2)else 0)=_
 unfold br.bj
 dsimp only
 rw[fM hi e.1,sum_filter,div_mul_eq_mul_div,←mul_div_assoc]
 congr 2
 symm
 apply sum_bij (fun S hS=>(⟨S,(mem_powersetCard.mp hS).2⟩:ay V m))
 ·exact fun _ _=>mem_univ _
 ·exact fun _ _ _ _ h=>congrArg Subtype.val h
 ·exact fun P _=>⟨P.val,mem_powersetCard.mpr ⟨subset_univ _,P.property⟩,rfl⟩
 ·intro S hS
  rw[bq,dif_pos (mem_powersetCard.mp hS).2]
lemma oV(hi:i≤ m)(x:aT (aM V m s))(e:aM V i s):
  ft V m i s 1 x e=br.bj univ m (bq x e.2) e.1.val:=by
 rw[gy hi,one_mul]
lemma s7(hi:i≤ m)(b:ℝ)(f:aT (aM V m s)):
  ft V m i s b f=b•ft V m i s 1 f:=by
 ext e
 rw[gy hi,PiLp.smul_apply,oV hi]
 rfl
lemma nY{D:ℕ}(hi:i≤ m)(hm:m≤Fi V)
  (hs:2*s≤D)(hn:D≤Fi V)
  (w:Eu V→ℝ)(hw:∀g,0≤w g)(bV:∑g,w g=1)
  (b0:∀g,w g⁻¹=w g){ξ:ℝ}(gv:0≤ξ)
  (bS:∀u:aT (aa V D),(∑x,u x)=0→
    ‖bm w (ab D) u‖ ≤ξ* ‖u‖)
  (f:aT (aM V m s)):
  ‖bm (aE w) (aZ i s) (ft V m i s (lf V m i) f)‖ ≤
    max ξ (beta m i (D-2*s))* ‖f‖ :=by
 let t:=min m (D-2*s)
 have ht:t≤ m:=min_le_left _ _
 have hd:t+2*s≤D:=by unfold t;omega
 let B:=ft V m i s (lf V m i)
 let L:=ft V m t s 1
 have h1:=k7 hi hm B (gy hi _)
 have h2:=k8 hi hm ht B L (gy hi _) (oV ht)
 rw[←s4 m i (D-2*s)]
 exact fb hd hn w hw bV b0 B L
  (oU (aE w) id _) (oU (aE w) id _)
  gv bS h1 h2 f
def d6{j:ℕ}(f:aT (aM V j s)):ℝ:= ‖f‖^2/bC V j
lemma jJ{D:ℕ}(hi:i≤ m)(hm:m≤Fi V)
  (hs:2*s≤D)(hn:D≤Fi V)
  (w:Eu V→ℝ)(hw:∀g,0≤w g)(bV:∑g,w g=1)
  (b0:∀g,w g⁻¹=w g){ξ:ℝ}(gv:0≤ξ)
  (bS:∀u:aT (aa V D),(∑x,u x)=0→
    ‖bm w (ab D) u‖ ≤ξ* ‖u‖)
  (f:aT (aM V m s)):
  d6 (bm (aE w) (aZ i s) (ft V m i s 1 f)) ≤
      (max ξ (beta m i (D-2*s)))^2*d6 f:=by
 have h:=pow_le_pow_left₀ (norm_nonneg _) (nY hi hm hs hn w hw bV b0 gv bS f) 2
 rw[s7 hi,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
  oO,mul_pow,div_mul_eq_mul_div,mul_div_assoc]at h
 unfold d6
 rw[←mul_div_assoc,le_div_iff₀ (gx hm),mul_comm _ (bC V m)]
 exact h
end
end b3
end
section
open Finset aj bb b3 ai
namespace aC
noncomputable section
variable{V:Type*}[Ft V][De V]{i s m D:ℕ}
def ll(V:Type*)[Ft V](i:ℕ):
  cx.ay V (Fi (Fin i))≃ay V i where
 toFun S:=⟨S.val,(cx.ik S).trans (Fintype.card_fin i)⟩
 invFun S:=⟨S.val,mem_powersetCard.mpr ⟨subset_univ _,
  S.property.trans (Fintype.card_fin i).symm⟩⟩
 left_inv _:=rfl
 right_inv _:=rfl
def x9(V:Type*)[Ft V][De V](i:ℕ):
  aa V i≃ay V i×Eu (Fin i):=
 cx.er.trans ((ll V i).prodCongr (Equiv.refl _))
def a4(x:aa V i):ay V i:=(x9 V i x).1
lemma jK(x:aa V i):(a4 x).val=univ.image x:=
 (cx.es x).symm
omit [De V]in
lemma il:(Fi (ay V i):ℝ)=bC V i:=by
 rw[←Fintype.card_congr (ll V i)]
 simp[cx.ay,bC]
lemma p9(c:ℝ)(ks:(∑_x:aa V i,c)=1)
  (f:ay V i→ℝ):
  c*∑x:aa V i,f (a4 x)=(∑S,f S)/bC V i:=by
 have hc:(Fi (Eu (Fin i)):ℝ)*c*bC V i=1:=by
  rw[sum_const,card_univ,nsmul_eq_mul,Fintype.card_congr (x9 V i),
   Fintype.card_prod,Nat.cast_mul,il]at ks
  exact Eq.trans (by ring) ks
 have hn:bC V i≠0:=by intro he;rw[he,mul_zero]at hc;exact zero_ne_one hc
 unfold a4
 rw[Equiv.sum_comp (x9 V i) (fun p=>f p.1),Fintype.sum_prod_type_right]
 simp only[sum_const,card_univ,nsmul_eq_mul]
 apply(eq_div_iff hn).mpr
 calc
  _=((Fi (Eu (Fin i)):ℝ)*c*bC V i)*∑S,f S:=by ring
  _=_:=by rw[hc,one_mul]
def block(E:aT (aM V i s))(S:ay V i)(z t:Fin s→V):ℝ:=
 if hz:In z then
  if ht:In t then E (S,⟨z,hz⟩,⟨t,ht⟩)else 0
 else 0
lemma nZ(f:(Fin s→V)→ℝ)(g:aa V s→ℝ)
  (hi:∀z:aa V s,f z=g z)
  (hz:∀z,¬In z→f z=0):
  (∑z,f z)=∑z,g z:=by
 let u:=fun z:aa V s=>(z:Fin s→V)
 have he:(∑z∈univ.image u,f z)=∑z,g z:=by
  rw[sum_image]
  ·exact sum_congr rfl fun z _=>hi z
  ·exact fun _ _ _ _ h=>Fu (congrFun h)
 rw[←he]
 symm
 apply sum_subset (subset_univ _)
 intro z _ hn
 exact hz z (fun h=>hn (mem_image.mpr ⟨⟨z,h⟩,mem_univ _,rfl⟩))
lemma qa(E:aT (aM V i s)):
  (∑S,dk (block E S))= ‖E‖^2:=by
 rw[←real_inner_self_eq_norm_sq,PiLp.inner_apply,Fintype.sum_prod_type]
 apply sum_congr rfl
 intro S _
 rw[Fintype.sum_prod_type]
 unfold dk
 apply nZ
 ·intro z
  apply nZ
  ·intro t
   simp[block,z.injective,t.injective,pow_two]
  ·intro t ht
   simp[block,ht]
 ·intro z hz
  simp[block,hz]
lemma ip(E:aT (aM V i s))(c:ℝ)
  (ks:(∑_x:aa V i,c)=1):
  c*∑x:aa V i,dk (block E (a4 x))=d6 E:=by
 rw[p9 c ks (fun S=>dk (block E S)),qa]
 rfl
def a2(i:ℕ)(σ:Eu V→ℝ)(M:aT (aM V m s)):=
 bm σ (aZ i s) (ft V m i s 1 M)
lemma et(σ:Eu V→ℝ)(M:aT (aM V m s))(e:aM V i s):
  a2 i (aE σ) M e=
   a2 i σ M e-a2 i (ah _) M e:=by
 simp only[a2,bZ,aE,sub_mul,sum_sub_distrib]
def aA(x:aa V i):Fin i→V:=x
lemma iq(x:aa V i)(v:(Fin s→V)→ℝ)(hv:aD aA x v)
  (M N:(Fin s→V)→(Fin s→V)→ℝ)
  (h:∀z t:aa V s,M z t=N z t):d4 M v=d4 N v:=by
 unfold d4
 apply sum_congr rfl
 intro z _
 apply sum_congr rfl
 intro t _
 by_cases hz:In z
 ·by_cases ht:In t
  ·rw[show M z t=N z t from h ⟨z,hz⟩ ⟨t,ht⟩]
  ·simp[hv.1 t (fun h=>ht h.1)]
 ·simp[hv.1 z (fun h=>hz h.1)]
variable{G C:Type*}[Ft G][Ft C]
lemma n0(hi:i≤ m)(hm:m≤Fi V)(hs:2*s≤D)
  (hn:D≤Fi V)(σ:Eu V→ℝ)(dD:∀g,0≤σ g)
  (bV:∑g,σ g=1)(b0:∀g,σ g⁻¹=σ g){ξ:ℝ}(gv:0≤ξ)
  (bS:∀u:aT (aa V D),(∑x,u x)=0→
    ‖bm σ (ab D) u‖ ≤ξ* ‖u‖)
  (M:aT (aM V m s))
  (W:cb G (aa V i) (Fin s→V))(J:dd W C)(w:G→Eu V)
  (ln:∀g x j,W.p g x j=w g (x j))
  (mG:∀g z,W.s g z=a3 (Fin s) (w g) z)
  (oW:∀x (z t:aa V s),J.b9 (fun g=>a3 (Fin s) (w g)) x z t=
    a2 i σ M (a4 x,z,t))
  (c p δ q5 r R:ℝ)(hc:0≤c)(ks:(∑_x:aa V i,c)=1)
  (iW:0<δ)(hr:0≤r)(hR:0≤R)(cY:q5+δ≤r^2)
  (eu:(max ξ (beta m i (D-2*s)))^2*d6 M≤p*δ^2)
  (hZ:∀x:aa V i,∀v:(Fin s→V)→ℝ,aD aA x v→
    d4 (block (a2 i (ah _) M) (a4 x)) v≤q5*ai.sq v)
  (q:ℕ){f:aa V i→(Fin s→V)→ℝ}(hf:cb.aY (aD aA) f)
  (eR:∀x z, |f x z| ≤1)(uj:∀x,ai.sq (f x)≤R^2)
  (μ:aa V i→(Fin s→V)→ℝ)(oT:∀x z,0≤μ x z)(ek:(∑x,∑z,μ x z)=1):
  (∑x,∑z,μ x z* |(W.bg^[q] f) x z|)≤
    (∑x, |(∑z,μ x z)-c|)/2+(q:ℝ)*p+r^q*R:=by
 let gP:=J.b9 (fun g=>a3 (Fin s) (w g))
 let E:=a2 i (aE σ) M
 let Z:=fun x:aa V i=>gP x-block E (a4 x)
 refine kz W J aA w ln mG Z c p δ q5 r R hc ks iW hr hR cY
  ?_ ?_ q hf eR uj μ oT ek
 ·change c*∑x,dk (gP x-(gP x-block E (a4 x)))≤_
  simp only[sub_sub_cancel]
  rw[ip E c ks]
  exact(jJ hi hm hs hn σ dD bV b0 gv bS M).trans eu
 ·intro x v hv
  apply le_trans _ (hZ x v hv)
  apply le_of_eq
  apply iq x v hv
  intro z t
  simp only[Z,gP,Pi.sub_apply,oW,block,z.injective,t.injective,↓reduceDIte,
   E,et]
  exact sub_sub_cancel (a2 i σ M (a4 x,z,t)) (a2 i (ah _) M (a4 x,z,t))
end
end aC
end
section
open Finset aj bb b3 ai aC
open al bL
namespace bX
noncomputable section
variable{V:Type*}[Ft V][De V]{i s m D:ℕ}
variable{G C Ω:Type*}[Ft G][Ft C][Ft Ω]
structure gz(Ω:Type*)[Ft Ω](Z:aT (aM V i s))(a:ℝ)where
 dq:aa V i→ℝ
 cC:∀x,dq x≤a
 f6:∀x:aa V i,Ω→Eu ↥(ao.ak x)
 aG:aa V i→Ω→ℝ
 aK:∀x j,0≤aG x j
 bH:∀x,∑j,aG x j≤1
 vr:∀x j,aG x j≠0→2*(ar (f6 x j)).card≤Fi V-i
 gA:∀x:aa V i,∀v:(Fin s→V)→ℝ,aD aA x v→
  d4 (block Z (a4 x)) v = dq x * ai.sq v +
   ∑j,aG x j*∑z:Fin s↪↥(ao.ak x),
      ao.cj x v z*bw (f6 x j) (ao.cj x v) z
lemma kA{a:ℝ}{Z:aT (aM V i s)}
  (Q:gz Ω Z a)(bh:100*s≤Fi V-i)
  (x:aa V i)(v:(Fin s→V)→ℝ)(hv:aD aA x v):
  d4 (block Z (a4 x)) v≤(a+(4/5:ℝ)^s)*ai.sq v:=by
 have hb:=kP.bound (Q.f6 x) (Q.aG x) (Q.aK x) (Q.bH x)
  (fun j hj=>by rw[ao.card];exact Q.vr x j hj)
  (by rw[Fintype.card_fin,ao.card];exact bh)
  (ao.aD hv) (ao.support hv)
 rw[Fintype.card_fin,ao.s6 hv]at hb
 rw[Q.gA x v hv,add_mul]
 exact add_le_add (AC (Q.cC x)
  (sum_nonneg fun _ _=>sq_nonneg _)) hb
omit [De V]in
lemma ir{f:(Fin s→V)→ℝ}(hf:∀z, |f z| ≤1):
  ai.sq f≤(Fi V:ℝ)^s:=by
 calc
  _≤∑_z:Fin s→V,(1:ℝ):=by
   apply sum_le_sum
   intro z _
   simpa only[sq_abs,one_pow]using pow_le_pow_left₀ (abs_nonneg _) (hf z) 2
  _=_:=by simp
omit [De V]in
lemma mH(M:aT (aM V m s))
  (hm:m≤Fi V)
  (cw:∀S z t,0≤M (S,z,t))(jL:∀S z,∑t,M (S,z,t)=1):
  d6 M≤(Fi V:ℝ)^s:=by
 have hb (S:ay V m) (z:aa V s):∑t,(M (S,z,t))^2≤1:=by
  rw[←jL S z]
  apply sum_le_sum
  intro t ht
  rw[pow_two]
  apply mul_le_of_le_one_right (cw S z t)
  exact(single_le_sum (f:=fun a=>M (S,z,a)) (fun a _=>cw S z a) ht).trans_eq
   (jL S z)
 have ew:(Fi (aa V s):ℝ)≤(Fi V:ℝ)^s:=by
  have le:=Fintype.card_le_of_injective (fun z:aa V s=>(z:Fin s→V))
   (fun _ _ h=>Fu (congrFun h))
  rw[Fintype.card_fun,Fintype.card_fin]at le
  exact_mod_cast le
 unfold d6
 rw[div_le_iff₀ (gx hm),←real_inner_self_eq_norm_sq,
  PiLp.inner_apply,Fintype.sum_prod_type]
 calc
  _≤∑_S:ay V m,∑_z:aa V s,(1:ℝ):=by
   apply sum_le_sum
   intro S _
   rw[Fintype.sum_prod_type]
   apply sum_le_sum
   intro z _
   simpa only[Real.inner_apply,pow_two]using hb S z
  _=(Fi (aa V s):ℝ)*bC V m:=by
   rw[sum_const,sum_const,card_univ,card_univ,nsmul_eq_mul,nsmul_eq_mul,
    mul_one,il,mul_comm]
  _≤_:=AC ew (dn _ _)
lemma fe(hi:i≤ m)(hm:m≤Fi V)(hs:2*s≤D)
  (hn:D≤Fi V)(σ:Eu V→ℝ)(dD:∀g,0≤σ g)
  (bV:∑g,σ g=1)(b0:∀g,σ g⁻¹=σ g){ξ:ℝ}(gv:0≤ξ)
  (bS:∀u:aT (aa V D),(∑x,u x)=0→
    ‖bm σ (ab D) u‖ ≤ξ* ‖u‖)
  (M:aT (aM V m s))
  (W:cb G (aa V i) (Fin s→V))(J:dd W C)(w:G→Eu V)
  (ln:∀g x j,W.p g x j=w g (x j))
  (mG:∀g z,W.s g z=a3 (Fin s) (w g) z)
  (oW:∀x (z t:aa V s),J.b9 (fun g=>a3 (Fin s) (w g)) x z t=
    a2 i σ M (a4 x,z,t))
  (c p δ a r:ℝ)(hc:0≤c)(ks:(∑_x:aa V i,c)=1)
  (iW:0<δ)(hr:0≤r)(cY:a+(4/5:ℝ)^s+δ≤r^2)
  (eu:(max ξ (beta m i (D-2*s)))^2*(Fi V:ℝ)^s≤p*δ^2)
  (cw:∀S z t,0≤M (S,z,t))(jL:∀S z,∑t,M (S,z,t)=1)
  (Q:gz Ω (a2 i (ah _) M) a)
  (bh:100*s≤Fi V-i)
  (q:ℕ){f:aa V i→(Fin s→V)→ℝ}(hf:cb.aY (aD aA) f)
  (eR:∀x z, |f x z| ≤1)
  (μ:aa V i→(Fin s→V)→ℝ)(oT:∀x z,0≤μ x z)(ek:(∑x,∑z,μ x z)=1):
  (∑x,∑z,μ x z* |(W.bg^[q] f) x z|)≤
    (∑x, |(∑z,μ x z)-c|)/2+(q:ℝ)*p+r^q*Real.sqrt ((Fi V:ℝ)^s):=by
 apply n0 hi hm hs hn σ dD bV b0 gv bS M W J w ln mG oW
  c p δ (a+(4/5:ℝ)^s) r _ hc ks iW hr (Real.sqrt_nonneg _) cY
  _ (kA Q bh) q hf eR _ μ oT ek
 ·exact(AE (mH M hm cw jL) (sq_nonneg _)).trans eu
 ·intro x
  rw[Real.sq_sqrt (by positivity)]
  exact ir (eR x)
end
end bX
end
section
open Finset
namespace fw
variable{ι α:Type*}[De ι]
noncomputable def dJ(T:Fn ι)(F:Fn ι→ℝ):ℝ:=
 ∑R∈T.powerset,(-1:ℝ)^(T.card-R.card)*F R
lemma f7{i:ι}{T:Fn ι}(hi:i∉T)(F:Fn ι→ℝ):
  dJ (insert i T) F=dJ T (fun R=>F (insert i R))-dJ T F:=by
 unfold dJ
 rw[sum_powerset_insert hi,card_insert_of_notMem hi,sub_eq_add_neg,add_comm,
   ←sum_neg_distrib]
 congr 1
 ·apply sum_congr rfl
  intro R hR
  have zY:i∉R:=notMem_mono (mem_powerset.mp hR) hi
  rw[card_insert_of_notMem zY,Nat.add_sub_add_right]
 ·apply sum_congr rfl
  intro R hR
  have hRT:=card_le_card (mem_powerset.mp hR)
  rw[show T.card+1-R.card=T.card-R.card+1 by omega,pow_succ,
    mul_neg_one,neg_mul]
lemma s8(A:Fn ι)(F:Fn ι→ℝ):
  ∑T∈A.powerset,dJ T F=F A:=by
 induction A using Finset.induction_on generalizing F with
 | empty=>simp[dJ]
 | @insert i A hi ih=>
  rw[sum_powerset_insert hi]
  have h:(∑T∈A.powerset,dJ (insert i T) F)=
    ∑T∈A.powerset,(dJ T (fun R=>F (insert i R))-dJ T F):=by
   apply sum_congr rfl
   intro T hT
   exact f7 (notMem_mono (mem_powerset.mp hT) hi) F
  rw[h,sum_sub_distrib,ih,ih,add_sub_cancel]
def iu(x y:ι→α)(R:Fn ι):ι→α:=
 fun i=>if i∈R then x i else y i
lemma rH(A:Fn ι)(f:(ι→α)→ℝ)(x y:ι→α):
  ∑T∈A.powerset,dJ T (fun R=>f (iu x y R))=f (iu x y A):=
 s8 A _
lemma qb[Ft ι](A:Fn ι)(f:(ι→α)→ℝ)(x y:ι→α):
  (∑T∈(univ:Fn ι).powerset,
    if T⊆A then dJ T (fun R=>f (iu x y R))else 0)=
  f (iu x y A):=by
 have eq:(univ:Fn ι).powerset.filter (fun T=>T⊆A)=A.powerset:=by
  ext T
  simp
 rw[←sum_filter,eq,rH]
omit [De ι]in
private lemma lq{T:Fn ι}{F G:Fn ι→ℝ}
  (h:∀R⊆T,F R=G R):dJ T F=dJ T G:=by
 apply sum_congr rfl
 intro R hR
 rw[h R (mem_powerset.mp hR)]
lemma rI{T:Fn ι}{i:ι}(hi:i∈T)
  (f:(ι→α)→ℝ)(x y:ι→α):
  dJ T (fun R=>f (iu (Function.update x i (y i)) (Function.update y i (x i)) R))=
   -dJ T (fun R=>f (iu x y R)):=by
 let F:=fun R=>f (iu x y R)
 let G:=fun R=>f (iu (Function.update x i (y i)) (Function.update y i (x i)) R)
 have left:dJ (T.erase i) (fun R=>G (insert i R))=dJ (T.erase i) F:=by
  apply lq
  intro R hR
  have h:i∉R:=notMem_mono hR (notMem_erase i T)
  apply congrArg f
  funext j
  by_cases hj:j=i
  ·subst j;simp[iu,h]
  ·simp[iu,hj]
 have right:dJ (T.erase i) G=dJ (T.erase i) (fun R=>F (insert i R)):=by
  apply lq
  intro R hR
  have h:i∉R:=notMem_mono hR (notMem_erase i T)
  apply congrArg f
  funext j
  by_cases hj:j=i
  ·subst j;simp[iu,h]
  ·simp[iu,hj]
 change dJ T G=-dJ T F
 rw[←insert_erase hi,f7 (notMem_erase i T),f7 (notMem_erase i T),
  left,right,neg_sub]
def dK(i:ι)(p:α×(ι→α)):α×(ι→α):=
 (p.2 i,Function.update p.2 i p.1)
lemma kB(i:ι)(p:α×(ι→α)):dK i (dK i p)=p:=by
 simp[dK,Function.update_idem]
def gB(T:Fn ι)(i:ι)(x:ι→α)(p:α×(ι→α)):Prop:=
 In p.2∧
 (∀j∈T,j≠i→p.1≠x j)∧
 (∀j∈T,∀k,Function.update x i p.1 j≠p.2 k)
lemma i4{T:Fn ι}{i:ι}(hi:i∈T)
  {x:ι→α}{p:α×(ι→α)}(hp:gB T i x p):
  gB T i x (dK i p):=by
 obtain⟨hY,hx,hd⟩:=hp
 have ha (k:ι):p.1≠p.2 k:=by simpa using hd i hi k
 have hb (j:ι) (hj:j∈T) (rJ:j≠i) (k:ι):x j≠p.2 k:=by
  simpa[rJ]using hd j hj k
 unfold gB dK
 dsimp only
 refine⟨?_, ?_, ?_⟩
 ·intro j k he
  by_cases rJ:j=i
  ·subst j
   by_cases uo:k=i
   ·exact uo.symm
   ·exact False.elim (ha k (by simpa[uo]using he))
  ·by_cases uo:k=i
   ·subst k
    exact False.elim (ha j (by simpa[rJ]using he.symm))
   ·exact hY (by simpa[rJ,uo]using he)
 ·intro j hj rJ
  exact(hb j hj rJ i).symm
 ·intro j hj k
  by_cases rJ:j=i
  ·subst j
   by_cases uo:k=i
   ·subst k;simpa using(ha i).symm
   ·simpa[uo]using(show p.2 i≠p.2 k from fun he=>uo (hY he.symm))
  ·by_cases uo:k=i
   ·subst k;simpa[rJ]using(hx j hj rJ).symm
   ·simpa[rJ,uo]using hb j hj rJ k
variable[Ft ι][Ft α]
noncomputable def q6(T:Fn ι)(i:ι)(x:ι→α):
  Fn (α×(ι→α)):=by
 classical
 exact univ.filter (gB T i x)
lemma mI{T:Fn ι}{i:ι}(hi:i∈T)
  (f:(ι→α)→ℝ)(x:ι→α):
  ∑p∈q6 T i x,dJ T (fun R=>f (iu (Function.update x i p.1) p.2 R))=0:=by
 classical
 have sM (p:α×(ι→α)):p∈q6 T i x↔gB T i x p:=by
  simp[q6]
 refine sum_involution (fun p _=>dK i p) ?_ ?_ ?_ ?_
 ·intro p _
  have h:=rI hi f (Function.update x i p.1) p.2
  simp only[Function.update_self,Function.update_idem]at h
  simp only[dK,h,add_neg_cancel]
 ·intro p hp _ he
  have h:=(sM p |>.mp hp).2.2 i hi i
  rw[Function.update_self]at h
  exact h (congrArg Prod.fst he).symm
 ·intro p hp
  exact(sM _).mpr (i4 hi ((sM _).mp hp))
 ·intro p _
  exact kB i p
end fw
end
section
namespace aV
open aj Finset
variable{V A L:Type*}[Ft V][De V][Ft A][Ft L]{m s:ℕ}
noncomputable def bq(s:ℕ)(a:A→Eu V)
  (u:ay V m→L→A→ℝ):aT (aM V m s):=
 WithLp.toLp 2 (fun e=>∑l,∑b,∑c,
  if ab s (a b) e.2.1=ab s (a c) e.2.2 then
   u e.1 l b*u e.1 l c/(∑k,u e.1 l k)else 0)
omit [Ft V]in
lemma cH(s:ℕ)(a:A→Eu V)
  (u:ay V m→L→A→ℝ)(Q:ay V m)(z t:aa V s):
  bq s a u (Q,z,t)=∑l,∑b,∑c,
   if ab s (a b) z=ab s (a c) t then
    u Q l b*u Q l c/(∑k,u Q l k)else 0:=rfl
omit [Ft V]in
lemma aK(s:ℕ)(a:A→Eu V)(u:ay V m→L→A→ℝ)
  (hu:∀Q l b,0≤u Q l b)(Q:ay V m)(z t:aa V s):
  0≤bq s a u (Q,z,t):=by
 rw[cH]
 refine sum_nonneg fun l _=>sum_nonneg fun b _=>sum_nonneg fun c _=> ?_
 split
 ·exact div_nonneg (mul_nonneg (hu _ _ _) (hu _ _ _))
   (sum_nonneg fun _ _=>hu _ _ _)
 ·exact le_rfl
lemma iv(v:A→ℝ):
  (∑b,∑c,v b*v c/(∑k,v k))=∑k,v k:=by
 simp only[←sum_div,←mul_sum,←sum_mul]
 by_cases h:(∑k,v k)=0
 ·simp[h]
 ·exact mul_div_cancel_right₀ _ h
lemma sN(s:ℕ)(a:A→Eu V)(u:ay V m→L→A→ℝ)
  (hu:∀Q l b,0≤u Q l b)(h1:∀Q,∑l,∑b,u Q l b=1)
  (Q:ay V m)(z:aa V s):
  ∑t,bq s a u (Q,z,t)=1:=by
 have _:=hu
 simp only[cH]
 rw[sum_comm,←h1 Q]
 apply sum_congr rfl
 intro l _
 rw[sum_comm]
 refine Eq.trans ?_ (iv (u Q l))
 apply sum_congr rfl
 intro b _
 rw[sum_comm]
 apply sum_congr rfl
 intro c _
 rw[Equiv.sum_comp (ab s (a c))
  (fun y=>if ab s (a b) z=y then
    u Q l b*u Q l c/(∑k,u Q l k)else 0)]
 simp
lemma gZ(v:L→A→ℝ)
  (hv:∀l b,v l b=0∨v l b=1/(Fi A:ℝ)):
  (∑l,∑b,v l b*v l b/(∑k,v l k))=
    ((univ.filter (fun l=>(∑k,v l k)≠0)).card:ℝ)/Fi A:=by
 classical
 let c:=(1:ℝ)/(Fi A:ℝ)
 let M (l:L):=∑k,v l k
 have n1 (l:L) (b:A):v l b*v l b=c*v l b:=by
  rcases hv l b with h | h
  ·simp only[h,mul_zero]
  ·rw[h]
 have sV (l:L):
   (∑b,v l b*v l b/(∑k,v l k))=if M l≠0 then c else 0:=by
  simp only[n1,←sum_div,←mul_sum]
  change c*M l/M l=_
  by_cases h:M l=0
  ·simp[h]
  ·rw[if_pos h,mul_div_cancel_right₀ _ h]
 simp only[sV,←sum_filter,sum_const,nsmul_eq_mul,c,M,←mul_div_assoc,mul_one]
lemma jM(v:L→A→ℝ)
  (hv:∀l b,v l b=0∨v l b=1/(Fi A:ℝ)):
  (∑l,∑b,v l b*v l b/(∑k,v l k))≤
    (Fi L:ℝ)/Fi A:=by
 rw[gZ v hv]
 exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (AP _)
end aV
end
section
namespace aX
open aj Finset ai
variable{V A L:Type*}[Ft V][De V][Ft A][Ft L]{i m s:ℕ}
def jN(a:A→Eu V)(g:Eu V×A):Eu V:=
 g.1.trans (a g.2)
noncomputable def dH(i m:ℕ)(σ:Eu V→ℝ)(x:aa V i)
  (h:Eu V)(Q:ay V m):=
 if(ch i h (aC.a4 x)).val⊆Q.val then
  σ h/(Fi V-i).choose (m-i)
 else 0
noncomputable def aG(i:ℕ)(σ:Eu V→ℝ)(u:ay V m→L→A→ℝ)
  (x:aa V i)(t:Eu V×ay V m×L)(g:Eu V×A):ℝ:=
 if t.1=g.1 then dH i m σ x t.1 t.2.1*u t.2.1 t.2.2 g.2 else 0
noncomputable def bm(i s:ℕ)(a:A→Eu V)
  (σ:Eu V→ℝ)(μ:A→ℝ)
  (dD:∀h,0≤σ h)(vs:∑h,σ h=1)
  (oT:∀b,0≤μ b)(vt:∑b,μ b=1):
  cb (Eu V×A) (aa V i) (Fin s→V) where
 w g:=σ g.1*μ g.2
 aK g:=mul_nonneg (dD _) (oT _)
 bH:=by
  rw[Fintype.sum_prod_type]
  simp only[←mul_sum,vt,mul_one,vs]
 p g:=ab i (jN a g)
 s g:=a3 (Fin s) (jN a g)
lemma eb(σ:Eu V→ℝ)(dD:∀h,0≤σ h)
  (x:aa V i)(h:Eu V)(Q:ay V m):0≤dH i m σ x h Q:=by
 unfold dH
 split
 ·exact div_nonneg (dD h) (AP _)
 ·exact le_rfl
lemma gC (hi:i≤ m)(hm:m≤Fi V)(σ:Eu V→ℝ)
  (x:aa V i)(h:Eu V):(∑Q,dH i m σ x h Q)=σ h:=by
 let P:=ch i h (aC.a4 x)
 have hc:((univ:Fn (ay V m)).filter (fun Q=>P.val⊆Q.val)).card=
   (Fi V-i).choose (m-i):=by
  rw[←b3.fM hi P]
  refine card_bij' (fun Q _=>Q.val)
   (fun S hs=>⟨S,(mem_powersetCard.mp (mem_filter.mp hs).1).2⟩) ?_ ?_ ?_ ?_
  ·intro Q hQ
   exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,Q.property⟩,
    (mem_filter.mp hQ).2⟩
  ·intro S hs
   exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2⟩
  ·exact fun _ _=>rfl
  ·exact fun _ _=>rfl
 have hp:0<(((Fi V-i).choose (m-i)):ℝ):=
  Nat.cast_pos.mpr (Nat.choose_pos (by omega))
 unfold dH
 rw[←sum_filter,sum_const,nsmul_eq_mul,hc,mul_div_cancel₀ _ hp.ne']
omit [Ft A]in
lemma s9(hi:i≤ m)(hm:m≤Fi V)
  (σ:Eu V→ℝ)(μ:A→ℝ)(u:ay V m→L→A→ℝ)
  (wd:∀Q b,∑l,u Q l b=μ b)
  (x:aa V i)(g:Eu V×A):
  (∑t,aG i σ u x t g)=σ g.1*μ g.2:=by
 rw[Fintype.sum_prod_type_right]
 simp only[aG,sum_ite_eq',mem_univ,↓reduceIte]
 rw[Fintype.sum_prod_type]
 simp only[←mul_sum,wd,←sum_mul,gC hi hm]
omit [Ft A] [Ft L]in
private lemma ng(σ:Eu V→ℝ)(u:ay V m→L→A→ℝ)
  (x:aa V i)(t:Eu V×ay V m×L)(g:Eu V×A)
  (hg:aG i σ u x t g≠0):
  t.1=g.1∧(ch i t.1 (aC.a4 x)).val⊆t.2.1.val∧
   u t.2.1 t.2.2 g.2≠0:=by
 unfold aG dH at hg
 split at hg
 ·rename_i he
  split at hg
  ·rename_i dE
   exact⟨he,dE,fun hz=>hg (by rw[hz,mul_zero])⟩
  ·simp at hg
 ·exact(hg rfl).elim
omit [Ft A] [Ft L]in
lemma g0(a:A→Eu V)(σ:Eu V→ℝ)
  (u:ay V m→L→A→ℝ)
  (ha:∀Q l b c,u Q l b≠0→u Q l c≠0→∀v∈Q.val,a b v=a c v)
  (x:aa V i)(t:Eu V×ay V m×L):
  ∃y:aa V i,∀g,aG i σ u x t g≠0→ab i (jN a g) x=y:=by
 by_cases h:∃g,aG i σ u x t g≠0
 ·obtain⟨uq,qc⟩:=h
  refine⟨ab i (jN a uq) x,fun g hg=> ?_⟩
  obtain⟨he,dE,hu⟩:=ng σ u x t g hg
  obtain⟨wH,_,wI⟩:=ng σ u x t uq qc
  apply Fu
  intro j
  change a g.2 (g.1 (x j))=a uq.2 (uq.1 (x j))
  rw[←he,←wH]
  apply ha _ _ _ _ hu wI
  apply dE
  change t.1 (x j)∈(aC.a4 x).val.map t.1.toEmbedding
  rw[aC.jK]
  exact mem_map.mpr ⟨x j,mem_image_of_mem _ (mem_univ j),rfl⟩
 ·exact⟨x,fun g hg=>(h ⟨g,hg⟩).elim⟩
noncomputable def ta(i m s:ℕ)(hi:i≤ m)(hm:m≤Fi V)
  (a:A→Eu V)(σ:Eu V→ℝ)(μ:A→ℝ)
  (dD:∀h,0≤σ h)(vs:∑h,σ h=1)
  (oT:∀b,0≤μ b)(vt:∑b,μ b=1)
  (u:ay V m→L→A→ℝ)(hu:∀Q l b,0≤u Q l b)
  (wd:∀Q b,∑l,u Q l b=μ b)
  (ha:∀Q l b c,u Q l b≠0→u Q l c≠0→∀v∈Q.val,a b v=a c v):
  dd (bm i s a σ μ dD vs oT vt) (Eu V×ay V m×L) where
 aG:=aG i σ u
 aK x t g:=by
  unfold aG
  split
  ·exact mul_nonneg (eb σ dD x _ _) (hu _ _ _)
  ·exact le_rfl
 ib:=s9 hi hm σ μ u wd
 Y x t:=Classical.choose (g0 a σ u ha x t)
 j3 x t:=Classical.choose_spec (g0 a σ u ha x t)
end aX
end
section
open Finset aj ai aC aX
namespace eL
noncomputable section
variable{V A L:Type*}[Ft V][De V][Ft A][Ft L]{i m s:ℕ}
lemma lr(p x y r:ℝ):(p*x)*(p*y)/(p*r)=p*(x*y/r):=by
 by_cases hp:p=0
 ·simp[hp]
 rw[show(p*x)*(p*y)=p*(p*(x*y)) by ring,mul_div_mul_left _ _ hp,mul_div_assoc]
variable(a:A→Eu V)(σ:Eu V→ℝ)(u:ay V m→L→A→ℝ){W:cb (Eu V×A) (aa V i) (Fin s→V)}(J:dd W (Eu V×ay V m×L))(hj:J.aG=aG i σ u)
include hj in
lemma ba(x:aa V i)(h:Eu V)(Q:ay V m)(l:L):
  J.wt x (h,Q,l)=dH i m σ x h Q*∑b,u Q l b:=by
 unfold dd.wt
 rw[Fintype.sum_prod_type,hj,sum_eq_single h]
 ·simp[aG,mul_sum]
 ·intro k _ hk
  simp[aG,Ne.symm hk]
 ·simp
omit [Ft V] [De V] [Ft A]in
lemma lu(h:Eu V)(b c:A)(z t:aa V s):
  a3 (Fin s) (jN a (h,b)) z=a3 (Fin s) (jN a (h,c)) t↔
  ab s (a b) (ab s h z)=ab s (a c) (ab s h t):=
 ⟨fun he=>Fu (congrFun he),
  fun he=>congrArg (fun u:aa V s=>(u:Fin s→V)) he⟩
lemma nh{X Y:Type*}[Ft X][Ft Y](x:X)
  (f:X×Y→ℝ)(hz:∀p:X×Y,x≠p.1→f p=0):
  ∑p,f p=∑y,f (x,y):=by
 rw[Fintype.sum_prod_type,sum_eq_single x]
 ·exact fun _ _ h=>sum_eq_zero fun _ _=>hz _ (Ne.symm h)
 ·simp
include hj in
lemma qd(x:aa V i)(h:Eu V)(Q:ay V m)(l:L)
  (z t:aa V s):
  (∑g,∑g',if a3 (Fin s) (jN a g) z=a3 (Fin s) (jN a g') t then
    J.aG x (h,Q,l) g*J.aG x (h,Q,l) g'/J.wt x (h,Q,l)else 0)=
  dH i m σ x h Q*∑b,∑c,
   if ab s (a b) (ab s h z)=ab s (a c) (ab s h t)then
    u Q l b*u Q l c/(∑k,u Q l k)else 0:=by
 rw[nh h,mul_sum]
 case hz=>intro p hp;simp[hj,aG,hp]
 apply sum_congr rfl
 intro b _
 rw[nh h,mul_sum]
 case hz=>intro p hp;simp[hj,aG,hp]
 apply sum_congr rfl
 intro c _
 rw[ba σ u J hj,hj]
 by_cases he:ab s (a b) (ab s h z)=ab s (a c) (ab s h t)
 ·rw[if_pos ((lu a h b c z t).mpr he),if_pos he]
  simp only[aG,↓reduceIte,lr]
 ·rw[if_neg (mt (lu a h b c z t).mp he),if_neg he,mul_zero]
include hj in
lemma jO(x:aa V i)(z t:aa V s):
  J.b9 (fun g=>a3 (Fin s) (jN a g)) x z t=
   a2 i σ (aV.bq s a u) (a4 x,z,t):=by
 unfold dd.b9 a2
 rw[Fintype.sum_prod_type,bZ]
 apply sum_congr rfl
 intro h _
 rw[Fintype.sum_prod_type]
 change _=σ h*(1/((Fi V-i).choose (m-i):ℝ)*
  ∑Q:ay V m,if(ch i h (a4 x)).val⊆Q.val then
   aV.bq s a u (Q,ab s h z,ab s h t)else 0)
 rw[←mul_assoc,mul_one_div,mul_sum]
 apply sum_congr rfl
 intro Q _
 simp only[qd a σ u J hj,←mul_sum]
 unfold dH
 split
 ·rfl
 ·rw[zero_mul,mul_zero]
end
end eL
end
section
open Finset aj bb ai aC bX
namespace aI
noncomputable section
variable{V A L Ω:Type*}[Ft V][De V][Ft A][Ft L][Ft Ω]{i m s D:ℕ}
def a0(aO:ay V m→A→L)[De L](ν:A→ℝ)
  (Q:ay V m)(l:L)(b:A):ℝ:=if aO Q b=l then ν b else 0
lemma fe[De L](hi:i≤ m)(hm:m≤Fi V)(hs:2*s≤D)
  (hn:D≤Fi V)(σ:Eu V→ℝ)(dD:∀g,0≤σ g)
  (bV:∑g,σ g=1)(b0:∀g,σ g⁻¹=σ g){ξ:ℝ}(gv:0≤ξ)
  (bS:∀u:aT (aa V D),(∑x,u x)=0→
    ‖bm σ (ab D) u‖ ≤ξ* ‖u‖)
  (a:A→Eu V)(ν:A→ℝ)(ya:∀b,0≤ν b)(ht:∑b,ν b=1)
  (aO:ay V m→A→L)
  (ha:∀Q b d,aO Q b=aO Q d→∀v∈Q.val,a b v=a d v)
  (c p δ α r:ℝ)(hc:0≤c)(ks:(∑_x:aa V i,c)=1)
  (iW:0<δ)(hr:0≤r)(cY:α+(4/5:ℝ)^s+δ≤r^2)
  (eu:(max ξ (beta m i (D-2*s)))^2*(Fi V:ℝ)^s≤p*δ^2)
  (Q:gz Ω (a2 i (ah _)
     (aV.bq s a (a0 aO ν))) α)
  (bh:100*s≤Fi V-i)
  (q:ℕ){f:aa V i→(Fin s→V)→ℝ}(hf:cb.aY (aD aA) f)
  (eR:∀x z, |f x z| ≤1)
  (μ:aa V i→(Fin s→V)→ℝ)(oT:∀x z,0≤μ x z)(ek:(∑x,∑z,μ x z)=1):
  (∑x,∑z,μ x z* |((aX.bm i s a σ ν dD bV ya ht).bg^[q] f) x z|)≤
    (∑x, |(∑z,μ x z)-c|)/2+(q:ℝ)*p+r^q*Real.sqrt ((Fi V:ℝ)^s):=by
 let u:=a0 aO ν
 have hu (P:ay V m) (l:L) (b:A):0≤u P l b:=by
  unfold u a0
  split
  ·exact ya _
  ·exact le_rfl
 have wd (P:ay V m) (b:A):∑l,u P l b=ν b:=by simp[u,a0]
 have yb (P:ay V m):∑l,∑b,u P l b=1:=by
  rw[sum_comm]
  simp only[wd,ht]
 have ni (P:ay V m) (l:L) (b d:A) (hb:u P l b≠0) (hd:u P l d≠0):
   ∀v∈P.val,a b v=a d v:=by
  have he (j:A) (hj:u P l j≠0):aO P j=l:=by
   by_contra dA
   simp[u,a0,dA]at hj
  exact ha P b d ((he b hb).trans (he d hd).symm)
 let J:=aX.ta i m s hi hm a σ ν dD bV ya ht u hu wd ni
 exact bX.fe hi hm hs hn σ dD bV b0 gv bS (aV.bq s a u)
  _ J (aX.jN a) (fun _ _ _=>rfl) (fun _ _=>rfl)
  (eL.jO a σ u J rfl) c p δ α r hc ks iW hr cY eu
  (aV.aK s a u hu) (aV.sN s a u hu yb) Q bh q hf eR μ oT ek
end
end aI
end
section
open Finset bL aj
namespace bn
noncomputable section
variable{V Ω:Type*}[Ft V][De V][Ft Ω]{s:ℕ}
def kernel(d:ℝ)(b:Ω→ℝ)(w:Ω→Eu V)(z t:aa V s):ℝ:=
 (if z=t then d else 0)+∑j,if ab s (w j) z=t then b j else 0
lemma sN(d:ℝ)(b:Ω→ℝ)(w:Ω→Eu V)
  (v:(Fin s→V)→ℝ)(z:aa V s)(h:Eu V):
  (∑t:aa V s,kernel d b w (ab s h z) (ab s h t)*(v z*v t))=
    d*v z^2+∑j,b j*(v z*v (ei (w j) h z)):=by
 have he (j:Ω) (t:aa V s):
   ab s (w j) (ab s h z)=ab s h t↔
    (ab s h).symm (ab s (w j) (ab s h z))=t:=
  ((ab s h).symm_apply_eq).symm
 simp only[kernel,Equiv.apply_eq_iff_eq,he,add_mul,sum_add_distrib,sum_mul,
  ite_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]
 rw[sum_comm,pow_two]
 simp only[sum_ite_eq,mem_univ,↓reduceIte]
 rfl
lemma bj(d:ℝ)(b:Ω→ℝ)(w:Ω→Eu V)
  (v:(Fin s→V)→ℝ)
  (hi:∀h:Eu V,∀z t:aa V s,
    kernel d b w (ab s h z) (ab s h t)=kernel d b w z t):
  (∑z:aa V s,∑t,kernel d b w z t*(v z*v t))=
    d*(∑z:aa V s,v z^2)+
     ∑j,b j*(∑z:aa V s,v z*bw (w j) v z):=by
 have he (z:aa V s):
   (∑t,kernel d b w z t*(v z*v t))=
     d*v z^2+∑j,b j*(v z*bw (w j) v z):=by
  let T:=∑t,kernel d b w z t*(v z*v t)
  have hT (h:Eu V):T-d*v z^2=
    ∑j,b j*(v z*v (ei (w j) h z)):=by
   have hr:=sN d b w v z h
   simp only[hi]at hr
   exact sub_eq_iff_eq_add'.mpr hr
  have dg:=sum_congr (s₁:=univ) rfl (fun h _=>hT h)
  rw[sum_const,card_univ,nsmul_eq_mul,sum_comm]at dg
  have cw:(Fi (Eu V):ℝ)≠0:=(Nat.cast_pos.mpr Fintype.card_pos).ne'
  apply sub_eq_iff_eq_add'.mp
  apply mul_left_cancel₀ cw
  rw[show(∑t,kernel d b w z t*(v z*v t))=T from rfl,dg,mul_sum]
  apply sum_congr rfl
  intro j _
  rw[←mul_sum,←mul_sum,bw,←mul_div_assoc,←mul_div_assoc,
   mul_div_cancel₀ _ cw]
 simp only[he,sum_add_distrib,mul_sum]
 congr 1
 rw[sum_comm]
end
end bn
end
end ag
end
section
namespace ag
section
namespace aN
open Finset aj aC _root_.ag.ao
variable{V:Type*}[Ft V][De V]{m i s:ℕ}
def bR(x:aa V i)(z:Fin s↪↥(ak x)):aa V s:=
 ⟨fun k=>(z k).val,fun _ _ h=>z.injective (Subtype.ext h)⟩
lemma bu(M:aT (aM V m s))(x:aa V i)
  (u:Eu ↥(ak x))(z t:Fin s↪↥(ak x)):
  a2 i (ah _) M
   (a4 x,bR x (ab s u z),bR x (ab s u t))=
  a2 i (ah _) M (a4 x,bR x z,bR x t):=by
 let r:=Equiv.refl {a:V//a∉ak x}
 let p:=Equiv.Perm.subtypeCongr (p:=fun a=>a∈ak x) u r
 have hp (a:V) (ha:a∈(a4 x).val):p a=a:=by
  have hn:a∉ak x:=by
   rw[jK]at ha
   simpa only[ak,mem_compl,not_not]using ha
  exact Equiv.Perm.subtypeCongr.right_apply u r hn
 have hP:ch i p (a4 x)=a4 x:=by
  apply Subtype.ext
  change(a4 x).val.map p.toEmbedding=(a4 x).val
  ext a
  rw[mem_map]
  constructor
  ·rintro⟨b,hb,h⟩
   change p b=a at h
   rw[hp b hb]at h
   exact h▸hb
  ·exact fun ha=>⟨a,ha,hp a ha⟩
 have hT (v:Fin s↪↥(ak x)):
   ab s p (bR x v)=bR x (ab s u v):=by
  apply Fu
  intro j
  exact Equiv.Perm.subtypeCongr.left_apply_subtype u r (v j)
 have he:aZ i s p (a4 x,bR x z,bR x t)=
   (a4 x,bR x (ab s u z),bR x (ab s u t)):=by
  change(ch i p (a4 x),ab s p (bR x z),ab s p (bR x t))=_
  rw[hP,hT,hT]
 rw[←he]
 exact eK (aZ i s) (j6 i s) _ p _
lemma g1(x:aa V i)(v:(Fin s→V)→ℝ)
  (hv:ai.aD aA x v)(F:(Fin s→V)→ℝ)
  (hF:∀z,v z=0→F z=0):
  (∑z,F z)=∑z:Fin s↪↥(ak x),F (bR x z):=by
 classical
 let wJ:=fun z:Fin s↪↥(ak x)=>(bR x z:Fin s→V)
 have he:(∑z∈univ.image wJ,F z)=
   ∑z:Fin s↪↥(ak x),F (bR x z):=by
  rw[sum_image]
  intro a _ b _ h
  exact Fu fun k=>Subtype.ext (congrFun h k)
 rw[←he]
 symm
 apply sum_subset (subset_univ _)
 intro z _ hz
 apply hF
 apply hv.1
 intro h
 let w:Fin s↪↥(ak x):=
  ⟨fun k=>⟨z k,bd.mpr (h.2 k)⟩,fun _ _ eZ=>h.1 (congrArg Subtype.val eZ)⟩
 exact hz (mem_image.mpr ⟨w,mem_univ _,rfl⟩)
lemma q7(Z:aT (aM V i s))(x:aa V i)(v:(Fin s→V)→ℝ)
  (hv:ai.aD aA x v):
  ai.d4 (block Z (a4 x)) v=
   ∑z:Fin s↪↥(ak x),∑t:Fin s↪↥(ak x),
    Z (a4 x,bR x z,bR x t)*(cj x v z*cj x v t):=by
 let F:=fun z t=>block Z (a4 x) z t*(v z*v t)
 have bI:∀z,v z=0→(∑t,F z t)=0:=by
  intro z hz
  simp[F,hz]
 have bB (z:Fin s→V):∀t,v t=0→F z t=0:=by
  intro t ht
  simp[F,ht]
 change(∑z,∑t,F z t)=_
 rw[g1 x v hv _ bI]
 apply sum_congr rfl
 intro z _
 rw[g1 x v hv _ (bB (bR x z))]
 apply sum_congr rfl
 intro t _
 unfold F block
 rw[dif_pos (bR x z).injective,dif_pos (bR x t).injective]
 rfl
end aN
end
section
open Finset aj aC bX _root_.ag.ao al
namespace dr
noncomputable section
variable{V Ω:Type*}[Ft V][De V][Ft Ω]{i m s:ℕ}
structure wK(Ω:Type*)[Ft Ω](Z:aT (aM V i s))(a:ℝ)where
 dq:aa V i→ℝ
 cC:∀x,dq x≤a
 f6:∀x:aa V i,Ω→Eu ↥(ak x)
 aG:aa V i→Ω→ℝ
 aK:∀x j,0≤aG x j
 bH:∀x,∑j,aG x j≤1
 vr:∀x j,aG x j≠0→2*(ar (f6 x j)).card≤Fi V-i
 aS:∀x:aa V i,∀z t:Fin s↪↥(ak x),
  Z (a4 x,aN.bR x z,aN.bR x t)=
   bn.kernel (dq x) (aG x) (f6 x) z t
def oX{a:ℝ}{M:aT (aM V m s)}
  (Q:wK Ω (a2 i (ah _) M) a):
  gz Ω (a2 i (ah _) M) a where
 dq:=Q.dq
 cC:=Q.cC
 f6:=Q.f6
 aG:=Q.aG
 aK:=Q.aK
 bH:=Q.bH
 vr:=Q.vr
 gA x v hv:=by
  rw[aN.q7 _ x v hv,←ao.s6 hv]
  simp only[Q.aS]
  apply bn.bj (Q.dq x) (Q.aG x) (Q.f6 x) (cj x v)
  intro h z t
  rw[←Q.aS,←Q.aS,aN.bu]
end
end dr
end
section
namespace af
open Finset al
noncomputable section
variable{V:Type*}[Ft V][De V]{W:ℕ}
def tb(S:Fn (Eu V))(W:ℕ)(g:Eu V):Prop:=
 ∃l:List (Eu V),(∀a∈l,a∈S)∧l.length≤W∧l.prod=g
def aw(S:Fn (Eu V))(W:ℕ):Fn (Eu V):=by
 classical
 exact univ.filter (tb S W)
variable{S:Fn (Eu V)}{a b:Eu V}
@[simp] lemma cD:a∈aw S W↔tb S W a:=by
 classical
 simp[aw]
lemma one_mem(S:Fn (Eu V))(W:ℕ):1∈aw S W:=
 cD.mpr ⟨[],by simp⟩
instance(S:Fn (Eu V))(W:ℕ):Nonempty ↥(aw S W):=⟨⟨1,one_mem S W⟩⟩
lemma mul_mem{R:ℕ}(ha:a∈aw S W)(hb:b∈aw S R):
  a*b∈aw S (W+R):=by
 obtain⟨u,hu,hU,rfl⟩:=cD.mp ha
 obtain⟨v,hv,hV,rfl⟩:=cD.mp hb
 refine cD.mpr ⟨u++v, ?_, ?_,List.prod_append⟩
 ·intro c hc
  exact(List.mem_append.mp hc).elim (hu c) (hv c)
 ·rw[List.length_append]
  exact Nat.add_le_add hU hV
lemma inv_mem(hs:∀g∈S,g⁻¹∈S)(ha:a∈aw S W):a⁻¹∈aw S W:=by
 obtain⟨u,hu,hU,rfl⟩:=cD.mp ha
 refine cD.mpr ⟨(u.reverse.map fun g=>g⁻¹), ?_,by simpa, ?_⟩
 ·intro c hc
  obtain⟨g,hg,rfl⟩:=List.mem_map.mp hc
  exact hs g (hu g (List.mem_reverse.mp hg))
 ·clear hu hU ha
  induction u with
  | nil=>simp
  | cons x u ih=>
   rw[List.reverse_cons,List.map_append,List.prod_append,ih]
   simp
lemma cy(hs:∀g∈S,g⁻¹∈S)(ha:a∈aw S W)(hb:b∈aw S W):
  b⁻¹*a∈aw S (2*W):=by
 rw[two_mul]
 exact mul_mem (inv_mem hs hb) ha
def bY(S:Fn (Eu V))(W:ℕ):Prop:=
 ∀g∈aw S (2*W),g≠1→
  51*Fi V<100*(univ.filter (fun v=>g v≠v)).card
lemma tc(hs:∀g∈S,g⁻¹∈S)(h:bY S W)
  (a b:↥(aw S W))(dA:a≠b):
  100*(ar (b.val⁻¹*a.val)).card<49*Fi V:=by
 have hd:b.val⁻¹*a.val≠1:=by
  intro he
  exact dA (Subtype.ext (inv_mul_eq_one.mp he).symm)
 have hp:=h _ (cy hs a.property b.property) hd
 have he:=card_filter_add_card_filter_not (s:=(univ:Fn V))
  (fun v=>(b.val⁻¹*a.val) v=v)
 rw[card_univ]at he
 change 51*Fi V<
  100*(univ.filter (fun v=>¬(b.val⁻¹*a.val) v=v)).card at hp
 unfold ar
 omega
end
end af
end
section
namespace a9
open Finset aj _root_.ag.ao al
variable{V:Type*}[Ft V][De V]{i s:ℕ}
def cz(a b:Eu V):=univ.filter (fun v=>a v=b v)
lemma bx{a b:Eu V}{v:V}:
  v∈cz a b↔a v=b v:=by simp[cz]
def gD(h a b:Eu V):Eu V:=
 h.trans (a.trans (b.symm.trans h.symm))
omit [Ft V] [De V]in
lemma lv(h a b:Eu V)(v w:V):
  gD h a b v=w↔a (h v)=b (h w):=by
 change h.symm (b.symm (a (h v)))=w↔_
 rw[Equiv.symm_apply_eq,Equiv.symm_apply_eq]
lemma rK(x:aa V i)(h a b:Eu V)
  (ni:∀j,a (h (x j))=b (h (x j)))(v:V):
  v∈ak x↔gD h a b v∈ak x:=by
 have hf (j:Fin i):gD h a b (x j)=x j:=(lv _ _ _ _ _).mpr (ni j)
 rw[bd,bd]
 constructor
 ·intro hv j yc
  exact hv j ((gD h a b).injective (yc.trans (hf j).symm))
 ·intro hv j yc
  exact hv j ((congrArg (gD h a b) yc).trans (hf j))
noncomputable def f6(x:aa V i)(h a b:Eu V):Eu ↥(ak x):=
 if ni:∀j,a (h (x j))=b (h (x j))then
  (gD h a b).subtypeEquiv (rK x h a b ni)
 else Equiv.refl _
lemma kQ(x:aa V i)(h a b:Eu V)
  (ni:∀j,a (h (x j))=b (h (x j)))(v w:↥(ak x)):
  f6 x h a b v=w↔a (h v.val)=b (h w.val):=by
 rw[f6,dif_pos ni,←lv h a b v.val w.val]
 exact⟨fun e=>congrArg Subtype.val e,fun e=>Subtype.ext e⟩
lemma c6(x:aa V i)(h a b:Eu V)
  (ni:∀j,a (h (x j))=b (h (x j)))(z t:Fin s↪↥(ak x)):
  ab s (f6 x h a b) z=t↔
   ab s a (ab s h (aN.bR x z))=
   ab s b (ab s h (aN.bR x t)):=by
 constructor
 ·intro he
  apply Fu
  intro k
  apply(kQ x h a b ni (z k) (t k)).mp
  exact congrArg (fun y:Fin s↪↥(ak x)=>y k) he
 ·intro he
  apply Fu
  intro k
  apply(kQ x h a b ni (z k) (t k)).mpr
  exact congrArg (fun y:aa V s=>y k) he
lemma oY(x:aa V i)(h a b:Eu V)
  (ni:∀j,a (h (x j))=b (h (x j))):
  (ar (f6 x h a b)).card+i=(cz a b).card:=by
 let S:=univ.image x
 let E:=cz (h.trans a) (h.trans b)
 have hc:S.card=i:=by
  unfold S
  rw[card_image_of_injective _ x.injective,card_univ,Fintype.card_fin]
 have dE:S⊆E:=by
  intro v hv
  obtain⟨j,_,rfl⟩:=mem_image.mp hv
  exact bx.mpr (ni j)
 have he:E.card=(cz a b).card:=by
  refine card_bij' (fun v _=>h v) (fun v _=>h.symm v) ?_ ?_
   (fun v _=>h.symm_apply_apply v) (fun v _=>h.apply_symm_apply v)
  ·intro v hv
   exact bx.mpr ((bx (a:=h.trans a) (b:=h.trans b) (v:=v)).mp hv)
  ·intro v hv
   apply bx.mpr
   change a (h (h.symm v))=b (h (h.symm v))
   rw[h.apply_symm_apply]
   exact bx.mp hv
 have hf:(ar (f6 x h a b)).card=(E\S).card:=by
  refine card_bij (fun v _=>v.val) ?_ (fun _ _ _ _ e=>Subtype.ext e) ?_
  ·intro v hv
   refine mem_sdiff.mpr ⟨?_,mem_compl.mp v.property⟩
   exact bx.mpr ((kQ x h a b ni v v).mp (mem_filter.mp hv).2)
  ·intro v hv
   obtain⟨jI,hs⟩:=mem_sdiff.mp hv
   let w:↥(ak x):=⟨v,mem_compl.mpr hs⟩
   exact⟨w,mem_filter.mpr ⟨mem_univ _,(kQ x h a b ni w w).mpr
    ((bx (a:=h.trans a) (b:=h.trans b) (v:=v)).mp jI)⟩,rfl⟩
 rw[hf,card_sdiff_of_subset dE,←hc,Nat.sub_add_cancel (card_le_card dE),he]
end a9
end
section
namespace aL
open Finset aj
variable{V A L:Type*}[Ft V][De V][Ft A][De A][Nonempty A][Ft L][De L]{i m:ℕ}
abbrev sO (V A L:Type*) (m:ℕ):=Eu V×ay V m×L×A×A
noncomputable def oZ(aO:ay V m→A→L)(x:aa V i)
  (j:sO V A L m):ℝ:=
 let u:=aI.a0 aO (ah A)
 let(h,Q,l,b,c):=j
 aX.dH i m (ah _) x h Q*(u Q l b*u Q l c/(∑k,u Q l k))
noncomputable def dq(aO:ay V m→A→L)(x:aa V i):ℝ:=
 ∑j:sO V A L m,if j.2.2.2.1=j.2.2.2.2 then oZ aO x j else 0
noncomputable def aG(aO:ay V m→A→L)(x:aa V i)
  (j:sO V A L m):ℝ:=
 if j.2.2.2.1=j.2.2.2.2 then 0 else oZ aO x j
omit [De A] [Nonempty A] [Ft L]in
lemma lx(aO:ay V m→A→L)(x:aa V i)
  (j:sO V A L m):0≤oZ aO x j:=by
 obtain⟨h,Q,l,b,c⟩:=j
 have hu (d:A):0≤aI.a0 aO (ah A) Q l d:=by
  unfold aI.a0 ah
  split
  ·exact inv_nonneg.mpr (AP _)
  ·exact le_rfl
 exact mul_nonneg (aX.eb (ah _)
  (fun _=>inv_nonneg.mpr (AP _)) x h Q)
  (div_nonneg (mul_nonneg (hu b) (hu c)) (sum_nonneg fun k _=>hu k))
omit [Nonempty A] [Ft L]in
lemma aK(aO:ay V m→A→L)(x:aa V i)
  (j:sO V A L m):0≤aG aO x j:=by
 unfold aG
 split
 ·exact le_rfl
 ·exact lx aO x j
omit [Nonempty A]in
lemma eM(aO:ay V m→A→L)(x:aa V i):
  0≤dq aO x:=by
 refine sum_nonneg fun j _=> ?_
 split
 ·exact lx aO x j
 ·exact le_rfl
omit [De A]in
lemma ur(hi:i≤ m)(hm:m≤Fi V)
  (aO:ay V m→A→L)(x:aa V i):
  ∑j,oZ aO x j=1:=by
 have hw (Q:ay V m):
   ∑l,∑b,aI.a0 aO (ah A) Q l b=1:=by
  rw[sum_comm]
  simp only[aI.a0,sum_ite_eq,mem_univ,↓reduceIte,aR]
 simp only[Fintype.sum_prod_type,oZ,←mul_sum,aV.iv,hw,
  mul_one,aX.gC hi hm,aR]
lemma mJ(hi:i≤ m)(hm:m≤Fi V)
  (aO:ay V m→A→L)(x:aa V i):
  dq aO x+(∑j,aG aO x j)=1:=by
 rw[dq,←sum_add_distrib,←ur hi hm aO x]
 apply sum_congr rfl
 intro j _
 unfold aG
 split<;>simp
lemma bH(hi:i≤ m)(hm:m≤Fi V)
  (aO:ay V m→A→L)(x:aa V i):
  ∑j,aG aO x j≤1:=by
 rw[←mJ hi hm aO x]
 exact le_add_of_nonneg_left (eM aO x)
omit [Nonempty A]in
lemma cC (hi:i≤ m)(hm:m≤Fi V)
  (aO:ay V m→A→L)(x:aa V i):
  dq aO x≤(Fi L:ℝ)/Fi A:=by
 let r:=(Fi L:ℝ)/Fi A
 have k7:(∑h,∑Q,aX.dH i m (ah _) x h Q*r)=r:=by
  simp only[←sum_mul,aX.gC hi hm,aR,one_mul]
 refine le_trans ?_ k7.le
 simp only[dq,Fintype.sum_prod_type,sum_ite_eq,mem_univ,↓reduceIte,oZ,←mul_sum]
 refine sum_le_sum fun h _=>sum_le_sum fun Q _=> ?_
 apply AE _ (aX.eb (ah _)
  (fun _=>inv_nonneg.mpr (AP _)) x h Q)
 apply aV.jM (aI.a0 aO (ah A) Q)
 intro l b
 unfold aI.a0 ah
 split
 ·exact Or.inr (one_div _).symm
 ·exact Or.inl rfl
end aL
end
section
open Finset aj _root_.ag.ao aC aL
namespace bD
noncomputable section
variable{V A L:Type*}[Ft V][De V][Ft A][De L]{i m s:ℕ}
def uU(a:A→Eu V)(z t:aa V s)(j:sO V A L m):Prop:=
 ab s (a j.2.2.2.1) (ab s j.1 z)=
  ab s (a j.2.2.2.2) (ab s j.1 t)
instance(a:A→Eu V)(z t:aa V s)(j:sO V A L m):
  Decidable (uU a z t j):=by unfold uU;infer_instance
lemma support(a:A→Eu V)(aO:ay V m→A→L)
  (ha:∀Q b c,aO Q b=aO Q c→∀v∈Q.val,a b v=a c v)
  (x:aa V i)(h:Eu V)(Q:ay V m)(l:L)(b c:A)
  (dA:oZ aO x (h,Q,l,b,c)≠0):
  ∀j,a b (h (x j))=a c (h (x j)):=by
 have dE:(ch i h (a4 x)).val⊆Q.val:=by
  by_contra hn
  simp[oZ,aX.dH,hn]at dA
 have hb:aO Q b=l:=by
  by_contra hn
  simp[oZ,aI.a0,hn]at dA
 have hc:aO Q c=l:=by
  by_contra hn
  simp[oZ,aI.a0,hn]at dA
 intro j
 apply ha Q b c (hb.trans hc.symm)
 apply dE
 change h (x j)∈(a4 x).val.map h.toEmbedding
 rw[jK]
 exact mem_map.mpr ⟨x j,mem_image_of_mem _ (mem_univ j),rfl⟩
variable[Ft L]
def bq(s i:ℕ)(a:A→Eu V)(aO:ay V m→A→L):=
 a2 i (ah _) (aV.bq s a (aI.a0 aO (ah A)))
lemma gA(a:A→Eu V)(aO:ay V m→A→L)
  (x:aa V i)(z t:aa V s):
  bq s i a aO (a4 x,z,t)=
   ∑j:sO V A L m,if uU a z t j then oZ aO x j else 0:=by
 let u:=aI.a0 aO (ah A)
 unfold bq a2
 rw[bZ,Fintype.sum_prod_type]
 apply sum_congr rfl
 intro h _
 change ah _ h*(1/((Fi V-i).choose (m-i):ℝ)*
  ∑Q:ay V m,if(ch i h (a4 x)).val⊆Q.val then
   aV.bq s a u (Q,ab s h z,ab s h t)else 0)=_
 rw[←mul_assoc,mul_one_div,mul_sum,Fintype.sum_prod_type]
 apply sum_congr rfl
 intro Q _
 by_cases hs:(ch i h (a4 x)).val⊆Q.val
 ·rw[if_pos hs,aV.cH]
  simp only[Fintype.sum_prod_type,uU,oZ,aX.dH,hs,↓reduceIte,mul_sum,
   mul_ite,mul_zero,u]
 ·simp[hs,oZ,aX.dH]
end
end bD
end
section
open Finset aj _root_.ag.ao aC aL aN
namespace bD
noncomputable section
variable{V A L:Type*}[Ft V][De V][Ft A][De A][De L]{i m s:ℕ}
def cI(a:A→Eu V)(x:aa V i)(j:sO V A L m):
  Eu ↥(ak x):=
 a9.f6 x j.1 (a j.2.2.2.1) (a j.2.2.2.2)
variable(a:A→Eu V)(aO:ay V m→A→L)(ha:∀Q b c,aO Q b=aO Q c→∀v∈Q.val,a b v=a c v)
omit [Ft A] [De A] [De L]in
lemma td(x:aa V i)(z t:Fin s↪↥(ak x))
  (h:Eu V)(Q:ay V m)(l:L)(b:A):
  uU a (bR x z) (bR x t) (h,Q,l,b,b)↔z=t:=by
 unfold uU
 rw[Equiv.apply_eq_iff_eq,Equiv.apply_eq_iff_eq]
 constructor
 ·intro he
  exact Fu fun j=>Subtype.ext
   (congrArg (fun w:aa V s=>w j) he)
 ·exact congrArg (bR x)
include ha in
lemma ff (x : aa V i) (z t : Fin s ↪ ↥(ak x)) (j : sO V A L m) :
  (if uU a (bR x z) (bR x t) j then oZ aO x j else 0)=
  (if z=t then(if j.2.2.2.1=j.2.2.2.2 then oZ aO x j else 0)else 0)+
  (if ab s (cI a x j) z=t then aG aO x j else 0):=by
 obtain⟨h,Q,l,b,c⟩:=j
 by_cases he:b=c
 ·subst c
  simp only[aG,↓reduceIte,td,ite_self,add_zero]
 ·by_cases hw:oZ aO x (h,Q,l,b,c)=0
  ·simp[aG,hw]
  ·have ni:=support a aO ha x h Q l b c hw
   have hh:ab s (cI a x (h,Q,l,b,c)) z=t↔
          uU a (bR x z) (bR x t) (h,Q,l,b,c):=
    a9.c6 x h (a b) (a c) ni z t
   simp only[aG,he,↓reduceIte,ite_self,zero_add,hh]
include ha in
lemma qe(x:aa V i)(j:sO V A L m)(hj:aG aO x j≠0):
  (al.ar (cI a x j)).card+i=
    (a9.cz (a j.2.2.2.1) (a j.2.2.2.2)).card:=by
 obtain⟨h,Q,l,b,c⟩:=j
 have hr:oZ aO x (h,Q,l,b,c)≠0:=by
  intro he
  simp[aG,he]at hj
 exact a9.oY x h (a b) (a c) (support a aO ha x h Q l b c hr)
variable[Ft L]
include ha in
lemma aS(x:aa V i)(z t:Fin s↪↥(ak x)):
  bq s i a aO (a4 x,bR x z,bR x t)=
   bn.kernel (aL.dq aO x) (aG aO x) (cI a x) z t:=by
 rw[gA]
 simp only[ff a aO ha,sum_add_distrib,bn.kernel]
 by_cases he:z=t<;>simp[he,aL.dq]
end
end bD
end
section
open Finset aj al a9
namespace af
noncomputable section
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{W m:ℕ}
def bt(Q:ay V m):Fin m≃↥Q.val:=
 Fintype.equivOfCardEq (by rw[Fintype.card_fin,Fintype.card_coe,Q.property])
def aO(Q:ay V m)(a:↥(aw S W)):aa V m where
 toFun k:=a.val (bt Q k).val
 inj' _ _ h:=(bt Q).injective (Subtype.ext (a.val.injective h))
lemma nj(Q:ay V m)(a b:↥(aw S W)):
  aO Q a=aO Q b↔∀v∈Q.val,a.val v=b.val v:=by
 constructor
 ·intro he v hv
  obtain⟨k,hk⟩:=(bt Q).surjective ⟨v,hv⟩
  have hh:a.val (bt Q k).val=b.val (bt Q k).val:=
   congrArg (fun z:aa V m=>z k) he
  rwa[hk]at hh
 ·intro h
  exact Fu fun k=>h _ (bt Q k).property
lemma a1(V:Type*)[Ft V](m:ℕ):
  Fi (aa V m)=(Fi V).descFactorial m:=by
 unfold aa
 rw[Fintype.card_embedding_eq,Fintype.card_fin]
lemma eU(a b:Eu V):
  cz a b=ar (b⁻¹*a):=by
 ext v
 rw[bx,ar,mem_filter,and_iff_right (mem_univ _)]
 change a v=b v↔b.symm (a v)=v
 exact(b.symm_apply_eq).symm
end
end af
end
section
namespace fx
lemma cJ(n m B:ℕ)(hn:1<n)(hB:0<B):
  (n.descFactorial m:ℝ)/B≤
    (n:ℝ)^((m:ℝ)-rq (B:ℝ)/rq (n:ℝ)):=by
 have dS:(1:ℝ)<n:=by exact_mod_cast hn
 have hp:0<(n:ℝ):=by positivity
 have aW:=(Real.log_pos dS).ne'
 have he:(n:ℝ)^(rq (B:ℝ)/rq (n:ℝ))=B:=by
  rw[Real.rpow_def_of_pos hp,mul_div_cancel₀ _ aW,Real.exp_log (by positivity)]
 rw[Real.rpow_sub hp,Real.rpow_natCast,he]
 apply div_le_div_of_nonneg_right _ (by positivity)
 exact_mod_cast Nat.descFactorial_le_pow n m
lemma n2(D J:ℕ)(T η α:ℝ)(we:0≤η)
  (xM:100000*α=η)(hD:D≤J)(hT:0≤T)
  (hJ:(J:ℝ)≤(1-η)*T):
  50000*(α*D)≤T-((J+⌊η*D/2⌋₊:ℕ):ℝ):=by
 have hd:(D:ℝ)≤J:=by exact_mod_cast hD
 have ht:(D:ℝ)≤T:=by nlinarith
 have dL:=Nat.floor_le (show 0≤η*(D:ℝ)/2 by positivity)
 rw[Nat.cast_add]
 linarith[AE ht we,congrArg (fun x:ℝ=>x*D) xM]
lemma n3(n m:ℕ)(T A:ℝ)(aW:1≤rq (n:ℝ))
  (hA:0≤A)(cG:50000*A≤T-m):
  (n:ℝ)^((m:ℝ)-T)≤AB (-50000*A):=by
 have hn:0<n:=Nat.pos_of_ne_zero (by intro h;subst n;norm_num at aW)
 rw[Real.rpow_def_of_pos (by positivity),Real.exp_le_exp]
 linarith[AC aW (show 0≤T-m by linarith)]
lemma kC (s:ℕ)(A a δ:ℝ)(hA:1≤A)(hs:1≤ s)
  (bh:(s:ℝ)≤2*A)(ha:a≤AB (-100*A))
  (iW:δ≤AB (-100*A)):
  AB (-(s:ℝ)/8)+a+δ≤AB (-(s:ℝ)/10):=by
 have nk:(1:ℝ)≤ s:=by exact_mod_cast hs
 have he:80*AB (-100*A)≤AB (-(s:ℝ)/8):=calc
  _≤AB (100*A-s/8)*AB (-100*A):=by
   apply AC _ (Real.exp_pos _).le
   exact le_trans (by linarith) (Real.add_one_le_exp _)
  _=_:=by rw[←Real.exp_add];congr 1;ring
 have ht:(1+1/40)*AB (-(s:ℝ)/8)≤AB (-(s:ℝ)/10):=calc
  _≤AB ((s:ℝ)/40)*AB (-(s:ℝ)/8):=by
   apply AC _ (Real.exp_pos _).le
   exact le_trans (by linarith) (Real.add_one_le_exp _)
  _=_:=by rw[←Real.exp_add];congr 1;ring
 linarith
lemma o0(n m s:ℕ)(T A:ℝ)(aW:1≤rq (n:ℝ))
  (cG:50000*A≤T-m)(hA:1≤A)(hs:1≤ s)
  (bh:(s:ℝ)≤2*A){δ:ℝ}(iW:δ≤AB (-100*A)):
  AB (-(s:ℝ)/8)+(n:ℝ)^((m:ℝ)-T)+δ≤
   AB (-(s:ℝ)/10):=by
 apply kC s A _ _ hA hs bh _ iW
 exact(n3 n m T A aW (by linarith) cG).trans
  (Real.exp_le_exp.mpr (by linarith))
lemma ly(n m s:ℕ)(T A:ℝ)(aW:1≤rq (n:ℝ))
  (cG:50000*A≤T-m)
  (hA:1≤A)(hs:1≤ s)(bh:(s:ℝ)≤2*A):
  (n:ℝ)^((m:ℝ)-T)+(4/5:ℝ)^s+AB (-100*A)≤
    AB (-(s:ℝ)/20)^2:=by
 have hc:(4/5:ℝ)^s≤AB (-(s:ℝ)/8):=by
  rw[show -(s:ℝ)/8=(s:ℝ)*(-1/8) by ring,Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by norm_num)
  exact le_trans (by norm_num) (Real.add_one_le_exp (-1/8))
 rw[sq,←Real.exp_add,show -(s:ℝ)/20+-(s:ℝ)/20=-(s:ℝ)/10 by ring]
 refine le_trans ?_ (o0 n m s _ A aW cG hA hs bh le_rfl)
 rw[add_comm (AB _)]
 exact add_le_add (add_le_add le_rfl hc) le_rfl
lemma qf(n m B s:ℕ)(A:ℝ)(hn:1<n)(hB:0<B)
  (aW:1≤rq (n:ℝ))
  (cG:50000*A≤rq (B:ℝ)/rq (n:ℝ)-m)
  (hA:1≤A)(hs:1≤ s)(bh:(s:ℝ)≤2*A):
  (n.descFactorial m:ℝ)/B+(4/5:ℝ)^s+AB (-100*A)≤
    AB (-(s:ℝ)/20)^2:=by
 refine le_trans ?_ (ly n m s _ A aW cG hA hs bh)
 exact add_le_add (add_le_add (cJ n m B hn hB) le_rfl) le_rfl
open bb
lemma qg(m i d:ℕ)(A:ℝ)(hm:0< m)(hd:m≤4*(d+1))
  (cG:32000*A≤((m-i:ℕ):ℝ)):
  beta m i d≤AB (-4000*A):=by
 have hp:0<(m:ℝ):=by exact_mod_cast hm
 have gQ:(m:ℝ)≤4*((d+1:ℕ):ℝ):=by exact_mod_cast hd
 have uV:(1:ℝ)/4≤((d+1:ℕ):ℝ)/m:=(le_div_iff₀ hp).mpr (by linarith)
 have hx:max (1-((d+1:ℕ):ℝ)/m) 0≤AB (-1/4):=
  max_le (le_trans (by linarith) (Real.add_one_le_exp _)) (Real.exp_pos _).le
 apply(sq_le_sq₀ (f2 _ _ _) (Real.exp_pos _).le).mp
 rw[nU]
 refine le_trans (pow_le_pow_left₀ (le_max_right _ _) hx (m-i)) ?_
 rw[←Real.exp_nat_mul,sq,←Real.exp_add,Real.exp_le_exp]
 linarith
lemma te(n m i D s:ℕ)(A:ℝ)(hn:0<n)
  (hA:1≤A)(hD:1000*A≤D)(hm:0< m)
  (hd:m≤4*(D-2*s+1))
  (cG:32000*A≤((m-i:ℕ):ℝ))
  (bh:(s:ℝ)*rq n≤2*A):
  (max (2*AB (-10*D)) (beta m i (D-2*s)))^2*(n:ℝ)^s≤
    AB (-1000*A)^2:=by
 have gv:2*AB (-10*D)≤AB (-4000*A):=calc
  _≤AB 1*AB (-10*D):=by
   apply AC _ (Real.exp_pos _).le
   exact le_trans (by norm_num) (Real.add_one_le_exp (1:ℝ))
  _≤_:=by rw[←Real.exp_add,Real.exp_le_exp];linarith
 have hx:=max_le gv (qg m i _ A hm hd cG)
 have he:(n:ℝ)^s=AB ((s:ℝ)*rq n):=by
  rw[Real.exp_nat_mul,Real.exp_log (by positivity)]
 refine(AC (pow_le_pow_left₀
  (le_trans (f2 _ _ _) (le_max_right _ _)) hx 2) (by positivity)).trans ?_
 rw[he,sq,sq,←Real.exp_add,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
 linarith
lemma rL(n m i D s:ℕ)(A:ℝ)(hn:0<n)
  (hA:1≤A)(hD:1000*A≤D)(hm:0< m)
  (hd:m≤4*(D-2*s+1))
  (cG:32000*A≤((m-i:ℕ):ℝ))
  (bh:(s:ℝ)*rq n≤2*A):
  (max (2*AB (-10*D)) (beta m i (D-2*s)))^2*(n:ℝ)^s≤
    AB (-100*A)*AB (-100*A)^2:=by
 refine(te n m i D s A hn hA hD hm hd cG bh).trans ?_
 rw[sq,sq,←Real.exp_add,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
 linarith
lemma qh(n s q:ℕ)(A:ℝ)(hn:0<n)
  (aW:1≤rq (n:ℝ))(hA:100*rq n≤A)
  (hs:A≤2*(s:ℝ)*rq n)
  (hq:100000*rq n≤(q:ℝ))(gE:(q:ℝ)≤100000*rq n+1):
  (q:ℝ)*AB (-100*A)+
    AB (-(s:ℝ)/20)^q*Real.sqrt ((n:ℝ)^s)≤AB (-50*A):=by
 have q8:Real.sqrt ((n:ℝ)^s)=AB ((s:ℝ)*rq n/2):=by
  have he:(n:ℝ)^s=AB ((s:ℝ)*rq n/2)^2:=by
   rw[sq,←Real.exp_add,add_halves,Real.exp_nat_mul,Real.exp_log (by positivity)]
  rw[he,Real.sqrt_sq (Real.exp_pos _).le]
 have hw:AB (-(s:ℝ)/20)^q*Real.sqrt ((n:ℝ)^s)≤
   AB (-100*A):=by
  rw[q8,←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
  linarith[AE hq (show 0≤(s:ℝ) by positivity)]
 have zZ:(q:ℝ)+1≤AB (50*A):=calc
  _≤(25*A+1)^2:=by
   nlinarith[show 0≤A*(A-100)from mul_nonneg (by linarith) (by linarith)]
  _≤AB (25*A)^2:=by
   exact pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp _) _
  _=_:=by rw[sq,←Real.exp_add];congr 1;ring
 calc
  _≤(q+1:ℝ)*AB (-100*A):=by rw[add_mul,one_mul];exact add_le_add le_rfl hw
  _≤AB (50*A)*AB (-100*A):=
   AC zZ (Real.exp_pos _).le
  _=_:=by rw[←Real.exp_add];congr 1;ring
lemma n4(n m i D J s q B:ℕ)(η α:ℝ)
  (hn:1<n)(hB:0<B)(aW:1≤rq (n:ℝ))
  (we:0≤η)(yd:η≤1)(xM:100000*α=η)
  (hD:100*rq n≤α*D)(hJ:D≤J)
  (fh:(J:ℝ)≤(1+α/1000)*D)
  (i5:(J:ℝ)≤(1-η)*(rq B/rq n))
  (hm:m=J+⌊η*D/2⌋₊)(hi:i≤J)
  (hs:⌊α*D/rq n⌋₊≤ s)(nk:s≤2*⌊α*D/rq n⌋₊)
  (hq:q=⌈100000*rq n⌉₊):
  let A:=α*D
  ((n.descFactorial m : ℝ) / B + (4/5 : ℝ)^s + AB (-100 * A) ≤
    AB (-(s:ℝ)/20)^2)∧
  ((max (2 * AB (-10 * D)) (beta m i (D - 2*s)))^2 * (n : ℝ)^s ≤
    AB (-100*A)*AB (-100*A)^2)∧
  ((q : ℝ) * AB (-100 * A) +
    AB (-(s:ℝ)/20)^q*Real.sqrt ((n:ℝ)^s)≤AB (-50*A)):=by
 let A:=α*D
 let L:=rq (n:ℝ)
 let t:=⌊A/L⌋₊
 have hL:0<L:=by unfold L;linarith only[aW]
 have hA:1≤A:=by unfold A;linarith only[hD,aW]
 have z0:100*L≤A:=hD
 have o1:η*D=100000*A:=by rw[←xM];unfold A;ring
 have xN:100000*A≤D:=by
  rw[←o1]
  exact mul_le_of_le_one_left (by positivity) yd
 have z1:(t:ℝ)≤ s:=by exact_mod_cast(show t≤ s from hs)
 have xO:(s:ℝ)≤2*t:=by exact_mod_cast(show s≤2*t from nk)
 have tf:(t:ℝ)*L≤A:=(le_div_iff₀ hL).mp
  (Nat.floor_le (div_nonneg (by linarith only[hA]) hL.le))
 have nm:A<(t+1:ℝ)*L:=(div_lt_iff₀ hL).mp (Nat.lt_floor_add_one _)
 have ec:A≤2*(s:ℝ)*L:=by
  linarith only[nm,z0,hL,AC z1 hL.le]
 have uu:(s:ℝ)*L≤2*A:=by
  linarith only[tf,AC xO hL.le]
 have wL:1≤ s:=Nat.pos_of_ne_zero (by
  intro he
  rw[he,Nat.cast_zero,mul_zero,zero_mul]at ec
  linarith only[ec,hA])
 have uW:(s:ℝ)≤2*A:=
  (le_mul_of_one_le_right (by positivity) aW).trans uu
 have hT:0≤rq B/rq n:=
  div_nonneg (Real.log_nonneg (by exact_mod_cast hB)) hL.le
 have cG:=n2 D J _ η α we xM hJ hT i5
 rw[←hm]at cG
 refine⟨qf n m B s A hn hB aW cG hA wL uW, ?_, ?_⟩
 ·have z2:32000*A≤((m-i:ℕ):ℝ):=by
   have sP:(i:ℝ)≤J:=by exact_mod_cast hi
   rw[Nat.cast_sub (by omega:i≤ m),hm,Nat.cast_add]
   linarith only[Nat.lt_floor_add_one (η*D/2),o1,hA,sP]
  have hmd:m≤2*D:=by
   have hu:(m:ℝ)≤2*D:=by
    rw[hm,Nat.cast_add]
    have hf:=Nat.floor_le (show 0≤η*D/2 by positivity)
    change 100000*(α*D)≤D at xN
    change η*D=100000*(α*D)at o1
    linarith only[fh,hf,o1,xN,show 0≤(D:ℝ) by positivity]
   exact_mod_cast hu
  have hsd:4*s≤D:=by
   have hu:4*(s:ℝ)≤D:=by linarith only[uW,xN,hA]
   exact_mod_cast hu
  exact rL n m i D s A (by omega) hA (by linarith only[xN,hA])
   (by omega) (by omega) z2 uu
 ·apply qh n s q A (by omega) aW hD ec
  ·rw[hq];exact Nat.le_ceil _
  ·rw[hq];exact(Nat.ceil_lt_add_one (by positivity)).le
end fx
end
section
open Finset aj al _root_.ag.ao aC
namespace af
noncomputable section
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{W m i s:ℕ}
abbrev i6 (S:Fn (Eu V)) (W m:ℕ):=
 aL.sO V ↥(aw S W) (aa V m) m
def a5(S:Fn (Eu V))(W m:ℕ):
  ay V m→↥(aw S W)→aa V m:=aO
def a6(S:Fn (Eu V))(W:ℕ):↥(aw S W)→Eu V:=
 Subtype.val
lemma j3(S:Fn (Eu V))(W m:ℕ)(Q:ay V m)
  (b c:↥(aw S W))(he:a5 S W m Q b=a5 S W m Q c):
  ∀v∈Q.val,a6 S W b v=a6 S W c v:=(nj Q b c).mp he
def dZ(S:Fn (Eu V))(W m:ℕ):ℝ:=
 ((Fi V).descFactorial m:ℝ)/(aw S W).card
def aq(S:Fn (Eu V))(W:ℕ):ℝ:=
 rq (aw S W).card/rq (Fi V)
lemma lz(S:Fn (Eu V))(W:ℕ)
  (hi:i≤ m)(hm:m≤Fi V)(x:aa V i):
  aL.dq (a5 S W m) x≤dZ S W m:=by
 have h:=aL.cC hi hm (a5 S W m) x
 rw[a1,Fintype.card_coe]at h
 exact h
lemma cJ(S:Fn (Eu V))(W:ℕ)
  (hi:i≤ m)(hm:m≤Fi V)(hn:1<Fi V)(x:aa V i):
  aL.dq (a5 S W m) x≤
   (Fi V:ℝ)^((m:ℝ)-aq S W):=
 (lz S W hi hm x).trans
   (fx.cJ _ _ _ hn (card_pos.mpr ⟨1,one_mem S W⟩))
lemma o2(x:aa V i)(j:i6 S W m)
  (hj:aL.aG (a5 S W m) x j≠0):j.2.2.2.1≠j.2.2.2.2:=by
 intro he
 exact hj (if_pos he)
lemma o3(x:aa V i)(j:i6 S W m)
  (hj:aL.aG (a5 S W m) x j≠0):
  (ar (bD.cI (a6 S W) x j)).card+i=
    (ar (j.2.2.2.2.val⁻¹*j.2.2.2.1.val)).card:=by
 rw[←eU]
 exact bD.qe (a6 S W) (a5 S W m) (j3 S W m) x j hj
lemma lA{F:ℕ}
  (hs:∀g∈S,g⁻¹∈S)
  (hF:∀g∈aw S (2*W),g≠1→(ar g).card≤F)
  (x:aa V i)(j:i6 S W m)
  (hj:aL.aG (a5 S W m) x j≠0):
  (ar (bD.cI (a6 S W) x j)).card≤F-i:=by
 have he:=o3 x j hj
 have hn:j.2.2.2.2.val⁻¹*j.2.2.2.1.val≠1:=
  fun h=>o2 x j hj (Subtype.ext (inv_mul_eq_one.mp h).symm)
 have hb:=hF _ (cy hs j.2.2.2.1.property j.2.2.2.2.property) hn
 omega
lemma vr(hs:∀g∈S,g⁻¹∈S)(h:bY S W)
  (x:aa V i)(j:i6 S W m)
  (hj:aL.aG (a5 S W m) x j≠0):
  100*(ar (bD.cI (a6 S W) x j)).card<
   49*(Fi V-i):=by
 have he:=o3 x j hj
 have hb:=tc hs h _ _ (o2 x j hj)
 omega
lemma aS(S:Fn (Eu V))(W m:ℕ)
  (x:aa V i)(z t:Fin s↪↥(ak x)):
  bD.bq s i (a6 S W) (a5 S W m)
   (a4 x,aN.bR x z,aN.bR x t)=
  bn.kernel (aL.dq (a5 S W m) x)
   (aL.aG (a5 S W m) x)
   (bD.cI (a6 S W) x) z t:=
 bD.aS (a6 S W) (a5 S W m) (j3 S W m) x z t
def n5(s:ℕ)(hs:∀g∈S,g⁻¹∈S)(h:bY S W)
  (hi:i≤ m)(hm:m≤Fi V):
  dr.wK (i6 S W m)
   (bD.bq s i (a6 S W) (a5 S W m)) (dZ S W m) where
 dq:=aL.dq (a5 S W m)
 cC:=lz S W hi hm
 f6:=bD.cI (a6 S W)
 aG:=aL.aG (a5 S W m)
 aK:=aL.aK (a5 S W m)
 bH:=aL.bH hi hm (a5 S W m)
 vr x j hj:=by
  have hb:=vr hs h x j hj
  omega
 aS:=aS S W m
end
end af
end
section
namespace b6
open Finset aj af
noncomputable section
variable{V:Type*}[Ft V][De V]{m s:ℕ}(S:Fn (Eu V))(W:ℕ)(Q:ay V m)
def fv:Fn (aa V m):=univ.image (a5 S W m Q)
def tg(l:aa V m):Fn ↥(aw S W):=
 univ.filter (fun b=>a5 S W m Q b=l)
abbrev ba (Q:ay V m):=
 aI.a0 (a5 S W m) (ah ↥(aw S W)) Q
lemma uv:(1:ℝ)/(aw S W).card≠0:=
 div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (card_pos.mpr ⟨1,one_mem S W⟩).ne')
lemma jP(l:aa V m)(b:↥(aw S W)):
  ba S W Q l b=
   if a5 S W m Q b=l then(1:ℝ)/(aw S W).card else 0:=by
 simp only[ba,aI.a0,ah,Fintype.card_coe,one_div]
lemma qi(l:aa V m):
  (∑b,ba S W Q l b)=(tg S W Q l).card*((1:ℝ)/(aw S W).card):=by
 simp only[jP,←sum_filter,sum_const,nsmul_eq_mul,tg]
lemma support:
  (univ.filter fun l=>(∑b,ba S W Q l b)≠0)=fv S W Q:=by
 ext l
 simp only[mem_filter,mem_univ,true_and,qi,mul_ne_zero_iff,
  and_iff_left (uv S W),Nat.cast_ne_zero,←Nat.pos_iff_ne_zero,card_pos]
 simp[Finset.Nonempty,tg,fv]
def dq:ℝ:=∑l,∑b,ba S W Q l b*ba S W Q l b/(∑k,ba S W Q l k)
lemma cC:dq S W Q=((fv S W Q).card:ℝ)/(aw S W).card:=by
 have hv (l:aa V m) (b:↥(aw S W)):
   ba S W Q l b=0∨ba S W Q l b=1/(Fi ↥(aw S W):ℝ):=by
  rw[jP,Fintype.card_coe]
  split
  ·exact Or.inr rfl
  ·exact Or.inl rfl
 rw[dq,aV.gZ (ba S W Q) hv,support,Fintype.card_coe]
lemma o4:dq S W Q≤dZ S W m:=by
 rw[cC,dZ,←a1]
 exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (AP _)
lemma o5(hn:1<Fi V):
  dq S W Q≤(Fi V:ℝ)^((m:ℝ)-aq S W):=
 (o4 S W Q).trans
   (fx.cJ _ _ _ hn (card_pos.mpr ⟨1,one_mem S W⟩))
end
end b6
end
section
namespace i7
lemma uw(D J i s:ℕ)(L η α:ℝ)(hL:1≤L)(ha:0<α)
  (he:100000*α=η)(th:η≤1/2)(hA:100*L≤α*D)
  (hJ:D≤J)(ye:2*J≤3*D)(hi:i≤J)
  (hs:⌊α*D/L⌋₊≤ s)(nk:s≤2*⌊α*D/L⌋₊):
  let m:=J+⌊η*D/2⌋₊
  i≤ m∧0< m∧m≤2*D∧1000*(α*D)≤D∧
   32000*(α*D)≤((m-i:ℕ):ℝ)∧1≤ s∧100*s≤D∧
   (s:ℝ)*L≤2*(α*D)∧α*D≤2*(s:ℝ)*L:=by
 intro m
 have wM:0<L:=by linarith only[hL]
 have we:0<η:=by linarith only[he,ha]
 have o1:η*D=100000*(α*D):=by rw[←he,mul_assoc]
 have a7:200000*(α*D)≤D:=by
  linarith only[o1,AC th (AP (α:=ℝ) D)]
 have hD:0<D:=Nat.cast_pos.mp (show(0:ℝ)<D by linarith only[hL,hA,a7])
 have zf:J≤ m:=Nat.le_add_right _ _
 have p8:=hi.trans zf
 have ec:1≤ s:=by
  apply le_trans _ hs
  apply Nat.le_floor
  rw[Nat.cast_one,le_div_iff₀ wM]
  linarith only[hA,hL]
 have zg:(s:ℝ)*L≤2*(α*D):=by
  have yf:(s:ℝ)≤2*(⌊α*D/L⌋₊:ℝ):=by exact_mod_cast nk
  have dL:=(le_div_iff₀ wM).mp (Nat.floor_le (show 0≤α*D/L by positivity))
  linarith only[dL,AC yf wM.le]
 refine⟨p8,hD.trans_le (hJ.trans zf), ?_, ?_, ?_,ec, ?_,zg, ?_⟩
 ·have z3:2*(J:ℝ)≤3*D:=by exact_mod_cast ye
  have dL:=Nat.floor_le (show 0≤η*D/2 by positivity)
  have vu:(J:ℝ)+(⌊η*D/2⌋₊:ℝ)≤2*D:=by
   linarith only[z3,dL,o1,a7,AP (α:=ℝ) D]
  exact_mod_cast vu
 ·linarith only[a7,hA,hL]
 ·rw[Nat.cast_sub p8]
  unfold m
  rw[Nat.cast_add]
  have z4:(i:ℝ)≤J:=Nat.cast_le.mpr hi
  linarith only[z4,Nat.lt_floor_add_one (η*D/2),o1,hA,hL]
 ·have vu:100*(s:ℝ)≤D:=by
   linarith only[zg,a7,hL,hA,
    AE hL (AP (α:=ℝ) s)]
  exact_mod_cast vu
 ·have z5:(⌊α*D/L⌋₊:ℝ)≤ s:=Nat.cast_le.mpr hs
  have dL:=(div_lt_iff₀ wM).mp (Nat.lt_floor_add_one (α*D/L))
  linarith only[dL,AC z5 wM.le,hA,hL]
end i7
end
section
namespace bz
open Finset aj
variable{V:Type*}[Ft V][De V]{D:ℕ}
def bP(D:ℕ)(σ:Eu V→ℝ):Prop:=
 ∀z:aa V D,(∑t:aa V D,
  |(∑ g : Eu V, if ab D g z = t then σ g else 0) -
    (Fi (aa V D):ℝ)⁻¹|)/2≤AB (-10*D)
noncomputable def f8(σ:Eu V→ℝ)(z t:aa V D):ℝ:=
 (∑g:Eu V,if ab D g z=t then σ g else 0) -
   (Fi (aa V D):ℝ)⁻¹
lemma qj(σ:Eu V→ℝ)(b0:∀g,σ g⁻¹=σ g)
  (z t:aa V D):f8 σ z t=f8 σ t z:=by
 unfold f8
 congr 1
 apply Fintype.sum_equiv (Equiv.inv _)
 intro g
 change(if ab D g z=t then σ g else 0)=
  (if ab D g⁻¹ t=z then σ g⁻¹ else 0)
 have he:ab D g z=t↔ab D g⁻¹ t=z:=by
  constructor
  ·intro e
   rw[←e,←aQ,inv_mul_cancel,bc]
  ·intro e
   rw[←e,←aQ,mul_inv_cancel,bc]
 simp only[he,b0]
lemma kD(σ:Eu V→ℝ)(u:aT (aa V D))
  (hu:(∑t,u t)=0)(z:aa V D):
  bm σ (ab D) u z=∑t,f8 σ z t*u t:=by
 rw[bZ]
 unfold f8
 simp only[sub_mul,sum_sub_distrib,←mul_sum,hu,mul_zero,sub_zero]
 simp only[sum_mul]
 rw[sum_comm]
 apply sum_congr rfl
 intro g _
 simp[ite_mul]
lemma vv{X:Type*}[Ft X](a v:X→ℝ)
  {r:ℝ}(hr:(∑t, |a t|)≤r):
  (∑t,a t*v t)^2≤r*∑t, |a t| *(v t)^2:=by
 have sZ:=sum_mul_sq_le_sq_mul_sq univ
  (fun t=>Real.sqrt |a t|) (fun t=>Real.sqrt |a t| * |v t|)
 have he (t:X):Real.sqrt |a t| *(Real.sqrt |a t| * |v t|)= |a t*v t| :=by
  rw[←mul_assoc,←sq,Real.sq_sqrt (abs_nonneg _),abs_mul]
 simp only[he,mul_pow,Real.sq_sqrt (abs_nonneg _),sq_abs]at sZ
 calc
  _= |∑t,a t*v t|^2:=(sq_abs _).symm
  _≤(∑t, |a t*v t|)^2:=pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs _ _) _
  _≤(∑t, |a t|)*∑t, |a t| *(v t)^2:=sZ
  _≤_:=AC hr
   (sum_nonneg fun _ _=>mul_nonneg (abs_nonneg _) (sq_nonneg _))
lemma iY{X:Type*}[Ft X](u:aT X):
  ‖u‖ ^2=∑t,(u t)^2:=by
 rw[←real_inner_self_eq_norm_sq,PiLp.inner_apply]
 simp only[Real.inner_apply,sq]
lemma lB(σ:Eu V→ℝ)(b0:∀g,σ g⁻¹=σ g)
  (h:bP D σ)(u:aT (aa V D))(hu:(∑x,u x)=0):
  ‖bm σ (ab D) u‖ ≤(2*AB (-10*D))* ‖u‖ :=by
 let r:=2*AB (-10*D)
 have hr:0≤r:=mul_nonneg (by norm_num) (Real.exp_pos _).le
 have jL (z:aa V D):(∑t, |f8 σ z t|)≤r:=by
  unfold f8 r
  rw[mul_comm]
  exact(div_le_iff₀ (by norm_num:(0:ℝ)<2)).mp (h z)
 have yg (t:aa V D):(∑z, |f8 σ z t|)≤r:=by
  simp_rw[fun z=>qj σ b0 z t]
  exact jL t
 apply(sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp
 rw[iY,mul_pow,iY]
 calc
  _≤∑z,r*∑t, |f8 σ z t| *(u t)^2:=by
   apply sum_le_sum
   intro z _
   rw[kD σ u hu]
   exact vv (f8 σ z) (fun t=>u t) (jL z)
  _=r*∑t,(∑z, |f8 σ z t|)*(u t)^2:=by
   rw[←mul_sum,sum_comm]
   simp only[sum_mul]
  _≤r*∑t,r*(u t)^2:=
   AE
    (sum_le_sum fun t _=>AC (yg t) (sq_nonneg _)) hr
  _=_:=by rw[←mul_sum,←mul_assoc,←sq]
end bz
end
section
open Finset aj bb ai aC
namespace af
noncomputable section
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{W i m s D:ℕ}
def cK(S:Fn (Eu V))(W i s:ℕ)
  (σ:Eu V→ℝ)(dD:∀g,0≤σ g)(bV:∑g,σ g=1):=
 aX.bm i s (a6 S W) σ (ah _) dD bV
  (fun _=>inv_nonneg.mpr (AP _)) aR
def tv(μ:aa V i→(Fin s→V)→ℝ):ℝ:=
 (∑x, |(∑z,μ x z)-(Fi (aa V i):ℝ)⁻¹|)/2
lemma bg (S : Fn (Eu V)) (W i s : ℕ)
  (σ:Eu V→ℝ)(dD:∀g,0≤σ g)(bV:∑g,σ g=1)
  (f:aa V i→(Fin s→V)→ℝ)(x:aa V i)(z:Fin s→V):
  (cK S W i s σ dD bV).bg f x z=
    ∑h,σ h*((∑a:↥(aw S W),
     f (ab i (h.trans a.val) x) (a3 (Fin s) (h.trans a.val) z))/
          (aw S W).card):=by
 unfold cb.bg
 rw[Fintype.sum_prod_type]
 apply sum_congr rfl
 intro h _
 simp only[cK,aX.bm,aX.jN,a6,ah,
  Fintype.card_coe,div_eq_mul_inv,sum_mul,mul_sum]
 apply sum_congr rfl
 intro a _
 ring
lemma fe(g2:∀g∈S,g⁻¹∈S)(h:bY S W)
  (hi:i≤ m)(hm:m≤Fi V)(hs:2*s≤D)(hn:D≤Fi V)
  (σ:Eu V→ℝ)(dD:∀g,0≤σ g)
  (bV:∑g,σ g=1)(b0:∀g,σ g⁻¹=σ g){ξ:ℝ}(gv:0≤ξ)
  (bS:∀u:aT (aa V D),(∑x,u x)=0→
    ‖bm σ (ab D) u‖ ≤ξ* ‖u‖)
  (p δ r:ℝ)(iW:0<δ)(hr:0≤r)
  (cY:dZ S W m+(4/5:ℝ)^s+δ≤r^2)
  (eu:(max ξ (beta m i (D-2*s)))^2*(Fi V:ℝ)^s≤p*δ^2)
  (bh:100*s≤Fi V-i)
  (q:ℕ){f:aa V i→(Fin s→V)→ℝ}(hf:cb.aY (aD aA) f)
  (eR:∀x z, |f x z| ≤1)
  (μ:aa V i→(Fin s→V)→ℝ)(oT:∀x z,0≤μ x z)
  (ek:(∑x,∑z,μ x z)=1):
  (∑x,∑z,μ x z* |((cK S W i s σ dD bV).bg^[q] f) x z|)≤
    tv μ+(q:ℝ)*p+r^q*Real.sqrt ((Fi V:ℝ)^s):=by
 have hc:0<Fi (aa V i):=by
  rw[a1,Nat.descFactorial_pos]
  exact hi.trans hm
 have ks:(∑_x:aa V i,(Fi (aa V i):ℝ)⁻¹)=1:=by
  rw[sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
 exact aI.fe hi hm hs hn σ dD bV b0 gv bS (a6 S W)
  (ah _) (fun _=>inv_nonneg.mpr (AP _)) aR
  (a5 S W m) (j3 S W m) _ p δ _ r (by positivity) ks iW hr cY eu
  (dr.oX (M:=aV.bq s (a6 S W)
    (aI.a0 (a5 S W m) (ah _))) (n5 s g2 h hi hm))
  bh q hf eR μ oT ek
lemma lC (g2:∀g∈S,g⁻¹∈S)(h:bY S W)
  {J:ℕ}(η α:ℝ)(ha:0<α)(he:100000*α=η)(th:η≤1/2)
  (hn:1<Fi V)(aW:1≤rq (Fi V))
  (dM:3*D≤Fi V)(hD:100*rq (Fi V)≤α*D)
  (hJ:D≤J)(fh:(J:ℝ)≤(1+α/1000)*D)
  (i5:(J:ℝ)≤(1-η)*aq S W)(hi:i≤J)
  (hs:⌊α*D/rq (Fi V)⌋₊≤ s)
  (nk:s≤2*⌊α*D/rq (Fi V)⌋₊)
  (σ:Eu V→ℝ)(dD:∀g,0≤σ g)
  (bV:∑g,σ g=1)(b0:∀g,σ g⁻¹=σ g)
  (bS:bz.bP D σ)
  {f:aa V i→(Fin s→V)→ℝ}(hf:cb.aY (aD aA) f)
  (eR:∀x z, |f x z| ≤1)
  (μ:aa V i→(Fin s→V)→ℝ)(oT:∀x z,0≤μ x z)
  (ek:(∑x,∑z,μ x z)=1):
  let q:=⌈100000*rq (Fi V)⌉₊
  (∑x,∑z,μ x z* |((cK S W i s σ dD bV).bg^[q] f) x z|)≤
    tv μ+AB (-50*(α*D)):=by
 intro q
 let m:=J+⌊η*D/2⌋₊
 have we:0≤η:=by linarith only[he,ha]
 have ye:2*J≤3*D:=by
  have kq:=AC
   (show 1+α/1000≤(3:ℝ)/2 by linarith only[he,th]) (AP (α:=ℝ) D)
  have h':2*(J:ℝ)≤3*D:=by linarith only[fh,kq]
  exact_mod_cast h'
 obtain⟨p8,_,hm,_,_,_,hsD,_,_⟩:=
  i7.uw D J i s _ η α aW ha he th hD hJ ye hi hs nk
 change i≤ m at p8
 change m≤2*D at hm
 obtain⟨cY,eu,s5⟩:=fx.n4 (Fi V) m i D J s q
  (aw S W).card η α hn (card_pos.mpr ⟨1,one_mem S W⟩) aW we
  (by linarith only[th]) he hD hJ fh i5 rfl hi hs nk rfl
 have hb:=fe g2 h p8 (by omega) (by omega:2*s≤D) (by omega)
  σ dD bV b0 (by positivity:0≤2*AB (-10*D)) (bz.lB σ b0 bS)
  (AB (-100*(α*D))) (AB (-100*(α*D))) (AB (-(s:ℝ)/20))
  (Real.exp_pos _) (Real.exp_pos _).le cY eu (by omega) q hf eR μ oT ek
 rw[add_assoc]at hb
 exact hb.trans (add_le_add le_rfl s5)
end
end af
end
section
namespace aV
open Finset aj
variable{V A L:Type*}[Ft V][De V][Ft A][Ft L]{m s:ℕ}
lemma o6(w v:L→A→ℝ)(hw:∀l b,0≤w l b)
  (bV:(∑l,∑b,w l b)=1):
  (∑l,∑b,w l b*v l b)^2≤∑l,∑b,w l b*(v l b)^2:=by
 let M:=∑l,∑b,w l b*v l b
 have hv:0≤∑l,∑b,
   (w l b*(v l b)^2-(2*M)*(w l b*v l b)+M^2*w l b):=by
  apply sum_nonneg
  intro l _
  apply sum_nonneg
  intro b _
  convert mul_nonneg (hw l b) (sq_nonneg (v l b-M))using 1
  ring
 simp only[sum_add_distrib,sum_sub_distrib,←mul_sum,bV]at hv
 unfold M at hv
 linarith only[hv]
noncomputable def d7(a:A→Eu V)(w:A→ℝ)
  (z y:aa V s):ℝ:=
 ∑b,if ab s (a b) z=y then w b else 0
omit [Ft V]in
lemma mK(a:A→Eu V)(u:ay V m→L→A→ℝ)
  (Q:ay V m)(z t:aa V s):
  bq s a u (Q,z,t)=
   ∑l,∑b,u Q l b*(d7 a (u Q l) z (ab s (a b) t)/∑c,u Q l c):=by
 rw[cH]
 apply sum_congr rfl
 intro l _
 rw[sum_comm]
 apply sum_congr rfl
 intro b _
 unfold d7
 rw[←mul_div_assoc,mul_sum,sum_div]
 apply sum_congr rfl
 intro c _
 split
 ·rw[mul_comm]
 ·simp
lemma rM(a:A→Eu V)(w:A→ℝ)(z:aa V s):
  (∑y,d7 a w z y^2)=∑b,w b*d7 a w z (ab s (a b) z):=by
 calc
  _=∑y,∑b,(if ab s (a b) z=y then w b else 0)*d7 a w z y:=by
   apply sum_congr rfl
   intro y _
   rw[←sum_mul,pow_two]
   rfl
  _=_:=by
   rw[sum_comm]
   apply sum_congr rfl
   intro b _
   simp[ite_mul]
lemma gR(a:A→Eu V)(w:A→ℝ)(z:aa V s):
  (∑b,w b*∑t,(d7 a w z (ab s (a b) t)/∑c,w c)^2)=
    ∑b,w b*(d7 a w z (ab s (a b) z)/∑c,w c):=by
 have he (b:A):(∑t,(d7 a w z (ab s (a b) t)/∑c,w c)^2)=
   ∑y,(d7 a w z y/∑c,w c)^2:=
  Equiv.sum_comp (ab s (a b)) (fun y=>(d7 a w z y/∑c,w c)^2)
 simp only[he,←sum_mul]
 simp only[div_pow,←mul_div_assoc,←sum_div]
 rw[rM]
 by_cases h:(∑c,w c)=0
 ·simp[h]
 ·rw[pow_two,mul_div_mul_left _ _ h]
lemma lD (s : ℕ) (a : A → Eu V) (u : ay V m → L → A → ℝ)
  (hu:∀Q l b,0≤u Q l b)(h1:∀Q,∑l,∑b,u Q l b=1)
  (Q:ay V m)(z:aa V s):
  (∑t,bq s a u (Q,z,t)^2)≤bq s a u (Q,z,z):=by
 simp only[mK]
 calc
  _≤∑t,∑l,∑b,u Q l b*
          (d7 a (u Q l) z (ab s (a b) t)/∑c,u Q l c)^2:=by
   apply sum_le_sum
   intro t _
   exact o6 (u Q) (fun l b=>
    d7 a (u Q l) z (ab s (a b) t)/∑c,u Q l c) (hu Q) (h1 Q)
  _=_:=by
   rw[sum_comm]
   apply sum_congr rfl
   intro l _
   rw[sum_comm]
   simp only[←mul_sum]
   exact gR a (u Q l) z
lemma qk(s:ℕ)(a:A→Eu V)(u:ay V m→L→A→ℝ)
  (hu:∀Q l b,0≤u Q l b)(h1:∀Q,∑l,∑b,u Q l b=1)
  (Q:ay V m):
  (∑z,∑t,bq s a u (Q,z,t)^2)≤∑z,bq s a u (Q,z,z):=
 sum_le_sum fun z _=>lD s a u hu h1 Q z
end aV
end
section
namespace af
open Finset aj a9
variable{V:Type*}[Ft V][De V]{m F:ℕ}{S:Fn (Eu V)}{W:ℕ}
def bF(z:V):aa V 1:=
 ⟨fun _=>z,fun _ _ _=>Subsingleton.elim _ _⟩
lemma ql(hs:∀g∈S,g⁻¹∈S)
  (hF:∀g∈aw S (2*W),g≠1→(al.ar g).card≤F)
  (b c:↥(aw S W))(p:ℝ)(hp:0≤p):
  (∑z:V,if ab 1 b.val (bF z)=ab 1 c.val (bF z)
    then p else 0)≤(F:ℝ)*p+if b=c then(Fi V:ℝ)*p else 0:=by
 have yh:(univ.filter (fun z:V=>
   ab 1 b.val (bF z)=ab 1 c.val (bF z)))=
   cz b.val c.val:=by
  ext z
  rw[mem_filter,and_iff_right (mem_univ _),bx]
  exact⟨fun he=>congrArg (fun t:aa V 1=>t 0) he,
   fun he=>Fu fun _=>he⟩
 rw[←sum_filter,yh,sum_const,nsmul_eq_mul]
 by_cases he:b=c
 ·rw[if_pos he]
  exact le_trans (AC (Nat.cast_le.mpr (card_le_univ _)) hp)
   (le_add_of_nonneg_left (mul_nonneg (AP _) hp))
 ·have dA:c.val⁻¹*b.val≠1:=
   fun h=>he (Subtype.ext (inv_mul_eq_one.mp h).symm)
  rw[if_neg he,add_zero,eU]
  exact AC
   (Nat.cast_le.mpr (hF _ (cy hs b.property c.property) dA)) hp
lemma mL(Q:ay V m)(hs:∀g∈S,g⁻¹∈S)
  (hF:∀g∈aw S (2*W),g≠1→(al.ar g).card≤F):
  (∑z:V,aV.bq 1 (a6 S W)
    (aI.a0 (a5 S W m) (ah _)) (Q,bF z,bF z))≤
      (F:ℝ)+(Fi V:ℝ)*b6.dq S W Q:=by
 let u:=b6.ba S W Q
 let p (l:aa V m) (b c:↥(aw S W)):=u l b*u l c/(∑k,u l k)
 have hu (l:aa V m) (b:↥(aw S W)):0≤u l b:=by
  unfold u
  rw[b6.jP]
  split
  ·exact div_nonneg zero_le_one (AP _)
  ·exact le_rfl
 have hp (l:aa V m) (b c:↥(aw S W)):0≤p l b c:=
  div_nonneg (mul_nonneg (hu l b) (hu l c)) (sum_nonneg fun k _=>hu l k)
 have ht:(∑l,∑b,∑c,p l b c)=1:=by
  simp only[p,aV.iv]
  rw[sum_comm]
  simp only[u,b6.ba,aI.a0,sum_ite_eq,
   mem_univ,↓reduceIte,aR]
 calc
  _≤∑l,∑b,∑c,((F:ℝ)*p l b c+
    if b=c then(Fi V:ℝ)*p l b c else 0):=by
   simp only[aV.cH]
   rw[sum_comm]
   refine sum_le_sum fun l _=> ?_
   rw[sum_comm]
   refine sum_le_sum fun b _=> ?_
   rw[sum_comm]
   exact sum_le_sum fun c _=>ql hs hF b c _ (hp l b c)
  _=_:=by
   simp only[sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte,←mul_sum,ht,mul_one]
   rfl
lemma o7(Q:ay V m)(hs:∀g∈S,g⁻¹∈S)
  (hn:1<Fi V)
  (hF:∀g∈aw S (2*W),g≠1→(al.ar g).card≤F):
  (∑z:V,aV.bq 1 (a6 S W)
    (aI.a0 (a5 S W m) (ah _)) (Q,bF z,bF z))≤
      (F:ℝ)+(Fi V:ℝ)^((1:ℝ)+m-aq S W):=by
 have dS:0<(Fi V:ℝ):=Nat.cast_pos.mpr (by omega)
 rw[add_sub_assoc,Real.rpow_add dS,Real.rpow_one]
 exact(mL Q hs hF).trans (add_le_add le_rfl
  (AE (b6.o5 S W Q hn) dS.le))
end af
end
end ag
namespace ag
section
open Finset al bL
namespace i8
noncomputable section
variable{V Ω:Type*}[Ft V][De V][Ft Ω]
def ti(w:Eu V)(f:V→ℝ)(x:V):ℝ:=
 (∑h:Eu V,f (h.symm (w (h x))))/(Fi (Eu V):ℝ)
def fy(w:Eu V):ℝ:=
 ((ar w).card-1:ℝ)/((Fi V:ℝ)-1)
omit [Ft V]in
lemma mM(x:V):fc (fun h:Eu V=>h x):=by
 intro y z
 let p:=Equiv.swap y z
 let e:Eu (Eu V):=
  { toFun h := h.trans p
    invFun h:=h.trans p.symm
    left_inv:=by intro h;ext;simp
    right_inv:=by intro h;ext;simp}
 refine⟨e,fun h=> ?_⟩
 change h x=y↔p (h x)=z
 rw[←p.injective.eq_iff (a:=h x) (b:=y),show p y=z by simp[p]]
lemma nW(hn:2≤Fi V)(w:Eu V)
  (f:V→ℝ)(hf:(∑x,f x)=0)(x:V):
  ti w f x=fy w*f x:=by
 let u (h:Eu V):=h.symm (w (h x))
 let μ (t:V):=∑h,if u h=t then(1:ℝ)else 0
 let N:=(Fi V:ℝ)
 let H:=(Fi (Eu V):ℝ)
 let b:=((ar w).card:ℝ)
 have dS:(2:ℝ)≤N:=by unfold N;exact_mod_cast hn
 have nn:0<N:=by linarith
 have hd:μ x=H*(b/N):=by
  have h:=cS (mM x) (fun t=>if w t=t then(1:ℝ)else 0)
  have hb:(∑t,if w t=t then(1:ℝ)else 0)=b:=by
   rw[←sum_filter,sum_const,nsmul_eq_mul,mul_one]
   rfl
  rw[hb]at h
  simpa only[μ,u,Equiv.symm_apply_eq]using h
 let:Nontrivial V:=Fintype.one_lt_card_iff_nontrivial.mp hn
 obtain⟨y,hy⟩:=exists_ne x
 let K:=μ y
 have yi (t:V) (ht:t≠x):μ t=K:=by
  let p:=Equiv.swap y t
  have hx:p x=x:=Equiv.swap_apply_of_ne_of_ne hy.symm ht.symm
  let e:Eu (Eu V):=
   { toFun h := p.symm.trans h
     invFun h:=p.trans h
     left_inv:=by intro h;ext;simp
     right_inv:=by intro h;ext;simp}
  have hu (h:Eu V):u (e h)=p (u h):=by
   change p (h.symm (w (h (p.symm x))))=p (u h)
   rw[show p.symm x=x from p.symm_apply_eq.mpr hx.symm]
  unfold K μ
  rw[←Equiv.sum_comp e (fun h=>if u h=t then(1:ℝ)else 0)]
  apply sum_congr rfl
  intro h _
  have he:p (u h)=t↔u h=y:=by
   have hh:=p.injective.eq_iff (a:=u h) (b:=y)
   rw[show p y=t by simp[p]]at hh
   exact hh
  simp only[hu,he]
 have dg (g:V→ℝ):
   (∑h,g (u h))=(μ x-K)*g x+K*∑t,g t:=by
  calc
   _=∑h,∑t,(if u h=t then(1:ℝ)else 0)*g t:=by simp
   _=∑t,μ t*g t:=by rw[sum_comm];simp only[μ,sum_mul]
   _=∑t,((if x=t then μ x-K else 0)+K)*g t:=by
    apply sum_congr rfl
    intro t _
    by_cases ht:t=x
    ·simp[ht]
    ·simp[Ne.symm ht,yi t ht]
   _=_:=by simp[add_mul,sum_add_distrib,ite_mul,mul_sum]
 have bC:H=μ x-K+K*N:=by
  simpa only[sum_const,card_univ,nsmul_eq_mul,mul_one]using dg (fun _=>1)
 have hh:H≠0:=by unfold H;positivity
 have hc:(μ x-K)/H=(b-1)/(N-1):=by
  have b4:μ x*N=H*b:=by
   rw[hd,mul_assoc,div_mul_cancel₀ _ nn.ne']
  apply(div_eq_div_iff hh (by linarith:N-1≠0)).mpr
  linarith
 change(∑h,f (u h))/H=(b-1)/(N-1)*f x
 rw[dg,hf,mul_zero,add_zero,mul_div_right_comm,hc]
lemma rN(hn:2≤Fi V)(w:Eu V)
  (F:ℕ)(hF:(ar w).card≤F):
  |fy w| ≤(F+1:ℝ)/((Fi V:ℝ)-1):=by
 have dS:(2:ℝ)≤Fi V:=by exact_mod_cast hn
 have uX:((ar w).card:ℝ)≤F:=by exact_mod_cast hF
 have hN:0≤(Fi V:ℝ)-1:=by linarith
 rw[fy,abs_div,abs_of_nonneg hN]
 apply div_le_div_of_nonneg_right _ hN
 rw[abs_le]
 constructor<;>linarith[AP (α:=ℝ) (ar w).card]
def n6(d:ℝ)(b:Ω→ℝ)(w:Ω→Eu V)(f:V→ℝ)(x:V):=
 d*f x+∑j,b j*ti (w j) f x
lemma qm(hn:2≤Fi V)
  (d:ℝ)(b:Ω→ℝ)(w:Ω→Eu V)
  (f:V→ℝ)(hf:(∑x,f x)=0)(x:V):
  n6 d b w f x=(d+∑j,b j*fy (w j))*f x:=by
 simp only[n6,nW hn _ f hf,add_mul,sum_mul,mul_assoc]
lemma i9(hn:2≤Fi V)
  (d a:ℝ)(b:Ω→ℝ)(w:Ω→Eu V)(F:ℕ)
  (hd:0≤d)(ha:d≤a)(hb:∀j,0≤b j)(ht:∑j,b j≤1)
  (hF:∀j,b j≠0→(ar (w j)).card≤F):
  |d+∑j,b j*fy (w j)| ≤(F+1:ℝ)/((Fi V:ℝ)-1)+a:=by
 let C:=(F+1:ℝ)/((Fi V:ℝ)-1)
 have dS:(2:ℝ)≤Fi V:=by exact_mod_cast hn
 have hc:0≤C:=div_nonneg (by positivity) (by linarith)
 have dg: |∑j,b j*fy (w j)| ≤C:=calc
  _≤∑j, |b j*fy (w j)| :=abs_sum_le_sum_abs _ _
  _≤∑j,b j*C:=by
   apply sum_le_sum
   intro j _
   by_cases hj:b j=0
   ·simp[hj]
   rw[abs_mul,abs_of_nonneg (hb j)]
   exact AE (rN hn _ F (hF j hj)) (hb j)
  _≤C:=by rw[←sum_mul];exact mul_le_of_le_one_left hc ht
 rw[add_comm d]
 exact(abs_add_le _ _).trans (add_le_add dg ((abs_of_nonneg hd).le.trans ha))
open aj bn
lemma n7 (hn : 2 ≤ Fi V)
  (d:ℝ)(b:Ω→ℝ)(w:Ω→Eu V)
  (hi:∀h:Eu V,∀z t:aa V 1,
    kernel d b w (ab 1 h z) (ab 1 h t)=kernel d b w z t)
  (v:(Fin 1→V)→ℝ)(hv:(∑x:V,v (fun _=>x))=0)(z:aa V 1):
  (∑t:aa V 1,kernel d b w z t*v t)=
    (d+∑j,b j*fy (w j))*v z:=by
 let f (x:V):=v (fun _=>x)
 have yj (t:aa V 1):v t=f (t 0):=by
  apply congrArg v
  funext i
  exact congrArg t (Subsingleton.elim _ _)
 let T:=(∑t:aa V 1,kernel d b w z t*v t)
 have hr (h : Eu V) : T - d * v z =
   ∑j,b j*f (h.symm (w j (h (z 0)))):=by
  have he (j:Ω) (t:aa V 1):
    ab 1 (w j) (ab 1 h z) = ab 1 h t ↔
          (ab 1 h).symm (ab 1 (w j) (ab 1 h z))=t:=
   ((ab 1 h).symm_apply_eq).symm
  apply sub_eq_iff_eq_add'.mpr
  unfold T
  simp only[←hi h z]
  simp only[kernel,Equiv.apply_eq_iff_eq,he,add_mul,sum_add_distrib,
   sum_mul,ite_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]
  rw[sum_comm]
  simp only[sum_ite_eq,mem_univ,↓reduceIte,yj]
  rfl
 have hs:=sum_congr (s₁:=univ) rfl (fun h _=>hr h)
 rw[sum_const,card_univ,nsmul_eq_mul,sum_comm]at hs
 have cw:(Fi (Eu V):ℝ)≠0:=by positivity
 rw[yj z,←qm hn d b w f hv]
 unfold n6
 rw[←yj z]
 apply sub_eq_iff_eq_add'.mp
 apply mul_left_cancel₀ cw
 rw[show(∑t:aa V 1,kernel d b w z t*v t)=T from rfl,hs,mul_sum]
 apply sum_congr rfl
 intro j _
 rw[←mul_sum,ti,←mul_div_assoc,mul_div_cancel₀ _ cw]
lemma ja(hn:2≤Fi V)
  (d a:ℝ)(b:Ω→ℝ)(w:Ω→Eu V)(F:ℕ)
  (hd:0≤d)(ha:d≤a)(hb:∀j,0≤b j)(ht:∑j,b j≤1)
  (hF:∀j,b j≠0→(ar (w j)).card≤F)
  (hi:∀h:Eu V,∀z t:aa V 1,
    kernel d b w (ab 1 h z) (ab 1 h t)=kernel d b w z t)
  (v:(Fin 1→V)→ℝ)(hv:(∑x:V,v (fun _=>x))=0):
  |∑z:aa V 1,∑t:aa V 1,kernel d b w z t*(v z*v t)| ≤
   ((F+1:ℝ)/((Fi V:ℝ)-1)+a)*∑z:aa V 1,v z^2:=by
 have he (z:aa V 1):
   (∑t:aa V 1,kernel d b w z t*(v z*v t))=
     (d+∑j,b j*fy (w j))*v z^2:=by
  simp_rw[mul_left_comm (kernel d b w z _) (v z),←mul_sum,n7 hn d b w hi v hv]
  ring
 simp only[he,←mul_sum,abs_mul]
 have cw:0≤∑z:aa V 1,v z^2:=by positivity
 rw[abs_of_nonneg cw]
 exact AC (i9 hn d a b w F hd ha hb ht hF) cw
end
end i8
end
section
open Finset aj aC b3
namespace af
noncomputable section
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{W m s:ℕ}
def M(S:Fn (Eu V))(W m s:ℕ):=
 aV.bq s (a6 S W) (aI.a0 (a5 S W m) (ah _))
lemma aK(S:Fn (Eu V))(W m:ℕ)
  (Q:ay V m)(l:aa V m)(b:↥(aw S W)):
  0≤aI.a0 (a5 S W m) (ah _) Q l b:=by
 unfold aI.a0 ah
 split<;>positivity
lemma yk(S:Fn (Eu V))(W m:ℕ)(Q:ay V m):
  ∑l,∑b,aI.a0 (a5 S W m) (ah _) Q l b=1:=by
 rw[sum_comm]
 simp only[aI.a0,sum_ite_eq,mem_univ,↓reduceIte,aR]
lemma qn(S:Fn (Eu V))(W m s:ℕ)(hm:m≤Fi V)
  {C:ℝ}(h:∀Q:ay V m,(∑z,M S W m s (Q,z,z))≤C):
  d6 (M S W m s)≤C:=by
 unfold d6
 rw[div_le_iff₀ (bb.gx hm),←real_inner_self_eq_norm_sq,
  PiLp.inner_apply,Fintype.sum_prod_type]
 calc
  _≤∑_Q:ay V m,C:=by
   apply sum_le_sum
   intro Q _
   rw[Fintype.sum_prod_type]
   apply le_trans _ (h Q)
   simpa only[M,Real.inner_apply,pow_two]using
    aV.qk s (a6 S W) _ (aK S W m) (yk S W m) Q
  _=_:=by rw[sum_const,card_univ,nsmul_eq_mul,il,mul_comm]
def lE(V:Type*):V≃aa V 1 where
 toFun:=bF
 invFun z:=z 0
 left_inv _:=rfl
 right_inv z:=Fu fun i=>
  congrArg z (Subsingleton.elim (0:Fin 1) i)
lemma jb{F:ℕ}(hs:∀g∈S,g⁻¹∈S)
  (hn:1<Fi V)(hm:m≤Fi V)
  (hF:∀g∈aw S (2*W),g≠1→(al.ar g).card≤F):
  d6 (M S W m 1)≤(F:ℝ)+(Fi V:ℝ)^((1:ℝ)+m-aq S W):=by
 refine qn S W m 1 hm ?_
 intro Q
 rw[←Equiv.sum_comp (lE V) (fun z=>M S W m 1 (Q,z,z))]
 exact o7 Q hs hn hF
end
end af
end
section
open Finset aj aC ai
namespace af
noncomputable section
def dB:ℝ:=1/10^12
def aU:ℝ:=dB/10^5
lemma cZ(n D:ℕ)(hn:9≤n)
  (hD:(D:ℝ)≤(n:ℝ)^((1:ℝ)/1000)):3*D≤n:=by
 have dS:(9:ℝ)≤n:=by exact_mod_cast hn
 have kq:(D:ℝ)≤Real.sqrt n:=by
  rw[Real.sqrt_eq_rpow]
  exact hD.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
 have hs:(3:ℝ)≤Real.sqrt n:=by
  exact(Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
 have hu:3*(D:ℝ)≤n:=
  (mul_le_mul hs kq (by positivity) (by positivity)).trans_eq
    (Real.mul_self_sqrt (by positivity))
 exact_mod_cast hu
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{W i s D:ℕ}
lemma jc(g2:∀g∈S,g⁻¹∈S)(h:bY S W)
  {J:ℕ}(hn:9≤Fi V)
  (hD:(100/aU)*rq (Fi V)≤D)
  (hJ:D<J)(fh:(J:ℝ)≤(1+aU/1000)*D)
  (i5:(J:ℝ)≤(1-dB)*aq S W)(j7:(J:ℝ)≤(Fi V:ℝ)^((1:ℝ)/1000))
  (hi:i≤J)
  (hs:⌊aU*D/rq (Fi V)⌋₊≤ s)
  (nk:s≤2*⌊aU*D/rq (Fi V)⌋₊)
  (σ:Eu V→ℝ)(dD:∀g,0≤σ g)
  (bV:∑g,σ g=1)(b0:∀g,σ g⁻¹=σ g)
  (bS:bz.bP D σ)
  {f:aa V i→(Fin s→V)→ℝ}(hf:cb.aY (aD aA) f)
  (eR:∀x z, |f x z| ≤1)
  (μ:aa V i→(Fin s→V)→ℝ)(oT:∀x z,0≤μ x z)
  (ek:(∑x,∑z,μ x z)=1):
  let q:=⌈100000*rq (Fi V)⌉₊
  (∑x,∑z,μ x z* |((cK S W i s σ dD bV).bg^[q] f) x z|)≤
    tv μ+AB (-50*(aU*D)):=by
 have ha:0<aU:=by norm_num[aU,dB]
 have dS:(9:ℝ)≤Fi V:=by exact_mod_cast hn
 have aW:1≤rq (Fi V):=
  (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith[Real.exp_one_lt_three])
 have hd:100*rq (Fi V)≤aU*D:=by
  rw[div_mul_eq_mul_div,div_le_iff₀ ha]at hD
  rwa[mul_comm aU]
 have dM:=cZ _ D hn ((Nat.cast_le.mpr hJ.le).trans j7)
 exact lC g2 h dB aU ha (by norm_num[aU,dB]) (by norm_num[dB])
  (by omega) aW dM hd hJ.le fh i5 hi hs nk σ dD bV b0 bS hf eR μ oT ek
end
end af
end
section
open Finset aj aC al b3 ai
namespace af
noncomputable section
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{W i m F D:ℕ}
lemma fA(hs:∀g∈S,g⁻¹∈S)
  (hF:∀g∈aw S (2*W),g≠1→(ar g).card≤F)
  (hn:1<Fi V)(hm:m≤Fi V)(hT:(m:ℝ)<aq S W):
  m≤F:=by
 have dS:(1:ℝ)<Fi V:=by exact_mod_cast hn
 have hp:=Real.rpow_lt_rpow_of_exponent_lt dS hT
 have hB:0<(aw S W).card:=card_pos.mpr ⟨1,one_mem S W⟩
 rw[Real.rpow_natCast,aq,Real.rpow_def_of_pos (by positivity),
  mul_div_cancel₀ _ (Real.log_pos dS).ne',Real.exp_log (by positivity)]at hp
 have hc:(Fi V).descFactorial m<(aw S W).card:=
  (Nat.descFactorial_le_pow _ _).trans_lt (by exact_mod_cast hp)
 obtain⟨Q,hQ⟩:=powersetCard_nonempty.mpr (show m≤(univ:Fn V).card by simpa)
 let P:ay V m:=⟨Q,(mem_powersetCard.mp hQ).2⟩
 have wN:¬In (a5 S W m P):=by
  intro hi
  have he:=Fintype.card_le_of_injective _ hi
  rw[Fintype.card_coe,a1]at he
  exact hc.not_ge he
 unfold In at wN
 push Not at wN
 obtain⟨a,b,k3,dA⟩:=wN
 have dE:P.val⊆a9.cz a.val b.val:=
  fun v hv=>a9.bx.mpr ((nj P a b).mp k3 v hv)
 have he:=card_le_card dE
 rw[P.property,eU]at he
 exact he.trans (hF _ (cy hs a.property b.property)
  (fun h=>dA (Subtype.ext (inv_mul_eq_one.mp h).symm)))
def fB(S:Fn (Eu V))(W m i F:ℕ):=
 (((F-i : ℕ) : ℝ) + 1) / (((Fi V - i : ℕ) : ℝ) - 1)
   +(Fi V:ℝ)^((m:ℝ)-aq S W)
lemma j8(hs:∀g∈S,g⁻¹∈S)
  (hF:∀g∈aw S (2*W),g≠1→(ar g).card≤F)
  (hi:i≤ m)(hm:m≤Fi V)(hn:2≤Fi V-i)
  (x:aa V i)(v:(Fin 1→V)→ℝ)(hv:aD aA x v):
  d4 (block (a2 i (ah _) (M S W m 1)) (a4 x)) v≤
   fB S W m i F*ai.sq v:=by
 have hc:2≤Fi ↥(ao.ak x):=by rw[ao.card];exact hn
 have hf:(∑z:↥(ao.ak x),ao.cj x v (fun _=>z))=0:=by
  obtain⟨a⟩:=Fintype.card_pos_iff.mp (by omega:0<Fi ↥(ao.ak x))
  have hu (z:↥(ao.ak x)):
    Function.update (fun _:Fin 1=>a) 0 z=(fun _=>z):=by
   funext j
   rw[Subsingleton.elim j 0,Function.update_self]
  simpa only[hu]using ao.aD hv 0 (fun _=>a)
 have hk (u:Eu ↥(ao.ak x)) (z t:aa ↥(ao.ak x) 1):
   bn.kernel (aL.dq (a5 S W m) x)
    (aL.aG (a5 S W m) x) (bD.cI (a6 S W) x)
    (ab 1 u z) (ab 1 u t)=
   bn.kernel (aL.dq (a5 S W m) x)
    (aL.aG (a5 S W m) x) (bD.cI (a6 S W) x) z t:=by
  rw[←aS,←aS]
  exact aN.bu (M S W m 1) x u z t
 have h:=i8.ja hc _ _ _ _ (F-i)
  (aL.eM (a5 S W m) x) (cJ S W hi hm (by omega) x)
  (aL.aK _ _) (aL.bH hi hm _ x)
  (lA hs hF x) hk (ao.cj x v) hf
 rw[ao.card,ao.s6 hv]at h
 rw[aN.q7 _ x v hv]
 change(∑z,∑t,bD.bq 1 i (a6 S W) (a5 S W m)
   (a4 x,aN.bR x z,aN.bR x t)*
   (ao.cj x v z*ao.cj x v t))≤_
 simp only[aS]
 exact(le_abs_self _).trans h
end
end af
end
section
namespace ck
open Finset aj
noncomputable section
structure au(V:Type*)[Ft V][De V]where
 w:Eu V→ℝ
 aK:∀g,0≤w g
 bH:∑g,w g=1
namespace au
variable{V:Type*}[Ft V][De V]{p q:au V}{S:Fn (Eu V)}{R T i k:ℕ}{e:ℝ}
def E(p:au V)(f:Eu V→ℝ):ℝ:=∑g,p.w g*f g
def fR(V:Type*)[Ft V][De V]:au V where
 w:=ah _
 aK _:=inv_nonneg.mpr (AP _)
 bH:=aR
def ax(p:au V)(S:Fn (Eu V))(R:ℕ):Prop:=
 ∀g,p.w g≠0→ g∈af.aw S R
def eV(p:au V)(k:ℕ)(e:ℝ):Prop:=
 ∀x:aa V k,∀f:aa V k→ℝ,(∀y, |f y| ≤1)→
  |p.E (fun g=>f (ab k g x))-(fR V).E (fun g=>f (ab k g x))| ≤e
lemma ext(h:∀g,p.w g=q.w g):p=q:=by
 cases p
 cases q
 congr
 exact funext h
lemma c2(p:au V)(c:ℝ):p.E (fun _=>c)=c:=by
 rw[E,←sum_mul,p.bH,one_mul]
lemma j9(p:au V)(f g:Eu V→ℝ):
  p.E (fun h=>f h-g h)=p.E f-p.E g:=by
 simp only[E,mul_sub,sum_sub_distrib]
lemma q9(p:au V)(c:ℝ)(f:Eu V→ℝ):
  p.E (fun h=>c*f h)=c*p.E f:=by
 unfold E
 rw[mul_sum]
 exact sum_congr rfl fun h _=>mul_left_comm _ _ _
lemma lF(p:au V)(f:Eu V→ℝ){a:ℝ}
  (hf:∀g, |f g| ≤a): |p.E f| ≤a:=by
 unfold E
 refine(abs_sum_le_sum_abs _ _).trans ?_
 refine le_trans ?_ (p.c2 a).le
 refine sum_le_sum fun g _=> ?_
 rw[abs_mul,abs_of_nonneg (p.aK g)]
 exact AE (hf g) (p.aK g)
def bs (p q:au V):au V where
 w k:=∑h,q.w h*p.w (h⁻¹*k)
 aK _:=sum_nonneg fun h _=>mul_nonneg (q.aK h) (p.aK _)
 bH:=by
  rw[sum_comm]
  have dg (h:Eu V):∑k,p.w (h⁻¹*k)=1:=
   (Equiv.sum_comp (Equiv.mulLeft h⁻¹) p.w).trans p.bH
  simp only[←mul_sum,dg,mul_one,q.bH]
lemma c3(p q:au V)(f:Eu V→ℝ):
  (p.bs q).E f=p.E (fun g=>q.E (fun h=>f (h*g))):=by
 simp only[E,bs,sum_mul,mul_sum]
 rw[sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun g h=>
  p.w g*(q.w h*f (h*g)))]
 refine sum_congr rfl fun h _=> ?_
 symm
 apply Fintype.sum_equiv (Equiv.mulLeft h)
 intro g
 change p.w g*(q.w h*f (h*g))=q.w h*p.w (h⁻¹*(h*g))*f (h*g)
 rw[inv_mul_cancel_left]
 ac_rfl
lemma fC (p:au V):(fR V).bs p=fR V:=by
 apply ext
 intro g
 simp only[bs,fR,ah,←sum_mul,p.bH,one_mul]
lemma ax.bs (hp:p.ax S R)(hq:q.ax S T):
  (p.bs q).ax S (R+T):=by
 intro k hk
 by_contra h
 apply hk
 refine sum_eq_zero fun b _=> ?_
 by_cases hb:q.w b=0
 ·rw[hb,zero_mul]
 by_cases ha:p.w (b⁻¹*k)=0
 ·rw[ha,mul_zero]
 have hm:=af.mul_mem (hq b hb) (hp _ ha)
 rw[mul_inv_cancel_left,Nat.add_comm]at hm
 exact(h hm).elim
lemma eV.bs (hp:p.eV k e)(q:au V):(p.bs q).eV k e:=by
 intro x f hf
 rw[←fC q,c3,c3]
 simp only[aQ]
 exact hp x (fun y=>q.E (fun h=>f (ab k h y)))
  (fun _=>q.lF _ (fun _=>hf _))
lemma eV.fi(hp:p.eV k e)(hk:i≤k)(hn:k≤Fi V):
  p.eV i e:=by
 intro x f hf
 let yl:Fin i↪Fin k:=
  ⟨fun a=>⟨a.val,Nat.lt_of_lt_of_le a.isLt hk⟩,fun _ _ h=>Fin.ext (congrArg (fun t:Fin k=>t.val) h)⟩
 obtain⟨y⟩:Nonempty (aa V k):=
  Function.Embedding.nonempty_of_card_le (by rw[Fintype.card_fin];exact hn)
 obtain⟨b,hb⟩:=cR.extend (yl.trans y) x
 let z:=ab k b y
 have he (g:Eu V):yl.trans (ab k g z)=ab i g x:=
  Fu fun a=>congrArg g (hb a)
 have h:=hp z (fun t=>f (yl.trans t)) (fun _=>hf _)
 simpa only[he]using h
end au
end
end ck
end
section
namespace ck.au
open Finset aj
noncomputable section
variable{V:Type*}[Ft V][De V]{p q:au V}{S:Fn (Eu V)}{R k:ℕ}{e d:ℝ}
def an(p:au V)(x y:aa V k):ℝ:=
 ∑g,if ab k g x=y then p.w g else 0
lemma gF(p:au V)(x:aa V k)(f:aa V k→ℝ):
  p.E (fun g=>f (ab k g x))=∑y,p.an x y*f y:=by
 simp only[an,sum_mul,ite_mul,zero_mul]
 rw[sum_comm]
 simp only[sum_ite_eq,mem_univ,↓reduceIte,E]
lemma jQ(x:aa V k)(f:aa V k→ℝ):
  (fR V).E (fun g=>f (ab k g x))=
    ∑y,(Fi (aa V k):ℝ)⁻¹*f y:=by
 have hu:=bL.cS (bL.f3 x) f
 have hG:(Fi (Eu V):ℝ)≠0:=
  Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
 simp only[E,fR,ah,←mul_sum]
 change(Fi (Eu V):ℝ)⁻¹*
  (∑g,f (bL.c7 x g))=_
 rw[hu,inv_mul_cancel_left₀ hG,div_eq_inv_mul]
lemma n8(p:au V)(x:aa V k)(f:aa V k→ℝ):
  p.E (fun g=>f (ab k g x))-(fR V).E (fun g=>f (ab k g x))=
  ∑y,(p.an x y-(Fi (aa V k):ℝ)⁻¹)*f y:=by
 rw[gF,jQ,←sum_sub_distrib]
 exact sum_congr rfl fun y _=>(sub_mul _ _ _).symm
lemma gG(p:au V)(k:ℕ)(e:ℝ):
  p.eV k e↔∀x:aa V k,
   (∑y:aa V k, |(∑g:Eu V,if ab k g x=y then p.w g else 0) -
     (Fi (aa V k):ℝ)⁻¹|)≤e:=by
 constructor
 ·intro hp x
  let r (y:aa V k):=p.an x y-(Fi (aa V k):ℝ)⁻¹
  let f (y:aa V k):ℝ:=if 0≤r y then 1 else -1
  have hf (y:aa V k): |f y| ≤1:=by unfold f;split<;>simp
  have hr (y:aa V k):r y*f y= |r y| :=by
   unfold f
   split
   ·rename_i hy
    rw[abs_of_nonneg hy,mul_one]
   ·rename_i hy
    rw[abs_of_neg (lt_of_not_ge hy),mul_neg_one]
  have h:=hp x f hf
  rw[n8]at h
  change |∑y,r y*f y| ≤e at h
  simp only[hr]at h
  exact(le_abs_self _).trans h
 ·intro hp x f hf
  rw[n8]
  refine(abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hp x))
  refine sum_le_sum fun y _=> ?_
  rw[abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf y)
lemma eV.lr(hp:p.eV k e)(hd:0≤d)(x:aa V k)
  (f:aa V k→ℝ)(hf:∀y, |f y| ≤d):
  |p.E (fun g=>f (ab k g x))-(fR V).E (fun g=>f (ab k g x))| ≤e*d:=by
 rcases hd.eq_or_lt with hd | hd
 ·subst d
  have hz (y):f y=0:=abs_eq_zero.mp (le_antisymm (hf y) (abs_nonneg _))
  simp only[hz,c2,sub_self,abs_zero,mul_zero,le_rfl]
 ·have ra (y): |f y/d| ≤1:=by
   rw[abs_div,abs_of_pos hd,div_le_iff₀ hd,one_mul]
   exact hf y
  have h:=hp x (fun y=>f y/d) ra
  simp only[E,←mul_div_assoc,←sum_div,←sub_div,abs_div,abs_of_pos hd]at h
  exact(div_le_iff₀ hd).mp h
lemma eV.z6(hp:p.eV k e)(hq:q.eV k d)(hd:0≤d):
  (p.bs q).eV k (e*d):=by
 intro x f hf
 let c:=∑y,(Fi (aa V k):ℝ)⁻¹*f y
 let F (y:aa V k):=q.E (fun h=>f (ab k h y))
 have hF (y): |F y-c| ≤d:=by
  have h:=hq y f hf
  rw[jQ]at h
  exact h
 have h:=hp.lr hd x (fun y=>F y-c) hF
 rw[j9,j9,c2,c2,sub_sub_sub_cancel_right]at h
 rw[←fC q,c3,c3]
 simp only[aQ]
 exact h
def reverse(p:au V):au V where
 w g:=p.w g⁻¹
 aK _:=p.aK _
 bH:=(Equiv.sum_comp (Equiv.inv _) p.w).trans p.bH
lemma ax.reverse(hp:p.ax S R)(hs:∀g∈S,g⁻¹∈S):
  p.reverse.ax S R:=by
 intro g hg
 simpa only[inv_inv]using af.inv_mem hs (hp g⁻¹ hg)
lemma mN(p:au V)(g:Eu V):
  (p.bs p.reverse).w g⁻¹=(p.bs p.reverse).w g:=by
 apply Fintype.sum_equiv (Equiv.mulLeft g)
 intro h
 change p.w h⁻¹*p.w (h⁻¹*g⁻¹)=
  p.w (g*h)⁻¹*p.w ((g*h)⁻¹*g)
 rw[mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one,mul_comm]
lemma vw(hp:p.eV k e)(he:0≤e)(hb:p.ax S R)(l:ℕ):
  ∃q:au V,q.eV k (e^(l+1))∧q.ax S ((l+1)*R):=by
 induction l with
 | zero=>
  rw[zero_add,pow_one,one_mul]
  exact⟨p,hp,hb⟩
 | succ l ih=>
  obtain⟨q,hq,xP⟩:=ih
  rw[pow_succ,Nat.succ_mul]
  exact⟨q.bs p,hq.z6 hp he,xP.bs hb⟩
lemma fD(hs:∀g∈S,g⁻¹∈S)(hp:p.eV k e)(he:0≤e)
  (hb:p.ax S R)(l:ℕ)(hl:1≤l):
  ∃q:au V,q.eV k (e^l)∧q.ax S (2*l*R)∧∀g,q.w g⁻¹=q.w g:=by
 have h:=vw hp he hb (l-1)
 rw[Nat.sub_add_cancel hl]at h
 obtain⟨q,hq,xP⟩:=h
 rw[two_mul,add_mul]
 exact⟨q.bs q.reverse,hq.bs _,xP.bs (xP.reverse hs),mN q⟩
end
end ck.au
end
section
namespace ej
open af
noncomputable section
def gU(t:ℕ)(A:ℝ)(D:ℕ):ℕ→ℝ
 | 0=>2*AB (-10*D)
 | b+1=>4*(3:ℝ)^(2*t)*(gU t A D b+AB (-50*A))
lemma rO(t:ℕ):
  4*(3:ℝ)^(2*t)≤AB 1^(4*t+2):=by
 have rP:(2:ℝ)≤AB 1:=by linarith[Real.add_one_le_exp 1]
 calc
  _≤4*((2:ℝ)^2)^(2*t):=
   AE (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
  _=(2:ℝ)^(4*t+2):=by
   rw[←pow_mul,show 4*t+2=2+2*(2*t) by omega,pow_add]
   norm_num
  _≤_:=pow_le_pow_left₀ (by norm_num) rP _
lemma cv(t:ℕ)(A:ℝ)(D b:ℕ):0≤gU t A D b:=by
 induction b with
 | zero=>rw[gU];positivity
 | succ b ih=>rw[gU];positivity
lemma rQ (t : ℕ) (A : ℝ) (D b : ℕ) (ht : 1 ≤ t) (hD : 5 * A ≤ D) :
  gU t A D b≤AB (1+7*((b:ℝ)*t)-50*A):=by
 have rP:(2:ℝ)≤AB 1:=by linarith[Real.add_one_le_exp 1]
 have ka:(1:ℝ)≤t:=by exact_mod_cast ht
 induction b with
 | zero=>
  rw[gU]
  calc
   _≤AB 1*AB (-10*D):=
    AC rP (Real.exp_pos _).le
   _≤_:=by rw[←Real.exp_add,Real.exp_le_exp,Nat.cast_zero];linarith
 | succ b ih=>
  let X:=1+7*((b:ℝ)*t)-50*A
  have hx:AB (-50*A)≤AB X:=by
   rw[Real.exp_le_exp]
   unfold X
   linarith[show 0≤(b:ℝ)*t by positivity]
  have dg:gU t A D b+AB (-50*A)≤AB 1*AB X:=by
   refine(add_le_add ih hx).trans ?_
   change AB X+AB X≤_
   rw[←two_mul]
   exact AC rP (Real.exp_pos _).le
  rw[gU]
  calc
   _≤AB 1^(4*t+2)*(AB 1*AB X):=
    mul_le_mul (rO t) dg
          (add_nonneg (cv _ _ _ _) (Real.exp_pos _).le) (by positivity)
   _≤_:=by
    rw[←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    unfold X
    push_cast
    linarith
lemma rR(t:ℕ)(A:ℝ)(D b:ℕ)(ht:1≤t)(hA:1≤A)
  (hD:5*A≤D)(hb:(b:ℝ)*t≤2*A):
  gU t A D b≤AB (-20*A):=by
 exact(rQ t A D b ht hD).trans (Real.exp_le_exp.mpr (by linarith))
lemma fD(t:ℕ)(A:ℝ)(D b l J:ℕ)(ht:1≤t)(hA:1≤A)
  (hD:5*A≤D)(hb:(b:ℝ)*t≤2*A)(hl:(J:ℝ)≤2*(l*A)):
  (gU t A D b)^l≤AB (-10*J):=by
 refine(pow_le_pow_left₀ (cv _ _ _ _) (rR t A D b ht hA hD hb) l).trans ?_
 rw[←Real.exp_nat_mul,Real.exp_le_exp]
 linarith
def bC (D J t:ℕ):=⌈((J:ℝ)-D)/t⌉₊
lemma n9(D J t b:ℕ)(ht:1≤t):
  bC D J t≤b↔J≤D+b*t:=by
 have ka:(0:ℝ)<t:=by exact_mod_cast ht
 rw[bC,Nat.ceil_le,div_le_iff₀ ka,sub_le_iff_le_add,add_comm (_*_)]
 norm_cast
lemma oa(D J t:ℕ)(hJ:D<J)(ht:1≤t):
  (bC D J t:ℝ)*t<(J:ℝ)-D+t:=by
 have ka:(0:ℝ)<t:=by exact_mod_cast ht
 have hj:(D:ℝ)<J:=by exact_mod_cast hJ
 have h:=Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hj.le) ka.le)
 have he:=mul_lt_mul_of_pos_right h ka
 rw[add_mul,div_mul_cancel₀ _ ka.ne',one_mul]at he
 exact he
lemma ob(D J t:ℕ)(A L:ℝ)(hJ:D<J)
  (hd:(J:ℝ)≤D+A/1000)(ht:1≤t)(htu:(t:ℝ)≤A)
  (htl:A≤2*t*L):
  (bC D J t:ℝ)*t≤2*A∧(bC D J t:ℝ)≤4*L:=by
 have ka:(0:ℝ)<t:=by exact_mod_cast ht
 have hb:(bC D J t:ℝ)*t≤2*A:=by
  linarith[oa D J t hJ ht]
 refine⟨hb,(mul_le_mul_iff_left₀ ka).mp ?_⟩
 linarith
lemma qo(A L:ℝ)(hL:1≤L)(hA:100*L≤A):
  1≤⌊A/L⌋₊∧(⌊A/L⌋₊:ℝ)≤A∧A≤2*(⌊A/L⌋₊:ℝ)*L:=by
 let t:=⌊A/L⌋₊
 have cw:0<L:=by linarith
 have tf:(t:ℝ)*L≤A:=
  (le_div_iff₀ cw).mp (Nat.floor_le (div_nonneg (by linarith) cw.le))
 have nm:A<((t:ℝ)+1)*L:=
  (div_lt_iff₀ cw).mp (Nat.lt_floor_add_one _)
 have ht:1≤t:=by
  apply Nat.pos_of_ne_zero
  intro hz
  rw[hz,Nat.cast_zero]at nm
  linarith
 exact⟨ht,(le_mul_of_one_le_right (by positivity) hL).trans tf,by
  change A≤2*(t:ℝ)*L
  linarith⟩
lemma qr(n D:ℕ)(hn:9≤n)
  (hD:100/aU*rq n≤D):
  1≤rq n∧100*rq n≤aU*D:=by
 have ha:0<aU:=by norm_num[aU,dB]
 have dS:(9:ℝ)≤n:=by exact_mod_cast hn
 have aW:1≤rq n:=
  (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith[Real.exp_one_lt_three])
 refine⟨aW, ?_⟩
 rw[div_mul_eq_mul_div,div_le_iff₀ ha]at hD
 rwa[mul_comm aU]
lemma lG(n J t:ℕ)(hn:9≤n)(ht:1≤t)(z7:8*t≤J)
  (hJ:(J:ℝ)≤(n:ℝ)^((1:ℝ)/1000)):16*t^2+J≤n:=by
 have dS:(9:ℝ)≤n:=by exact_mod_cast hn
 have hx:(J:ℝ)≤Real.sqrt n:=by
  rw[Real.sqrt_eq_rpow]
  exact hJ.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
 have zh:J^2≤n:=by
  have hh:=(Real.le_sqrt (by positivity:0≤(J:ℝ))
   (by positivity:0≤(n:ℝ))).mp hx
  exact_mod_cast hh
 have nm:(8*t)^2≤J^2:=Nat.pow_le_pow_left z7 2
 have zi:2*J≤J^2:=by
  rw[sq]
  exact Nat.mul_le_mul_right J (by omega)
 rw[mul_pow]at nm
 norm_num at nm
 omega
lemma ey(b l q:ℕ)(L:ℝ)(hL:1≤L)
  (hb:(b:ℝ)≤4*L)(hl:(l:ℝ)≤10^18)
  (hq:(q:ℝ)≤100001*L):
  (2*l*(1+2*b*q):ℝ)≤10^30*L^2:=by
 have wO:1≤L^2:=by nlinarith
 have gE:(b:ℝ)*q≤(4*L)*(100001*L):=
  mul_le_mul hb hq (by positivity) (by linarith)
 calc
  _≤2*(10:ℝ)^18*(1+2*(b:ℝ)*(q:ℝ)):=by
   exact AC (AE hl (by norm_num))
    (by positivity)
  _≤_:=by linarith only[wO,gE]
lemma iw(n D J:ℕ)(hn:9≤n)(hD:100/aU*rq n≤D)
  (hJ:D<J)(fh:(J:ℝ)≤(1+aU/1000)*D)
  (j7:(J:ℝ)≤(n:ℝ)^((1:ℝ)/1000)):
  let t:=⌊aU*D/rq n⌋₊
  let q:=⌈100000*rq n⌉₊
  ∃b l:ℕ,D+b*t≥J∧2*t≤D∧16*t^2+J≤n∧1≤l∧
   (2*l*(1+2*b*q):ℝ)≤10^30*(rq n)^2∧
   (gU t (aU*D) D b)^l≤AB (-10*J):=by
 intro t q
 obtain⟨hL,hA⟩:=qr n D hn hD
 obtain⟨ht,hu,hd⟩:=qo _ _ hL hA
 let b:=bC D J t
 let l:=⌈2/aU⌉₊
 have bI:1≤aU*D:=by linarith only[hL,hA]
 have bB:8*(aU*D)≤(D:ℝ):=by
  rw[←mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (by norm_num[aU,dB])
 have eG:(J:ℝ)≤D+aU*D/1000:=by linarith only[fh]
 have htD:8*t≤D:=by
  have qs:(t:ℝ)≤aU*D:=hu
  have hh:8*(t:ℝ)≤D:=by linarith only[bB,qs]
  exact_mod_cast hh
 have ha:0<aU:=by norm_num[aU,dB]
 have hl:2≤(l:ℝ)*aU:=(div_le_iff₀ ha).mp (Nat.le_ceil _)
 have wP:1≤l:=by
  apply Nat.pos_of_ne_zero
  intro hz
  rw[hz,Nat.cast_zero,zero_mul]at hl
  norm_num at hl
 have wQ:(l:ℝ)≤10^18:=by
  refine(Nat.ceil_lt_add_one (show 0≤2/aU by positivity)).le.trans ?_
  norm_num[aU,dB]
 have hq:(q:ℝ)≤100001*rq n:=by
  have hh:0≤100000*rq n:=by linarith only[hL]
  refine(Nat.ceil_lt_add_one hh).le.trans ?_
  linarith only[hL]
 obtain⟨wR,wS⟩:=ob D J t _ _ hJ eG ht hu hd
 refine⟨b,l,(n9 D J t b ht).mp le_rfl,by omega,
  lG n J t hn ht (by omega) j7,wP,ey b l q _ hL wS wQ hq, ?_⟩
 apply fD t _ D b l J ht bI (by linarith only[bI,bB]) wR
 linarith only[bI,bB,eG,AC hl (AP D)]
end
end ej
end
section
open ck aj Finset
namespace af
lemma aF{V:Type*}[Ft V][De V]
  {S:Fn (Eu V)}{R T:ℕ}(h:R≤T):aw S R⊆aw S T:=by
 intro g hg
 obtain⟨l,hs,hr,he⟩:=cD.mp hg
 exact cD.mpr ⟨l,hs,hr.trans h,he⟩
end af
namespace ej
lemma o8(t:ℕ)(A:ℝ)(D b:ℕ):
  gU t A D b≤gU t A D (b+1):=by
 rw[gU]
 have h:0≤AB (-50*A):=(Real.exp_pos _).le
 exact(le_add_of_nonneg_right h).trans
  (le_mul_of_one_le_left (add_nonneg (cv _ _ _ _) h)
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))))
lemma ux{V:Type*}[Ft V][De V]{S:Fn (Eu V)}
  {W q J D t:ℕ}(A:ℝ)(hJ:D<J)(p:au V)
  (hp:p.eV D (2*AB (-10*D)))(hs:p.ax S W)
  (bg:∀(k:ℕ) (e:ℝ) (v:au V) (R:ℕ),
    D≤k→k<J→0≤e→v.eV k e→v.ax S R→
    ∃u:au V,u.eV (min (k+t) J) (4*(3:ℝ)^(2*t)*(e+AB (-50*A)))∧
     u.ax S (R+2*q*W))
  (b:ℕ)(hb:D+b*t≥J):
  ∃u:au V,u.eV J (gU t A D b)∧u.ax S ((1+2*b*q)*W):=by
 have ym (r:ℕ):∃u:au V,
   u.eV (min (D+r*t) J) (gU t A D r)∧u.ax S ((1+2*r*q)*W):=by
  induction r with
  | zero=>
   refine⟨p, ?_, ?_⟩
   ·simpa only[zero_mul,add_zero,min_eq_left hJ.le,gU]using hp
   ·simpa using hs
  | succ r ih=>
   obtain⟨v,hv,hR⟩:=ih
   rw[Nat.succ_mul,←Nat.add_assoc D,
    show(1+2*(r+1)*q)*W=(1+2*r*q)*W+2*q*W by ring]
   by_cases hk:D+r*t<J
   ·rw[min_eq_left hk.le]at hv
    rw[gU]
    exact bg _ _ v _ (Nat.le_add_right _ _) hk (cv _ _ _ _) hv hR
   ·rw[min_eq_right (le_of_not_gt hk)]at hv
    rw[min_eq_right (show J≤D+r*t+t by omega)]
    refine⟨v, ?_, ?_⟩
    ·exact fun x f hf=>(hv x f hf).trans (o8 t A D r)
    ·exact fun g hg=>af.aF (Nat.le_add_right _ _) (hR g hg)
 simpa only[min_eq_right hb]using ym b
end ej
end
section
open Finset fw
namespace g3
noncomputable section
variable{α:Type*}[Ft α][De α]{r:ℕ}
def qt(z y:Fin r→α):=univ.filter (fun i=>∀j,z i≠y j)
def ed(z:Fin r→α)(y:Fin r↪α):ℝ:=
 ∑i,∑j,if y j=z i then(1:ℝ)else 0
lemma rS(z:Fin r→α):
  ∑y,ed z y=(r:ℝ)^2*
   ((Fi (Fin r↪α):ℝ)*(1/Fi α)):=by
 have he (i j:Fin r):
   (∑y:Fin r↪α,if y j=z i then(1:ℝ)else 0)=
   (Fi (Fin r↪α):ℝ)*(1/Fi α):=by
  have hb:bL.fc (fun y:Fin r↪α=>y j):=by
   intro a b
   let p:=Equiv.swap a b
   refine⟨aj.ab r p,fun y=> ?_⟩
   change y j=a↔p (y j)=b
   rw[←p.injective.eq_iff (a:=y j) (b:=a),show p a=b by simp[p]]
  simpa using bL.cS hb (fun t=>if t=z i then(1:ℝ)else 0)
 unfold ed
 rw[sum_comm]
 have ht (i:Fin r):
   (∑y:Fin r↪α,∑j,if y j=z i then(1:ℝ)else 0)=
     (r:ℝ)*((Fi (Fin r↪α):ℝ)*(1/Fi α)):=by
  rw[sum_comm]
  simp only[he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 simp only[ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_two,mul_assoc]
lemma rT (hs:4*r^2≤Fi α)(z:Fin r→α):
  4*∑y,ed z y≤(Fi (Fin r↪α):ℝ):=by
 rw[rS]
 by_cases hn:Fi α=0
 ·simp[hn]
 have hh:4*(r:ℝ)^2≤Fi α:=by exact_mod_cast hs
 calc
  _=4*(r:ℝ)^2/Fi α*Fi (Fin r↪α):=by ring
  _≤_:=mul_le_of_le_one_left (AP _) ((div_le_one (by positivity)).mpr hh)
def D(α:Type*)[Ft α][De α](r:ℕ):
  ((Fin r→α)→ℝ)→ₗ[ℝ] ((Fin r→α)→ℝ) where
 toFun f z:=(∑y:Fin r↪α,f (iu z y (qt z y)))/(Fi (Fin r↪α):ℝ)
 map_add' f g:=by ext z;simp[sum_add_distrib,add_div]
 map_smul' a f:=by ext z;simp[←mul_sum,mul_div_assoc]
lemma bound(hs:4*r^2≤Fi α)(f:(Fin r→α)→ℝ)
  {b:ℝ}(hf:∀z, |D α r f z| ≤b)(x:Fin r→α): |f x| ≤2*b:=by
 obtain⟨z,_,hz⟩:=exists_max_image (univ:Fn (Fin r→α)) (fun y=> |f y|)
  ⟨x,mem_univ _⟩
 have h (w:Fin r→α):=hz w (mem_univ _)
 let n:ℝ:=Fi (Fin r↪α)
 have hn:0<n:=by
  apply Nat.cast_pos.mpr
  rw[Fintype.card_embedding_eq,Fintype.card_fin,Nat.descFactorial_pos]
  nlinarith
 have tj (y:Fin r↪α):
   |f z-f (iu z y (qt z y))| ≤2* |f z| *ed z y:=by
  by_cases he:∀i j,z i≠y j
  ·have eZ:iu z y (qt z y)=z:=by
    funext i
    simp[iu,qt,he]
   rw[eZ,sub_self,abs_zero]
   exact mul_nonneg (by positivity) (sum_nonneg fun _ _=>sum_nonneg fun _ _=>by split<;>norm_num)
  ·push Not at he
   obtain⟨i,j,uc⟩:=he
   have h1:1≤ed z y:=by
    unfold ed
    rw[←sum_product']
    have ht:=single_le_sum (f:=fun p:Fin r×Fin r=>if y p.2=z p.1 then(1:ℝ)else 0)
     (s:=(univ:Fn (Fin r))×ˢ univ) (fun _ _=>by split<;>norm_num)
     (show(i,j)∈_ from mem_product.mpr ⟨mem_univ _,mem_univ _⟩)
    simpa only[uc,↓reduceIte]using ht
   apply le_trans (abs_sub _ _)
   apply le_trans _ (le_mul_of_one_le_right (by positivity) h1)
   linarith only[h (iu z y (qt z y))]
 have dg:=sum_le_sum (s:=univ) (fun y _=>tj y)
 rw[←mul_sum]at dg
 have a7: |f z-D α r f z| ≤ |f z| /2:=by
  change |f z-(∑y:Fin r↪α,f (iu z y (qt z y)))/n| ≤_
  conv_lhs=>rw[←mul_div_cancel_left₀ (f z) hn.ne',←sub_div,abs_div,abs_of_pos hn]
  rw[div_le_iff₀ hn]
  have he:n*f z=∑_y:Fin r↪α,f z:=by rw[sum_const,card_univ,nsmul_eq_mul]
  rw[he,←sum_sub_distrib]
  apply(abs_sum_le_sum_abs _ _).trans
  apply dg.trans
  have hu:4*∑y,ed z y≤n:=rT hs z
  linarith only[AE hu (abs_nonneg (f z))]
 have wT:=abs_add_le (f z-D α r f z) (D α r f z)
 rw[sub_add_cancel]at wT
 linarith only[wT,a7,hf z,h x]
lemma vx(hs:4*r^2≤Fi α)
  (f:(Fin r→α)→ℝ)(hf:∀z, |f z| ≤1):
  ∃F:(Fin r→α)→ℝ,(∀z, |F z| ≤2)∧
   ∀z,f z=(∑y:Fin r↪α,F (iu z y (qt z y)))/
    (Fi (Fin r↪α):ℝ):=by
 have dY:In (D α r):=by
  intro u v he
  have hb:=bound hs (u-v) (b:=0) (by simp[map_sub,he])
  funext z
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hb z: |u z-v z| ≤0))
 obtain⟨F,hF⟩:=(LinearMap.surjective_of_injective dY) f
 refine⟨F,?_,fun z=>congrFun hF.symm z⟩
 intro z
 have hb:=bound hs F (b:=1) (by rw[hF];exact hf) z
 rwa[mul_one]at hb
end
end g3
end
end ag
namespace ag
section
namespace fj
open Finset aj ai aC fw
variable{r:ℕ}
noncomputable def rb(S:Fn (Fin r)):Fin S.card≃↥S:=
 Fintype.equivOfCardEq (by rw[Fintype.card_fin,Fintype.card_coe])
noncomputable def fk(S:Fn (Fin r)):Fin S.card↪Fin r where
 toFun j:=(rb S j).val
 inj' _ _ h:=(rb S).injective (Subtype.ext h)
lemma lH(S:Fn (Fin r))(j:Fin S.card):fk S j∈S:=
 (rb S j).property
lemma np{S:Fn (Fin r)}{j:Fin r}(hj:j∈S):
  ∃k,fk S k=j:=by
 obtain⟨k,hk⟩:=(rb S).surjective ⟨j,hj⟩
 exact⟨k,congrArg Subtype.val hk⟩
section qu
variable{α:Type*}
def ix(S:Fn (Fin r))(z:Fin r→α):Prop:=
 ∀j∈S,∀k∈S,z j=z k→j=k
def cA(S:Fn (Fin r))(z y:Fin r→α):Prop:=
 In y∧ix S z∧∀j∈S,∀k,z j≠y k
noncomputable def ff(S:Fn (Fin r))(F:(Fin r→α)→ℝ)
  (z y:Fin r→α):ℝ:=by
 classical
 exact if cA S z y then dJ S (fun R=>F (iu z y R))else 0
lemma eN{S:Fn (Fin r)}{j:Fin r}(hj:j∈S)
  (z y:Fin r→α)(a:α):
  cA S (Function.update z j a) y↔ix (S.erase j) z∧
   gB S j z (a,y):=by
 constructor
 ·rintro⟨hy,hd,ha⟩
  refine⟨?_,hy,?_,ha⟩
  ·intro k hk l hl he
   obtain⟨tk,z8⟩:=mem_erase.mp hk
   obtain⟨sQ,z9⟩:=mem_erase.mp hl
   exact hd k z8 l z9 (by simpa[tk,sQ]using he)
  ·intro k hk tk he
   exact tk (hd k hk j hj (by simpa[tk]using he.symm))
 ·rintro⟨hd,hy,ha,jd⟩
  refine⟨hy,?_,jd⟩
  intro k hk l hl he
  by_cases tk:k=j
  ·subst k
   by_cases sQ:l=j
   ·exact sQ.symm
   ·exact(ha l hl sQ (by simpa[sQ]using he)).elim
  ·by_cases sQ:l=j
   ·subst l
    exact(ha k hk tk (by simpa[tk]using he.symm)).elim
   ·exact hd k (mem_erase.mpr ⟨tk,hk⟩) l (mem_erase.mpr ⟨sQ,hl⟩)
     (by simpa[tk,sQ]using he)
lemma qv(S:Fn (Fin r))(F:(Fin r→α)→ℝ)
  (z z' y:Fin r→α)(he:∀j∈S,z j=z' j):
  ff S F z y=ff S F z' y:=by
 classical
 have eZ (u v:Fin r→α) (h:∀j∈S,u j=v j):
   cA S u y→cA S v y:=by
  rintro⟨hy,hd,ha⟩
  refine⟨hy,?_,?_⟩
  ·intro j hj k hk h'
   exact hd j hj k hk ((h j hj).trans (h'.trans (h k hk).symm))
  ·intro j hj k
   rw[←h j hj]
   exact ha j hj k
 have ha:cA S z y↔cA S z' y:=
  ⟨eZ z z' he,eZ z' z (fun j hj=>(he j hj).symm)⟩
 have bS (R:Fn (Fin r)) (hr:R∈S.powerset):iu z y R=iu z' y R:=by
  funext j
  by_cases hj:j∈R
  ·simp[iu,hj,he j (mem_powerset.mp hr hj)]
  ·simp[iu,hj]
 have hd:dJ S (fun R=>F (iu z y R))=dJ S (fun R=>F (iu z' y R)):=by
  unfold dJ
  exact sum_congr rfl fun R hr=>by simp only[bS R hr]
 unfold ff
 simp only[ha,hd]
variable[Ft α][De α]
noncomputable def iP(S:Fn (Fin r))(F:(Fin r→α)→ℝ)
  (z:Fin r→α):ℝ:=
 (∑y:Fin r↪α,ff S F z y)/(Fi (Fin r↪α):ℝ)
omit [De α]in
lemma lI(S:Fn (Fin r))(F:(Fin r→α)→ℝ)
  (z z':Fin r→α)(he:∀j∈S,z j=z' j):iP S F z=iP S F z':=by
 unfold iP
 exact congrArg (fun x:ℝ=>x/(Fi (Fin r↪α):ℝ))
  (sum_congr rfl fun y _=>qv S F z z' y he)
lemma rU{S:Fn (Fin r)}{j:Fin r}(hj:j∈S)
  (F:(Fin r→α)→ℝ)(z:Fin r→α):
  (∑a,iP S F (Function.update z j a))=0:=by
 classical
 have he (a:α):(∑y:Fin r↪α,ff S F (Function.update z j a) y)=
   ∑y:Fin r→α,ff S F (Function.update z j a) y:=by
  symm
  apply nZ _ _ (fun _=>rfl)
  intro y hy
  have hn:¬cA S (Function.update z j a) y:=fun h=>hy h.1
  simp[ff,hn]
 unfold iP
 simp only[he,←sum_div]
 suffices hz:(∑p:α×(Fin r→α),ff S F (Function.update z j p.1) p.2)=0 by
  rw[Fintype.sum_prod_type]at hz
  rw[hz,zero_div]
 by_cases hd:ix (S.erase j) z
 ·refine Eq.trans ?_ (mI hj F z)
  unfold q6
  rw[sum_filter]
  apply sum_congr rfl
  rintro⟨a,y⟩ _
  simp only[ff,eN hj,hd,true_and]
 ·apply sum_eq_zero
  rintro⟨a,y⟩ _
  simp[ff,eN hj,hd]
omit [De α] [Ft α]in
lemma qw(S:Fn (Fin r))(F:(Fin r→α)→ℝ)
  (hf:∀z, |F z| ≤2)(z y:Fin r→α):
  |ff S F z y| ≤(2:ℝ)^(S.card+1):=by
 classical
 unfold ff
 split
 ·unfold dJ
  calc
   _≤∑R∈S.powerset, |(-1:ℝ)^(S.card-R.card)*F (iu z y R)| :=
    abs_sum_le_sum_abs _ _
   _≤∑_R∈S.powerset,(2:ℝ):=by
    apply sum_le_sum
    intro R _
    rw[abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact hf _
   _=(2:ℝ)^(S.card+1):=by
    rw[sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
 ·rw[abs_zero]
  positivity
omit [De α]in
lemma qx(S:Fn (Fin r))(F:(Fin r→α)→ℝ)
  (hf:∀z, |F z| ≤2)(z:Fin r→α):
  |iP S F z| ≤(2:ℝ)^(S.card+1):=by
 unfold iP
 rw[abs_div,abs_of_nonneg (show(0:ℝ)≤Fi (Fin r↪α)from AP _)]
 by_cases h:Fi (Fin r↪α)=0
 ·rw[h,Nat.cast_zero,div_zero]
  positivity
 apply(div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))).mpr
 calc
  _≤∑y:Fin r↪α, |ff S F z y| :=abs_sum_le_sum_abs _ _
  _≤∑_y:Fin r↪α,(2:ℝ)^(S.card+1):=
   sum_le_sum fun y _=>qw S F hf z y
  _=_:=by rw[sum_const,card_univ,nsmul_eq_mul,mul_comm]
noncomputable def rV(S:Fn (Fin r))(b5:Fin r→α)
  (u:Fin S.card→α):Fin r→α:=
 Function.extend (fk S) u b5
omit [De α] [Ft α]in
lemma fl(S:Fn (Fin r))(b5:Fin r→α)
  (u:Fin S.card→α)(k:Fin S.card):rV S b5 u (fk S k)=u k:=
 (fk S).injective.extend_apply _ _ _
noncomputable def fE(S:Fn (Fin r))(F:(Fin r→α)→ℝ)
  (b5:Fin r→α)(u:Fin S.card→α):ℝ:=
 iP S F (rV S b5 u)
omit [De α]in
lemma oc(S:Fn (Fin r))(F:(Fin r→α)→ℝ)
  (b5 z:Fin r→α):
  fE S F b5 (fun j=>z (fk S j))=iP S F z:=by
 apply lI
 intro k hk
 obtain⟨l,rfl⟩:=np hk
 exact fl _ _ _ _
omit [De α]in
lemma kE(S:Fn (Fin r))(F:(Fin r→α)→ℝ)
  (b5:Fin r→α)(u:Fin S.card→α)(hu:¬In u):
  fE S F b5 u=0:=by
 classical
 unfold fE iP
 suffices he:(∑y:Fin r↪α,ff S F (rV S b5 u) y)=0 by rw[he,zero_div]
 apply sum_eq_zero
 intro y _
 have hn:¬cA S (rV S b5 u) y:=by
  intro ha
  apply hu
  intro j k Aa
  exact(fk S).injective (ha.2.1 _ (lH S j) _ (lH S k)
   (by rw[fl,fl,Aa]))
 simp[ff,hn]
lemma od(S:Fn (Fin r))(F:(Fin r→α)→ℝ)
  (b5:Fin r→α)(u:Fin S.card→α)(j:Fin S.card):
  (∑a,fE S F b5 (Function.update u j a))=0:=by
 refine Eq.trans ?_ (rU (lH S j) F (rV S b5 u))
 apply sum_congr rfl
 intro a _
 apply lI
 intro k hk
 obtain⟨l,rfl⟩:=np hk
 rw[fl]
 by_cases hj:l=j
 ·subst l
  simp
 ·have he:fk S l≠fk S j:=fun h=>hj ((fk S).injective h)
  simp[he,hj,fl]
lemma tl(F:(Fin r→α)→ℝ)(z:Fin r→α)
  (hz:In z):
  (∑S:Fn (Fin r),iP S F z)=
    (∑y:Fin r↪α,F (iu z y (univ.filter (fun i=>∀j,z i≠y j))))/
      (Fi (Fin r↪α):ℝ):=by
 classical
 unfold iP
 rw[←sum_div,sum_comm]
 congr 1
 apply sum_congr rfl
 intro y _
 let A:=univ.filter (fun i=>∀j,z i≠y j)
 refine Eq.trans ?_ (qb A F z y)
 rw[powerset_univ]
 apply sum_congr rfl
 intro S _
 have ha:cA S z y↔S⊆A:=by
  constructor
  ·exact fun h j hj=>mem_filter.mpr ⟨mem_univ _,h.2.2 j hj⟩
  ·intro hS
   exact⟨y.injective,fun _ _ _ _ he=>hz he,fun _ hj=>(mem_filter.mp (hS hj)).2⟩
 simp only[ff,ha]
end qu
section uy
variable{V:Type*}[Ft V][De V]{i s:ℕ}
noncomputable def cL(x:aa V i)
  (g:(Fin s→↥(ao.ak x))→ℝ)(z:Fin s→V):ℝ:=
 if hz:∀j,z j∈ao.ak x then g (fun j=>⟨z j,hz j⟩)else 0
lemma f9(x:aa V i)(g:(Fin s→↥(ao.ak x))→ℝ)
  (w:Fin s→↥(ao.ak x)):
  cL x g (fun j=>(w j).val)=g w:=by
 unfold cL
 rw[dif_pos (fun j=>(w j).property)]
lemma jR(x:aa V i)(g:(Fin s→↥(ao.ak x))→ℝ)
  {M:ℝ}(hM:0≤M)(hg:∀w, |g w| ≤M)(z:Fin s→V):
  |cL x g z| ≤M:=by
 unfold cL
 split
 ·exact hg _
 ·rw[abs_zero]
  exact hM
lemma gS (x : aa V i)
  (g:(Fin s→↥(ao.ak x))→ℝ)
  (lJ:∀u,¬In u→ g u=0)
  (dg:∀u j,∑a,g (Function.update u j a)=0):
  aD aA x (cL x g):=by
 constructor
 ·intro z hz
  unfold cL
  split
  ·rename_i h
   apply lJ
   intro dY
   apply hz
   refine⟨?_,fun j=>ao.bd.mp (h j)⟩
   intro j k he
   exact dY (Subtype.ext he)
  ·rfl
 ·intro z j
  by_cases he:∃a:V,∀k,Function.update z j a k∈ao.ak x
  ·obtain ⟨a,ha⟩ := he
   let w:Fin s→↥(ao.ak x):=fun k=>⟨Function.update z j a k,ha k⟩
   calc
    _=∑b∈ao.ak x,cL x g (Function.update z j b):=by
          symm
          apply sum_subset (subset_univ _)
          intro b _ hb
          have hn:¬∀k,Function.update z j b k∈ao.ak x:=
           fun h=>hb (by simpa using h j)
          exact dif_neg hn
    _=∑b,g (Function.update w j b):=by
          refine sum_bij' (fun b hb=>⟨b,hb⟩) (fun b _=>b.val)
           (fun _ _=>mem_univ _) (fun b _=>b.property) (fun _ _=>rfl)
           (fun _ _=>rfl) ?_
          intro b hb
          have eZ:Function.update z j b=
           fun k=>(Function.update w j (⟨b,hb⟩:↥(ao.ak x)) k).val:=by
           funext k
           by_cases hk:k=j<;>simp[hk,w]
          rw[eZ,f9]
    _=0:=dg w j
  ·apply sum_eq_zero
   intro a _
   exact dif_neg (show¬∀k,Function.update z j a k∈ao.ak x
    from fun h=>he ⟨a,h⟩)
end uy
variable{V:Type*}[Ft V][De V]{i:ℕ}
lemma oe(x:aa V i)(bh:4*r^2≤Fi V-i)
  (f:(Fin r→V)→ℝ)(hf:∀z, |f z| ≤1):
  ∃g:∀S:Fn (Fin r),(Fin S.card→V)→ℝ,
   (∀S z, |g S z| ≤(2:ℝ)^(S.card+1))∧
   (∀S,aD aA x (g S))∧
   ∀z,en (aA x) z→f z=∑S,g S (fun j=>z (fk S j)):=by
 have hs:4*r^2≤Fi ↥(ao.ak x):=by
  rw[ao.card]
  exact bh
 let test:=fun w:Fin r→↥(ao.ak x)=>f (fun j=>(w j).val)
 obtain⟨F,qy,hF⟩:=g3.vx hs test (fun _=>hf _)
 have hr:Fi (Fin r)≤Fi ↥(ao.ak x):=by
  rw[Fintype.card_fin]
  have:=Nat.le_self_pow (by decide:2≠0) r
  omega
 obtain⟨b5⟩:=Function.Embedding.nonempty_of_card_le hr
 refine⟨fun S=>cL x (fE S F b5),?_,?_,?_⟩
 ·intro S z
  exact jR x (fE S F b5) (by positivity)
   (fun u=>qx S F qy (rV S b5 u)) z
 ·intro S
  exact gS x _ (kE S F b5) (od S F b5)
 ·intro z hz
  let w:Fin r→↥(ao.ak x):=
   fun j=>⟨z j,ao.bd.mpr (hz.2 j)⟩
  have hw:In w:=fun _ _ he=>hz.1 (congrArg Subtype.val he)
  refine(hF w).trans ((tl F w hw).symm.trans ?_)
  apply sum_congr rfl
  intro S _
  have he:=f9 x (fE S F b5) (fun j=>w (fk S j))
  rw[oc]at he
  exact he.symm
end fj
end
section
open Finset aj ck ck.au ai af aC
namespace bf
noncomputable section
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{W i s:ℕ}{σ p:au V}
def lK(S:Fn (Eu V))(W:ℕ):au V where
 w g:=if g∈aw S W then((aw S W).card:ℝ)⁻¹ else 0
 aK g:=by split<;>positivity
 bH:=by
  have hc:0<(aw S W).card:=card_pos.mpr ⟨1,one_mem S W⟩
  rw[←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
   mul_inv_cancel₀ (by positivity)]
lemma tn(f:Eu V→ℝ):
  (lK S W).E f=(∑g:↥(aw S W),f g.val)/(aw S W).card:=by
 simp only[E,lK,ite_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter,
  ←mul_sum,div_eq_mul_inv]
 rw[mul_comm,←sum_attach (aw S W) f,univ_eq_attach]
lemma ga(S:Fn (Eu V))(W:ℕ):
  (lK S W).ax S W:=by
 intro g hg
 by_contra h
 simp[lK,h]at hg
def kb(V:Type*)[Ft V][De V]:au V where
 w g:=if g=1 then 1 else 0
 aK _:=by split<;>norm_num
 bH:=by simp
def c0(S:Fn (Eu V))(W:ℕ)(σ:au V):ℕ→au V
 | 0=>kb V
 | q+1=>(σ.bs (lK S W)).bs (c0 S W σ q)
lemma support(dD:σ.ax S W)(q:ℕ):
  (c0 S W σ q).ax S (2*q*W):=by
 induction q with
 | zero=>
  intro g hg
  have he:g=1:=by by_contra h;simp[c0,kb,h]at hg
  rw[he]
  exact one_mem _ _
 | succ q ih=>
  rw[c0,show 2*(q+1)*W=W+W+2*q*W by ring]
  exact(dD.bs (ga S W)).bs ih
def fW(f:aa V i→(Fin s→V)→ℝ)
  (x:aa V i)(z:Fin s→V)(g:Eu V):=
 f (ab i g x) (a3 (Fin s) g z)
omit [Ft V] [De V]in
lemma rd(f:aa V i→(Fin s→V)→ℝ)
  (x:aa V i)(z:Fin s→V)(g h:Eu V):
  fW f x z (h*g)=fW f (ab i g x) (a3 (Fin s) g z) h:=rfl
lemma og(S:Fn (Eu V))(W:ℕ)(σ:au V)
  (q:ℕ)(f:aa V i→(Fin s→V)→ℝ)(x:aa V i)(z:Fin s→V):
  (c0 S W σ q).E (fW f x z)=
  ((cK S W i s σ.w σ.aK σ.bH).bg^[q] f) x z:=by
 induction q generalizing x z with
 | zero=>
  simp only[c0,kb,E,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte,
   fW,bc,Function.iterate_zero_apply]
  rfl
 | succ q ih=>
  rw[c0,c3,Function.iterate_succ_apply',af.bg]
  simp only[rd,ih]
  rw[c3]
  simp only[tn]
  rfl
def je(p:au V)(x:aa V i)(z:Fin s→V)(y:aa V i)(t:Fin s→V):ℝ:=
 ∑g,if ab i g x=y then if a3 (Fin s) g z=t then p.w g else 0 else 0
lemma tp(p:au V)(x:aa V i)(z:Fin s→V)(y:aa V i)(t:Fin s→V):
  0≤je p x z y t:=by
 refine sum_nonneg fun g _=> ?_
 split
 ·split
  ·exact p.aK g
  ·exact le_rfl
 ·exact le_rfl
lemma jf(p:au V)(x:aa V i)(z:Fin s→V)(y:aa V i):
  (∑t,je p x z y t)=∑g,if ab i g x=y then p.w g else 0:=by
 unfold je
 rw[sum_comm]
 apply sum_congr rfl
 intro g _
 by_cases h:ab i g x=y<;>simp[h]
lemma rW(p:au V)(x:aa V i)(z:Fin s→V):
  (∑y,∑t,je p x z y t)=1:=by
 simp only[jf]
 rw[sum_comm]
 simp[p.bH]
lemma uz(p:au V)(x:aa V i)(z:Fin s→V)
  (f:aa V i→(Fin s→V)→ℝ):
  (∑y,∑t,je p x z y t*f y t)=p.E (fW f x z):=by
 unfold je
 simp only[sum_mul]
 rw[sum_comm]
 simp_rw[sum_comm (s:=(univ:Fn (aa V i))) (t:=(univ:Fn (Eu V)))]
 rw[sum_comm]
 apply sum_congr rfl
 intro g _
 simp[ite_mul,fW]
lemma rX(p:au V)(S:Fn (Eu V))(W:ℕ)(σ:au V)
  (q:ℕ)(f:aa V i→(Fin s→V)→ℝ)(x:aa V i)(z:Fin s→V):
  |(p.bs (c0 S W σ q)).E (fW f x z)| ≤
    ∑y,∑t,je p x z y t*
     |((cK S W i s σ.w σ.aK σ.bH).bg^[q] f) y t| :=by
 rw[c3,uz p x z (fun y t=>
  |((cK S W i s σ.w σ.aK σ.bH).bg^[q] f) y t|)]
 simp only[rd,og]
 unfold E
 apply(abs_sum_le_sum_abs _ _).trans
 apply sum_le_sum
 intro g _
 rw[abs_mul,abs_of_nonneg (p.aK g)]
 exact le_rfl
end
end bf
end
section
open Finset aj ck ck.au ai af aC bf
namespace aP
noncomputable section
variable{V:Type*}{i r k:ℕ}
def left(x:aa V (i+r)):aa V i where
 toFun j:=x (finSumFinEquiv (.inl j))
 inj' _ _ h:=Sum.inl.inj (finSumFinEquiv.injective (x.injective h))
def right(x:aa V (i+r)):Fin r→V:=
 fun j=>x (finSumFinEquiv (.inr j))
lemma ok(x:aa V (i+r)):en (aA (left x)) (right x):=by
 constructor
 ·intro j l h
  exact Sum.inr.inj (finSumFinEquiv.injective (x.injective h))
 ·intro j l h
  exact Sum.inr_ne_inl (finSumFinEquiv.injective (x.injective h))
def jg(x:aa V i)(z:Fin r→V)(h:en (aA x) z):aa V (i+r):=
 let a:Fin i⊕Fin r↪V:=⟨Sum.elim x z,by
  rintro(b|b) (c|c) he
  ·exact congrArg Sum.inl (x.injective he)
  ·exact(h.2 c b (Eq.symm he)).elim
  ·exact(h.2 b c he).elim
  ·exact congrArg Sum.inr (h.1 he)⟩
 finSumFinEquiv.symm.toEmbedding.trans a
lemma fm(x:aa V i)(z:Fin r→V)(h:en (aA x) z):
  left (jg x z h)=x:=by
 apply Fu
 intro j
 simp[left,jg]
 rfl
lemma fF(x:aa V i)(z:Fin r→V)(h:en (aA x) z):
  right (jg x z h)=z:=by
 funext j
 simp[right,jg]
 rfl
lemma lL(x:aa V (i+r)):
  jg (left x) (right x) (ok x)=x:=by
 apply Fu
 intro j
 obtain⟨a,rfl⟩:=finSumFinEquiv.surjective j
 cases a<;>simp[left,right,jg]
lemma gb(x:aa V (i+r))(g:Eu V):
  left (ab (i+r) g x)=ab i g (left x):=rfl
lemma fo(x:aa V (i+r))(g:Eu V):
  right (ab (i+r) g x)=a3 (Fin r) g (right x):=rfl
lemma rf[Ft V][De V]{p:au V}{e:ℝ}(hp:p.eV k e)(hk:i+r≤k)
  (hn:k≤Fi V)(x:aa V i)(z:Fin r→V)(hz:en (aA x) z)
  (f:aa V i→(Fin r→V)→ℝ)(hf:∀x z, |f x z| ≤1):
  |p.E (fW f x z)-(fR V).E (fW f x z)| ≤e:=by
 have h:=hp.fi hk hn (jg x z hz)
  (fun y=>f (left y) (right y)) (fun _=>hf _ _)
 simp only[gb,fo,fm,fF]at h
 exact h
def b2(F:aa V (i+r)→ℝ)(x:aa V i)(z:Fin r→V):ℝ:=by
 classical
 exact if h:en (aA x) z then F (jg x z h)else 0
lemma vy(F:aa V (i+r)→ℝ)(hf:∀y, |F y| ≤1)(x:aa V i)
  (z:Fin r→V): |b2 F x z| ≤1:=by
 unfold b2
 split
 ·exact hf _
 ·simp
lemma lM(F:aa V (i+r)→ℝ)(y:aa V (i+r)):
  b2 F (left y) (right y)=F y:=by
 unfold b2
 rw[dif_pos (ok y),lL]
end
end aP
end
section
open Finset aj ck ck.au ai af aC bf
namespace jS
noncomputable section
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{W i s t k D J:ℕ}{σ p:au V}{e δ:ℝ}
def dN(q:au V)(J t:ℕ)(δ:ℝ):Prop:=
 ∀{i s:ℕ},i≤J→t≤ s→s≤2*t→
 ∀{p:au V} {e:ℝ},p.eV i e→
  ∀(x:aa V i) (z:Fin s→V) (f:aa V i→(Fin s→V)→ℝ),
  cb.aY (aD aA) f→(∀y w, |f y w| ≤1)→
  |(p.bs q).E (fW f x z)| ≤e/2+δ
lemma rY(g2:∀g∈S,g⁻¹∈S)(h:bY S W)
  (hn:9≤Fi V)
  (hD:(100/aU)*rq (Fi V)≤D)
  (hJ:D<J)(fh:(J:ℝ)≤(1+aU/1000)*D)
  (i5:(J:ℝ)≤(1-dB)*aq S W)
  (j7:(J:ℝ)≤(Fi V:ℝ)^((1:ℝ)/1000))
  (b0:∀g,σ.w g⁻¹=σ.w g)(bS:bz.bP D σ.w):
  dN (c0 S W σ ⌈100000*rq (Fi V)⌉₊) J
   ⌊aU*D/rq (Fi V)⌋₊ (AB (-50*(aU*D))):=by
 intro i s hi hs nk p e hp x z f hf eR
 have ht:tv (je p x z)≤e/2:=by
  unfold tv
  simp only[jf]
  exact div_le_div_of_nonneg_right ((gG p i e).mp hp x) (by norm_num)
 refine(rX p S W σ _ f x z).trans ?_
 exact(jc g2 h hn hD hJ fh i5 j7 hi hs nk
  σ.w σ.aK σ.bH b0 bS hf eR (je p x z) (tp p x z)
  (rW p x z)).trans (add_le_add ht le_rfl)
lemma kO{q:au V}(hq:dN q J t δ)(hi:i≤J)
  (hs:t≤ s)(nk:s≤2*t)(hp:p.eV i e)(he:0≤e)
  (x:aa V i)(z:Fin s→V)(f:aa V i→(Fin s→V)→ℝ)
  (hf:cb.aY (aD aA) f)(eR:∀y w, |f y w| ≤1):
  |(p.bs q).E (fW f x z)-(fR V).E (fW f x z)| ≤2*(e+δ):=by
 have hu:(fR V).eV i 0:=by intro x f _;simp
 have ha:=hq hi hs nk hp x z f hf eR
 have hb:=hq hi hs nk hu x z f hf eR
 rw[fC]at hb
 exact(abs_sub _ _).trans (by linarith only[ha,hb,he])
end
end jS
end
section
open Finset aj ck ck.au ai af aC bf
namespace jS
noncomputable section
variable{V:Type*}[Ft V][De V]{i s t k J:ℕ}{q p:au V}{e δ:ℝ}
lemma rZ(hq:dN q J t δ)(hp:p.eV k e)
  (hi:i+t≤k)(hk:k≤J)(hn:J≤Fi V)
  (he:0≤e)(hd:0≤δ)(hs:s≤2*t)
  (x:aa V i)(z:Fin s→V)(hz:en (aA x) z)
  (f:aa V i→(Fin s→V)→ℝ)(hf:cb.aY (aD aA) f)
  (eR:∀y w, |f y w| ≤1):
  |(p.bs q).E (fW f x z)-(fR V).E (fW f x z)| ≤2*(e+δ):=by
 by_cases h:s≤t
 ·exact(aP.rf (hp.bs q) (by omega:i+s≤k) (hk.trans hn)
   x z hz f eR).trans (by linarith)
 ·exact kO hq (by omega:i≤J) (by omega:t≤ s) hs
   (hp.fi (by omega:i≤k) (hk.trans hn)) he x z f hf eR
lemma ff(hq:dN q J t δ)(hp:p.eV k e)
  (hi:i+t≤k)(hk:k≤J)(hn:J≤Fi V)
  (he:0≤e)(hd:0≤δ)(hs:s≤2*t)
  (x:aa V i)(z:Fin s→V)(hz:en (aA x) z)
  (g:aa V i→(Fin s→V)→ℝ)(hg:cb.aY (aD aA) g)
  {C:ℝ}(hC:0<C)(hb:∀y w, |g y w| ≤C):
  |(p.bs q).E (fW g x z)-(fR V).E (fW g x z)| ≤C*(2*(e+δ)):=by
 let f:=fun y w=>g y w/C
 have hf:cb.aY (aD aA) f:=by
  intro y
  constructor
  ·intro w hw
   simp[f,(hg y).1 w hw]
  ·intro w j
   simp only[f,←sum_div,(hg y).2 w j,zero_div]
 have eR:∀y w, |f y w| ≤1:=by
  intro y w
  simp only[f,abs_div,abs_of_pos hC,div_le_iff₀ hC,one_mul]
  exact hb y w
 have vz:fW g x z=fun u=>C*fW f x z u:=by
  funext u
  simp only[fW,f,mul_div_cancel₀ _ hC.ne']
 rw[vz,q9,q9,←mul_sub,abs_mul,abs_of_pos hC]
 exact AE (rZ hq hp hi hk hn he hd hs x z hz f hf eR) hC.le
lemma o9(r:ℕ):
  (∑T:Fn (Fin r),(2:ℝ)^T.card)=3^r:=by
 have h:=Finset.prod_one_add (f:=fun _:Fin r=>(2:ℝ)) univ
 rw[powerset_univ]at h
 simpa only[prod_const,card_univ,Fintype.card_fin,show(1:ℝ)+2=3 by norm_num]using h.symm
lemma extend(hq:dN q J t δ)(hp:p.eV k e)
  (hi:i+t≤k)(hk:k≤J)(hn:J≤Fi V)
  (he:0≤e)(hd:0≤δ)(bh:4*(2*t)^2≤Fi V-i):
  (p.bs q).eV (i+2*t) (4*(3:ℝ)^(2*t)*(e+δ)):=by
 intro y F hF
 choose g hb hg eZ using(fun x:aa V i=>
  fj.oe x bh (aP.b2 F x) (aP.vy F hF x))
 let U (T:Fn (Fin (2*t))):=fun x=>g x T
 let z (T:Fn (Fin (2*t))):=fun j=>aP.right y (fj.fk T j)
 have hz (T:Fn (Fin (2*t))):en (aA (aP.left y)) (z T):=
  ⟨(aP.ok y).1.comp (fj.fk T).injective,
    fun j=>(aP.ok y).2 (fj.fk T j)⟩
 let H (T:Fn (Fin (2*t))):=fW (U T) (aP.left y) (z T)
 have vA (a:Eu V):F (ab (i+2*t) a y)=∑T,H T a:=by
  let w:=ab (i+2*t) a y
  exact(aP.lM F w).symm.trans
   (eZ (aP.left w) (aP.right w) (aP.ok w))
 have wU (v:au V):
   v.E (fun a=>F (ab (i+2*t) a y))=∑T,v.E (H T):=by
  simp only[E,vA,mul_sum]
  rw[sum_comm]
 rw[wU,wU,←sum_sub_distrib]
 refine(abs_sum_le_sum_abs _ _).trans ?_
 calc
  _≤∑T:Fn (Fin (2*t)),(2:ℝ)^(T.card+1)*(2*(e+δ)):=by
   refine sum_le_sum fun T _=> ?_
   have hs:T.card≤2*t:=by simpa using Finset.card_le_univ T
   exact ff hq hp hi hk hn he hd hs (aP.left y) (z T) (hz T) (U T)
    (fun x=>hg x T) (by positivity) (fun x=>hb x T)
  _=_:=by
   simp only[pow_succ,←sum_mul,o9]
   ring
lemma r0(hq:dN q J t δ)(hp:p.eV k e)
  (ht:2*t≤k)(hk:k≤J)(hn:16*t^2+J≤Fi V)
  (he:0≤e)(hd:0≤δ):
  (p.bs q).eV (min (k+t) J) (4*(3:ℝ)^(2*t)*(e+δ)):=by
 let i:=min (k+t) J-2*t
 have hi:i+2*t=min (k+t) J:=by unfold i;omega
 have bh:4*(2*t)^2≤Fi V-i:=by
  rw[show 4*(2*t)^2=16*t^2 by ring]
  omega
 rw[←hi]
 exact extend hq hp (by omega) hk (by omega) he hd bh
end
end jS
end
section
open Finset aj ck ck.au
namespace ck.au
variable{V:Type*}[Ft V][De V]{k:ℕ}{p:au V}{e:ℝ}
lemma bT (p:au V)(k:ℕ):
  bz.bP k p.w↔p.eV k (2*AB (-10*k)):=by
 rw[gG]
 constructor
 ·intro h x
  linarith only[h x]
 ·intro h x
  linarith only[h x]
lemma eV.wV(hp:p.eV k e)(x:aa V k)(A:Fn (aa V k)):
  |(∑ g, if ab k g x ∈ A then p.w g else 0) -
    (A.card:ℝ)/Fi (aa V k)| ≤e/2:=by
 let f:=fun y:aa V k=>if y∈A then(1:ℝ)else 0
 have h:=hp x (fun y=>2*f y-1) (by intro y;unfold f;split<;>norm_num)
 have hA:(fR V).E (fun g=>f (ab k g x))=
   (A.card:ℝ)/Fi (aa V k):=by
  rw[jQ]
  simp only[f,mul_ite,mul_one,mul_zero,←sum_filter,filter_mem_eq_inter,univ_inter,
   sum_const,nsmul_eq_mul,div_eq_mul_inv]
 have hB:p.E (fun g=>f (ab k g x))=
   ∑g,if ab k g x∈A then p.w g else 0:=by
  simp only[E,f,mul_ite,mul_one,mul_zero]
 rw[j9,j9,c2,c2,sub_sub_sub_cancel_right,q9,q9,hA,hB,
  ←mul_sub,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]at h
 linarith only[h]
end ck.au
namespace af
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{W D J:ℕ}{σ:au V}
lemma jT (g2:∀g∈S,g⁻¹∈S)(h:bY S W)
  (hn:9≤Fi V)
  (hD:(100/aU)*rq (Fi V)≤D)
  (hJ:D<J)(fh:(J:ℝ)≤(1+aU/1000)*D)
  (i5:(J:ℝ)≤(1-dB)*aq S W)
  (j7:(J:ℝ)≤(Fi V:ℝ)^((1:ℝ)/1000))
  (dD:σ.ax S W)(b0:∀g,σ.w g⁻¹=σ.w g)
  (bS:bz.bP D σ.w):
  ∃(R:ℕ) (ρ:au V),(R:ℝ)≤10^30*W*(rq (Fi V))^2∧
   ρ.ax S R∧(∀g,ρ.w g⁻¹=ρ.w g)∧bz.bP J ρ.w:=by
 let t:=⌊aU*D/rq (Fi V)⌋₊
 let q:=⌈100000*rq (Fi V)⌉₊
 let A:=aU*D
 let ν:=bf.c0 S W σ q
 have hc:jS.dN ν J t (AB (-50*A)):=
  jS.rY g2 h hn hD hJ fh i5 j7 b0 bS
 obtain⟨b,l,hb,ht,jh,hl,hR,yo⟩:=
  ej.iw (Fi V) D J hn hD hJ fh j7
 have bg (k:ℕ) (e:ℝ) (v:au V) (R:ℕ)
   (hk:D≤k) (pY:k<J) (he:0≤e) (hv:v.eV k e) (hs:v.ax S R):
   ∃u:au V,u.eV (min (k+t) J) (4*(3:ℝ)^(2*t)*(e+AB (-50*A)))∧
    u.ax S (R+2*q*W):=
  ⟨v.bs ν,jS.r0 hc hv (ht.trans hk) pY.le jh he (Real.exp_pos _).le,
    hs.bs (bf.support dD q)⟩
 obtain⟨u,hu,vu⟩:=ej.ux (t:=t) (q:=q) A hJ σ
  ((bT σ D).mp bS) dD bg b hb
 obtain⟨ρ,yp,yq,rz⟩:=
  ck.au.fD g2 hu (ej.cv t A D b) vu l hl
 refine⟨2*l*((1+2*b*q)*W),ρ,?_,yq,rz,?_⟩
 ·calc
   _=(2*l*(1+2*b*q):ℝ)*W:=by push_cast;ring
   _≤(10^30*(rq (Fi V))^2)*W:=
    AC hR (AP W)
   _=_:=by ring
 ·apply(bT ρ J).mpr
  intro x f hf
  exact((yp x f hf).trans yo).trans (by linarith only[Real.exp_pos (-10*(J:ℝ))])
end af
end
section
open Finset aj bb b3 ai aC
open ck ck.au af al bf
namespace dC
noncomputable section
def av{A:Type*}[Ft A](f:A→ℝ):ℝ:=
 (Fi A:ℝ)⁻¹*∑x,f x
variable{V:Type*}[Ft V][De V]{i s m D:ℕ}{G C:Type*}[Ft G][Ft C]
lemma kF(hi:i≤ m)(hm:m≤Fi V)(hs:2*s≤D)
  (hn:D≤Fi V)(σ:Eu V→ℝ)(dD:∀g,0≤σ g)
  (bV:∑g,σ g=1)(b0:∀g,σ g⁻¹=σ g){ξ:ℝ}(gv:0≤ξ)
  (bS:∀u:aT (aa V D),(∑x,u x)=0→
    ‖bm σ (ab D) u‖ ≤ξ* ‖u‖)
  (M:aT (aM V m s))
  (W:cb G (aa V i) (Fin s→V))(J:dd W C)(w:G→Eu V)
  (ln:∀g x j,W.p g x j=w g (x j))
  (mG:∀g z,W.s g z=a3 (Fin s) (w g) z)
  (oW:∀x (z t:aa V s),J.b9 (fun g=>a3 (Fin s) (w g)) x z t=
    a2 i σ M (a4 x,z,t))
  (c p δ q5 r R:ℝ)(hc:0≤c)(ks:(∑_x:aa V i,c)=1)
  (iW:0<δ)(hr:0≤r)(hR:0≤R)(cY:q5+δ≤r^2)
  (eu:(max ξ (beta m i (D-2*s)))^2*d6 M≤p*δ^2)
  (hZ:∀x:aa V i,∀v:(Fin s→V)→ℝ,aD aA x v→
    d4 (block (a2 i (ah _) M) (a4 x)) v≤q5*ai.sq v)
  (q:ℕ):
  ∃a:aa V i→ℝ,(∀x,0≤a x)∧c*∑x,a x≤(q:ℝ)*p+r^q*R∧
   ∀f:aa V i→(Fin s→V)→ℝ,cb.aY (aD aA) f→
    (∀x z, |f x z| ≤1)→(∀x,ai.sq (f x)≤R^2)→
    ∀x z, |(W.bg^[q] f) x z| ≤a x:=by
 let gP:=J.b9 (fun g=>a3 (Fin s) (w g))
 let E:=a2 i (aE σ) M
 let Z:=fun x:aa V i=>gP x-block E (a4 x)
 have hE:c*∑x,dk (gP x-Z x)≤p*δ^2:=by
  change c*∑x,dk (gP x-(gP x-block E (a4 x)))≤_
  simp only[sub_sub_cancel]
  rw[ip E c ks]
  exact(jJ hi hm hs hn σ dD bV b0 gv bS M).trans eu
 have hz:∀x v,aD aA x v→d4 (Z x) v≤q5*ai.sq v:=by
  intro x v hv
  apply le_trans _ (hZ x v hv)
  apply le_of_eq
  apply iq x v hv
  intro z t
  simp only[Z,gP,Pi.sub_apply,oW,block,z.injective,t.injective,↓reduceDIte,
   E,et]
  exact sub_sub_cancel (a2 i σ M (a4 x,z,t)) (a2 i (ah _) M (a4 x,z,t))
 let u:=fun g=>a3 (Fin s) (w g)
 let E:=fun x=>dk (J.b9 u x-Z x)
 let db:=fun x=>δ^2<E x
 let _:DecidablePred db:=fun x=>inferInstanceAs (Decidable (δ^2<E x))
 have h0 (x:aa V i):0≤E x:=sum_nonneg fun _ _=>sum_nonneg fun _ _=>sq_nonneg _
 have a7 (x:aa V i) (hx:¬db x) (v:(Fin s→V)→ℝ) (hv:aD aA x v):
   ∑t,J.wt x t*ai.sq (J.c6 u x v t)≤r^2*ai.sq v:=by
  change J.aJ u x v≤_
  rw[J.dm]
  have hb:=ig (J.b9 u x-Z x) v δ iW.le (le_of_not_gt hx)
  rw[ld]at hb
  have h:=AC cY
   (show 0≤ai.sq v from sum_nonneg fun _ _=>sq_nonneg _)
  linarith only[hb,h,hz x v hv]
 have dF:=eT W aA w ln mG
 have e4 (F:aa V i→(Fin s→V)→ℝ) (A:ℝ)
   (hF:cb.aY (aD aA) F)
   (hA:∀y,ai.sq (F y)≤A^2) (x:aa V i) (hx:¬db x):
   ai.sq (W.bg F x)≤(r*A)^2:=by
  apply jE (J.wt x) (J.c6 u x (W.bg F x)) (fun t=>F (J.Y x t))
   _ r A (J.eh x) (J.nO x)
  ·simpa only[ai.sq,pow_two]using J.a8 u mG x F (W.bg F x)
  ·exact a7 x hx _ (dF F hF x)
  ·exact fun _=>hA _
 refine⟨fun x=>W.gU db q x+r^q*R,
  fun x=>add_nonneg (W.cv db q x) (by positivity), ?_, ?_⟩
 ·have Ac:c*(∑_x:aa V i,r^q*R)=r^q*R:=by
   rw[mul_sum,←sum_mul,ks,one_mul]
  rw[sum_add_distrib,mul_add,W.q2,←mul_assoc,mul_comm c (q:ℝ),mul_assoc,Ac]
  exact add_le_add (AE (f4 hc iW E h0 hE)
   (AP q)) le_rfl
 ·intro f hf eR uj
  exact W.kY db _ r R hr hR (gY aA) dF e4 q hf eR uj
variable{S:Fn (Eu V)}{W F:ℕ}
def lN(w:au V)(i:ℕ)(a:aa V i→ℝ):Prop:=
 ∀f:aa V i→(Fin 1→V)→ℝ,cb.aY (aD aA) f→
  (∀x z, |f x z| ≤1)→∀x z, |w.E (fW f x z)| ≤a x
lemma iy(hs:∀g∈S,g⁻¹∈S)
  (hF:∀g∈aw S (2*W),g≠1→(ar g).card≤F)
  (hi:i≤ m)(hm:m≤Fi V)(hn:2≤Fi V-i)
  (hd:2≤D)(hD:D≤Fi V)
  (σ:au V)(b0:∀g,σ.w g⁻¹=σ.w g)(bS:bz.bP D σ.w)
  (p δ r:ℝ)(iW:0<δ)(hr:0≤r)
  (cY:fB S W m i F+δ≤r^2)
  (eu:(max (2*AB (-10*D)) (bb.beta m i (D-2)))^2*
    ((F:ℝ)+(Fi V:ℝ)^((1:ℝ)+m-aq S W))≤p*δ^2)
  (q:ℕ):
  ∃a:aa V i→ℝ,(∀x,0≤a x)∧av a≤(q:ℝ)*p+r^q*Real.sqrt (Fi V:ℝ)∧
   lN (c0 S W σ q) i a:=by
 let u:=aI.a0 (a5 S W m) (ah _)
 have hu (P:ay V m) (l:aa V m) (b:↥(aw S W)):0≤u P l b:=by
  unfold u aI.a0 ah
  split<;>positivity
 have h1 (P:ay V m) (b:↥(aw S W)):
   ∑l,u P l b=ah _ b:=by simp[u,aI.a0]
 have ni (P:ay V m) (l:aa V m) (b c:↥(aw S W))
   (hb:u P l b≠0) (hc:u P l c≠0):
   ∀v∈P.val,a6 S W b v=a6 S W c v:=by
  have he (d:↥(aw S W)) (gQ:u P l d≠0):a5 S W m P d=l:=by
   by_contra hh
   simp[u,aI.a0,hh]at gQ
  exact j3 S W m P b c ((he b hb).trans (he c hc).symm)
 let J:=aX.ta i m 1 hi hm (a6 S W) σ.w (ah _) σ.aK σ.bH
  (fun _=>inv_nonneg.mpr (AP _)) aR u hu h1 ni
 have hp:0<Fi (aa V i):=by
  rw[a1,Nat.descFactorial_pos]
  exact hi.trans hm
 have ks:(∑_x:aa V i,(Fi (aa V i):ℝ)⁻¹)=1:=by
  rw[sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
 have he:=(AE (jb hs (by omega) hm hF)
   (sq_nonneg _)).trans eu
 obtain⟨a,ha,uY,ez⟩:=kF hi hm (by omega:2*1≤D) hD σ.w σ.aK σ.bH b0
  (by positivity:0≤2*AB (-10*D)) (bz.lB σ.w b0 bS)
  (M S W m 1) _ J (aX.jN (a6 S W)) (fun _ _ _=>rfl) (fun _ _=>rfl)
  (eL.jO (a6 S W) σ.w u J rfl) _ p δ _ r _
  (by positivity) ks iW hr (Real.sqrt_nonneg _) cY he (j8 hs hF hi hm hn)
  q
 refine⟨a,ha,uY,?_⟩
 intro f hf eR x z
 rw[og]
 refine ez f hf eR ?_ x z
 intro y
 rw[Real.sq_sqrt (by positivity)]
 simpa only[pow_one]using bX.ir (eR y)
end
end dC
end
section
open ck ck.au aj Finset
namespace dC
noncomputable section
def cq{A:Type*}(f:A→ℝ):Prop:=∀x,0≤f x∧f x≤1
variable{V:Type*}[Ft V][De V]{i:ℕ}
def bo(w:au V)(x:aa V i)(f:aa V i→ℝ):ℝ:=
 w.E (fun g=>f (ab i g x))
def ji(w:au V)(x:aa V i):ℝ:=
 (∑y, |w.an x y-(Fi (aa V i):ℝ)⁻¹|)/2
lemma nq(x:aa V i)(f:aa V i→ℝ):
  bo (fR V) x f=av f:=by
 rw[bo,jQ,←mul_sum,av]
lemma lO(w:au V)(x:aa V i)(f:aa V i→ℝ):
  bo w x f-av f=
   ∑y,(w.an x y-(Fi (aa V i):ℝ)⁻¹)*f y:=by
 rw[←nq x f]
 exact n8 w x f
lemma nr(w:au V)(x:aa V i):
  (∑y,(w.an x y-(Fi (aa V i):ℝ)⁻¹))=0:=by
 have h:=n8 w x (fun _=>1)
 simp only[c2,sub_self,mul_one]at h
 exact h.symm
lemma oh(w:au V)(x:aa V i){f:aa V i→ℝ}
  (hf:cq f):bo w x f≤av f+ji w x:=by
 let r (y:aa V i):=w.an x y-(Fi (aa V i):ℝ)⁻¹
 have ez (y):r y*f y*2≤ |r y| +r y:=by
  rcases le_total 0 (r y)with h | h
  ·rw[abs_of_nonneg h]
   linarith only[mul_le_of_le_one_right h (hf y).2]
  ·rw[abs_of_nonpos h]
   linarith only[mul_nonpos_of_nonpos_of_nonneg h (hf y).1]
 have dg:=sum_le_sum (s:=univ) (fun y _=>ez y)
 have iL:∑y,r y=0:=nr w x
 rw[←sum_mul,sum_add_distrib,iL,add_zero]at dg
 have he:bo w x f-av f=∑y,r y*f y:=lO w x f
 change bo w x f≤av f+(∑y, |r y|)/2
 linarith only[dg,he]
lemma oi(w:au V)(x:aa V i){e:ℝ}
  (h:∀f,cq f→bo w x f≤av f+e):ji w x≤e:=by
 let r (y:aa V i):=w.an x y-(Fi (aa V i):ℝ)⁻¹
 let f (y:aa V i):ℝ:=if 0≤r y then 1 else 0
 have hf:cq f:=by intro y;unfold f;split<;>simp
 have ez (y):r y*f y*2= |r y| +r y:=by
  unfold f
  split
  ·rename_i hy
   rw[abs_of_nonneg hy,mul_one,mul_two]
  ·rename_i hy
   rw[abs_of_neg (lt_of_not_ge hy),mul_zero,zero_mul,neg_add_cancel]
 have dg:=sum_congr (s₁:=univ) rfl (fun y _=>ez y)
 have iL:∑y,r y=0:=nr w x
 rw[←sum_mul,sum_add_distrib,iL,add_zero]at dg
 have he:bo w x f-av f=∑y,r y*f y:=lO w x f
 change(∑y, |r y|)/2≤e
 linarith only[dg,he,h f hf]
lemma nt(w:au V)(x:aa V 0):ji w x=0:=by
 apply le_antisymm
 ·apply oi
  intro f _
  have ht (g:Eu V):ab 0 g x=x:=
   Fu fun j=>Fin.elim0 j
  rw[←nq x f]
  simp only[bo,ht,c2,add_zero,le_rfl]
 ·exact div_nonneg (sum_nonneg fun _ _=>abs_nonneg _) (by norm_num)
lemma uA(w:au V)(f:aa V i→ℝ):
  av (fun y=>bo w y f)=av f:=by
 unfold av bo E
 rw[sum_comm]
 simp only[←mul_sum,Equiv.sum_comp,←sum_mul,w.bH,one_mul]
lemma nv(w:au V){f:aa V i→ℝ}(hf:cq f):
  cq (fun y=>bo w y f):=by
 intro y
 constructor
 ·exact sum_nonneg fun g _=>mul_nonneg (w.aK g) (hf _).1
 ·refine(le_abs_self _).trans (w.lF _ ?_)
  intro g
  rw[abs_of_nonneg (hf _).1]
  exact(hf _).2
lemma r2(w v:au V)(x:aa V i)(f:aa V i→ℝ):
  bo (w.bs v) x f=bo w x (fun y=>bo v y f):=by
 simp only[bo,c3,aQ]
end
end dC
end
section
open Finset aj ck ck.au ai aC bf aP _root_.ag.ao
namespace dC
noncomputable section
variable{V:Type*}[Ft V][De V]{i:ℕ}
def pa(f:aa V (i+1)→ℝ)(x:aa V i):ℝ:=
 (∑y∈ak x,b2 f x (fun _=>y))/((Fi V-i:ℕ):ℝ)
lemma cf{x:aa V i}{z:Fin 1→V}(hz:z 0∈ak x):
  en (aA x) z:=by
 refine⟨fun _ _ _=>Subsingleton.elim _ _, ?_⟩
 intro j
 rw[show j=0 from Subsingleton.elim _ _]
 exact bd.mp hz
lemma ee(y:aa V (i+1)):
  right y 0∈ak (left y):=
 bd.mpr ((ok y).2 0)
lemma cT (x:aa V i):(ak x).card=Fi V-i:=by
 rw[←Fintype.card_coe,ao.card]
lemma fp{x:aa V i}{v:V}(hv:v∈ak x)
  (f:aa V (i+1)→ℝ):
  b2 f x (fun _=>v)=
   f (aP.jg x (fun _:Fin 1=>v) (cf (z:=fun _=>v) hv)):=by
 unfold b2
 rw[dif_pos (cf (z:=fun _=>v) hv)]
lemma mO(f:aa V (i+1)→ℝ):
  ∑x:aa V i,∑v∈ak x,b2 f x (fun _=>v)=∑y,f y:=by
 rw[sum_sigma' (σ:=fun _=>V)]
 refine sum_bij'
  (fun p hp=>aP.jg p.1 (fun _:Fin 1=>p.2)
    (cf (z:=fun _=>p.2) (mem_sigma.mp hp).2))
  (fun y _=>⟨left y,right y 0⟩)
  (fun _ _=>mem_univ _) (fun y _=>mem_sigma.mpr ⟨mem_univ _,ee y⟩)
  ?_ ?_ ?_
 ·rintro⟨x,v⟩ _
  simp only[fm,fF]
 ·intro y _
  have he:(fun _:Fin 1=>right y 0)=right y:=by
   funext j
   rw[show j=0 from Subsingleton.elim _ _]
  simp only[he,lL]
 ·intro p hp
  exact fp (mem_sigma.mp hp).2 f
lemma oj(f:aa V (i+1)→ℝ):av (pa f)=av f:=by
 unfold av pa
 rw[←sum_div,mO,af.a1,af.a1,
  Nat.descFactorial_succ,Nat.cast_mul,mul_inv,div_eq_mul_inv]
 ring
omit [De V]in
lemma df(hi:i<Fi V):
  0<((Fi V-i:ℕ):ℝ):=
 Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)
lemma rg(hi:i<Fi V)(f:aa V i→ℝ):
  av (fun y:aa V (i+1)=>f (left y))=av f:=by
 rw[←oj]
 congr 1
 funext x
 have h (v:V) (hv:v∈ak x):
   b2 (fun y:aa V (i+1)=>f (left y)) x (fun _=>v)=f x:=by
  rw[fp hv,fm]
 unfold pa
 rw[sum_congr rfl h,sum_const,nsmul_eq_mul,cT,mul_comm,
  mul_div_cancel_right₀ _ (df hi).ne']
lemma jj(hi:i<Fi V){f:aa V (i+1)→ℝ}
  (hf:cq f):cq (pa f):=by
 intro x
 have hu (v:V) (hv:v∈ak x):
   0≤b2 f x (fun _=>v)∧b2 f x (fun _=>v)≤1:=by
  rw[fp hv]
  exact hf _
 unfold pa
 refine⟨div_nonneg (sum_nonneg fun v hv=>(hu v hv).1) (df hi).le,
  (div_le_iff₀ (df hi)).mpr ?_⟩
 calc
  _≤∑_v∈ak x,(1:ℝ):=sum_le_sum fun v hv=>(hu v hv).2
  _=_:=by rw[sum_const,nsmul_eq_mul,cT,one_mul,mul_one]
def bW(f:aa V (i+1)→ℝ)(x:aa V i)(z:Fin 1→V):ℝ:=
 if z 0∈ak x then b2 f x z-pa f x else 0
lemma ds (hi:i<Fi V)(f:aa V (i+1)→ℝ)
  (x:aa V i):aD aA x (bW f x):=by
 constructor
 ·intro z hz
  rw[bW,if_neg (fun h=>hz (cf h))]
 ·intro z j
  have hu (y:V):Function.update z j y=(fun _=>y):=by
   funext k
   rw[show k=j from Subsingleton.elim _ _,Function.update_self]
  simp only[bW,hu]
  rw[←sum_filter,filter_mem_eq_inter,univ_inter,sum_sub_distrib,
   sum_const,nsmul_eq_mul,cT,pa,mul_div_cancel₀ _ (df hi).ne',sub_self]
lemma eA(hi:i<Fi V){f:aa V (i+1)→ℝ}
  (hf:cq f)(x:aa V i)(z:Fin 1→V): |bW f x z| ≤1:=by
 unfold bW
 split
 ·rename_i hz
  have hb:=jj hi hf x
  unfold b2
  rw[dif_pos (cf hz)]
  have ra:=hf (aP.jg x z (cf hz))
  exact abs_le.mpr ⟨by linarith only[hb.2,ra.1],by linarith only[hb.1,ra.2]⟩
 ·simp
def lP(w:au V)(i:ℕ)(a:aa V i→ℝ):Prop:=
 ∀f:aa V (i+1)→ℝ,cq f→∀y,
  |bo w y f-bo w (left y) (pa f)| ≤a (left y)
lemma bF{w:au V}{a:aa V i→ℝ}(hi:i<Fi V)
  (hw:lN w i a):lP w i a:=by
 intro f hf y
 have h:=hw (bW f) (ds hi f) (eA hi hf)
  (left y) (right y)
 have he:fW (bW f) (left y) (right y)=
   fun g=>f (ab (i+1) g y)-pa f (ab i g (left y)):=by
  funext g
  unfold fW bW
  rw[←gb,←fo,if_pos (ee _),lM]
 rw[he,j9]at h
 exact h
end
end dC
end
section
namespace dC
open Finset af al
lemma r3{V:Type*}[Ft V][De V]
  {S:Fn (Eu V)}{W:ℕ}(h:bY S W)
  (g:Eu V)(hg:g∈aw S (2*W))(dA:g≠1):
  (ar g).card≤⌊49/100*(Fi V:ℝ)⌋₊:=by
 have hm:=h g hg dA
 have he:=card_filter_add_card_filter_not (s:=(univ:Fn V)) (fun v=>g v=v)
 rw[card_univ]at he
 change 51*Fi V<100*(univ.filter (fun v=>¬g v=v)).card at hm
 have uZ:100*(ar g).card<49*Fi V:=by
  unfold ar
  omega
 have hr:100*((ar g).card:ℝ)<49*Fi V:=by exact_mod_cast uZ
 exact Nat.le_floor (by linarith only[hr])
lemma pb{V:Type*}[Ft V][De V]
  {S:Fn (Eu V)}{W:ℕ}
  (hs:∀g∈S,g⁻¹∈S)(h:bY S W)
  (hn:2≤Fi V)(hT:2≤aq S W)
  (m:ℕ)(hm:m=⌊aq S W-1⌋₊):
  m≤Fi V∧(m:ℝ)≤49/100*(Fi V:ℝ)∧
   (m:ℝ)<aq S W∧aq S W≤(Fi V:ℝ):=by
 have d0 (j:ℕ) (hj:j≤Fi V) (Ad:(j:ℝ)<aq S W):
   (j:ℝ)≤49/100*(Fi V:ℝ):=
  (Nat.cast_le.mpr (fA hs (r3 h) hn hj Ad)).trans
    (Nat.floor_le (by positivity))
 have om:aq S W≤(Fi V:ℝ):=by
  by_contra! he
  have dS:0<(Fi V:ℝ):=Nat.cast_pos.mpr (by omega)
  linarith only[d0 _ le_rfl he,dS]
 have kc:(m:ℝ)<aq S W:=by
  rw[hm]
  exact(Nat.floor_le (by linarith only[hT])).trans_lt (sub_lt_self _ zero_lt_one)
 have ud:m≤Fi V:=Nat.cast_le.mp (kc.le.trans om)
 exact⟨ud,d0 m ud kc,kc,om⟩
end dC
end
section
namespace dC
open Real
lemma lQ{x A:ℝ}(ha:0<A)(hx:x≤-A):
  AB x≤1/A:=by
 rw[←neg_neg x,exp_neg,←one_div]
 exact one_div_le_one_div_of_le ha (by linarith only[hx,add_one_le_exp (-x)])
lemma pc(a:ℝ)(ha:0≤a)(mv:a≤1/2)(t:ℕ):
  a^t≤AB ((t:ℝ)*(-1/2)):=by
 rw[exp_nat_mul]
 exact pow_le_pow_left₀ ha (by linarith only[mv,add_one_le_exp (-1/2)]) _
lemma lA{n F:ℝ}(hn:0<n)(hL:100000000≤rq n)
  (hF:F≤n^((999:ℝ)/1000)):F≤n/100:=by
 rw[rpow_def_of_pos hn]at hF
 calc
  F≤AB (rq n*(999/1000)):=hF
  _=n*AB (rq n*(999/1000)-rq n):=by
   rw[exp_sub,exp_log hn,mul_div_cancel₀ _ hn.ne']
  _≤n*(1/100):=
   AE (lQ (by norm_num) (by linarith only[hL])) hn.le
  _=n/100:=by ring
lemma qz{n m i:ℕ}{F T:ℝ}(hn:(1000:ℝ)≤n)
  (hF:F≤(n:ℝ)/100)(vB:0<F)(kc:(m:ℝ)≤T-1)
  (ud:(m:ℝ)≤49/100*(n:ℝ))(hi:i≤ m)(Ae:i≤⌊F⌋₊):
  ((((⌊F⌋₊-i:ℕ):ℝ)+1)/(((n-i:ℕ):ℝ)-1)+(n:ℝ)^((m:ℝ)-T)+1/8≤(1/2:ℝ)^2):=by
 have sP:(i:ℝ)≤ m:=by exact_mod_cast hi
 have wg:i≤n:=Nat.cast_le.mp (show(i:ℝ)≤n by linarith only[sP,ud,hn])
 have uV:(((⌊F⌋₊-i:ℕ):ℝ)+1)/(((n-i:ℕ):ℝ)-1)≤1/16:=by
  rw[Nat.cast_sub wg]
  apply(div_le_iff₀ (by linarith only[sP,ud,hn]:0<(n:ℝ)-i-1)).mpr
  have kq:((⌊F⌋₊-i:ℕ):ℝ)≤F:=by
   rw[Nat.cast_sub Ae]
   exact(sub_le_self _ (AP _)).trans (Nat.floor_le vB.le)
  linarith only[kq,hF,sP,ud,hn]
 have jU:(n:ℝ)^((m:ℝ)-T)≤1/16:=by
  calc
   _≤(n:ℝ)^(-1:ℝ):=
    rpow_le_rpow_of_exponent_le (by linarith only[hn]) (by linarith only[kc])
   _≤1/16:=by
    rw[rpow_neg_one,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only[hn])
 linarith only[uV,jU]
lemma pd{m i D:ℕ}{F:ℝ}
  (hF:0<F)(aW:1≤rq F)(hm:0<(m:ℝ))(hd:2≤D)
  (gQ:(m:ℝ)/2≤(D:ℝ)-1)(tq:rq F+1024≤(D:ℝ))
  (cG:10000*rq F≤((m-i:ℕ):ℝ)):
  (max (2*AB (-10*D)) (bb.beta m i (D-2)))^2*F^2≤1/256:=by
 rcases max_choice (2*AB (-10*D)) (bb.beta m i (D-2))with he | he
 ·rw[he]
  calc
   _=4*AB (-10*D+rq F+(-10*D+rq F)):=by
    rw[exp_add,exp_add,exp_log hF]
    ring
   _≤4*(1/1024):=
    AE (lQ (by norm_num)
     (by linarith only[tq,aW])) (by norm_num)
   _=_:=by norm_num
 ·rw[he,bb.beta,sq_sqrt (by positivity)]
  have c1:max (1-(((D-2+1:ℕ):ℝ)/m)) 0≤1/2:=by
   refine max_le ?_ (by norm_num)
   rw[Nat.cast_add,Nat.cast_sub hd,Nat.cast_one,Nat.cast_ofNat]
   have hh:1/2≤((D:ℝ)-2+1)/m:=
    (le_div_iff₀ hm).mpr (by linarith only[gQ])
   linarith only[hh]
  calc
   _≤AB (((m-i:ℕ):ℝ)*(-1/2))*F^2:=
    AC (pc _ (le_max_right _ _) c1 _) (sq_nonneg _)
   _=AB (((m-i:ℕ):ℝ)*(-1/2)+(rq F+rq F)):=by
    rw[exp_add,exp_add,exp_log hF,sq]
   _≤1/256:=lQ (by norm_num) (by linarith only[cG,aW])
lemma lR{m n:ℕ}{T F b:ℝ}(hn:(1:ℝ)≤n)(hF:1≤F)
  (kc:(m:ℝ)≤T-1)(hb:b^2*F^2≤1/256):
  b^2*((⌊F⌋₊:ℝ)+(n:ℝ)^((1:ℝ)+m-T))≤(1/F)*(1/8)^2:=by
 have hf:0<F:=by linarith only[hF]
 have jU:(n:ℝ)^((1:ℝ)+m-T)≤1:=by
  refine(rpow_le_rpow_of_exponent_le hn (show 1+(m:ℝ)-T≤0 by linarith only[kc])).trans ?_
  rw[rpow_zero]
 calc
  _≤b^2*(2*F):=AE (by
   linarith only[Nat.floor_le hf.le,jU,hF]) (sq_nonneg _)
  _≤_:=by
   rw[div_mul_eq_mul_div,le_div_iff₀ hf]
   linarith only[hb]
lemma lS{q n:ℕ}{F:ℝ}(hn:(1:ℝ)≤n)
  (hF:0<F)(wh:F≤n)(hq:100*rq n≤(q:ℝ)):
  (1/2:ℝ)^q*sqrt n≤1/F:=by
 have nn:0<(n:ℝ):=by linarith only[hn]
 have hs:sqrt n≤(n:ℝ):=
  sqrt_le_iff.mpr ⟨nn.le,by nlinarith only[hn]⟩
 apply(le_div_iff₀ hF).mpr
 calc
  _≤AB ((q:ℝ)*(-1/2))*n*n:=
   mul_le_mul (mul_le_mul (pc _ (by norm_num) le_rfl q)
    hs (sqrt_nonneg _) (exp_pos _).le) wh hF.le (by positivity)
  _=AB ((q:ℝ)*(-1/2)+rq n+rq n):=by rw[exp_add,exp_add,exp_log nn]
  _≤1:=exp_le_one_iff.mpr (by linarith only[hq,log_nonneg hn])
lemma pe{n k q:ℕ}{F:ℝ}
  (hn:(1:ℝ)≤n)(hL:100000000≤rq n)
  (hF:0<F)(uX:(rq n)^20≤F)(wh:F≤n)
  (hk:(k:ℝ)≤5*(rq n)^4)(hq:q=⌈100*rq (n:ℝ)⌉₊):
  (k:ℝ)*((q:ℝ)*(1/F)+(1/2:ℝ)^q*sqrt n)≤1/16:=by
 have Af:1≤rq n:=by linarith only[hL]
 have gE:(q:ℝ)+1≤102*rq n:=by
  rw[hq]
  have lT:=Nat.ceil_lt_add_one (show 0≤100*rq (n:ℝ) by linarith only[hL])
  linarith only[hL,lT]
 have ts:(k:ℝ)*((q:ℝ)+1)≤F/16:=by
  calc
   _≤(5*(rq n)^4)*(102*rq n):=mul_le_mul hk gE (by positivity) (by positivity)
   _=(8160/16)*(rq n)^5:=by ring
   _≤(rq n/16)*(rq n)^5:=
    AC (by linarith only[hL]) (pow_nonneg (log_nonneg hn) _)
   _=(rq n)^6/16:=by ring
   _≤F/16:=
    div_le_div_of_nonneg_right ((pow_le_pow_right₀ Af (by decide:6≤20)).trans uX)
     (by norm_num)
 have rh:=lS hn hF wh (show 100*rq n≤(q:ℝ) by rw[hq];exact Nat.le_ceil _)
 calc
  _≤(k:ℝ)*((q:ℝ)*(1/F)+1/F):=
   AE (add_le_add le_rfl rh) (AP _)
  _=((k:ℝ)*((q:ℝ)+1))/F:=by ring
  _≤1/16:=(div_le_iff₀ hF).mpr (by linarith only[ts])
lemma lU{n:ℕ}(hn:2≤n)(hL:100000000≤rq (n:ℝ))
  {T F:ℝ}(hT:100000*rq (n:ℝ)≤T)(ue:T≤5*(rq (n:ℝ))^4)
  (hF:(rq (n:ℝ))^20≤F)(uX:F≤(n:ℝ)^((999:ℝ)/1000))
  {m D k q i:ℕ}(hm:m=⌊T-1⌋₊)(hD:D=⌊(1-af.dB)*T⌋₊)
  (hk:k=m-⌈10000*rq F⌉₊)(hq:q=⌈100*rq (n:ℝ)⌉₊)
  (hd:2≤D)(ud:(m:ℝ)≤49/100*(n:ℝ))(wW:m≤⌊F⌋₊)
  (hi:i<k):
  ∃p δ r:ℝ,0<δ∧0≤r∧
   (((⌊F⌋₊-i:ℕ):ℝ)+1)/(((n-i:ℕ):ℝ)-1)+(n:ℝ)^((m:ℝ)-T)+δ≤r^2∧
   (max (2*AB (-10*D)) (bb.beta m i (D-2)))^2*
     ((⌊F⌋₊:ℝ)+(n:ℝ)^((1:ℝ)+m-T))≤p*δ^2∧
   (k:ℝ)*((q:ℝ)*p+r^q*sqrt n)≤1/16:=by
 have zj:(2:ℝ)≤n:=by exact_mod_cast hn
 have nn:0<(n:ℝ):=by linarith only[zj]
 have sR:(1:ℝ)≤n:=by linarith only[zj]
 have dS:(1000:ℝ)≤n:=by linarith only[hL,log_le_sub_one_of_pos nn]
 have yr:rq n≤F:=by
  have hh:=pow_le_pow_right₀ (show 1≤rq n by linarith only[hL]) (by decide:1≤20)
  rw[pow_one]at hh
  exact hh.trans hF
 have hf:0<F:=by linarith only[hL,yr]
 have ra:1≤F:=by linarith only[hL,yr]
 have nV:=lA nn hL uX
 have wh:F≤n:=by linarith only[nV,nn]
 have aW:1≤rq F:=
  (le_log_iff_exp_le hf).mpr (by linarith only[hL,yr,exp_one_lt_three])
 have kc:(m:ℝ)≤T-1:=by
  rw[hm]
  exact Nat.floor_le (by linarith only[hL,hT])
 have uf:k≤ m:=by rw[hk];exact Nat.sub_le _ _
 have p8:i≤ m:=hi.le.trans uf
 have wX:0<(m:ℝ):=by exact_mod_cast(show 0< m by omega)
 have ys:(1-af.dB)*T<(D:ℝ)+1:=by rw[hD];exact Nat.lt_floor_add_one _
 unfold af.dB at ys
 have gQ:(m:ℝ)/2≤(D:ℝ)-1:=by linarith only[ys,kc,hT,hL]
 have tq:rq F+1024≤(D:ℝ):=by
  linarith only[ys,hT,hL,log_le_log hf wh]
 have cG:10000*rq F≤((m-i:ℕ):ℝ):=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
 refine⟨1/F,1/8,1/2,by norm_num,by norm_num,?_,?_,?_⟩
 ·exact qz dS nV hf kc ud p8 (p8.trans wW)
 ·exact lR sR ra kc (pd hf aW wX hd gQ tq cG)
 ·have yt:(k:ℝ)≤ m:=by exact_mod_cast uf
  exact pe sR hL hf hF wh (by linarith only[yt,kc,ue]) hq
end dC
end
end ag
end
section
namespace ag
section
open bb
namespace dC
noncomputable section
def cU(L:ℝ):=AB (-1000*L^2)
end
end dC
end
section
namespace dC
open Finset aj ck
lemma uB{X:Type*}[Ft X][Nonempty X](a b:X→ℝ)
  (ha:∀z,0≤a z)(hb:∀z,0≤b z)
  (Ag:∑z, |a z-(Fi X:ℝ)⁻¹| ≤1/8)
  (Ah:∑z, |b z-(Fi X:ℝ)⁻¹| ≤1/8):
  1/(2*(Fi X:ℝ))≤∑z,a z*b z:=by
 let c:=(Fi X:ℝ)⁻¹
 let d (z:X):=min (a z) (b z)
 have hn:0<(Fi X:ℝ):=Nat.cast_pos.mpr Fintype.card_pos
 have sU:3/4≤∑z,d z:=calc
  _≤∑z,(c- |a z-c| - |b z-c|):=by
   unfold c
   rw[sum_sub_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    mul_inv_cancel₀ hn.ne']
   linarith only[Ag,Ah]
  _≤_:=by
   refine sum_le_sum fun z _=>le_min ?_ ?_
   ·linarith only[neg_le_abs (a z-c),abs_nonneg (b z-c)]
   ·linarith only[neg_le_abs (b z-c),abs_nonneg (a z-c)]
 have sZ:=sum_mul_sq_le_sq_mul_sq univ (fun _:X=>(1:ℝ)) d
 simp only[one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one]at sZ
 have ts:(∑z,d z^2)≤∑z,a z*b z:=by
  refine sum_le_sum fun z _=> ?_
  rw[sq]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _)
   (le_min (ha z) (hb z)) (ha z)
 rw[div_le_iff₀ (by positivity)]
 linarith only[pow_le_pow_left₀ (by norm_num) sU 2,sZ,
  AE ts hn.le]
variable{V:Type*}[Ft V][De V]{k:ℕ}
lemma fG(p:au V)(x y:aa V k):0≤p.an x y:=by
 refine sum_nonneg fun g _=> ?_
 split
 ·exact p.aK _
 ·exact le_rfl
lemma c4(p:au V)(x y:aa V k):
  p.an x y=p.E (fun g=>if ab k g x=y then(1:ℝ)else 0):=by
 simp only[au.an,au.E,mul_ite,mul_one,mul_zero]
lemma g4(p:au V)(x y:aa V k):
  p.reverse.an x y=p.an y x:=by
 apply Fintype.sum_equiv (Equiv.inv _)
 intro g
 change(if ab k g x=y then p.w g⁻¹ else 0)=
  (if ab k g⁻¹ y=x then p.w g⁻¹ else 0)
 have he:ab k g x=y↔ab k g⁻¹ y=x:=by
  constructor
  ·intro h
   rw[←h,←aQ,inv_mul_cancel,bc]
  ·intro h
   rw[←h,←aQ,mul_inv_cancel,bc]
 simp only[he]
lemma r4(p:au V)(x y:aa V k):
  (p.bs p.reverse).an x y=∑z,p.an x z*p.an y z:=by
 have h (z:aa V k):
   p.reverse.E (fun g=>if ab k g z=y then(1:ℝ)else 0)=p.an y z:=
  (c4 p.reverse z y).symm.trans (g4 p z y)
 rw[c4,au.c3]
 simp only[aQ,h]
 exact p.gF x (p.an y)
lemma tu{S:Fn (Eu V)}{k R:ℕ}{p:au V}
  (hs:∀g∈S,g⁻¹∈S)(hp:p.ax S R)(he:p.eV k (1/8)):
  ∃u:au V,u.ax S (2*R)∧∀x y:aa V k,
   1/(2*(Fi (aa V k):ℝ))≤u.an x y:=by
 refine⟨p.bs p.reverse, ?_, ?_⟩
 ·rw[two_mul]
  exact hp.bs (hp.reverse hs)
 ·intro x y
  let:Nonempty (aa V k):=⟨x⟩
  rw[r4]
  have kG:=(au.gG p k _).mp he
  exact uB _ _ (fG p x) (fG p y) (kG x) (kG y)
end dC
end
section
namespace dC
open Finset aj af al bf ck ck.au
noncomputable section
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{W U F k q D m:ℕ}{σ:au V}{b:ℝ}
def cn(w:au V)(k:ℕ)(b:ℝ):Prop:=
 ∀i<k,∃a:aa V i→ℝ,(∀x,0≤a x)∧av a≤b/k∧lN w i a
lemma tw(hs:∀g∈S,g⁻¹∈S)
  (hF:∀g∈aw S (2*W),g≠1→(ar g).card≤F)
  (hk:k≤ m)(hm:(m:ℝ)≤49/100*(Fi V:ℝ))
  (hd:2≤D)(hD:D≤Fi V)
  (b0:∀g,σ.w g⁻¹=σ.w g)(bS:bz.bP D σ.w)
  (eu:∀i<k,∃p δ r:ℝ,0<δ∧0≤r∧
    fB S W m i F+δ≤r^2∧
    (max (2*AB (-10*D)) (bb.beta m i (D-2)))^2*
      ((F:ℝ)+(Fi V:ℝ)^((1:ℝ)+m-aq S W))≤p*δ^2∧
    (k:ℝ)*((q:ℝ)*p+r^q*Real.sqrt (Fi V))≤b):
  cn (c0 S W σ q) k b:=by
 have c1:2*m≤Fi V:=by
  have h:2*(m:ℝ)≤Fi V:=by linarith[AP (α:=ℝ) (Fi V)]
  exact_mod_cast h
 intro i hi
 obtain⟨p,δ,r,iW,hr,cY,tx,vC⟩:=eu i hi
 obtain⟨a,ha,uY,ez⟩:=iy hs hF (hi.le.trans hk)
  (by omega:m≤Fi V) (by omega) hd hD σ b0 bS p δ r iW hr cY tx q
 refine⟨a,ha,uY.trans ?_,ez⟩
 rw[le_div_iff₀ (show(0:ℝ)<k by exact_mod_cast Nat.zero_lt_of_lt hi),mul_comm]
 exact vC
lemma fH(dD:σ.ax S U)(W q:ℕ):
  (c0 S W σ q).ax S (q*(W+U)):=by
 induction q with
 | zero=>
  intro g hg
  have he:g=1:=by by_contra h;simp[c0,kb,h]at hg
  rw[he]
  exact one_mem _ _
 | succ q ih=>
  rw[c0,show(q+1)*(W+U)=U+W+q*(W+U) by ring]
  exact(dD.bs (ga S W)).bs ih
lemma oo{L:ℝ}(hL:100000000≤L)(hk:(k:ℝ)≤5*L^4)
  (hq:q=⌈100*L⌉₊)(W U:ℕ):
  ((2*(k*(q*(W+U))):ℕ):ℝ)≤1010*((W:ℝ)+U)*L^5:=by
 have h:0≤L:=by linarith
 have hc:(q:ℝ)≤101*L:=by
  rw[hq]
  exact(Nat.ceil_lt_add_one (show 0≤100*L by positivity)).le.trans (by linarith)
 push_cast
 calc
  _≤2*(5*L^4*(101*L*((W:ℝ)+U))):=by gcongr
  _=_:=by ring
end
end dC
end
section
open Finset aj ck ck.au bf aP
namespace dC
noncomputable section
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{w:au V}{i k R:ℕ}{e b:ℝ}{a:aa V i→ℝ}
def eW(w:au V)(i:ℕ):=av (fun y:aa V i=>dC.ji w y)
lemma kR{A:Type*}[Ft A]{f g:A→ℝ}(h:∀x,f x≤g x):
  av f≤av g:=
 AE (sum_le_sum fun x _=>h x) (by positivity)
lemma qA{A:Type*}[Ft A](f g:A→ℝ):
  av (fun x=>f x+g x)=av f+av g:=by
 rw[av,sum_add_distrib,mul_add]
 rfl
lemma lP.iM(hw:lP w i a)(hi:i<Fi V)
  (ha:∀y,0≤a y)(B:(aa V (i+1)→ℝ)→ℝ)(hB:Monotone B)
  (yu:∀g,cq g→B (fun y=>g (left y))≤av g+e)
  {f:aa V (i+1)→ℝ}(hf:cq f):
  B (fun y=>bo w y f)≤av f+(e+av a):=by
 let g:=fun x=>min (bo w x (pa f)+a x) 1
 have hg:cq g:=fun x=>⟨le_min
  (add_nonneg (nv w (jj hi hf) x).1 (ha x)) zero_le_one,min_le_right _ _⟩
 have h1 (y:aa V (i+1)):bo w y f≤g (left y):=by
  refine le_min ?_ (nv w hf y).2
  linarith only[(abs_le.mp (hw f hf y)).2]
 have h2:av g≤av (fun x=>bo w x (pa f)+a x):=
  kR fun _=>min_le_left _ _
 rw[qA,uA,oj]at h2
 exact(hB h1).trans ((yu g hg).trans (by linarith only[h2]))
lemma lP.eO(hw:lP w i a)(hi:i<Fi V)
  (ha:∀y,0≤a y)(p:au V)(y:aa V (i+1)):
  dC.ji (p.bs w) y≤dC.ji p (left y)+av a:=by
 apply oi
 intro f hf
 rw[r2]
 refine hw.iM hi ha (bo p y) ?_ ?_ hf
 ·intro g h Ai
  exact sum_le_sum fun u _=>AE (Ai _) (p.aK u)
 ·intro g hg
  exact oh p (left y) hg
lemma tz(k:ℕ)(hb:0≤b):(k:ℝ)*(b/k)≤b:=by
 by_cases hk:k=0
 ·simpa[hk]using hb
 ·rw[mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk)]
lemma cn.u0(hw:cn w k b)(hk:k≤Fi V)(hb:0≤b)
  (hR:w.ax S R):
  ∃p:au V,p.ax S (k*R)∧∀y:aa V k,dC.ji p y≤b:=by
 have sL (j:ℕ) (hj:j≤k):
   ∃p:au V,p.ax S (j*R)∧∀y:aa V j,dC.ji p y≤(j:ℝ)*(b/k):=by
  induction j with
  | zero=>
   refine⟨kb V,?_,fun y=>by rw[nt,Nat.cast_zero,zero_mul]⟩
   intro g hg
   have he:g=1:=by by_contra h;simp[kb,h]at hg
   rw[he]
   exact af.one_mem _ _
  | succ j ih=>
   obtain⟨p,hp,iK⟩:=ih (by omega)
   obtain⟨a,ha,k7,yv⟩:=hw j hj
   have hi:j<Fi V:=by omega
   rw[Nat.succ_mul]
   refine⟨p.bs w,hp.bs hR,fun y=> ?_⟩
   refine((bF hi yv).eO hi ha p y).trans ?_
   rw[Nat.cast_succ,add_mul,one_mul]
   exact add_le_add (iK _) k7
 obtain⟨p,hp,iK⟩:=sL k le_rfl
 exact⟨p,hp,fun y=>(iK y).trans (tz k hb)⟩
end
end dC
end
section
open Finset aj ck ck.au al bf dC
namespace af
noncomputable section
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{W U D:ℕ}{σ:au V}
lemma iz(n:ℕ)(hL:100000000≤rq (n:ℝ)):2≤n:=by
 by_contra! h
 have h1:(n:ℝ)≤1:=by exact_mod_cast(by omega:n≤1)
 linarith only[hL,Real.log_nonpos (AP n) h1]
lemma mP(hs:∀g∈S,g⁻¹∈S)(h:bY S W)
  (hL:100000000≤rq (Fi V))
  (hT:100000*rq (Fi V)≤aq S W)
  (ue:aq S W≤5*rq (Fi V)^4)
  (hD:D=⌊(1-dB)*aq S W⌋₊)
  {F:ℝ}(hF:rq (Fi V)^20≤F)
  (uX:F≤(Fi V:ℝ)^((999:ℝ)/1000))
  (b4:∀g∈aw S (2*W),g≠1→((ar g).card:ℝ)≤F)
  (dD:σ.ax S U)(b0:∀g,σ.w g⁻¹=σ.w g)
  (bS:bz.bP D σ.w):
  let m:=⌊aq S W-1⌋₊
  let k:=m-⌈10000*rq F⌉₊
  ∃(R:ℕ) (u:au V),(R:ℝ)≤1010*((W:ℝ)+U)*rq (Fi V)^5∧
   u.ax S R∧∀x y:aa V k,
      1/(2*(Fi (aa V k):ℝ))≤u.an x y:=by
 intro m k
 have hn:=iz _ hL
 have ht:2≤aq S W:=by linarith only[hL,hT]
 obtain⟨hm,c1,kc,wj⟩:=pb hs h hn ht m rfl
 have d0:∀g∈aw S (2*W),g≠1→(ar g).card≤⌊F⌋₊:=
  fun g hg he=>Nat.le_floor (b4 g hg he)
 have wW:=fA hs d0 hn hm kc
 have hd:2≤D:=by
  rw[hD]
  apply Nat.le_floor
  norm_num[dB]
  linarith only[hT,hL]
 have gQ:D≤Fi V:=by
  rw[hD]
  refine Nat.cast_le (α:=ℝ) |>.mp ((Nat.floor_le ?_).trans ?_)
  ·norm_num[dB]
   linarith only[ht]
  ·unfold dB
   linarith only[wj,ht]
 have uf:k≤ m:=Nat.sub_le _ _
 let q:=⌈100*rq (Fi V)⌉₊
 have hg:cn (c0 S W σ q) k (1/16):=by
  refine tw hs d0 uf c1 hd gQ b0 bS ?_
  intro i hi
  exact lU hn hL hT ue hF uX rfl hD rfl rfl hd c1 wW hi
 obtain⟨p,hp,kG⟩:=hg.u0 (uf.trans hm) (by norm_num) (fH dD W q)
 have he:p.eV k (1/8):=by
  rw[gG]
  intro x
  have jL:=kG x
  unfold dC.ji an at jL
  linarith only[jL]
 obtain⟨u,hu,wY⟩:=dC.tu hs hp he
 have hk:(k:ℝ)≤5*rq (Fi V)^4:=
  (Nat.cast_le.mpr uf).trans (kc.le.trans ue)
 exact⟨_,u,oo (q:=q) hL hk rfl W U,hu,wY⟩
end
end af
end
section
open Finset aj af ck ck.au _root_.ag.ao
namespace cX
noncomputable section
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{j s U:ℕ}{p:au V}
lemma kd(x:aa V j)(s:ℕ):
  Fi (aa ↥(ak x) s)=(Fi V-j).descFactorial s:=by
 rw[a1,ao.card]
lemma r5(V:Type*)[Ft V](j s:ℕ):
  Fi (aa V (j+s))=
   Fi (aa V j)*(Fi V-j).descFactorial s:=by
 rw[a1,a1,Nat.mul_comm]
 simpa only[Nat.add_sub_cancel_left]using
  (Nat.descFactorial_mul_descFactorial (n:=Fi V) (Nat.le_add_right j s)).symm
def dt(S:Fn (Eu V))(U:ℕ)(x:aa V j):=
 (aw S U).image (fun g=>ab j g x)
lemma pg(hp:p.ax S U)(x:aa V j)(hd:dC.ji p x<1/2):
  Fi (aa V j)<2*(dt S U x).card:=by
 let A:=dt S U x
 let f (y:aa V j):=if y∈A then(1:ℝ)else 0
 have he:dC.bo p x f=1:=by
  rw[dC.bo,E,←p.bH]
  refine sum_congr rfl fun g _=> ?_
  by_cases hg:p.w g=0
  ·simp[hg]
  ·have hA:ab j g x∈A:=mem_image.mpr ⟨g,hp g hg,rfl⟩
   simp[f,hA]
 have hu:dC.av f=(A.card:ℝ)/Fi (aa V j):=by
  simp only[dC.av,f,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
   nsmul_eq_mul,mul_one,div_eq_inv_mul]
 have ht:=dC.oh p x (f:=f) (by intro y;unfold f;split<;>norm_num)
 rw[he,hu]at ht
 have ha:0<(Fi (aa V j):ℝ):=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
 have h:(1:ℝ)/2<(A.card:ℝ)/Fi (aa V j):=by linarith only[hd,ht]
 rw[lt_div_iff₀ ha]at h
 have h':(Fi (aa V j):ℝ)<2*A.card:=by linarith only[h]
 exact_mod_cast h'
end
end cX
end
section
namespace cX
open aj Finset ck ck.au _root_.ag.ao aN aP
variable{V:Type*}[Ft V][De V]{j s:ℕ}
def cE(x:aa V j)(z:aa ↥(ak x) s):aa V (j+s):=
 aP.jg x (bR x z)
  ⟨(bR x z).injective,fun a=>bd.mp (z a).property⟩
lemma dU(x:aa V j)(z:aa ↥(ak x) s):
  left (cE x z)=x:=fm _ _ _
lemma du(x:aa V j)(z:aa ↥(ak x) s):
  right (cE x z)=(bR x z:Fin s→V):=fF _ _ _
lemma lV(x:aa V j):
  In (bR (s:=s) x):=by
 intro z t h
 apply Fu
 intro a
 exact Subtype.ext (congrArg (fun u:aa V s=>u a) h)
omit [Ft V] [De V]in
lemma r6{u v:aa V (j+s)}
  (hl:left u=left v)(hr:right u=right v):u=v:=by
 apply Fu
 intro i
 obtain⟨a,rfl⟩:=finSumFinEquiv.surjective i
 cases a with
 | inl b=>exact congrArg (fun x:aa V j=>x b) hl
 | inr b=>exact congrFun hr b
lemma oq(x y:aa V j)(h:Eu V)
  (hh:ab j h x=y)(v:aa ↥(ak x) s):
  ∃t:aa ↥(ak y) s,bR y t=ab s h (bR x v):=by
 subst y
 have ho (a:Fin s):h (v a).val∈ak (ab j h x):=by
  apply bd.mpr
  intro b he
  exact bd.mp (v a).property b (h.injective he)
 refine⟨⟨fun a=>⟨h (v a).val,ho a⟩,?_⟩,rfl⟩
 intro a b he
 exact v.injective (Subtype.ext (h.injective (congrArg Subtype.val he)))
lemma mQ(x y:aa V j)(z:aa ↥(ak x) s)
  (v:aa ↥(ak y) s)(g:Eu V):
  ab (j+s) g (cE x z)=cE y v↔
   ab j g x=y∧ab s g (bR x z)=bR y v:=by
 constructor
 ·intro he
  have hl:=congrArg (left (i:=j) (r:=s)) he
  have hr:=congrArg (right (i:=j) (r:=s)) he
  rw[gb,dU,dU]at hl
  rw[fo,du,du]at hr
  exact⟨hl,Fu (congrFun hr)⟩
 ·rintro⟨hl,hr⟩
  apply r6
  ·rw[gb,dU,dU,hl]
  ·rw[fo,du,du]
   exact congrArg (fun t:aa V s=>(t:Fin s→V)) hr
lemma mR(p:au V)(x y:aa V j)(z:aa ↥(ak x) s)
  (v:aa ↥(ak y) s):
  p.an (cE x z) (cE y v)=
   ∑g,if ab j g x=y∧ab s g (bR x z)=bR y v then p.w g else 0:=by
 simp only[an,mQ]
lemma jf(p:au V)(x y:aa V j)(z:aa ↥(ak x) s):
  (∑v:aa ↥(ak y) s,p.an (cE x z) (cE y v))=
    p.an x y:=by
 simp only[mR]
 rw[sum_comm,an]
 apply sum_congr rfl
 intro g _
 by_cases hg:ab j g x=y
 ·obtain⟨t,ht⟩:=oq x y g hg z
  rw[if_pos hg,sum_eq_single t]
  ·exact if_pos ⟨hg,ht.symm⟩
  ·intro v _ Aj
   exact if_neg (fun h=>Aj (lV y (h.2.symm.trans ht.symm)))
  ·simp
 ·simp[hg]
end cX
end
section
open Finset aj ck ck.au af _root_.ag.ao
namespace cX
noncomputable section
variable{V:Type*}[Ft V][De V]{j s:ℕ}{ε:ℝ}
abbrev uC (x:aa V j) (s:ℕ):=aa ↥(ak x) s
def bC (V:Type*)[Ft V](j:ℕ):ℝ:=Fi (aa V j)
def nw(V:Type*)[Ft V](j s:ℕ):ℝ:=(Fi V-j).descFactorial s
omit [De V]in
lemma r7(hs:j+s≤Fi V):0<nw V j s:=by
 unfold nw
 rw[Nat.cast_pos,Nat.descFactorial_pos]
 omega
lemma r8(V:Type*)[Ft V](j s:ℕ):
  (Fi (aa V (j+s)):ℝ)=bC V j*nw V j s:=by
 rw[r5,Nat.cast_mul]
 rfl
lemma r9(x:aa V j)(s:ℕ):
  (Fi (uC x s):ℝ)=nw V j s:=by
 rw[kd]
 rfl
lemma ph(x:aa V j)(hs:j+s≤Fi V):
  Nonempty (uC x s):=by
 apply Fintype.card_pos_iff.mp
 rw[kd,Nat.descFactorial_pos]
 omega
lemma qB(p:au V)(x y:aa V j)(z:uC x s)
  {γ:ℝ}(hb:0<nw V j s)
  (vD:∀v:uC y s, |bC V j*nw V j s*
    p.an (cE x z) (cE y v)-1| ≤γ):
  |bC V j*p.an x y-1| ≤γ:=by
 have ha:=(abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=univ) fun v _=>vD v)
 rw[sum_sub_distrib,←mul_sum,jf,sum_const,sum_const,card_univ,nsmul_eq_mul,
  nsmul_eq_mul,r9,mul_one,mul_comm (bC V j),mul_assoc,←mul_sub_one,abs_mul,
  abs_of_pos hb]at ha
 exact(mul_le_mul_iff_right₀ hb).mp ha
end
end cX
end
section
namespace cX
open Finset aj ck ck.au
variable{V:Type*}[Ft V][De V]{i k:ℕ}
lemma mS{p:au V}{δ:ℝ}(hi:i≤k)(hk:k≤Fi V)
  (h:∀x y:aa V k, |(Fi (aa V k):ℝ)*p.an x y-1| ≤δ):
  ∀x y:aa V i, |(Fi (aa V i):ℝ)*p.an x y-1| ≤δ:=by
 obtain⟨s,rfl⟩:=Nat.exists_eq_add_of_le hi
 intro x y
 obtain⟨z⟩:=ph x hk
 apply qB p x y z (r7 hk)
 intro v
 rw[←r8]
 exact h (cE x z) (cE y v)
end cX
end
section
open Finset aj ck ck.au cX _root_.ag.ao aN
namespace af
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{U j k r:ℕ}{p:au V}
def sa (S : Fn (Eu V)) (U j r : ℕ) : Prop :=
 ∃x:aa V j,Fi (aa V j)<2*(dt S U x).card∧
  ∃u:au V,u.ax S (2*U)∧(∀g,u.w g≠0→∀t,g (x t)=x t)∧
   ∃w:au ↥(ak x),
        (∀h,w.w h≠0→∃g:Eu V,u.w g≠0∧
          ∀a:↥(ak x),(h a).val=g a.val)∧
        ∀s≤2*r,∀z v:aa ↥(ak x) s,
         w.an z v=u.an (bR x z) (bR x v)∧
         |(Fi (aa ↥(ak x) s):ℝ) * w.an z v - 1| ≤
           ((Fi V-j:ℕ):ℝ)^(-5:ℝ)∧
         1/(2*(Fi (aa ↥(ak x) s):ℝ))≤w.an z v
end af
end
end ag
namespace ag
section
open Finset ck ck.au aj
namespace dv
noncomputable section
variable{X:Type*}[Ft X][De X]
def u1(x y:X)(h:x≠y):aa X 2 where
 toFun i:=if i=0 then x else y
 inj':=by
  intro i j he
  by_cases hi:i=0<;>by_cases hj:j=0
  ·exact hi.trans hj.symm
  ·exact(h (by simpa only[hi,hj,↓reduceIte]using he)).elim
  ·exact(h (by simpa only[hi,hj,↓reduceIte]using he.symm)).elim
  ·omega
end
end dv
end
section
namespace dv
noncomputable section
def xQ(i:ℕ):=min ((3/2:ℝ)^i/10000) 1
lemma eB:1/2≤rq 2∧rq 2≤5/6:=by
 have hl:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2⁻¹)
 rw[Real.log_inv]at hl
 have hu:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<4/3)
 have hv:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<3/2)
 have he:rq (4/3)+rq (3/2)=rq 2:=by
  rw[←Real.log_mul (by norm_num) (by norm_num)]
  norm_num
 exact⟨by linarith only[hl],by linarith only[hu,hv,he]⟩
lemma lW (n j : ℕ) (hn : 2 ≤ n) (hL : 100000000 ≤ rq n)
  (hu:(j:ℝ)≤(n:ℝ)^((999:ℝ)/1000)+1):
  let N:=n-j
  2≤N∧(n:ℝ)^((999:ℝ)/1000)<(N:ℝ)∧
   (n:ℝ)/2≤(N:ℝ)-1∧rq n-1/1000≤rq N:=by
 intro N
 have dS:0<(n:ℝ):=by positivity
 have ef:100000000≤(n:ℝ):=by
  have h:=Real.add_one_le_exp (rq n)
  rw[Real.exp_log dS]at h
  linarith only[hL,h]
 have hF:100000*(n:ℝ)^((999:ℝ)/1000)≤n:=by
  rw[Real.rpow_def_of_pos dS]
  calc
   _≤AB (rq n/1000)*AB (rq n*(999/1000)):=
    AC
          (by linarith only[hL,Real.add_one_le_exp (rq n/1000)]) (Real.exp_pos _).le
   _=_:=by
    rw[←Real.exp_add,show rq n/1000+rq n*(999/1000)=rq n
          by ring,Real.exp_log dS]
 have hj:10000*(j:ℝ)≤n:=by linarith only[ef,hF,hu]
 have Ak:j≤n:=by
  have hh:(j:ℝ)≤n:=by linarith only[hj,ef]
  exact_mod_cast hh
 have he:(N:ℝ)=n-(j:ℝ):=Nat.cast_sub Ak
 have hN:(2:ℝ)≤N:=by linarith only[he,ef,hj]
 have hp:0<(N:ℝ):=by linarith only[hN]
 refine⟨by exact_mod_cast hN,by linarith only[he,ef,hj,hF],
  by linarith only[he,ef,hj],?_⟩
 have hr:(n:ℝ)/N≤1+1/1000:=by
  rw[div_le_iff₀ hp]
  linarith only[he,ef,hj]
 have hl:=Real.log_le_sub_one_of_pos (div_pos dS hp)
 rw[Real.log_div dS.ne' hp.ne']at hl
 linarith only[hr,hl]
lemma lX(j:ℕ)(L:ℝ)(hL:100000000≤L)(hl:L≤j):
  let t:=⌊L/2000⌋₊
  1000*t≤j∧1≤t∧(4*(t+1):ℝ)≤L^12∧
   L/10000+3≤(t:ℝ)*rq 2∧
   2*((t:ℝ)*rq 2)+L*(999/1000)≤L-L/10000-3:=by
 intro t
 have ht:(t:ℝ)≤L/2000:=Nat.floor_le (by linarith only[hL])
 have ka:L/2000<(t:ℝ)+1:=Nat.lt_floor_add_one _
 have ec:=AE eB.1 (AP t)
 have uu:=AE eB.2 (AP t)
 have hp:L≤L^12:=by
  simpa only[pow_one]using pow_le_pow_right₀ (show 1≤L by linarith only[hL])
   (show(1:ℕ)≤12 by decide)
 refine⟨?_,?_,by linarith only[ht,hL,hp],
  by linarith only[ec,ka,hL],by linarith only[uu,ht,hL]⟩
 ·have h:1000*(t:ℝ)≤j:=by linarith only[ht,hL,hl]
  exact_mod_cast h
 ·have h:(1:ℝ)≤t:=by linarith only[ka,hL]
  exact_mod_cast h
lemma pb(n j:ℕ)(hn:2≤n)(hL:100000000≤rq n)
  (hl:rq n≤(j:ℝ))(hu:(j:ℝ)≤(n:ℝ)^((999:ℝ)/1000)+1):
  let L:=rq n
  let N:=n-j
  let t:=⌊L/2000⌋₊
  let M:ℕ:=2^t
  let F:=(n:ℝ)^((999:ℝ)/1000)
  2*t≤j∧1≤t∧2≤N∧F<(N:ℝ)∧1000000≤rq N∧
   (4*(t+1):ℝ)≤L^12∧
   (N:ℝ)/M+(M:ℝ)^2*F≤1+((N:ℝ)-1)*(N:ℝ)^(-(1:ℝ)/10000):=by
 intro L N t M F
 obtain⟨hN,hF,c1,aW⟩:=lW n j hn hL hu
 obtain⟨hj,ht,ka,e3,ri⟩:=lX j L hL hl
 change 1000*t≤j at hj
 refine⟨by omega,ht,hN,hF,by linarith only[aW,hL],ka, ?_⟩
 have dS:0<(n:ℝ):=by positivity
 have zk:0<(N:ℝ):=by exact_mod_cast(show 0<n-j by omega)
 have zl:(N:ℝ)≤n:=Nat.cast_le.mpr (Nat.sub_le _ _)
 have hM:(M:ℝ)=AB ((t:ℝ)*rq 2):=by
  rw[Real.exp_nat_mul,Real.exp_log (by norm_num)]
  unfold M
  push_cast
  rfl
 let E:=AB (L-L/10000-3)
 have he:AB L=n:=Real.exp_log dS
 have bI:(N:ℝ)/M≤E:=by
  rw[hM]
  refine(div_le_div_of_nonneg_right zl (Real.exp_pos _).le).trans ?_
  rw[←he,←Real.exp_sub]
  exact Real.exp_le_exp.mpr (by linarith only[e3])
 have bB:(M:ℝ)^2*F≤E:=by
  have hf:F=AB (L*(999/1000)):=Real.rpow_def_of_pos dS _
  rw[hM,hf,sq,←Real.exp_add,←Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only[ri])
 have eG:4*E≤(n:ℝ)*AB (-L/10000):=calc
  _≤AB 3*E:=AC
   (by linarith only[Real.add_one_le_exp 3]) (Real.exp_pos _).le
  _=_:=by
   unfold E
   rw[←he,←Real.exp_add,←Real.exp_add];congr 1;ring
 have qC:AB (-L/10000)≤(N:ℝ)^(-(1:ℝ)/10000):=by
  rw[Real.rpow_def_of_pos zk,Real.exp_le_exp]
  unfold L
  linarith only[Real.log_le_log zk zl]
 refine(add_le_add bI bB).trans (le_trans ?_ (le_add_of_nonneg_left zero_le_one))
 refine le_trans ?_ (mul_le_mul c1 qC (Real.exp_pos _).le
  (by linarith only[c1,dS]))
 linarith only[eG]
lemma mT (j d:ℕ)(hj:100000000≤j)(hd:2*(j/3)≤d):
  (j:ℝ)*rq j≤8*rq d.factorial:=by
 let u:=j/3
 have hu:4≤u:=by unfold u;omega
 have Al:j≤4*u:=by unfold u;omega
 have hud:2*u≤d:=hd
 have qs:(4:ℝ)≤u:=by exact_mod_cast hu
 have wZ:(j:ℝ)≤4*u:=by exact_mod_cast Al
 have os:(1:ℝ)≤j:=by exact_mod_cast(show 1≤j by omega)
 have yw:(j:ℝ)≤(u:ℝ)^2:=by nlinarith only[qs,wZ]
 have hl:=Real.log_le_log (by linarith only[os]:0<(j:ℝ)) yw
 rw[Real.log_pow]at hl
 push_cast at hl
 have jU:u^u≤d.factorial:=calc
  _≤(d+1-u)^u:=Nat.pow_le_pow_left (by omega) _
  _≤d.descFactorial u:=Nat.pow_sub_le_descFactorial d u
  _≤(d-u).factorial*d.descFactorial u:=
   Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  _=_:=Nat.factorial_mul_descFactorial (by omega)
 have aW:rq ((u:ℝ)^u)≤rq d.factorial:=
  Real.log_le_log (by positivity) (by exact_mod_cast jU)
 rw[Real.log_pow]at aW
 have hh:=mul_le_mul wZ hl (Real.log_nonneg os) (by positivity)
 linarith only[hh,aW]
lemma w0(j:ℕ)(hj:100000000≤j):16≤rq j:=by
 have os:(100000000:ℝ)≤j:=by exact_mod_cast hj
 apply(Real.le_log_iff_exp_le (by positivity:0<(j:ℝ))).mpr
 calc
  _=(AB 1)^16:=by rw[Real.exp_one_pow];norm_num
  _≤(3:ℝ)^16:=pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 16
  _≤_:=by linarith only[os]
lemma qD(n j C B:ℕ)(hn:2≤n)(hL:100000000≤rq n)
  (hl:rq n≤(j:ℝ))(hu:(j:ℝ)≤(n:ℝ)^((999:ℝ)/1000)+1)
  (hC:1≤C)(hc:(j-2*⌊rq n/2000⌋₊).factorial≤n*C^25)
  (hB:n.descFactorial j*C≤2*B):
  (j:ℝ)*rq n+(1/1000:ℝ)*j*rq j≤rq B:=by
 obtain⟨hN,_,_,aW⟩:=lW n j hn hL hu
 have ht:=(lX j _ hL hl).1
 let d:=j-2*⌊rq n/2000⌋₊
 have hd:2*(j/3)≤d:=by unfold d;omega
 have hj:100000000≤j:=by
  have hh:(100000000:ℝ)≤j:=hL.trans hl
  exact_mod_cast hh
 have yx:=mT j d hj hd
 have w1:0<n.descFactorial j:=Nat.descFactorial_pos.mpr (by omega)
 have hB':0<B:=by
  have hh:=(Nat.mul_pos w1 (show 0<C from hC)).trans_le hB
  omega
 have tA:rq d.factorial≤rq ((n:ℝ)*(C:ℝ)^25):=by
  have hp:=Nat.factorial_pos d
  apply Real.log_le_log (by positivity)
  exact_mod_cast(show d.factorial≤n*C^25 from hc)
 rw[Real.log_mul (by positivity) (by positivity),Real.log_pow]at tA
 push_cast at tA
 have w2:rq ((n.descFactorial j:ℝ)*C)≤rq (2*(B:ℝ)):=
  Real.log_le_log (by positivity) (by exact_mod_cast hB)
 rw[Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num)
  (by positivity)]at w2
 have w3:(j:ℝ)*(rq n-1/1000)≤rq (n.descFactorial j):=by
  have sY:(n-j)^j≤n.descFactorial j:=
   (Nat.pow_le_pow_left (show n-j≤n+1-j by omega) _).trans
     (Nat.pow_sub_le_descFactorial n j)
  have hh:rq (((n-j:ℕ):ℝ)^j)≤rq (n.descFactorial j):=by
   have hp:0<n-j:=by omega
   exact Real.log_le_log (by positivity) (by exact_mod_cast sY)
  rw[Real.log_pow]at hh
  exact(AE aW (AP j)).trans hh
 have dM:=AE (w0 j hj) (AP j)
 linarith only[yx,tA,w2,w3,dM,hl,hL,eB.2]
end
end dv
end
section
namespace dv
section
variable(t d:ℕ)[NeZero t]
def gH(b:Bool):Eu ((Fin t×Bool)⊕Fin d):=
 let w4:Eu (Fin t×Bool):={
  toFun:=fun p=>(p.1+1,if p.1=0∧b=true then !p.2 else p.2)
  invFun:=fun p=>(p.1-1,if p.1-1=0∧b=true then !p.2 else p.2)
  left_inv:=by
   rintro⟨i,c⟩
   by_cases h:i=0∧b=true<;>simp[h]
  right_inv:=by
   rintro⟨i,c⟩
   refine Prod.ext (sub_add_cancel _ _) ?_
   by_cases h:i-1=0∧b=true<;>simp[h]
 }
 Equiv.sumCongr w4 (Equiv.refl _)
lemma g5(b c:Bool)(i:Fin t):
  gH t d b (.inl (i,c))=
   .inl (i+1,if i=0∧b=true then !c else c):=rfl
def rj:((Fin t×Bool)⊕Fin d)→Bool
 | .inl p=>p.2
 | .inr _=>false
def vE(l:List Bool):Eu ((Fin t×Bool)⊕Fin d):=
 (l.reverse.map (gH t d)).prod
lemma jk(b:Bool)(l:List Bool):
  vE t d (b::l)=vE t d l*gH t d b:=by
 simp[vE,List.prod_append]
lemma lY(l:List Bool)(i:Fin t)(c:Bool)
  (hl:i.val+l.length+1≤t):
  rj t d (vE t d l (.inl (i+1,c)))=c:=by
 induction l generalizing i with
 | nil=>rfl
 | cons b l ih=>
  rw[List.length_cons]at hl
  have hv:(i+1).val=i.val+1:=
   Fin.val_add_one_of_lt' (i:=i) (by omega)
  have hn:i+1≠0:=by
   intro he
   rw[he,Fin.val_zero]at hv
   omega
  rw[jk,Equiv.Perm.mul_apply,g5,if_neg (fun h=>hn h.1)]
  exact ih (i+1) (by omega)
lemma nx(b:Bool)(l:List Bool)(hl:(b::l).length≤t):
  rj t d (vE t d (b::l) (.inl (0,false)))=b:=by
 rw[jk,Equiv.Perm.mul_apply,g5]
 have he:(if(0:Fin t)=0∧b=true then !false else false)=b:=by
  cases b<;>simp
 rw[he]
 exact lY t d l 0 b (by simpa using hl)
lemma uD(u v:List Bool)(he:u.length=v.length)(hu:u.length≤t)
  (h:vE t d u=vE t d v):u=v:=by
 induction u generalizing v with
 | nil=>
  cases v<;>simp_all
 | cons b u ih=>
  cases v with
  | nil=>simp at he
  | cons c v=>
   have hb:b=c:=by
    rw[←nx t d b u hu,h,nx t d c v (he▸hu)]
   subst c
   rw[jk,jk]at h
   have hl:u.length=v.length:=Nat.succ.inj he
   exact congrArg (List.cons b) (ih v hl (Nat.le_of_succ_le hu)
    (mul_right_cancel h))
end
lemma ot(t d:ℕ)(ht:1≤t):
  ∃h:Bool→Eu ((Fin t×Bool)⊕Fin d),
   (∀b v,h b (.inr v)= .inr v)∧
   ∃fN:(Fin t→Bool)→List Bool,(∀w,(fN w).length≤t)∧
    In (fun w=>((fN w).map h).prod):=by
 let:NeZero t:=⟨by omega⟩
 refine⟨gH t d,fun _ _=>rfl,fun w=>(List.ofFn w).reverse,
  fun w=>by simp,?_⟩
 intro u v he
 apply List.ofFn_injective
 exact uD t d _ _ (by simp) (by simp) he
end dv
end
section
namespace dv
open Finset aj af
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{U j:ℕ}
lemma gd(hs:∀g∈S,g⁻¹∈S)(x:aa V j)
  (hx:Fi (aa V j)<2*(cX.dt S U x).card)
  (τ:Eu (Fin j)):
  ∃g∈af.aw S (2*U),∀a,g (x a)=x (τ a):=by
 let A:=cX.dt S U x
 let kS:aa V j→aa V j:=fun y=>τ.toEmbedding.trans y
 have hi:In kS:=by
  intro y z he
  apply Fu
  intro b
  obtain⟨a,rfl⟩:=τ.surjective b
  exact congrArg (fun u:aa V j=>u a) he
 have cw:0<(A∩A.image kS).card:=by
  have he:=card_union_add_card_inter A (A.image kS)
  rw[card_image_of_injective _ hi]at he
  have hu:=card_le_univ (A∪A.image kS)
  change Fi (aa V j)<2*A.card at hx
  omega
 obtain⟨y,hy⟩:=card_pos.mp cw
 obtain⟨ha,hb⟩:=mem_inter.mp hy
 obtain⟨a,Am,rfl⟩:=mem_image.mp ha
 obtain⟨z,hz,he⟩:=mem_image.mp hb
 obtain⟨b,An,rfl⟩:=mem_image.mp hz
 refine⟨b⁻¹*a,cy hs Am An,?_⟩
 intro c
 have hc:b (x (τ c))=a (x c):=congrArg (fun u:aa V j=>u c) he
 change b.symm (a (x c))=_
 rw[←hc,b.symm_apply_apply]
end dv
end
section
namespace dv
open aj Finset af _root_.ag.ao
section
variable{α β:Type*}
def kT (α:Type*)(a:Eu β):Eu (α⊕β):=
 Equiv.sumCongr (Equiv.refl _) a
lemma jV(a:Eu β)(h:Eu (α⊕β))
  (hf:∀y,h (.inr y)= .inr y)(u:α⊕β):
  kT α a (h u)=h (kT α a u):=by
 cases u with
 | inr y=>
  rw[hf]
  exact(hf (a y)).symm
 | inl x=>
  change kT α a (h (.inl x))=h (.inl x)
  cases he:h (.inl x)with
  | inl z=>rfl
  | inr y=>exact(Sum.inl_ne_inr (h.injective (he.trans (hf y).symm))).elim
lemma ke(e:α→β)(H:Bool→Eu α)
  (h:Bool→Eu β)(he:∀b u,h b (e u)=e (H b u))
  (l:List Bool)(u:α):
  (l.map h).prod (e u)=e ((l.map H).prod u):=by
 induction l with
 | nil=>rfl
 | cons b l ih=>
  rw[List.map_cons,List.prod_cons,Equiv.Perm.mul_apply,ih,he]
  rfl
end
variable{V:Type*}[Ft V][De V]{j U:ℕ}{S:Fn (Eu V)}
lemma jl(x:aa V j)(h:Eu V)
  (τ:Eu (Fin j))(he:∀l,h (x l)=x (τ l))(a:V):
  a∈ak x↔h a∈ak x:=by
 rw[bd,bd]
 constructor
 ·intro ha k
  obtain⟨l,rfl⟩:=τ.surjective k
  exact fun hh=>ha l (h.injective (hh.trans (he l).symm))
 ·intro ha l hh
  exact ha (τ l) ((congrArg h hh).trans (he l))
lemma w5(hs:∀g∈S,g⁻¹∈S)(x:aa V j)
  (hx:Fi (aa V j)<2*(cX.dt S U x).card)
  (t:ℕ)(ht:1≤t)(wk:2*t≤j):
  ∃(h:Bool→Eu V) (g:Bool→Eu ↥(ak x))
   (v:Eu (Fin (j-2*t))→Eu V) (fN:(Fin t→Bool)→List Bool),
   (∀b,h b∈aw S (2*U))∧
   (∀b a,(g b a).val=h b a.val)∧
   In v∧
   (∀a,v a∈aw S (2*U))∧
   (∀a b l,v a (h b (x l))=h b (v a (x l)))∧
   (∀w,(fN w).length≤t)∧
   In (fun w=>((fN w).map h).prod)∧
   (∀a,∃τ:Eu (Fin j),∀l,v a (x l)=x (τ l)):=by
 let A:=(Fin t×Bool)⊕Fin (j-2*t)
 let e:A≃Fin j:=Fintype.equivOfCardEq (by
  simp only[A,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega)
 let fW (σ:Eu A):Eu (Fin j):=e.symm.trans (σ.trans e)
 let L (σ:Eu A):=Classical.choose (gd hs x hx (fW σ))
 have kv (σ:Eu A):L σ∈aw S (2*U):=
  (Classical.choose_spec (gd hs x hx (fW σ))).1
 have tB (σ:Eu A) (l:Fin j):L σ (x l)=x (fW σ l):=
  (Classical.choose_spec (gd hs x hx (fW σ))).2 l
 have hL (σ:Eu A) (u:A):L σ (x (e u))=x (e (σ u)):=by
  rw[tB]
  simp[fW]
 have Ao:In L:=by
  intro σ τ he
  apply Equiv.ext
  intro u
  apply e.injective
  apply x.injective
  rw[←hL,←hL,he]
 obtain⟨H,b4,fN,yy,dY⟩:=ot t (j-2*t) ht
 let g (b:Bool):Eu ↥(ak x):=
  (L (H b)).subtypeEquiv (jl x _ (fW (H b)) (tB (H b)))
 let R:=kT (Fin t×Bool) (β:=Fin (j-2*t))
 refine⟨fun b=>L (H b),g,fun a=>L (R a),fN,fun _=>kv _,
  fun _ _=>rfl,?_,fun _=>kv _,?_,yy,?_,fun a=>⟨fW (R a),tB _⟩⟩
 ·intro a b k3
  apply Equiv.ext
  intro y
  exact Sum.inr.inj (congrArg (fun f:Eu A=>f (.inr y)) (Ao k3))
 ·intro a b l
  obtain⟨u,rfl⟩:=e.surjective l
  rw[hL,hL,hL,hL]
  exact congrArg (fun y=>x (e y)) (jV a (H b) (b4 b) u)
 ·intro w w' he
  apply dY
  apply Equiv.ext
  intro u
  apply e.injective
  apply x.injective
  have hw:=ke (fun y:A=>x (e y)) H (fun b=>L (H b))
   (fun b=>hL (H b)) (fN w) u
  have rE:=ke (fun y:A=>x (e y)) H (fun b=>L (H b))
   (fun b=>hL (H b)) (fN w') u
  exact hw.symm.trans ((congrArg (fun f:Eu V=>f (x (e u))) he).trans rE)
end dv
end
section
open Finset aj af _root_.ag.ao al
namespace dv
noncomputable section
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{U t j:ℕ}
lemma gf{h:Bool→Eu V}(hb:∀b,h b∈aw S (2*U))
  (l:List Bool):(l.map h).prod∈aw S (2*U*l.length):=by
 induction l with
 | nil=>exact one_mem _ _
 | cons b l ih=>
  rw[List.length_cons,Nat.mul_succ,Nat.add_comm,List.map_cons,List.prod_cons]
  exact mul_mem (hb b) ih
end
end dv
end
end ag
namespace ag
section
namespace bl
open Finset af aj al
noncomputable section
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{W:ℕ}{g h:Eu V}{X Y:Fn V}
def bK(S:Fn (Eu V))(W:ℕ)(h:Eu V)
  (X:Fn V):Fn (Eu V):=
 (aw S (2*W)).filter fun g=>g*h=h*g∧∀z∈X,g z=z
lemma bO:g∈bK S W h X↔
  g∈aw S (2*W)∧g*h=h*g∧∀z∈X,g z=z:=mem_filter
def cV(C:Fn (Eu V))(U:Fn V):Fn (↥U→V):=
 C.image (fun g z=>g z.val)
lemma ou(hx:X⊆Y):bK S W h Y⊆bK S W h X:=by
 intro g hg
 obtain⟨hb,hc,hf⟩:=bO.mp hg
 exact bO.mpr ⟨hb,hc,fun z hz=>hf z (hx hz)⟩
lemma mU(hg:g∈bK S W h X)(x:V)(hx:x∈ar h):
  g x∈ar h:=by
 have hc:=(bO.mp hg).2.1
 have he:g (h x)=h (g x):=congrArg (fun a:Eu V=>a x) hc
 exact mem_filter.mpr ⟨mem_univ _,he.symm.trans (congrArg g (mem_filter.mp hx).2)⟩
end
end bl
end
section
namespace bl
open Finset af aj al
noncomputable section
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{W k ℓ:ℕ}
def d8(S:Fn (Eu V))(W:ℕ)(p:aa V k):=
 (aw S (3*W)).filter (fun g=>∀i,g (p i)=p i)
lemma pj
  (ht:∀p q:aa V k,∃g∈aw S W,∀i,g (p i)=q i)(p:aa V k):
  (d8 S W p).card*(Fi V).descFactorial k≤(aw S (4*W)).card:=by
 choose v hv he using ht p
 let A:=d8 S W p
 let f:↥A×aa V k→↥(aw S (4*W)):=
  fun b=>⟨v b.2*b.1.val,aF (by omega:W+3*W≤4*W)
   (af.mul_mem (hv _) (mem_filter.mp b.1.property).1)⟩
 have uE (b:↥A×aa V k) (i:Fin k):(f b).val (p i)=b.2 i:=by
  change v b.2 (b.1.val (p i))=_
  rw[(mem_filter.mp b.1.property).2 i,he]
 have dY:In f:=by
  rintro⟨a,x⟩ ⟨b,y⟩ h
  have jd:x=y:=Fu fun i=>
   (uE (a,x) i).symm.trans ((congrArg (fun z=>z.val (p i)) h).trans (uE (b,y) i))
  subst y
  have n1:v x*a.val=v x*b.val:=congrArg Subtype.val h
  exact Prod.ext (Subtype.ext (mul_left_cancel n1)) rfl
 have hc:=Fintype.card_le_of_injective f dY
 rw[Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,af.a1]at hc
 exact hc
omit [Ft V] [De V]in
lemma commute{a b h:Eu V}
  (he:a⁻¹*(h*a)=b⁻¹*(h*b)):(a*b⁻¹)*h=h*(a*b⁻¹):=by
 suffices ((a*b⁻¹)*h)*b=(h*(a*b⁻¹))*b from mul_right_cancel this
 simp only[mul_assoc,inv_mul_cancel,mul_one]
 rw[←he,mul_inv_cancel_left]
lemma pk{A:Type*}[Ft A]
  (hs:∀g∈S,g⁻¹∈S)(h:Eu V)(hh:h∈aw S W)
  (X:Fn V)(p:aa V k)(v:A→Eu V)
  (hv:∀a,v a∈aw S W)(dY:In v)
  (hX:∀a,∀z∈X,v a z=z)
  (hf:∀a i,h (v a (p i))=v a (p i)):
  Fi A≤(bK S W h X).card*(d8 S W p).card:=by
 let w (a:A):=(v a)⁻¹*(h*v a)
 have hw (a:A):w a∈d8 S W p:=by
  refine mem_filter.mpr ⟨aF (by omega:W+(W+W)≤3*W)
   (af.mul_mem (inv_mem hs (hv a)) (af.mul_mem hh (hv a))),?_⟩
  intro i
  change(v a).symm (h (v a (p i)))=_
  rw[hf,Equiv.symm_apply_apply]
 let Q:=univ.image w
 have sb (q:↥Q):∃a,w a=q.val:=by
  obtain⟨a,_,ha⟩:=mem_image.mp q.property
  exact⟨a,ha⟩
 choose Ap yA using sb
 let fk (a:A):↥Q:=⟨w a,mem_image_of_mem w (mem_univ a)⟩
 let u (a:A):=v (Ap (fk a))
 have tC (a:A):v a*(u a)⁻¹∈bK S W h X:=by
  refine bO.mpr ⟨aF (by omega:W+W≤2*W)
   (af.mul_mem (hv a) (inv_mem hs (hv _))),commute (yA (fk a)).symm,?_⟩
  intro z hz
  change v a ((u a).symm z)=z
  rw[show(u a).symm z=z from(u a).symm_apply_eq.mpr (hX _ z hz).symm,hX _ z hz]
 let mV (a:A):↥(bK S W h X)×↥(d8 S W p):=
  (⟨v a*(u a)⁻¹,tC a⟩,⟨w a,hw a⟩)
 have w6:In mV:=by
  intro a b he
  have rE:w a=w b:=congrArg (fun c=>c.2.val) he
  have hp:fk a=fk b:=Subtype.ext rE
  have eZ:v a*(u a)⁻¹=v b*(u b)⁻¹:=congrArg (fun c=>c.1.val) he
  unfold u at eZ
  rw[hp]at eZ
  exact dY (mul_right_cancel eZ)
 have hc:=Fintype.card_le_of_injective mV w6
 rw[Fintype.card_prod,Fintype.card_coe,Fintype.card_coe]at hc
 exact hc
lemma pl{B:Type*}[De B]
  (hs:∀g∈S,g⁻¹∈S)
  (ht:∀p q:aa V k,∃g∈aw S W,∀i,g (p i)=q i)
  (p:aa V k)(C:Fn (Eu V))(hc:∀g∈C,g∈aw S (2*W))
  (aO:Eu V→B)
  (vF:∀a∈C,∀b∈C,aO a=aO b→∀i,a (p i)=b (p i)):
  C.card≤(C.image aO).card*(d8 S W p).card:=by
 let R:=C.image aO
 have sb (y:↥R):∃g∈aw S W,
   ∀a∈C,aO a=y.val→∀i,g (p i)=a (p i):=by
  obtain⟨b,hb,he⟩:=mem_image.mp y.property
  obtain⟨g,hg,Aq⟩:=ht p (ab k b p)
  exact⟨g,hg,fun a ha hy i=>(Aq i).trans (vF b hb a ha (he.trans hy.symm) i)⟩
 choose v hv he using sb
 let r (a:↥C):↥R:=⟨aO a.val,mem_image_of_mem aO a.property⟩
 have b4 (a:↥C):(v (r a))⁻¹*a.val∈d8 S W p:=by
  refine mem_filter.mpr ⟨aF (by omega:W+2*W≤3*W)
   (af.mul_mem (inv_mem hs (hv _)) (hc _ a.property)),?_⟩
  intro i
  exact(v (r a)).symm_apply_eq.mpr (he (r a) a.val a.property rfl i).symm
 let mV (a:↥C):↥R×↥(d8 S W p):=
  (r a,⟨(v (r a))⁻¹*a.val,b4 a⟩)
 have dY:In mV:=by
  intro a b h
  have hr:r a=r b:=congrArg Prod.fst h
  have hm:(v (r a))⁻¹*a.val=(v (r b))⁻¹*b.val:=congrArg (fun z=>z.2.val) h
  rw[hr]at hm
  exact Subtype.ext (mul_left_cancel hm)
 have ew:=Fintype.card_le_of_injective mV dY
 rw[Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe]at ew
 exact ew
def jm{X Y:Fn V}(e:↥X⊕Fin ℓ≃Fin k)
  (hY:∀y∈Y,y∉X)(z:aa ↥Y ℓ):aa V k:=
 e.symm.toEmbedding.trans
  { toFun := Sum.elim Subtype.val (fun i => (z i).val)
    inj':=by
     rintro(x|i) (y|j) h
     ·exact congrArg Sum.inl (Subtype.ext h)
     ·change x.val=(z j).val at h
      exact(hY _ (z j).property (h▸x.property)).elim
     ·change(z i).val=y.val at h
      exact(hY _ (z i).property (h.symm▸y.property)).elim
     ·exact congrArg Sum.inr (z.injective (Subtype.ext h))}
omit [Ft V] [De V]in
lemma dV{X Y:Fn V}(e:↥X⊕Fin ℓ≃Fin k)
  (hY:∀y∈Y,y∉X)(z:aa ↥Y ℓ)(x:↥X):
  jm e hY z (e (.inl x))=x.val:=by
 change Sum.elim Subtype.val (fun i=>(z i).val) (e.symm (e (.inl x)))=x.val
 rw[Equiv.symm_apply_apply]
 rfl
omit [Ft V] [De V]in
lemma dw{X Y:Fn V}(e:↥X⊕Fin ℓ≃Fin k)
  (hY:∀y∈Y,y∉X)(z:aa ↥Y ℓ)(i:Fin ℓ):
  jm e hY z (e (.inr i))=(z i).val:=by
 change Sum.elim Subtype.val (fun i=>(z i).val) (e.symm (e (.inr i)))=(z i).val
 rw[Equiv.symm_apply_apply]
 rfl
def jW{U:Fn V}(u:aa ↥U ℓ)(g:Eu V):Fin ℓ→V:=
 fun i=>g (u i).val
omit [Ft V]in
lemma mW(C:Fn (Eu V))(U:Fn V)
  (u:aa ↥U ℓ)(hi:∀g∈C,∀a∈U,g a∈U):
  (C.image (jW u)).card≤U.card^ℓ∧
  (C.image (jW u)).card≤(cV C U).card:=by
 constructor
 ·let φ (z:Fin ℓ→↥U):=fun i=>(z i).val
  have dE:C.image (jW u)⊆univ.image φ:=by
   intro y hy
   obtain⟨g,hg,rfl⟩:=mem_image.mp hy
   exact mem_image.mpr ⟨fun i=>⟨g (u i).val,hi g hg _ (u i).property⟩,mem_univ _,rfl⟩
  refine(card_le_card dE).trans (card_image_le.trans ?_)
  rw[card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
 ·let ψ (a:↥U→V):=fun i=>a (u i)
  have dE:C.image (jW u)⊆(cV C U).image ψ:=by
   intro y hy
   obtain⟨g,hg,rfl⟩:=mem_image.mp hy
   exact mem_image.mpr ⟨fun a=>g a.val,mem_image_of_mem _ hg,rfl⟩
  exact(card_le_card dE).trans card_image_le
lemma mX(hs:∀g∈S,g⁻¹∈S)(h:Eu V)(hh:h∈aw S W)
  (ht:∀p q:aa V k,∃g∈aw S W,∀i,g (p i)=q i)
  (X U:Fn V)(hx:X⊆ar h)(ha:X.card≤k)
  (hu:U⊆ar h\X)(bh:k-X.card≤U.card)
  (hi:∀g∈bK S W h X,∀a∈U,g a∈U):
  ∃M:ℕ,((ar h).card-X.card).descFactorial (k-X.card)*
    ((Fi V).descFactorial k)^2≤M*(aw S (4*W)).card^2∧
   M≤U.card^(k-X.card)∧M≤(cV (bK S W h X) U).card:=by
 let l:=k-X.card
 let C:=bK S W h X
 let Y:=ar h\X
 let e:↥X⊕Fin l≃Fin k:=Fintype.equivOfCardEq (by
  rw[Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe]
  exact Nat.add_sub_of_le ha)
 obtain⟨u⟩:Nonempty (aa ↥U l):=Function.Embedding.nonempty_of_card_le (by
  rw[Fintype.card_fin,Fintype.card_coe];exact bh)
 have hU:∀y∈U,y∉X:=fun _ hy=>(mem_sdiff.mp (hu hy)).2
 have hY:∀y∈Y,y∉X:=fun _ hy=>(mem_sdiff.mp hy).2
 let p:=jm e hU u
 let q (z:aa ↥Y l):=jm e hY z
 let M:=(C.image (jW u)).card
 refine⟨M,?_,mW C U u hi⟩
 choose v hv he using fun z=>ht p (q z)
 have w7 (z:aa ↥Y l) (x:↥X):v z x.val=x.val:=by
  have ov:=he z (e (.inl x))
  unfold p q at ov
  rwa[dV,dV]at ov
 have lk (z:aa ↥Y l) (i:Fin l):v z (u i).val=(z i).val:=by
  have ov:=he z (e (.inr i))
  unfold p q at ov
  rwa[dw,dw]at ov
 have dY:In v:=by
  intro a b k3
  apply Fu
  intro i
  apply Subtype.ext
  rw[←lk,←lk,k3]
 have b4 (z:aa ↥Y l) (i:Fin k):h (v z (p i))=v z (p i):=by
  rw[he]
  unfold q
  obtain⟨x|a,rfl⟩:=e.surjective i
  ·rw[dV]
   exact(mem_filter.mp (hx x.property)).2
  ·rw[dw]
   exact(mem_filter.mp (mem_sdiff.mp (z a).property).1).2
 have e3:=pk hs h hh X p v hv dY (fun z x hx=>w7 z ⟨x,hx⟩) b4
 rw[af.a1,Fintype.card_coe]at e3
 have vG:Y.card=(ar h).card-X.card:=card_sdiff_of_subset hx
 rw[vG]at e3
 have tD:C.card≤M*(d8 S W p).card:=by
  refine pl hs ht p C (fun _ hg=>(bO.mp hg).1) (jW u) ?_
  intro a ha b hb k3 i
  unfold p
  obtain⟨x|j,rfl⟩:=e.surjective i
  ·rw[dV,(bO.mp ha).2.2 _ x.property,
    (bO.mp hb).2.2 _ x.property]
  ·rw[dw]
   exact congrFun k3 j
 have cp:=pj ht p
 calc
  _≤(M*(d8 S W p).card*(d8 S W p).card)*
    ((Fi V).descFactorial k)^2:=
   Nat.mul_le_mul_right _ (e3.trans (Nat.mul_le_mul_right _ tD))
  _=M*((d8 S W p).card*(Fi V).descFactorial k)^2:=by ring
  _≤_:=Nat.mul_le_mul_left M (Nat.pow_le_pow_left cp 2)
end
end bl
end
section
namespace bl
open Real
lemma lG{k n:ℕ}(hk:100000000≤k)(hn:k^3≤n):
  10000001*k≤n:=by
 calc
  _≤k*k:=Nat.mul_le_mul_right _ (by omega)
  _=k^2:=(sq _).symm
  _≤k^3:=pow_le_pow_right₀ (by omega:1≤k) (by decide)
  _≤n:=hn
lemma gI{n k:ℕ}(hk:100000000≤k)(hn:k^3≤n):
  rq n-1/10000000≤rq ((n-k:ℕ):ℝ):=by
 have hs:=lG hk hn
 have nn:0<(n:ℝ):=Nat.cast_pos.mpr (by omega)
 have hd:0<((n-k:ℕ):ℝ):=Nat.cast_pos.mpr (by omega)
 have hr:(n:ℝ)/((n-k:ℕ):ℝ)≤1+1/10000000:=by
  apply(div_le_iff₀ hd).mpr
  rw[Nat.cast_sub (show k≤n by omega)]
  have nk:10000001*(k:ℝ)≤n:=by exact_mod_cast hs
  linarith only[nk]
 have h:=log_le_sub_one_of_pos (div_pos nn hd)
 rw[log_div nn.ne' hd.ne']at h
 linarith only[h,hr]
lemma pn(n k a:ℕ)(hk:100000000≤k)(hn:k^3≤n)
  (ha:a≤k):
  ((k-a:ℕ):ℝ)*(rq n-1/10000000)≤rq ((n-a).descFactorial (k-a)):=by
 have hs:=lG hk hn
 have hd:0<((n-k:ℕ):ℝ):=Nat.cast_pos.mpr (by omega)
 have jU:(n-k)^(k-a)≤(n-a).descFactorial (k-a):=
  (Nat.pow_le_pow_left (show n-k≤n-a+1-(k-a) by omega) _).trans
    (Nat.pow_sub_le_descFactorial (n-a) (k-a))
 have h:rq (((n-k:ℕ):ℝ)^(k-a))≤rq ((n-a).descFactorial (k-a)):=
  log_le_log (by positivity) (by exact_mod_cast jU)
 rw[log_pow]at h
 exact(AE (gI hk hn) (AP _)).trans h
lemma jn(n f k a B M:ℕ)(hk:100000000≤k)
  (hf:k^3≤f)(xR:f≤n)(ha:4*a≤3*k)(hB:0<B)
  (aW:rq B≤(k:ℝ)*rq n+(1/10000000:ℝ)*k*rq f)
  (ew:(f-a).descFactorial (k-a)*(n.descFactorial k)^2≤M*B^2):
  (f:ℝ)^(((k-a:ℕ):ℝ)-(1/1000000:ℝ)*k)≤M:=by
 have ra:=lG hk hf
 have zm:0<(f:ℝ):=Nat.cast_pos.mpr (by omega)
 have hF:0<(f-a).descFactorial (k-a):=Nat.descFactorial_pos.mpr (by omega)
 have hN:0<n.descFactorial k:=Nat.descFactorial_pos.mpr (by omega)
 have hM:0<M:=by
  by_contra! h
  have hp:=(Nat.mul_pos hF (pow_pos hN 2)).trans_le ew
  rw[show M=0 by omega,zero_mul]at hp
  exact lt_irrefl _ hp
 have hc:rq (((f-a).descFactorial (k-a):ℝ)*(n.descFactorial k:ℝ)^2)≤
   rq ((M:ℝ)*(B:ℝ)^2):=log_le_log (by positivity) (by exact_mod_cast ew)
 rw[log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
  log_pow,log_pow,Nat.cast_ofNat]at hc
 have bI:=pn f k a hk hf (by omega)
 have bB:=pn n k 0 hk (hf.trans xR) (Nat.zero_le _)
 rw[Nat.sub_zero,Nat.sub_zero]at bB
 have w8:1≤rq f:=(le_log_iff_exp_le zm).mpr
  (exp_one_lt_three.le.trans (by exact_mod_cast(show 3≤f by omega)))
 have dM:=AE w8 (AP k)
 have yB:((k-a:ℕ):ℝ)≤k:=Nat.cast_le.mpr (Nat.sub_le _ _)
 rw[rpow_def_of_pos zm]
 apply(le_log_iff_exp_le (Nat.cast_pos.mpr hM)).mp
 linarith only[hc,bI,bB,aW,dM,yB,AP (α:=ℝ) k]
lemma po(f k a u M:ℕ)(hk:100000000≤k)(hf:k^3≤f)
  (ha:4*a≤3*k)
  (hM:(f:ℝ)^(((k-a:ℕ):ℝ)-(1/1000000:ℝ)*k)≤M)
  (hu:M≤u^(k-a)):
  (f:ℝ)^((9999:ℝ)/10000)≤u:=by
 have hs:=lG hk hf
 have eR:(1:ℝ)≤f:=by exact_mod_cast(show 1≤f by omega)
 have yB:(k:ℝ)≤4*((k-a:ℕ):ℝ):=by exact_mod_cast(show k≤4*(k-a) by omega)
 apply le_of_pow_le_pow_left₀ (show k-a≠0 by omega) (AP _)
 rw[←rpow_mul_natCast (AP _)]
 refine(rpow_le_rpow_of_exponent_le eR ?_).trans (hM.trans ?_)
 ·linarith only[yB,AP (α:=ℝ) (k-a)]
 ·exact_mod_cast hu
lemma pq(f k a u M:ℕ)(hk:100000000≤k)(hf:k^3≤f)
  (ha:100000*a≤k)(Ar:u≤f)
  (hM:(f:ℝ)^(((k-a:ℕ):ℝ)-(1/1000000:ℝ)*k)≤M):
  (u:ℝ)^((9998:ℝ)/10000*k)≤M:=by
 have hs:=lG hk hf
 have eR:(1:ℝ)≤f:=by exact_mod_cast(show 1≤f by omega)
 have mv:100000*(a:ℝ)≤k:=by exact_mod_cast ha
 refine(rpow_le_rpow (AP _) (Nat.cast_le.mpr Ar) (by positivity)).trans
  ((rpow_le_rpow_of_exponent_le eR ?_).trans hM)
 rw[Nat.cast_sub (show a≤k by omega)]
 linarith only[mv,AP (α:=ℝ) k]
end bl
end
section
namespace bl
open Finset aj
variable{V:Type*}
lemma fS(C:Fn (Eu V))(Y:Fn V)
  (P:Fn (Eu ↥Y))
  (uF:∀g∈C,∃s∈P,∀y:↥Y,(s y).val=g y.val)
  (g:Eu V)(hg:g∈Subgroup.closure (C:Set (Eu V))):
  ∃s∈Subgroup.closure (P:Set (Eu ↥Y)),∀y:↥Y,(s y).val=g y.val:=by
 let G:=Subgroup.closure (P:Set (Eu ↥Y))
 refine Subgroup.closure_induction
  (p:=fun a _=>∃s∈G,∀y:↥Y,(s y).val=a y.val) ?_ ?_ ?_ ?_ hg
 ·intro a ha
  obtain⟨s,hs,he⟩:=uF a ha
  exact⟨s,Subgroup.subset_closure hs,he⟩
 ·exact⟨1,G.one_mem,fun _=>rfl⟩
 ·rintro a b _ _ ⟨s,hs,he⟩ ⟨t,ht,hf⟩
  refine⟨s*t,G.mul_mem hs ht,fun y=> ?_⟩
  rw[Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,he,hf]
 ·rintro a _ ⟨s,hs,he⟩
  refine⟨s⁻¹,G.inv_mem hs,fun y=> ?_⟩
  apply a.injective
  change a (s.symm y).val=a (a.symm y.val)
  rw[←he,s.apply_symm_apply,a.apply_symm_apply]
lemma lZ[Ft V][De V](C:Fn (Eu V))(Y:Fn V)
  (hp:∀g∈C,∀a∈Y,g a∈Y)
  (ht:∀p q:aa ↥Y 9,∃g∈Subgroup.closure (C:Set (Eu V)),
    ∀i,g (p i).val=(q i).val):
  ∃P:Fn (Eu ↥Y),
   (∀s,s∈P↔∃g∈C,∀y:↥Y,(s y).val=g y.val)∧
   P.card=(cV C Y).card∧
   ∀p q:aa ↥Y 9,∃g∈Subgroup.closure (P:Set (Eu ↥Y)),
    ∀i,g (p i)=q i:=by
 classical
 let P:=univ.filter (fun s:Eu ↥Y=>∃g∈C,∀y:↥Y,(s y).val=g y.val)
 have hP (s:Eu ↥Y):s∈P↔∃g∈C,∀y:↥Y,(s y).val=g y.val:=by
  simp only[P,mem_filter,mem_univ,true_and]
 have uF (g:Eu V) (hg:g∈C):∃s∈P,∀y:↥Y,(s y).val=g y.val:=by
  let f:↥Y→↥Y:=fun y=>⟨g y.val,hp g hg y.val y.property⟩
  have hi:In f:=fun _ _ he=>Subtype.ext (g.injective (congrArg Subtype.val he))
  let s:=Equiv.ofBijective f hi.bijective_of_finite
  exact⟨s,(hP s).mpr ⟨g,hg,fun _=>rfl⟩,fun _=>rfl⟩
 refine⟨P,hP,?_,?_⟩
 ·let R:Eu ↥Y→(↥Y→V):=fun s y=>(s y).val
  have hi:In R:=by
   intro s t he
   exact Equiv.ext (fun y=>Subtype.ext (congrFun he y))
  have p8:P.image R=cV C Y:=by
   ext f
   constructor
   ·intro hf
    obtain⟨s,hs,rfl⟩:=mem_image.mp hf
    obtain⟨g,hg,he⟩:=(hP s).mp hs
    exact mem_image.mpr ⟨g,hg,(funext he).symm⟩
   ·intro hf
    obtain⟨g,hg,rfl⟩:=mem_image.mp hf
    obtain⟨s,hs,he⟩:=uF g hg
    exact mem_image.mpr ⟨s,hs,funext he⟩
  rw[←p8,card_image_of_injective _ hi]
 ·intro p q
  obtain⟨g,hg,he⟩:=ht p q
  obtain⟨s,hs,hf⟩:=fS C Y P uF g hg
  exact⟨s,hs,fun i=>Subtype.ext ((hf (p i)).trans (he i))⟩
end bl
end
section
namespace bl
open Finset aj
noncomputable section
variable{V:Type*}[De V]{X Y Z:Fn V}{G:Subgroup (Eu V)}
def ug(G:Subgroup (Eu V))(Z:Fn V):Subgroup (Eu V) where
 carrier:={g | g∈G∧∀a∈Z,g a=a}
 one_mem':=⟨G.one_mem,fun _ _=>rfl⟩
 mul_mem':=by
  rintro g h ⟨hg,qE⟩ ⟨hh,ov⟩
  refine⟨G.mul_mem hg hh,fun a ha=> ?_⟩
  rw[Equiv.Perm.mul_apply,ov _ ha,qE _ ha]
 inv_mem':=by
  rintro g ⟨hg,qE⟩
  refine⟨G.inv_mem hg,fun a ha=> ?_⟩
  exact g.symm_apply_eq.mpr (qE _ ha).symm
omit [De V]in
lemma dW{g:Eu V}:g∈ug G Z↔g∈G∧∀a∈Z,g a=a:=Iff.rfl
def bu(G:Subgroup (Eu V))(Y:Fn V):Prop:=
 ∀g∈G,∀a∈Y,g a∈Y
def l0(G:Subgroup (Eu V))(Y:Fn V):Prop:=
 ∀a∈Y,∀b∈Y,∃g∈G,g a=b
lemma g6(hy:bu G Y)(Z:Fn V):
  bu (ug G Z) (Y\Z):=by
 intro g hg a ha
 obtain⟨hg,hz⟩:=dW.mp hg
 obtain⟨ha,hn⟩:=mem_sdiff.mp ha
 exact mem_sdiff.mpr ⟨hy _ hg _ ha,fun h=>hn (g.injective (hz (g a) h)▸h)⟩
lemma gg(hy:bu G Y)(hz:bu G Z):bu G (Y\Z):=by
 intro g hg a ha
 obtain⟨ha,hn⟩:=mem_sdiff.mp ha
 refine mem_sdiff.mpr ⟨hy _ hg _ ha,fun h=>hn ?_⟩
 simpa only[show g⁻¹ (g a)=a from g.symm_apply_apply a]using hz g⁻¹ (G.inv_mem hg) (g a) h
lemma jo(hy:bu G Y)(ht:¬l0 G Y):
  ∃A:Fn V,A⊆Y∧A.Nonempty∧(Y\A).Nonempty∧bu G A:=by
 classical
 unfold l0 at ht
 push Not at ht
 obtain⟨x,hx,y,gT,dA⟩:=ht
 let A:=Y.filter fun z=>∃g∈G,g x=z
 refine⟨A,filter_subset _ _,⟨x,mem_filter.mpr ⟨hx,1,G.one_mem,rfl⟩⟩,
  ⟨y,mem_sdiff.mpr ⟨gT,?_⟩⟩,?_⟩
 ·intro h
  obtain⟨g,hg,he⟩:=(mem_filter.mp h).2
  exact dA g hg he
 ·intro g hg z hz
  obtain⟨hz,h,hh,rfl⟩:=mem_filter.mp hz
  exact mem_filter.mpr ⟨hy _ hg _ hz,g*h,G.mul_mem hg hh,rfl⟩
lemma pr(hy:bu G Y)(ht:¬l0 G Y):
  ∃A:Fn V,A⊆Y∧A.Nonempty∧2*A.card≤Y.card∧bu G A:=by
 obtain⟨A,hs,ha,hb,hi⟩:=jo hy ht
 by_cases h:2*A.card≤Y.card
 ·exact⟨A,hs,ha,h,hi⟩
 ·refine⟨Y\A,sdiff_subset,hb,?_,gg hy hi⟩
  rw[card_sdiff_of_subset hs]
  omega
lemma ps (hy:bu G Y)
  (ht:∀Z⊆Y,Z.card≤8→l0 (ug G Z) (Y\Z))
  (p q:aa ↥Y 9):
  ∃g∈G,∀i,g (p i).val=(q i).val:=by
 have sL (s:Fn (Fin 9)):∃g∈G,∀i∈s,g (p i).val=(q i).val:=by
  induction s using Finset.induction_on with
  | empty=>exact⟨1,G.one_mem,by simp⟩
  | @insert i s hi ih=>
   obtain⟨g,hg,he⟩:=ih
   let Z:=s.image fun j=>(q j).val
   have hz:Z⊆Y:=by
    intro a ha
    obtain⟨j,_,rfl⟩:=mem_image.mp ha
    exact(q j).property
   have hn:Z.card≤8:=by
    have hs:=card_le_univ (insert i s)
    rw[card_insert_of_notMem hi,Fintype.card_fin]at hs
    exact card_image_le.trans (by omega)
   have ha:g (p i).val∈Y\Z:=by
    refine mem_sdiff.mpr ⟨hy g hg _ (p i).property,?_⟩
    intro h
    obtain⟨j,hj,os⟩:=mem_image.mp h
    have rJ:=p.injective (Subtype.ext (g.injective ((he j hj).trans os)))
    exact hi (rJ▸hj)
   have hb:(q i).val∈Y\Z:=by
    refine mem_sdiff.mpr ⟨(q i).property,?_⟩
    intro h
    obtain⟨j,hj,os⟩:=mem_image.mp h
    exact hi (q.injective (Subtype.ext os)▸hj)
   obtain⟨u,hu,qs⟩:=ht Z hz hn _ ha _ hb
   obtain⟨hu,b4⟩:=dW.mp hu
   refine⟨u*g,G.mul_mem hu hg,?_⟩
   intro j hj
   rcases mem_insert.mp hj with rfl|h
   ·exact qs
   ·rw[Equiv.Perm.mul_apply,he j h,b4 _ (mem_image_of_mem _ h)]
 obtain⟨g,hg,he⟩:=sL univ
 exact⟨g,hg,fun i=>he i (mem_univ _)⟩
end
end bl
end
section
open Finset
namespace bl
variable{V:Type*}[Ft V][De V]
lemma qF(G:Subgroup (Eu V))(Y:Fn V)
  (hp:∀g∈G,∀a∈Y,g a∈Y)
  (ht:∀a∈Y,∀b∈Y,∃g∈G,g a=b)
  {u v:V}(hu:u∈Y)(hv:v∈Y)
  (D:Fn V)(hD:D⊆Y)(a7:2*D.card<Y.card):
  ∃g∈G,g u∉D∧g v∉D:=by
 classical
 let f (z:V):ℝ:=if z∈D then 1 else 0
 have dg (a:V) (ha:a∈Y):
   (∑g:G,f (g.val a))=(Fi G:ℝ)*(D.card/(Y.card:ℝ)):=by
  let fW (g:G):↥Y:=⟨g.val a,hp _ g.property a ha⟩
  have yC:bL.fc fW:=by
   intro b c
   obtain⟨h,hh,he⟩:=ht b.val b.property c.val c.property
   refine⟨Equiv.mulLeft (⟨h,hh⟩:G),fun g=> ?_⟩
   constructor
   ·intro As
    exact Subtype.ext ((congrArg h (congrArg Subtype.val As)).trans he)
   ·intro yD
    exact Subtype.ext (h.injective ((congrArg Subtype.val yD).trans he.symm))
  have hs:(∑z:↥Y,f z.val)=(D.card:ℝ):=by
   rw[univ_eq_attach,sum_attach]
   simp only[f,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hD,
    sum_const,nsmul_eq_mul,mul_one]
  have h:=bL.cS yC (fun z=>f z.val)
  rw[hs,Fintype.card_coe]at h
  exact h
 by_contra! vH
 have rD:(∑_g:G,(1:ℝ))≤∑g:G,(f (g.val u)+f (g.val v)):=by
  apply sum_le_sum
  intro g _
  by_cases h:g.val u∈D
  ·unfold f
   rw[if_pos h]
   split<;>norm_num
  ·have h':g.val v∈D:=vH g.val g.property h
   simp[f,h,h']
 rw[sum_const,card_univ,nsmul_eq_mul,mul_one,sum_add_distrib,
   dg u hu,dg v hv]at rD
 have hG:0<(Fi G:ℝ):=Nat.cast_pos.mpr Fintype.card_pos
 have hY:0<(Y.card:ℝ):=Nat.cast_pos.mpr (card_pos.mpr ⟨u,hu⟩)
 have bh:2*(D.card:ℝ)<Y.card:=by exact_mod_cast a7
 have c1:(D.card:ℝ)/Y.card<1/2:=(div_lt_iff₀ hY).mpr (by linarith)
 linarith only[rD,mul_lt_mul_of_pos_left c1 hG]
omit [Ft V]in
lemma ow(G:Subgroup (Eu V))(u:V)(B:Fn V)
  (hi:∀g∈G,g u=u→∀a∈B,g a∈B)
  {g k:Eu V}(hg:g∈G)(hk:k∈G)(b4:k (g u)=g u)
  {z:V}(hz:z∈B.image g):k z∈B.image g:=by
 obtain⟨a,ha,rfl⟩:=mem_image.mp hz
 have l1:(g⁻¹*(k*g)) u=u:=by
  change g.symm (k (g u))=u
  rw[b4,Equiv.symm_apply_apply]
 have kv:=hi _ (G.mul_mem (G.inv_mem hg) (G.mul_mem hk hg)) l1 a ha
 exact mem_image.mpr ⟨_,kv,g.apply_symm_apply (k (g a))⟩
lemma fD(G:Subgroup (Eu V))(Y:Fn V)
  (hp:∀g∈G,∀a∈Y,g a∈Y)
  (ht:∀a∈Y,∀b∈Y,∃g∈G,g a=b)
  (u:V)(hu:u∈Y)(B:Fn V)(hb:B.Nonempty)
  (dE:B⊆Y.erase u)
  (hi:∀g∈G,g u=u→∀a∈B,g a∈B)
  (m:ℕ)(hn:4*m<Y.card):
  ∃A U:Fn V,A⊆Y∧A.card=m∧U⊆Y\A∧m≤U.card∧
   U.card≤ m*B.card∧∀g∈G,(∀a∈A,g a=a)→∀z∈U,g z∈U:=by
 induction m with
 | zero=>exact⟨∅,∅,by simp⟩
 | succ m ih=>
  obtain⟨A,U,hA,At,hU,vI,om,ox⟩:=ih (by omega)
  obtain⟨v,hv⟩:=hb
  obtain⟨dA,Au⟩:=mem_erase.mp (dE hv)
  obtain⟨D,hD,Av⟩:=exists_subset_card_eq vI
  have Aw:D⊆Y:=fun _ hz=>(mem_sdiff.mp (hU (hD hz))).1
  have bh:2*(A∪D).card<Y.card:=by
   have dg:=card_union_le A D
   omega
  obtain⟨g,hg,rh,u2⟩:=
   qF G Y hp ht hu Au (A∪D) (union_subset hA Aw) bh
  have Ax:g u∉A:=fun h=>rh (mem_union_left _ h)
  have Ay:g v∉D:=fun h=>u2 (mem_union_right _ h)
  let A':=insert (g u) A
  let U':=(U∪B.image g)\A'
  have Az:U∪B.image g⊆Y:=by
   apply union_subset
   ·exact fun _ hz=>(mem_sdiff.mp (hU hz)).1
   ·intro z hz
    obtain⟨b,sS,rfl⟩:=mem_image.mp hz
    exact hp g hg b (mem_erase.mp (dE sS)).2
  refine⟨A',U',insert_subset (hp g hg u hu) hA,?_,?_,?_,?_,?_⟩
  ·unfold A'
   rw[card_insert_of_notMem Ax,At]
  ·intro z hz
   exact mem_sdiff.mpr ⟨Az (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩
  ·have w9:insert (g v) D⊆U':=by
    apply insert_subset
    ·refine mem_sdiff.mpr ⟨mem_union_right _ (mem_image_of_mem g hv),?_⟩
     intro h
     rcases mem_insert.mp h with he | ha
     ·exact dA (g.injective he)
     ·exact u2 (mem_union_left _ ha)
    ·intro z hz
     refine mem_sdiff.mpr ⟨mem_union_left _ (hD hz),?_⟩
     intro h
     rcases mem_insert.mp h with he | ha
     ·exact rh (mem_union_right _ (he▸hz))
     ·exact(mem_sdiff.mp (hU (hD hz))).2 ha
   have hc:=card_le_card w9
   rwa[card_insert_of_notMem Ay,Av]at hc
  ·rw[Nat.succ_mul]
   exact(card_le_card (sdiff_subset:U'⊆U∪B.image g)).trans
    ((card_union_le _ _).trans (Nat.add_le_add om card_image_le))
  ·intro k hk b4 z hz
   obtain⟨AA,AD⟩:=mem_sdiff.mp hz
   refine mem_sdiff.mpr ⟨?_,?_⟩
   ·rcases mem_union.mp AA with h | h
    ·exact mem_union_left _ (ox k hk (fun a ha=>b4 a (mem_insert_of_mem ha)) z h)
    ·exact mem_union_right _
           (ow G u B hi hg hk (b4 _ (mem_insert_self _ _)) h)
   ·intro h
    have he:k z=z:=k.injective (b4 _ h)
    exact AD (he▸h)
end bl
end
section
namespace bl
open Finset
noncomputable section
def gh(a n:ℕ):=2^a*n^9
lemma jq{a n m:ℕ}(h:m<n):gh a m<gh a n:=
 Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by decide:9≠0)) (by positivity)
lemma se{a b n m:ℕ}(hn:0<n)(hb:b≤a+8)(h:2*m≤n):
  gh b m<gh a n:=by
 by_cases hm:m=0
 ·subst m
  change 0<2^a*n^9
  positivity
 calc
  gh b m≤2^(a+8)*m^9:=
   Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<2) hb)
  _<2^(a+9)*m^9:=Nat.mul_lt_mul_of_pos_right
   (Nat.pow_lt_pow_right (by decide:1<2) (by omega)) (by positivity)
  _=2^a*(2*m)^9:=by rw[pow_add,mul_pow,mul_assoc]
  _≤gh a n:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
lemma sf(a n f k:ℕ)(hn:1≤n)(hf:1≤f)
  (h:gh a n≤gh 0 f)(hk:100000000*rq f≤(k:ℝ)):
  (a:ℝ)≤1000*rq f∧100000*a≤k:=by
 have ra:(1:ℝ)≤f:=by exact_mod_cast hf
 have aW:=Real.log_nonneg ra
 have p7:2^a≤f^9:=by
  have ha:2^a≤gh a n:=Nat.le_mul_of_pos_right _ (by positivity)
  simpa[gh]using ha.trans h
 have la:(2:ℝ)^a≤(f:ℝ)^9:=by exact_mod_cast p7
 have ht:=Real.log_le_log (by positivity) la
 rw[Real.log_pow,Real.log_pow]at ht
 have hl:(1:ℝ)/2≤rq 2:=by
  have hb:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2⁻¹)
  rw[Real.log_inv]at hb
  linarith only[hb]
 have ha:(a:ℝ)≤1000*rq f:=by
  push_cast at ht
  linarith only[aW,ht,AE hl (AP a)]
 exact⟨ha,by exact_mod_cast(show(100000:ℝ)*a≤k by linarith only[ha,hk])⟩
lemma iA(k f:ℕ)(hf:(k:ℝ)≤(f:ℝ)^((1:ℝ)/3)):k^3≤f:=by
 have h:=pow_le_pow_left₀ (AP k) hf 3
 rw[←Real.rpow_mul_natCast (AP f),
  show(1:ℝ)/3*(↑(3:ℕ):ℝ)=1 by norm_num,Real.rpow_one]at h
 exact_mod_cast h
lemma tE(k f:ℕ)(hk:100000000≤k)(hf:k^3≤f):
  (k:ℝ)^2<(f:ℝ)^((9999:ℝ)/10000):=by
 have pY:(1:ℝ)<k:=by exact_mod_cast(show 1<k by omega)
 calc
  (k:ℝ)^2=(k:ℝ)^((2:ℕ):ℝ):=(Real.rpow_natCast _ _).symm
  _<(k:ℝ)^(((3:ℕ):ℝ)*((9999:ℝ)/10000)):=
   Real.rpow_lt_rpow_of_exponent_lt pY (by norm_num)
  _=((k:ℝ)^3)^((9999:ℝ)/10000):=by
   rw[Real.rpow_mul (AP k),Real.rpow_natCast]
  _≤(f:ℝ)^((9999:ℝ)/10000):=
   Real.rpow_le_rpow (by positivity) (by exact_mod_cast hf) (by norm_num)
lemma tF{V:Type*}[Ft V][De V]
  (P:Fn V→Fn V→Prop)(F:Fn V)(h:P ∅ F):
  ∃X Y,P X Y∧∀A B,P A B→ gh X.card Y.card≤gh A.card B.card:=by
 classical
 let s:=(univ:Fn (Fn V×Fn V)).filter (fun q=>P q.1 q.2)
 obtain⟨⟨X,Y⟩,hm,qG⟩:=exists_min_image s
  (fun q=>gh q.1.card q.2.card) ⟨(∅,F),mem_filter.mpr ⟨mem_univ _,h⟩⟩
 exact⟨X,Y,(mem_filter.mp hm).2,fun A B hp=>qG (A,B) (mem_filter.mpr ⟨mem_univ _,hp⟩)⟩
end
end bl
end
end ag
namespace ag
section
namespace bl
open Finset
noncomputable section
variable{V:Type*}[Ft V][De V]{J:Fn V→Subgroup (Eu V)}{X Y Z F:Fn V}{k:ℕ}
def jr(J:Fn V→Subgroup (Eu V)):Prop:=
 ∀X T,J (X∪T)≤ug (J X) T
def xS(J:Fn V→Subgroup (Eu V))(F:Fn V)(k:ℕ):Prop:=
 ∀X⊆F,4*X.card≤3*k→∀U⊆F\X,k-X.card≤U.card→
  bu (J X) U→k^2<U.card
omit [Ft V]in
lemma sg{G:Subgroup (Eu V)}:
  ug G (X∪Z)≤ug (ug G X) Z:=by
 intro g hg
 obtain⟨h,hf⟩:=dW.mp hg
 exact dW.mpr ⟨dW.mpr ⟨h,fun a ha=>hf a (mem_union_left _ ha)⟩,
  fun a ha=>hf a (mem_union_right _ ha)⟩
omit [Ft V]in
lemma l2{T U:Fn V}(hy:Y⊆F\X)(hu:U⊆Y\T):
  U⊆F\(X∪T):=by
 intro z hz
 obtain⟨ha,hb⟩:=mem_sdiff.mp (hu hz)
 obtain⟨hc,hd⟩:=mem_sdiff.mp (hy ha)
 exact mem_sdiff.mpr ⟨hc,fun h=>(mem_union.mp h).elim hd hb⟩
lemma mY(hj:jr J)(cG:xS J F k)(hk:100≤k)
  (hx:X⊆F)(ha:100000*X.card≤k)(hy:Y⊆F\X)
  (hn:k^2<Y.card)(hi:bu (J X) Y)(hz:Z⊆Y)(hs:Z.card≤7)
  (ht:l0 (ug (J X) Z) (Y\Z))
  (u:V)(hu:u∈Y\Z)(B:Fn V)(hb:B.Nonempty)
  (dE:B⊆(Y\Z).erase u)
  (xb:∀g∈ug (J X) Z,g u=u→∀a∈B,g a∈B):
  k≤B.card:=by
 by_contra! a7
 let m:=(k+1)/2
 have jh:4*m<(Y\Z).card:=by
  rw[card_sdiff_of_subset hz]
  have vl:100*k≤k^2:=by rw[sq];exact Nat.mul_le_mul_right _ hk
  unfold m
  omega
 obtain⟨A,U,hA,hc,hU,hl,hh,xc⟩:=
  fD _ _ (g6 hi Z) ht u hu B hb dE xb m jh
 let T:=Z∪A
 have AF:T⊆Y:=union_subset hz (hA.trans sdiff_subset)
 have AG:X∪T⊆F:=union_subset hx (AF.trans (hy.trans sdiff_subset))
 have AH:A⊆X∪T:=subset_union_right.trans subset_union_right
 have hm:m≤(X∪T).card:=hc▸card_le_card AH
 have d0:4*(X∪T).card≤3*k:=by
  have qs:=card_union_le X T
  have ka:T.card≤Z.card+A.card:=card_union_le _ _
  unfold m at hc
  omega
 have AI:U⊆Y\T:=by
  intro x h
  obtain⟨xT,AJ⟩:=mem_sdiff.mp (hU h)
  obtain⟨gT,AK⟩:=mem_sdiff.mp xT
  exact mem_sdiff.mpr ⟨gT,fun h=>(mem_union.mp h).elim AK AJ⟩
 have ec:k-(X∪T).card≤U.card:=by
  unfold m at hm hl
  omega
 have hp:bu (J (X∪T)) U:=by
  intro g hg
  obtain⟨qE,b4⟩:=dW.mp (sg (X:=Z) (Z:=A) (hj X T hg))
  exact xc g qE b4
 have rD:=cG (X∪T) AG d0 U (l2 hy AI) ec hp
 have pZ:m≤k:=by unfold m;omega
 exact rD.not_ge (hh.trans ((Nat.mul_le_mul pZ a7.le).trans_eq (sq k).symm))
end
end bl
end
section
namespace bl
open Finset aj
noncomputable section
variable{V:Type*}[Ft V][De V]{J:Fn V→Subgroup (Eu V)}{X Y F:Fn V}{k:ℕ}
def eC (J:Fn V→Subgroup (Eu V))(F:Fn V)(k:ℕ)
  (X Y:Fn V):Prop:=
 X⊆F∧4*X.card≤3*k∧Y⊆F\X∧k≤Y.card∧bu (J X) Y
def kU(J:Fn V→Subgroup (Eu V))(F:Fn V)(k:ℕ)
  (X Y:Fn V):Prop:=
 ∀A B,eC J F k A B→ gh X.card Y.card≤gh A.card B.card
omit [Ft V]in
lemma mZ(he:eC J F k X Y)(hm:kU J F k X Y)
  (hn:2*k≤Y.card):l0 (J X) Y:=by
 obtain⟨hx,ha,hy,_,hi⟩:=he
 by_contra h
 obtain⟨A,hs,hA,hB,xO⟩:=jo hi h
 have eZ:=card_sdiff_of_subset hs
 have cw:=card_pos.mpr hA
 have zn:=card_pos.mpr hB
 by_cases hl:k≤A.card
 ·exact(jq (a:=X.card) (show A.card<Y.card by omega)).not_ge
   (hm X A ⟨hx,ha,hs.trans hy,hl,xO⟩)
 ·exact(jq (a:=X.card) (show(Y\A).card<Y.card by omega)).not_ge
   (hm X (Y\A) ⟨hx,ha,sdiff_subset.trans hy,by omega,gg hi xO⟩)
lemma pv(hj:jr J)(cG:xS J F k)(hk:100≤k)
  (he:eC J F k X Y)(hm:kU J F k X Y)(ha:100000*X.card≤k)
  (T:Fn V)(hT:T⊆Y)(hs:T.card≤8):
  l0 (ug (J X) T) (Y\T):=by
 have hn:=cG X he.1 he.2.1 Y he.2.2.1
  ((Nat.sub_le _ _).trans he.2.2.2.1) he.2.2.2.2
 have ef:2*k≤Y.card:=
  (Nat.mul_le_mul_right _ (show 2≤k by omega)).trans ((sq k).symm.le.trans hn.le)
 induction T using Finset.induction_on with
 | empty=>
  rw[sdiff_empty]
  intro a ha b hb
  obtain⟨g,hg,qE⟩:=mZ he hm ef a ha b hb
  exact⟨g,dW.mpr ⟨hg,by simp⟩,qE⟩
 | @insert u Z hu ih=>
  obtain⟨u3,hz⟩:=insert_subset_iff.mp hT
  have cp:Z.card≤7:=by rw[card_insert_of_notMem hu]at hs;omega
  have ht:=ih hz (by omega)
  obtain⟨hx,_,hy,_,hi⟩:=he
  by_contra h
  obtain⟨B,dE,hB,c1,hI⟩:=pr (g6 hi (insert u Z)) h
  have xU:B⊆(Y\Z).erase u:=by
   intro a mv
   obtain⟨xV,zo⟩:=mem_sdiff.mp (dE mv)
   exact mem_erase.mpr ⟨fun h=>zo (mem_insert.mpr (Or.inl h)),
    mem_sdiff.mpr ⟨xV,fun h=>zo (mem_insert.mpr (Or.inr h))⟩⟩
  have hb:k≤B.card:=by
   apply mY hj cG hk hx ha hy hn hi hz cp ht u
    (mem_sdiff.mpr ⟨u3,hu⟩) B hB xU
   intro g hg qs
   obtain⟨hg,qE⟩:=dW.mp hg
   refine hI g (dW.mpr ⟨hg,?_⟩)
   intro a h
   rcases mem_insert.mp h with rfl|pZ
   ·exact qs
   ·exact qE a pZ
  have d0:=card_union_le X (insert u Z)
  have AL:eC J F k (X∪insert u Z) B:=
   ⟨union_subset hx (hT.trans (hy.trans sdiff_subset)),by omega,l2 hy dE,
     hb,fun g hg=>hI g (hj _ _ hg)⟩
  have vJ:2*B.card≤Y.card:=c1.trans (card_le_card sdiff_subset)
  exact(se (a:=X.card) (b:=(X∪insert u Z).card)
   (by omega:0<Y.card) (by omega) vJ).not_ge (hm _ _ AL)
lemma kH(hj:jr J)(cG:xS J F k)(hk:100≤k)
  (he:eC J F k X Y)(hm:kU J F k X Y)(ha:100000*X.card≤k)
  (p q:aa ↥Y 9):
  ∃g∈J X,∀i,g (p i).val=(q i).val:=
 ps he.2.2.2.2 (pv hj cG hk he hm ha) p q
end
end bl
end
section
namespace bl
open Finset af aj al
noncomputable section
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{W k:ℕ}{X:Fn V}
def dO(S:Fn (Eu V))(W:ℕ)(h:Eu V)
  (X:Fn V):Subgroup (Eu V):=
 Subgroup.closure (bK S W h X:Set (Eu V))
lemma fI{h g:Eu V}(hg:g∈bK S W h X):
  g∈dO S W h X:=Subgroup.subset_closure hg
lemma iB(S:Fn (Eu V))(W:ℕ)(h:Eu V):
  jr (dO S W h):=by
 intro X T
 rw[dO,Subgroup.closure_le]
 intro g hg
 change g∈bK S W h (X∪T)at hg
 exact dW.mpr ⟨fI (ou subset_union_left hg),
  fun a ha=>(bO.mp hg).2.2 a (mem_union_right _ ha)⟩
lemma kI(S:Fn (Eu V))(W:ℕ)(h:Eu V)
  (X:Fn V):bu (dO S W h X) (ar h):=by
 intro g hg a ha
 have yE:∀z,z∈ar h↔g z∈ar h:=by
  refine Subgroup.closure_induction
   (p:=fun b _=>∀z,z∈ar h↔b z∈ar h) ?_ ?_ ?_ ?_ hg
  ·intro b hb z
   change b∈bK S W h X at hb
   refine⟨mU hb z,fun hz=>mem_filter.mpr ⟨mem_univ _,b.injective ?_⟩⟩
   have hc:b (h z)=h (b z):=
    congrArg (fun s:Eu V=>s z) (bO.mp hb).2.1
   exact hc.trans (mem_filter.mp hz).2
  ·exact fun _=>Iff.rfl
  ·exact fun b c _ _ hb hc z=>(hc z).trans (hb (c z))
  ·intro b _ hb z
   change z∈ar h↔b.symm z∈ar h
   simpa only[b.apply_symm_apply]using(hb (b.symm z)).symm
 exact(yE a).mp ha
lemma eP(hs:∀g∈S,g⁻¹∈S)(h:Eu V)
  (hh:h∈aw S W)(hk:100000000≤k)(hf:k^3≤(ar h).card)
  (ht:∀p q:aa V k,∃g∈aw S W,∀i,g (p i)=q i)
  (aW:rq (aw S (4*W)).card≤(k:ℝ)*rq (Fi V)+
    (1/10000000:ℝ)*k*rq (ar h).card)
  (X U:Fn V)(hx:X⊆ar h)(ha:4*X.card≤3*k)
  (hu:U⊆ar h\X)(bh:k-X.card≤U.card)
  (hi:∀g∈bK S W h X,∀a∈U,g a∈U):
  ∃M:ℕ,((ar h).card:ℝ)^(((k-X.card:ℕ):ℝ)-(1/1000000:ℝ)*k)≤M∧
   M≤U.card^(k-X.card)∧M≤(cV (bK S W h X) U).card∧
   ((ar h).card:ℝ)^((9999:ℝ)/10000)≤U.card:=by
 obtain⟨M,hc,hm,hr⟩:=mX hs h hh ht X U hx (by omega) hu bh hi
 have hB:0<(aw S (4*W)).card:=card_pos.mpr ⟨1,one_mem S _⟩
 have he:=jn _ _ _ _ _ M hk hf (card_le_univ (ar h)) ha hB aW hc
 exact⟨M,he,hm,hr,po _ _ _ _ _ hk hf ha he hm⟩
lemma pw(hs:∀g∈S,g⁻¹∈S)(h:Eu V)
  (hh:h∈aw S W)(hk:100000000≤k)(hf:k^3≤(ar h).card)
  (ht:∀p q:aa V k,∃g∈aw S W,∀i,g (p i)=q i)
  (aW:rq (aw S (4*W)).card≤(k:ℝ)*rq (Fi V)+
    (1/10000000:ℝ)*k*rq (ar h).card):
  xS (dO S W h) (ar h) k:=by
 intro X hx ha U hu bh hi
 obtain⟨_,_,_,_,dM⟩:=eP hs h hh hk hf ht aW X U hx ha hu bh
  (fun g hg=>hi g (fI hg))
 exact_mod_cast(tE _ _ hk hf).trans_le dM
end
end bl
end
section
open Finset aj al bl
namespace af
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{W k:ℕ}
lemma eX (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : Eu V)
  (hh:h∈aw S W)(hk:100000000≤k)
  (yF:100000000*rq (ar h).card≤(k:ℝ))
  (hf:k^3≤(ar h).card)
  (ht:∀p q:aa V k,∃g∈aw S W,∀i,g (p i)=q i)
  (aW:rq (aw S (4*W)).card≤(k:ℝ)*rq (Fi V)+
    (1/10000000:ℝ)*k*rq (ar h).card):
  ∃X Y:Fn V,X⊆ar h∧Y⊆ar h\X∧
   (X.card:ℝ)≤1000*rq (ar h).card∧100000*X.card≤k∧
   ((ar h).card:ℝ)^((9999:ℝ)/10000)≤Y.card∧k≤Y.card∧
   (∀g∈bK S W h X,Y.image g=Y)∧
   (∀p q:aa ↥Y 9,∃g∈dO S W h X,∀i,g (p i).val=(q i).val)∧
   ∃P:Fn (Eu ↥Y),
    (∀s,s∈P↔∃g∈bK S W h X,∀y:↥Y,(s y).val=g y.val)∧
    (Y.card:ℝ)^((9998:ℝ)/10000*k)≤P.card∧
    ∀p q:aa ↥Y 9,∃g∈Subgroup.closure (P:Set (Eu ↥Y)),
          ∀i,g (p i)=q i:=by
 have AM:k≤(ar h).card:=
  (show k≤k^3 by
    simpa only[pow_one]using Nat.pow_le_pow_right (by omega:0<k) (by decide:1≤3)).trans hf
 let J:=dO S W h
 have g7:eC J (ar h) k ∅ (ar h):=
  ⟨empty_subset _,by simp,by simp,AM,kI S W h ∅⟩
 obtain⟨X,Y,he,hm⟩:=tF (eC J (ar h) k) (ar h) g7
 have xd:kU J (ar h) k X Y:=hm
 have cM:gh X.card Y.card≤gh 0 (ar h).card:=hm _ _ g7
 have h9:=kH (iB S W h)
  (pw hs h hh hk hf ht aW) (by omega) he xd
 obtain⟨hx,ha,hy,yG,hi⟩:=he
 obtain⟨uG,a7⟩:=sf _ _ _ _ (by omega:1≤Y.card)
  (by omega:1≤(ar h).card) cM yF
 have hp:∀g∈bK S W h X,∀z∈Y,g z∈Y:=
  fun g hg=>hi g (fI hg)
 obtain⟨M,hM,_,hr,ef⟩:=
  eP hs h hh hk hf ht aW X Y hx ha hy ((Nat.sub_le _ _).trans yG) hp
 have xe:=pq _ _ _ _ M hk hf a7
  (card_le_card (hy.trans sdiff_subset)) hM
 have zq:=h9 a7
 obtain⟨P,hP,hc,qH⟩:=lZ _ Y hp zq
 refine⟨X,Y,hx,hy,uG,a7,ef,yG,?_,zq,P,hP,?_,qH⟩
 ·intro g hg
  apply eq_of_subset_of_card_le
  ·intro z hz
   obtain⟨x,tG,rfl⟩:=mem_image.mp hz
   exact hp g hg x tG
  ·exact(card_image_of_injective Y g.injective).symm.le
 ·rw[hc]
  exact xe.trans (Nat.cast_le.mpr hr)
end af
end
section
namespace bE
open Finset ck ck.au aj al
noncomputable section
variable{V:Type*}[Ft V][De V]
def bJ(h g:Eu V):=g*h*g⁻¹
def vK(p:au V):Prop:=
 ∀a b:aa V 2, |(Fi (aa V 2):ℝ)*p.an a b-1| ≤
  (Fi V:ℝ)^(-3:ℝ)
def aG(p:au V)(P:Eu V→Prop):ℝ:=by
 classical
 exact∑g,if P g then p.w g else 0
def fq(p:au V){q:ℕ}(g:Fin q→Eu V):ℝ:=
 ∏i,p.w (g i)
def dP(h:Eu V){q:ℕ}(g:Fin q→Eu V):=
 (List.ofFn fun i=>bJ h (g i)).prod
def cd(h:Eu V){q:ℕ}(g:Fin q→Eu V):Fn V:=
 univ.filter fun x=>∀i,bJ h (g i) x=x
lemma oy(p:au V){q:ℕ}(g:Fin q→Eu V):0≤fq p g:=
 prod_nonneg fun _ _=>p.aK _
lemma l3(p:au V)(q:ℕ):∑g:Fin q→Eu V,fq p g=1:=by
 unfold fq
 rw[←Fintype.prod_sum (κ:=fun _:Fin q=>Eu V) (fun _=>p.w)]
 simp only[p.bH,prod_const_one]
lemma dx(p:au V)(P:Eu V→Prop):0≤aG p P:=by
 unfold aG
 refine sum_nonneg fun a _=> ?_
 split
 ·exact p.aK a
 ·exact le_rfl
end
end bE
end
section
namespace bE
open Finset af al ck
variable{V:Type*}[Ft V][De V]
lemma gf{S:Fn (Eu V)}{U q:ℕ}{h:Eu V}
  (hs:∀g∈S,g⁻¹∈S)(hh:h∈aw S U)
  (g:Fin q→Eu V)(hg:∀i,g i∈aw S U):
  dP h g∈aw S (3*U*q):=by
 induction q with
 | zero=>exact af.one_mem _ _
 | succ q ih=>
  have h0:bJ h (g 0)∈aw S (3*U):=by
   rw[show 3*U=U+U+U by omega]
   exact af.mul_mem (af.mul_mem (hg 0) hh) (af.inv_mem hs (hg 0))
  rw[dP,List.ofFn_succ,List.prod_cons,Nat.mul_succ,Nat.add_comm]
  exact af.mul_mem h0 (ih (fun i=>g i.succ) (fun i=>hg i.succ))
lemma tH(h:Eu V)(hn:3≤Fi V)
  (hf:(Fi V:ℝ)^((999:ℝ)/1000)<(ar h).card)
  (hm:51*Fi V<100*(univ.filter (fun x=>h x≠x)).card):
  let s:=((ar h).card:ℝ)/(Fi V:ℝ)
  (Fi V:ℝ)^(-(1:ℝ)/1000)<s∧s≤49/100:=by
 have hp:0<(Fi V:ℝ):=Nat.cast_pos.mpr (by omega)
 refine⟨(lt_div_iff₀ hp).mpr ?_,(div_le_iff₀ hp).mpr ?_⟩
 ·have he:(999:ℝ)/1000=-1/1000+1:=by norm_num
  rw[he,Real.rpow_add hp,Real.rpow_one]at hf
  exact hf
 ·have he:=card_filter_add_card_filter_not (s:=(univ:Fn V)) (fun a=>h a=a)
  rw[card_univ]at he
  change 51*Fi V<100*(univ.filter (fun a=>¬h a=a)).card at hm
  have hl:100*(ar h).card<49*Fi V:=by
   unfold ar
   omega
  have hr:100*((ar h).card:ℝ)<49*Fi V:=by exact_mod_cast hl
  linarith only[hr]
end bE
end
section
namespace bE
open Finset ck aj al
noncomputable section
variable{V:Type*}[Ft V][De V]{k:ℕ}
lemma js{A:Type*}[Ft A](p:au V){δ:ℝ}
  (hp:∀z y:aa V k, |(Fi (aa V k):ℝ)*p.an z y-1| ≤δ)
  (P:Eu V→Prop)(a:A→aa V k)(b:aa V k)
  (ha:In a)(he:∀g,P g↔∃i,ab k g (a i)=b):
  (1-δ)*((Fi A:ℝ)/Fi (aa V k))≤aG p P∧
  aG p P≤(1+δ)*((Fi A:ℝ)/Fi (aa V k)):=by
 classical
 have dg:aG p P=∑i,p.an (a i) b:=by
  unfold aG au.an
  rw[sum_comm]
  refine sum_congr rfl fun g _=> ?_
  by_cases h:P g
  ·obtain⟨i,hi⟩:=(he g).mp h
   rw[if_pos h,sum_eq_single i,if_pos hi]
   ·intro j _ hj
    exact if_neg (fun os=>hj (ha ((ab k g).injective (os.trans hi.symm))))
   ·simp
  ·rw[if_neg h]
   exact(sum_eq_zero (fun i _=>if_neg (fun hi=>h ((he g).mpr ⟨i,hi⟩)))).symm
 have hc:0<(Fi (aa V k):ℝ):=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨b⟩)
 have tI (r:ℝ):r*((Fi A:ℝ)/Fi (aa V k))=
   ∑_:A,r/(Fi (aa V k):ℝ):=by
  rw[sum_const,card_univ,nsmul_eq_mul]
  ring
 rw[tI,tI,dg]
 constructor
 ·refine sum_le_sum fun i _=>(div_le_iff₀ hc).mpr ?_
  linarith only[(abs_le.mp (hp (a i) b)).1]
 ·refine sum_le_sum fun i _=>(le_div_iff₀ hc).mpr ?_
  linarith only[(abs_le.mp (hp (a i) b)).2]
def vL(h:Eu V)(z:aa ↥(ar h) k):aa V k where
 toFun i:=(z i).val
 inj' _ _ he:=z.injective (Subtype.ext he)
lemma kg(p:au V){δ:ℝ}
  (hp:∀z y:aa V k, |(Fi (aa V k):ℝ)*p.an z y-1| ≤δ)
  (h:Eu V)(b:aa V k):
  let s:=(Fi (aa ↥(ar h) k):ℝ)/Fi (aa V k)
  (1-δ)*s≤aG p (fun g=>∀i,bJ h g (b i)=b i)∧
    aG p (fun g=>∀i,bJ h g (b i)=b i)≤(1+δ)*s:=by
 apply js p hp _ (vL h) b
 ·intro z y he
  exact Fu fun i=>Subtype.ext
   (congrArg (fun a:aa V k=>a i) he)
 intro g
 constructor
 ·intro hg
  have hf (i:Fin k):g.symm (b i)∈ar h:=by
   refine mem_filter.mpr ⟨mem_univ _,?_⟩
   apply g.injective
   rw[g.apply_symm_apply]
   exact hg i
  let z:aa ↥(ar h) k:=
   ⟨fun i=>⟨g.symm (b i),hf i⟩,
     fun _ _ he=>b.injective (g.symm.injective (congrArg Subtype.val he))⟩
  exact⟨z,Fu fun i=>g.apply_symm_apply _⟩
 ·rintro⟨z,hz⟩ i
  have hi:g (z i).val=b i:=congrArg (fun a:aa V k=>a i) hz
  change g (h (g.symm (b i)))=b i
  rw[←hi,g.symm_apply_apply,(mem_filter.mp (z i).property).2]
def p6(x y:V)(jd:x≠y):aa V 2 where
 toFun i:=if i=0 then x else y
 inj':=by
  intro i j he
  by_cases hi:i=0<;>by_cases hj:j=0
  ·exact hi.trans hj.symm
  ·exact(jd (by simpa only[hi,hj,↓reduceIte]using he)).elim
  ·exact(jd (by simpa only[hi,hj,↓reduceIte]using he.symm)).elim
  ·omega
lemma qI(p:au V)(h:Eu V)(hp:vK p)
  (x y:V)(jd:x≠y):
  aG p (fun g=>bJ h g y=x)≤
   (1+(Fi V:ℝ)^(-3:ℝ))*
     ((((ar h)ᶜ).card:ℝ)/Fi (aa V 2)):=by
 have hm (z:↥(ar h)ᶜ):z.val≠h z.val:=fun he=>
  mem_compl.mp z.property (mem_filter.mpr ⟨mem_univ _,he.symm⟩)
 let a (z:↥(ar h)ᶜ):=p6 z.val (h z.val) (hm z)
 have ha:In a:=fun _ _ he=>Subtype.ext
  (congrArg (fun t:aa V 2=>t 0) he)
 have he (g:Eu V):
   bJ h g y=x↔∃z,ab 2 g (a z)=p6 y x jd.symm:=by
  change g (h (g.symm y))=x↔_
  constructor
  ·intro hv
   have hz:g.symm y∉ar h:=by
    intro kv
    rw[(mem_filter.mp kv).2,g.apply_symm_apply]at hv
    exact jd hv.symm
   refine⟨⟨g.symm y,mem_compl.mpr hz⟩,Fu (fun i=> ?_)⟩
   rcases (show i=0∨i=1 by omega)with rfl | rfl
   ·exact g.apply_symm_apply y
   ·exact hv
  ·rintro⟨z,hz⟩
   have hy:g z.val=y:=congrArg (fun t:aa V 2=>t 0) hz
   have hx:g (h z.val)=x:=congrArg (fun t:aa V 2=>t 1) hz
   rw[←hy,g.symm_apply_apply,hx]
 have h':=(js p hp (fun g=>bJ h g y=x) a _ ha he).2
 rw[Fintype.card_coe]at h'
 exact h'
lemma l4(X:Type*)[Ft X]:
  (Fi (aa X 2):ℝ)=((Fi X:ℝ)-1)*Fi X:=by
 rw[af.a1,Nat.descFactorial_succ,Nat.descFactorial_one]
 by_cases hx:1≤Fi X
 ·rw[Nat.cast_mul,Nat.cast_sub hx,Nat.cast_one]
 ·simp[show Fi X=0 by omega]
lemma sh(n f:ℝ)(hn:3≤n)(hf:0≤f)(kq:f≤n):
  (f-1)*f/((n-1)*n)≤(f/n)^2:=by
 have hp:0<n:=by linarith
 have hq:0<n-1:=by linarith
 field_simp
 linarith only[AC kq hf]
lemma qJ(n m:ℝ)(hn:3≤n)(hm:0≤ m)(kq:m≤n):
  (1+n^(-3:ℝ))*(m/((n-1)*n))≤2/n:=by
 have hp:0<n:=by linarith
 have hq:0<n-1:=by linarith
 have he:n^(-3:ℝ)≤n⁻¹:=by
  rw[←Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
 calc
  _≤(1+n⁻¹)*(n/((n-1)*n)):=
   mul_le_mul (add_le_add le_rfl he) (div_le_div_of_nonneg_right kq (by positivity))
    (by positivity) (by positivity)
  _≤_:=by field_simp;linarith
lemma g8(p:au V)(h:Eu V)
  (hn:3≤Fi V)(hp:vK p):
  let n:=(Fi V:ℝ)
  let s:=((ar h).card:ℝ)/n
  (∀x:V,(1-n^(-3:ℝ))*s≤aG p (fun g=>bJ h g x=x)∧
    aG p (fun g=>bJ h g x=x)≤(1+n^(-3:ℝ))*s)∧
  (∀x y:V,x≠y→aG p (fun g=>bJ h g x=x∧bJ h g y=y)≤
    (1+n^(-3:ℝ))*s^2)∧
  (∀x y:V,x≠y→aG p (fun g=>bJ h g y=x)≤2/n):=by
 intro n s
 have dS:(3:ℝ)≤Fi V:=by exact_mod_cast hn
 refine⟨?_,?_,?_⟩
 ·intro x
  have xf:=cX.mS (by decide:1≤2) (by omega:2≤Fi V) hp
  have hm:=kg p xf h (af.bF x)
  have he:(fun g=>∀i,bJ h g (af.bF x i)=af.bF x i)=
    (fun g=>bJ h g x=x):=by
   funext g
   exact propext ⟨fun h=>h 0,fun h _=>h⟩
  simpa only[he,af.a1,Nat.descFactorial_one,Fintype.card_coe]using hm
 ·intro x y jd
  let b:=p6 x y jd
  have hm:=(kg p hp h b).2
  have he:(fun g=>∀i,bJ h g (b i)=b i)=
    (fun g=>bJ h g x=x∧bJ h g y=y):=by
   funext g
   apply propext
   refine⟨fun hh=>⟨hh 0,hh 1⟩,?_⟩
   intro hh i
   rcases (show i=0∨i=1 by omega)with rfl | rfl
   ·exact hh.1
   ·exact hh.2
  rw[he,l4,l4,Fintype.card_coe]at hm
  refine hm.trans (AE ?_ (by positivity))
  exact sh _ _ dS (by positivity) (Nat.cast_le.mpr (card_le_univ _))
 ·intro x y jd
  have hm:=qI p h hp x y jd
  rw[l4]at hm
  exact hm.trans (qJ _ _ dS (by positivity) (Nat.cast_le.mpr (card_le_univ _)))
end
end bE
end
section
namespace bE
open Finset ck
open scoped Classical
noncomputable section
variable{V:Type*}[Ft V][De V]
lemma eO(p:au V)(q:ℕ)(P:Eu V→Prop):
  (∑g:Fin q→Eu V,if∀i,P (g i)then fq p g else 0)=(aG p P)^q:=by
 let f (a:Eu V):=if P a then p.w a else 0
 have h:(aG p P)^q=∏_i:Fin q,∑a,f a:=by
  rw[prod_const,card_univ,Fintype.card_fin]
  rfl
 rw[h,Fintype.prod_sum (κ:=fun _:Fin q=>Eu V) (fun _=>f)]
 refine sum_congr rfl fun g _=> ?_
 unfold fq f
 rw[Fintype.prod_ite_zero]
 by_cases hg:∀i,P (g i)<;>simp only[hg,↓reduceIte]
lemma gj(s:Fn V):(s.card:ℝ)=
  ∑x:V,if x∈s then(1:ℝ)else 0:=by
 rw[←sum_filter]
 simp
lemma oz(p:au V)(h:Eu V)(q:ℕ):
  (∑g:Fin q→Eu V,fq p g*(cd h g).card)=
    ∑x,(aG p (fun a=>bJ h a x=x))^q:=by
 simp_rw[gj,mul_sum]
 rw[sum_comm]
 refine sum_congr rfl fun x _=> ?_
 rw[←eO]
 refine sum_congr rfl fun g _=> ?_
 by_cases hh:∀i,bJ h (g i) x=x<;>simp[cd,hh]
lemma si(s:Fn V):(s.card:ℝ)^2=
  ∑x:V,∑y:V,if x∈s∧y∈s then(1:ℝ)else 0:=by
 rw[sq,gj,sum_mul]
 refine sum_congr rfl fun x _=> ?_
 rw[mul_sum]
 refine sum_congr rfl fun y _=> ?_
 by_cases hx:x∈s<;>by_cases hy:y∈s<;>simp[hx,hy]
lemma m0(p:au V)(h:Eu V)(q:ℕ):
  (∑g:Fin q→Eu V,fq p g*((cd h g).card:ℝ)^2)=
    ∑x,∑y,(aG p (fun a=>bJ h a x=x∧bJ h a y=y))^q:=by
 simp_rw[si,mul_sum]
 rw[sum_comm]
 refine sum_congr rfl fun x _=> ?_
 rw[sum_comm]
 refine sum_congr rfl fun y _=> ?_
 rw[←eO]
 refine sum_congr rfl fun g _=> ?_
 have he:x∈cd h g∧y∈cd h g↔
   ∀i,bJ h (g i) x=x∧bJ h (g i) y=y:=by
  simp[cd,forall_and]
 by_cases hh:x∈cd h g∧y∈cd h g
 ·rw[if_pos hh,if_pos (he.mp hh),mul_one]
 ·rw[if_neg hh,if_neg (mt he.mpr hh),mul_zero]
end
end bE
end
section
namespace bE
lemma gk(n q:ℕ)(hL:100000000≤rq n)
  (hq:(q:ℝ)≤rq n):
  3≤n∧0≤1-(n:ℝ)^(-3:ℝ)∧
  99/100≤(1-(n:ℝ)^(-3:ℝ))^q∧(1+(n:ℝ)^(-3:ℝ))^q≤101/100:=by
 have hn:(100:ℝ)≤n:=by
  by_cases h0:0<(n:ℝ)
  ·linarith only[hL,Real.log_le_sub_one_of_pos h0]
  ·linarith only[hL,Real.log_nonpos (AP _) (by linarith only[h0]:(n:ℝ)≤1)]
 have nn:0<(n:ℝ):=by linarith only[hn]
 have AN:3≤n:=by exact_mod_cast(show(3:ℝ)≤n by linarith only[hn])
 let δ:=(n:ℝ)^(-3:ℝ)
 have hd:0≤δ:=(Real.rpow_pos_of_pos nn _).le
 have gQ:δ≤1:=Real.rpow_le_one_of_one_le_of_nonpos
  (by linarith only[hn]) (by norm_num)
 have a7:(q:ℝ)*δ≤1/1000:=by
  unfold δ
  rw[Real.rpow_neg nn.le,show(3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,
   ←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  have vl:1000≤(n:ℝ)^2:=
   le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hn 2)
  rw[pow_succ]
  linarith only[hq,Real.log_le_sub_one_of_pos nn,AC vl nn.le]
 have ec:999/1000≤(1-δ)^q:=by
  have hb:=one_add_mul_le_pow (by linarith only[gQ]:-2≤-δ) q
  rw[sub_eq_add_neg]
  linarith only[hb,a7]
 refine⟨AN,sub_nonneg.mpr gQ,le_trans (by norm_num) ec,?_⟩
 have n1:(999/1000)*(1+δ)^q≤1:=by
  refine(AC ec (by positivity:0≤(1+δ)^q)).trans ?_
  rw[←mul_pow]
  exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr gQ) (by positivity))
   (by nlinarith only[sq_nonneg δ])
 change(1+δ)^q≤101/100
 linarith only[n1]
end bE
end
section
namespace bE
open Finset ck al
noncomputable section
variable{V:Type*}[Ft V][De V]
lemma l5(p:au V)(h:Eu V)(q:ℕ)
  (hL:100000000≤rq (Fi V))
  (hq:(q:ℝ)≤rq (Fi V))(hp:vK p):
  let n:=(Fi V:ℝ)
  let s:=((ar h).card:ℝ)/n
  let m:=n*s^q
  (99/100)*m≤(∑g:Fin q→Eu V,fq p g*(cd h g).card)∧
  (∑g:Fin q→Eu V,fq p g*((cd h g).card:ℝ)^2)≤
    (101/100)*(m+m^2):=by
 intro n s m
 obtain⟨hn,hd,hl,hu⟩:=gk _ q hL hq
 obtain⟨bI,bB,_⟩:=g8 p h hn hp
 have hs:0≤ s:=div_nonneg (AP _) (AP _)
 have e3 (x:V):(99/100)*s^q≤(aG p (fun a=>bJ h a x=x))^q:=by
  refine(AC hl (pow_nonneg hs q)).trans ?_
  rw[←mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hd hs) (bI x).1 q
 have tD (x:V):(aG p (fun a=>bJ h a x=x))^q≤(101/100)*s^q:=by
  refine(pow_le_pow_left₀ (dx p _) (bI x).2 q).trans ?_
  rw[mul_pow]
  exact AC hu (pow_nonneg hs q)
 have kX (x y:V):
   (aG p (fun a=>bJ h a x=x∧bJ h a y=y))^q≤
     (if x=y then(101/100)*s^q else 0)+(101/100)*(s^q)^2:=by
  by_cases jd:x=y
  ·subst y
   simp only[and_self,↓reduceIte]
   exact(tD x).trans (le_add_of_nonneg_right (by positivity))
  ·rw[if_neg jd,zero_add]
   refine(pow_le_pow_left₀ (dx p _) (bB x y jd) q).trans ?_
   rw[mul_pow,←pow_mul,Nat.mul_comm 2 q,pow_mul]
   exact AC hu (sq_nonneg _)
 constructor
 ·rw[oz]
  refine le_trans ?_ (sum_le_sum (s:=univ) fun x _=>e3 x)
  rw[sum_const,card_univ,nsmul_eq_mul]
  unfold m n
  exact(mul_left_comm _ _ _).le
 ·rw[m0]
  refine(sum_le_sum fun x _=>sum_le_sum fun y _=>kX x y).trans_eq ?_
  simp only[sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte,sum_const,card_univ,nsmul_eq_mul]
  unfold m n
  ring
end
end bE
end
section
namespace bE
open Finset ck al
noncomputable section
variable{V:Type*}[Ft V][De V]
def c5{q:ℕ}(a:Eu V)(g:Fin q→Eu V):
  Fin (q+1)→Eu V:=Fin.cons a g
omit [Ft V] [De V]in
lemma eg(h a:Eu V){q:ℕ}(g:Fin q→Eu V):
  dP h (c5 a g)=bJ h a*dP h g:=by
 simp[dP,c5,List.ofFn_succ]
lemma gl(h a:Eu V){q:ℕ}
  (g:Fin q→Eu V)(x:V):
  x∈cd h (c5 a g)↔bJ h a x=x∧x∈cd h g:=by
 simp[cd,c5,Fin.forall_fin_succ]
lemma iC (h:Eu V){q:ℕ}(g:Fin q→Eu V):
  cd h g⊆ar (dP h g):=by
 induction q with
 | zero=>simp[dP,ar]
 | succ q ih=>
  obtain⟨⟨a,t⟩,rfl⟩:=
   (Fin.consEquiv (fun _:Fin (q+1)=>Eu V)).surjective g
  change cd h (c5 a t)⊆ar (dP h (c5 a t))
  intro x hx
  obtain⟨ha,ht⟩:=(gl h a t x).mp hx
  have he:=(mem_filter.mp (ih t ht)).2
  exact mem_filter.mpr ⟨mem_univ _,by rw[eg,Equiv.Perm.mul_apply,he,ha]⟩
def d1(h:Eu V){q:ℕ}(g:Fin q→Eu V)(x:V):ℝ:=
 if dP h g x=x∧x∉cd h g then 1 else 0
lemma sj(h:Eu V){q:ℕ}(g:Fin q→Eu V):
  ((ar (dP h g)).card:ℝ)-(cd h g).card=∑x,d1 h g x:=by
 have he:ar (dP h g)\cd h g=
   univ.filter (fun x=>dP h g x=x∧x∉cd h g):=by
  ext x
  simp[ar]
 rw[←Nat.cast_sub (card_le_card (iC h g)),←card_sdiff_of_subset (iC h g),
  he]
 simp only[d1,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
lemma k9 (p : au V) (h : Eu V)
  (tJ:∀x y:V,x≠y→aG p (fun g=>bJ h g y=x)≤2/(Fi V:ℝ))
  {q:ℕ}(g:Fin q→Eu V)(x:V):
  (∑a,p.w a*d1 h (c5 a g) x)≤d1 h g x+2/(Fi V:ℝ):=by
 by_cases he:dP h g x=x
 ·have kq (a:Eu V):d1 h (c5 a g) x≤d1 h g x:=by
   by_cases ha:bJ h a x=x
   ·simp only[d1,eg,Equiv.Perm.mul_apply,he,gl,
          ha,true_and,le_rfl]
   ·simp only[d1,eg,Equiv.Perm.mul_apply,he,ha,false_and,
          ↓reduceIte,true_and]
    split<;>norm_num
  calc
   _≤∑a,p.w a*d1 h g x:=
    sum_le_sum fun a _=>AE (kq a) (p.aK a)
   _≤_:=by
    rw[←sum_mul,p.bH,one_mul]
    exact le_add_of_nonneg_right (by positivity)
 ·have iL:d1 h g x=0:=by simp[d1,he]
  rw[iL,zero_add]
  refine le_trans ?_ (tJ x (dP h g x) (Ne.symm he))
  unfold aG
  apply sum_le_sum
  intro a _
  by_cases ha:bJ h a (dP h g x)=x
  ·rw[if_pos ha]
   exact mul_le_of_le_one_right (p.aK a) (by unfold d1;split<;>norm_num)
  ·simp[d1,eg,Equiv.Perm.mul_apply,ha]
lemma qK (p : au V) (h : Eu V)
  (tJ:∀x y:V,x≠y→aG p (fun g=>bJ h g y=x)≤2/(Fi V:ℝ))
  (q:ℕ)(x:V):
  (∑g:Fin q→Eu V,fq p g*d1 h g x)≤
    (q:ℝ)*(2/(Fi V:ℝ)):=by
 induction q with
 | zero=>simp[d1,cd]
 | succ q ih=>
  let e:=Fin.consEquiv (fun _:Fin (q+1)=>Eu V)
  rw[←Equiv.sum_comp e,Fintype.sum_prod_type_right]
  change(∑g:Fin q→Eu V,∑a,fq p (c5 a g)*d1 h (c5 a g) x)≤_
  let c:=2/(Fi V:ℝ)
  calc
   _≤∑g:Fin q→Eu V,fq p g*(d1 h g x+c):=by
    refine sum_le_sum fun g _=> ?_
    refine le_trans ?_ (AE (k9 p h tJ g x) (oy p g))
    rw[mul_sum]
    refine le_of_eq (sum_congr rfl fun a _=> ?_)
    have hd:fq p (c5 a g)=p.w a*fq p g:=by
          simp[fq,c5,Fin.prod_univ_succ]
    rw[hd]
    ac_rfl
   _≤_:=by
    simp only[mul_add,sum_add_distrib,←sum_mul,l3,one_mul,Nat.cast_succ,
          add_mul]
    exact add_le_add ih le_rfl
lemma qL(p:au V)(h:Eu V)(hn:3≤Fi V)
  (tJ:∀x y:V,x≠y→aG p (fun g=>bJ h g y=x)≤2/(Fi V:ℝ))
  (q:ℕ):
  (∑g:Fin q→Eu V,fq p g*
    (((ar (dP h g)).card:ℝ)-(cd h g).card))≤2*(q:ℝ):=by
 simp only[sj,mul_sum]
 rw[sum_comm]
 refine le_trans (sum_le_sum fun x _=>qK p h tJ q x) ?_
 have hp:0<(Fi V:ℝ):=Nat.cast_pos.mpr (by omega)
 rw[sum_const,card_univ,nsmul_eq_mul,mul_left_comm,mul_div_cancel₀ _ hp.ne',mul_comm]
end
end bE
end
section
namespace bE
open Finset
noncomputable section
lemma oA{z f m:ℝ}(hm:0≤ m)(hz:z≤f)
  (h:¬(m/2≤f∧f≤2*m)):
  m^2/4≤(z-m)^2+m*(f-z):=by
 by_cases ec:m/2≤f
 ·have hh:2*m<f:=lt_of_not_ge (fun hf=>h ⟨ec,hf⟩)
  by_cases xg:z≤3*m/2
  ·have he:m/2≤f-z:=by linarith only[xg,hh]
   linarith only[sq_nonneg (z-m),sq_nonneg m,AE he hm]
  ·have he:m/2≤z-m:=by linarith only[xg]
   linarith only[pow_le_pow_left₀ (by positivity) he 2,
    mul_nonneg hm (sub_nonneg.mpr hz)]
 ·have he:m/2≤ m-z:=by linarith only[ec,hz]
  linarith only[pow_le_pow_left₀ (by positivity) he 2,mul_nonneg hm (sub_nonneg.mpr hz)]
lemma sm{A:Type*}[Ft A](w Z F:A→ℝ)
  (hw:∀a,0≤w a)(ht:∑a,w a=1)(hf:∀a,Z a≤F a)
  (m q:ℝ)(hq:0≤q)(hm:100*(q+1)≤ m)
  (hl:(99/100)*m≤∑a,w a*Z a)
  (bB:(∑a,w a*(Z a)^2)≤(101/100)*(m+m^2))
  (he:(∑a,w a*(F a-Z a))≤2*q):
  3/4≤∑a,if m/2≤F a∧F a≤2*m then w a else 0:=by
 have hp:0< m:=by linarith only[hm,hq]
 let px (a:A):=(Z a-m)^2+m*(F a-Z a)
 have hs:(∑a,w a*px a)≤ m^2/16:=by
  have eZ (a:A):w a*px a=w a*(Z a)^2-2*m*(w a*Z a)+
    w a*m^2+m*(w a*(F a-Z a)):=by unfold px;ring
  simp only[eZ,sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,ht,one_mul]
  linarith only[bB,AE hl hp.le,
   AE he hp.le,AE hm hp.le,
   hp,sq_nonneg m]
 have ez (a:A):m^2/4*w a≤w a*px a+
   m^2/4*(if m/2≤F a∧F a≤2*m then w a else 0):=by
  split
  ·have u4:0≤px a:=add_nonneg (sq_nonneg _)
    (mul_nonneg hp.le (sub_nonneg.mpr (hf a)))
   exact le_add_of_nonneg_left (mul_nonneg (hw a) u4)
  ·rename_i h
   rw[mul_zero,add_zero,mul_comm]
   exact AE (oA hp.le (hf a) h) (hw a)
 have h:=sum_le_sum (s:=univ) fun a _=>ez a
 rw[sum_add_distrib,←mul_sum,←mul_sum,ht,mul_one]at h
 apply(mul_le_mul_iff_right₀ (by positivity:0< m^2/4)).mp
 linarith only[h,hs]
lemma kJ{A:Type*}[Ft A](w:A→ℝ)(P:A→Prop)
  [DecidablePred P](h:(3/4:ℝ)≤∑a,if P a then w a else 0):
  ∃a,w a≠0∧P a:=by
 by_contra! hn
 have iL (a:A):(if P a then w a else 0)=0:=by
  by_cases ha:w a=0
  ·simp[ha]
  ·exact if_neg (hn a ha)
 rw[sum_eq_zero (fun a _=>iL a)]at h
 norm_num at h
end
end bE
end
section
namespace bE
open Real
lemma py{n:ℕ}(hL:100000000≤rq n):0<(n:ℝ):=by
 by_contra! hn
 linarith only[hL,log_nonpos (AP n) (hn.trans zero_le_one)]
lemma jX(n:ℕ)(s:ℝ)(hL:100000000≤rq n)
  (hs:(n:ℝ)^(-(1:ℝ)/1000)<s)(hu:s≤49/100):
  ∃q:ℕ,1≤q∧(q:ℝ)≤rq n∧
   (n:ℝ)^((989:ℝ)/1000)≤(n:ℝ)*s^q∧
   (n:ℝ)*s^q≤(n:ℝ)^((99:ℝ)/100):=by
 have hn:=py hL
 have yH:0<s:=(rpow_pos_of_pos hn _).trans hs
 have e3:1/2≤-rq s:=by
  linarith only[hu,log_le_sub_one_of_pos yH]
 have ri:-rq s≤rq n/1000:=by
  rw[rpow_def_of_pos hn]at hs
  linarith only[(le_log_iff_exp_le yH).mpr hs.le]
 have hd:0< -rq s:=by linarith only[e3]
 have hp:0<(rq n/100)/(-rq s):=div_pos (by linarith only[hL]) hd
 let q:=⌈(rq n/100)/(-rq s)⌉₊
 have hq:(rq n/100)/(-rq s)≤(q:ℝ):=Nat.le_ceil _
 have AO:0<q:=Nat.cast_pos.mp (hp.trans_le hq)
 have hl:=(div_le_iff₀ hd).mp hq
 have hr:((q:ℝ)-1)*(-rq s)<rq n/100:=by
  apply(lt_div_iff₀ hd).mp
  have hc:(q:ℝ)<(rq n/100)/(-rq s)+1:=Nat.ceil_lt_add_one hp.le
  linarith only[hc]
 have he:(n:ℝ)*s^q=AB (rq n+(q:ℝ)*rq s):=by
  rw[exp_add,exp_nat_mul,exp_log hn,exp_log yH]
 refine⟨q,AO,?_,?_,?_⟩
 ·linarith only[hr,ri,hL,AE e3 (AP q)]
 ·rw[he,rpow_def_of_pos hn,exp_le_exp]
  linarith only[hr,ri]
 ·rw[he,rpow_def_of_pos hn,exp_le_exp]
  linarith only[hl]
lemma ny{n a b:ℝ}(hn:0<n)
  (h:1≤rq n*(b-a)):2*n^a≤n^b:=by
 rw[rpow_def_of_pos hn,rpow_def_of_pos hn]
 calc
  _≤AB (rq n*(b-a))*AB (rq n*a):=
   AC (by linarith only[h,add_one_le_exp (rq n*(b-a))])
    (exp_pos _).le
  _=_:=by rw[←exp_add,mul_sub,sub_add_cancel]
lemma lG (n q : ℕ) (m : ℝ) (hL : 100000000 ≤ rq n)
  (hq:(q:ℝ)≤rq n)(hm:(n:ℝ)^((989:ℝ)/1000)≤ m)
  (pZ:m≤(n:ℝ)^((99:ℝ)/100)):
  (n:ℝ)^((98:ℝ)/100)≤ m/2∧2*m≤(n:ℝ)^((999:ℝ)/1000)∧
    100*((q:ℝ)+1)≤ m:=by
 have hn:=py hL
 refine⟨?_,?_,?_⟩
 ·rw[le_div_iff₀ (by norm_num:(0:ℝ)<2),mul_comm]
  exact(ny hn (by linarith only[hL])).trans hm
 ·exact(AE pZ (by norm_num:(0:ℝ)≤2)).trans
   (ny hn (by linarith only[hL]))
 ·calc
   _=((q:ℝ)+1)/2*200:=by ring
   _≤AB (rq n/2)*AB (rq n*(489/1000)):=
    mul_le_mul (by linarith only[hq,add_one_le_exp (rq n/2)])
          (by linarith only[hL,add_one_le_exp (rq n*(489/1000))])
          (by norm_num) (exp_pos _).le
   _=(n:ℝ)^((989:ℝ)/1000):=by
    rw[←exp_add,rpow_def_of_pos hn]
    congr 1
    ring
   _≤ m:=hm
end bE
end
section
namespace bE
open Finset ck al
noncomputable section
variable{V:Type*}[Ft V][De V]
lemma uH(p:au V)(h:Eu V)(q:ℕ)
  (hL:100000000≤rq (Fi V))
  (hq:(q:ℝ)≤rq (Fi V))(hp:vK p):
  let n:=(Fi V:ℝ)
  let s:=((ar h).card:ℝ)/n
  let m:=n*s^q
  100*((q:ℝ)+1)≤ m→
  3/4≤∑g:Fin q→Eu V,
   if m/2≤((ar (dP h g)).card:ℝ)∧((ar (dP h g)).card:ℝ)≤2*m
   then fq p g else 0:=by
 intro n s m hm
 have hn:=(gk _ q hL hq).1
 obtain⟨hl,hu⟩:=l5 p h q hL hq hp
 have he:=qL p h hn (g8 p h hn hp).2.2 q
 exact sm (fq p) (fun g=>((cd h g).card:ℝ))
  (fun g=>((ar (dP h g)).card:ℝ)) (oy p) (l3 p q)
  (fun g=>Nat.cast_le.mpr (card_le_card (iC h g))) m q (AP _) hm hl hu he
lemma fT (p : au V) (h : Eu V)
  (hL:100000000≤rq (Fi V))(hp:vK p)
  (hf:(Fi V:ℝ)^((999:ℝ)/1000)<(ar h).card)
  (hm:51*Fi V<100*(univ.filter (fun x=>h x≠x)).card):
  ∃q:ℕ,1≤q∧(q:ℝ)≤rq (Fi V)∧
   3/4≤∑g:Fin q→Eu V,
    if(Fi V:ℝ)^((98:ℝ)/100)≤((ar (dP h g)).card:ℝ)∧
          ((ar (dP h g)).card:ℝ)≤(Fi V:ℝ)^((999:ℝ)/1000)
    then fq p g else 0:=by
 have hn:=(gk _ 0 hL (by push_cast;linarith only[hL])).1
 obtain⟨hs,hu⟩:=tH h hn hf hm
 obtain⟨q,hq,gE,hl,hh⟩:=jX _ _ hL hs hu
 obtain⟨e3,ri,ef⟩:=lG _ q _ hL gE hl hh
 refine⟨q,hq,gE,(uH p h q hL gE hp ef).trans ?_⟩
 refine sum_le_sum fun g _=> ?_
 split
 ·rename_i rk
  exact(if_pos (And.intro (e3.trans rk.1) (rk.2.trans ri))).symm.le
 ·split
  ·exact oy p g
  ·exact le_rfl
end
end bE
end
section
namespace af
open Finset aj al ck bE
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{U:ℕ}
lemma fU(hs:∀g∈S,g⁻¹∈S)
  (hL:100000000≤rq (Fi V))
  (p:au V)(tK:p.ax S U)(hp:vK p)
  (h:Eu V)(hh:h∈aw S U)
  (hf:(Fi V:ℝ)^((999:ℝ)/1000)<(ar h).card)
  (hm:51*Fi V<100*(univ.filter (fun x=>h x≠x)).card):
  ∃q:ℕ,1≤q∧(q:ℝ)≤rq (Fi V)∧
   ∃g:Fin q→Eu V,(∀i,p.w (g i)≠0∧g i∈aw S U)∧
    dP h g∈aw S (3*U*q)∧
    (Fi V:ℝ)^((98:ℝ)/100)≤((ar (dP h g)).card:ℝ)∧
    ((ar (dP h g)).card:ℝ)≤(Fi V:ℝ)^((999:ℝ)/1000):=by
 obtain⟨q,hq,gE,he⟩:=fT p h hL hp hf hm
 let vM (g:Fin q→Eu V):=
  (Fi V:ℝ)^((98:ℝ)/100)≤((ar (dP h g)).card:ℝ)∧
  ((ar (dP h g)).card:ℝ)≤(Fi V:ℝ)^((999:ℝ)/1000)
 let _:DecidablePred vM:=fun g=>by unfold vM;infer_instance
 obtain⟨g,hg,rk⟩:=kJ (fq p) vM he
 have cw (i:Fin q):p.w (g i)≠0:=prod_ne_zero_iff.mp hg i (mem_univ _)
 have hw (i:Fin q):=tK (g i) (cw i)
 exact⟨q,hq,gE,g,fun i=>⟨cw i,hw i⟩,bE.gf hs hh g hw,rk⟩
lemma m1(hs:∀g∈S,g⁻¹∈S)
  (hL:100000000≤rq (Fi V))
  (p:au V)(tK:p.ax S U)
  (hp:∀a b:aa V 2, |(Fi (aa V 2):ℝ)*p.an a b-1| ≤
    (Fi V:ℝ)^(-3:ℝ))
  (h:Eu V)(hh:h∈aw S U)
  (hf:(Fi V:ℝ)^((999:ℝ)/1000)<(ar h).card)
  (hm:51*Fi V<100*(univ.filter (fun x=>h x≠x)).card):
  ∃w∈aw S ⌊3*(U:ℝ)*rq (Fi V)⌋₊,
   (Fi V:ℝ)^((98:ℝ)/100)≤((ar w).card:ℝ)∧
   ((ar w).card:ℝ)≤(Fi V:ℝ)^((999:ℝ)/1000):=by
 obtain⟨q,_,hq,g,_,hw,uI⟩:=fU hs hL p tK hp h hh hf hm
 refine⟨dP h g,aF (Nat.le_floor ?_) hw,uI⟩
 push_cast
 exact AE hq (by positivity)
end af
end
section
namespace bE
open Finset aj ck ck.au
lemma kK{V:Type*}[Ft V][De V]{D:ℕ}
  (p:au V)(hL:100000000≤rq (Fi V))
  (hd:rq (Fi V)≤(D:ℝ))(hn:D≤Fi V)
  (hp:bz.bP D p.w):vK p:=by
 have hD:2≤D:=by
  exact_mod_cast(show(2:ℝ)≤D by linarith only[hL,hd])
 have hN:(2:ℝ)≤Fi V:=by exact_mod_cast hD.trans hn
 have u5:0<(Fi V:ℝ):=by linarith only[hN]
 have kX:=((bT p D).mp hp).fi hD hn
 have hc:(Fi (aa V 2):ℝ)≤(Fi V:ℝ)^2:=by
  rw[af.a1]
  exact_mod_cast Nat.descFactorial_le_pow (Fi V) 2
 intro a b
 let M:ℝ:=Fi (aa V 2)
 have hM:0<M:=Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨a⟩)
 have he: |p.an a b-M⁻¹| ≤2*AB (-10*D):=by
  refine le_trans ?_ ((gG p 2 _).mp kX a)
  exact single_le_sum (f:=fun y=> |p.an a y-M⁻¹|)
   (fun _ _=>abs_nonneg _) (mem_univ b)
 calc
  _=M* |p.an a b-M⁻¹| :=by
   have hh:=abs_mul M (p.an a b-M⁻¹)
   rw[abs_of_pos hM,mul_sub,mul_inv_cancel₀ hM.ne']at hh
   exact hh
  _≤(Fi V:ℝ)^2*((Fi V:ℝ)*AB (-10*D)):=
   mul_le_mul hc (he.trans (AC hN (Real.exp_pos _).le))
    (abs_nonneg _) (sq_nonneg _)
  _≤_:=by
   rw[Real.rpow_def_of_pos u5,sq]
   conv_lhs=>rw[←Real.exp_log u5]
   rw[←Real.exp_add,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
   linarith only[hL,hd]
end bE
end
section
namespace af
open Finset aj al ck bE
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{U R D j r:ℕ}
lemma eH(hs:∀g∈S,g⁻¹∈S)
  (hL:100000000≤rq (Fi V))
  (p:au V)(tK:p.ax S U)(AQ:U≤R)
  (hd:rq (Fi V)≤(D:ℝ))(hn:D≤Fi V)
  (hp:bz.bP D p.w)(h:Eu V)(hh:h∈aw S R)
  (hf:(Fi V:ℝ)^((999:ℝ)/1000)<(ar h).card)
  (hm:51*Fi V<100*(univ.filter (fun x=>h x≠x)).card):
  ∃w∈aw S ⌊3*(R:ℝ)*rq (Fi V)⌋₊,
   (Fi V:ℝ)^((98:ℝ)/100)≤((ar w).card:ℝ)∧
   ((ar w).card:ℝ)≤(Fi V:ℝ)^((999:ℝ)/1000):=
 m1 hs hL p (fun g hg=>aF AQ (tK g hg))
  (kK p hL hd hn hp) h hh hf hm
end af
end
section
namespace aB
open Finset af aj al
noncomputable section
def dh(W:ℕ)(L:ℝ)(a:ℕ):=W*⌈L⌉₊^a
variable{L:ℝ}{a b W R c:ℕ}
lemma l6(hL:100000000≤L):100000000≤⌈L⌉₊:=by
 exact_mod_cast hL.trans (Nat.le_ceil L)
lemma eD(W:ℕ)(hL:100000000≤L)(k3:a≤b):
  dh W L a≤dh W L b:=
 Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have:=l6 hL;omega) k3)
lemma jt(W a:ℕ)(hL:100000000≤L):W≤dh W L a:=by
 simpa only[dh,pow_zero,mul_one]using eD W hL (Nat.zero_le a)
lemma cB(W:ℕ)(hL:100000000≤L)(hc:c≤100000000)(k3:a<b):
  c*dh W L a≤dh W L b:=by
 refine le_trans ?_ (eD W hL (show a+1≤b from k3))
 unfold dh
 rw[pow_succ,mul_comm c,←mul_assoc W]
 exact Nat.mul_le_mul_left _ (hc.trans (l6 hL))
lemma ju(W a b:ℕ)(hL:100000000≤L):
  (dh W L a:ℝ)*L^b≤(dh W L (a+b):ℝ):=by
 unfold dh
 rw[pow_add,←mul_assoc]
 push_cast
 exact AE
  (pow_le_pow_left₀ (by linarith only[hL]) (Nat.le_ceil _) _) (by positivity)
lemma sn(W a:ℕ)(hL:100000000≤L):
  ⌊(dh W L a:ℝ)*L^12⌋₊≤dh W L (a+12):=by
 exact Nat.floor_le_of_le (ju W a 12 hL)
lemma pz(W:ℕ)(hL:100000000≤L):
  ⌊3*(dh W L 32:ℝ)*L⌋₊≤dh W L 40:=by
 apply Nat.floor_le_of_le
 have h:=ju W 32 1 hL
 rw[pow_one]at h
 rw[mul_assoc]
 refine(AE h (by norm_num:(0:ℝ)≤3)).trans ?_
 exact_mod_cast cB W hL (by decide:3≤100000000) (by decide:32+1<40)
lemma iz(n:ℕ)(hL:100000000≤rq n):2≤n:=by
 by_contra! h
 have hu:(n:ℝ)≤1:=by exact_mod_cast(by omega:n≤1)
 linarith only[hL,Real.log_nonpos (AP n) hu]
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}
lemma tL(h:bY S R)(hr:W≤R):bY S W:=
 fun g hg=>h g (aF (Nat.mul_le_mul_left 2 hr) hg)
lemma eY(S:Fn (Eu V))(hr:W≤R):
  rq (aw S W).card≤rq (aw S R).card:=
 Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨_,af.one_mem S W⟩))
  (Nat.cast_le.mpr (card_le_card (aF hr)))
lemma gm(S:Fn (Eu V))(hL:100000000≤rq (Fi V))
  (hr:W≤R):aq S W≤aq S R:=
 div_le_div_of_nonneg_right (eY S hr) (by linarith only[hL])
end
end aB
end
section
open Finset aj ck ck.au al bf dC
namespace af
noncomputable section
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{W U D:ℕ}{σ:au V}
lemma l7{R:ℕ}{u:au V}(hu:u.ax S R)
  (qG:∀x y:aa V D,
    1/(2*(Fi (aa V D):ℝ))≤u.an x y):
  ∀p q:aa V D,∃g∈aw S R,∀i,g (p i)=q i:=by
 intro p q
 have hc:0<(Fi (aa V D):ℝ):=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨p⟩)
 have cw:0<u.an p q:=lt_of_lt_of_le (by positivity) (qG p q)
 obtain⟨g,hg,he⟩:∃g∈aw S R,ab D g p=q:=by
  by_contra! xh
  apply cw.ne'
  refine sum_eq_zero fun g _=> ?_
  split
  ·rename_i he
   by_contra hg
   exact xh g (hu g hg) he
  ·exact rfl
 exact⟨g,hg,fun i=>congrArg (fun t:aa V D=>t i) he⟩
lemma l8(hs:∀g∈S,g⁻¹∈S)(hd:1≤D)
  (dD:σ.ax S U)(bS:bz.bP D σ.w):
  ∀p q:aa V D,∃g∈aw S (2*U),∀i,g (p i)=q i:=by
 have gQ:(1:ℝ)≤D:=by exact_mod_cast hd
 have ec:16≤AB (10*D):=calc
  _=(4:ℝ)^2:=by norm_num
  _≤AB (5*D)^2:=
   pow_le_pow_left₀ (by norm_num)
    (le_trans (by linarith only[gQ]) (Real.add_one_le_exp _)) _
  _=_:=by rw[sq,←Real.exp_add];congr 1;ring
 have he:2*AB (-10*D)≤1/8:=by
  rw[neg_mul,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only[ec]
 have kG:σ.eV D (1/8):=fun x f hf=>(((bT σ D).mp bS) x f hf).trans he
 obtain⟨u,hu,qG⟩:=dC.tu hs dD kG
 exact l7 hu qG
end
end af
end
end ag
namespace ag
section
namespace aB
open af Real
lemma l9{n:ℕ}(hL:100000000≤rq n):0<(n:ℝ):=by
 by_contra! h
 linarith only[hL,log_nonpos (AP n) (h.trans zero_le_one)]
lemma cU (n : ℕ) (hL : 100000000 ≤ rq n) :
  4*(⌈rq n^4⌉₊:ℝ)≤5*rq n^4∧
  5*rq n^4≤(n:ℝ)^((1:ℝ)/10000)∧
  19*rq (rq n)≤(9/10:ℝ)*rq n:=by
 have hn:=l9 hL
 let L:=rq n
 change 100000000≤L at hL
 have tM:0<L:=by linarith only[hL]
 refine⟨?_,?_,?_⟩
 ·change 4*(⌈L^4⌉₊:ℝ)≤5*L^4
  linarith only[Nat.ceil_lt_add_one (show 0≤L^4 by positivity),
   pow_le_pow_left₀ (by norm_num) hL 4]
 ·rw[rpow_def_of_pos hn]
  change 5*L^4≤AB (L*(1/10000))
  have hs:5*(120000:ℝ)^12≤L^8:=
   (by norm_num:5*(120000:ℝ)^12≤(100000000:ℝ)^8).trans
     (pow_le_pow_left₀ (by norm_num) hL 8)
  calc
   _=(5*(120000:ℝ)^12)*L^4/(120000:ℝ)^12:=by ring
   _≤L^8*L^4/(120000:ℝ)^12:=
    div_le_div_of_nonneg_right (AC hs (by positivity))
          (by norm_num)
   _=(L/120000)^12:=by ring
   _≤AB (L/120000)^12:=
    pow_le_pow_left₀ (by positivity)
          (by linarith only[add_one_le_exp (L/120000)]) 12
   _=_:=by rw[←exp_nat_mul];congr 1;push_cast;ring
 ·change 19*rq L≤9/10*L
  have hh:=log_le_sub_one_of_pos (show 0<L/100 by positivity)
  rw[log_div tM.ne' (by norm_num)]at hh
  linarith only[hL,hh,log_le_sub_one_of_pos (by norm_num:(0:ℝ)<100)]
lemma m2(n:ℕ)(T F:ℝ)(hL:100000000≤rq n)
  (hT:10^30*rq n≤T)(ht:T≤(n:ℝ)^((1:ℝ)/10000))
  (hF:(n:ℝ)^((98:ℝ)/100)≤F):
  let L:=rq n
  let k:=⌊(1-dB)*T⌋₊
  (9/10:ℝ)*L≤(9999/10000:ℝ)*rq F∧
  (9999/10000:ℝ)*T≤k∧(k:ℝ)≤F^((1:ℝ)/3)∧
  (T-(k:ℝ))*L≤(1/10^8:ℝ)*k*rq F:=by
 have hn:=l9 hL
 have vB:0<F:=(rpow_pos_of_pos hn _).trans_le hF
 rw[rpow_def_of_pos hn]at hF ht
 intro L k
 change 100000000≤L at hL
 change 10^30*L≤T at hT
 change T≤AB (L*(1/10000))at ht
 have aW:L*(98/100)≤rq F:=(le_log_iff_exp_le vB).mpr hF
 have tM:0<L:=by linarith only[hL]
 have xW:0<T:=by linarith only[hT,hL]
 have ec:(1-dB)*T<(k:ℝ)+1:=Nat.lt_floor_add_one _
 unfold dB at ec
 have hk:(9999/10000:ℝ)*T≤k:=by linarith only[ec,hL,hT]
 have AR:(k:ℝ)≤T:=by
  have he:0<dB:=by norm_num[dB]
  have jI:0<1-dB:=by norm_num[dB]
  exact(Nat.floor_le (mul_pos jI xW).le).trans
   (mul_le_of_le_one_left xW.le (by linarith only[he]))
 refine⟨by linarith only[aW,hL],hk,AR.trans (ht.trans ?_),?_⟩
 ·rw[rpow_def_of_pos vB,exp_le_exp]
  linarith only[aW,hL]
 ·have cG:T-(k:ℝ)≤(1/10^9:ℝ)*k:=by linarith only[ec,hT,hL]
  have hh:=AC cG tM.le
  have hl:=AE aW (AP k)
  linarith only[hh,hl,mul_nonneg (AP k) tM.le]
lemma pA(L T F:ℝ)(hL:100000000≤L)(hT:10^30*L≤T)
  (e3:1≤rq F)(ri:rq F≤L):
  let k:=⌊T-1⌋₊-⌈10000*rq F⌉₊
  (9999/10000:ℝ)*T≤k∧(k:ℝ)≤T∧
    (T-(k:ℝ))*L≤(1/10^8:ℝ)*k*rq F:=by
 intro k
 have lT:=Nat.ceil_lt_add_one (show 0≤10000*rq F by linarith only[e3])
 have p7:⌊T-1⌋₊≤k+⌈10000*rq F⌉₊:=by unfold k;omega
 have la:(⌊T-1⌋₊:ℝ)≤(k:ℝ)+⌈10000*rq F⌉₊:=by exact_mod_cast p7
 have cG:T-(k:ℝ)≤10003*rq F:=by
  linarith only[lT,la,e3,Nat.lt_floor_add_one (T-1)]
 have hk:(9999/10000:ℝ)*T≤k:=by linarith only[cG,ri,hL,hT]
 refine⟨hk,?_,?_⟩
 ·have kq:k≤⌊T-1⌋₊:=Nat.sub_le _ _
  exact(Nat.cast_le.mpr kq).trans
   ((Nat.floor_le (by linarith only[hL,hT])).trans (by linarith))
 ·have uJ:10003*L≤(1/10^8:ℝ)*k:=by linarith only[hk,hL,hT]
  have hl:=AC cG (show 0≤L by linarith only[hL])
  have hr:=AC uJ (show 0≤rq F by linarith only[e3])
  linarith only[hl,hr]
lemma qM(L T:ℝ)(k j:ℕ)(hL:100000000≤L)
  (uh:1≤rq L)(hT:10^30*L≤T)(hk:(9999/10000:ℝ)*T≤k)
  (hj:(j:ℝ)+2=k)
  (d2:(T-(k:ℝ))*L≤(1/10^8:ℝ)*k*rq (L^20)):
  T*L+(1/10^8:ℝ)*T*rq L≤(j:ℝ)*L+(1/1000:ℝ)*j*rq j:=by
 rw[log_pow,Nat.cast_ofNat]at d2
 have sQ:1000000*L≤j:=by linarith only[hk,hT,hj,hL]
 have tk:(k:ℝ)≤2*j:=by linarith only[sQ,hL,hj]
 have wk:T≤2*(j:ℝ):=by linarith only[hk,hT,hj,hL]
 have hp:0<L:=by linarith only[hL]
 have iK:0≤rq L:=by linarith only[uh]
 have aW:rq L≤rq j:=
  log_le_log hp (by linarith only[sQ,hL])
 have he:=congrArg (fun x:ℝ=>x*L) hj
 change((j:ℝ)+2)*L=(k:ℝ)*L at he
 have bI:=AC tk iK
 have bB:=AC wk iK
 have eG:=AE aW (AP j)
 have qC:=AE uh (AP j)
 linarith only[d2,he,bI,bB,eG,qC,sQ,hL]
lemma gn(n:ℕ)(T F:ℝ)(hL:100000000≤rq n)
  (hT:10^30*rq n≤T)(ht:T≤5*rq n^4)
  (hF:rq n^20≤F)(hf:F≤(n:ℝ)^((999:ℝ)/1000)):
  let L:=rq n
  let k:=⌊T-1⌋₊-⌈10000*rq F⌉₊
  let j:=k-2
  19*rq L≤(9999/10000:ℝ)*rq F∧
   (9999/10000:ℝ)*T≤k∧(k:ℝ)≤F^((1:ℝ)/3)∧
   (T-(k:ℝ))*L≤(1/10^8:ℝ)*k*rq F∧
   j+2≤k∧L≤j∧(j:ℝ)≤(n:ℝ)^((999:ℝ)/1000)+1∧
   (F=L^20→T*L+(1/10^8:ℝ)*T*rq L≤(j:ℝ)*L+(1/1000:ℝ)*j*rq j):=by
 have hn:=l9 hL
 intro L k j
 change 100000000≤L at hL
 change 10^30*L≤T at hT
 change T≤5*L^4 at ht
 change L^20≤F at hF
 have tM:0<L:=by linarith only[hL]
 have uh:1≤rq L:=
  (le_log_iff_exp_le tM).mpr (by linarith only[hL,exp_one_lt_three])
 have zr:1≤F:=(one_le_pow₀ (by linarith only[hL]:1≤L)).trans hF
 have vB:0<F:=lt_of_lt_of_le zero_lt_one zr
 have aW:=log_le_log (by positivity:0<L^20) hF
 rw[log_pow,Nat.cast_ofNat]at aW
 have ri:rq F≤L:=by
  have hu:=log_le_log vB hf
  rw[rpow_def_of_pos hn,log_exp]at hu
  change rq F≤L*(999/1000)at hu
  linarith only[hu,hL]
 obtain⟨hk,xX,d2⟩:=pA L T F hL hT (by linarith only[aW,uh]) ri
 change(9999/10000:ℝ)*T≤k at hk
 have q8:(k:ℝ)≤F^((1:ℝ)/3):=by
  refine xX.trans (ht.trans ?_)
  calc
   _≤L*L^4:=
    AC (by linarith only[hL]) (by positivity)
   _=L^5:=by ring
   _=AB (5*rq L):=by
    rw[show(5:ℝ)=(↑(5:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log tM]
   _≤_:=by rw[rpow_def_of_pos vB,exp_le_exp];linarith only[uh,aW]
 have zs:L+2≤(k:ℝ):=by linarith only[hL,hT,hk]
 have AS:2≤k:=by exact_mod_cast(show(2:ℝ)≤k by linarith only[zs,hL])
 have hj:j+2=k:=Nat.sub_add_cancel AS
 have os:(j:ℝ)+2=k:=by exact_mod_cast hj
 refine⟨by linarith only[aW,uh],hk,q8,d2,hj.le,by linarith only[os,zs],?_,?_⟩
 ·have vN:F^((1:ℝ)/3)≤F:=
   (rpow_le_rpow_of_exponent_le zr (by norm_num:(1:ℝ)/3≤1)).trans_eq (rpow_one _)
  linarith only[os,q8,vN,hf]
 ·intro he
  refine qM L T k j hL uh hT hk os ?_
  rw[←he]
  exact d2
end aB
end
section
open Finset af ck ck.au
namespace aB
def cW{V:Type*}[Ft V][De V]
  (S:Fn (Eu V))(W D:ℕ):Prop:=
 ∃σ:au V,σ.ax S W∧(∀g,σ.w g⁻¹=σ.w g)∧bz.bP D σ.w
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{W D R J:ℕ}
lemma cW.fi(h:cW S W D)(hW:W≤R)(hJ:J≤D)
  (hd:D≤Fi V):cW S R J:=by
 obtain⟨σ,dD,b0,bS⟩:=h
 refine⟨σ,fun g hg=>aF hW (dD g hg),b0,(bT σ J).mpr ?_⟩
 have he:=((bT σ D).mp bS).fi hJ hd
 intro x f hf
 refine(he x f hf).trans (AE ?_ (by norm_num))
 rw[Real.exp_le_exp]
 linarith only[Nat.cast_le (α:=ℝ) |>.mpr hJ]
lemma ma(W:ℕ){L:ℝ}(hL:100000000≤L):
  10^30*(W:ℝ)*L^2≤((W*⌈L⌉₊^10:ℕ):ℝ):=by
 have hp:0≤L:=by linarith only[hL]
 have h8:(10:ℝ)^30≤L^8:=
  le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 8)
 push_cast
 calc
  _≤L^8*W*L^2:=by gcongr
  _=(W:ℝ)*L^10:=by ring
  _≤_:=AE (pow_le_pow_left₀ hp (Nat.le_ceil _) 10)
   (AP _)
lemma m3(D:ℕ)(hD:(10:ℝ)^27≤D):
  let d:=⌊(1+aU/1000)*D⌋₊
  D<d∧rq D+1/10^22≤rq d:=by
 intro d
 have dL:(1+aU/1000)*D<(d:ℝ)+1:=Nat.lt_floor_add_one _
 norm_num[aU,dB]at dL
 have uZ:(D:ℝ)<d:=by linarith only[dL,hD]
 have hp:0<(D:ℝ):=by linarith only[hD]
 have iK:=hp.trans uZ
 have vO:(D:ℝ)/d≤1-1/10^22:=
  (div_le_iff₀ iK).mpr (by linarith only[dL,hD])
 have aW:=Real.log_le_sub_one_of_pos (div_pos hp iK)
 rw[Real.log_div hp.ne' iK.ne']at aW
 exact⟨Nat.cast_lt.mp uZ,by linarith only[aW,vO]⟩
lemma mb(hs:∀g∈S,g⁻¹∈S)(h:bY S W)
  (hL:100000000≤rq (Fi V))
  (hD:(100/aU)*rq (Fi V)≤D)
  (hd:D≤Fi V)(hJ:(J:ℝ)≤(1-dB)*aq S W)
  (d0:(J:ℝ)≤(Fi V:ℝ)^((1:ℝ)/1000))(hr:cW S W D):
  let L:=rq (Fi V)
  let R:=W*⌈L⌉₊^10
  (∃d:ℕ,D<d∧d≤J∧rq D+1/10^22≤rq d∧cW S R d)∨
    (cW S R J∧(∀m:ℕ,2*m≤J→cW S W m)):=by
 intro L R
 have ef:(10:ℝ)^27≤D:=by
  have gQ:=hD
  norm_num[aU,dB]at gQ
  linarith only[gQ,hL]
 have hn:9≤Fi V:=
  le_trans (show 9≤D by exact_mod_cast(show(9:ℝ)≤D by linarith only[ef])) hd
 have hW:W≤R:=by
  have hc:0<⌈L⌉₊:=Nat.ceil_pos.mpr (by unfold L;linarith only[hL])
  exact Nat.le_mul_of_pos_right W (pow_pos hc 10)
 have ux (k:ℕ) (hk:k≤J) (hu:(k:ℝ)≤(1+aU/1000)*D):
   cW S R k:=by
  rcases le_or_gt k D with yI | yI
  ·exact hr.fi hW yI hd
  obtain⟨σ,dD,b0,bS⟩:=hr
  have pY:(k:ℝ)≤J:=Nat.cast_le.mpr hk
  obtain⟨T,ρ,hT,yp,hi,ha⟩:=jT hs h hn hD yI hu
   (pY.trans hJ) (pY.trans d0) dD b0 bS
  have AT:T≤R:=Nat.cast_le.mp (hT.trans (ma W hL))
  exact⟨ρ,fun g hg=>aF AT (yp g hg),hi,ha⟩
 by_cases hu:(J:ℝ)≤(1+aU/1000)*D
 ·right
  refine⟨ux J le_rfl hu,fun m hm=>hr.fi le_rfl ?_ hd⟩
  have pZ:2*(m:ℝ)≤J:=by exact_mod_cast hm
  norm_num[aU,dB]at hu
  exact Nat.cast_le (α:=ℝ) |>.mp (by linarith only[pZ,hu,ef])
 ·left
  let d:=⌊(1+aU/1000)*D⌋₊
  have dL:(d:ℝ)≤(1+aU/1000)*D:=
   Nat.floor_le (by norm_num[aU,dB])
  have zt:d≤J:=Nat.cast_le.mp (dL.trans (le_of_not_ge hu))
  obtain⟨pB,aW⟩:=m3 D ef
  exact⟨d,pB,zt,aW,ux d zt dL⟩
end aB
end
section
open Finset af
namespace aB
lemma tN{n:ℕ}(hL:100000000≤rq n):1≤(n:ℝ):=by
 by_contra! hn
 linarith only[hL,Real.log_nonpos (AP n) hn.le]
lemma m4(n:ℕ)(T:ℝ)(hL:100000000≤rq n)
  (hT:0≤T)(ht:T≤(n:ℝ)^((1:ℝ)/10000)):
  (⌊(1-dB)*T⌋₊:ℝ)≤(n:ℝ)^((1:ℝ)/1000)∧⌊(1-dB)*T⌋₊≤n:=by
 have hn:=tN hL
 have he:0≤1-dB:=by norm_num[dB]
 have hf:=Nat.floor_le (mul_nonneg he hT)
 have d0:(⌊(1-dB)*T⌋₊:ℝ)≤(n:ℝ)^((1:ℝ)/1000):=calc
  _≤(1-dB)*T:=hf
  _≤T:=mul_le_of_le_one_left hT (by norm_num[dB])
  _≤_:=ht.trans (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
 refine⟨d0,Nat.cast_le (α:=ℝ) |>.mp (d0.trans ?_)⟩
 exact(Real.rpow_le_rpow_of_exponent_le hn (by norm_num:(1:ℝ)/1000≤1)).trans_eq
  (Real.rpow_one _)
lemma m5(n:ℕ)(T:ℝ)(hL:100000000≤rq n)
  (hT:10^30*rq n≤T)(ht:T≤(n:ℝ)^((1:ℝ)/10000)):
  rq n≤(⌊(1-dB)*T⌋₊:ℝ)∧⌊(1-dB)*T⌋₊≤n:=by
 have xW:0≤T:=by linarith only[hL,hT]
 refine⟨?_,(m4 n T hL xW ht).2⟩
 have hf:=Nat.lt_floor_add_one ((1-dB)*T)
 unfold dB at hf⊢
 linarith only[hL,hT,hf]
end aB
end
section
namespace aB
open af Finset
lemma gJ{V:Type*}[Ft V][De V]
  (S:Fn (Eu V))(W:ℕ)(hn:9≤Fi V):
  aq S W≤(Fi V:ℝ):=by
 have dS:(1:ℝ)<Fi V:=by
  exact_mod_cast(show 1<Fi V by omega)
 have cp:(aw S W).card≤Fi V^Fi V:=by
  refine(card_le_univ _).trans ?_
  have he:=Fintype.card_le_of_injective (fun g:Eu V=>(g:V→V))
   (fun _ _ h=>Equiv.ext (congrFun h))
  rwa[Fintype.card_fun]at he
 have la:((aw S W).card:ℝ)≤(Fi V:ℝ)^Fi V:=by
  exact_mod_cast cp
 have cw:0<((aw S W).card:ℝ):=Nat.cast_pos.mpr (card_pos.mpr ⟨1,one_mem S W⟩)
 rw[aq,div_le_iff₀ (Real.log_pos dS)]
 simpa only[Real.log_pow]using Real.log_le_log cw la
lemma qN(n:ℕ)(H T:ℝ)(hn:9≤n)
  (hH:AB (AB 100000)≤H)(ht:H*rq n≤T)(hu:T≤n):
  100000000≤rq n∧100000≤rq (rq n)∧
   10^30≤H∧1≤rq T∧0<T:=by
 have dS:(9:ℝ)≤n:=by exact_mod_cast hn
 have aW:1≤rq n:=
  (Real.le_log_iff_exp_le (by linarith only[dS])).mpr
    (by linarith only[Real.exp_one_lt_three,dS])
 have zu:=(Real.exp_pos _).trans_le hH
 have zv:=(le_mul_of_one_le_right zu.le aW).trans ht
 have yJ:=zu.trans_le zv
 have u6:AB 100000≤rq T:=
  (Real.le_log_iff_exp_le yJ).mpr (hH.trans zv)
 have u7:=u6.trans (Real.log_le_log yJ hu)
 have ef:(10:ℝ)^30≤AB 100000:=calc
  _=(1000:ℝ)^10:=by norm_num
  _≤AB 10000^10:=pow_le_pow_left₀ (by norm_num)
   (le_trans (by norm_num) (Real.add_one_le_exp 10000)) 10
  _=_:=by rw[←Real.exp_nat_mul];norm_num
 exact⟨by linarith only[ef,u7],
  (Real.le_log_iff_exp_le (by linarith only[aW])).mpr u7,
  by linarith only[ef,Real.add_one_le_exp (AB 100000),hH],
  by linarith only[ef,u6],yJ⟩
lemma mc(W a:ℕ)(L:ℝ)(hW:1≤W)(ha:a≤100)
  (hL:100000000≤L):
  rq (dh W L a)≤rq W+200*rq L:=by
 have hw:0<(W:ℝ):=Nat.cast_pos.mpr hW
 have mv:(a:ℝ)≤100:=by exact_mod_cast ha
 have hc:(1:ℝ)≤⌈L⌉₊:=le_trans (by linarith only[hL]) (Nat.le_ceil L)
 have vP:0<(⌈L⌉₊:ℝ):=zero_lt_one.trans_le hc
 have lT:(⌈L⌉₊:ℝ)≤L^2:=by
  have hf:=Nat.ceil_lt_add_one (show 0≤L by linarith only[hL])
  nlinarith only[hf,hL]
 have aW:=Real.log_le_log vP lT
 rw[Real.log_pow,Nat.cast_ofNat]at aW
 rw[dh,Nat.cast_mul,Nat.cast_pow,Real.log_mul hw.ne' (pow_pos vP a).ne',
  Real.log_pow]
 have n1:=mul_le_mul mv aW (Real.log_nonneg hc) (by norm_num)
 linarith only[n1]
lemma g9(W:ℕ)(hW:1≤W):
  rq (4000000*W:ℕ)≤rq W+100:=by
 have hw:0<(W:ℝ):=Nat.cast_pos.mpr hW
 have hb:(4000000:ℝ)≤AB 100:=calc
  _≤(11:ℝ)^10:=by norm_num
  _≤AB 10^10:=pow_le_pow_left₀ (by norm_num)
   (le_trans (by norm_num) (Real.add_one_le_exp 10)) 10
  _=_:=by rw[←Real.exp_nat_mul];norm_num
 have h:=(Real.log_le_iff_le_exp (by norm_num:(0:ℝ)<4000000)).mpr hb
 rw[Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hw.ne',add_comm]
 exact add_le_add le_rfl h
end aB
end
section
namespace aB
open Finset af bl
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{U:ℕ}{h:Eu V}{X Y:Fn V}
lemma kL(hs:∀g∈S,g⁻¹∈S)
  {g:Eu V}(hg:g∈bK S U h X):g⁻¹∈bK S U h X:=by
 obtain⟨hb,hc,hx⟩:=bO.mp hg
 refine bO.mpr ⟨inv_mem hs hb,?_,?_⟩
 ·suffices g*(g⁻¹*h)=g*(h*g⁻¹)from mul_left_cancel this
  rw[mul_inv_cancel_left,←mul_assoc,hc,mul_assoc,mul_inv_cancel,mul_one]
 ·exact fun z hz=>g.symm_apply_eq.mpr (hx z hz).symm
lemma ss{P:Fn (Eu ↥Y)}
  (hP:∀s,s∈P↔∃g∈bK S U h X,∀y:↥Y,(s y).val=g y.val)
  (l:List (Eu ↥Y))(hl:∀s∈l,s∈P):
  ∃g∈aw S (2*U*l.length),∀y:↥Y,(l.prod y).val=g y.val:=by
 induction l with
 | nil=>exact⟨1,one_mem _ _,fun _=>rfl⟩
 | cons s l ih=>
  obtain⟨g,hg,he⟩:=(hP s).mp (hl s List.mem_cons_self)
  obtain⟨v,hv,hf⟩:=ih (fun a ha=>hl a (List.mem_cons_of_mem s ha))
  refine⟨g*v,?_,?_⟩
  ·rw[List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm]
   exact af.mul_mem (bO.mp hg).1 hv
  ·intro y
   change(s (l.prod y)).val=g (v y.val)
   rw[he,hf]
lemma qO(hs:∀g∈S,g⁻¹∈S)(h:Eu V)(X Y:Fn V)
  (P:Fn (Eu ↥Y))
  (hP:∀s,s∈P↔∃g∈bK S U h X,∀y:↥Y,(s y).val=g y.val):
  (∀s∈P,s⁻¹∈P)∧∀R:ℕ,2≤Y.card→
    (∀a∈alternatingGroup ↥Y,a∈aw P R)→
    Y.card.factorial≤2*(aw S (2*U*R)).card:=by
 constructor
 ·intro s nk
  obtain⟨g,hg,he⟩:=(hP s).mp nk
  refine(hP _).mpr ⟨g⁻¹,kL hs hg,?_⟩
  intro y
  change(s.symm y).val=g.symm y.val
  apply g.injective
  rw[←he,s.apply_symm_apply,g.apply_symm_apply]
 intro R hY vH
 have sb (a:alternatingGroup ↥Y):∃g∈aw S (2*U*R),
   ∀y:↥Y,(a.val y).val=g y.val:=by
  obtain⟨l,hl,hR,he⟩:=cD.mp (vH a.val a.property)
  obtain⟨g,hg,hf⟩:=ss hP l hl
  rw[he]at hf
  exact⟨g,aF (Nat.mul_le_mul_left _ hR) hg,hf⟩
 choose v hv he using sb
 let mV (a:alternatingGroup ↥Y):↥(aw S (2*U*R)):=⟨v a,hv a⟩
 have dY:In mV:=by
  intro a b k3
  have uE:v a=v b:=congrArg Subtype.val k3
  apply Subtype.ext
  apply Equiv.ext
  intro y
  apply Subtype.ext
  rw[he,he,uE]
 have hc:=Fintype.card_le_of_injective mV dY
 rw[Fintype.card_coe]at hc
 let:Nontrivial ↥Y:=Fintype.one_lt_card_iff_nontrivial.mp (by
  rw[Fintype.card_coe]
  exact hY)
 have cp:=Nat.mul_le_mul_left 2 hc
 rw[two_mul_card_alternatingGroup,Fintype.card_perm,Fintype.card_coe]at cp
 exact cp
end aB
end
section
namespace aB
open Finset af aj al bl
noncomputable section
variable{V:Type*}[Ft V][De V]
def jv(S:Fn (Eu V)):Prop:=
 ∀p q:aa V 9,∃g∈Subgroup.closure (S:Set (Eu V)),
  ∀i,g (p i)=q i
def kh(S:Fn (Eu V))(U:ℕ)(H lo:ℝ):Prop:=
 ∃(Y:Fn V) (P:Fn (Eu ↥Y)),
  9≤Y.card∧Y.card<Fi V∧lo≤rq Y.card∧
  rq Y.card≤(999/1000:ℝ)*rq (Fi V)∧
  (∀g∈P,g⁻¹∈P)∧jv P∧H*rq Y.card≤aq P 1∧
  ∀R:ℕ,(∀g∈alternatingGroup ↥Y,g∈aw P R)→
     Y.card.factorial≤2*(aw S (2*U*R)).card
lemma iD(P:Fn (Eu V))(a:ℝ)
  (hN:0<(Fi V:ℝ))(hL:0<rq (Fi V))
  (ha:(Fi V:ℝ)^a≤P.card):a≤aq P 1:=by
 have hp:P⊆aw P 1:=by
  intro g hg
  exact cD.mpr ⟨[g],by simp[hg]⟩
 have hc:=Real.log_le_log (Real.rpow_pos_of_pos hN a)
  (ha.trans (Nat.cast_le.mpr (card_le_card hp)))
 rw[Real.log_rpow hN]at hc
 exact(le_div_iff₀ hL).mpr hc
lemma pC{T L k F lo:ℝ}(ht:0≤T)(hF:0≤F)
  (e3:lo≤(9999/10000:ℝ)*F)(hk:(9999/10000:ℝ)*T≤k)
  (d2:(T-k)*L≤(1/10^8:ℝ)*k*F):
  T*L+(1/10^8:ℝ)*T*lo≤k*L+(1/10000000:ℝ)*k*F:=by
 have ha:=AE e3 ht
 have hb:=AC hk hF
 linarith only[ha,hb,d2,mul_nonneg ht hF]
lemma md{S:Fn (Eu V)}{U k:ℕ}{H T lo:ℝ}
  (hs:∀g∈S,g⁻¹∈S)(h:Eu V)(hh:h∈aw S U)
  (hL:100000000≤rq (Fi V))(hH:10^30≤H)
  (hT:H*rq (Fi V)≤T)(hl:10≤lo)
  (e3:lo≤(9999/10000:ℝ)*rq (ar h).card)
  (hf:((ar h).card:ℝ)≤(Fi V:ℝ)^((999:ℝ)/1000))
  (hk:(9999/10000:ℝ)*T≤k)(hu:(k:ℝ)≤((ar h).card:ℝ)^((1:ℝ)/3))
  (d2:(T-(k:ℝ))*rq (Fi V)≤(1/10^8:ℝ)*k*rq (ar h).card)
  (ht:∀p q:aa V k,∃g∈aw S U,∀i,g (p i)=q i):
  T*rq (Fi V)+(1/10^8:ℝ)*T*lo≤rq (aw S (4*U)).card∨
   kh S U H lo:=by
 have u8:0≤rq (Fi V):=by linarith only[hL]
 have u9:0≤H:=by linarith only[hH]
 have va:=(mul_nonneg u9 u8).trans hT
 have xi:0≤rq (ar h).card:=by linarith only[hl,e3]
 have dM:100000000*rq (Fi V)≤(k:ℝ):=by
  linarith only[AC hH u8,hT,hk,hL]
 have pY:100000000≤k:=by
  exact_mod_cast(show(100000000:ℝ)≤k by linarith only[dM,hL])
 have vb:=bl.iA _ _ hu
 have xj:0<(ar h).card:=(pow_pos (by omega:0<k) 3).trans_le vb
 have xR:=card_le_univ (ar h)
 have vc:0<Fi V:=xj.trans_le xR
 have yF:100000000*rq (ar h).card≤(k:ℝ):=
  (AE (Real.log_le_log (Nat.cast_pos.mpr xj) (Nat.cast_le.mpr xR))
    (by norm_num:(0:ℝ)≤100000000)).trans dM
 by_cases hb:T*rq (Fi V)+(1/10^8:ℝ)*T*lo≤rq (aw S (4*U)).card
 ·exact Or.inl hb
 right
 have aW:=(le_of_not_ge hb).trans (pC va xi e3 hk d2)
 obtain⟨X,Y,_,hy,_,_,ef,yG,_,_,P,hP,cp,qH⟩:=
  eX hs h hh pY yF vb ht aW
 have xY:0<(Y.card:ℝ):=Nat.cast_pos.mpr (by omega)
 have xk:lo≤rq Y.card:=by
  have he:=Real.log_le_log (Real.rpow_pos_of_pos (Nat.cast_pos.mpr xj) _) ef
  rw[Real.log_rpow (Nat.cast_pos.mpr xj)]at he
  exact e3.trans he
 have vQ:rq Y.card≤(999/1000:ℝ)*rq (Fi V):=by
  have AU:Y.card≤(ar h).card:=card_le_card (hy.trans sdiff_subset)
  have he:=Real.log_le_log xY ((Nat.cast_le.mpr AU).trans hf)
  rw[Real.log_rpow (Nat.cast_pos.mpr vc)]at he
  exact he
 have yK:Y.card<Fi V:=by
  by_contra! vd
  have he:=Real.log_le_log (Nat.cast_pos.mpr vc) (Nat.cast_le.mpr vd)
  linarith only[hL,vQ,he]
 obtain⟨rz,xl⟩:=qO hs h X Y P hP
 refine⟨Y,P,by omega,yK,xk,vQ,rz,qH,?_,fun R=>xl R (by omega)⟩
 have vR:H*rq Y.card≤(9998/10000:ℝ)*k:=by
  linarith only[AE vQ u9,hT,hk,va]
 refine vR.trans (iD P _ ?_ ?_ ?_)
 ·rw[Fintype.card_coe];exact xY
 ·rw[Fintype.card_coe];linarith only[hl,xk]
 ·rw[Fintype.card_coe];exact cp
end
end aB
end
section
namespace aB
open Finset af al aj
noncomputable section
lemma oB{W R b:ℕ}{L c:ℝ}(hL:100000000≤L)
  (vP:c≤10^7)(hb:b≤6)
  (hr:(R:ℝ)≤c*((W:ℝ)+dh W L 10)*L^b):R≤dh W L 20:=by
 have hW:(W:ℝ)≤dh W L 10:=Nat.cast_le.mpr (jt W _ hL)
 have hp:1≤L:=by linarith only[hL]
 have hh:c*((W:ℝ)+dh W L 10)≤20000000*dh W L 10:=by
  have hu:=AC vP
   (show 0≤(W:ℝ)+dh W L 10 by positivity)
  linarith only[hu,hW]
 apply Nat.cast_le (α:=ℝ) |>.mp
 refine hr.trans ((mul_le_mul hh (pow_le_pow_right₀ hp hb)
  (pow_nonneg (zero_le_one.trans hp) _) (by positivity)).trans ?_)
 rw[mul_assoc]
 refine(AE (ju W 10 6 hL) (by norm_num:(0:ℝ)≤20000000)).trans ?_
 exact_mod_cast cB W hL (by decide:20000000≤100000000) (by decide:10+6<20)
lemma su(n:ℕ)(hL:100000000≤rq n):
  rq n^20≤(n:ℝ)^((999:ℝ)/1000):=by
 have hn:1≤(n:ℝ):=by exact_mod_cast(show 1≤n by have:=iz n hL;omega)
 have hl:=(cU n hL).2.1
 calc
  _=(rq n^4)^5:=by rw[←pow_mul]
  _≤((n:ℝ)^((1:ℝ)/10000))^5:=
   pow_le_pow_left₀ (by positivity) (by linarith only[hl,show 0≤rq n^4 by positivity]) _
  _≤_:=by
   rw[←Real.rpow_mul_natCast (AP n)]
   exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{W:ℕ}{H:ℝ}
def oC (S:Fn (Eu V))(R:ℕ):Prop:=
 ∀g∈aw S R,g≠1→((ar g).card:ℝ)≤(Fi V:ℝ)^((999:ℝ)/1000)
end
end aB
end
section
namespace aB
open af al Finset aj
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{W:ℕ}{H:ℝ}
lemma pD(hs:∀g∈S,g⁻¹∈S)
  (hL:100000000≤rq (Fi V))
  (hH:10^30≤H)(hT:H*rq (Fi V)≤aq S W)
  (ht:aq S W≤(Fi V:ℝ)^((1:ℝ)/10000))
  (h:bY S (dh W (rq (Fi V)) 100))
  (hr:cW S (dh W (rq (Fi V)) 10) ⌊(1-dB)*aq S W⌋₊)
  (hc:¬oC S (dh W (rq (Fi V)) 32)):
  let L:=rq (Fi V)
  aq S W*(1+1/10^10)≤aq S (dh W L 100)∨
   kh S (dh W L 40) H (9/10*L):=by
 intro L
 let T:=aq S W
 let D:=⌊(1-dB)*T⌋₊
 have yL:100000000≤L:=hL
 have hl:0<L:=by linarith only[yL]
 have hb:10^30*L≤T:=(AC hH hl.le).trans hT
 obtain⟨hd,ve⟩:=m5 _ _ hL hb ht
 have yM:1≤D:=by
  exact_mod_cast(show(1:ℝ)≤D from le_trans (by linarith only[yL]:(1:ℝ)≤L) hd)
 obtain⟨p,hp,_,ha⟩:=hr
 unfold oC at hc
 push Not at hc
 obtain⟨g,hg,dA,hf⟩:=hc
 have AV:=eD W hL (by decide:32≤100)
 have yN:=h g (aF (AV.trans (by omega)) hg) dA
 obtain⟨w,hw,e3,tD⟩:=eH hs hL p hp
  (eD W hL (by decide:10≤32)) hd ve ha g hg hf yN
 obtain⟨aW,hk,hu,d2⟩:=m2 _ T _ hL hb ht e3
 have hm:=md hs w (aF (pz W hL) hw)
  hL hH hT (by linarith only[yL]:10≤(9/10:ℝ)*L) aW tD hk hu d2 (by
   intro x y
   obtain⟨a,qE,jd⟩:=l8 hs yM hp ha x y
   exact⟨a,aF (cB W hL (by decide) (by decide)) qE,jd⟩)
 refine hm.imp_left fun xm=>(le_div_iff₀ hl).mpr ?_
 have cw:0≤T:=by linarith only[hb,hl]
 refine le_trans ?_ (xm.trans (eY S (cB W hL (by decide) (by decide))))
 change T*_*L≤T*L+_*T*(_*L)
 linarith only[mul_nonneg cw hl.le]
end aB
end
section
namespace aB
open Real
lemma me(N B:ℕ)(hn:9≤N)(hc:N.factorial≤2*B):
  (N:ℝ)/4≤rq B:=by
 have jU:2^(N-1)≤N.factorial:=calc
  _≤(N+1-(N-1))^(N-1):=Nat.pow_le_pow_left (by omega) _
  _≤N.descFactorial (N-1):=Nat.pow_sub_le_descFactorial N (N-1)
  _≤_:=by
   rw[Nat.descFactorial_eq_div (Nat.sub_le _ _)]
   exact Nat.div_le_self _ _
 have hb:0<B:=by
  have hh:=(Nat.factorial_pos N).trans_le hc
  omega
 have he:rq ((2:ℝ)^(N-1))≤rq (2*(B:ℝ)):=
  log_le_log (by positivity) (by exact_mod_cast jU.trans hc)
 rw[log_pow,log_mul (by norm_num) (by positivity),Nat.cast_sub (by omega),Nat.cast_one]at he
 have dS:(9:ℝ)≤N:=by exact_mod_cast hn
 have rP:1/2≤rq 2:=by
  have hl:=log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2⁻¹)
  rw[log_inv]at hl
  linarith only[hl]
 linarith only[dS,he,AE rP (show 0≤(N:ℝ)-2 by linarith)]
lemma tO{L:ℝ}(hL:100000000≤L):
  4*L≤AB (L*(1/10000)):=by
 have hs:4*(30000:ℝ)^3≤L^2:=
  (by norm_num:4*(30000:ℝ)^3≤(100000000:ℝ)^2).trans
    (pow_le_pow_left₀ (by norm_num) hL 2)
 calc
  _=4*(30000:ℝ)^3*L/(30000:ℝ)^3:=by ring
  _≤L^2*L/(30000:ℝ)^3:=
   div_le_div_of_nonneg_right (AC hs (by linarith)) (by norm_num)
  _=(L/30000)^3:=by ring
  _≤AB (L/30000)^3:=
   pow_le_pow_left₀ (by linarith) (by linarith only[add_one_le_exp (L/30000)]) 3
  _=_:=by rw[←exp_nat_mul];congr 1;push_cast;ring
lemma yO(n N B:ℕ)(hL:100000000≤rq n)(hn:9≤N)
  (hN:19*rq (rq n)≤rq N)(hc:N.factorial≤2*B):
  let L:=rq n
  4*(⌈L^4⌉₊:ℝ)≤rq B/L∧
   ((2/10000:ℝ)*L≤rq N→(n:ℝ)^((1:ℝ)/10000)≤rq B/L):=by
 intro L
 change 100000000≤L at hL
 have hl:0<L:=by linarith only[hL]
 have hp:0<(N:ℝ):=by positivity
 have hg:=me N B hn hc
 constructor
 ·have jU:L^19≤(N:ℝ):=by
   apply(Real.log_le_log_iff (by positivity) hp).mp
   rw[log_pow,Nat.cast_ofNat]
   exact hN
  have qC:1≤L^4:=one_le_pow₀ (by linarith only[hL])
  have lT:(⌈L^4⌉₊:ℝ)≤2*L^4:=
   (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith only[qC])
  have vS:32*L^5≤L^6:=by
   rw[pow_succ L 5,mul_comm]
   exact AE (by linarith only[hL]) (by positivity)
  have yP:L^6≤L^19:=pow_le_pow_right₀ (by linarith only[hL]) (by decide)
  apply(le_div_iff₀ hl).mpr
  linarith only[AC lT hl.le,vS,yP,jU,hg]
 ·intro dM
  have nn:0<n:=Nat.pos_of_ne_zero (by intro hz;unfold L at hL;norm_num[hz]at hL)
  have vl:AB (L*(1/10000))*AB (L*(1/10000))≤N:=by
   rw[←exp_add,show L*(1/10000)+L*(1/10000)=(2/10000)*L by ring]
   exact(le_log_iff_exp_le hp).mp dM
  rw[rpow_def_of_pos (by positivity),le_div_iff₀ hl]
  change AB (L*(1/10000))*L≤rq B
  linarith only[vl,hg,AE (tO hL) (exp_pos (L*(1/10000))).le]
end aB
end
end ag
namespace ag
section
namespace aB
open af Real
lemma jw(n:ℕ)(hL:100000000≤rq n)
  (uh:100000≤rq (rq n)):
  let L:=rq n
  let D:=⌈(100/aU)*L⌉₊
  6≤D∧D≤n∧(D:ℝ)≤L^3∧(D:ℝ)≤10^21*L:=by
 intro L D
 change 100000000≤L at hL
 change 100000≤rq L at uh
 have hn:0<(n:ℝ):=by
  have hl:0<rq n:=by change 0<L;linarith only[hL]
  by_contra! hh
  exact hl.not_ge (log_nonpos (AP n) (hh.trans zero_le_one))
 have tM:0<L:=by linarith only[hL]
 have ef:(10:ℝ)^21≤L:=calc
  _≤(1000:ℝ)^10:=by norm_num
  _≤AB 10000^10:=pow_le_pow_left₀ (by norm_num)
   (le_trans (by norm_num) (add_one_le_exp 10000)) _
  _=AB 100000:=by rw[←exp_nat_mul];norm_num
  _≤L:=(le_log_iff_exp_le tM).mp uh
 have ha:(100/aU:ℝ)=10^19:=by norm_num[aU,dB]
 have hl:(100/aU)*L≤(D:ℝ):=Nat.le_ceil _
 have hu:(D:ℝ)<(100/aU)*L+1:=Nat.ceil_lt_add_one (by rw[ha];positivity)
 rw[ha]at hl hu
 have hD:(D:ℝ)≤10^21*L:=by linarith only[hu,hL]
 have zw:(D:ℝ)≤L^3:=calc
  _≤10^21*L:=hD
  _≤L*L:=AC ef tM.le
  _=L^2:=(sq _).symm
  _≤L^3:=pow_le_pow_right₀ (by linarith only[hL]) (by decide)
 refine⟨?_,?_,zw,hD⟩
 ·exact_mod_cast(show(6:ℝ)≤D by linarith only[hl,hL])
 ·have aW:=log_le_sub_one_of_pos (show 0<L/4 by positivity)
  rw[log_div tM.ne' (by norm_num)]at aW
  apply(Nat.cast_le (α:=ℝ)).mp
  refine zw.trans ((log_le_log_iff (by positivity) hn).mp ?_)
  rw[log_pow,Nat.cast_ofNat]
  change 3*rq L≤L
  linarith only[aW,hL,log_le_sub_one_of_pos (by norm_num:(0:ℝ)<4)]
end aB
end
end ag
end
section
namespace ag
namespace aB
open af aj ck ck.au Finset
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{W k:ℕ}
lemma nA(p:au V)(hn:k≤Fi V)
  (hp:∀x y:aa V k,
    1/(2*(Fi (aa V k):ℝ))≤p.an x y)
  (x:aa V k)(f:aa V k→ℝ)(hf:∀y, |f y| ≤1):
  |p.E (fun g=>f (ab k g x))-(fR V).E (fun g=>f (ab k g x))/2| ≤
   1/2:=by
 let M:ℝ:=Fi (aa V k)
 let c:=1/(2*M)
 have hM:0<M:=by
  unfold M
  rw[a1]
  exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hn)
 have hc:(∑_y:aa V k,c)=1/2:=by
  rw[sum_const,card_univ,nsmul_eq_mul]
  change M*(1/(2*M))=1/2
  field_simp
 have yQ:∑y,p.an x y=1:=by
  have h:=p.gF x (fun _=>1)
  simp only[c2,mul_one]at h
  exact h.symm
 have hu:(fR V).E (fun g=>f (ab k g x))/2=∑y,c*f y:=by
  rw[jQ,sum_div]
  refine sum_congr rfl fun y _=> ?_
  change M⁻¹*f y/2=(1/(2*M))*f y
  ring
 rw[gF,hu,←sum_sub_distrib]
 refine(abs_sum_le_sum_abs _ _).trans ?_
 calc
  _≤∑y,(p.an x y-c):=by
   refine sum_le_sum fun y _=> ?_
   have u4:0≤p.an x y-c:=sub_nonneg.mpr (hp x y)
   rw[←sub_mul,abs_mul,abs_of_nonneg u4]
   exact mul_le_of_le_one_right u4 (hf y)
  _=_:=by rw[sum_sub_distrib,yQ,hc];norm_num
lemma sv(p:au V)(hn:k≤Fi V)
  (hp:∀x y:aa V k,1/(2*(Fi (aa V k):ℝ))≤p.an x y):
  (p.bs p).eV k (1/2):=by
 have he:p.eV k 1:=by
  intro x f hf
  have hr:=abs_le.mp (nA p hn hp x f hf)
  have hu:=abs_le.mp ((fR V).lF (fun g=>f (ab k g x)) (fun _=>hf _))
  exact abs_le.mpr ⟨by linarith only[hr.1,hu.2],by linarith only[hr.2,hu.1]⟩
 intro x f hf
 let c:=(∑y,(Fi (aa V k):ℝ)⁻¹*f y)/2
 let F (y:aa V k):=p.E (fun g=>f (ab k g y))
 have hF (y): |F y-c| ≤1/2:=by
  have h:=nA p hn hp y f hf
  rw[jQ]at h
  exact h
 have hh:=he.lr (by norm_num:(0:ℝ)≤1/2) x (fun y=>F y-c) hF
 rw[j9,j9,c2,c2,sub_sub_sub_cancel_right,one_mul]at hh
 rw[←fC p,c3,c3]
 simp only[aQ]
 exact hh
end aB
end ag
namespace ag
namespace aB
open af aj ck Finset
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{k:ℕ}
lemma qP (hs : ∀ g ∈ S, g⁻¹ ∈ S) (x : aa V k) (g : Eu V)
  (hg:g∈Subgroup.closure (S:Set (Eu V))):
  ∃b∈aw S (Fi (aa V k)),ab k b x=ab k g x:=by
 let N:=Fi (aa V k)
 let C (r:ℕ):=(aw S r).image fun b=>ab k b x
 have hx (r:ℕ):x∈C r:=mem_image.mpr ⟨1,one_mem S r,bc k x⟩
 have b4:∃r<N,C (r+1)⊆C r:=by
  by_contra! h
  have cp (r:ℕ) (hr:r≤N):r<(C r).card:=by
   induction r with
   | zero=>exact card_pos.mpr ⟨x,hx 0⟩
   | succ r ih=>
    have uZ:(C r).card<(C (r+1)).card:=
          card_lt_card ⟨image_mono _ (aF (Nat.le_succ _)),h r hr⟩
    exact lt_of_le_of_lt (ih (Nat.le_of_succ_le hr)) uZ
  exact(cp N le_rfl).not_ge (card_le_univ _)
 obtain⟨r,hr,ox⟩:=b4
 have dF (a:Eu V) (ha:a∈S) (z:aa V k) (hz:z∈C r):
   ab k a z∈C r:=by
  obtain⟨b,hb,rfl⟩:=mem_image.mp hz
  have mv:a∈aw S 1:=cD.mpr ⟨[a],by simp[ha]⟩
  apply ox
  refine mem_image.mpr ⟨a*b,?_,aQ _ _ _ _⟩
  rw[Nat.add_comm]
  exact af.mul_mem mv hb
 have vT:∀z,z∈C r↔ab k g z∈C r:=by
  refine Subgroup.closure_induction
   (p:=fun a _=>∀z,z∈C r↔ab k a z∈C r) ?_ ?_ ?_ ?_ hg
  ·intro a ha z
   refine⟨dF a ha z,fun hz=> ?_⟩
   simpa only[←aQ,inv_mul_cancel,bc]using dF a⁻¹ (hs a ha) _ hz
  ·intro z
   rw[bc]
  ·intro a b _ _ bI bB z
   rw[aQ]
   exact(bB z).trans (bI _)
  ·intro a _ bI z
   simpa only[←aQ,mul_inv_cancel,bc]using(bI (ab k a⁻¹ z)).symm
 obtain⟨b,hb,he⟩:=mem_image.mp ((vT x).mp (hx r))
 exact⟨b,aF hr.le hb,he⟩
lemma mf(hs:∀g∈S,g⁻¹∈S)(hn:9≤Fi V)(h:jv S)
  (hk:k≤9)(x y:aa V k):
  ∃b∈aw S (Fi (aa V k)),ab k b x=y:=by
 obtain⟨z⟩:Nonempty (aa V 9):=
  Function.Embedding.nonempty_of_card_le (by rw[Fintype.card_fin];exact hn)
 let i:Fin k↪Fin 9:=Fin.castLEEmb hk
 obtain⟨a,ha⟩:=cR.extend (i.trans z) x
 obtain⟨b,hb⟩:=cR.extend (i.trans z) y
 obtain⟨g,hg,he⟩:=h (ab 9 a z) (ab 9 b z)
 obtain⟨c,hc,jI⟩:=qP hs x g hg
 refine⟨c,hc,jI.trans (Fu fun j=> ?_)⟩
 change g (x j)=y j
 rw[←ha j,←hb j]
 exact he (i j)
lemma tP (R : ℕ) [Nonempty (aa V k)]
  (ht:∀x y:aa V k,∃b∈aw S R,ab k b x=y):
  ∃q:au V,q.ax S R∧∀x y:aa V k,
   1/(Fi (aa V k):ℝ)^2≤q.an x y:=by
 choose f kv tB using ht
 let B:=(univ:Fn (aa V k×aa V k)).image fun z=>f z.1 z.2
 have hf (x y:aa V k):f x y∈B:=mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩
 have hc:0<B.card:=by
  obtain⟨x⟩:Nonempty (aa V k):=inferInstance
  exact card_pos.mpr ⟨_,hf x x⟩
 have hu:B.card≤Fi (aa V k)^2:=by
  refine card_image_le.trans ?_
  rw[card_univ,Fintype.card_prod,pow_two]
 let q:au V:=
  { w := fun g => if g ∈ B then (B.card : ℝ)⁻¹ else 0
    aK:=fun g=>by split<;>positivity
    bH := by
     rw[←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
          mul_inv_cancel₀ (by positivity)]}
 refine⟨q,?_,?_⟩
 ·intro g hg
  have qE:g∈B:=by by_contra h;simp[q,h]at hg
  obtain⟨z,_,rfl⟩:=mem_image.mp qE
  exact kv _ _
 ·intro x y
  unfold au.an
  refine le_trans ?_ (single_le_sum (f:=fun g=>if ab k g x=y then q.w g else 0)
   (fun g _=>ite_nonneg (q.aK g) le_rfl) (mem_univ (f x y)))
  rw[if_pos (tB x y)]
  change _≤ if f x y∈B then(B.card:ℝ)⁻¹ else 0
  rw[if_pos (hf x y),←one_div]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hu)
lemma rl(p:au V)(x:aa V k):
  ∑y,p.an x y=1:=by
 simpa only[au.c2,mul_one]using(p.gF x (fun _=>1)).symm
lemma pE(p q:au V)(x y:aa V k):
  (p.bs q.reverse).an x y=∑z,p.an x z*q.an y z:=by
 have h (z:aa V k):
   q.reverse.E (fun g=>if ab k g z=y then(1:ℝ)else 0)=q.an y z:=
  (dC.c4 q.reverse z y).symm.trans (dC.g4 q z y)
 rw[dC.c4,au.c3]
 simp only[aQ,h]
 exact p.gF x (q.an y)
lemma tQ{X:Type*}[Ft X][Nonempty X]
  (p q:X→ℝ)(hp:∑z,p z=1)(hq:∑z,q z=1)
  (j:ℕ)(hj:j≤Fi X)
  (iK:∀z,(j:ℝ)/(2*(Fi X:ℝ)^2)≤p z)
  (gE:∀z,1/(Fi X:ℝ)^2≤q z):
  ((j:ℝ)+1)/(2*(Fi X:ℝ)^2)≤∑z,p z*q z:=by
 let N:=(Fi X:ℝ)
 let a:=(j:ℝ)/(2*N^2)
 have hn:0<N:=Nat.cast_pos.mpr Fintype.card_pos
 have kq:(j:ℝ)≤N:=Nat.cast_le.mpr hj
 have c1:1/2≤1-N*a:=by
  unfold a
  field_simp
  linarith only[kq]
 calc
  _=(1/2)*(1/N^2)+a:=by unfold a N;ring
  _≤(1-N*a)*(1/N^2)+a:=
   add_le_add (AC c1 (by positivity)) le_rfl
  _=∑z,((p z-a)*(1/N^2)+a*q z):=by
   rw[sum_add_distrib,←sum_mul,←mul_sum,sum_sub_distrib,hp,hq,
    sum_const,card_univ,nsmul_eq_mul,mul_one]
  _≤_:=by
   refine sum_le_sum fun z _=> ?_
   have h:=AE (gE z) (sub_nonneg.mpr (iK z))
   exact(add_le_add h (le_refl (a*q z))).trans_eq (by unfold a N;ring)
lemma qQ[Nonempty (aa V k)](hs:∀g∈S,g⁻¹∈S)
  {R:ℕ}(q:au V)(lJ:q.ax S R)
  (hq:∀x y:aa V k,1/(Fi (aa V k):ℝ)^2≤q.an x y)
  (j:ℕ)(hj:j≤Fi (aa V k)):
  ∃p:au V,p.ax S (j*R)∧∀x y:aa V k,
   (j:ℝ)/(2*(Fi (aa V k):ℝ)^2)≤p.an x y:=by
 induction j with
 | zero=>
  refine⟨bf.kb V,?_,?_⟩
  ·intro g hg
   have h:g=1:=by by_contra h;simp[bf.kb,h]at hg
   rw[h]
   exact one_mem _ _
  ·intro x y
   rw[Nat.cast_zero,zero_div]
   exact dC.fG _ x y
 | succ j ih=>
  have os:=Nat.le_of_succ_le hj
  obtain⟨p,hp,iK⟩:=ih os
  rw[Nat.succ_mul]
  refine⟨p.bs q.reverse,hp.bs (lJ.reverse hs),fun x y=> ?_⟩
  rw[pE,Nat.cast_succ]
  exact tQ _ _ (rl p x) (rl q y) j os (iK x) (hq y)
end aB
end ag
namespace ag
section
namespace bQ
open Finset Equiv
variable{V:Type*}[Ft V][De V]
def c8(a b:Eu V):=a*b*a⁻¹*b⁻¹
def eI(a:Eu V)(x:V):Fn V:={a x,a⁻¹ x}
def nB(a b:Eu V):Fn V:=
 (a.support∩b.support).filter fun x=>
   Disjoint (eI a x) b.support∧Disjoint (eI b x) a.support
def ed(a:Eu V)(N:Fn V):=a.support.filter fun x=>x∈N∧a x∈N
end bQ
end
section
namespace bQ
open Finset Equiv
variable{V:Type*}{a b:Eu V}{x:V}
lemma pF(a:Eu V)(x:V):a (a⁻¹ x)=x:=a.apply_symm_apply x
lemma xo(a:Eu V)(x:V):a⁻¹ (a x)=x:=a.symm_apply_apply x
variable[Ft V][De V]
lemma jx(h:x∉a.support):a⁻¹ x=x:=by
 apply a.injective
 rw[pF,Perm.notMem_support.mp h]
lemma inv_mem(h:x∈a.support):a⁻¹ x∈a.support:=by
 rw[←Perm.apply_mem_support (f:=a),pF]
 exact h
lemma m6(a b:Eu V):
  let I:=a.support∩b.support
  (c8 a b).support⊆I∪I.image a∪I.image b:=by
 intro I x hx
 have hm:=Perm.mem_support.mp hx
 change a (b (a⁻¹ (b⁻¹ x)))≠x at hm
 by_cases ha:x∈a.support
 ·by_cases hb:x∈b.support
  ·exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_inter.mpr ⟨ha,hb⟩))))
  ·have h':a⁻¹ x∈b.support:=by
    by_contra hn
    exact hm (by rw[jx hb,Perm.notMem_support.mp hn,pF])
   exact mem_union.mpr (.inl (mem_union.mpr (.inr
    (mem_image.mpr ⟨_,mem_inter.mpr ⟨inv_mem ha,h'⟩,pF _ _⟩))))
 ·have h':b⁻¹ x∈a.support:=by
   by_contra hn
   exact hm (by rw[jx hn,pF,Perm.notMem_support.mp ha])
  have hb:x∈b.support:=by
   by_contra hn
   rw[jx hn]at h'
   exact ha h'
  exact mem_union.mpr (.inr
   (mem_image.mpr ⟨_,mem_inter.mpr ⟨h',inv_mem hb⟩,pF _ _⟩))
lemma rm(a b:Eu V):
  let I:=a.support∩b.support
  (ed a b.support).card≤(I∩I.image a).card:=by
 intro I
 rw[←card_image_of_injective (ed a b.support) a.injective]
 apply card_le_card
 intro y hy
 obtain⟨x,hx,rfl⟩:=mem_image.mp hy
 obtain⟨ha,hb,sS⟩:=mem_filter.mp hx
 exact mem_inter.mpr ⟨mem_inter.mpr ⟨Perm.apply_mem_support.mpr ha,sS⟩,
  mem_image.mpr ⟨x,mem_inter.mpr ⟨ha,hb⟩,rfl⟩⟩
lemma ki(a b:Eu V):
  let I:=a.support∩b.support
  (c8 a b).support.card+(ed a b.support).card+(ed b a.support).card≤
    3*I.card:=by
 intro I
 have ha:=rm a b
 have hb:=rm b a
 dsimp only at ha hb
 rw[inter_comm b.support a.support]at hb
 have bI:=card_union_add_card_inter I (I.image a)
 have bB:=card_union_add_card_inter (I∪I.image a) (I.image b)
 rw[card_image_of_injective I a.injective]at bI
 rw[card_image_of_injective I b.injective]at bB
 have sS:(ed b a.support).card≤((I∪I.image a)∩I.image b).card:=
  hb.trans (card_le_card (inter_subset_inter (subset_union_left) (Subset.refl _)))
 have hs:=card_le_card (m6 a b)
 change(ed a b.support).card≤(I∩I.image a).card at ha
 change(c8 a b).support.card≤(I∪I.image a∪I.image b).card at hs
 omega
lemma bA(h:x∈nB a b):
  x∈a.support∧x∈b.support∧a x∉b.support∧a⁻¹ x∉b.support∧
   b x∉a.support∧b⁻¹ x∉a.support:=by
 obtain⟨hi,bI,bB⟩:=mem_filter.mp h
 obtain⟨ha,hb⟩:=mem_inter.mp hi
 exact⟨ha,hb,disjoint_left.mp bI (by simp[eI]),disjoint_left.mp bI (by simp[eI]),
  disjoint_left.mp bB (by simp[eI]),disjoint_left.mp bB (by simp[eI])⟩
lemma cr(h:x∈nB a b):
  c8 a b x=a x∧c8 a b (a x)=b x∧c8 a b (b x)=x:=by
 obtain⟨_,_,ha,mv,hb,sS⟩:=bA h
 simp only[c8,Perm.mul_apply]
 refine⟨?_,?_,?_⟩
 ·rw[jx sS,pF]
 ·rw[jx ha,xo,Perm.notMem_support.mp hb]
 ·rw[xo,Perm.notMem_support.mp mv,pF]
def kV(a b:Eu V):=
 nB a b∪(nB a b).image a∪(nB a b).image b
lemma jy(a b:Eu V):(kV a b).card=3*(nB a b).card:=by
 have bI:Disjoint (nB a b) ((nB a b).image a):=by
  refine disjoint_left.mpr fun y hy gT=> ?_
  obtain⟨x,hx,rfl⟩:=mem_image.mp gT
  exact(bA hx).2.2.1 (bA hy).2.1
 have bB:Disjoint (nB a b∪(nB a b).image a) ((nB a b).image b):=by
  refine disjoint_left.mpr fun y hy gT=> ?_
  obtain⟨x,hx,rfl⟩:=mem_image.mp gT
  apply(bA hx).2.2.2.2.1
  rcases mem_union.mp hy with h | h
  ·exact(bA h).1
  ·obtain⟨z,hz,he⟩:=mem_image.mp h
   rw[←he]
   exact Perm.apply_mem_support.mpr (bA hz).1
 rw[kV,card_union_of_disjoint bB,card_union_of_disjoint bI,
  card_image_of_injective _ a.injective,card_image_of_injective _ b.injective]
 omega
lemma jz(a b:Eu V):kV a b⊆(c8 a b).support:=by
 intro y hy
 rw[Perm.mem_support]
 rcases mem_union.mp hy with h | h
 ·rcases mem_union.mp h with h | h
  ·rw[(cr h).1]
   exact Perm.mem_support.mp (bA h).1
  ·obtain⟨x,hx,rfl⟩:=mem_image.mp h
   rw[(cr hx).2.1]
   intro he
   apply(bA hx).2.2.1
   rw[←he]
   exact Perm.apply_mem_support.mpr (bA hx).2.1
 ·obtain⟨x,hx,rfl⟩:=mem_image.mp h
  rw[(cr hx).2.2]
  exact(Perm.mem_support.mp (bA hx).2.1).symm
lemma m7(a b:Eu V):
  Disjoint ((c8 a b)^3).support (kV a b):=by
 refine disjoint_right.mpr fun y hy=>Perm.notMem_support.mpr ?_
 rw[pow_succ,pow_two,Perm.mul_apply,Perm.mul_apply]
 rcases mem_union.mp hy with h | h
 ·rcases mem_union.mp h with h | h
  ·obtain⟨bI,bB,eG⟩:=cr h
   rw[bI,bB,eG]
  ·obtain⟨x,hx,rfl⟩:=mem_image.mp h
   obtain⟨bI,bB,eG⟩:=cr hx
   rw[bB,eG,bI]
 ·obtain⟨x,hx,rfl⟩:=mem_image.mp h
  obtain⟨bI,bB,eG⟩:=cr hx
  rw[eG,bI,bB]
lemma iA(a b:Eu V):
  ((c8 a b)^3).support.card + (ed a b.support).card + (ed b a.support).card +
    3*(nB a b).card≤3*(a.support∩b.support).card:=by
 have h:=card_le_card (union_subset (Perm.support_pow_le (c8 a b) 3) (jz a b))
 rw[card_union_of_disjoint (m7 a b),jy]at h
 have hb:=ki a b
 dsimp only at hb
 omega
lemma oD(a b:Eu V)(h:(a.support∩b.support).card=1):
  (c8 a b).IsThreeCycle:=by
 obtain⟨x,hx⟩:=card_eq_one.mp h
 have hi:x∈a.support∩b.support:=by rw[hx];simp
 obtain⟨ha,hb⟩:=mem_inter.mp hi
 have only(y:V) (AW:y∈a.support) (AX:y∈b.support):y=x:=
  mem_singleton.mp (hx▸(show y∈a.support∩b.support from mem_inter.mpr ⟨AW,AX⟩))
 have AY:x∈nB a b:=by
  refine mem_filter.mpr ⟨hi,disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
  ·intro y hy h'
   rcases mem_insert.mp hy with rfl | gT
   ·exact Perm.mem_support.mp ha (only _ (Perm.apply_mem_support.mpr ha) h')
   ·obtain rfl:=mem_singleton.mp gT
    have qc:x∈a⁻¹.support:=by rwa[Perm.support_inv]
    exact Perm.mem_support.mp qc (only _ (inv_mem ha) h')
  ·intro y hy h'
   rcases mem_insert.mp hy with rfl | gT
   ·exact Perm.mem_support.mp hb (only _ h' (Perm.apply_mem_support.mpr hb))
   ·obtain rfl:=mem_singleton.mp gT
    have qc:x∈b⁻¹.support:=by rwa[Perm.support_inv]
    exact Perm.mem_support.mp qc (only _ h' (inv_mem hb))
 apply card_support_eq_three_iff.mp
 have ht:=card_le_card (jz a b)
 rw[jy]at ht
 have hp:=card_pos.mpr (show(nB a b).Nonempty from⟨x,AY⟩)
 have hc:=ki a b
 dsimp only at hc
 omega
end bQ
end
section
namespace bQ
open Finset Equiv
variable{V:Type*}{a b:Eu V}{x y:V}
lemma nC (dA:x≠y)(h:a x=y)(h':a y=x):a^3≠1:=by
 intro he
 have hh:=congrArg (fun c:Eu V=>c x) he
 change(a^3) x=x at hh
 rw[pow_succ,pow_two,Perm.mul_apply,Perm.mul_apply,h,h',h]at hh
 exact dA hh.symm
lemma jY{p:Eu V}{u v:V}(hp:p u=v):p⁻¹ v=u:=by
 rw[←hp]
 exact p.symm_apply_apply u
lemma c9{p:Eu V}{u v:V}(hx:p u=x)
  (ha:a u=v)(hy:p v=y):(p*a*p⁻¹) x=y:=by
 change p (a (p⁻¹ x))=y
 rw[jY hx,ha,hy]
lemma fJ{p q r:V}
  (hb:b p=x)(ha:a q=p)(sS:b q=r)(mv:a r=y):
  c8 a b x=y:=by
 change a (b (a⁻¹ (b⁻¹ x)))=y
 rw[jY hb,jY ha,sS,mv]
variable[De V]
lemma rn(u v s t:V):({u,v,s,t}:Fn V).card≤4:=by
 have bI:=card_insert_le u ({v,s,t}:Fn V)
 have bB:=card_insert_le v ({s,t}:Fn V)
 have eG:=card_insert_le s ({t}:Fn V)
 rw[card_singleton]at eG
 omega
lemma tR{p u:V}(vf:a p=x)(wm:a x=y)
  (xZ:a u=u)(AZ:x≠p)(xY:y≠p)(jd:x≠y)
  (A0:x≠u)(A1:y≠u):
  ∃(A:Fn V) (g:Eu V),A.card≤4∧
   ∀h:Eu V,(∀z∈A,h z=g z)→(c8 a (h*a*h⁻¹))^3≠1:=by
 refine⟨{p,x,y,u},swap p u,rn _ _ _ _,?_⟩
 intro h hh
 have hp:h p=u:=(hh p (by simp)).trans (swap_apply_left _ _)
 have hu:h u=p:=(hh u (by simp)).trans (swap_apply_right _ _)
 have hx:h x=x:=(hh x (by simp)).trans (swap_apply_of_ne_of_ne AZ A0)
 have hy:h y=y:=(hh y (by simp)).trans (swap_apply_of_ne_of_ne xY A1)
 have wq:=c9 hp vf hx
 have xp:=c9 hx wm hy
 have A2:=c9 hu xZ hu
 exact nC jd (fJ wq xZ wq wm) (fJ xp vf A2 vf)
lemma sw{u v p q:V}(xZ:a u=x)(wm:a x=u)
  (xV:a y=v)(vf:a p=p)(yR:a q=q)
  (zx:u≠x)(u3:u≠y)(x0:u≠v)(jd:x≠y)
  (A3:x≠v)(A4:y≠v)(A5:p≠u)(yS:p≠x)(zy:p≠y)
  (yT:q≠u)(yU:q≠x)(zz:q≠y)(A6:q≠p):
  ∃(A:Fn V) (g:Eu V),A.card≤4∧
   ∀h:Eu V,(∀z∈A,h z=g z)→(c8 a (h*a*h⁻¹))^3≠1:=by
 let g:Eu V:=swap q v*swap p u*swap u x*swap x y
 refine⟨{u,x,p,q},g,rn _ _ _ _,?_⟩
 intro h hh
 have hu:h u=x:=by
  rw[hh u (by simp)]
  simp only[g,Perm.mul_apply,swap_apply_of_ne_of_ne zx u3,swap_apply_left,
   swap_apply_of_ne_of_ne yS.symm zx.symm,swap_apply_of_ne_of_ne yU.symm A3]
 have hx:h x=y:=by
  rw[hh x (by simp)]
  simp only[g,Perm.mul_apply,swap_apply_left,swap_apply_of_ne_of_ne u3.symm jd.symm,
   swap_apply_of_ne_of_ne zy.symm u3.symm,swap_apply_of_ne_of_ne zz.symm A4]
 have hp:h p=u:=by
  rw[hh p (by simp)]
  simp only[g,Perm.mul_apply,swap_apply_of_ne_of_ne yS zy,swap_apply_of_ne_of_ne A5 yS,
   swap_apply_left,swap_apply_of_ne_of_ne yT.symm x0]
 have hq:h q=v:=by
  rw[hh q (by simp)]
  simp only[g,Perm.mul_apply,swap_apply_of_ne_of_ne yU zz,swap_apply_of_ne_of_ne yT yU,
   swap_apply_of_ne_of_ne A6 yT,swap_apply_left]
 have wq:=c9 hp vf hp
 have A7:=c9 hq yR hq
 have xp:=c9 hu xZ hx
 have A8:=c9 hx wm hu
 exact nC x0 (fJ wq wm xp xV) (fJ A7 xV A8 wm)
lemma cN[Ft V]{u x:V}(hu:u∉a.support)
  (hx:x∈a.support):u≠x:=by
 intro he
 exact hu (he.symm▸hx)
lemma mg[Ft V](a:Eu V)(hm:4<a.support.card)
  (hn:100*a.support.card≤51*Fi V):
  ∃(A:Fn V) (g:Eu V),A.card≤4∧
   ∀h:Eu V,(∀x∈A,h x=g x)→(c8 a (h*a*h⁻¹))^3≠1:=by
 have hc:1<(univ\a.support).card:=by
  rw[card_sdiff_of_subset (subset_univ _),card_univ]
  omega
 obtain⟨p,hp,q,hq,yV⟩:=one_lt_card.mp hc
 have iK:=(mem_sdiff.mp hp).2
 have gE:=(mem_sdiff.mp hq).2
 have vf:=Perm.notMem_support.mp iK
 have yR:=Perm.notMem_support.mp gE
 by_cases b0:∀z,a (a z)=z
 ·obtain⟨u,hu⟩:=card_pos.mp (show 0<a.support.card by omega)
  have hx:=Perm.apply_mem_support.mpr hu
  have sb:0<(a.support\{u,a u}).card:=by
   rw[card_sdiff]
   have ht:(({u,a u}:Fn V)∩a.support).card≤({u,a u}:Fn V).card:=
    card_le_card inter_subset_left
   have hz:=card_insert_le u ({a u}:Fn V)
   rw[card_singleton]at hz
   omega
  obtain⟨y,hy⟩:=card_pos.mp sb
  obtain⟨gT,hd⟩:=mem_sdiff.mp hy
  have u3:u≠y:=fun h=>hd (by simp[h])
  have jd:a u≠y:=fun h=>hd (by simp[h])
  have x0:u≠a y:=by
   intro h
   exact jd ((congrArg a h).trans (b0 y))
  exact sw (a:=a) (x:=a u) (v:=a y) rfl (b0 u) rfl vf yR
   (Perm.mem_support.mp hu).symm u3 x0 jd
   (fun h=>u3 (a.injective h)) (Perm.mem_support.mp gT).symm
   (cN iK hu) (cN iK hx) (cN iK gT)
   (cN gE hu) (cN gE hx) (cN gE gT) yV.symm
 ·push Not at b0
  obtain⟨z,hz⟩:=b0
  have wu:a z≠z:=fun e=>hz (by rw[e,e])
  have jd:a z≠a (a z):=fun e=>wu (a.injective e).symm
  have hx:=Perm.mem_support.mpr jd.symm
  exact tR (a:=a) (p:=z) (y:=a (a z)) rfl rfl vf wu hz jd (cN iK hx).symm
   (cN iK (Perm.apply_mem_support.mpr hx)).symm
end bQ
end
section
namespace bQ
open Finset Equiv af
variable{V:Type*}[Ft V][De V]
lemma eE(a h:Eu V)(x:V):
  x∈(h*a*h⁻¹).support↔h⁻¹ x∈a.support:=by
 rw[Perm.mem_support,Perm.mem_support,Perm.mul_apply,Perm.mul_apply]
 have he:h (a (h⁻¹ x))=x↔a (h⁻¹ x)=h⁻¹ x:=by
  constructor
  ·intro e
   exact h.injective (e.trans (h.apply_symm_apply x).symm)
  ·intro e
   rw[e]
   exact h.apply_symm_apply x
 exact not_congr he
lemma sx(a h:Eu V):
  (ed (h*a*h⁻¹) a.support).card=
    (a.support.filter (fun x=>h x∈a.support∧h (a x)∈a.support)).card:=by
 let U:=a.support.filter (fun x=>h x∈a.support∧h (a x)∈a.support)
 have he:ed (h*a*h⁻¹) a.support=U.image h:=by
  ext x
  obtain⟨z,rfl⟩:=h.surjective x
  rw[h.injective.mem_finset_image]
  have hh:h⁻¹ (h z)=z:=h.symm_apply_apply z
  unfold ed U
  rw[mem_filter,mem_filter,eE,Perm.mul_apply,Perm.mul_apply,hh]
 rw[he,card_image_of_injective _ h.injective]
lemma vU(a h:Eu V)(x z:V)
  (hx:x∈a.support)(hz:z∈a.support)(he:h⁻¹ x=z)
  (bI:∀y∈eI a x,h⁻¹ y∉a.support)
  (bB:∀y∈eI a z,h y∉a.support):x∈nB a (h*a*h⁻¹):=by
 refine mem_filter.mpr ⟨mem_inter.mpr ⟨hx,(eE a h x).mpr (he.symm▸hz)⟩,
  disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
 ·intro y hy gT
  exact bI y hy ((eE a h y).mp gT)
 ·intro y hy
  rcases mem_insert.mp hy with rfl | gT
  ·rw[Perm.mul_apply,Perm.mul_apply,he]
   exact bB (a z) (by simp[eI])
  ·obtain rfl:=mem_singleton.mp gT
   rw[mul_inv_rev,mul_inv_rev,inv_inv,Perm.mul_apply,Perm.mul_apply,he]
   exact bB (a⁻¹ z) (by simp[eI])
lemma nD{S:Fn (Eu V)}{W R:ℕ}{a h:Eu V}
  (hs:∀g∈S,g⁻¹∈S)(ha:a∈aw S W)(hh:h∈aw S R):
  c8 a (h*a*h⁻¹)∈aw S (12*(W+R))∧(c8 a (h*a*h⁻¹))^3∈aw S (12*(W+R)):=by
 have hb:=af.mul_mem (af.mul_mem hh ha) (af.inv_mem hs hh)
 have hc:c8 a (h*a*h⁻¹)∈aw S (4*(W+R)):=by
  have hw:=af.mul_mem (af.mul_mem (af.mul_mem ha hb)
   (af.inv_mem hs ha)) (af.inv_mem hs hb)
  exact aF (by omega:W+(R+W+R)+W+(R+W+R)≤4*(W+R)) hw
 refine⟨aF (by omega:4*(W+R)≤12*(W+R)) hc,?_⟩
 rw[pow_succ,pow_two]
 exact aF (by omega:4*(W+R)+4*(W+R)+4*(W+R)≤12*(W+R))
  (af.mul_mem (af.mul_mem hc hc) hc)
end bQ
end
section
namespace bQ
open Finset Equiv ck af aj
noncomputable section
open scoped Classical
variable{V:Type*}[Ft V][De V]
def cn(p:au V):Prop:=
 ∀k≤9,∀x y:aa V k,(99999/100000:ℝ)≤p.an x y*Fi (aa V k)∧
  p.an x y*Fi (aa V k)≤(100001/100000:ℝ)
def bJ(d:Bool)(h:Eu V):Eu V:=if d then h⁻¹ else h
def bG(d:Bool)(A:Fn V)(g:Eu V):=
 univ.filter fun h:Eu V=>∀x∈A,bJ d h x=g x
@[simp] lemma cO {d : Bool} {A : Fn V} {g h : Eu V} :
  h∈bG d A g↔∀x∈A,bJ d h x=g x:=by simp[bG]
def aG(p:au V)(U:Fn (Eu V)):=∑h∈U,p.w h
def dQ(p:au V)(U:Fn (Eu V))(Q:Eu V→Prop):=
 ∑h∈U,if Q h then p.w h else 0
variable{p:au V}{U:Fn (Eu V)}{Q:Eu V→Prop}{A:Fn V}{g:Eu V}{d:Bool}
lemma dx(p:au V)(U:Fn (Eu V)):0≤aG p U:=
 sum_nonneg fun h _=>p.aK h
lemma uK(p:au V)(U:Fn (Eu V))(Q:Eu V→Prop):0≤dQ p U Q:=by
 refine sum_nonneg fun h _=> ?_
 split
 ·exact p.aK h
 ·exact le_rfl
lemma ro(p:au V)(U:Fn (Eu V))(Q:Eu V→Prop):
  dQ p U Q≤aG p U:=by
 refine sum_le_sum fun h _=> ?_
 split
 ·exact le_rfl
 ·exact p.aK h
lemma pG(p:au V)(h:∀t∈U,Q t):dQ p U Q=aG p U:=by
 exact sum_congr rfl fun t ht=>by simp only[h t ht,↓reduceIte]
lemma jZ(A:Fn V)(g:Eu V):
  bG false A g=bG true (A.image g) g⁻¹:=by
 ext h
 simp only[cO,bJ,Bool.false_eq_true,↓reduceIte,mem_image]
 constructor
 ·rintro hh _ ⟨x,hx,rfl⟩
  have hg:g⁻¹ (g x)=x:=g.symm_apply_apply x
  rw[hg,←hh x hx]
  exact h.symm_apply_apply x
 ·intro hh x hx
  have he:=hh (g x) ⟨x,hx,rfl⟩
  rw[show g⁻¹ (g x)=x from g.symm_apply_apply x]at he
  exact(congrArg h he).symm.trans (h.apply_symm_apply _)
lemma gp(hp:cn p)(hk:A.card≤9)(d:Bool)(g:Eu V):
  (99999/100000:ℝ)≤aG p (bG d A g)*(Fi V).descFactorial A.card∧
  aG p (bG d A g)*(Fi V).descFactorial A.card≤(100001/100000:ℝ):=by
 let e:=(Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
 let x:aa V A.card:=e.toEmbedding.trans (Function.Embedding.subtype _)
 let y:=ab A.card g x
 have zA (h:Eu V):(∀t∈A,bJ d h t=g t)↔
   ab A.card (bJ d h) x=y:=by
  constructor
  ·intro hh
   exact Fu fun i=>hh _ (e i).property
  ·intro hh t ht
   obtain⟨i,hi⟩:=e.surjective ⟨t,ht⟩
   have he:bJ d h (e i).val=g (e i).val:=congrArg (fun z:aa V A.card=>z i) hh
   rwa[hi]at he
 rw[←a1]
 unfold aG bG
 rw[sum_filter]
 cases d
 ·have he:(∑h:Eu V,if∀t∈A,bJ false h t=g t then p.w h else 0)=
    p.an x y:=by
   unfold au.an
   simp only[zA]
   rfl
  rw[he]
  exact hp _ hk x y
 ·have he:(∑h:Eu V,if∀t∈A,bJ true h t=g t then p.w h else 0)=
    p.an y x:=by
   refine sum_congr rfl fun h _=> ?_
   have ht:ab A.card h⁻¹ x=y↔ab A.card h y=x:=by
    constructor
    ·intro hy
     rw[←hy,←aQ,mul_inv_cancel,bc]
    ·intro hy
     rw[←hy,←aQ,inv_mul_cancel,bc]
   simp only[zA]
   simp only[bJ,↓reduceIte,ht]
  rw[he]
  exact hp _ hk y x
end
end bQ
end
section
namespace bQ
open af Finset ck Equiv
noncomputable section
variable{V:Type*}[Ft V][De V]
def ft(p:au V)(U:Fn (Eu V))(f:Eu V→ℕ):ℝ:=
 ∑h∈U,p.w h*(f h:ℝ)
lemma pH(p:au V)(U:Fn (Eu V))(F:Eu V→Fn V)
  (M:Fn V)(dE:∀h,F h⊆M):
  ft p U (fun h=>(F h).card)=∑x∈M,dQ p U (fun h=>x∈F h):=by
 unfold ft dQ
 rw[sum_comm]
 refine sum_congr rfl fun h _=> ?_
 symm
 refine Eq.trans (b:=∑x∈M,if x∈F h then p.w h else 0) ?_ ?_
 ·refine sum_congr rfl fun x _=> ?_
  by_cases hx:x∈F h<;>simp[hx]
 rw[←sum_filter,sum_const,nsmul_eq_mul]
 have hf:M.filter (fun x=>x∈F h)=F h:=by
  ext x
  exact mem_filter.trans (and_iff_right_of_imp (fun hx=>dE h hx))
 rw[hf,mul_comm]
lemma rp(p:au V)(U:Fn (Eu V))(F:Eu V→Fn V)
  (M:Fn V)(k:ℕ)(r:ℝ)(hr:0≤r)
  (sb:∃E:Fn V,E.card≤k∧∀x∈M,x∉E→
    r*aG p U≤dQ p U (fun h=>x∈F h)):
  ((M.card:ℝ)-k)*r*aG p U≤ft p U (fun h=>(F h).card):=by
 obtain⟨E,hk,hE⟩:=sb
 have ew:(M.card:ℝ)-k≤(M\E).card:=by
  apply sub_le_iff_le_add.mpr
  have he:(M∩E).card≤k:=(card_le_card inter_subset_right).trans hk
  exact_mod_cast(show M.card≤(M\E).card+k by
   have:=card_sdiff_add_card_inter M E
   omega)
 rw[pH p U F univ (fun _=>subset_univ _)]
 calc
  _≤((M\E).card:ℝ)*r*aG p U:=
   AC (AC ew hr) (dx p U)
  _=∑_x∈M\E,r*aG p U:=by rw[sum_const,nsmul_eq_mul,mul_assoc]
  _≤∑x∈M\E,dQ p U (fun h=>x∈F h):=
   sum_le_sum fun x hx=>hE x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
  _≤_:=sum_le_sum_of_subset_of_nonneg (subset_univ _)
   (fun _ _ _=>uK _ _ _)
lemma pI(p:au V)(U:Fn (Eu V))(F:Eu V→Fn V)
  (M:Fn V)(dE:∀h,F h⊆M)(k:ℕ)(r:ℝ)(hr:0≤r)
  (sb:∃E:Fn V,E.card≤k∧∀x∈M,x∉E→
    dQ p U (fun h=>x∈F h)≤r*aG p U):
  ft p U (fun h=>(F h).card)≤((k:ℝ)+M.card*r)*aG p U:=by
 obtain⟨E,hk,hE⟩:=sb
 have pY:((M.filter fun x=>x∈E).card:ℝ)≤k:=by
  exact Nat.cast_le.mpr ((card_le_card (show M.filter (fun x=>x∈E)⊆E from
   fun _ hx=>(mem_filter.mp hx).2)).trans hk)
 rw[pH p U F M dE]
 calc
  _≤∑x∈M,((if x∈E then aG p U else 0)+r*aG p U):=by
   refine sum_le_sum fun x hx=> ?_
   split
   ·exact(ro _ _ _).trans (le_add_of_nonneg_right (mul_nonneg hr (dx p U)))
   ·rename_i he
    rw[zero_add]
    exact hE x hx he
  _≤_:=by
   rw[sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    add_mul,mul_assoc]
   exact add_le_add (AC pY (dx p U)) le_rfl
lemma kj(p:au V)(U:Fn (Eu V))(f:Eu V→ℕ)
  (r:ℝ)(hu:0<aG p U)(ha:ft p U f≤r*aG p U):
  ∃h∈U,p.w h≠0∧(f h:ℝ)≤r:=by
 have hw:∃h∈U,0<p.w h:=by
  by_contra! h
  exact hu.not_ge (sum_nonpos h)
 obtain⟨a,mv,cw⟩:=hw
 by_contra! h
 apply ha.not_gt
 unfold ft aG
 rw[mul_comm,sum_mul]
 refine sum_lt_sum (fun b hb=> ?_) ⟨a,mv,?_⟩
 ·by_cases hz:p.w b=0
  ·simp only[hz,zero_mul,le_refl]
  ·exact AE (h b hb hz).le (p.aK b)
 ·exact mul_lt_mul_of_pos_left (h a mv cw.ne') cw
end
end bQ
end
end ag
namespace ag
namespace bQ
open af aj ck Finset aB
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}
lemma mh(V:Type*)[Ft V][De V](k:ℕ):
  Fi (aa V k)≤(Fi V)^k:=by
 have hu:=Fintype.card_le_of_injective (fun x:aa V k=>(x:Fin k→V))
   (fun _ _ h=>Fu (congrFun h))
 rwa[Fintype.card_fun,Fintype.card_fin]at hu
lemma oE(n N:ℕ)(hn:100000000≤n)(hN:N≤n^9):
  2*(n*10)*(N*N+N*N)≤n^60:=by
 calc
  _=40*n*N*N:=by ring
  _≤n*n*n^9*n^9:=by
   have h:40≤n:=by omega
   gcongr
  _=n^20:=by ring
  _≤n^60:=Nat.pow_le_pow_right (by omega) (by decide)
lemma pJ(n K:ℕ)(hn:100000000≤n)(hK:K≤n^9):
  ((1/2:ℝ)^(n*10)/2)*K≤1/100000:=by
 have p7:100000*K≤2^(n*10):=by
  calc
   _≤n*n^9:=Nat.mul_le_mul (by omega) hK
   _=n^10:=by ring
   _≤(2^n)^10:=Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=n)).le _
   _=_:=(pow_mul 2 n 10).symm
 have xq:100000*(K:ℝ)≤2^(n*10):=by exact_mod_cast p7
 rw[one_div_pow]
 field_simp
 linarith only[xq,AP (α:=ℝ) K]
lemma pK(hs:∀g∈S,g⁻¹∈S)(h9:jv S)
  (hn:100000000≤Fi V):
  ∃p:au V,p.ax S ((Fi V)^60)∧
   ∀k≤9,∀x y:aa V k,
    (99999/100000:ℝ)≤p.an x y*Fi (aa V k)∧
    p.an x y*Fi (aa V k)≤(100001/100000:ℝ):=by
 let n:=Fi V
 have yW:9≤Fi V:=by omega
 let N:=Fi (aa V 9)
 let:Nonempty (aa V 9):=
  Function.Embedding.nonempty_of_card_le (by rw[Fintype.card_fin];omega)
 obtain⟨q,hq,gE⟩:=tP N (mf hs yW h9 le_rfl)
 obtain⟨p,hp,iK⟩:=qQ hs q hq gE N le_rfl
 have hm (x y:aa V 9):1/(2*(N:ℝ))≤p.an x y:=by
  refine le_of_eq_of_le ?_ (iK x y)
  have dS:0<(Fi (aa V 9):ℝ):=Nat.cast_pos.mpr Fintype.card_pos
  unfold N
  field_simp
 obtain⟨u,hu,lJ,_⟩:=au.fD hs (sv p yW hm)
  (by norm_num) (hp.bs hp) (n*10) (by unfold n;omega)
 refine⟨u,fun g hg=>aF (oE n N hn (mh V 9)) (lJ g hg),
  fun k hk x y=> ?_⟩
 let K:=Fi (aa V k)
 have pY:K≤n^9:=
  (mh V k).trans (Nat.pow_le_pow_right (by omega) hk)
 have vg:0<(K:ℝ):=Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
 have kG:=(hu.fi hk yW).wV x {y}
 simp only[mem_singleton,card_singleton,Nat.cast_one]at kG
 change |u.an x y-1/(K:ℝ)| ≤_ at kG
 have hb:=(AC kG vg.le).trans (pJ n K hn pY)
 have k3 (r:ℝ): |r| *(K:ℝ)= |r*K| :=by rw[abs_mul,abs_of_pos vg]
 rw[k3,sub_mul]at hb
 have hK:(1/(K:ℝ))*K=1:=by field_simp
 rw[hK]at hb
 have hh:=abs_le.mp hb
 change(99999/100000:ℝ)≤u.an x y*(K:ℝ)∧
   u.an x y*(K:ℝ)≤(100001/100000:ℝ)
 constructor<;>linarith only[hh.1,hh.2]
end bQ
end ag
namespace ag
section
namespace bQ
open Finset Equiv ck
noncomputable section
open scoped Classical
variable{V:Type*}[Ft V][De V]{p:au V}{A:Fn V}{g:Eu V}{x y:V}{d:Bool}
lemma pL(hp:cn p)(hk:A.card≤9)(d:Bool)(g:Eu V):
  0<aG p (bG d A g):=by
 by_contra! h
 have hu:=mul_nonpos_of_nonpos_of_nonneg h
  (AP (α:=ℝ) ((Fi V).descFactorial A.card))
 linarith only[hu,(gp hp hk d g).1]
lemma kk(hp:cn p)(hn:100000000≤Fi V)
  (hk:A.card<9)(hx:x∉A)(d:Bool)(g t:Eu V):
  (999/1000:ℝ)/Fi V*aG p (bG d A g)≤aG p (bG d (insert x A) t)∧
  aG p (bG d (insert x A) t)≤(101/100:ℝ)/Fi V*aG p (bG d A g):=by
 let n:=Fi V
 let B:=aG p (bG d A g)
 let C:=aG p (bG d (insert x A) t)
 let r:ℝ:=n.descFactorial A.card
 have hr:0<r:=Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by unfold n;omega))
 have hN:100000000≤(n:ℝ):=by exact_mod_cast hn
 have dS:0<(n:ℝ):=by linarith only[hN]
 have A9:(A.card:ℝ)≤9:=by exact_mod_cast hk.le
 have kq:A.card≤Fi V:=by omega
 obtain⟨bI,bB⟩:=gp hp hk.le d g
 have h:=gp hp (A:=insert x A) (by rw[card_insert_of_notMem hx];omega) d t
 rw[card_insert_of_notMem hx,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub kq]at h
 change(99999/100000:ℝ)≤B*r at bI
 change B*r≤(100001/100000:ℝ)at bB
 change(99999/100000:ℝ)≤C*((n-A.card)*r)∧C*((n-A.card)*r)≤(100001/100000:ℝ)at h
 have iK:0≤C*r:=mul_nonneg (dx _ _) hr.le
 have hl:=mul_nonneg iK (AP (α:=ℝ) A.card)
 have hu:=AE (show(A.card:ℝ)≤(n:ℝ)/1000 by linarith only[A9,hN]) iK
 change(999/1000:ℝ)/n*B≤C∧C≤(101/100:ℝ)/n*B
 constructor
 ·rw[div_mul_eq_mul_div]
  apply(div_le_iff₀ dS).mpr
  apply(mul_le_mul_iff_left₀ hr).mp
  linarith only[hl,h.1,bB]
 ·rw[div_mul_eq_mul_div]
  apply(le_div_iff₀ dS).mpr
  apply(mul_le_mul_iff_left₀ hr).mp
  linarith only[hu,h.2,bI]
lemma rr(hx:x∉A)(hy:y∉A.image g)(d:Bool):
  ∃t:Eu V,t x=y∧(∀z∈A,t z=g z)∧
   (bG d A g).filter (fun h=>bJ d h x=y)=bG d (insert x A) t:=by
 let t:=swap (g x) y*g
 have ht:t x=y:=by simp[t]
 have he (z:V) (hz:z∈A):t z=g z:=by
  have hn:g z≠y:=fun h=>hy (mem_image.mpr ⟨z,hz,h⟩)
  exact swap_apply_of_ne_of_ne (g.injective.ne (by rintro rfl;contradiction)) hn
 refine⟨t,ht,he,?_⟩
 ext h
 simp only[mem_filter,cO,forall_mem_insert]
 exact⟨fun⟨bI,bB⟩=>⟨bB.trans ht.symm,fun z hz=>(bI z hz).trans (he z hz).symm⟩,
  fun⟨bI,bB⟩=>⟨fun z hz=>(bB z hz).trans (he z hz),bI.trans ht⟩⟩
lemma nE(p:au V)(U:Fn (Eu V))(Q:Eu V→Prop)
  (F:Fn V)(d:Bool)(x:V):
  (∑y∈F,dQ p (U.filter (fun h=>bJ d h x=y)) Q)=
    dQ p U (fun h=>bJ d h x∈F∧Q h):=by
 unfold dQ
 simp only[sum_filter]
 rw[sum_comm]
 refine sum_congr rfl fun h _=> ?_
 by_cases he:bJ d h x∈F<;>simp[he]
lemma kl(hp:cn p)(hn:100000000≤Fi V)
  (hk:A.card<9)(hx:x∉A)(d:Bool)(g:Eu V)
  (F:Fn V)(Q:Eu V→Prop)
  (hq:∀h∈bG d A g,Q h→bJ d h x∈F):
  dQ p (bG d A g) Q≤
   ((F.card:ℝ)*((101/100:ℝ)/Fi V))*aG p (bG d A g):=by
 have he:dQ p (bG d A g) Q=
   dQ p (bG d A g) (fun h=>bJ d h x∈F∧Q h):=by
  refine sum_congr rfl fun h hh=> ?_
  by_cases gE:Q h
  ·simp[gE,hq h hh gE]
  ·simp[gE]
 rw[he,←nE,mul_assoc,←nsmul_eq_mul,←sum_const]
 refine sum_le_sum fun y _=>(ro _ _ _).trans ?_
 by_cases hy:y∈A.image g
 ·obtain⟨z,hz,rfl⟩:=mem_image.mp hy
  have tS:(bG d A g).filter (fun h=>bJ d h x=g z)=∅:=by
   apply eq_empty_iff_forall_notMem.mpr
   intro h hh
   obtain⟨hm,jI⟩:=mem_filter.mp hh
   have wu:=(bJ d h).injective (jI.trans ((cO.mp hm) z hz).symm)
   exact hx (wu.symm▸hz)
  rw[tS]
  simpa only[aG,sum_empty]using mul_nonneg
   (show(0:ℝ)≤(101/100:ℝ)/Fi V by positivity) (dx p (bG d A g))
 ·obtain⟨t,_,_,ht⟩:=rr hx hy d
  rw[ht]
  exact(kk hp hn hk hx d g t).2
lemma tT (hp:cn p)(hn:100000000≤Fi V)
  (hk:A.card<9)(hx:x∉A)(d:Bool)(g:Eu V)
  (F:Fn V)(Q:Eu V→Prop)
  {q r:ℝ}(hq:q≤((F\A.image g).card:ℝ)*((999/1000:ℝ)/Fi V))
  (hr:0≤r)
  (bg:∀y∈F,y∉A.image g→∀t:Eu V,t x=y→(∀z∈A,t z=g z)→
    r*aG p (bG d (insert x A) t)≤dQ p (bG d (insert x A) t) Q):
  q*r*aG p (bG d A g)≤dQ p (bG d A g) Q:=by
 let B:=F\A.image g
 let l:=(999/1000:ℝ)/Fi V
 have he:dQ p (bG d A g) (fun h=>bJ d h x∈B∧Q h)≤dQ p (bG d A g) Q:=by
  refine sum_le_sum fun h _=> ?_
  by_cases gE:Q h
  ·by_cases ht:bJ d h x∈B<;>simp[ht,gE,p.aK h]
  ·simp[gE]
 refine le_trans ?_ he
 rw[←nE]
 let m:=aG p (bG d A g)
 have kq:=AC (AC hq hr)
  (dx p (bG d A g))
 refine kq.trans ?_
 rw[show B.card*l*r*m=B.card*(r*(l*m)) by ring,←nsmul_eq_mul,←sum_const]
 refine sum_le_sum fun y hy=> ?_
 obtain⟨xr,vh⟩:=mem_sdiff.mp hy
 obtain⟨t,ht,ka,jI⟩:=rr hx vh d
 rw[jI]
 exact(AE (kk hp hn hk hx d g t).1 hr).trans
  (bg y xr vh t ht ka)
end
end bQ
end
section
namespace bQ
open Finset Equiv ck
noncomputable section
open scoped Classical
variable{V:Type*}[Ft V][De V]{p:au V}{q r:ℝ}
omit [Ft V]in
lemma mi(F A:Fn V)(g:Eu V):
  F.card≤(F\A.image g).card+A.card:=by
 have h:=card_sdiff_add_card_inter F (A.image g)
 have hu:=card_le_card (show F∩A.image g⊆A.image g from inter_subset_right)
 rw[card_image_of_injective _ g.injective]at hu
 omega
lemma pM(hp:cn p)(hn:100000000≤Fi V)
  (d:Bool)(Q:Eu V→Prop)(F:Fn V)
  (fO:0≤q)(hq:q≤((F.card:ℝ)-9)*((999/1000:ℝ)/Fi V))
  (hr:0≤r)(A D:Fn V)(g:Eu V)
  (hk:A.card+D.card≤9)(hd:Disjoint D A)
  (bg:∀t:Eu V,(∀z∈A,t z=g z)→(∀z∈D,t z∈F)→
    r*aG p (bG d (A∪D) t)≤dQ p (bG d (A∪D) t) Q):
  q^D.card*r*aG p (bG d A g)≤dQ p (bG d A g) Q:=by
 induction D using Finset.induction_on generalizing A g with
 | empty=>
  simpa using bg g (fun _ _=>rfl) (by simp)
 | @insert x D hx ih=>
  have tG:x∉A:=fun he=>disjoint_left.mp hd (mem_insert_self _ _) he
  rw[card_insert_of_notMem hx]at hk⊢
  rw[pow_succ',mul_assoc q]
  have uY:=mi F A g
  have gE:q≤((F\A.image g).card:ℝ)*((999/1000:ℝ)/Fi V):=by
   refine hq.trans (AC ?_ (by positivity))
   have hu:(F.card:ℝ)≤(F\A.image g).card+9:=by
    exact_mod_cast(show F.card≤(F\A.image g).card+9 by omega)
   linarith only[hu]
  apply tT hp hn (by omega) tG d g F Q gE (by positivity)
  intro y hy _ t ht he
  have gQ:Disjoint D (insert x A):=by
   refine disjoint_left.mpr fun z hz tS=> ?_
   rcases mem_insert.mp tS with rfl | hh
   ·contradiction
   ·exact disjoint_left.mp hd (mem_insert_of_mem hz) hh
  apply ih (insert x A) t (by rw[card_insert_of_notMem tG];omega) gQ
  intro u hu hv
  rw[show insert x A∪D=A∪insert x D by ext;simp]
  apply bg u (fun z hz=>(hu z (mem_insert_of_mem hz)).trans (he z hz))
  intro z hz
  rcases mem_insert.mp hz with rfl | hh
  ·rwa[hu _ (mem_insert_self _ _),ht]
  ·exact hv z hh
lemma iE(hp:cn p)(hn:100000000≤Fi V)
  (d:Bool)(Q:Eu V→Prop)(F:Fn V)
  (fO:0≤q)(km:q≤1)(hq:q≤((F.card:ℝ)-9)*((999/1000:ℝ)/Fi V))
  (hr:0≤r)(A D:Fn V)(g:Eu V)
  (hk:A.card≤7)(hD:D.card≤2)(hd:Disjoint D A)
  (bg:∀t:Eu V,(∀z∈A,t z=g z)→(∀z∈D,t z∈F)→
    r*aG p (bG d (A∪D) t)≤dQ p (bG d (A∪D) t) Q):
  q^2*r*aG p (bG d A g)≤dQ p (bG d A g) Q:=by
 refine le_trans ?_ (pM hp hn d Q F fO hq hr A D g (by omega) hd bg)
 exact AC
  (AC (pow_le_pow_of_le_one fO km hD) hr) (dx _ _)
end
end bQ
end
section
namespace bQ
open Finset Equiv ck
noncomputable section
variable{V:Type*}[Ft V][De V]{p:au V}{A:Fn V}{q:ℝ}
omit [Ft V]in
lemma gK(x y:V):({x,y}:Fn V).card≤2:=
 (card_insert_le x {y}).trans (by simp)
lemma sy(hp:cn p)(hn:100000000≤Fi V)
  (hk:A.card≤4)(g a:Eu V):
  ft p (bG true A g) (fun h=>(a.support∩(h*a*h⁻¹).support).card)≤
   (4+(a.support.card:ℝ)*((a.support.card:ℝ)*((101/100:ℝ)/Fi V)))*
   aG p (bG true A g):=by
 have he:=pI p (bG true A g) (fun h=>a.support∩(h*a*h⁻¹).support)
  a.support (fun _=>inter_subset_left) 4
  ((a.support.card:ℝ)*((101/100:ℝ)/Fi V)) (by positivity)
 push_cast at he
 apply he
 refine⟨A,hk,?_⟩
 intro x _ hx
 exact kl hp hn (by omega) hx true g a.support _
  (fun h _ jI=>(eE a h x).mp (mem_inter.mp jI).2)
lemma pN(hp:cn p)(hn:100000000≤Fi V)
  (hk:A.card≤4)(d:Bool)(g a:Eu V)(F:Eu V→Fn V)
  (fO:0≤q)(km:q≤1)
  (hq:q≤((a.support.card:ℝ)-20)*((999/1000:ℝ)/Fi V))
  (hF:∀h x,x∈a.support→bJ d h x∈a.support→
    bJ d h (a x)∈a.support→x∈F h):
  ((a.support.card:ℝ)-8)*q^2*aG p (bG d A g) ≤
    ft p (bG d A g) (fun h=>(F h).card):=by
 have he:=rp p (bG d A g) F a.support 8 (q^2) (by positivity)
 push_cast at he
 apply he
 refine⟨A∪A.image ⇑(a⁻¹),(card_union_le _ _).trans ?_,?_⟩
 ·rw[card_image_of_injective _ (a⁻¹).injective]
  omega
 intro x hx jI
 have hd:Disjoint ({x,a x}:Fn V) A:=by
  refine disjoint_left.mpr fun z hz tS=>jI ?_
  rcases mem_insert.mp hz with rfl | eZ
  ·exact mem_union_left _ tS
  ·rw[mem_singleton.mp eZ]at tS
   exact mem_union_right _ (mem_image.mpr ⟨_,tS,a.symm_apply_apply x⟩)
 have gE:q≤((a.support.card:ℝ)-9)*((999/1000:ℝ)/Fi V):=
  hq.trans (AC (by linarith) (by positivity))
 rw[←mul_one (q^2)]
 refine iE hp hn d _ _ fO km gE zero_le_one A _ g
  (by omega) (gK _ _) hd ?_
 intro t _ ht
 rw[one_mul]
 apply le_of_eq
 refine(pG p ?_).symm
 intro h hh
 have ov (z:V) (hz:z∈({x,a x}:Fn V)):bJ d h z∈a.support:=by
  rw[cO.mp hh z (mem_union_right _ hz)]
  exact ht z hz
 exact hF h x hx (ov _ (by simp)) (ov _ (by simp))
lemma tU(hp:cn p)(hn:100000000≤Fi V)
  (hk:A.card≤4)(g a:Eu V)(fO:0≤q)(km:q≤1)
  (hq:q≤((a.support.card:ℝ)-20)*((999/1000:ℝ)/Fi V)):
  let U:=bG false A g
  let B:=((a.support.card:ℝ)-8)*q^2*aG p U
  B≤ft p U (fun h=>(ed a (h*a*h⁻¹).support).card)∧
  B≤ft p U (fun h=>(ed (h*a*h⁻¹) a.support).card):=by
 dsimp only
 constructor
 ·rw[jZ]
  have hh:(A.image g).card≤4:=card_image_le.trans hk
  exact pN hp hn hh true g⁻¹ a (fun h=>ed a (h*a*h⁻¹).support) fO km hq
   (fun h x hx bI bB=>mem_filter.mpr ⟨hx,(eE a h x).mpr bI,
     (eE a h (a x)).mpr bB⟩)
 ·simp only[sx]
  exact pN hp hn hk false g a
   (fun h=>a.support.filter fun x=>h x∈a.support∧h (a x)∈a.support)
   fO km hq (fun _ _ hx bI bB=>mem_filter.mpr ⟨hx,bI,bB⟩)
end
end bQ
end
section
namespace bQ
open Finset Equiv ck
noncomputable section
variable{V:Type*}[Ft V][De V]{p:au V}{A B:Fn V}{a t:Eu V}{x z:V}{q f:ℝ}
def mj(a:Eu V)(A:Fn V):=A∪A.image a∪A.image ⇑(a⁻¹)
omit [Ft V]in
lemma kn(a:Eu V)(ha:A.card≤4):(mj a A).card≤12:=by
 unfold mj
 refine(card_union_le _ _).trans ?_
 have hh:=card_union_le A (A.image a)
 rw[card_image_of_injective _ a.injective]at hh
 rw[card_image_of_injective _ (a⁻¹).injective]
 omega
omit [Ft V]in
lemma xt(h:x∉mj a A):x∉A∧Disjoint (eI a x) A:=by
 refine⟨fun hx=>h (mem_union_left _ (mem_union_left _ hx)),?_⟩
 refine disjoint_left.mpr fun y hy gT=>h ?_
 rcases mem_insert.mp hy with rfl | hy
 ·exact mem_union_right _ (mem_image.mpr ⟨_,gT,a.symm_apply_apply x⟩)
 ·rw[mem_singleton.mp hy]at gT
  exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,gT,a.apply_symm_apply x⟩))
lemma iF(hx:x∈a.support):
  x∉eI a x∧eI a x⊆a.support:=by
 have h:=Perm.mem_support.mp hx
 constructor
 ·intro tG
  rcases mem_insert.mp tG with he | he
  ·exact h he.symm
  ·exact h ((congrArg a (mem_singleton.mp he)).trans (a.apply_symm_apply _))
 ·intro z hz
  rcases mem_insert.mp hz with rfl | hz
  ·exact Perm.apply_mem_support.mpr hx
  ·rw[mem_singleton.mp hz,←Perm.apply_mem_support (f:=a),
    show a (a⁻¹ x)=x from a.apply_symm_apply x]
   exact hx
lemma nF(B:Fn V)(t:Eu V):
  bG true B t=bG false (B.image t) t⁻¹:=by
 rw[jZ,inv_inv]
 have hh:(B.image t).image ⇑(t⁻¹)=B:=by
  rw[image_image]
  rw[show(⇑(t⁻¹)∘⇑t)=id from funext t.symm_apply_apply,image_id]
 rw[hh]
lemma m8(hp:cn p)(hn:100000000≤Fi V)
  (hx:x∈a.support)(hz:z∈a.support)
  (nG:0≤f)(nH:f≤1)
  (hf:f≤(((univ\a.support).card:ℝ)-9)*((999/1000:ℝ)/Fi V))
  (hk:B.card≤7)(Ba:x∈B)(ht:t x=z)
  (hb:eI a x⊆B)(b4:∀y∈eI a x,t y∉a.support)
  (hd:Disjoint (eI a z) (B.image t)):
  f^2*aG p (bG true B t)≤
   dQ p (bG true B t) (fun h=>x∈nB a (h*a*h⁻¹)):=by
 rw[nF,←mul_one (f^2)]
 refine iE hp hn false _ _ nG nH hf zero_le_one _ (eI a z) _
  (card_image_le.trans hk) (gK _ _) hd ?_
 intro u hu he
 rw[one_mul]
 apply le_of_eq
 refine(pG p ?_).symm
 intro h hh
 have ov:h∈bG true B t:=by
  rw[nF]
  refine cO.mpr fun y hy=> ?_
  exact(cO.mp hh y (mem_union_left _ hy)).trans (hu y hy)
 refine vU a h x z hx hz ((cO.mp ov x Ba).trans ht) ?_ ?_
 ·intro y hy
  change bJ true h y∉a.support
  rw[cO.mp ov y (hb hy)]
  exact b4 y hy
 ·intro y hy
  change bJ false h y∉a.support
  rw[cO.mp hh y (mem_union_right _ hy)]
  exact(mem_sdiff.mp (he y hy)).2
lemma kM(hp:cn p)(hn:100000000≤Fi V)
  (hx:x∈a.support)(hz:z∈a.support)
  (nG:0≤f)(nH:f≤1)
  (hf:f≤(((univ\a.support).card:ℝ)-9)*((999/1000:ℝ)/Fi V))
  (hk:A.card≤4)(ht:t x=z)
  (hd:Disjoint (eI a x) A)(gQ:Disjoint (eI a z) (A.image t)):
  f^2*f^2*aG p (bG true (insert x A) t)≤
   dQ p (bG true (insert x A) t) (fun h=>x∈nB a (h*a*h⁻¹)):=by
 have ha:(insert x A).card≤5:=(card_insert_le x A).trans (by omega)
 have he:Disjoint (eI a x) (insert x A):=by
  refine disjoint_left.mpr fun y hy gT=> ?_
  rcases mem_insert.mp gT with rfl | h
  ·exact(iF hx).1 hy
  ·exact disjoint_left.mp hd hy h
 refine iE hp hn true _ _ nG nH hf (sq_nonneg f) _ (eI a x) _
  (by omega) (gK _ _) he ?_
 intro u hu b4
 have qs:u x=z:=(hu x (mem_insert_self _ _)).trans ht
 have cp:(insert x A∪eI a x).card≤7:=
  (card_union_le _ _).trans (Nat.add_le_add ha (gK _ _))
 refine m8 hp hn hx hz nG nH hf cp (mem_union_left _ (mem_insert_self _ _))
  qs (fun _ hy=>mem_union_right _ hy)
  (fun y hy=>(mem_sdiff.mp (b4 y hy)).2) ?_
 refine disjoint_left.mpr fun y hy gT=> ?_
 obtain⟨w,hw,rfl⟩:=mem_image.mp gT
 rcases mem_union.mp hw with hw | hw
 ·rcases mem_insert.mp hw with rfl | hw
  ·exact(iF hz).1 (qs▸hy)
  ·exact disjoint_left.mp gQ hy (mem_image.mpr ⟨w,hw,(hu w (mem_insert_of_mem hw)).symm⟩)
 ·exact(mem_sdiff.mp (b4 w hw)).2 ((iF hz).2 hy)
end
end bQ
end
section
namespace bQ
open Finset Equiv ck
variable{V:Type*}[Ft V][De V]{p:au V}{A:Fn V}{q f:ℝ}
lemma oF(hp:cn p)(hn:100000000≤Fi V)
  (hk:A.card≤4)(g a:Eu V)(fO:0≤q)
  (hq:q≤((a.support.card:ℝ)-20)*((999/1000:ℝ)/Fi V))
  (nG:0≤f)(nH:f≤1)
  (hf:f≤((Fi V:ℝ)-a.support.card-10)*((999/1000:ℝ)/Fi V)):
  ((a.support.card:ℝ)-12)*(q*(f^2*f^2))*aG p (bG true A g) ≤
    ft p (bG true A g) (fun h=>(nB a (h*a*h⁻¹)).card):=by
 have ra:f≤(((univ\a.support).card:ℝ)-9)*((999/1000:ℝ)/Fi V):=by
  rw[card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub (card_le_univ _)]
  exact hf.trans (AC (by linarith) (by positivity))
 have he:=rp p (bG true A g) (fun h=>nB a (h*a*h⁻¹))
  a.support 12 (q*(f^2*f^2)) (by positivity)
 push_cast at he
 apply he
 refine⟨mj a A,kn a hk,?_⟩
 intro x hx sb
 obtain⟨Bb,hd⟩:=xt sb
 let E:=mj a (A.image g)
 let F:=a.support\E
 have hE:E.card≤12:=kn a (card_image_le.trans hk)
 have h1:a.support.card≤F.card+E.card:=by
  have h:=card_sdiff_add_card_inter a.support E
  have hu:=card_le_card (show a.support∩E⊆E from inter_subset_right)
  unfold F
  omega
 have h2:=mi F A g
 have uY:q≤((F\A.image g).card:ℝ)*((999/1000:ℝ)/Fi V):=by
  have hc:(a.support.card:ℝ)≤(F\A.image g).card+20:=by
   exact_mod_cast(show a.support.card≤(F\A.image g).card+20 by omega)
  exact hq.trans (AC (by linarith only[hc]) (by positivity))
 refine tT hp hn (by omega) Bb true g F _ uY (by positivity) ?_
 intro z hz _ t ht jI
 obtain⟨tS,Bc⟩:=mem_sdiff.mp hz
 refine kM hp hn hx tS nG nH ra hk ht hd ?_
 rw[show A.image t=A.image g from image_congr jI]
 exact(xt Bc).2
end bQ
end
section
namespace bQ
lemma xu (n m : ℕ) (hn : 10^16 ≤ n) (hm : 1000000 < m) (hc : 100*m ≤ 51*n) :
  let δ:=(m:ℝ)/n
  let q:=(99/100:ℝ)*δ
  let f:ℝ:=48/100
  (0≤q∧q≤1)∧
  q≤((m:ℝ)-20)*((999/1000:ℝ)/n)∧
  f≤((n:ℝ)-m-10)*((999/1000:ℝ)/n)∧
  3*(4+(m:ℝ)*((m:ℝ)*((101/100:ℝ)/n)))-2*((m:ℝ)-8)*q^2 -
   3*((m:ℝ)-12)*(q*(f^2*f^2))≤(98/100:ℝ)*m:=by
 intro δ q f
 have dS:(10:ℝ)^16≤n:=by exact_mod_cast hn
 have pZ:(1000000:ℝ)< m:=by exact_mod_cast hm
 have vP:100*(m:ℝ)≤51*n:=by exact_mod_cast hc
 have hp:0<(n:ℝ):=by linarith only[dS]
 have hd:δ≤51/100:=by
  apply(div_le_iff₀ hp).mpr
  linarith only[vP]
 have hq:0≤q:=by unfold q δ;positivity
 have gE:q≤1:=by unfold q;linarith only[hd]
 refine⟨⟨hq,gE⟩,?_,?_,?_⟩
 ·unfold q δ
  rw[←mul_div_assoc,←mul_div_assoc]
  exact(div_le_div_iff_of_pos_right hp).mpr (by linarith only[pZ])
 ·unfold f
  rw[←mul_div_assoc]
  apply(le_div_iff₀ hp).mpr
  linarith only[dS,vP]
 ·have yX:3*(101/100)*δ-2*q^2-3*q*(f^2*f^2)≤97/100:=by
   have ht:=sq_nonneg (q-1/2)
   unfold q at ht⊢
   unfold f
   linarith only[hd,ht]
  have vn:12+16*q^2+36*q*(f^2*f^2)≤64:=by
   have Bd:=AE gE hq
   unfold f
   linarith only[gE,Bd]
  have he:(m:ℝ)*((101/100:ℝ)/n)=(101/100)*δ:=by unfold δ;ring
  rw[he]
  calc
   _=(m:ℝ)*(3*(101/100)*δ-2*q^2-3*q*(f^2*f^2))+
          (12+16*q^2+36*q*(f^2*f^2)):=by ring
   _≤(m:ℝ)*(97/100)+64:=add_le_add
    (AE yX (AP m)) vn
   _≤_:=by linarith only[pZ]
lemma yY(n m:ℕ)(hn:10^16≤n)(hm:m≤1000000):
  (m:ℝ)*((m:ℝ)*((101/100:ℝ)/n))<1:=by
 have dS:(10:ℝ)^16≤n:=by exact_mod_cast hn
 have pZ:(m:ℝ)≤1000000:=by exact_mod_cast hm
 have hp:0<(n:ℝ):=by linarith only[dS]
 rw[←mul_div_assoc,←mul_div_assoc]
 apply(div_lt_iff₀ hp).mpr
 linarith only[dS,pow_le_pow_left₀ (AP m) pZ 2]
end bQ
end
section
namespace bQ
open Finset Equiv ck
variable{V:Type*}[Ft V][De V]{p:au V}{A:Fn V}
lemma ml(p:au V)(U:Fn (Eu V))(a:Eu V):
  ft p U (fun h=>((c8 a (h*a*h⁻¹))^3).support.card)+
   ft p U (fun h=>(ed a (h*a*h⁻¹).support).card)+
   ft p U (fun h=>(ed (h*a*h⁻¹) a.support).card)+
   3*ft p U (fun h=>(nB a (h*a*h⁻¹)).card)≤
   3*ft p U (fun h=>(a.support∩(h*a*h⁻¹).support).card):=by
 unfold ft
 rw[mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
 refine sum_le_sum fun h _=> ?_
 have he:=Nat.cast_le (α:=ℝ) |>.mpr (iA a (h*a*h⁻¹))
 push_cast at he
 linarith only[AE he (p.aK h)]
lemma sA(hp:cn p)(hn:10^16≤Fi V)
  (hk:A.card≤4)(g a:Eu V)
  (hm:1000000<a.support.card)(hc:100*a.support.card≤51*Fi V):
  ft p (bG false A g) (fun h=>((c8 a (h*a*h⁻¹))^3).support.card)≤
   (98/100:ℝ)*a.support.card*aG p (bG false A g):=by
 have dS:100000000≤Fi V:=by omega
 obtain⟨⟨fO,km⟩,hq,hf,eu⟩:=xu _ _ hn hm hc
 have pY:(A.image g).card≤4:=card_image_le.trans hk
 have hI:=sy hp dS pY g⁻¹ a
 obtain⟨bI,bB⟩:=tU hp dS hk g a fO km hq
 have eG:=oF hp dS pY g⁻¹ a fO hq
  (by norm_num:(0:ℝ)≤48/100) (by norm_num) hf
 rw[←jZ]at hI eG
 have tx:=AC eu (dx p (bG false A g))
 linarith only[ml p (bG false A g) a,hI,bI,bB,eG,tx]
end bQ
end
section
namespace bQ
open Finset Equiv ck af aB
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}
lemma qR(p:au V)(hp:cn p)(hn:10^16≤Fi V)
  (M:Fn V)(hm:M.card≤1000000)(x:V):
  ∃h:Eu V,p.w h≠0∧h x=x∧∀y∈M,h y∈M→y=x:=by
 let U:=bG false {x} (1:Eu V)
 let F (h:Eu V):=M.filter fun y=>y≠x∧h y∈M
 let r:=(M.card:ℝ)*((101/100:ℝ)/Fi V)
 have hu:0<aG p U:=pL hp (by simp:({x}:Finset V).card≤9) false 1
 have hb:ft p U (fun h=>(F h).card)≤((M.card:ℝ)*r)*aG p U:=by
  have he (y:V) (_:y∈M) (_:y∉(∅:Fn V)):
    dQ p U (fun h=>y∈F h)≤r*aG p U:=by
   by_cases hy:y=x
   ·have hz:dQ p U (fun h=>y∈F h)=0:=by simp[dQ,F,hy]
    rw[hz]
    exact mul_nonneg (by unfold r;positivity) hu.le
   apply kl hp (by omega) (by simp:({x}:Finset V).card<9)
    (by simpa using hy:y∉({x}:Finset V)) false 1 M
   exact fun _ _ hh=>(mem_filter.mp hh).2.2
  simpa only[Nat.cast_zero,zero_add]using pI p U F M
   (fun h=>filter_subset _ M) 0 r (by unfold r;positivity) ⟨∅,le_rfl,he⟩
 obtain⟨h,hh,iK,hc⟩:=kj p U _ _ hu hb
 have hz:(F h).card=0:=by
  have ht:(F h).card<1:=by exact_mod_cast hc.trans_lt (yY _ _ hn hm)
  omega
 refine⟨h,iK,cO.mp hh x (mem_singleton_self _),?_⟩
 intro y hy gT
 by_contra dA
 exact(card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,dA,gT⟩⟩:0<(F h).card).ne' hz
lemma qS(hs:∀g∈S,g⁻¹∈S)(h9:jv S)(hn:10^16≤Fi V)
  (W:ℕ)(a:Eu V)(ha:a∈aw S W)(dA:a≠1)(hm:a.support.card≤1000000):
  ∃b∈aw S (12*(W+(Fi V)^60)),b.IsThreeCycle:=by
 obtain⟨x,hx⟩:=card_pos.mp (lt_trans Nat.zero_lt_one (Perm.one_lt_card_support_of_ne_one dA))
 obtain⟨p,lJ,hp⟩:=pK hs h9 (by omega)
 obtain⟨h,hw,tG,vV⟩:=qR p hp hn a.support hm x
 refine⟨_,(nD hs ha (lJ h hw)).1,oD _ _ (card_eq_one.mpr ⟨x,?_⟩)⟩
 ext z
 rw[mem_singleton,mem_inter,eE]
 constructor
 ·intro hz
  have he:=vV (h⁻¹ z) hz.2 (by simpa using hz.1)
  calc
   z=h (h⁻¹ z):=(h.apply_symm_apply z).symm
   _=x:=by rw[he,tG]
 ·intro hz
  subst z
  have he:h⁻¹ x=x:=by simpa only[tG]using(show h⁻¹ (h x)=x from h.symm_apply_apply x)
  exact⟨hx,by rwa[he]⟩
end bQ
end
section
namespace bQ
open af aB Finset Equiv Equiv.Perm aj
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{W:ℕ}
lemma mm(hs:∀g∈S,g⁻¹∈S)(h9:jv S)(hn:9≤Fi V)
  (a:Eu V)(ha:a∈aw S W)(h3:a.IsThreeCycle)
  (g:Eu V)(hg:g.IsThreeCycle):
  g∈aw S (W+2*(Fi V)^3):=by
 have hc:IsConj a g:=isConj_iff_cycleType_eq.mpr (h3.cycleType.trans hg.cycleType.symm)
 obtain⟨π,rfl⟩:=isConj_iff.mp hc
 let e:=(Fintype.equivFinOfCardEq (α:=↥a.support)
  (by rw[Fintype.card_coe,h3.card_support]:Fi ↥a.support=3)).symm
 let x:aa V 3:=e.toEmbedding.trans (Function.Embedding.subtype _)
 obtain⟨b,hb,xp⟩:=mf hs hn h9 (by decide:3≤9) x (ab 3 π x)
 have yZ:a.Disjoint (π⁻¹*b):=by
  apply disjoint_iff_disjoint_support.mpr
  apply Finset.disjoint_left.mpr
  intro y hy h
  obtain⟨i,hi⟩:=e.surjective ⟨y,hy⟩
  have he:b (x i)=π (x i):=DFunLike.congr_fun xp i
  have hx:x i=y:=congrArg Subtype.val hi
  rw[hx]at he
  exact(mem_support.mp h) (by simp[he])
 have ht:b*a*b⁻¹=π*a*π⁻¹:=by
  have he:=congrArg (fun f:Eu V=>π*f*b⁻¹) yZ.commute.eq
  simpa only[mul_assoc,inv_mul_cancel,mul_inv_cancel,mul_one,mul_inv_cancel_left]
   using he.symm
 have cp:Fi (aa V 3)≤Fi V^3:=by
  have hu:=Fintype.card_le_of_injective (fun x:aa V 3=>(x:Fin 3→V))
   (fun _ _ h=>Fu (congrFun h))
  rwa[Fintype.card_fun,Fintype.card_fin]at hu
 rw[←ht]
 exact aF (by omega) (af.mul_mem (af.mul_mem hb ha) (af.inv_mem hs hb))
lemma qT (hc:∀g:Eu V,g.IsThreeCycle→ g∈aw S W)
  {a b c d:V}(k3:a≠b)(zB:c≠d):
  swap a b*swap c d∈aw S (W+W):=by
 have tV {x y z:V} (jd:x≠y) (wu:x≠z):
   swap x y*swap x z∈aw S W:=by
  by_cases xT:y=z
  ·subst z
   simpa using af.one_mem S W
  exact hc _ (isThreeCycle_swap_mul_swap_same jd wu xT)
 by_cases zC:a=c
 ·subst c
  exact aF (by omega) (tV k3 zB)
 have eZ:swap a b*swap c d=swap a b*swap a c*(swap c a*swap c d):=by
  simp[swap_comm c a,mul_assoc]
 rw[eZ]
 exact af.mul_mem (tV k3 zC) (tV (Ne.symm zC) zB)
lemma nI(hc:∀g:Eu V,g.IsThreeCycle→ g∈aw S W)
  (g:Eu V)(he:g∈alternatingGroup V):g∈aw S (g.support.card*W):=by
 by_cases ho:g=1
 ·subst g
  exact af.one_mem _ _
 obtain⟨x,hx⟩:=Finset.card_pos.mp (lt_trans Nat.zero_lt_one
  (one_lt_card_support_of_ne_one ho))
 have x1:x≠g x:=(mem_support.mp hx).symm
 let b:=swap x (g x)*g
 have hb:b.support.card<g.support.card:=card_support_swap_mul x1.symm
 have Be:b≠1:=by
  intro h
  have hs:=congrArg sign h
  rw[show b=swap x (g x)*g from rfl,map_mul,sign_swap x1,
   mem_alternatingGroup.mp he,map_one,mul_one]at hs
  exact(by decide:(-1:ℤˣ)≠1) hs
 obtain⟨y,hy⟩:=Finset.card_pos.mp (lt_trans Nat.zero_lt_one
  (one_lt_card_support_of_ne_one Be))
 have y0:y≠b y:=(mem_support.mp hy).symm
 let c:=swap y (b y)*b
 have sZ:c.support.card<b.support.card:=card_support_swap_mul y0.symm
 have Bf:c∈alternatingGroup V:=by
  change swap y (b y)*(swap x (g x)*g)∈alternatingGroup V
  rw[←mul_assoc]
  exact(alternatingGroup V).mul_mem (mul_mem_alternatingGroup_of_isSwap
   ⟨_,_,y0,rfl⟩ ⟨_,_,x1,rfl⟩) he
 have vA:=nI hc c Bf
 have hp:=af.mul_mem (qT hc x1 y0) vA
 rw[show swap x (g x)*swap y (b y)*c=g by
  dsimp only[c,b];simp[mul_assoc]]at hp
 apply aF _ hp
 have hl:2+c.support.card≤g.support.card:=by omega
 simpa only[Nat.add_mul,two_mul]using Nat.mul_le_mul_right W hl
termination_by g.support.card
decreasing_by exact sZ.trans hb
lemma j0(hs:∀g∈S,g⁻¹∈S)
  (h9:jv S)(hn:9≤Fi V)
  (a:Eu V)(ha:a∈aw S W)(h3:a.IsThreeCycle):
  ∀g∈alternatingGroup V,g∈aw S ((Fi V)^2*(W+2*(Fi V)^3)):=by
 intro g hg
 have yD:=nI (mm hs h9 hn a ha h3) g hg
 refine aF (Nat.mul_le_mul_right _ ((card_le_univ g.support).trans ?_)) yD
 rw[sq]
 exact Nat.le_mul_of_pos_right _ (by omega)
end bQ
end
section
namespace bQ
open af aB Equiv Finset
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}
lemma pO(W A m k:ℕ)(hk:100*k≤98*m):
  12*(12*(W+A)+A)*k^256≤12*(W+A)*m^256:=by
 have hu:13*k^256≤ m^256:=by
  have h:=Nat.pow_le_pow_left hk 256
  rw[mul_pow,mul_pow]at h
  apply Nat.le_of_mul_le_mul_left _ (by positivity:0<(100:ℕ)^256)
  rw[mul_left_comm]
  refine(Nat.mul_le_mul_left 13 h).trans ?_
  rw[←mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide:13*98^256≤100^256)
 calc
  _≤12*(13*(W+A))*k^256:=Nat.mul_le_mul_right _ (by omega)
  _=12*(W+A)*(13*k^256):=by ring
  _≤_:=Nat.mul_le_mul_left _ hu
lemma qU(n W m:ℕ)(hn:10^16≤n)(hw:1≤W)(hm:m≤n):
  n^2*(12*(W+n^60)*m^256+2*n^3)≤W*n^400:=by
 have sR:1≤n:=by omega
 have h0:W+n^60≤2*(W*n^60):=by
  have h1:=Nat.le_mul_of_pos_right W (one_le_pow₀ sR:1≤n^60)
  have h2:=Nat.le_mul_of_pos_left (n^60) hw
  omega
 have h1:n^3≤W*n^60*n^256:=by
  have he:=Nat.pow_le_pow_right (show 0<n by omega) (by decide:3≤60)
  exact he.trans ((Nat.le_mul_of_pos_left _ hw).trans
   (Nat.le_mul_of_pos_right _ (one_le_pow₀ sR)))
 have h2:26≤n^82:=by
  exact(show 26≤n by omega).trans (by
   simpa using Nat.pow_le_pow_right (show 0<n by omega) (by decide:1≤82))
 calc
  _≤n^2*(12*(2*(W*n^60))*n^256+2*(W*n^60*n^256)):=by gcongr
  _=(W*n^318)*26:=by ring
  _≤(W*n^318)*n^82:=Nat.mul_le_mul_left _ h2
  _=_:=by rw[mul_assoc,←pow_add]
lemma kN(hs:∀g∈S,g⁻¹∈S)(h9:jv S)
  (hn:10^16≤Fi V)
  (bg:∀(W:ℕ) (a:Eu V),a∈aw S W→
    1000000<a.support.card→100*a.support.card≤51*Fi V→
    ∃b∈aw S (12*(W+(Fi V)^60)),b≠1∧
     100*b.support.card≤98*a.support.card)
  (qV:∀(W:ℕ) (a:Eu V),a∈aw S W→a≠1→a.support.card≤1000000→
    ∃b∈aw S (12*(W+(Fi V)^60)),b.IsThreeCycle)
  (W:ℕ)(hw:1≤W)(a:Eu V)(ha:a∈aw S W)
  (dA:a≠1)(hc:100*a.support.card≤51*Fi V):
  ∀g∈alternatingGroup V,g∈aw S (W*(Fi V)^400):=by
 let n:=Fi V
 have reduce (m:ℕ) (R:ℕ) (b:Eu V) (hb:b∈aw S R)
   (he:b≠1) (hl:b.support.card=m) (hu:100*m≤51*n):
   ∃t∈aw S (12*(R+n^60)*m^256),t.IsThreeCycle:=by
  induction m using Nat.strong_induction_on generalizing R b
  rename_i m ih
  by_cases a7:m≤1000000
  ·obtain⟨t,ht,xv⟩:=qV R b hb he (hl.le.trans a7)
   have hm:1≤ m:=by
    have h:=Perm.one_lt_card_support_of_ne_one he
    omega
   exact⟨t,aF (Nat.le_mul_of_pos_right _ (one_le_pow₀ hm)) ht,xv⟩
  ·obtain⟨u,hU,qs,xU⟩:=bg R b hb (by omega) (by rw[hl];exact hu)
   rw[hl]at xU
   obtain⟨t,ht,xv⟩:=ih u.support.card (by omega) _ u hU qs rfl (by omega)
   exact⟨t,aF (pO R (n^60) m _ xU) ht,xv⟩
 obtain⟨t,ht,xv⟩:=reduce _ W a ha dA rfl hc
 intro g hg
 have vW:=j0 hs h9 (by omega) t ht xv g hg
 exact aF (qU (Fi V) W _ hn hw (card_le_univ a.support)) vW
end bQ
end
section
namespace bQ
open Finset Equiv ck af aB
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}
lemma gq(hs:∀g∈S,g⁻¹∈S)
  (h9:jv S)(hn:10^16≤Fi V)(a:Eu V)
  (hm:1000000<a.support.card)(hc:100*a.support.card≤51*Fi V):
  ∃h∈aw S ((Fi V)^60),
   (c8 a (h*a*h⁻¹))^3≠1∧
   100*((c8 a (h*a*h⁻¹))^3).support.card≤98*a.support.card:=by
 obtain⟨p,Bg,hp⟩:=pK hs h9 (by omega)
 obtain⟨A,g,hA,xw⟩:=mg a (by omega) hc
 have hu:=pL (p:=p) hp (A:=A) (by omega) false g
 obtain⟨h,hh,iK,bh⟩:=kj p _ _ _ hu (sA hp hn hA g a hm hc)
 refine⟨h,Bg h iK,xw h (cO.mp hh),?_⟩
 exact_mod_cast(show 100*(((c8 a (h*a*h⁻¹))^3).support.card:ℝ)≤
  98*(a.support.card:ℝ) by linarith only[bh])
lemma mn(hs:∀g∈S,g⁻¹∈S)(h9:jv S)
  (hn:10^16≤Fi V)(W:ℕ)(a:Eu V)(ha:a∈aw S W)
  (hm:1000000<a.support.card)(hc:100*a.support.card≤51*Fi V):
  ∃b∈aw S (12*(W+(Fi V)^60)),b≠1∧
   100*b.support.card≤98*a.support.card:=by
 obtain⟨h,hh,dA,bh⟩:=gq hs h9 hn a hm hc
 exact⟨_,(nD hs ha hh).2,dA,bh⟩
end bQ
namespace af
open aB bQ Finset Equiv
universe u
lemma jA{V:Type u}[Ft V][De V]
  {S:Fn (Eu V)}(hs:∀g∈S,g⁻¹∈S)(h9:jv S)
  (hn:10^16≤Fi V)(W:ℕ)(hw:1≤W)
  (a:Eu V)(ha:a∈aw S W)(dA:a≠1)
  (hc:100*a.support.card≤51*Fi V):
  ∀g∈alternatingGroup V,g∈aw S (W*(Fi V)^400):=
 kN hs h9 hn (mn hs h9 hn) (qS hs h9 hn)
  W hw a ha dA hc
end af
end
end ag
end
section
namespace ag
section
namespace cP
open Real af Equiv
variable{n M R W:ℕ}{A B:ℝ}
variable{V:Type*}[Ft V][De V]{S:Fn (Eu V)}
def d9(S:Fn (Eu V))(W:ℕ):Prop:=
 ∀g∈alternatingGroup V,g∈aw S W
lemma d9.fi(h:d9 S W)(hR:W≤R):d9 S R:=
 fun g hg=>aF hR (h g hg)
end cP
end
end ag
namespace ag
section
namespace aH
open Real cP af Equiv aB
variable{V:Type}[Ft V][De V]
def jB(S:Fn (Eu V))(W:ℕ):Prop:=
 ∃g∈aw S W,g≠1∧100*g.support.card≤51*Fi V
end aH
end
section
namespace aH.iG
open Real Finset
lemma vX{L:ℝ}{W D:ℕ}(T:ℕ→ℝ)(cn:ℕ→ℕ→Prop)(iH:ℕ→Prop)
  (hL:100000000≤L)(hW:1≤W)(g7:cn W D)
  (iw:∀R d,W≤R→cn R d→
    1≤T R∧1≤d∧(d:ℝ)≤AB (L/rq L))
  (vY:∀R,W≤R→AB (L/rq L)≤T R→iH R)
  (next:∀R d,W≤R→cn R d→T R≤AB (L/rq L)→
    (∃U:ℕ,R≤U∧rq U≤rq R+200*rq L∧iH U)∨
    ∃U e:ℕ,R<U∧rq U≤rq R+200*rq L∧cn U e∧
     rq (T R)+rq d+1/10^22≤rq (T U)+rq e):
  ∃R:ℕ,W≤R∧rq R≤rq W+10^26*L∧iH R:=by
 classical
 have ha:0<rq L:=log_pos (by linarith only[hL])
 let B:=rq W+10^26*L
 let sB (R d:ℕ):=10^25*rq L*(rq (T R)+rq d)
 let P (R:ℕ):=W≤R∧∃d,cn R d∧rq R≤rq W+sB R d
 by_contra! he
 have b5:P W:=by
  obtain⟨ht,hd,_⟩:=iw W D le_rfl g7
  have ka:=log_nonneg ht
  have gQ:=log_nonneg (by exact_mod_cast hd:(1:ℝ)≤D)
  exact⟨le_rfl,D,g7,le_add_of_nonneg_right (by unfold sB;positivity)⟩
 let F:=(range (⌊AB B⌋₊+1)).filter P
 have sM (R:ℕ) (h:P R) (hb:rq R≤B):R∈F:=by
  have hp:0<(R:ℝ):=Nat.cast_pos.mpr (hW.trans h.1)
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
   (Nat.le_floor ((log_le_iff_le_exp hp).mp hb))),h⟩
 obtain⟨R,hR,sC⟩:=F.exists_max_image id
  ⟨W,sM W b5 (by unfold B;linarith only[hL])⟩
 obtain⟨hr,d,hd,cM⟩:=(mem_filter.mp hR).2
 have hp:0<(R:ℝ):=Nat.cast_pos.mpr (hW.trans hr)
 have hb:rq R≤B:=by
  have hm:R≤⌊AB B⌋₊:=Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hR).1)
  exact(log_le_iff_le_exp hp).mpr
   ((Nat.cast_le.mpr hm).trans (Nat.floor_le (exp_pos _).le))
 have ht:T R≤AB (L/rq L):=
  le_of_not_ge (fun h=>he R hr hb (vY R hr h))
 have jh:rq R+200*rq L≤B:=by
  obtain⟨xx,xy,vZ⟩:=iw R d hr hd
  have hh:=add_le_add ((log_le_iff_le_exp (zero_lt_one.trans_le xx)).mpr ht)
   ((log_le_iff_le_exp (Nat.cast_pos.mpr xy)).mpr vZ)
  have hx:=AE hh ha.le
  rw[mul_add,mul_add,mul_div_cancel₀ _ ha.ne']at hx
  unfold sB at cM
  unfold B
  linarith only[hx,cM,hL,log_le_sub_one_of_pos (by linarith only[hL]:0<L)]
 rcases next R d hr hd ht with⟨U,hu,aW,hs⟩ | ⟨U,e,hu,aW,hg,pB⟩
 ·exact he U (hr.trans hu) (aW.trans jh) hs
 have tW:rq U≤rq W+sB U e:=by
  have h:=AE pB ha.le
  unfold sB at cM⊢
  linarith only[h,aW,cM,ha]
 exact hu.not_ge (sC U (sM U ⟨hr.trans hu.le,e,hg,tW⟩ (aW.trans jh)))
end aH.iG
end
end ag
end
section
namespace ag
section
namespace aH.iG
open Equiv Real af aB al
variable{V:Type}[Ft V][De V]{S:Fn (Eu V)}{f:Eu V}{W D:ℕ}{H:ℝ}
noncomputable def v3(n:ℕ):=AB (rq n/rq (rq n))
end aH.iG
end
end ag
end
section
namespace ag
section
namespace aH.ct
open Real af Equiv aB cP
noncomputable section
structure dy{V:Type}[Ft V][De V](S:Fn (Eu V)):Prop where
 symm:∀g∈S,g⁻¹∈S
 v5:jv S
 iI:10^16≤Fi V
 cZ:100000000≤rq (Fi V)
 pP:100000≤rq (rq (Fi V))
def b5(n:ℕ):=⌈(100/aU)*rq n⌉₊
def d3(n:ℕ):=⌈rq n^4⌉₊
def oG (H B : ℝ) : Prop :=
 ∀{V:Type} [Ft V] [De V] (S:Fn (Eu V)),
  let n:=Fi V
  dy S→∀R:ℕ,1≤R→H*rq n≤aq S R→
   ∃W:ℕ,R≤W∧rq W≤rq R+B*rq n∧
        (jB S W∨aB.cW S W (b5 n))
def tX (H B : ℝ) : Prop :=
 ∀{V:Type} [Ft V] [De V] (S:Fn (Eu V)),
  let n:=Fi V
  dy S→∀W:ℕ,1≤W→H*rq n≤aq S W→aB.cW S W (b5 n)→
   ∃R:ℕ,W≤R∧rq R≤rq W+B*rq n∧
        (jB S R∨4*(d3 n:ℝ)≤aq S R∨kh S R H (19*rq (rq n)))
variable{V:Type}[Ft V][De V]{S:Fn (Eu V)}{R W:ℕ}{A B C H:ℝ}
lemma dy.gL(h:dy S):9≤Fi V:=
 le_trans (by decide) h.iI
lemma dy.uL(h:dy S):0<rq (Fi V):=by
 linarith only[h.cZ]
end
end aH.ct
end
section
namespace aH.tY
open Equiv Real aj ck af ct
noncomputable section
variable{V:Type}[Ft V][De V]{i:ℕ}
def xA(n:ℕ):=AB (-1000*(rq n)^2)
end
end aH.tY
end
section
namespace aH.ct
open Equiv Finset Real af al iG
variable{V:Type}[Ft V][De V]{S:Fn (Eu V)}{W:ℕ}
lemma gr(h:dy S):
  let n:=Fi V
  let L:=rq n
  L≤(b5 n:ℝ)∧b5 n≤d3 n∧d3 n≤n∧
   (d3 n:ℝ)≤(n:ℝ)^((1:ℝ)/1000)∧
   (d3 n:ℝ)≤ iG.v3 n∧rq (d3 n)≤10*rq L:=by
 intro n L
 have hl:100000000≤L:=h.cZ
 have zD:1≤L:=by linarith only[hl]
 have ha:100000≤rq L:=h.pP
 have hn:1≤(n:ℝ):=by exact_mod_cast(le_trans (by decide:1≤9) h.gL)
 have hb:(b5 n:ℝ)≤L^3:=(aB.jw n hl ha).2.2.1
 have hm:L^4≤(d3 n:ℝ):=Nat.le_ceil _
 have hs:(d3 n:ℝ)≤L^5:=by
  have hu:4*(d3 n:ℝ)≤5*L^4:=(aB.cU n hl).1
  rw[pow_succ L 4]
  linarith only[hu,AE hl (show 0≤L^4 by positivity),hm,
   show 0≤L^4 by positivity]
 have hL:L≤(b5 n:ℝ):=by
  refine le_trans ?_ (Nat.le_ceil _)
  unfold L
  norm_num[aU,dB]
  linarith only[h.uL]
 have hM:b5 n≤d3 n:=Nat.cast_le.mp
  (hb.trans ((pow_le_pow_right₀ zD (by decide:3≤4)).trans hm))
 have hp:=(zero_lt_one.trans_le zD).trans_le (hL.trans (Nat.cast_le.mpr hM))
 have hc:(d3 n:ℝ)≤(n:ℝ)^((1:ℝ)/1000):=by
  have qy:=(aB.cU n hl).1.trans (aB.cU n hl).2.1
  exact(le_mul_of_one_le_left hp.le (by norm_num:(1:ℝ)≤4)).trans
   (qy.trans (rpow_le_rpow_of_exponent_le hn (by norm_num)))
 have ht:=log_le_log hp hs
 rw[log_pow,Nat.cast_ofNat]at ht
 refine⟨hL,hM,Nat.cast_le.mp (hc.trans ((rpow_le_rpow_of_exponent_le hn
  (by norm_num:(1:ℝ)/1000≤1)).trans_eq (rpow_one _))),hc,?_,by linarith only[ht,ha]⟩
 change(d3 n:ℝ)≤AB (L/rq L)
 rw[←log_le_iff_le_exp hp,le_div_iff₀ (by linarith only[ha]:0<log L)]
 have hh:5*(rq L)^2≤L:=by
  have hu:=log_le_sub_one_of_pos (by positivity:0<√L/10)
  rw[log_div (by positivity) (by norm_num),log_sqrt (by positivity)]at hu
  have Bh:=log_le_sub_one_of_pos (by norm_num:(0:ℝ)<10)
  have hh:3*rq L≤√L:=by linarith only[hu,Bh,ha]
  have hn:=pow_le_pow_left₀ (by linarith only[ha]) hh 2
  rw[sq_sqrt (by positivity)]at hn
  linarith only[hn,sq_nonneg (rq L)]
 linarith only[hh,AC ht (by linarith only[ha]:0≤log L)]
end aH.ct
end
section
namespace aH.xB
open Finset Equiv Real af aj al dv
noncomputable section
variable{V ι:Type}[Ft V][De V][Ft ι]{S:Fn (Eu V)}{U W j:ℕ}{F:ℝ}
lemma tZ(hs:∀g∈S,g⁻¹∈S)
  (hf:∀g∈aw S (2*W),g≠1→((ar g).card:ℝ)≤F)
  (hu:0≤F)(hc:(Fi ι:ℝ)^2*F<Fi V)
  (g:ι→Eu V)(hg:∀a,g a∈aw S W)(hi:In g):
  ∃z:V,In fun a=>g a z:=by
 classical
 let db (p:ι×ι):=if p.1=p.2 then(∅:Fn V)else ar ((g p.2)⁻¹*g p.1)
 have hh (p:ι×ι):((db p).card:ℝ)≤F:=by
  unfold db
  split
  ·simpa using hu
  ·rename_i dA
   exact hf _ (cy hs (hg p.1) (hg p.2)) (fun h=>dA (hi (inv_mul_eq_one.mp h).symm))
 have a7:(univ.biUnion db).card<Fi V:=by
  refine Nat.cast_lt (α:=ℝ) |>.mp (lt_of_le_of_lt ?_ hc)
  refine(Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw[Nat.cast_sum]
  exact(sum_le_sum fun p _=>hh p).trans_eq (by
   rw[sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,sq])
 obtain⟨z,_,hz⟩:=exists_mem_notMem_of_card_lt_card
  (show(univ.biUnion db).card<(univ:Fn V).card by simpa using a7)
 refine⟨z,fun a b he=> ?_⟩
 by_contra dA
 apply hz
 refine mem_biUnion.mpr ⟨(a,b),mem_univ _,?_⟩
 simp only[db,dA,↓reduceIte]
 exact mem_filter.mpr ⟨mem_univ _,(show(g b)⁻¹ (g a z)=z by
  rw[show g a z=g b z from he];exact(g b).symm_apply_apply _)⟩
def qW(S:Fn (Eu V))(U:ℕ)(x:aa V j):=
 (aw S (8*U)).filter (fun g=>ab j g x=x)
lemma m9(x:aa V j):
  (cX.dt S U x).card*(qW S U x).card≤(aw S (10*U)).card:=by
 let Y:=cX.dt S U x
 have hy (y:↥Y):∃g∈aw S U,ab j g x=y.val:=
  mem_image.mp y.property
 choose g hg he using hy
 let f:↥Y×↥(qW S U x)→↥(aw S (10*U)):=
  fun a=>⟨g a.1*a.2.val,aF (by omega:U+8*U≤10*U)
   (af.mul_mem (hg a.1) (mem_filter.mp a.2.property).1)⟩
 have hf (a:↥Y×↥(qW S U x)):ab j (f a).val x=a.1.val:=by
  change ab j (g a.1*a.2.val) x=_
  rw[aQ,(mem_filter.mp a.2.property).2,he]
 have dY:In f:=by
  rintro⟨y,a⟩ ⟨z,b⟩ h
  have xT:y=z:=Subtype.ext ((hf (y,a)).symm.trans
   ((congrArg (fun t=>ab j t.val x) h).trans (hf (z,b))))
  subst z
  have n1:g y*a.val=g y*b.val:=congrArg Subtype.val h
  exact Prod.ext rfl (Subtype.ext (mul_left_cancel n1))
 have cp:=Fintype.card_le_of_injective f dY
 rw[Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe]at cp
 exact cp
def c8(v h:Eu V):=(v*h)⁻¹*(h*v)
lemma t3(hs:∀g∈S,g⁻¹∈S)(x:aa V j)
  (v h:Eu V)(hv:v∈aw S (2*U))(hh:h∈aw S (2*U))
  (he:∀t,v (h (x t))=h (v (x t))):
  c8 v h∈qW S U x:=by
 refine mem_filter.mpr ⟨?_,?_⟩
 ·exact aF (by omega:2*(2*U+2*U)≤8*U)
   (cy hs (af.mul_mem hh hv) (af.mul_mem hv hh))
 ·have b4:ab j (h*v) x=ab j (v*h) x:=
   Fu fun t=>(he t).symm
  rw[c8,aQ,b4,←aQ,inv_mul_cancel,bc]
omit [Ft V] [De V]in
lemma commute{a b h:Eu V}(he:c8 a h=c8 b h):
  (b*a⁻¹)*h=h*(b*a⁻¹):=by
 simp only[c8,mul_inv_rev,mul_assoc]at he
 have jI:a⁻¹*(h*a)=b⁻¹*(h*b):=mul_left_cancel he
 suffices ((b*a⁻¹)*h)*a=(h*(b*a⁻¹))*a from mul_right_cancel this
 simp only[mul_assoc,inv_mul_cancel,mul_one]
 rw[jI,mul_inv_cancel_left]
omit [Ft V] [De V]in
lemma sD(d:Eu V)(h:Bool→Eu V)(he:∀b,d*h b=h b*d)
  (w:List Bool):d*(w.map h).prod=(w.map h).prod*d:=by
 induction w with
 | nil=>simp
 | cons b w ih=>
  rw[List.map_cons,List.prod_cons,←mul_assoc,he,mul_assoc,ih,mul_assoc]
lemma mV (hs : ∀ g ∈ S, g⁻¹ ∈ S) (x : aa V j)
  (hx:Fi (aa V j)<2*(cX.dt S U x).card)
  (t:ℕ)(ht:1≤t)(wk:2*t≤j)
  (hf:∀g∈aw S (2*(2*U*t)),g≠1→((ar g).card:ℝ)≤F)
  (hF:0≤F)(e3:F<(2:ℝ)^t)(ri:((2:ℝ)^t)^2*F<Fi V):
  ∃C:ℕ,1≤C∧(j-2*t).factorial≤Fi V*C^25∧
   (Fi V).descFactorial j*C≤2*(aw S (10*U)).card:=by
 obtain⟨h,_,v,fN,hb,_,hv,y1,xC,hw,hi,_⟩:=w5 hs x hx t ht wk
 let f (a:Fin t→Bool):=((fN a).map h).prod
 have rE (a):f a∈aw S (2*U*t):=
  aF (Nat.mul_le_mul_left _ (hw a)) (gf hb _)
 obtain⟨z,hz⟩:=tZ hs hf hF (by simpa using ri:
  (Fi (Fin t→Bool):ℝ)^2*F<Fi V) f rE hi
 have hc:1≤(qW S U x).card:=card_pos.mpr
  ⟨1,mem_filter.mpr ⟨one_mem _ _,bc _ _⟩⟩
 refine⟨(qW S U x).card,hc,?_,?_⟩
 ·let zE (a : Eu (Fin (j-2*t))) : V × (Bool → ↥(qW S U x)) :=
   ((v a)⁻¹ z, fun b => ⟨c8 (v a) (h b),
     t3 hs x _ _ (y1 a) (hb b) (xC a b)⟩)
  have dY:In zE:=by
   intro a b he
   have jI:(v a)⁻¹ z=(v b)⁻¹ z:=congrArg Prod.fst he
   let d:=v b*(v a)⁻¹
   have l1:d z=z:=by
    change v b ((v a)⁻¹ z)=z
    rw[jI]
    exact(v b).apply_symm_apply _
   have eZ (i):d*h i=h i*d:=
    commute (congrArg Subtype.val (congrFun (congrArg Prod.snd he) i))
   have xD:d∈aw S (2*(2*U*t)):=by
    have hl:=Nat.le_mul_of_pos_right (2*U) ht
    exact aF (by omega:2*U+2*U≤2*(2*U*t))
          (af.mul_mem (y1 b) (inv_mem hs (y1 a)))
   have bV:d=1:=by
    by_contra y2
    have hh:Fi (Fin t→Bool)≤(ar d).card:=by
          refine Fintype.card_le_of_injective (fun w=>(⟨f w z,mem_filter.mpr ⟨mem_univ _,?_⟩⟩:↥(ar d))) ?_ |>.trans_eq
            (Fintype.card_coe _)
          ·change(d*f w) z=f w z
           rw[show d*f w=f w*d from sD d h eZ (fN w),Perm.mul_apply,l1]
          ·exact fun a b h=>hz (congrArg Subtype.val h)
    simp only[Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]at hh
    exact e3.not_ge ((by exact_mod_cast hh:(2:ℝ)^t≤(ar d).card).trans (hf d xD y2))
   exact hv (mul_inv_eq_one.mp bV).symm
  have cp:=Fintype.card_le_of_injective zE dY
  rw[Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
   Fintype.card_perm,Fintype.card_fin]at cp
  exact cp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc (by decide)))
 ·rw[af.a1]at hx
  refine(Nat.mul_le_mul_right _ hx.le).trans ?_
  rw[Nat.mul_assoc]
  exact Nat.mul_le_mul_left 2 (m9 x)
end
end aH.xB
end
section
namespace aH.ct
open Real Equiv af cP aB iG
variable{V:Type}[Ft V][De V]{S:Fn (Eu V)}{W:ℕ}{H C:ℝ}
lemma qX(h:dy S)(hw:1≤W)
  (ht:4*(d3 (Fi V):ℝ)≤aq S W)
  (hr:aB.cW S W (b5 (Fi V))):
  let n:=Fi V
  ∃R:ℕ,W≤R∧rq R≤rq W+10^26*rq n∧
   (jB S R∨aB.cW S R (d3 n)):=by
 intro n
 let L:=rq n
 have hL:100000000≤L:=h.cZ
 have hl:0<L:=h.uL
 obtain⟨hd,hb,hm,d0,kc,_⟩:=gr h
 have gQ:1≤b5 n:=by
  exact_mod_cast(show 1≤(b5 n:ℝ) by change L≤(b5 n:ℝ)at hd;linarith only[hL,hd])
 let cn (R d:ℕ):=b5 n≤d∧d≤d3 n∧aB.cW S R d
 let iH (R:ℕ):=jB S R∨aB.cW S R (d3 n)
 refine iG.vX (fun _=>1) cn iH hL hw
  (show cn W (b5 n)from⟨le_rfl,hb,hr⟩) ?_ ?_ ?_
 ·intro R d _ hg
  exact⟨le_rfl,gQ.trans hg.1,(Nat.cast_le.mpr hg.2.1).trans kc⟩
 ·intro R _ ha
  have hp:0<L/rq L:=div_pos hl (by linarith only[show 100000≤rq L from h.pP])
  exact False.elim ((one_lt_exp_iff.mpr hp).not_ge ha)
 intro R d xE hg _
 obtain⟨vi,Bi,Bj⟩:=hg
 have hR:=hw.trans xE
 have bB:2*R≤dh R L 10:=by
  simpa only[dh,pow_zero,mul_one]using
   cB R hL (by decide:2≤100000000) (by decide:0<10)
 have hc:=mc R 10 L hR (by decide) hL
 by_cases wv:jB S (2*R)
 ·have hp:0<((2*R:ℕ):ℝ):=Nat.cast_pos.mpr (by omega)
  exact Or.inl ⟨2*R,by omega,(log_le_log hp (Nat.cast_le.mpr bB)).trans hc,Or.inl wv⟩
 have uM:bY S R:=by
  intro g hg dA
  by_contra! kq
  apply wv
  refine⟨g,hg,dA,?_⟩
  rwa[show g.support=Finset.univ.filter (fun x=>g x≠x) by ext;simp]
 have xF:(d3 n:ℝ)≤(1-dB)*aq S R:=by
  have hh:=ht.trans (gm S h.cZ xE)
  change 4*(d3 n:ℝ)≤aq S R at hh
  norm_num[dB]
  linarith only[hh,AP (α:=ℝ) (d3 n)]
 have l1:(100/aU)*rq (Fi V)≤(b5 n:ℝ):=Nat.le_ceil _
 rcases mb h.symm uM hL (l1.trans (Nat.cast_le.mpr vi))
  (Bi.trans hm) xF d0 Bj with⟨e,he,Bk,cG,v7⟩ | ⟨rt,_⟩
 ·exact Or.inr ⟨dh R L 10,e,by omega,hc,⟨vi.trans he.le,Bk,v7⟩,
   by simpa only[log_one,zero_add]using cG⟩
 ·exact Or.inl ⟨dh R L 10,by omega,hc,Or.inr rt⟩
end aH.ct
end
section
namespace aH.gM
open Finset aj ai aC af
open ck ck.au bf aP _root_.ag.ao dC
open af
noncomputable section
variable{V:Type}[Ft V][De V]{i m:ℕ}
lemma na(hi:i≤ m)(hm:m≤Fi V)
  (σ:au V)(M:aT (aM V m 1)){B:ℝ}
  (hM:∀Q:ay V m,(∑z:V,M (Q,af.bF z,af.bF z))≤B)(x:aa V i):
  (∑z:V,a2 i σ.w M (a4 x,af.bF z,af.bF z))≤B:=by
 have he (z:V):a2 i σ.w M (a4 x,af.bF z,af.bF z)=
   ∑h:Eu V,∑Q:ay V m,
    aX.dH i m σ.w x h Q*M (Q,af.bF (h z),af.bF (h z)):=by
  unfold a2
  rw[bZ]
  apply sum_congr rfl
  intro h _
  change σ.w h*(1/((Fi V-i).choose (m-i):ℝ)*
   ∑Q:ay V m,if(ch i h (a4 x)).val⊆Q.val then
    M (Q,af.bF (h z),af.bF (h z))else 0)=_
  rw[←mul_assoc,mul_one_div,mul_sum]
  apply sum_congr rfl
  intro Q _
  unfold aX.dH
  split
  ·rfl
  ·rw[zero_mul,mul_zero]
 simp only[he]
 rw[sum_comm]
 calc
  _≤∑h,σ.w h*B:=by
   refine sum_le_sum fun h _=> ?_
   rw[sum_comm,←aX.gC hi hm σ.w x h,sum_mul]
   refine sum_le_sum fun Q _=> ?_
   rw[←mul_sum]
   apply AE _ (aX.eb σ.w σ.aK x h Q)
   rw[Equiv.sum_comp h (fun z=>M (Q,af.bF z,af.bF z))]
   exact hM Q
  _=_:=by rw[←sum_mul,σ.bH,one_mul]
lemma cf{x:aa V i}{z:Fin 1→V}(hz:z 0∈ak x):
  en (aA x) z:=by
 refine⟨fun _ _ _=>Subsingleton.elim _ _, ?_⟩
 intro j
 rw[show j=0 from Subsingleton.elim _ _]
 exact bd.mp hz
lemma ee(y:aa V (i+1)):
  right y 0∈ak (left y):=
 bd.mpr ((ok y).2 0)
lemma cT (x:aa V i):(ak x).card=Fi V-i:=by
 rw[←Fintype.card_coe,ao.card]
lemma fp{x:aa V i}{v:V}(hv:v∈ak x)
  (f:aa V (i+1)→ℝ):
  b2 f x (fun _=>v)=
   f (aP.jg x (fun _:Fin 1=>v) (cf (z:=fun _=>v) hv)):=by
 unfold b2
 rw[dif_pos (cf (z:=fun _=>v) hv)]
omit [De V]in
lemma df(hi:i<Fi V):
  0<((Fi V-i:ℕ):ℝ):=
 Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)
lemma bj(hi:i<Fi V)(d:aa V i→(Fin 1→V)→ℝ)
  {l B c:ℝ}(hl:0≤l)(hd:∀x z,0≤d x z)
  (ht:∀x,(∑z:V,d x (fun _=>z))≤B):
  av (fun y:aa V (i+1)=>l*d (left y) (right y)+c)≤
   l*B/((Fi V-i:ℕ):ℝ)+c:=by
 let f (y:aa V (i+1)):=l*d (left y) (right y)+c
 have h (x:aa V i):pa f x≤l*B/((Fi V-i:ℕ):ℝ)+c:=by
  have hs:(∑z∈ak x,d x (fun _=>z))≤B:=
   (sum_le_sum_of_subset_of_nonneg (subset_univ (ak x)) fun _ _ _=>hd x _).trans (ht x)
  unfold pa
  have he:(∑y∈ak x,b2 f x (fun _=>y))=
    ∑y∈ak x,(l*d x (fun _=>y)+c):=by
   refine sum_congr rfl fun y hy=> ?_
   rw[fp hy]
   simp only[f,fm,fF]
  rw[he,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,cT,add_div,
   mul_div_cancel_left₀ _ (df hi).ne']
  exact add_le_add (div_le_div_of_nonneg_right (AE hs hl)
   (df hi).le) le_rfl
 rw[←oj]
 refine(kR h).trans_eq ?_
 have hc:(Fi (aa V i):ℝ)≠0:=by
  rw[a1]
  exact(Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hi.le)).ne'
 rw[av,sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ hc]
def bW(f:aa V (i+1)→ℝ)(x:aa V i)(z:Fin 1→V):ℝ:=
 if z 0∈ak x then b2 f x z-pa f x else 0
lemma ds (hi:i<Fi V)(f:aa V (i+1)→ℝ)
  (x:aa V i):aD aA x (bW f x):=by
 constructor
 ·intro z hz
  rw[bW,if_neg (fun h=>hz (cf h))]
 ·intro z j
  have hu (y:V):Function.update z j y=(fun _=>y):=by
   funext k
   rw[show k=j from Subsingleton.elim _ _,Function.update_self]
  simp only[bW,hu]
  rw[←sum_filter,filter_mem_eq_inter,univ_inter,sum_sub_distrib,
   sum_const,nsmul_eq_mul,cT,pa,mul_div_cancel₀ _ (df hi).ne',sub_self]
lemma eA(hi:i<Fi V){f:aa V (i+1)→ℝ}
  (hf:cq f)(x:aa V i)(z:Fin 1→V): |bW f x z| ≤1:=by
 unfold bW
 split
 ·rename_i hz
  have hb:=jj hi hf x
  unfold b2
  rw[dif_pos (cf hz)]
  have ra:=hf (aP.jg x z (cf hz))
  exact abs_le.mpr ⟨by linarith only[hb.2,ra.1],by linarith only[hb.1,ra.2]⟩
 ·simp
def qY(w:au V)(i:ℕ)(a:aa V i→(Fin 1→V)→ℝ):Prop:=
 ∀f:aa V i→(Fin 1→V)→ℝ,cb.aY (aD aA) f→
  (∀x z, |f x z| ≤1)→∀x z, |w.E (fW f x z)| ≤a x z
lemma qY.ti{w:au V}{a:aa V i→(Fin 1→V)→ℝ}
  (hw:qY w i a)(hi:i<Fi V):
  eW w (i+1)≤eW w i+av (fun y:aa V (i+1)=>a (left y) (right y)):=by
 have sN (y:aa V (i+1)):
   dC.ji w y≤dC.ji w (left y)+a (left y) (right y):=by
  apply oi
  intro f hf
  have h:=hw (bW f) (ds hi f) (eA hi hf)
   (left y) (right y)
  have he:fW (bW f) (left y) (right y)=
    fun g=>f (ab (i+1) g y)-pa f (ab i g (left y)):=by
   funext g
   unfold fW bW
   rw[←gb,←fo,if_pos (ee _),lM]
  rw[he,j9]at h
  have h':=oh w (left y) (jj hi hf)
  rw[oj]at h'
  change |bo w y f-bo w (left y) (pa f)| ≤a (left y) (right y)at h
  linarith only[(abs_le.mp h).2,h']
 refine(kR sN).trans_eq ?_
 rw[qA,rg hi]
 rfl
end
end aH.gM
end
section
namespace aH.gM
open ai Finset
variable{G A B C:Type}[Ft G][Ft B][Ft C]{W:cb G A B}{l:ℝ}
lemma xG(hl:0<l)(a b:ℝ): |a*b| ≤l*a^2+b^2/l:=by
 apply(mul_le_mul_iff_right₀ hl).mp
 rw[mul_add,mul_div_cancel₀ _ hl.ne',abs_mul]
 have h:=sq_nonneg (l*|a|-|b|)
 have he:l^2* |a|^2=l^2*a^2:=by rw[sq_abs]
 linarith only[h,he,sq_abs b,sq_nonneg (l*|a|),sq_nonneg |b|]
lemma p6(hl:0<l)(a b:B→ℝ):
  |∑z,a z*b z| ≤l*ai.sq a+ai.sq b/l:=by
 refine(abs_sum_le_sum_abs _ _).trans ?_
 unfold ai.sq
 rw[mul_sum,sum_div,←sum_add_distrib]
 exact sum_le_sum fun _ _=>xG hl _ _
variable[De B]
def pQ(z:B)(t:B):=if t=z then(1:ℝ)else 0
lemma cC (J:dd W C)(s:G→Eu B)(x:A)(z:B):
  J.aJ s x (pQ z)=J.b9 s x z z:=by
 rw[J.dm]
 simp[d4,pQ,mul_ite]
lemma eM(J:dd W C)(s:G→Eu B)(x:A)(z:B):
  0≤J.b9 s x z z:=by
 rw[←cC]
 exact sum_nonneg fun t _=>mul_nonneg (J.eh x t) (sum_nonneg fun _ _=>sq_nonneg _)
lemma bg(J:dd W C)(s:G→Eu B)(hs:∀g z,W.s g z=s g z)
  (hl:0<l){f:A→B→ℝ}{R:ℝ}(hR:∀y,ai.sq (f y)≤R)(x:A)(z:B):
  |W.bg f x z| ≤l*J.b9 s x z z+R/l:=by
 let a:=J.c6 s x (pQ z)
 have he:W.bg f x z=∑t,J.wt x t*∑y,a t y*f (J.Y x t) y:=by
  simpa[pQ,ite_mul,a]using J.a8 s hs x f (pQ z)
 rw[he,←cC]
 refine(abs_sum_le_sum_abs _ _).trans ?_
 calc
  _≤∑t,J.wt x t*(l*ai.sq (a t)+R/l):=by
   refine sum_le_sum fun t _=> ?_
   rw[abs_mul,abs_of_nonneg (J.eh x t)]
   exact AE ((p6 hl (a t) (f (J.Y x t))).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right (hR _) hl.le))) (J.eh x t)
  _=_:=by
   unfold dd.aJ
   simp only[a,mul_add,sum_add_distrib,←sum_mul,J.nO,one_mul,mul_sum]
   congr 1
   exact sum_congr rfl fun _ _=>mul_left_comm _ _ _
lemma two(J:dd W C)(s:G→Eu B)(hs:∀g z,W.s g z=s g z)
  (hl:0<l){f:A→B→ℝ}(hf:∀x z, |f x z| ≤1)
  (db:A→Prop)[DecidablePred db]{R:ℝ}(hr:0≤R)
  (hR:∀y,¬db y→ai.sq (W.bg f y)≤R)(x:A)(z:B):
  |(W.bg^[2] f) x z| ≤ W.ft (fun y => if db y then 1 else 0) x +
    (l*J.b9 s x z z+R/l):=by
 let g (y:A) (u:B):=if db y then 0 else W.bg f y u
 have hg:∀y,ai.sq (g y)≤R:=by
  intro y
  by_cases h:db y
  ·simpa[g,h,ai.sq]using hr
  ·simpa[g,h,ai.sq]using hR y h
 have tj (y:A) (u:B):
   |W.bg f y u-g y u| ≤ if db y then 1 else 0:=by
  by_cases h:db y
  ·simpa[g,h]using W.nL hf y u
  ·simp[g,h]
 have ha:=W.q1 tj x z
 have hb:=bg J s hs hl hg x z
 change |W.bg (W.bg f) x z| ≤_
 exact(abs_le.mpr (by constructor<;>linarith only[(abs_le.mp ha).1,(abs_le.mp ha).2,
  (abs_le.mp hb).1,(abs_le.mp hb).2]))
end aH.gM
end
end ag
namespace ag
section
open Finset aj ck ck.au al bf dC af aB
namespace aH.dz
noncomputable section
variable{V:Type}[Ft V][De V]{S:Fn (Eu V)}{W U D:ℕ}{σ:au V}
lemma sE{k q:ℕ}{L:ℝ}(hL:100000000≤L)
  (hk:(k:ℝ)≤5*L^4)(hq:q=⌈100*L⌉₊)(W:ℕ):
  2*(20*k+1)*(k*(q*(W+dh W L 10)))≤dh W L 100:=by
 have h:0≤L:=by linarith only[hL]
 have hc:(q:ℝ)≤101*L:=by
  rw[hq]
  exact(Nat.ceil_lt_add_one (show 0≤100*L by positivity)).le.trans (by linarith only[hL])
 have pY:20*(k:ℝ)+1≤101*L^4:=by
  linarith only[hk,one_le_pow₀ (by linarith only[hL]:1≤L) (n:=4)]
 have hw:(W:ℝ)≤dh W L 10:=Nat.cast_le.mpr (jt W _ hL)
 apply Nat.cast_le (α:=ℝ) |>.mp
 push_cast
 calc
  _≤2*(101*L^4)*(5*L^4*(101*L*((dh W L 10:ℝ)+dh W L 10))):=by gcongr
  _=204020*((dh W L 10:ℝ)*L^9):=by ring
  _≤204020*(dh W L (10+9):ℝ):=
   AE (ju W 10 9 hL) (by norm_num)
  _≤_:=by
   exact_mod_cast cB W hL (by decide:204020≤100000000) (by decide:10+9<100)
lemma pR(hs:∀g∈S,g⁻¹∈S)(h:bY S W)
  (hL:100000000≤rq (Fi V))
  (hT:100000*rq (Fi V)≤aq S W)
  (ue:aq S W≤5*rq (Fi V)^4)
  (hD:D=⌊(1-dB)*aq S W⌋₊)
  {F:ℝ}(hF:rq (Fi V)^20≤F)
  (uX:F≤(Fi V:ℝ)^((999:ℝ)/1000))
  (b4:∀g∈aw S (2*W),g≠1→((ar g).card:ℝ)≤F)
  (dD:σ.ax S (dh W (rq (Fi V)) 10))(b0:∀g,σ.w g⁻¹=σ.w g)
  (bS:bz.bP D σ.w):
  let m:=⌊aq S W-1⌋₊
  let k:=m-⌈10000*rq F⌉₊
  aB.cW S (dh W (rq (Fi V)) 100) k:=by
 intro m k
 have hn:=aB.iz _ hL
 have ht:2≤aq S W:=by linarith only[hL,hT]
 obtain⟨hm,c1,kc,wj⟩:=pb hs h hn ht m rfl
 have d0:∀g∈aw S (2*W),g≠1→(ar g).card≤⌊F⌋₊:=
  fun g hg he=>Nat.le_floor (b4 g hg he)
 have wW:=fA hs d0 hn hm kc
 have hd:2≤D:=by
  rw[hD]
  apply Nat.le_floor
  norm_num[dB]
  linarith only[hT,hL]
 have gQ:D≤Fi V:=by
  rw[hD]
  refine Nat.cast_le (α:=ℝ) |>.mp ((Nat.floor_le ?_).trans ?_)
  ·norm_num[dB]
   linarith only[ht]
  ·unfold dB
   linarith only[wj,ht]
 have uf:k≤ m:=Nat.sub_le _ _
 let q:=⌈100*rq (Fi V)⌉₊
 have hg:cn (c0 S W σ q) k (1/16):=by
  refine dC.tw hs d0 uf c1 hd gQ b0 bS ?_
  intro i hi
  exact lU hn hL hT ue hF uX rfl hD rfl rfl hd c1 wW hi
 obtain⟨p,hp,kG⟩:=hg.u0 (uf.trans hm) (by norm_num) (fH dD W q)
 have he:p.eV k (1/8):=by
  rw[gG]
  intro x
  have jL:=kG x
  unfold dC.ji an at jL
  linarith only[jL]
 obtain⟨u,jI,hu,hi⟩:=ck.au.fD hs he (by norm_num) hp (20*k+1) (by omega)
 have hk:(k:ℝ)≤5*rq (Fi V)^4:=
  (Nat.cast_le.mpr uf).trans (kc.le.trans ue)
 refine⟨u,fun g hg=>aF (sE (q:=q) hL hk rfl W) (hu g hg),hi,
  (bT u k).mpr ?_⟩
 have jU:(1/8:ℝ)^(20*k+1)≤2*AB (-10*k):=calc
  _≤AB (-1/2)^(20*k+1):=pow_le_pow_left₀ (by norm_num)
   (le_trans (by norm_num) (Real.add_one_le_exp (-1/2))) _
  _≤AB (-10*k):=by
   rw[←Real.exp_nat_mul,Real.exp_le_exp]
   push_cast
   linarith only
  _≤_:=le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)
 intro x f hf
 exact(jI x f hf).trans jU
end
end aH.dz
end
section
namespace aH.dz
open Real Finset
lemma gI{L T U a:ℝ}(hl:0<L)(hp:0<T)
  (ha:0≤a)(hu:a≤L)(hg:T*L+(1/10^10)*T*a≤U*L):
  (1/10^22)*a≤(rq U-rq T)*L:=by
 let z:=(1/10^10)*a/L
 have hz:0≤z:=by unfold z;positivity
 have tS:z≤1:=(div_le_one hl).mpr (by linarith only[ha,hu])
 have aW:z/2≤rq (1+z):=by
  refine le_trans ?_ (le_log_one_add_of_nonneg hz)
  rw[div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith only[hz,tS]
 have he:T*(1+z)≤U:=by
  rw[←mul_le_mul_iff_left₀ hl]
  unfold z
  field_simp
  linarith only[hg]
 have hm:=log_le_log (by positivity) he
 rw[log_mul hp.ne' (by positivity)]at hm
 have ht:=AC (show z/2≤rq U-rq T by linarith only[aW,hm]) hl.le
 unfold z at ht
 rw[div_right_comm,div_mul_cancel₀ _ hl.ne']at ht
 linarith only[ht,ha]
lemma pS{L T:ℝ}(hL:100000000≤L)(ht:0<T)(hu:T≤5*L^4):
  rq T≤5*rq L:=by
 have h1:0<L:=by linarith only[hL]
 have h:=log_le_log ht (hu.trans (show 5*L^4≤L^5 by
  rw[pow_succ L 4,mul_comm (L^4) L]
  exact AC (by linarith only[hL]) (by positivity)))
 simpa only[log_pow,Nat.cast_ofNat]using h
lemma vX{L:ℝ}{W D:ℕ}(T:ℕ→ℝ)(cn:ℕ→ℕ→Prop)(iH:ℕ→Prop)
  (hL:100000000≤L)(hW:1≤W)(g7:cn W D)
  (iw:∀R d,W≤R→cn R d→¬iH R→
    1≤T R∧1≤d∧rq (T R)+rq d≤10*rq L)
  (next:∀R d,W≤R→cn R d→¬iH R→
    (∃U:ℕ,R≤U∧rq U≤rq R+200*rq L∧iH U)∨
    ∃(U e:ℕ) (b:ℝ),R<U∧b≤rq L∧rq U≤rq R+200*b∧cn U e∧
     (1/10^22)*(b*rq L)≤(rq (T U)+rq e-(rq (T R)+rq d))*L):
  ∃R:ℕ,W≤R∧rq R≤rq W+10^27*L∧iH R:=by
 classical
 have hl:0<L:=by linarith only[hL]
 have ha:0<rq L:=log_pos (by linarith only[hL])
 let B:=rq W+10^27*L
 let sB (R d:ℕ):=10^25*(rq (T R)+rq d)*L
 let P (R:ℕ):=W≤R∧∃d,cn R d∧rq R*rq L≤rq W*rq L+sB R d
 by_contra! he
 have b5:P W:=by
  obtain⟨ht,hd,_⟩:=iw W D le_rfl g7 (he W le_rfl (by linarith only[hL]))
  have ka:=log_nonneg ht
  have gQ:=log_nonneg (by exact_mod_cast hd:(1:ℝ)≤D)
  exact⟨le_rfl,D,g7,le_add_of_nonneg_right (by unfold sB;positivity)⟩
 let F:=(range (⌊AB B⌋₊+1)).filter P
 have sM (R:ℕ) (h:P R) (hb:rq R≤B):R∈F:=by
  have hp:0<(R:ℝ):=Nat.cast_pos.mpr (hW.trans h.1)
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
   (Nat.le_floor ((log_le_iff_le_exp hp).mp hb))),h⟩
 obtain⟨R,hR,sC⟩:=F.exists_max_image id
  ⟨W,sM W b5 (by unfold B;linarith only[hL])⟩
 obtain⟨hr,d,hd,cM⟩:=(mem_filter.mp hR).2
 have hp:0<(R:ℝ):=Nat.cast_pos.mpr (hW.trans hr)
 have hb:rq R≤B:=by
  have hm:R≤⌊AB B⌋₊:=Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hR).1)
  exact(log_le_iff_le_exp hp).mpr
   ((Nat.cast_le.mpr hm).trans (Nat.floor_le (exp_pos _).le))
 have zF:=he R hr hb
 obtain⟨_,_,vZ⟩:=iw R d hr hd zF
 have jh:rq R+200*rq L≤B:=by
  have hx:=AC vZ hl.le
  have hy:=AC (log_le_sub_one_of_pos hl) ha.le
  unfold sB at cM
  unfold B
  apply(mul_le_mul_iff_left₀ ha).mp
  linarith only[hx,hy,cM,ha,mul_pos hl ha]
 rcases next R d hr hd zF with⟨U,hu,aW,hs⟩ | ⟨U,e,b,hu,sS,aW,hg,pB⟩
 ·exact he U (hr.trans hu) (aW.trans jh) hs
 have tW:rq U*rq L≤rq W*rq L+sB U e:=by
  have h:=AC aW ha.le
  have hh:0≤b:=by
   have hm:=log_le_log hp (Nat.cast_le.mpr hu.le)
   linarith only[aW,hm]
  unfold sB at cM⊢
  linarith only[h,pB,cM,mul_nonneg hh ha.le]
 have vu:rq U≤B:=by linarith only[jh,aW,sS]
 exact hu.not_ge (sC U (sM U ⟨hr.trans hu.le,e,hg,tW⟩ vu))
end aH.dz
end
section
open Finset aj bb b3 ai aC
open ck ck.au af al bf
open dC aP
namespace aH.gM
noncomputable section
variable{V:Type}[Ft V][De V]{i m D:ℕ}{G C:Type}[Ft G][Ft C]
lemma pT (hi:i≤ m)(hm:m≤Fi V)(hs:2≤D)
  (hn:D≤Fi V)(σ:Eu V→ℝ)(dD:∀g,0≤σ g)
  (bV:∑g,σ g=1)(b0:∀g,σ g⁻¹=σ g){ξ:ℝ}(gv:0≤ξ)
  (bS:∀u:aT (aa V D),(∑x,u x)=0→
    ‖bm σ (ab D) u‖ ≤ξ* ‖u‖)
  (M:aT (aM V m 1))
  (W:cb G (aa V i) (Fin 1→V))(J:dd W C)(w:G→Eu V)
  (ln:∀g x j,W.p g x j=w g (x j))
  (mG:∀g z,W.s g z=a3 (Fin 1) (w g) z)
  (oW:∀x (z t:aa V 1),J.b9 (fun g=>a3 (Fin 1) (w g)) x z t=
    a2 i σ M (a4 x,z,t))
  (p δ q5 r l B:ℝ)(iW:0<δ)(hl:0<l)
  (cY:q5+δ≤r^2)
  (eu:(max ξ (beta m i (D-2)))^2*d6 M≤p*δ^2)
  (hZ:∀x:aa V i,∀v:(Fin 1→V)→ℝ,aD aA x v→
    d4 (block (a2 i (ah _) M) (a4 x)) v≤q5*ai.sq v)
  (Bl:∀Q:ay V m,(∑z:V,M (Q,af.bF z,af.bF z))≤B)
  (sP:i<Fi V):
  ∃a:aa V i→(Fin 1→V)→ℝ,
   av (fun y:aa V (i+1)=>a (left y) (right y))≤
    p+(l*B/((Fi V-i:ℕ):ℝ)+(r*Real.sqrt (Fi V))^2/l)∧
   ∀f:aa V i→(Fin 1→V)→ℝ,cb.aY (aD aA) f→
    (∀x z, |f x z| ≤1)→∀x z, |(W.bg^[2] f) x z| ≤a x z:=by
 let c:=(Fi (aa V i):ℝ)⁻¹
 have hc:0≤c:=by unfold c;positivity
 have ks:(∑_x:aa V i,c)=1:=by
  have hp:0<Fi (aa V i):=by
   rw[a1,Nat.descFactorial_pos]
   exact sP.le
  unfold c
  rw[sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
 let gP:=J.b9 (fun g=>a3 (Fin 1) (w g))
 let E:=a2 i (aE σ) M
 let Z:=fun x:aa V i=>gP x-block E (a4 x)
 have hE:c*∑x,dk (gP x-Z x)≤p*δ^2:=by
  change c*∑x,dk (gP x-(gP x-block E (a4 x)))≤_
  simp only[sub_sub_cancel]
  rw[ip E c ks]
  exact(jJ hi hm (by omega:2*1≤D) hn σ dD bV b0 gv bS M).trans eu
 have hz:∀x v,aD aA x v→d4 (Z x) v≤q5*ai.sq v:=by
  intro x v hv
  apply le_trans _ (hZ x v hv)
  apply le_of_eq
  apply iq x v hv
  intro z t
  simp only[Z,gP,Pi.sub_apply,oW,block,z.injective,t.injective,↓reduceDIte,
   E,et]
  exact sub_sub_cancel (a2 i σ M (a4 x,z,t)) (a2 i (ah _) M (a4 x,z,t))
 let u:=fun g=>a3 (Fin 1) (w g)
 let E:=fun x=>dk (J.b9 u x-Z x)
 let db:=fun x=>δ^2<E x
 let _:DecidablePred db:=fun x=>inferInstanceAs (Decidable (δ^2<E x))
 have h0 (x:aa V i):0≤E x:=sum_nonneg fun _ _=>sum_nonneg fun _ _=>sq_nonneg _
 have a7 (x:aa V i) (hx:¬db x) (v:(Fin 1→V)→ℝ) (hv:aD aA x v):
   ∑t,J.wt x t*ai.sq (J.c6 u x v t)≤r^2*ai.sq v:=by
  change J.aJ u x v≤_
  rw[J.dm]
  have hb:=ig (J.b9 u x-Z x) v δ iW.le (le_of_not_gt hx)
  rw[ld]at hb
  have h:=AC cY
   (show 0≤ai.sq v from sum_nonneg fun _ _=>sq_nonneg _)
  linarith only[hb,h,hz x v hv]
 have dF:=eT W aA w ln mG
 have e4 (F:aa V i→(Fin 1→V)→ℝ) (A:ℝ)
   (hF:cb.aY (aD aA) F)
   (hA:∀y,ai.sq (F y)≤A^2) (x:aa V i) (hx:¬db x):
   ai.sq (W.bg F x)≤(r*A)^2:=by
  apply jE (J.wt x) (J.c6 u x (W.bg F x)) (fun t=>F (J.Y x t))
   _ r A (J.eh x) (J.nO x)
  ·simpa only[ai.sq,pow_two]using J.a8 u mG x F (W.bg F x)
  ·exact a7 x hx _ (dF F hF x)
  ·exact fun _=>hA _
 let d (x:aa V i) (z:Fin 1→V):=J.b9 u x z z
 let b (x:aa V i):ℝ:=if db x then 1 else 0
 let R:=(r*Real.sqrt (Fi V))^2
 refine⟨fun x z=>W.ft b x+(l*d x z+R/l),?_,?_⟩
 ·have v8 (x:aa V i):(∑z:V,d x (fun _=>z))≤B:=by
   refine le_trans ?_ (na hi hm ⟨σ,dD,bV⟩ M Bl x)
   exact le_of_eq (sum_congr rfl fun z _=>oW x (af.bF z) (af.bF z))
  rw[qA,rg sP]
  refine add_le_add ?_ (bj sP d hl.le (fun x z=>eM J u x z) v8)
  rw[av,W.q0]
  exact f4 hc iW E h0 hE
 ·intro f hf eR x z
  refine two J u mG hl eR db (sq_nonneg _) ?_ x z
  refine e4 f (Real.sqrt (Fi V)) hf ?_
  intro y
  rw[Real.sq_sqrt (by positivity)]
  simpa only[pow_one]using bX.ir (eR y)
variable{S:Fn (Eu V)}{W F:ℕ}
lemma sF(hs:∀g∈S,g⁻¹∈S)
  (hF:∀g∈aw S (2*W),g≠1→(ar g).card≤F)
  (hi:i≤ m)(hm:m≤Fi V)(hn:2≤Fi V-i)
  (hd:2≤D)(hD:D≤Fi V)
  (σ:au V)(b0:∀g,σ.w g⁻¹=σ.w g)(bS:bz.bP D σ.w)
  (p δ r:ℝ)(iW:0<δ)
  (cY:fB S W m i F+δ≤r^2)
  (eu:(max (2*AB (-10*D)) (bb.beta m i (D-2)))^2*
    ((F:ℝ)+(Fi V:ℝ)^((1:ℝ)+m-aq S W))≤p*δ^2)
  (l:ℝ)(hl:0<l):
  let n:=Fi V
  let B:=(F:ℝ)+(n:ℝ)^((1:ℝ)+m-aq S W)
  eW (c0 S W σ 2) (i+1)≤eW (c0 S W σ 2) i+
   (p+(l*B/((n-i:ℕ):ℝ)+(r*Real.sqrt n)^2/l)):=by
 intro n B
 let u:=aI.a0 (a5 S W m) (ah _)
 have hu (P:ay V m) (l:aa V m) (b:↥(aw S W)):0≤u P l b:=by
  unfold u aI.a0 ah
  split<;>positivity
 have h1 (P:ay V m) (b:↥(aw S W)):
   ∑l,u P l b=ah _ b:=by simp[u,aI.a0]
 have ni (P:ay V m) (l:aa V m) (b c:↥(aw S W))
   (hb:u P l b≠0) (hc:u P l c≠0):
   ∀v∈P.val,a6 S W b v=a6 S W c v:=by
  have he (d:↥(aw S W)) (gQ:u P l d≠0):a5 S W m P d=l:=by
   by_contra hh
   simp[u,aI.a0,hh]at gQ
  exact j3 S W m P b c ((he b hb).trans (he c hc).symm)
 let J:=aX.ta i m 1 hi hm (a6 S W) σ.w (ah _) σ.aK σ.bH
  (fun _=>inv_nonneg.mpr (AP _)) aR u hu h1 ni
 have he:=(AE (jb hs (by omega) hm hF)
   (sq_nonneg _)).trans eu
 have sP:i<Fi V:=by omega
 obtain⟨a,uY,ez⟩:=pT hi hm hd hD σ.w σ.aK σ.bH b0
  (by positivity:0≤2*AB (-10*D)) (bz.lB σ.w b0 bS)
  (M S W m 1) _ J (aX.jN (a6 S W)) (fun _ _ _=>rfl) (fun _ _=>rfl)
  (eL.jO (a6 S W) σ.w u J rfl) p δ _ r l B
  iW hl cY he (j8 hs hF hi hm hn) (fun Q=>o7 Q hs (by omega) hF) sP
 have ha:qY (c0 S W σ 2) i a:=by
  intro f hf eR x z
  rw[og]
  exact ez f hf eR x z
 exact(ha.ti sP).trans (add_le_add le_rfl uY)
end
end aH.gM
end
end ag
end
section
namespace ag
section
namespace aH.xH
open Real tY
noncomputable section
structure t4(n:ℕ)(N:ℝ)where
 L:ℝ
 r:ℕ
 u:ℝ
 pU:ℝ
 uN:ℕ→ℝ
 y3:L=rq n
 cZ:10^16≤L
 len:(r:ℝ)+1≤2*L
 Bm:100*L≤N
 zG:0<u
 x2:u≤1/10^6
 y4:(r:ℝ)*u≤1/10^6
 lr:u*N=100*L
 Bn:∀j,20*N*xA n+2*N*uN j≤u*uN (j+1)
 x3:∀j,0≤uN j
 rf:uN (2*r)≤1/10^6
 zH:0<pU
 x4:u*pU≤1/10^6
 zI:pU*(1/10)^r≤1/10^6
 bC:4*N≤(rq n)^2*pU
variable{n:ℕ}{N:ℝ}
namespace t4
variable(c:t4 n N)
def a(j:ℕ):ℝ:=1+3*j*c.u+3/10^6*(1-(1/10)^j)
def b(j:ℕ):ℝ:=1/10000+c.pU*(1/10)^j
end t4
end
end aH.xH
end
section
namespace aH.dz
open ct Real Equiv Finset af aB aj al
noncomputable section
def mw(L:ℝ):=AB ((rq L)^2)
lemma dR{L:ℝ}(hl:0<L)(ha:100000≤rq L):
  10^8*(rq L)^2≤L:=by
 let a:=rq L
 change 100000≤a at ha
 have hp:0<a:=by linarith only[ha]
 calc
  _≤(a/6)^6:=by
   have h:=AC (pow_le_pow_left₀ (by norm_num) ha 4) (sq_nonneg a)
   change 10^8*a^2≤_
   linarith only[h,sq_nonneg a]
  _≤AB (a/6)^6:=pow_le_pow_left₀ (by positivity) (by linarith only[add_one_le_exp (a/6)]) _
  _=L:=by rw[←exp_nat_mul,show(↑(6:ℕ):ℝ)*(a/6)=rq L by unfold a;push_cast;ring,exp_log hl]
lemma oH{L:ℝ}(hl:0<L)(ha:100000≤rq L):
  (rq L)^2≤L:=by
 linarith only[dR hl ha,sq_nonneg (rq L)]
lemma iJ(n:ℕ)(hn:0<(n:ℝ))(hl:0<rq n)(ha:100000≤rq (rq n)):
  rq n^20≤ mw (rq n)∧mw (rq n)≤(n:ℝ)^((999:ℝ)/1000):=by
 unfold mw
 constructor
 ·rw[←log_le_iff_le_exp (by positivity),log_pow,Nat.cast_ofNat]
  nlinarith only[ha]
 rw[rpow_def_of_pos hn,exp_le_exp]
 linarith only[dR hl ha,hl]
variable{V:Type}[Ft V][De V]{S:Fn (Eu V)}{W D:ℕ}{H:ℝ}
def wx(S:Fn (Eu V))(W:ℕ):=
 let L:=rq (Fi V)
 ∀g∈aw S (dh W L 32),g≠1→((ar g).card:ℝ)≤ mw L
lemma sG(h:¬wx S W)(hc:oC S (dh W (rq (Fi V)) 32)):
  let n:=Fi V
  let L:=rq n
  ∃w∈aw S (dh W L 32),mw L≤((ar w).card:ℝ)∧
   ((ar w).card:ℝ)≤(n:ℝ)^((999:ℝ)/1000)∧
   ∀g∈aw S (dh W L 32),g≠1→((ar g).card:ℝ)≤(ar w).card:=by
 classical
 intro n L
 change¬(∀g∈aw S (dh W L 32),g≠1→((ar g).card:ℝ)≤ mw L)at h
 push Not at h
 obtain⟨g,hg,he,qE⟩:=h
 let E:=(aw S (dh W L 32)).erase 1
 have hm:g∈E:=mem_erase.mpr ⟨he,hg⟩
 obtain⟨w,hw,sC⟩:=E.exists_max_image (fun y=>((ar y).card:ℝ)) ⟨g,hm⟩
 obtain⟨dA,hb⟩:=mem_erase.mp hw
 exact⟨w,hb,qE.le.trans (sC g hm),hc _ hb dA,
  fun y hy y5=>sC y (mem_erase.mpr ⟨y5,hy⟩)⟩
lemma kW(W:ℕ){L:ℝ}(hl:100000000≤L){a:ℕ}(ha:0<a):
  2*W≤dh W L a:=by
 simpa only[dh,pow_zero,mul_one]using cB W hl (by decide:2≤100000000) ha
lemma y6(h:dy S)(hH:10^30≤H)(hT:H*rq (Fi V)≤aq S W)
  (ht:aq S W≤5*rq (Fi V)^4)
  (uM:bY S (dh W (rq (Fi V)) 100))
  (hr:aB.cW S (dh W (rq (Fi V)) 10) ⌊(1-dB)*aq S W⌋₊)
  (hc:¬wx S W):
  let n:=Fi V
  let L:=rq n
  (1/10^22)*(rq L*rq L)≤(rq (aq S (dh W L 100))-rq (aq S W))*L∨
    kh S (dh W L 40) H (19*rq L):=by
 intro n L
 let T:=aq S W
 have hL:100000000≤L:=h.cZ
 have ha:100000≤rq L:=h.pP
 have hl:0<L:=h.uL
 have hn:0<(n:ℝ):=Nat.cast_pos.mpr ((by decide:0<9).trans_le h.gL)
 have hb:10^30*L≤T:=(AC hH hl.le).trans hT
 have hp:0<T:=by linarith only[hb,hl]
 have vj:rq L*rq L≤L:=by rw[←sq];exact oH hl ha
 have u4:0≤rq L*rq L:=by rw[←sq];exact sq_nonneg _
 have ru {x:ℝ} (hx:19*rq L≤x) (hd:kh S (dh W L 40) H x):
   kh S (dh W L 40) H (19*rq L):=by
  obtain⟨Y,P,hy,gT,e3,hh⟩:=hd
  exact⟨Y,P,hy,gT,hx.trans e3,hh⟩
 by_cases d0:oC S (dh W L 32)
 swap
 ·rcases pD h.symm hL hH hT (ht.trans (cU n hL).2.1) uM hr d0 with hu|hd
  ·left
   apply gI hl hp u4 vj
   refine le_trans ?_ (AC hu hl.le)
   linarith only[AE vj hp.le]
  ·exact Or.inr (ru (cU n hL).2.2 hd)
 obtain⟨w,hw,e3,tD,hf⟩:=sG hc d0
 let F:ℝ:=(ar w).card
 have hF:L^20≤F:=(iJ n hn hl ha).1.trans e3
 have sS:100000*L≤T:=by linarith only[hb,hl]
 obtain⟨_,hk,hu,d2,_⟩:=gn n T F hL hb ht hF tD
 obtain⟨σ,dD,hi,bS⟩:=hr
 obtain⟨R,u,hR,Bo,qG⟩:=mP h.symm (tL uM (jt W _ hL)) hL sS ht
  rfl hF tD (fun g hg=>hf g (aF (kW W hL (by decide:0<32)) hg)) dD hi bS
 have qs:=oB hL (by norm_num:(1010:ℝ)≤10^7) (by decide:5≤6) hR
 have aW:(rq L)^2≤rq F:=(le_log_iff_exp_le ((exp_pos _).trans_le e3)).mpr e3
 have ec:19*rq L≤(rq L)^2/2:=by nlinarith only[ha]
 have xI:(rq L)^2/2≤(9999/10000:ℝ)*rq F:=by
  linarith only[aW,sq_nonneg (rq L)]
 rcases md h.symm w (aF (eD W hL (by decide:32≤40)) hw)
   hL hH hT (by linarith only[ec,ha]:10≤(log L)^2/2) xI tD hk hu d2
   (by
     intro p q
     obtain⟨g,hg,yV⟩:=l7 Bo qG p q
     exact⟨g,aF (qs.trans (eD W hL (by decide))) hg,yV⟩)with hg|hd
 ·left
  apply gI hl hp u4 vj
  change T*L+_≤rq (aw S (dh W L 100)).card/L*L
  rw[div_mul_cancel₀ _ hl.ne']
  refine le_trans ?_ (hg.trans (eY S (cB W hL (by decide) (by decide))))
  linarith only[mul_nonneg hp.le u4]
 ·exact Or.inr (ru ec hd)
end
end aH.dz
end
section
namespace sH
open Real Finset Equiv ck af
noncomputable section
variable{V:Type}[Ft V][De V]{C:Fn (Eu V)}{X:Fn V}{p:au V}{b:ℕ}{α:ℝ}{u:V→V→ℝ}
def zJ(X:Fn V)(s:V→ℝ)(a:V):=
 AB (5-s a)+∑x∈X.erase a,AB (rq (Fi V)*(s x-5))
end
end sH
end
end ag
namespace ag
section
namespace aH.dz
open Real ct Equiv Finset af al aj aB
noncomputable section
lemma uO{t U:ℕ}{L:ℝ}(h:(4*(t+1):ℝ)≤L^12):
  4*U≤⌊(U:ℝ)*L^12⌋₊∧2*(2*U*t)≤⌊(U:ℝ)*L^12⌋₊:=by
 have hh:4*U*(t+1)≤⌊(U:ℝ)*L^12⌋₊:=by
  apply Nat.le_floor
  push_cast
  exact le_trans (by apply le_of_eq;ring) (AE h (AP U))
 rw[Nat.mul_add,Nat.mul_one]at hh
 rw[show 2*(2*U*t)=4*U*t by ring]
 omega
lemma lG(n:ℕ)(hL:100000000≤rq n)(ha:100000≤rq (rq n)):
  let L:=rq n
  let t:=⌊L/2000⌋₊
  mw L<(2:ℝ)^t∧((2:ℝ)^t)^2*mw L<n:=by
 intro L t
 have hn:0<(n:ℝ):=Nat.cast_pos.mpr ((by decide:0<2).trans_le (aB.iz n hL))
 change 100000000≤L at hL
 have hl:0<L:=by linarith only[hL]
 have vj:=dR hl ha
 have Bp:(1:ℝ)/2≤rq 2:=by
  linarith only[one_sub_inv_le_log_of_pos (show(0:ℝ)<2 by norm_num)]
 have yb:rq (2:ℝ)≤1:=by
  linarith only[log_le_sub_one_of_pos (show(0:ℝ)<2 by norm_num)]
 have e3:L/2000<(t:ℝ)+1:=Nat.lt_floor_add_one _
 have tD:(t:ℝ)≤L/2000:=Nat.floor_le (by positivity)
 unfold mw
 constructor
 ·rw[←lt_log_iff_exp_lt (by positivity),log_pow]
  linarith only[AE Bp (AP t),hL,e3,vj]
 rw[←log_lt_log_iff (by positivity) hn,log_mul (by positivity) (by positivity),
  log_pow,log_pow,log_exp,Nat.cast_ofNat]
 change 2*((t:ℝ)*rq 2)+(rq L)^2<L
 linarith only[AE yb (AP t),hL,tD,vj]
def mo(T L:ℝ):=⌊T-1⌋₊-⌈10000*rq (L^20)⌉₊-2
variable{V:Type}[Ft V][De V]{S:Fn (Eu V)}{W:ℕ}
lemma v9(h:dy S)(hb:10^30*rq (Fi V)≤aq S W)
  (ht:aq S W≤5*rq (Fi V)^4)(hf:wx S W)
  (p:ck.au V)(hp:p.ax S (4*W))
  (he:dC.eW p (mo (aq S W) (rq (Fi V)))≤1/16):
  let L:=rq (Fi V)
  let T:=aq S W
  T*L+1/10^8*T*rq L≤rq (aw S (10*(4*W))).card:=by
 intro L T
 let n:=Fi V
 let j:=mo T L
 let t:=⌊L/2000⌋₊
 have hL:100000000≤L:=h.cZ
 have hn:=aB.iz n hL
 obtain⟨_,_,_,_,_,hl,hu,eu⟩:=gn n T (L^20) hL hb ht le_rfl (su _ hL)
 obtain⟨wk,ka,hN,_,_,hR,_⟩:=dv.pb _ j hn hL hl hu
 obtain⟨e3,ri⟩:=lG n hL h.pP
 have hj:j≤n:=by
  refine Nat.cast_le (α:=ℝ) |>.mp (le_trans ?_ (gJ S W h.gL))
  have os:j≤⌊T-1⌋₊:=(Nat.sub_le _ _).trans (Nat.sub_le _ _)
  change 10^30*L≤T at hb
  exact(Nat.cast_le.mpr os).trans
   ((Nat.floor_le (by linarith only[hb,hL]:0≤T-1)).trans (by linarith only))
 have hy:∃x:aa V j,dC.ji p x<1/2:=by
  by_contra! hh
  have hz:=dC.kR hh
  have hc:(Fi (aa V j):ℝ)≠0:=by
   rw[a1]
   exact(Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hj)).ne'
  change dC.av (fun _:aa V j=>1/2)≤dC.eW p j at hz
  have ov:=hz.trans he
  rw[dC.av,sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ hc]at ov
  norm_num at ov
 obtain⟨x,hx⟩:=hy
 have y7:2*(2*(4*W)*t)≤dh W L 32:=by
  refine(uO (U:=4*W) hR).2.trans ?_
  have hw:4*W≤dh W L 20:=by
   simpa only[dh,pow_zero,mul_one]using
    cB W hL (by decide:4≤100000000) (by decide:0<20)
  exact(Nat.floor_mono (AC (Nat.cast_le.mpr hw)
   (by positivity:0≤L^12))).trans (sn W 20 hL)
 obtain⟨C,hC,hc,hB⟩:=xB.mV h.symm x (cX.pg hp x hx) t ka wk
  (fun g hg=>hf g (aF y7 hg)) (exp_pos _).le e3 ri
 exact(eu rfl).trans (dv.qD _ _ C _ hn hL hl hu hC hc hB)
end
end aH.dz
end
section
namespace aH.dz
open ct Real Equiv af aB aj al
noncomputable section
variable{V:Type}[Ft V][De V]{S:Fn (Eu V)}{W D:ℕ}{H:ℝ}
def wa:Prop:=
 ∀{V:Type} [Ft V] [De V] (S:Fn (Eu V)) (W D:ℕ),
  let L:=rq (Fi V)
  let T:=aq S W
  dy S→1≤W→10^30*L≤T→T≤5*L^4→
  D≤Fi V→(T-D)*L≤T*(rq L)^2→aB.cW S W D→
  bY S W→wx S W→
  T*L+1/10^8*T*rq L≤rq (aw S (10*(4*W))).card
def cn(S:Fn (Eu V))(W D:ℕ):Prop:=
 let n:=Fi V
 b5 n≤D∧(D:ℝ)≤5*rq n^4∧aB.cW S W D
def iH(S:Fn (Eu V))(H:ℝ)(W:ℕ):Prop:=
 let n:=Fi V
 jB S (2*W)∨4*(d3 n:ℝ)≤aq S W∨kh S W H (19*rq (rq n))
def t5 (S : Fn (Eu V)) (H : ℝ) (W D : ℕ) : Prop :=
 let L:=rq (Fi V)
 (∃U:ℕ,W≤U∧rq U≤rq W+200*rq L∧iH S H U)∨
   ∃(U e:ℕ) (b:ℝ),W<U∧b≤rq L∧rq U≤rq W+200*b∧cn S U e∧
    (1/10^22)*(b*rq L)≤
        (rq (aq S U)+rq e-(rq (aq S W)+rq D))*L
lemma uP(t6:wa)(h:dy S)(hw:1≤W)
  (hH:10^30≤H)(hT:H*rq (Fi V)≤aq S W)
  (hg:cn S W D)(hn:¬iH S H W):t5 S H W D:=by
 let n:=Fi V
 let L:=rq n
 let T:=aq S W
 let U:=dh W L 100
 let J:=⌊(1-dB)*T⌋₊
 have hL:100000000≤L:=h.cZ
 have ha:100000≤rq L:=h.pP
 have hl:0<L:=h.uL
 have vc:1≤(n:ℝ):=by exact_mod_cast((by decide:1≤9).trans h.gL)
 have hb:10^30*L≤T:=(AC hH hl.le).trans hT
 have hp:0<T:=by linarith only[hb,hl]
 obtain⟨vi,vZ,hr⟩:=hg
 obtain⟨hm,wj,_⟩:=cU n hL
 have ht:T≤5*L^4:=
  (le_of_not_ge (fun hh=>hn (Or.inr (Or.inl hh)))).trans hm
 have ve:D≤n:=Nat.cast_le.mp (((vZ.trans wj).trans
  (rpow_le_rpow_of_exponent_le vc (by norm_num:(1:ℝ)/10000≤1))).trans_eq (rpow_one _))
 have hd:(100/aU)*rq (Fi V)≤D:=
  (show(100/aU)*rq n≤(b5 n:ℝ)from Nat.le_ceil _).trans (Nat.cast_le.mpr vi)
 have zK:0<(D:ℝ):=hl.trans_le ((gr h).1.trans (Nat.cast_le.mpr vi))
 have wy:W<U:=by have:=kW W hL (by decide:0<100);unfold U;omega
 have t7:rq U≤rq W+200*rq L:=mc _ _ _ hw (by decide) hL
 by_cases a7:jB S (2*U)
 ·exact Or.inl ⟨U,wy.le,t7,Or.inl a7⟩
 have uM:bY S U:=by
  intro g hg dA
  by_contra! kq
  apply a7
  refine⟨g,hg,dA,?_⟩
  rwa[show g.support=Finset.univ.filter (fun x=>g x≠x) by ext;simp]
 have wv:=tL uM wy.le
 by_cases t8:wx S W∧(T-D)*L≤T*(rq L)^2
 ·have hv:=t6 S W D h hw hb ht ve t8.2 hr wv t8.1
  let X:=10*(4*W)
  have hx:W<X:=by unfold X;omega
  have cM:rq X≤rq W+200*(1:ℝ):=by
   have tG:=log_le_log (Nat.cast_pos.mpr (hw.trans hx.le):0<(X:ℝ))
    (Nat.cast_le.mpr (show X≤4000000*W by unfold X;omega))
   linarith only[tG,g9 W hw]
  refine Or.inr ⟨X,D,1,hx,by linarith only[ha],cM,
   ⟨vi,vZ,hr.fi hx.le le_rfl ve⟩,?_⟩
  rw[add_sub_add_right_eq_sub,one_mul]
  refine gI hl hp (by linarith only[ha]) (by linarith only[log_le_sub_one_of_pos hl]) ?_
  change T*L+_≤rq (aw S X).card/L*L
  rw[div_mul_cancel₀ _ hl.ne']
  change T*L+_≤rq (aw S X).card at hv
  refine le_trans ?_ hv
  linarith only[mul_nonneg hp.le (by linarith only[ha]:0≤log L)]
 have nJ (e:ℕ) (he:D≤e) (Bq:(e:ℝ)≤T) (y8:aB.cW S U e)
   (wg:1/10^22*(rq L)^2≤(rq e-rq D)*L):t5 S H W D:=by
  refine Or.inr ⟨U,e,rq L,wy,le_rfl,t7,⟨vi.trans he,Bq.trans ht,y8⟩,?_⟩
  have pZ:=AC
   (log_le_log hp (gm S hL wy.le)) hl.le
  change(1/10^22)*(rq L*rq L)≤(rq (aq S U)+rq e-(rq T+rq D))*L
  linarith only[pZ,wg]
 have hJ:(J:ℝ)≤(1-dB)*T:=Nat.floor_le (mul_nonneg (by norm_num[dB]) hp.le)
 have zL:=hJ.trans (mul_le_of_le_one_left hp.le (by norm_num[dB]))
 have d0:=(zL.trans (ht.trans wj)).trans
  (rpow_le_rpow_of_exponent_le vc (by norm_num:(1:ℝ)/10000≤1/1000))
 rcases mb h.symm wv hL hd ve hJ d0 hr with⟨e,he,Bs,cG,y8⟩ | ⟨rt,_⟩
 ·have jI:=(Nat.cast_le.mpr Bs).trans zL
  have Bt:=Nat.cast_le.mp (jI.trans (gJ S W h.gL))
  exact nJ e he.le jI (y8.fi (eD W hL (by decide:10≤100)) le_rfl Bt)
   (by linarith only[AC cG hl.le,oH hl ha])
 by_cases y9:wx S W
 swap
 ·rcases y6 h hH hT ht uM rt y9 with hh|hc
  ·exact Or.inr ⟨U,D,rq L,wy,le_rfl,t7,⟨vi,vZ,hr.fi wy.le le_rfl ve⟩,by
    rw[add_sub_add_right_eq_sub];exact hh⟩
  ·exact Or.inl ⟨_,jt W _ hL,mc W _ _ hw (by decide) hL,Or.inr (Or.inr hc)⟩
 have xJ:T*(rq L)^2≤(T-D)*L:=le_of_not_ge (fun he=>t8 ⟨y9,he⟩)
 let k:=⌊T-1⌋₊-⌈10000*rq (mw L)⌉₊
 have xX:(k:ℝ)≤T:=
  (Nat.cast_le.mpr (show k≤⌊T-1⌋₊from Nat.sub_le _ _)).trans
    ((Nat.floor_le (by linarith only[hb,hL]:0≤T-1)).trans (by linarith only))
 obtain⟨hF,hf⟩:=iJ n (zero_lt_one.trans_le vc) hl ha
 obtain⟨_,_,_,d2,_⟩:=gn n T _ hL hb ht hF hf
 change(T-(k:ℝ))*L≤1/10^8*k*rq (AB ((rq L)^2))at d2
 rw[log_exp]at d2
 have Bu:(D:ℝ)≤T:=by
  apply(mul_le_mul_iff_left₀ hl).mp
  linarith only[xJ,mul_nonneg hp.le (sq_nonneg (rq L))]
 have pB:D*L+1/10^10*D*((rq L)^2)≤k*L:=by
  linarith only[d2,xJ,AC Bu (sq_nonneg (rq L)),
   AC xX (sq_nonneg (rq L)),mul_nonneg hp.le (sq_nonneg (rq L))]
 have Bv:D≤k:=by
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply(mul_le_mul_iff_left₀ hl).mp
  linarith only[pB,mul_nonneg zK.le (sq_nonneg (rq L))]
 obtain⟨σ,dD,hi,bS⟩:=rt
 have hk:=pR h.symm wv hL (by change 100000*L≤T;linarith only[hb,hl]) ht
  rfl hF hf (fun g hg=>y9 g (aF (kW W hL (by decide:0<32)) hg)) dD hi bS
 exact nJ k Bv xX hk (gI hl zK (sq_nonneg _) (oH hl ha) pB)
end
end aH.dz
end
end ag
end
section
namespace ag
namespace Br
open Finset Real Equiv af ck aj aH.ct aB
open scoped Pointwise
lemma jC{V:Type*}[Ft V][De V](S:Fn (Eu V))(W:ℕ):
  aw S W=(insert 1 S)^W:=by
 ext g
 rw[cD]
 constructor
 ·rintro⟨l,hl,hW,rfl⟩
  refine Finset.pow_subset_pow_right (Finset.mem_insert_self 1 S) hW ?_
  clear hW
  induction l with
  | nil=>simp
  | cons a l ih=>
   rw[List.prod_cons,List.length_cons,pow_succ']
   exact Finset.mul_mem_mul (Finset.mem_insert_of_mem (hl a (by simp)))
    (ih fun b hb=>hl b (by simp[hb]))
 ·intro h
  induction W generalizing g with
  | zero=>exact⟨[],by simp,by simp,by simpa[eq_comm]using h⟩
  | succ W ih=>
   rw[pow_succ',Finset.mem_mul]at h
   obtain⟨a,ha,b,hb,rfl⟩:=h
   obtain⟨l,h1,h2,rfl⟩:=ih b hb
   rcases Finset.mem_insert.mp ha with rfl | ha
   ·exact⟨l,h1,by omega,by simp⟩
   ·exact⟨a::l,by simpa[ha]using h1,by simpa using h2,by simp⟩
lemma sI{V:Type*}[Ft V]{D:ℕ}(g:Eu V)(x y:Fin D↪V):
  ab D g x=y↔∀i,g (x i)=y i:=
 ⟨fun h i=>by rw[←h];rfl,fun h=>by ext i;exact h i⟩
lemma uQ{V:Type*}[Ft V][De V]{D:ℕ}(w:Eu V→ℝ)
  (x y:Fin D↪V):(∑g,if ab D g x=y then w g else 0)=
    ∑g,if∀i,g (x i)=y i then w g else 0:=
 Finset.sum_congr rfl fun g _=>by simp only[sI]
lemma bT{V:Type*}[Ft V][De V]{D:ℕ}(w:Eu V→ℝ):
  bz.bP D w↔∀x:Fin D↪V,∑y:Fin D↪V,
   |(∑ g, if ∀ i, g (x i) = y i then w g else 0) - 1 / Fi (Fin D ↪ V)| ≤
     2*AB (-10*D):=by
 unfold bz.bP
 refine forall_congr' fun x=> ?_
 simp only[uQ,one_div]
 rw[div_le_iff₀ two_pos,mul_comm (AB _)]
lemma nK{V:Type*}[Ft V][De V](S:Fn (Eu V))(W D:ℕ):
  aB.cW S W D↔∃w:Eu V→ℝ,
   (∀g,0≤w g∧w g⁻¹=w g∧(w g≠0→ g∈(insert 1 S)^W))∧∑g,w g=1∧
   ∀x:Fin D↪V,∑y:Fin D↪V,
    |(∑ g, if ∀ i, g (x i) = y i then w g else 0) - 1 / Fi (Fin D ↪ V)| ≤
      2*AB (-10*D):=by
 constructor
 ·rintro⟨p,h1,h2,h3⟩
  exact⟨p.w,fun g=>⟨p.aK g,h2 g,fun h=>jC S W▸h1 g h⟩,p.bH,
   (bT _).mp h3⟩
 ·rintro⟨w,h1,h2,h3⟩
  exact⟨⟨w,fun g=>(h1 g).1,h2⟩,fun g h=>jC S W▸(h1 g).2.2 h,
   fun g=>(h1 g).2.1,(bT _).mpr h3⟩
lemma sJ{V:Type}[Ft V][De V](S:Fn (Eu V))(W:ℕ):
  aH.jB S W↔
   ∃g∈(insert 1 S)^W,g≠1∧100*#g.support≤51*Fi V:=by
 rw[←jC];rfl
lemma fK{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{W:ℕ}{a:ℝ}
  (h:0<rq (Fi V)):
  a≤aq S W↔a*rq (Fi V)≤rq #((insert 1 S)^W):=by
 rw[←jC,aq,le_div_iff₀ h]
lemma uR(n:ℕ):b5 n=⌈10^19*rq n⌉₊:=by
 unfold b5
 congr 2
 norm_num[aU,dB]
lemma mq{V:Type*}[Ft V][De V]{S:Fn (Eu V)}{W:ℕ}:
  cP.d9 S W↔∀g∈alternatingGroup V,g∈(insert 1 S)^W:=by
 rw[←jC];rfl
lemma ko{n:ℕ}(hn:1≤n)(C:ℕ):AB (C*rq n)=(n:ℝ)^C:=by
 rw[←log_pow,exp_log (by positivity)]
lemma sK{n R W C:ℕ}(hn:1≤n)(hR:1≤R)(hW:1≤W)(h:W≤R*n^C):
  rq W≤rq R+C*rq n:=by
 rw[←log_pow,←log_mul (by positivity) (by positivity)]
 exact log_le_log (by positivity) (by exact_mod_cast h)
end Br
end ag
end
section
namespace ag
section
namespace aH.dz
open Real
lemma t9{a:ℝ}(ha:100000≤a):
  2*a^2≤AB (a/2):=by
 have hp:0<a:=by linarith only[ha]
 calc
  _≤(a/8)^4:=by
   have h:=AC (pow_le_pow_left₀ (by norm_num) ha 2) (sq_nonneg a)
   linarith only[h,sq_nonneg a]
  _≤AB (a/8)^4:=pow_le_pow_left₀ (by positivity) (by linarith only[add_one_le_exp (a/8)]) _
  _=_:=by rw[←exp_nat_mul,show(↑(4:ℕ):ℝ)*(a/8)=a/2 by push_cast;ring]
variable{L T:ℝ}{m D i:ℕ}
lemma gu(hL:100000000≤L)(ha:100000≤rq L)
  (hT:10^30*L≤T)(hd:(T-D)*L≤T*(rq L)^2):
  2≤D∧L≤(D:ℝ):=by
 have hl:0<L:=by linarith only[hL]
 have hp:0<T:=by linarith only[hT,hl]
 have hx:(rq L)^2≤L/2:=by
  linarith only[dR hl ha,hl]
 have hh:=hd.trans (AE hx hp.le)
 have ov:T/2≤(D:ℝ):=
  (mul_le_mul_iff_left₀ hl).mp (by linarith only[hh])
 exact⟨by exact_mod_cast(show(2:ℝ)≤D by linarith only[hT,hL,ov]),
  by linarith only[hT,hL,ov]⟩
lemma xK (hL : 100000000 ≤ L) (ha : 100000 ≤ rq L)
  (hT:10^30*L≤T)(hd:(T-D)*L≤T*(rq L)^2)
  (hm:m=⌊T-1⌋₊)(hi:i< mo T L):
  (max (2*AB (-10*D)) (bb.beta m i (D-2)))^2≤1/(mw L)^13:=by
 have hl:0<L:=by linarith only[hL]
 have mv:0≤rq L:=by linarith only[ha]
 obtain⟨gQ,Bw⟩:=gu hL ha hT hd
 have pZ:(m:ℝ)≤T-1:=by rw[hm];exact Nat.floor_le (by linarith only[hL,hT])
 have zM:T-1<(m:ℝ)+1:=by rw[hm];exact Nat.lt_floor_add_one _
 have zN:0<(m:ℝ):=by linarith only[zM,hT,hL]
 have cG:200000*rq L≤((m-i:ℕ):ℝ):=by
  unfold mo at hi
  rw[←hm,log_pow,Nat.cast_ofNat]at hi
  rw[show(200000:ℝ)*rq L=10000*(20*rq L) by ring]
  exact(Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
 have eZ:1/(mw L)^13=AB (-(13*(rq L)^2)):=by
  unfold mw
  rw[exp_neg,one_div,←exp_nat_mul,Nat.cast_ofNat]
 rw[eZ]
 rcases max_choice (2*AB (-10*D)) (bb.beta m i (D-2))with he|he
 ·rw[he]
  calc
   _≤(AB 1*AB (-10*D))^2:=
    pow_le_pow_left₀ (by positivity)
          (AC (by linarith only[add_one_le_exp 1]) (by positivity)) _
   _≤_:=by
    rw[←exp_add,←exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
    linarith only[Bw,hL,dR hl ha]
 rw[he,bb.nU]
 have dF:max (1-(((D-2+1:ℕ):ℝ))/m) 0≤AB (-(rq L/2)):=by
  refine max_le ?_ (exp_pos _).le
  have yM:((D-2+1:ℕ):ℝ)=(D:ℝ)-1:=by
   rw[Nat.cast_add,Nat.cast_sub gQ]
   push_cast
   ring
  rw[yM]
  calc
   _≤2*(rq L)^2/L:=by
    apply(le_div_iff₀ hl).mpr
    apply(mul_le_mul_iff_right₀ zN).mp
    rw[←mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ zN.ne']
    have hu:T≤2*(m:ℝ):=by linarith only[zM,hT,hL]
    have hx:=AC pZ hl.le
    linarith only[hx,hd,AC hu (sq_nonneg (rq L))]
   _≤AB (rq L/2)/L:=div_le_div_of_nonneg_right (t9 ha) hl.le
   _=_:=by rw[show -(rq L/2)=rq L/2-rq L by ring,exp_sub,exp_log hl]
 refine(pow_le_pow_left₀ (le_max_right _ _) dF _).trans ?_
 rw[←exp_nat_mul,exp_le_exp]
 linarith only[AC cG mv,sq_nonneg (rq L)]
end aH.dz
end
section
namespace aH.dz
open ct Real Equiv af aB
lemma first{H:ℝ}(hH:10^30≤H)(t6:wa):tX H (10^28):=by
 intro V _ _ S n h W hw hT hr
 let L:=rq n
 have hL:100000000≤L:=h.cZ
 have hl:0<L:=h.uL
 obtain⟨hd,hb,_,_⟩:=gr h
 obtain⟨hm,_,_⟩:=cU n hL
 have wq:(b5 n:ℝ)≤5*L^4:=by
  refine le_trans (Nat.cast_le.mpr hb) ?_
  change 4*(d3 n:ℝ)≤5*L^4 at hm
  linarith only[hm,AP (α:=ℝ) (d3 n)]
 have g7:cn S W (b5 n):=⟨le_rfl,wq,hr⟩
 have ue (R:ℕ) (rE:W≤R):=hT.trans (gm S hL rE)
 have bound (R d:ℕ) (rE:W≤R) (hg:cn S R d) (hn:¬iH S H R):
   1≤aq S R∧1≤d∧rq (aq S R)+rq d≤10*rq L:=by
  have ht:aq S R≤5*L^4:=
   (le_of_not_ge (fun hh=>hn (Or.inr (Or.inl hh)))).trans hm
  have bI:1≤aq S R:=
   ((show (1:ℝ) ≤ 10^30*L by linarith only [hL]).trans (AC hH hl.le)).trans
     (ue R rE)
  have bB:(1:ℝ)≤d:=(show(1:ℝ)≤L by linarith only[hL]).trans
   (hd.trans (Nat.cast_le.mpr hg.1))
  have hs:=pS hL (zero_lt_one.trans_le bI) ht
  have nk:=pS hL (zero_lt_one.trans_le bB) hg.2.1
  exact⟨bI,by exact_mod_cast bB,by linarith only[hs,nk]⟩
 obtain⟨R,hR,cM,za⟩:=vX (aq S) (cn S) (iH S H) hL hw g7 bound
  (fun R _ xE=>uP t6 h (hw.trans xE) hH (ue R xE))
 rcases za with hs | ht
 ·have hp:=hw.trans hR
  have hc:=log_le_log (Nat.cast_pos.mpr (show 0<2*R by omega):0<((2*R:ℕ):ℝ))
    (Nat.cast_le.mpr (show 2*R≤4000000*R by omega))
  refine⟨2*R,by omega,?_,Or.inl hs⟩
  change rq _≤rq W+10^28*L
  linarith only[hc,cM,g9 R hp,hL]
 refine⟨R,hR,?_,Or.inr ht⟩
 change rq R≤rq W+10^28*L
 linarith only[cM,hL]
end aH.dz
end
section
namespace aH.dz
open Real
lemma ua(n:ℕ)(hn:0<(n:ℝ))(hL:100000000≤rq n)
  (ha:100000≤rq (rq n)):
  let L:=rq n
  100≤ mw L∧mw L^8≤(n:ℝ)∧5*L^4*(6/mw L)≤1/16:=by
 intro L
 change 100000000≤L at hL
 have hl:0<L:=by linarith only[hL]
 have hu:L^20≤ mw L:=(iJ n hn hl ha).1
 have hp:0< mw L:=exp_pos _
 have h1:1≤L:=by linarith only[hL]
 have h5:L^5≤ mw L:=(pow_le_pow_right₀ h1 (by decide:5≤20)).trans hu
 have h':L^1≤ mw L:=(pow_le_pow_right₀ h1 (by decide:1≤5)).trans h5
 rw[pow_one]at h'
 refine⟨by linarith only[h',hL],?_,?_⟩
 ·rw[←log_le_log_iff (by positivity) hn,log_pow,Nat.cast_ofNat,mw,log_exp]
  change 8*(rq L)^2≤L
  linarith only[dR hl ha,sq_nonneg (rq L)]
 ·rw[←mul_div_assoc,div_le_iff₀ hp]
  rw[pow_succ L 4]at h5
  linarith only[h5,AE hL (by positivity:0≤L^4),
   show 0≤L^4 by positivity]
variable{n i m:ℕ}{F T X:ℝ}
lemma sB{a B N:ℝ}(hn:0<N)(hF:100≤F)(ha:N/2≤a)
  (hb:B≤2*F):
  1/F+((N/F^2)*B/a+(1/F^2*sqrt N)^2/(N/F^2))≤6/F:=by
 have hf:0<F:=by linarith only[hF]
 have mv:0<a:=by linarith only[ha,hn]
 have h1:N/F^2*B/a≤4/F:=calc
  _≤N/F^2*(2*F)/a:=by gcongr
  _≤N/F^2*(2*F)/(N/2):=
   div_le_div_of_nonneg_left (by positivity) (by positivity) ha
  _=_:=by field_simp;ring
 have h2:(1/F^2*sqrt N)^2/(N/F^2)≤1/F:=calc
  _=1/F^2:=by rw[mul_pow,sq_sqrt hn.le];field_simp
  _≤_:=one_div_le_one_div_of_le hf (by nlinarith only[hF])
 calc
  _≤1/F+(4/F+1/F):=add_le_add le_rfl (add_le_add h1 h2)
  _=_:=by ring
lemma zb{a b N:ℝ}(hn:0<N)(hF:100≤F)(hg:F^8≤N)
  (ha:N/3≤a)(hb:b≤2*F):
  b/a+1/N+1/F^5≤(1/F^2)^2:=by
 have hf:0<F:=by linarith only[hF]
 have h1:b/a≤6*F/N:=calc
  _≤2*F/a:=div_le_div_of_nonneg_right hb (by linarith only[ha,hn])
  _≤2*F/(N/3):=div_le_div_of_nonneg_left (by positivity) (by positivity) ha
  _=_:=by ring
 have h2:6*F/N+1/N≤1/F^5:=by
  rw[←add_div,div_le_div_iff₀ hn (by positivity),one_mul]
  refine le_trans ?_ hg
  have hh:6*F+1≤F^3:=by
   have h:=pow_le_pow_right₀ (show 1≤F by linarith only[hF]) (by decide:2≤3)
   nlinarith only[h,hF]
  rw[show F^8=F^3*F^5 by ring]
  exact AC hh (by positivity)
 have h3:1/F^5+1/F^5≤(1/F^2)^2:=by
  rw[←add_div,div_pow,one_pow,←pow_mul,div_le_div_iff₀ (by positivity) (by positivity)]
  rw[show 2*2=4 by rfl]
  linarith only[AC hF (by positivity:0≤F^4),
   show 0≤F^4 by positivity]
 exact(add_le_add (le_trans (add_le_add h1 le_rfl) h2) le_rfl).trans h3
lemma uS(hn:(1000:ℝ)≤n)(hF:100≤F)(hg:F^8≤(n:ℝ))
  (hi:i≤ m)(ud:(m:ℝ)≤49/100*(n:ℝ))(kc:(m:ℝ)≤T-1)
  (hX:X^2≤1/F^13):
  let B:=(⌊F⌋₊:ℝ)+(n:ℝ)^((1:ℝ)+m-T)
  ((((⌊F⌋₊-i:ℕ):ℝ)+1)/(((n-i:ℕ):ℝ)-1)+(n:ℝ)^((m:ℝ)-T)+1/F^5≤(1/F^2)^2)∧
  X^2*B≤1/F*(1/F^5)^2∧
  1/F+((n:ℝ)/F^2*B/((n-i:ℕ):ℝ)+(1/F^2*sqrt n)^2/((n:ℝ)/F^2))≤6/F:=by
 intro B
 have nn:0<(n:ℝ):=by linarith only[hn]
 have sR:1≤(n:ℝ):=by linarith only[hn]
 have hf:0<F:=by linarith only[hF]
 have wb:=(Nat.cast_le.mpr hi).trans ud
 have wg:i≤n:=Nat.cast_le.mp (show(i:ℝ)≤n by linarith only[wb,hn])
 have hB:B≤2*F:=by
  have h:=rpow_le_rpow_of_exponent_le sR
   (show(1:ℝ)+m-T≤0 by linarith only[kc])
  rw[rpow_zero]at h
  unfold B
  linarith only[Nat.floor_le hf.le,h,hF]
 refine⟨?_,?_,sB nn hF (by rw[Nat.cast_sub wg];linarith only[wb,hn]) hB⟩
 ·have hp:=rpow_le_rpow_of_exponent_le sR (show(m:ℝ)-T≤-1 by linarith only[kc])
  rw[rpow_neg_one,←one_div]at hp
  refine le_trans (add_le_add (add_le_add le_rfl hp) le_rfl) (zb nn hF hg ?_ ?_)
  ·rw[Nat.cast_sub wg]
   linarith only[wb,hn]
  have hl:((⌊F⌋₊-i:ℕ):ℝ)≤F:=
   (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le hf.le)
  linarith only[hl,hF]
 ·calc
   _≤1/F^13*F^2:=mul_le_mul hX (hB.trans (by nlinarith only[hF]))
    (by unfold B;positivity) (by positivity)
   _=_:=by field_simp
end aH.dz
end
end ag
namespace ag
section
namespace aH.dz
open Real ct Equiv af aB al ck bf
lemma t6:wa:=by
 intro V _ _ S W D L T h _ hb ht ve hd hr uM hf
 let n:=Fi V
 let F:=mw L
 let j:=mo T L
 let m:=⌊T-1⌋₊
 have hL:100000000≤L:=h.cZ
 have ha:100000≤rq L:=h.pP
 have hn:(1000:ℝ)≤n:=by exact_mod_cast(le_trans (by decide:1000≤10^16) h.iI)
 have vc:0<(n:ℝ):=by linarith only[hn]
 obtain⟨hF,hg,zc⟩:=ua n vc hL ha
 have xj:0<F:=exp_pos _
 have gQ:=(gu hL ha hb hd).1
 have zO:j≤ m:=(Nat.sub_le _ _).trans (Nat.sub_le _ _)
 have kc:(m:ℝ)≤T-1:=Nat.floor_le (by linarith only[hb,hL])
 obtain⟨hm,c1,_,_⟩:=dC.pb h.symm uM (aB.iz n hL)
  (show 2≤T by linarith only[hb,hL]) m rfl
 have h2:2*m≤n:=by
  change(m:ℝ)≤49/100*(n:ℝ)at c1
  exact_mod_cast(show 2*(m:ℝ)≤n by linarith only[c1,hn])
 have b4:∀g∈aw S (2*W),g≠1→(ar g).card≤⌊F⌋₊:=
  fun g kv he=>Nat.le_floor (hf g (aF (kW W hL (by decide:0<32)) kv) he)
 obtain⟨σ,dD,hi,bS⟩:=hr
 let u:=c0 S W σ 2
 have dF (i:ℕ) (uc:i<j):
   dC.eW u (i+1)≤dC.eW u i+6/F:=by
  have p8:=uc.le.trans zO
  have qc:=xK hL ha hb hd (rfl:m=⌊T-1⌋₊) uc
  obtain⟨bI,bB,eG⟩:=uS hn hF hg p8 c1 kc qc
  have wN:2≤Fi V-i:=by change 2≤n-i;omega
  exact(gM.sF h.symm b4 p8 hm wN gQ ve σ hi bS (1/F) (1/F^5)
   (1/F^2) (by positivity) bI bB (n/F^2) (by positivity)).trans (add_le_add le_rfl eG)
 have hu:u.ax S (4*W):=by
  rw[show 4*W=2*(W+W) by omega]
  exact dC.fH dD W 2
 refine v9 h hb ht hf u hu ?_
 have nX (k:ℕ) (hk:k≤j):dC.eW u k≤k*(6/F):=by
  induction k with
  | zero=>
   simp only[dC.eW,dC.av,dC.nt,Finset.sum_const_zero,mul_zero,
    Nat.cast_zero,zero_mul,le_refl]
  | succ i ih=>
   refine(dF i hk).trans ?_
   rw[Nat.cast_succ,add_mul,one_mul]
   exact add_le_add (ih (by omega)) le_rfl
 have hj:(j:ℝ)≤5*L^4:=
  (Nat.cast_le.mpr zO).trans (kc.trans ((sub_le_self T zero_le_one).trans ht))
 exact((nX j le_rfl).trans (AC hj (by positivity))).trans zc
end aH.dz
namespace aH.ct
open Real
lemma pV{H:ℝ}(hH:10^30≤H):tX H (10^28):=
 dz.first hH dz.t6
end aH.ct
end
end ag
end
section
namespace ag
section
namespace cu
open Real Equiv cP af aB aH aH.ct ck
noncomputable section
variable{V:Type}[Ft V][De V]
def ey(n W:ℕ)(C:ℝ):ℕ:=⌊(W:ℝ)*AB (C*rq n)⌋₊
structure xL(S:Fn (Eu V))(U:ℕ):Prop where
 rv:dy S
 uL:1≤U
 wc:4*(d3 (Fi V):ℝ)≤aq S U
 Bx:aB.cW S U (d3 (Fi V))
def j1(C:ℝ)(qZ:ℕ):Prop:=
 ∀{X:Type} [Ft X] [De X] (S:Fn (Eu X)) (U:ℕ),
  qZ≤Fi X→xL S U→d9 S (ey (Fi X) U C)
end
end cu
end
section
namespace cu
open Real Equiv cP af aB aH aH.ct ck aj
noncomputable section
variable{V:Type}[Ft V][De V]{S:Fn (Eu V)}
variable{n R W U k:ℕ}{p:au V}{δ:ℝ}
lemma eQ{A B C:ℝ}(h:dy S)(hw:1≤W)(hr:1≤R)
  (hl:rq R≤rq W+A*rq (Fi V))(hc:A+B≤C):
  ey (Fi V) R B≤ey (Fi V) W C:=by
 apply Nat.floor_mono
 have hp:0<(R:ℝ):=Nat.cast_pos.mpr hr
 have hq:0<(W:ℝ):=Nat.cast_pos.mpr hw
 apply(log_le_log_iff (by positivity) (by positivity)).mp
 rw[log_mul hp.ne' (exp_pos _).ne',log_mul hq.ne' (exp_pos _).ne',log_exp,log_exp]
 linarith only[hl,AC hc h.uL.le]
variable{C D d:ℝ}
end
end cu
end
section
namespace cu
open Real Equiv cP af aB aH aH.ct ck aj
noncomputable section
variable{V:Type}[Ft V][De V]{S:Fn (Eu V)}
variable{n R W U k:ℕ}{p:au V}{δ:ℝ}
variable{m j:ℕ}{d a C ρ:ℝ}
lemma j2(h:dy S)(hw:1≤W)(hs:jB S W):
  d9 S (ey (Fi V) W 400):=by
 obtain⟨g,hg,he,hf⟩:=hs
 have hp:0<(Fi V:ℝ):=Nat.cast_pos.mpr (le_trans (by decide) h.gL)
 apply d9.fi (jA h.symm h.v5 h.iI W hw g hg he hf)
 apply Nat.le_floor
 rw[Nat.cast_mul,Nat.cast_pow]
 have eZ:=Real.exp_nat_mul (rq (Fi V)) 400
 rw[exp_log hp]at eZ
 norm_num at eZ
 rw[eZ]
end
end cu
end
section
namespace cu
open Real Equiv cP af aB aH aH.ct ck aj
noncomputable section
variable{V:Type}[Ft V][De V]{S:Fn (Eu V)}
variable{n R W U k:ℕ}{p:au V}{δ:ℝ}
variable{A H B C D:ℝ}{qZ:ℕ}
def vk(V:Type)[Ft V][De V](H C:ℝ):Prop:=
 ∀(Y:Fn V) (P:Fn (Eu ↥Y)),9≤Y.card→Y.card<Fi V→
  (∀g∈P,g⁻¹∈P)→jv P→H*rq Y.card≤aq P 1→
  d9 P ⌊AB (C*rq Y.card)⌋₊
lemma ru(h:dy S)(hw:1≤W)(hC:0≤C)
  (hc:kh S W H (19*rq (rq (Fi V))))(ih:vk V H C):
  let n:=Fi V
  ∃U:ℕ,W≤U∧4*(d3 n:ℝ)≤aq S U∧
   rq U≤rq W+(1+(999/1000)*C)*rq n:=by
 intro n
 obtain⟨Y,P,hY,vj,e3,d0,hs,hn,he,ew⟩:=hc
 let N:=Y.card
 let R:=⌊AB (C*rq N)⌋₊
 have vW:d9 P R:=ih Y P hY vj hs hn he
 have ha:100000≤rq (rq n):=h.pP
 change 19*rq (rq n)≤rq N at e3
 have hN:1<rq N:=by linarith only[e3,ha]
 have hR:1≤R:=by
  apply Nat.le_floor
  rw[Nat.cast_one,one_le_exp_iff]
  exact mul_nonneg hC (zero_lt_one.trans hN).le
 have zP:0<(R:ℝ):=Nat.cast_pos.mpr hR
 have hj:=yO n N _ h.cZ hY e3 (ew R vW)
 refine⟨2*W*R,(by omega:W≤2*W).trans (Nat.le_mul_of_pos_right _ hR),hj.1,?_⟩
 have hh:rq R≤C*rq N:=(log_le_iff_le_exp zP).mpr (Nat.floor_le (exp_pos _).le)
 have rE:0<(W:ℝ):=Nat.cast_pos.mpr hw
 rw[Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,log_mul (by positivity) zP.ne',
  log_mul (by norm_num) rE.ne']
 have bB:rq 2≤rq n:=by
  linarith only[show 100000000≤rq n from h.cZ,log_two_lt_d9]
 change rq N≤999/1000*rq n at d0
 linarith only[hh,bB,AE d0 hC]
lemma mr(hb:0≤B)
  (ub:oG H A)(first:tX H B)(qV:j1 D qZ)
  (hC:0≤C)(cM:A+B+10^27+max 400 D≤C/1000)
  (h:dy S)(hn:qZ≤Fi V)
  (ih:vk V H C)(hr:1≤R)(ht:H*rq (Fi V)≤aq S R):
  d9 S (ey (Fi V) R C):=by
 let n:=Fi V
 have hl:0<rq n:=h.uL
 have hd:400≤ max 400 D:=le_max_left _ _
 obtain⟨W,hw,bI,hs⟩:=ub S h R hr ht
 have hW:=hr.trans hw
 rcases hs with hs|hs
 ·exact(j2 h hW hs).fi (eQ h hr hW bI (by linarith only[cM,hd,hC,hb]))
 obtain⟨U,hU,bB,jD⟩:=first S h W hW (ht.trans (gm S h.cZ hw)) hs
 have hu:=hW.trans hU
 have eG:rq U≤rq R+(A+B)*rq n:=by linarith only[bI,bB]
 rcases jD with jD|jD
 ·exact(j2 h hu jD).fi (eQ h hr hu eG (by linarith only[cM,hd,hC]))
 have ka:∃Y:ℕ,U≤Y∧4*(d3 n:ℝ)≤aq S Y∧
   rq Y≤rq U+(1+999/1000*C)*rq n:=by
  rcases jD with jD|jD
  ·exact⟨U,le_rfl,jD,le_add_of_nonneg_right (by positivity)⟩
  exact ru h hu hC jD ih
 obtain⟨Y,hy,hT,qC⟩:=ka
 have hY:=hu.trans hy
 have l1:=(jw n h.cZ h.pP).2.1
 obtain⟨Z,hz,vS,he⟩:=qX h hY hT (hs.fi (hU.trans hy) le_rfl l1)
 have hZ:=hY.trans hz
 have hc:rq Z≤rq R+(A+B+1+999/1000*C+10^26)*rq n:=by
  linarith only[eG,qC,vS]
 rcases he with rf|iu
 ·exact(j2 h hZ rf).fi (eQ h hr hZ hc (by linarith only[cM,hd]))
 exact(qV S Z hn ⟨h,hZ,hT.trans (gm S h.cZ hz),iu⟩).fi
  (eQ h hr hZ hc (by linarith only[cM,le_max_right (400:ℝ) D]))
end
end cu
end
end ag
end
namespace ag
namespace Br
open Finset Real Equiv af ck aj aH.ct aB cu
open scoped Pointwise
lemma pW{V:Type}[Ft V][De V]{S:Fn (Eu V)}
  (h:AB (AB 100000)≤Fi V)(hs:∀g∈S,g⁻¹∈S)(h9:jv S):dy S:=by
 have h0:(0:ℝ)<Fi V:=(exp_pos _).trans_le h
 have h1:AB 100000≤rq (Fi V):=(le_log_iff_exp_le h0).mpr h
 have h2:(100000:ℝ)≤rq (rq (Fi V)):=
  (le_log_iff_exp_le ((exp_pos _).trans_le h1)).mpr h1
 have h3:(100000000:ℝ)≤AB 100000:=by
  have:=pow_div_factorial_le_exp (100000:ℝ) (by norm_num) 2
  norm_num[Nat.factorial]at this
  linarith
 have h4:(10:ℝ)^16≤Fi V:=by
  have:=pow_div_factorial_le_exp (AB 100000) (exp_pos _).le 2
  have h5:(100000000:ℝ)^2≤AB 100000^2:=pow_le_pow_left₀ (by norm_num) h3 2
  have h6:=pow_div_factorial_le_exp (AB 100000) (exp_pos _).le 3
  have h7:(100000000:ℝ)^3≤AB 100000^3:=pow_le_pow_left₀ (by norm_num) h3 3
  norm_num[Nat.factorial]at h6
  linarith
 exact⟨hs,h9,by exact_mod_cast h4,h3.trans h1,h2⟩
lemma pX{H A C D:ℝ}{qZ:ℕ}(ub:oG H A)(qV:j1 D qZ)
  (hH:AB (AB 100000)≤H)(By:(qZ:ℝ)≤H)(hC:0≤C)
  (cM:A+10^28+10^27+max 400 D≤C/1000):
  ∀n:ℕ,∀{V:Type} [Ft V] [De V] (S:Fn (Eu V)),
   Fi V=n→(∀g∈S,g⁻¹∈S)→jv S→9≤n→∀R:ℕ,1≤R→
    H*rq n≤aq S R→cP.d9 S (cu.ey n R C):=by
 intro n
 induction n using Nat.strong_induction_on
 rename_i n ih
 intro V _ _ S he hs h9 hn R hr ht
 subst n
 have hu:=gJ S R hn
 obtain⟨hL,mv,hb,_,_⟩:=qN _ H _ hn hH ht hu
 have vd:H≤(Fi V:ℝ):=
  (le_mul_of_one_le_right (by linarith only[hb]) (by linarith only[hL])).trans (ht.trans hu)
 refine mr (by norm_num) ub (pV hb) qV hC cM
  (pW (hH.trans vd) hs h9) (by exact_mod_cast By.trans vd) ?_ hr ht
 intro Y P hy uZ hP gT ka
 have hh:=ih Y.card uZ P (Fintype.card_coe Y) hP gT hy 1 le_rfl ka
 simpa only[cu.ey,Nat.cast_one,one_mul]using hh
end Br
end ag
open Finset Real Equiv ag ag.af ag.aH.ct in
theorem OMA.solution:
    OMA.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R3.H3:=by
  rintro⟨A,h2⟩ ⟨D,h4⟩
  let H:ℕ:=⌈AB (AB 100000)⌉₊+A+D
  have hH:AB (AB 100000)≤H:=(Nat.le_ceil _).trans (by unfold H;push_cast;linarith[AP (α:=ℝ) A,AP (α:=ℝ) D])
  have hA:A≤H:=by omega
  have hD:D≤H:=by omega
  have ub:oG H A:=by
    intro V _ _ S n h R hr ht
    have hl:0<rq n:=by linarith only[show 100000000≤rq n from h.cZ]
    have Bz:9≤n:=le_trans (by norm_num) h.iI
    have vd:(H:ℝ)≤n:=by
      have h1:=ht.trans (aB.gJ S R Bz)
      have h2:(H:ℝ)*1≤H*rq n:=AE
        (by linarith only[show 100000000≤rq n from h.cZ]) (AP H)
      linarith
    have ka:=(Br.fK hl).mp ht
    obtain⟨W,hW,BA,hw⟩:=h2 V S R (hA.trans (by exact_mod_cast vd)) hr h.symm h.v5 (by
      refine le_trans ?_ ka
      rw[mul_assoc,←sq]
      exact AC (by exact_mod_cast hA) (sq_nonneg _))
    refine⟨W,hW,Br.sK (by omega) hr (hr.trans hW) BA, ?_⟩
    rw[Br.sJ,Br.nK,Br.uR]
    exact hw
  have qV:cu.j1 D D:=by
    intro V _ _ S U hn h
    have hl:0<rq (Fi V):=by linarith only[h.rv.cZ]
    have sR:1≤Fi V:=le_trans (by norm_num) h.rv.iI
    refine cP.d9.fi (Br.mq.mpr (h4 V S U hn h.uL h.rv.symm h.rv.v5
      ((Br.fK hl).mp h.wc) ((Br.nK _ _ _).mp h.Bx))) ?_
    unfold cu.ey
    rw[Br.ko sR]
    exact Nat.le_floor (by push_cast;exact le_rfl)
  let K:ℝ:=A+10^28+10^27+max 400 (D:ℝ)
  have hK:0≤K:=by positivity
  refine⟨H+⌈1000*K⌉₊, ?_⟩
  intro V _ _ S R hn hr hs h9 ht g hg
  have vd:(H:ℝ)≤Fi V:=by exact_mod_cast(by omega:H≤Fi V)
  have hf:dy S:=Br.pW (hH.trans vd) hs h9
  have hl:0<rq (Fi V):=by linarith only[hf.cZ]
  have sR:1≤Fi V:=le_trans (by norm_num) hf.iI
  have BB:=Br.pX ub qV hH (by exact_mod_cast hD) (by positivity:0≤1000*K)
    (by unfold K;linarith) _ S rfl hs h9 (le_trans (by norm_num) hf.iI) R hr
    ((Br.fK hl).mpr (by
      refine le_trans ?_ ht
      rw[mul_assoc,←sq]
      exact AC (by push_cast;linarith[AP (α:=ℝ) ⌈1000*K⌉₊]) (sq_nonneg _)))
  refine Br.mq.mp (BB.fi ?_) g hg
  have h5:AB (1000*K*rq (Fi V))≤(Fi V:ℝ)^(H+⌈1000*K⌉₊):=by
    rw[←Br.ko sR]
    refine exp_le_exp.mpr (AC ?_ hl.le)
    push_cast
    linarith[Nat.le_ceil (1000*K),AP (α:=ℝ) H]
  unfold cu.ey
  refine Nat.floor_le_of_le ?_
  push_cast
  exact AE h5 (AP R)

